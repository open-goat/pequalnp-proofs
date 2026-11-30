import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112054__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 128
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

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
    rw [this]
    exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 10000 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 20000 then (match t.seps[i-10000]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 30000 then (match t.kws[i-20000]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-30000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 10000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 20000
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-30000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-20000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-10000]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this


def liftChk (R : List Nat) (T : Nat) (R' : List Nat) (G : Nat) (vs : List Nat) (w : Nat) (ss : List Nat) : Bool :=
  ss.all (fun i => R.contains i) &&
  decide (ss.map (fun i => W (xN i))).Nodup &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r))) &&
  ss.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)))

theorem lowLift {u R T E R' G E' L vs w ss} (hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : liftChk R T R' G vs w ss = true) : LowN u R T (L + ss.length) := by
  have b := baseOK_ok hB
  have b' := baseOK_ok hB'
  simp only [liftChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hssR,hnd⟩,hr⟩,hR⟩,hssC⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hrenT : rename f (W T) = W G := by
    apply bit_ext
    intro r
    rw [bit_rename,fe,bit_W]
    exact (hr r.val r.isLt).2
  let singles : Finset Sig := (ss.map (fun i => W (xN i))).toFinset
  have hcard : singles.card = ss.length := by
    rw [List.toFinset_card_of_nodup hnd,List.length_map]
  rw [←hcard]
  refine lower_slice b.prop b.plain b.plainR b'.prop f hrenT ?_ singles ?_ ?_ L hL
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h0 | h1) | ⟨j,hj,hij⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      rw [observe_rename]; exact (fe r _).trans (h0 r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      rw [observe_rename]; exact (fe r _).trans (h1 r.val r.isLt)
    · have e : observe (rename f (W (xN i))) = observe (W (xN j)) := by
        funext r
        rw [observe_rename]; exact (fe r _).trans ((hij r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact b.ess _ (List.mem_map_of_mem (hssR i hi))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rcases hssC i hi with h0 | h1
    · refine ⟨false,funext fun r => ?_⟩
      rw [observe_rename]; exact (fe r _).trans (h0 r.val r.isLt)
    · refine ⟨true,funext fun r => ?_⟩
      rw [observe_rename]; exact (fe r _).trans (h1 r.val r.isLt)

def cw0 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def cw1 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def cw2 : Nat := 0xcccccccccccccccccccccccccccccccc
def cw3 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def cw4 : Nat := 0xffffffff00000000ffffffff00000000
def cw5 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def cw6 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def cw7 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def cw8 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def cw9 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def cw10 : Nat := 0xffffffffffff0000ffffffffffff0000
def cw11 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def cw12 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def cw13 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def cw14 : Nat := 0xfffffffff000f000fffffffff000f000
def cw15 : Nat := 0xff000000ff000000ff000000ff000000
def cw16 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def cw17 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def cw18 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def cw19 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def cw20 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def cw21 : Nat := 0xfffff000fffff000fffff000fffff000
def cw22 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def cw23 : Nat := 0xf000f000f000f000f000f000f000f000
def cw24 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def cw25 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def cw26 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def cw27 : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def cw28 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def cw29 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def cw30 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def cw31 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def cw32 : Nat := 0xcccccccccccc0000cccccccccccc0000
def cw33 : Nat := 0xffff0000ff000000ffff0000ff000000
def cw34 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def cw35 : Nat := 0xff000000ff000000ff000000ff00
def cw36 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def cw37 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def cw38 : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def cw39 : Nat := 0xffffffffcccc0000ffffffffcccc0000
def cw40 : Nat := 0xff000000ff000000ff000000ff0000
def cw41 : Nat := 0x30303030303030303030303030303030
def cw42 : Nat := 0xffccffccffccffccffccffccffccffcc
def cw43 : Nat := 0xffff000000000000ffff000000000000
def cw44 : Nat := 0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def cw45 : Nat := 0xfafafafafafafafafafafafafafafafa
def cw46 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def cw47 : Nat := 0xffffffffff000000ffffffffff000000
def cw48 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def cw49 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def cw50 : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def cw51 : Nat := 0xfff00000fff00000fff00000fff00000
def cw52 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def cw53 : Nat := 0xffffe0e0ffffe0e0ffffe0e0ffffe0e0
def cw54 : Nat := 0xffffffffe0e0e0e0ffffffffe0e0e0e0
def cw55 : Nat := 0xcccc0000cccc0000cccc0000cccc
def cw56 : Nat := 0xf000f000f000f000f000f000f000f00
def cw57 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def cw58 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def cw59 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def cw60 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def cw61 : Nat := 0xff00ff0000000000ff00ff0000000000
def cw62 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def cw63 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def cw64 : Nat := 0xfffffffff0f00000fffffffff0f00000
def cw65 : Nat := 0xffffffffffffff00ffffffffffffff00
def cw66 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def cw67 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def cw68 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def cw69 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def cw70 : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def cw71 : Nat := 0xfff0fff0fff00000fff0fff0fff00000
def cw72 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def cw73 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def cw74 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def cw75 : Nat := 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000
def cw76 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def cw77 : Nat := 0xffaaffaaffaa0000ffaaffaaffaa0000
def cw78 : Nat := 0xfff0fff000000000fff0fff000000000
def cw79 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def cw80 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def cw81 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def cw82 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def cw83 : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def cw84 : Nat := 0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def cw85 : Nat := 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def cw86 : Nat := 0xfcf0fcf0cc00cc00fcf0fcf0cc00cc00
def cw87 : Nat := 0xfcfcf0f0cccc0000fcfcf0f0cccc0000
def cw88 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def cw89 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def cw90 : Nat := 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
def cw91 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def cw92 : Nat := 0xffff0000fff00000ffff0000fff00000
def cw93 : Nat := 0xffff0f00ffff0f00ffff0f00ffff0f00
def cw94 : Nat := 0xffffff00f0f0f000ffffff00f0f0f000
def cw95 : Nat := 0xffffff00fff0ff00ffffff00fff0ff00
def cw96 : Nat := 0xffffffaaffaaffaaffffffaaffaaffaa
def cw97 : Nat := 0xfffffffff0000000fffffffff0000000
def cw98 : Nat := 0xfffffffffff0fff0fffffffffff0fff0
def cw99 : Nat := 0xc0c00000c0c00000c0c00000c0c
def cw100 : Nat := 0xf0000000f0000000f0000000f00
def cw101 : Nat := 0x3f0000003f0000003f0000003f00
def cw102 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def cw103 : Nat := 0xfcf00000fcf00000fcf00000fcf0
def cw104 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c
def cw105 : Nat := 0xaa2aaa00aa2aaa00aa2aaa00aa2aaa
def cw106 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def cw107 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def cw108 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def cw109 : Nat := 0xf000f000f000f000f000f000f000f0
def cw110 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def cw111 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def cw112 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def cw113 : Nat := 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def cw114 : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def cw115 : Nat := 0xff00a800ff00a800ff00a800ff00a8
def cw116 : Nat := 0xff00c000ff00c000ff00c000ff00c0
def cw117 : Nat := 0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def cw118 : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def cw119 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def cw120 : Nat := 0xf00cfcc0f00cfcc0f00cfcc0f00cfcc
def cw121 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def cw122 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def cw123 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def cw124 : Nat := 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def cw125 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def cw126 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c00
def cw127 : Nat := 0x222a2a2a222a2a2a222a2a2a222a2a2a
def cw128 : Nat := 0x30ff303030ff303030ff303030ff3030
def cw129 : Nat := 0x32323230323232303232323032323230
def cw130 : Nat := 0x32323232323232323232323232323232
def cw131 : Nat := 0x33003300330033003300330033003300
def cw132 : Nat := 0x33223322332233223322332233223322
def cw133 : Nat := 0x33303030333030303330303033303030
def cw134 : Nat := 0x33303330333033303330333033303330
def cw135 : Nat := 0x33323332333233323332333233323332
def cw136 : Nat := 0x33330000333300003333000033330000
def cw137 : Nat := 0x33ff30f033ff30f033ff30f033ff30f0
def cw138 : Nat := 0x3f003f003f003f003f003f003f003f00
def cw139 : Nat := 0x3f3f00003f3f00003f3f00003f3f0000
def cw140 : Nat := 0x3f3f3f003f3f3f003f3f3f003f3f3f00
def cw141 : Nat := 0x444444cc444444cc444444cc444444cc
def cw142 : Nat := 0x505050f0505050f0505050f0505050f0
def cw143 : Nat := 0x54545454545454545454545454545454
def cw144 : Nat := 0x545454fc545454fc545454fc545454fc
def cw145 : Nat := 0x55445544554455445544554455445544
def cw146 : Nat := 0x55505550555055505550555055505550
def cw147 : Nat := 0x55545554555455545554555455545554
def cw148 : Nat := 0x57005700570057005700570057005700
def cw149 : Nat := 0x57570000575700005757000057570000
def cw150 : Nat := 0x57575700575757005757570057575700
def cw151 : Nat := 0x8888aaaa8888aaaa8888aaaa8888aaaa
def cw152 : Nat := 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def cw153 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def cw154 : Nat := 0xaaa8a8a8aaa8a8a8aaa8a8a8aaa8a8a8
def cw155 : Nat := 0xaaaaaa80aaaaaa80aaaaaa80aaaaaa80
def cw156 : Nat := 0xc0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0
def cw157 : Nat := 0xc8c8c8c0c8c8c8c0c8c8c8c0c8c8c8c0
def cw158 : Nat := 0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0
def cw159 : Nat := 0xcccccccc00000000cccccccc00000000
def cw160 : Nat := 0xccccccccccc0ccc0ccccccccccc0ccc0
def cw161 : Nat := 0xcccccccccccccc00cccccccccccccc00
def cw162 : Nat := 0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def cw163 : Nat := 0xeaeaeac0eaeaeac0eaeaeac0eaeaeac0
def cw164 : Nat := 0xece0ece0ece0ece0ece0ece0ece0ece0
def cw165 : Nat := 0xecece0e0ecece0e0ecece0e0ecece0e0
def cw166 : Nat := 0xeee0eee0eee0eee0eee0eee0eee0eee0
def cw167 : Nat := 0xeeeee0e0eeee0000eeeee0e0eeee0000
def cw168 : Nat := 0xeeeeeecceeeeeecceeeeeecceeeeeecc
def cw169 : Nat := 0xeeeeeeeee0e00000eeeeeeeee0e00000
def cw170 : Nat := 0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def cw171 : Nat := 0xeeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa
def cw172 : Nat := 0xeeeeeeeeeeeeee00eeeeeeeeeeeeee00
def cw173 : Nat := 0xf0000000f0000000f0000000f0000000
def cw174 : Nat := 0xf0f0f000f000f000f0f0f000f000f000
def cw175 : Nat := 0xf0f0f000f0f00000f0f0f000f0f00000
def cw176 : Nat := 0xf0f0f0a0f0a0f0a0f0f0f0a0f0a0f0a0
def cw177 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def cw178 : Nat := 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def cw179 : Nat := 0xfafafaf0fafafaf0fafafaf0fafafaf0
def cw180 : Nat := 0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def cw181 : Nat := 0xfcecfcecfcecf0a0fcecfcecfcecf0a0
def cw182 : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def cw183 : Nat := 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def cw184 : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def cw185 : Nat := 0xfefefefefefefefefefefefefefefefe
def cw186 : Nat := 0xff00a800ff00a800ff00a800ff00a800
def cw187 : Nat := 0xff00c000ff00c000ff00c000ff00c000
def cw188 : Nat := 0xff00ff00ff00f000ff00ff00ff00f000
def cw189 : Nat := 0xff303030ff303030ff303030ff303030
def cw190 : Nat := 0xffa8a8a8ffa8a8a8ffa8a8a8ffa8a8a8
def cw191 : Nat := 0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def cw192 : Nat := 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def cw193 : Nat := 0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def cw194 : Nat := 0xffccccccffccccccffccccccffcccccc
def cw195 : Nat := 0xffccffccff00ff00ffccffccff00ff00
def cw196 : Nat := 0xffe00000ffe00000ffe00000ffe00000
def cw197 : Nat := 0xffe0e0e0ffe0e0e0ffe0e0e0ffe0e0e0
def cw198 : Nat := 0xffe0ffe0e0e0e0e0ffe0ffe0e0e0e0e0
def cw199 : Nat := 0xffe0ffe0ffe00000ffe0ffe0ffe00000
def cw200 : Nat := 0xffeeffe0ffeeffe0ffeeffe0ffeeffe0
def cw201 : Nat := 0xffeeffeeffe0ffe0ffeeffeeffe0ffe0
def cw202 : Nat := 0xffeeffeeffeeff00ffeeffeeffeeff00
def cw203 : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def cw204 : Nat := 0xfff00000f0f00000fff00000f0f00000
def cw205 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def cw206 : Nat := 0xfff0ff00f0f00000fff0ff00f0f00000
def cw207 : Nat := 0xfff0fff0fff0ff00fff0fff0fff0ff00
def cw208 : Nat := 0xfffafffafffafffafffafffafffafffa
def cw209 : Nat := 0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc
def cw210 : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def cw211 : Nat := 0xffff0000f0000000ffff0000f0000000
def cw212 : Nat := 0xffff3030ffff3030ffff3030ffff3030
def cw213 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def cw214 : Nat := 0xffffa8a8ffffa8a8ffffa8a8ffffa8a8
def cw215 : Nat := 0xffffccccffff0000ffffccccffff0000
def cw216 : Nat := 0xffffccccffffccccffffccccffffcccc
def cw217 : Nat := 0xffffe0e0e0e0e0e0ffffe0e0e0e0e0e0
def cw218 : Nat := 0xfffff000f000f000fffff000f000f000
def cw219 : Nat := 0xfffff0a0f0a0f0a0fffff0a0f0a0f0a0
def cw220 : Nat := 0xfffff0a0fffff0a0fffff0a0fffff0a0
def cw221 : Nat := 0xfffff0f0ff00f000fffff0f0ff00f000
def cw222 : Nat := 0xfffffcf0fffffcf0fffffcf0fffffcf0
def cw223 : Nat := 0xffffff00fffff000ffffff00fffff000
def cw224 : Nat := 0xffffffc0ffffffc0ffffffc0ffffffc0
def cw225 : Nat := 0xfffffff0fff0fff0fffffff0fff0fff0
def cw226 : Nat := 0xfffffff0fffffff0fffffff0fffffff0
def cw227 : Nat := 0xfffffffff0a0f0a0fffffffff0a0f0a0
def cw228 : Nat := 0xfffffffff0f0f000fffffffff0f0f000
def cw229 : Nat := 0xffffffffff00f000ffffffffff00f000
def cw230 : Nat := 0xffffffffffc0ffc0ffffffffffc0ffc0
def cw231 : Nat := 0xffffffffffccff00ffffffffffccff00
def cw232 : Nat := 0xfffffffffff00000fffffffffff00000
def cw233 : Nat := 0xfffffffffff0ff00fffffffffff0ff00
def cw234 : Nat := 0xfffffffffffff000fffffffffffff000
def cw235 : Nat := 0xfffffffffffff0f0fffffffffffff0f0
def f0_T : Nat := 0x88888888888888888888888888888888
def f0_R : List Nat := [0,1]
def f0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3)]
theorem f0_B : baseOK f0_T f0_R f0_E = true := by decide +kernel
theorem f0_L : LowN true f0_R f0_T 1 := lowCount f0_B (by decide +kernel)
def f1_T : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def f1_R : List Nat := [0,1]
def f1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem f1_B : baseOK f1_T f1_R f1_E = true := by decide +kernel
theorem f1_L : LowN true f1_R f1_T 1 := lowCount f1_B (by decide +kernel)
def f2_T : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def f2_R : List Nat := [0,1,2]
def f2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
theorem f2_B : baseOK f2_T f2_R f2_E = true := by decide +kernel
theorem f2_L : LowN true f2_R f2_T 2 := lowCount f2_B (by decide +kernel)
def f3_T : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def f3_R : List Nat := [0,1,2]
def f3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem f3_B : baseOK f3_T f3_R f3_E = true := by decide +kernel
theorem f3_L : LowN true f3_R f3_T 2 := lowCount f3_B (by decide +kernel)
def f4_T : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def f4_R : List Nat := [0,1,2]
def f4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
theorem f4_B : baseOK f4_T f4_R f4_E = true := by decide +kernel
theorem f4_L : LowN true f4_R f4_T 2 := lowCount f4_B (by decide +kernel)
def f5_T : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def f5_R : List Nat := [0,1,2]
def f5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem f5_B : baseOK f5_T f5_R f5_E = true := by decide +kernel
theorem f5_L : LowN true f5_R f5_T 2 := lowCount f5_B (by decide +kernel)
def f6_T : Nat := 0xfc88fc88fc88fc88fc88fc88fc88fc88
def f6_R : List Nat := [0,1,2,3]
def f6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
theorem f6_B : baseOK f6_T f6_R f6_E = true := by decide +kernel
def f6_Z : List SliceD := []
theorem f6_Y : ∀ s ∈ f6_Z, SliceN true f6_R f6_T s := by
  unfold f6_Z
  intro s hs; cases hs
def f6_C : List (Nat × List (Nat × Nat × Nat)) := []
def f6_t : Tabs := (f6_C.map (mkCut true f6_Z),[(10,8),(3,1),(3,2),(3,6),(7,2),(12,5),(10,2),(3,5),(7,1),(3,9),(10,0),(10,6),(12,0)],[],[[]])
theorem f6_W : TabsP true f6_R f6_T f6_t := ⟨cutsGood f6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f6_D2 : List StD := []
theorem f6_I2 : LevelN true f6_T 2 f6_D2 := by intro s h; cases h
noncomputable def f6_D3 : List StD := [
([cw5,cw2,cw0,cw1],[[10000,10001],[10002,10003,10004],[10002,10005,10006],[10001,10007,10008],[10001,10009,10010],[10006,10011,10012]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f6_C3x0 : levelOK true f6_T f6_t 2 (f6_D2.map Prod.fst) ((f6_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem f6_I3 : LevelN true f6_T 3 f6_D3 := levelStep f6_B f6_W f6_I2 (chunks 16 f6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f6_C3x0
))
theorem f6_L : LowN true f6_R f6_T 4 := lowSearch f6_B f6_I3 (by decide +kernel)
def f7_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def f7_R : List Nat := [0,1,2]
def f7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem f7_B : baseOK f7_T f7_R f7_E = true := by decide +kernel
def f7_Z : List SliceD := []
theorem f7_Y : ∀ s ∈ f7_Z, SliceN true f7_R f7_T s := by
  unfold f7_Z
  intro s hs; cases hs
def f7_C : List (Nat × List (Nat × Nat × Nat)) := []
def f7_t : Tabs := (f7_C.map (mkCut true f7_Z),[(6,4),(5,4),(3,1),(3,2),(6,2),(5,1)],[],[[]])
theorem f7_W : TabsP true f7_R f7_T f7_t := ⟨cutsGood f7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f7_D2 : List StD := []
theorem f7_I2 : LevelN true f7_T 2 f7_D2 := by intro s h; cases h
noncomputable def f7_D3 : List StD := [
([cw5,cw2,cw0],[[10000,10001,10002,10003],[10004,10003,10005,10001],[10005,10002,10004,10000]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f7_C3x0 : levelOK true f7_T f7_t 2 (f7_D2.map Prod.fst) ((f7_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem f7_I3 : LevelN true f7_T 3 f7_D3 := levelStep f7_B f7_W f7_I2 (chunks 16 f7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f7_C3x0
))
theorem f7_L : LowN true f7_R f7_T 4 := lowSearch f7_B f7_I3 (by decide +kernel)
def f8_T : Nat := 0xfefefefefefefefefefefefefefefefe
def f8_R : List Nat := [0,1,2]
def f8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem f8_B : baseOK f8_T f8_R f8_E = true := by decide +kernel
theorem f8_L : LowN true f8_R f8_T 2 := lowCount f8_B (by decide +kernel)
def f9_T : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def f9_R : List Nat := [0,1,2,3]
def f9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem f9_B : baseOK f9_T f9_R f9_E = true := by decide +kernel
theorem f9_S0 : SliceN true f9_R f9_T (0x55555555555555555555555555555555,4,[1,2,3]) := mkSlice (w:=0) f9_B f7_B f7_L (by decide +kernel)
theorem f9_S1 : SliceN true f9_R f9_T (0x33333333333333333333333333333333,4,[0,2,3]) := mkSlice (w:=0) f9_B f7_B f7_L (by decide +kernel)
theorem f9_S2 : SliceN true f9_R f9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]) := mkSlice (w:=0) f9_B f7_B f7_L (by decide +kernel)
theorem f9_S3 : SliceN true f9_R f9_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2]) := mkSlice (w:=0) f9_B f7_B f7_L (by decide +kernel)
def f9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem f9_Y : ∀ s ∈ f9_Z, SliceN true f9_R f9_T s := by
  unfold f9_Z
  simp only [List.forall_mem_cons]
  exact ⟨f9_S0,f9_S1,f9_S2,f9_S3,by simp⟩
def f9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def f9_t : Tabs := (f9_C.map (mkCut true f9_Z),[(5,4),(3,1),(3,2),(5,1),(9,1),(9,8),(6,2),(6,4),(10,2),(10,8),(12,4),(12,8),(5,2),(9,2),(12,0),(3,4),(9,4),(10,0),(3,8),(3,0),(5,8),(5,0),(6,0),(10,4),(9,0),(6,8),(11,4),(7,8)],[],[[]])
theorem f9_W : TabsP true f9_R f9_T f9_t := ⟨cutsGood f9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f9_D2 : List StD := []
theorem f9_I2 : LevelN true f9_T 2 f9_D2 := by intro s h; cases h
noncomputable def f9_D3 : List StD := [
([cw114,cw5,cw2,cw0],[[10024,10002],[10004,10001,10017],[10004,10003,10014],[10000,10001,10002],[10002,10003,10000],[10001,10006,10003]]),
([cw124,cw5,cw2,cw1],[[10021,10002],[10003,10001,10022],[10003,10004,10014],[10021,10001,10002],[10002,10004,10005],[10001,10008,10004]]),
([cw135,cw5,cw0,cw1],[[10019,10001,10000],[10001,10003,10022],[10001,10004,10017],[10019,10003,10000],[10019,10004,10005],[10003,10010,10004]]),
([cw147,cw2,cw0,cw1],[[10019,10002,10000],[10002,10000],[10002,10005],[10019,10006,10021],[10019,10008,10024],[10021,10010,10024]]),
([cw5,cw24,cw42,cw12],[[10025,10002,10027],[10000,10002],[10002,10000],[2,10007],[1,10006],[1,10006]]),
([cw2,cw45,cw9,cw12],[[10020,10001,10027],[10000,10001,10007],[10001,10007],[2,10000],[0,10003],[0,10003]]),
([cw7,cw0,cw9,cw42],[[10018,10003,10027],[1,10002],[0,10001],[10002,10003,10006],[10001,10006,10003],[0,10001]]),
([cw7,cw45,cw24,cw1],[[1,10002],[0,10001],[10015,10004,10026],[0,10001],[10002,10004,10008],[10001,10008,10004]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f9_C3x0 : levelOK true f9_T f9_t 2 (f9_D2.map Prod.fst) ((f9_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem f9_I3 : LevelN true f9_T 3 f9_D3 := levelStep f9_B f9_W f9_I2 (chunks 16 f9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f9_C3x0
))
noncomputable def f9_D4 : List StD := [
([cw108,cw5,cw2,cw0,cw1],[[10005,10002],[10009,10001],[10011,10003],[10004],[10005,10001,10002],[10002,10003,10006],[10002,10005],[10001,10006,10003],[10001,10009],[10003,10010,10014]]),
([cw111,cw5,cw2,cw0,cw1],[[10005,10000],[10009,10001],[10011,10003],[10004],[10000,10001,10007],[10005,10003,10000],[10000,10005],[10001,10007],[10001,10008,10017],[10003,10011]]),
([cw112,cw5,cw2,cw0,cw1],[[10005,10002],[10009,10007],[10011,10006],[10008],[10000,10002],[10002,10000],[10002,10004,10024],[10009,10006,10007],[10007,10009],[10006,10011]]),
([cw119,cw5,cw2,cw0,cw1],[[10000,10002],[10007,10001],[10003],[10010,10004],[10000,10001,10002],[10002,10000],[10002,10004,10008],[10001,10007],[10001,10008,10004],[10004,10010]]),
([cw122,cw5,cw2,cw0,cw1],[[10000,10005],[10007,10001],[10003],[10010,10004],[10000,10001,10007],[10006,10000,10021],[10000,10004,10005],[10001,10006,10022],[10001,10009],[10006,10010,10004]]),
([cw123,cw5,cw2,cw0,cw1],[[10000,10002],[10007,10009],[10006],[10010,10008],[10000,10002],[10002,10003,10021],[10002,10005],[10003,10007,10022],[10007,10008,10009],[10003,10010,10008]]),
([cw130,cw5,cw2,cw0,cw1],[[10002,10000],[10001],[10006,10003],[10008,10004],[10000,10002],[10002,10003,10000],[10002,10004,10008],[10003,10006],[10004,10008],[10003,10010,10004]]),
([cw132,cw5,cw2,cw0,cw1],[[10002,10005],[10001],[10006,10003],[10008,10004],[10007,10002,10019],[10002,10003,10006],[10002,10004,10005],[10003,10006],[10007,10008,10004],[10003,10011]]),
([cw134,cw5,cw2,cw0,cw1],[[10002,10000],[10007],[10006,10011],[10008,10010],[10000,10001,10019],[10002,10000],[10002,10005],[10001,10006,10022],[10001,10008,10017],[10006,10010,10008]]),
([cw143,cw5,cw2,cw0,cw1],[[10002],[10001,10007],[10003,10006],[10004,10008],[10007,10001],[10006,10003],[10008,10004],[10001,10006,10003],[10001,10008,10004],[10003,10010,10004]]),
([cw145,cw5,cw2,cw0,cw1],[[10002],[10001,10009],[10003,10006],[10004,10008],[10000,10001,10019],[10006,10003],[10000,10004,10024],[10001,10006,10003],[10001,10008,10004],[10003,10011]]),
([cw146,cw5,cw2,cw0,cw1],[[10000],[10001,10007],[10003,10011],[10004,10010],[10007,10001],[10002,10003,10021],[10002,10004,10024],[10001,10007],[10001,10009],[10003,10010,10004]]),
([cw5,cw2,cw0,cw185,cw1],[[10000,10001,10002],[10002,10003,10000],[10005],[10002,10004,10008],[10001,10006,10003],[10009],[10001,10008,10004],[10011],[10003,10010,10004],[3,10004,30000]]),
([cw5,cw2,cw0,cw1,cw203],[[10005,10001,10002],[10002,10003,10006],[10002,10004,10005],[10000],[10001,10006,10003],[10001,10008,10004],[10007],[10003,10011],[2,10003,30000],[10010]]),
([cw5,cw2,cw0,cw1,cw208],[[10000,10001,10007],[10005,10003,10000],[10000,10004,10005],[10002],[10001,10007],[10001,10009],[1,10001,30000],[10003,10010,10004],[10006],[10008]]),
([cw5,cw2,cw0,cw1,cw210],[[10000,10002],[10002,10000],[10002,10005],[0,10002,30000],[10009,10006,10007],[10007,10008,10009],[10001],[10006,10010,10008],[10003],[10004]]),
([cw5,cw2,cw0,cw9,cw42],[[10005,30000,10018],[10006,10003],[10002],[0,10004],[10003,10006],[1,10008],[10001],[10006,10003],[10003,10006],[0,10004]]),
([cw5,cw2,cw0,cw9,cw12],[[10007,10001],[10005,30000,10020],[10002],[0,10004],[10001,10007],[10007,10001],[10001,10007],[2,10010],[10003],[0,10004]]),
([cw5,cw2,cw0,cw42,cw12],[[10000,10002],[10002,10000],[10000,10002],[10002,10000],[10009,30000,10025],[10001],[1,10008],[2,10010],[10003],[1,10008]]),
([cw5,cw2,cw45,cw24,cw1],[[10000,30000,10015],[10002],[0,10003],[10000,10004,10008],[1,10006],[10001],[10007,10008,10004],[0,10003],[10006,10004,10008],[10003,10008,10004]]),
([cw5,cw2,cw45,cw1,cw12],[[10000,10001,10007],[10002],[10000,30000,10016],[0,10003],[10009,10001],[10001,10009],[10001,10007],[3,10010,10011],[0,10003],[10004]]),
([cw5,cw2,cw24,cw1,cw12],[[10000,10002],[10005,10002],[10002,10005],[10002,10000],[10001],[10007,30000,10023],[1,10006],[3,10010,10011],[1,10006],[10004]]),
([cw5,cw7,cw0,cw24,cw1],[[10000],[10002,30000,10012],[0,10001],[10002,10004,10008],[2,10006,10007],[0,10001],[10007,10004,10010],[10003],[10006,10010,10004],[10001,10008,10004]]),
([cw5,cw7,cw0,cw1,cw42],[[10000],[10002,10003,10006],[10002,30000,10013],[0,10001],[10009,10003,10011],[3,10008,10009],[0,10001],[10003,10011],[10001,10006,10003],[10004]]),
([cw5,cw0,cw24,cw1,cw42],[[10002,10000],[10005,10002],[10002,10005],[10000,10002],[10003],[10006,30000,10008],[2,10006,10007],[3,10008,10009],[2,10007],[10004]]),
([cw2,cw7,cw0,cw45,cw1],[[10007],[10001,30000,10003],[1,10001,10002],[10001,10008,10004],[2,10003,10000],[1,10002],[10000,10004,10010],[10006],[10003,10010,10004],[10002,10004,10008]]),
([cw2,cw7,cw0,cw1,cw9],[[10007],[10001,10006,10003],[10001,30000,10004],[1,10001,10002],[10005,10003,10011],[3,10004,10005],[1,10002],[10003,10011],[10002,10003,10006],[10008]]),
([cw2,cw0,cw45,cw1,cw9],[[10001,10007],[10005,10001,10009],[10001,10009],[10000,10001,10007],[10006],[10003,30000,10004],[2,10003,10000],[3,10004,10005],[2,10000],[10008]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f9_C4x0 : levelOK true f9_T f9_t 3 (f9_D3.map Prod.fst) ((f9_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f9_C4x1 : levelOK true f9_T f9_t 3 (f9_D3.map Prod.fst) ((f9_D4.drop (1*16)).take 16) = true := by decide +kernel
theorem f9_I4 : LevelN true f9_T 4 f9_D4 := levelStep f9_B f9_W f9_I3 (chunks 16 f9_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f9_C4x0
  · exact f9_C4x1
))
noncomputable def f9_D5 : List StD := [
([cw5,cw2,cw7,cw0,cw1],[[0,1],[0,1],[10006,10002,10003,30000,0],[10008,10002,10004,30000,0],[0],[10003,10001,10006,30000,1],[10004,10001,10008,30000,1],[10011,2,10003,30000],[10010,3,10004,30000],[10004,10003,10010,10011]]),
([cw5,cw2,cw0,cw45,cw1],[[10007,10000,10001,30000,0],[0,2],[0,2],[10008,10000,10004,30000,0],[10003,10001,30000,10007,2],[1,10009,30000,10001],[10004,10001,10008,10009],[0],[10004,10003,10010,30000,2],[10008,3,10004,30000]]),
([cw5,cw2,cw0,cw24,cw1],[[10007,10000,30000,10002,1],[10006,10002,30000,10000,2],[0,10005,30000,10002],[10008,10002,10004,10005],[1,2],[1,2],[10004,10007,10008,30000,1],[1],[10004,10006,10010,30000,2],[10004,3,10008,30000]]),
([cw5,cw2,cw0,cw1,cw9],[[10007,10005,10001,30000,0],[10006,10005,10003,30000,0],[0,3],[0,3],[10003,10001,10006,10007],[10004,10001,30000,10009,3],[1,10007,30000,10001],[10004,10003,30000,10011,3],[2,10006,30000,10003],[0]]),
([cw5,cw2,cw0,cw1,cw42],[[10009,10000,30000,10002,1],[10006,10002,10003,10000],[10008,10002,30000,10005,3],[0,10000,30000,10002],[10003,10009,10006,30000,1],[1,3],[1,3],[10008,10003,30000,10011,3],[2,10003,30000,10006],[1]]),
([cw5,cw2,cw0,cw1,cw12],[[10007,10000,10001,10002],[10011,10002,30000,10000,2],[10010,10002,30000,10005,3],[0,10002,30000,10000],[10011,10001,30000,10007,2],[10010,10001,30000,10009,3],[1,10001,30000,10007],[2,3],[2,3],[2]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f9_C5x0 : levelOK true f9_T f9_t 4 (f9_D4.map Prod.fst) ((f9_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem f9_I5 : LevelN true f9_T 5 f9_D5 := levelStep f9_B f9_W f9_I4 (chunks 16 f9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f9_C5x0
))
noncomputable def f9_D6 : List StD := [
([cw5,cw2,cw0,cw1],[[0,10000,30000,10001,10002,1],[0,10002,30000,10003,10000,2],[0,10002,30000,10004,10005,3],[1,10001,30000,10006,10007,2],[1,10001,30000,10008,10009,3],[2,10003,30000,10010,10011,3]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f9_C6x0 : levelOK true f9_T f9_t 5 (f9_D5.map Prod.fst) ((f9_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem f9_I6 : LevelN true f9_T 6 f9_D6 := levelStep f9_B f9_W f9_I5 (chunks 16 f9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f9_C6x0
))
theorem f9_L : LowN true f9_R f9_T 7 := lowSearch f9_B f9_I6 (by decide +kernel)
def f10_T : Nat := 0x80808080808080808080808080808080
def f10_R : List Nat := [0,1,2]
def f10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7)]
theorem f10_B : baseOK f10_T f10_R f10_E = true := by decide +kernel
theorem f10_L : LowN true f10_R f10_T 2 := lowCount f10_B (by decide +kernel)
def f11_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def f11_R : List Nat := [0,1,2,3]
def f11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem f11_B : baseOK f11_T f11_R f11_E = true := by decide +kernel
theorem f11_L : LowN true f11_R f11_T 5 := lowLift (vs:=[1,2,3]) (w:=1) (ss:=[0]) f11_B f7_B f7_L (by decide +kernel)
def f12_T : Nat := 0xecececececececececececececececec
def f12_R : List Nat := [0,1,2]
def f12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem f12_B : baseOK f12_T f12_R f12_E = true := by decide +kernel
theorem f12_L : LowN true f12_R f12_T 2 := lowCount f12_B (by decide +kernel)
def f13_T : Nat := 0xfeecfeecfeecfeecfeecfeecfeecfeec
def f13_R : List Nat := [0,1,2,3]
def f13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem f13_B : baseOK f13_T f13_R f13_E = true := by decide +kernel
theorem f13_L : LowN true f13_R f13_T 5 := lowLift (vs:=[0,2,3]) (w:=0) (ss:=[1]) f13_B f7_B f7_L (by decide +kernel)
def f14_T : Nat := 0xf880f880f880f880f880f880f880f880
def f14_R : List Nat := [0,1,2,3]
def f14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem f14_B : baseOK f14_T f14_R f14_E = true := by decide +kernel
theorem f14_L : LowN true f14_R f14_T 5 := lowLift (vs:=[1,2,3]) (w:=1) (ss:=[0]) f14_B f7_B f7_L (by decide +kernel)
def f15_T : Nat := 0xffecffecffecffecffecffecffecffec
def f15_R : List Nat := [0,1,2,3]
def f15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem f15_B : baseOK f15_T f15_R f15_E = true := by decide +kernel
theorem f15_L : LowN true f15_R f15_T 3 := lowCount f15_B (by decide +kernel)
def f16_T : Nat := 0xf8c0f8c0f8c0f8c0f8c0f8c0f8c0f8c0
def f16_R : List Nat := [0,1,2,3]
def f16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem f16_B : baseOK f16_T f16_R f16_E = true := by decide +kernel
theorem f16_L : LowN true f16_R f16_T 5 := lowLift (vs:=[1,2,3]) (w:=1) (ss:=[0]) f16_B f7_B f7_L (by decide +kernel)
def f17_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def f17_R : List Nat := [0,1,2,3]
def f17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem f17_B : baseOK f17_T f17_R f17_E = true := by decide +kernel
theorem f17_L : LowN true f17_R f17_T 5 := lowLift (vs:=[0,1,2]) (w:=0) (ss:=[3]) f17_B f7_B f7_L (by decide +kernel)
def f18_T : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
def f18_R : List Nat := [0,1,2,3]
def f18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem f18_B : baseOK f18_T f18_R f18_E = true := by decide +kernel
theorem f18_L : LowN true f18_R f18_T 5 := lowLift (vs:=[1,2,3]) (w:=1) (ss:=[0]) f18_B f7_B f7_L (by decide +kernel)
def f19_T : Nat := 0xfff8fff8fff8fff8fff8fff8fff8fff8
def f19_R : List Nat := [0,1,2,3]
def f19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem f19_B : baseOK f19_T f19_R f19_E = true := by decide +kernel
theorem f19_L : LowN true f19_R f19_T 3 := lowCount f19_B (by decide +kernel)
def f20_T : Nat := 0xfff8e8c0fff8e8c0fff8e8c0fff8e8c0
def f20_R : List Nat := [0,1,2,3,4]
def f20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem f20_B : baseOK f20_T f20_R f20_E = true := by decide +kernel
theorem f20_S0 : SliceN true f20_R f20_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]) := mkSlice (w:=1) f20_B f9_B f9_L (by decide +kernel)
theorem f20_S1 : SliceN true f20_R f20_T (0x33333333333333333333333333333333,5,[0,2,3,4]) := mkSlice (w:=0) f20_B f11_B f11_L (by decide +kernel)
theorem f20_S2 : SliceN true f20_R f20_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]) := mkSlice (w:=8) f20_B f17_B f17_L (by decide +kernel)
theorem f20_S3 : SliceN true f20_R f20_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]) := mkSlice (w:=0) f20_B f16_B f16_L (by decide +kernel)
theorem f20_S4 : SliceN true f20_R f20_T (0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]) := mkSlice (w:=0) f20_B f18_B f18_L (by decide +kernel)
theorem f20_S5 : SliceN true f20_R f20_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) f20_B f14_B f14_L (by decide +kernel)
theorem f20_S6 : SliceN true f20_R f20_T (0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]) := mkSlice (w:=2) f20_B f13_B f13_L (by decide +kernel)
theorem f20_S7 : SliceN true f20_R f20_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]) := mkSlice (w:=2) f20_B f7_B f7_L (by decide +kernel)
theorem f20_S8 : SliceN true f20_R f20_T (0xff000000ff000000ff000000ff00,4,[0,1,2]) := mkSlice (w:=8) f20_B f7_B f7_L (by decide +kernel)
theorem f20_S9 : SliceN true f20_R f20_T (0x55555555555555555555555555555555,4,[1,2,3,4]) := mkSlice (w:=0) f20_B f6_B f6_L (by decide +kernel)
theorem f20_S10 : SliceN true f20_R f20_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]) := mkSlice (w:=1) f20_B f7_B f7_L (by decide +kernel)
theorem f20_S11 : SliceN true f20_R f20_T (0xaaaa0000aaaa0000aaaa0000aaaa,4,[1,2,3]) := mkSlice (w:=1) f20_B f7_B f7_L (by decide +kernel)
def f20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]),(0xff000000ff000000ff000000ff00,4,[0,1,2]),(0x55555555555555555555555555555555,4,[1,2,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[1,2,3])]
theorem f20_Y : ∀ s ∈ f20_Z, SliceN true f20_R f20_T s := by
  unfold f20_Z
  simp only [List.forall_mem_cons]
  exact ⟨f20_S0,f20_S1,f20_S2,f20_S3,f20_S4,f20_S5,f20_S6,f20_S7,f20_S8,f20_S9,f20_S10,f20_S11,by simp⟩
def f20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(1,[]),(0,[(3,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,1)]),(6,[]),(7,[]),(0,[(2,0,1)]),(0,[(0,0,2)]),(8,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(9,[]),(10,[]),(0,[(2,0,3),(1,0,1)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(1,4,3)]),(0,[(0,0,3),(1,4,1)]),(0,[(3,1,2),(1,2,3)]),(11,[]),(3,[(0,0,3)]),(1,[(0,0,1)])]
def f20_t : Tabs := (f20_C.map (mkCut true f20_Z),[(13,12),(11,10),(19,18),(13,9),(11,9),(6,2),(6,4),(13,5),(11,3),(20,4),(19,3),(19,17),(20,16),(24,8),(24,16),(20,18),(14,12),(14,10),(22,18),(7,5),(6,0),(26,10),(6,12),(7,3),(26,18),(11,1),(6,10),(21,5),(24,10),(19,1),(6,18),(28,12),(13,1),(20,12),(21,17),(20,0),(25,17),(25,9),(24,0),(11,8),(13,8),(11,2),(19,2),(6,5),(7,4),(6,3),(7,2),(22,4),(24,12),(28,16),(24,18),(6,16),(20,5),(19,16),(24,9),(26,2),(14,4),(14,2),(22,2),(14,8),(6,1),(7,0),(14,18),(13,4),(20,17),(7,18),(11,0),(19,0),(13,0),(21,0),(6,8)],[],[[]])
theorem f20_W : TabsP true f20_R f20_T f20_t := ⟨cutsGood f20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f20_D3 : List StD := []
theorem f20_I3 : LevelN true f20_T 3 f20_D3 := by intro s h; cases h
noncomputable def f20_D4 : List StD := [
([cw66,cw5,cw2,cw1,cw19],[[10042,10010,10001],[10029,10006],[10010,10008,10033],[10010,10005,10030],[10006,10043,10044],[10002,10008,10041],[10005,10045,10046],[10006,10022,10007],[10029,10005,10006],[10005,10026,10008]]),
([cw105,cw2,cw0,cw1,cw20],[[10000,10004,10039],[10030,10003],[10002,10008,10041],[10001,10010,10042],[10004,10030,10051],[10007,10008],[10004,10010,10006],[10030,10007,10008],[10003,10030],[10008,10033,10010]]),
([cw48,cw2,cw0,cw1,cw20],[[10000,10004,10039],[10030,10003],[10002,10008,10041],[10001,10010,10042],[10004,10030,10051],[10007,10008],[10004,10010,10006],[10030,10007,10008],[10003,10030],[10008,10033,10010]]),
([cw115,cw28,cw2,cw0,cw3],[[10041,10008,10002],[10006,10019],[10005,10023],[10008,10010,10009],[10006,10019],[10005,10023],[10041,10010,10002],[10012,10005],[10006,10010,10027],[10005,10012]]),
([cw67,cw5,cw2,cw1,cw20],[[10030,10065,10003],[10051,10030,10004],[10030,10003],[10005,10030,10003],[10000,10004,10039],[10002,10001],[10005,10045,10046],[10032,10004,10011],[10004,10005,10020],[10005,10033,10032]]),
([cw127,cw2,cw1,cw19,cw3],[[10006,10043,10039],[10002,10008,10041],[10005,10045,10001],[10001,10010,10042],[10006,10022,10025],[10004,10005,10020],[10006,10010,10029],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw49,cw2,cw1,cw19,cw3],[[10006,10043,10039],[10002,10008,10041],[10005,10045,10001],[10001,10010,10042],[10006,10022,10025],[10004,10005,10020],[10006,10010,10029],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw129,cw29,cw0,cw1,cw3],[[10006,10004],[10020,10006,10004],[10006,10004],[10006,10011],[10020,10003],[10053,10039],[10039,10053],[10020,10070,10003],[10020,10051,10034],[10009,10033,10038]]),
([cw144,cw2,cw0,cw1,cw3],[[10039,10006],[10001,10005,10040],[10041,10001,10002],[10001,10042,10002],[10039,10005,10006],[10006,10022,10066],[10006,10053],[10005,10026,10068],[10005,10030,10069],[10009,10033,10038]]),
([cw150,cw2,cw0,cw1,cw3],[[10006,10039,10000],[10005,10040,10001],[10041,10001,10002],[10001,10002],[10012,10005],[10006,10041,10066],[10006,10042,10067],[10005,10063,10041],[10005,10012],[10041,10033,10042]]),
([cw28,cw2,cw0,cw186,cw3],[[10006,10043,10044],[10005,10045,10046],[10002,10008,10041],[10009,10010],[10012,10005],[10006,10008,10007],[10006,10010,10009],[10005,10007,10008],[10005,10030,10010],[10008,10014]]),
([cw28,cw2,cw1,cw19,cw3],[[10006,10043,10044],[10002,10008,10041],[10005,10045,10046],[10001,10010,10042],[10006,10022,10007],[10012,10005],[10006,10010,10009],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw154,cw2,cw1,cw19,cw3],[[10006,10043,10044],[10002,10008,10041],[10005,10045,10046],[10001,10010,10042],[10006,10022,10007],[10012,10005],[10006,10010,10009],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw29,cw157,cw0,cw1,cw3],[[10006,10004],[10012,10003],[10014,10000,10063],[10000,10054,10009],[10004,10006],[10006,10022,10004],[10006,10011],[10012,10003],[10003,10009,10035],[10009,10033,10038]]),
([cw29,cw2,cw0,cw1,cw20],[[10000,10004,10039],[10030,10003],[10002,10001],[10001,10002],[10004,10030,10051],[10011,10004],[10004,10011],[10030,10003],[10003,10030],[10009,10033,10038]]),
([cw155,cw2,cw0,cw1,cw20],[[10000,10004,10039],[10030,10003],[10002,10001],[10001,10002],[10004,10030,10051],[10011,10004],[10004,10011],[10030,10003],[10003,10030],[10009,10033,10038]]),
([cw5,cw2,cw1,cw19,cw20],[[10000,10004,10039],[10002,10008,10041],[10030,10003],[10001,10010,10042],[10007,10008],[10004,10030,10051],[10004,10010,10006],[10030,10007,10008],[10008,10033,10010],[10003,10030]]),
([cw2,cw163,cw0,cw1,cw3],[[10000,10004,10006],[10004,10015,10003],[10011,10004],[10004,10011],[10001,10003,10005],[10002,10001],[10001,10002],[10012,10003],[10003,10009,10035],[10009,10033,10038]]),
([cw2,cw0,cw1,cw190,cw3],[[10012,10005],[10006,10022,10007],[10006,10043,10044],[10006,10010,10009],[10005,10026,10008],[10005,10045,10046],[10005,10030,10010],[10002,10008,10041],[10008,10033,10010],[10001,10010,10042]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C4x0 : levelOK true f20_T f20_t 3 (f20_D3.map Prod.fst) ((f20_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C4x1 : levelOK true f20_T f20_t 3 (f20_D3.map Prod.fst) ((f20_D4.drop (1*16)).take 16) = true := by decide +kernel
theorem f20_I4 : LevelN true f20_T 4 f20_D4 := levelStep f20_B f20_W f20_I3 (chunks 16 f20_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f20_C4x0
  · exact f20_C4x1
))
noncomputable def f20_D5 : List StD := [
([cw101,cw5,cw2,cw0,cw1,cw20],[[10002,10001],[10011,10004],[10030,10003],[10008],[10013],[10000,10004,10039],[10030,10003],[10002,10001],[10001,10010,10042],[10004,10030,10051],[10011,10004],[10004,10010,10006],[10030,10003],[10003,10030],[10010,10014,10038]]),
([cw55,cw28,cw0,cw1,cw3],[[10000,10006,10001,10019],[10012,10,10005],[10007,10006,10008,10016],[9],[10005,10001,10023,10000],[10014,10053,10008,10001],[10009,10001,10027,10053],[10008,10005,10007,10017],[10013,10005,10009,10012],[10009,10008,10013,10014]]),
([cw103,cw5,cw2,cw0,cw1,cw3],[[10002,10001],[10011,10006],[10012,10017],[10014,10007],[10009],[10006,10043,10044],[10001,10000],[10002,10001],[10001,10010,10042],[10011,10006],[10006,10022,10007],[10006,10010,10029],[10026,10017,10007],[10017,10012],[10007,10013,10010]]),
([cw66,cw35,cw5,cw2,cw0,cw1],[[10010,4],[10042,10010,10001],[10029,10006],[10010,10005,10030],[10010,10055,10038],[10002,10001],[10006,10016],[10005,10017],[10008],[10006,10043,10044],[10005,10045,10046],[10002,10001],[10029,10005,10006],[10006,10016],[10005,10017]]),
([cw66,cw5,cw2,cw0,cw15,cw1],[[10042,10010,10001],[10029,10006],[10010,10005,10030],[10021],[10010,10008,10033],[10006,10043,10044],[10005,10045,10046],[10001,10054,10013],[10002,10008,10041],[10029,10005,10006],[10006,9,10013],[10006,10022,10007],[10005,30000,10013],[10005,10026,10008],[10038]]),
([cw35,cw49,cw2,cw0,cw1,cw3],[[10002,10001],[10006,10004],[10005,10003],[10008],[10013],[10006,10043,10039],[10005,10045,10001],[10002,10001],[10001,10010,10042],[10004,10005,10020],[10006,10004],[10006,10010,10029],[10005,10003],[10005,10030,10010],[10010,10014,10038]]),
([cw35,cw28,cw2,cw0,cw1,cw3],[[10002,10001],[10006,10016],[10005,10017],[10008],[10013],[10006,10043,10044],[10005,10045,10046],[10002,10001],[10001,10010,10042],[10012,10005],[10006,10016],[10006,10010,10009],[10005,10017],[10005,10030,10010],[10010,10014,10038]]),
([cw35,cw5,cw2,cw0,cw1,cw20],[[10002,10001],[10011,10004],[10030,10003],[10008],[10010,10013,2],[10000,10004,10039],[10030,10003],[10002,10001],[10001,10010,10042],[10004,10030,10051],[10011,10004],[10004,10010,10006],[10030,10003],[10003,10030],[10010,10014,10038]]),
([cw104,cw5,cw2,cw1,cw19,cw3],[[10000,10001],[10004],[10007,10008],[10005],[10009,10010],[10006,10043,10044],[10002,10008,10041],[10001,10003,10040],[10001,10010,10042],[10006,10022,10007],[10003,10006,10020],[10006,10010,10009],[10008,10007],[10008,10033,10010],[10003,10009,10010]]),
([cw48,cw36,cw2,cw0,cw1,cw3],[[10000,10001],[10006,10043,10044],[10001,10003,10040],[10002,10008,10041],[10001,10010,10042],[10004],[10005],[10007,10008],[10009,10010],[10003,10006,10020],[10006,10022,10007],[10006,10010,10009],[10008,10007],[10003,10009,10010],[10008,10033,10010]]),
([cw48,cw41,cw2,cw0,cw1,cw3],[[10001,10000],[10000,10004,10039],[10005,10045,10046],[10002,10008,10041],[10001,10010,10042],[10006],[10003],[10008,10007],[10010,10009],[10004,10005,10020],[10007,10008],[10004,10010,10029],[10005,10026,10008],[10005,10030,10010],[10008,10033,10010]]),
([cw48,cw30,cw2,cw0,cw1,cw3],[[10001,40,33],[10000,10004,10039],[10001,10003,10040],[10002,10008,10041],[10001,10010,10042],[10006],[10005],[10008,13,5],[10010,30000,6],[10015,10003,10004],[10007,10008],[10004,10010,10029],[10008,10007],[10003,10009,10010],[10008,10033,10010]]),
([cw48,cw2,cw0,cw24,cw1,cw3],[[10006,10043,10044],[10005,10045,10046],[33,10001,40],[10002,10008,10041],[10001,10010,10042],[10015,10006,10005],[10004],[10006,10022,10007],[10006,10010,10009],[10003],[10005,10026,10008],[10005,10030,10010],[10014,10008],[10013,10010],[10008,10033,10010]]),
([cw113,cw5,cw2,cw0,cw1,cw3],[[33,10001,0],[2,10006,10004],[5,10005,10003],[10014,10008],[10013,10010],[10006,10043,10044],[10005,10045,10046],[10002,10008,10041],[10001,10010,10042],[10015,10006,10005],[10006,10022,10007],[10006,10010,10009],[10005,10026,10008],[10005,10030,10010],[10008,10033,10010]]),
([cw40,cw49,cw2,cw0,cw1,cw3],[[10001,10002],[10006,10011],[10005,10012],[10014],[10010],[10006,10043,10039],[10005,10045,10001],[10002,10008,10041],[10001,10002],[10004,10005,10020],[10006,10022,10025],[10006,10011],[10005,10026,10008],[10005,10012],[10008,10013,10038]]),
([cw40,cw28,cw2,cw0,cw1,cw3],[[10001,10002],[10006,9,42],[10005,10012],[10014],[10010],[10006,10043,10044],[10005,10045,10046],[10002,10008,10041],[10001,10002],[10012,10005],[10006,10022,10007],[10006,10028,10013],[10005,10026,10008],[10005,10012],[10008,10013,10038]]),
([cw40,cw5,cw2,cw0,cw1,cw20],[[10001,10002],[10004,10011],[10030,10003,10012],[10014],[10010],[10000,10004,10039],[10001,10003,10040],[10002,10008,10041],[10001,10002],[10004,10015,10003],[10007,10008],[10004,10011],[10008,10007],[10003,10012],[10008,10013,10038]]),
([cw116,cw5,cw2,cw0,cw1,cw20],[[10001,10002],[10004,10011],[10003,10030],[10014],[10010],[10000,10004,10039],[10030,10003],[10002,10008,10041],[10001,10002],[10004,10030,10051],[10007,10008],[10004,10011],[10030,10007,10008],[10003,10030],[10008,10013,10038]]),
([cw36,cw67,cw5,cw2,cw1,cw3],[[10005,4],[10005,10046,10045],[10004],[10005,10057,10032],[10005,10058,10035],[10040,10003,10001],[10020,10059,10003],[10032,10003,10008],[10003,10012],[10020,10060,10061],[10002,10001],[10001,10002],[10020,10022,10032],[10020,10021,10035],[10032,10033,10035]]),
([cw36,cw29,cw2,cw0,cw1,cw3],[[10000,10001],[10004],[10005],[10014,10024],[10009,10021],[10006,10001,10000],[10001,10003,10040],[10002,10001],[10001,10002],[10003,10006,10020],[10006,10022,10056],[10006,10021,10009],[10012,10003],[10003,10009,10035],[10009,10033,10038]]),
([cw36,cw5,cw2,cw1,cw19,cw3],[[10000,10001],[10004],[10007,10008],[10005,10003,5],[10009,10010],[10006,10043,10044],[10002,10008,10041],[10001,10003,10040],[10001,10010,10042],[10006,10022,10007],[10003,10006,10020],[10006,10010,10009],[10008,10007],[10008,10033,10010],[10003,10009,10010]]),
([cw56,cw29,cw2,cw0,cw3],[[10063,10014,10001,10036],[10006,10014,10004,10024],[4],[10009,13,10013],[10006,10063,10004,10001],[10005,10001,10034,10063],[10009,10001,10037,10002],[10012,10004,10005,10006],[10009,10006,10021,10011],[10013,10005,10009,10012]]),
([cw120,cw5,cw2,cw0,cw1,cw3],[[10000,10001],[10011,10004],[10003,10012,10005],[10007,10008],[10010,10009,10013],[10000,10004,10039],[10005,10045,10046],[10002,10008,10041],[10001,10002],[10004,10005,10059],[10007,10008],[10004,10011],[10005,10026,10008],[10005,10009,10035],[10008,10033,10009]]),
([cw126,cw5,cw2,cw0,cw1,cw3],[[10000,10001],[10006,10011],[10017],[10007,10014],[10009,10021],[10006,10043,10044],[10005,10045,10046],[10002,10001],[10001,10002],[10003,10005],[10006,10022,10007],[10006,10011],[10005,10007,10032],[10005,10009,10035],[10007,10033,10009]]),
([cw67,cw5,cw30,cw2,cw1,cw3],[[10040,10003,10001],[10017],[10003,10004,10015],[10032,10003,10008],[10003,10012],[10005,10045,10046],[10000,10004,10039],[10002,10001],[10001,10002],[10020],[10005,4],[10005,30000,10035],[10032,10004,10011],[10004,10011],[10032,10033,10035]]),
([cw49,cw2,cw0,cw15,cw1,cw3],[[10006,10043,10039],[10005,10045,10001],[10001,34,33],[10002,10008,10041],[10001,10010,10042],[10004,10005,10020],[10006,10,2],[10006,10022,10025],[10006,10010,10029],[10005,30000,7],[10005,10026,10008],[10005,10030,10010],[10014],[10013],[10033,10010,10008]]),
([cw49,cw2,cw0,cw1,cw3,cw6],[[10006,10043,10039],[10005,10045,10001],[10002,10001],[10001,10002],[33,10001,34],[10004,10005,10020],[10006,10004],[10006,10011],[10006,10004],[10005,10003],[10005,10012],[10005,10003],[10033,10014,10013],[10008],[10010]]),
([cw41,cw29,cw2,cw0,cw1,cw3],[[10001,10000],[10006],[10003],[10014,4,41],[10013,10009],[10000,10004,10039],[10005,10000,10001],[10002,10001],[10001,10002],[10004,10005,10020],[10011,10004],[10004,10011],[10005,10026,10057],[10005,10030,10058],[10009,10033,10038]]),
([cw41,cw5,cw2,cw1,cw19,cw3],[[10001,10000],[10006],[10008,10007],[10003],[10010,10009],[10000,10004,10039],[10002,10008,10041],[10005,10045,10046],[10001,10010,10042],[10007,10008],[10004,10005,10020],[10004,10010,10029],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw128,cw5,cw2,cw0,cw1,cw3],[[10001,10000],[10006,10004,10011],[10005,10012],[10008,10007],[10013,10009],[10000,10004,10039],[10005,10045,10046],[10002,10008,10041],[10001,10002],[10004,10005,10020],[10007,10008],[10004,10011],[10005,10026,10008],[10005,10009,10012],[10008,10033,10009]]),
([cw133,cw5,cw2,cw1,cw19,cw3],[[10001,10000],[10006],[10008,10007],[10003],[10010,10009],[10000,10004,10039],[10002,10008,10041],[10005,10045,10046],[10001,10010,10042],[10007,10008],[10004,10005,10020],[10004,10010,10029],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw137,cw5,cw2,cw0,cw1,cw3],[[10001,10000],[10004,10006],[10017,10012],[10008,10007],[10021,10009],[10006,10043,10044],[10001,10000],[10002,10008,10041],[10001,10002],[10004,10006],[10006,10022,10025],[10006,10011],[10008,10007],[10030,10012,10017],[10008,10033,10009]]),
([cw140,cw5,cw2,cw0,cw1,cw3],[[33,10001,0],[10006,10004],[10005,10003],[2,10014,10008],[2,10013,10010],[10006,10043,10044],[10005,10045,10046],[10002,10001],[10001,10002],[10004,10005,10020],[10006,10004],[10006,10011],[10005,10003],[10005,10012],[10033,10014,10013]]),
([cw141,cw29,cw2,cw0,cw1,cw3],[[10001],[10006],[10003,10005],[10014,10024],[10009,10021],[10000,10004,10039],[10005,10003],[10014,10000,10063],[10000,10054,10009],[10004,10005,10003],[10011,10004],[10004,10011],[10005,10026,10003],[10005,10030,10035],[10009,10033,10038]]),
([cw142,cw29,cw2,cw0,cw1,cw3],[[10000],[10004,10006],[10005],[10014,4,30],[10013,10009],[10006,10004],[10001,10003,10040],[10002,10001],[10001,10002],[10004,10006],[10006,10022,10004],[10006,10011],[10034,10003],[10003,10009,10034],[10009,10033,10038]]),
([cw148,cw28,cw2,cw0,cw1,cw3],[[10001],[10006,10016],[10005,10017],[10014],[10010,10013],[10006,10043,10044],[10005,10045,10046],[10002,10008,10041],[10009,10010],[10012,10005],[10006,10008,10007],[10006,10010,10009],[10005,10007,10008],[10005,10030,10010],[10008,10013,10010]]),
([cw149,cw28,cw2,cw0,cw1,cw3],[[10002],[10006,9,8],[10005,10012],[10008,10014],[10009],[10006,10043,10044],[10005,10045,10046],[10014,10008],[10001,10010,10042],[10012,10005],[10006,10022,10007],[10006,10010,10027],[10005,10026,10008],[10005,10012],[10008,10014]]),
([cw28,cw2,cw0,cw15,cw1,cw3],[[10006,10043,10044],[10005,10045,10046],[10001,30000,33],[10002,10008,10041],[10001,10010,10042],[10012,10005],[10006,9,42],[10006,10022,10007],[10006,10010,10009],[10005,30000,10],[10005,10026,10008],[10005,10030,10010],[10014],[10013],[10033,10010,10008]]),
([cw28,cw2,cw0,cw1,cw191,cw3],[[10006,10019],[10005,10023],[33,10008],[10002],[10001,10010,10009],[10012,10005],[10006,10008,10007],[10006,10019],[10006,10010,10009],[10005,10007,10008],[10005,10023],[10005,10030,10010],[10014],[10008,10013,10010],[10009,10010]]),
([cw28,cw2,cw0,cw1,cw3,cw214],[[10006,10019],[10005,10023],[10002,10008,10014],[10052,10002,10010],[10001],[10012,10005],[10006,10022,10007],[10006,10010,10027],[10006,10019],[10005,10026,10008],[10005,10012],[10005,10023],[10008,10014],[30000,10008],[10009]]),
([cw28,cw2,cw0,cw1,cw3,cw6],[[10006,10043,10044],[10005,10045,10046],[10002,10001],[10001,10002],[33,10001,30000],[10012,10005],[10006,10016],[10006,10028,10013],[10006,10016],[10005,10017],[10005,10012],[10005,10017],[10033,10014,10013],[10008],[10010]]),
([cw29,cw30,cw2,cw0,cw1,cw3],[[10001,30000,33],[10000,10004,10039],[10001,10003,10040],[10002,10001],[10001,10002],[10006],[10005],[10014,4,41],[10009,30000,13],[10015,10003,10004],[10011,10004],[10004,10011],[10012,10003],[10003,10009,10035],[10009,10033,10038]]),
([cw29,cw2,cw168,cw0,cw1,cw3],[[33,10004],[10000],[10005,10003],[10002,10001],[10001,10002],[10006],[10004,10005,10003],[10011,10004],[10004,10011],[10012,10005],[10014,10036],[10009,10037],[10005,10026,10003],[10005,10030,10035],[10009,10033,10038]]),
([cw29,cw2,cw0,cw179,cw1,cw3],[[10006,10004],[10064,10000,10003],[10001],[10014,10000,10063],[10000,10037,10009],[10004,10006],[30000,10006],[10006,10022,10004],[10006,10011],[10005],[10034,10003],[10003,10009,10034],[10014,10036],[10013,10009],[10009,10033,10038]]),
([cw29,cw2,cw0,cw24,cw1,cw3],[[10006,10001,10000],[10005,10000,10001],[33,10001,30000],[10002,10001],[10001,10002],[10015,10006,10005],[10004],[10006,10022,10056],[10006,10021,10009],[10003],[10005,10026,10057],[10005,10030,10058],[10014,10024],[10013,10009],[10009,10033,10038]]),
([cw5,cw30,cw2,cw1,cw19,cw3],[[10001,40,30000],[10000,10004,10039],[10002,10008,10041],[10001,10003,10040],[10001,10010,10042],[10006],[10008,13,5],[10005],[10010,30000,6],[10007,10008],[10004,10015,10003],[10004,10010,10029],[10008,10007],[10008,10033,10010],[10003,10009,10010]]),
([cw5,cw156,cw2,cw0,cw1,cw3],[[10001,10002],[10000,10004,10039],[10001,10003,10040],[10002,10008,10041],[10001,10002],[10004,10011],[10003,10012],[10008,10014,2],[10013,2,10010],[10004,10015,10003],[10007,10008],[10004,10011],[10008,10007],[10030,10012,10003],[10008,10013,10038]]),
([cw5,cw158,cw2,cw1,cw19,cw3],[[10001,40,30000],[10000,10004,10039],[10002,10008,10041],[10001,10003,10040],[10001,10010,10042],[10006],[10008,13,5],[10005],[10010,30000,6],[10007,10008],[10015,10003,10004],[10004,10010,10029],[10008,10007],[10008,10033,10010],[10003,10009,10010]]),
([cw5,cw2,cw162,cw0,cw1,cw3],[[10006,10043,10044],[10000,10001],[10005,10045,10046],[10002,10001],[10001,10002],[10006,10004],[10004,10005,10020],[10006,10022,10004],[10006,10011],[10005,10003,10017],[10007,10014],[10009,10013],[10005,10007,10032],[10005,10009,10035],[10007,10033,10009]]),
([cw5,cw2,cw0,cw180,cw1,cw3],[[10006,10043,10044],[10005,10045,10046],[10002,10001],[10002,10008,10041],[10001,10002],[10011,10005,10006],[10011,10006],[10006,10022,10007],[10006,10011],[10012,10005],[10005,10026,10008],[10005,10012],[10014,10008],[10010,10013,10021],[10008,10013,10038]]),
([cw5,cw2,cw0,cw183,cw1,cw3],[[10006,10043,10044],[10005,10045,10046],[33,10001,0],[10002,10001],[10001,10002],[10015,10020],[10006,10016],[10006,10016],[10006,10021,10013],[10005,10017],[10005,10017],[10005,10018],[10014,10024],[10013,10021],[10033,10038]]),
([cw5,cw2,cw0,cw15,cw1,cw20],[[10000,10004,10039],[10030,10003],[10001,34,30000],[10002,10008,10041],[10001,10010,10042],[10004,10030,10051],[10004,10,2],[10007,10008],[10004,10010,10006],[10030,30000,7],[10030,10007,10008],[10003,10030],[10014],[10013],[10008,10033,10010]]),
([cw5,cw2,cw0,cw187,cw1,cw20],[[10000,10004,10039],[10030,10003],[10001,34,30000],[10002,10008,10041],[10001,10010,10042],[10004,10030,10051],[10004,10,2],[10007,10008],[10004,10010,10006],[10030,30000,7],[10030,10007,10008],[10003,10030],[10014],[10013],[10033,10010,10008]]),
([cw5,cw2,cw0,cw1,cw189,cw3],[[10000,10004,10039],[10005,10045,10046],[10002,10008,10041],[10001,10000],[10001,10010,10042],[10004,10005,10020],[10007,10008],[10006,2,10004],[10004,10010,10029],[10005,10026,10008],[10005,5,10003],[10005,10030,10010],[10008,10007],[10008,10033,10010],[10010,10009]]),
([cw5,cw2,cw0,cw1,cw193,cw3],[[10000,10004,10039],[10001,10003,10040],[10002,10008,10041],[10001,0,33],[10001,10010,10042],[10004,10015,10003],[10007,10008],[10004,5,10006],[10004,10010,10029],[10008,10007],[10003,5,10005],[10003,10009,10010],[10008,2,10014],[10008,10033,10010],[10010,2,10013]]),
([cw5,cw2,cw0,cw1,cw3,cw222],[[10006,10043,10044],[10001,10000],[10002,10001],[10001,10002],[33,10001,0],[10011,10006],[10006,10022,10007],[10006,10011],[2,10006,10004],[10026,10017,10007],[10030,10012,10017],[10005],[10007,10033,10009],[5,10007,10008],[10010]]),
([cw5,cw2,cw0,cw1,cw93,cw17],[[10006,10043,10044],[10001,10000],[10002,10001],[10000,10001],[10001,10000],[10004,10006],[10006,10022,10004],[10006,10004],[10004,10006],[10012,10007,10014],[10030,10012,10009],[10005],[10007,10033,10008],[5,10007,10013],[0,10009,10010]]),
([cw5,cw2,cw0,cw1,cw20,cw6],[[10000,10004,10039],[10001,10003,10040],[10002,10001],[10001,10002],[30000,10001,34],[10004,10015,10003],[10011,10004],[10004,10011],[2,10004,10],[10012,10003],[10003,10012],[10030,10003,30000],[10033,10014,10013],[10008],[2,10013,10010]]),
([cw5,cw2,cw0,cw1,cw20,cw224],[[10000,10004,10039],[10030,10003],[10002,10001],[10001,10002],[30000,10001,34],[10004,10030,10051],[10011,10004],[10004,10011],[2,10004,10],[10030,10003],[10003,10030],[7,10030,30000],[10033,10014,10013],[10008],[10010]]),
([cw5,cw2,cw0,cw1,cw79,cw17],[[10006,10043,10044],[10001,10000],[10002,10001],[10000,10001],[10001,10000],[10011,10006],[10006,10022,10007],[10006,10011],[10028,10006,10021],[10012,10007,10062],[10030,10012,10009],[10005],[10007,10033,10008],[5,10007,10021],[2,10009,10010]]),
([cw5,cw2,cw85,cw1,cw3,cw17],[[10006,10043,10044],[10002,10001],[10002,10008,10041],[10001,10002],[10005,10045,10046],[10011,10006],[10006,10022,10007],[10006,10011],[2,10005],[10012,10008,10014],[10030,10012,10009],[0,10005,10003],[10008,10033,10009],[10005,10026,10008],[10058]]),
([cw5,cw2,cw69,cw1,cw3,cw17],[[10006,10043,10044],[10002,10001],[10002,10001],[10001,10002],[10001,10000],[10011,10006],[10006,10022,10007],[10006,10011],[2,10006,10017],[10012,10007,10008],[10030,10012,10009],[2,10017],[10007,10033,10009],[10026,10007,10017],[10010]]),
([cw5,cw2,cw24,cw1,cw19,cw3],[[10006,10043,10044],[30000,10001,40],[10002,10008,10041],[10005,10045,10046],[10001,10010,10042],[10004],[10006,10022,10007],[10015,10006,10005],[10006,10010,10009],[5,10008,13],[2,10005],[10048,30000,10010],[10005,10026,10008],[10008,10033,10010],[10005,10030,10010]]),
([cw5,cw2,cw1,cw19,cw209,cw3],[[10006,10043,10044],[10002,10008,10041],[10005,10045,10046],[30000,10001,40],[10001,10010,10042],[10006,10022,10007],[10015,10006,10005],[10004],[10006,10010,10009],[10005,10026,10008],[5,10008,13],[10008,10033,10010],[10003],[10005,10030,10010],[6,10010,30000]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C5x0 : levelOK true f20_T f20_t 4 (f20_D4.map Prod.fst) ((f20_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C5x1 : levelOK true f20_T f20_t 4 (f20_D4.map Prod.fst) ((f20_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C5x2 : levelOK true f20_T f20_t 4 (f20_D4.map Prod.fst) ((f20_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C5x3 : levelOK true f20_T f20_t 4 (f20_D4.map Prod.fst) ((f20_D5.drop (3*16)).take 16) = true := by decide +kernel
theorem f20_I5 : LevelN true f20_T 5 f20_D5 := levelStep f20_B f20_W f20_I4 (chunks 16 f20_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f20_C5x0
  · exact f20_C5x1
  · exact f20_C5x2
  · exact f20_C5x3
))
noncomputable def f20_D6 : List StD := [
([cw99,cw5,cw2,cw0,cw1,cw3,cw17],[[10000,10001],[10004],[30000],[10007,10008],[10],[9],[10006,10043,10044],[10001,10000],[10002,10008,10041],[10001,10002],[10001,10000],[10011,10006],[10006,10022,10007],[10006,10011],[2,10006,10],[10008,10007],[10030,10012,10009],[10003],[10008,10033,10009],[10008,10007],[10013]]),
([cw100,cw5,cw2,cw0,cw1,cw3,cw17],[[10000,10001],[10006,10004],[13],[10008],[30000],[4],[10006,10043,10044],[10001,10000],[10002,10001],[10001,10002],[10001,10000],[10004,10006],[10006,10022,10004],[10006,10011],[10004,10006],[10012,10007,10014],[10030,10012,10009],[10005],[10007,10033,10009],[5,10007,13],[10010]]),
([cw55,cw56,cw5,cw2,cw0,cw1,cw3],[[2,30000,5],[10000,10001],[10006],[10012,10005],[10007,4,5],[10010],[10000,10001],[10011,9,2],[10003],[10008],[10009,10013],[10000,10001],[10005,10045,10046],[10002,10001],[10001,10002],[10011,10005,10012],[10007,10],[10009,10011,10029],[10005,10007,10032],[10005,10009,10035],[10007,10033,10009]]),
([cw55,cw5,cw2,cw0,cw1,cw3,cw17],[[10000,10001],[10006],[10012,30000,7],[10007,10008],[10],[2,9],[10000,10001],[10001,10000],[10002,10008,10041],[10001,10002],[10001,10000],[10011,10015,10012],[10007,10008],[10009,10011,10047],[2,10011,9],[10008,10007],[10048,10012,10009],[10005],[10008,10033,10009],[10008,10007],[10013]]),
([cw55,cw5,cw0,cw24,cw1,cw3],[[10000,10006,10001,10019],[10015,2,10006,7],[2,9,10004],[10007,10006,10008,10016],[2,9],[10005,10001,10023,10000],[35,9,30000],[10014,10002,10008,10001],[10009,10001,10027,10002],[2],[10008,10005,10007,10017],[10013,10005,10009,10015],[10014,10011,10008,9,13],[10013,6,10009,10011],[10009,10008,10013,10014]]),
([cw66,cw5,cw2,cw0,cw1,cw3],[[10002,33,10001,0],[10011,2,10006,7],[10012,6,10005,2],[10014,5,10008,4],[9],[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10008,10001],[10013,10001,10037,10002],[10012,10011,10005,10006],[10007,10006,10008,10016],[10013,10006,9,10011],[10008,10005,10007,10017],[10013,10005,10,10012],[30000,10008,10013,10014]]),
([cw35,cw36,cw5,cw2,cw0,cw1,cw3],[[2,10],[10002,10001],[10006,10016],[10012,10003],[10008],[10013],[10000,10001],[10004],[10005],[10014,10024],[10009,10010],[10006,10043,10044],[10001,10003,10040],[10002,10001],[10001,10010,10042],[10003,10006,10020],[10006,10016],[10006,10010,10009],[10012,10003],[10003,10009,10010],[10010,10014,10038]]),
([cw35,cw41,cw5,cw2,cw0,cw1,cw3],[[5,13],[10002,10001],[10011,10004],[10005,10017],[10008],[10013],[10001,10000],[10006],[10003],[10014,4,5],[10010,10009],[10000,10004,10039],[10005,10045,10046],[10002,10001],[10001,10010,10042],[10004,10005,10020],[10011,10004],[10004,10010,10029],[10005,10017],[10005,10030,10010],[10010,10014,10038]]),
([cw35,cw5,cw30,cw2,cw0,cw1,cw3],[[10002,10001],[2,13,5],[10011,10004],[10012,10003],[10008],[10013],[10001,31,30000],[10000,10004,10039],[10001,10003,10040],[10002,10001],[10001,10010,10042],[10006],[10005],[10014,4,5],[10010,30000,6],[10015,10003,10004],[10011,10004],[10004,10010,10029],[10012,10003],[10003,10009,10010],[10010,10014,10038]]),
([cw35,cw5,cw2,cw0,cw24,cw1,cw3],[[10002,10001],[10006,10016],[10005,10017],[5,9,13],[10008],[10013],[10006,10043,10044],[10005,10045,10046],[30000,10001,31],[10002,10001],[10001,10010,10042],[10015,10006,10005],[10004],[10006,10016],[10006,10010,10009],[10003],[10005,10017],[10005,10030,10010],[10014,10024],[6,10010,30000],[10010,10014,10038]]),
([cw48,cw2,cw0,cw1,cw3],[[33,10000,40,10001],[33,10001,40,10000],[5,10008,10014],[6,10010,10009],[30000,10003,10004,10005,10006],[5,10008,10007],[6,10010,10009],[5,10007,10008],[6,10009,10010],[5,10014,10008]]),
([cw107,cw5,cw0,cw1,cw3],[[2,10019,10006],[2,10006,10004],[2,10004,10006],[2,10011,10006],[40,10001,10000],[5,10008,10014],[6,10010,10009],[5,10007,10008],[6,10009,10010],[5,10014,10008]]),
([cw110,cw5,cw2,cw1,cw3],[[7,10023,10005],[7,10005,10003],[5,10007,10008],[6,10009,10010],[10,10006,10019],[5,10008,10014],[6,10010,10009],[5,10008,10007],[6,10010,10009],[5,10014,10008]]),
([cw40,cw36,cw5,cw2,cw0,cw1,cw3],[[2,10],[10001,10002],[10006,9,2],[10003,10012],[10014],[10010],[10000,10001],[10004],[10005],[10007,10008],[10013,10021],[10006,10043,10044],[10001,10003,10040],[10002,10008,10041],[10001,10002],[10003,10006,10020],[10006,10022,10007],[10006,10021,10013],[10008,10007],[10003,10012],[10008,10013,10038]]),
([cw40,cw41,cw5,cw2,cw0,cw1,cw3],[[4,30000,7],[10001,10002],[10004,10011],[10005,10018],[10014],[10010],[10001,10000],[10006],[10003],[10008,10007],[10013,10031],[10000,10004,10039],[10005,10045,10046],[10002,10008,10041],[10001,10002],[10004,10005,10020],[10007,10008],[10004,10011],[10005,10026,10008],[10005,10018],[10008,10013,10038]]),
([cw40,cw5,cw30,cw2,cw0,cw1,cw3],[[10001,10002],[2,30000,4],[10004,10011],[10003,10012],[10014],[10010],[10001,32,30000],[10000,10004,10039],[10001,10003,10040],[10002,10008,10041],[10001,10002],[10006],[10005],[10008,4,5],[10013,30000,6],[10015,10003,10004],[10007,10008],[10004,10011],[10008,10007],[10003,10012],[10008,10013,10038]]),
([cw40,cw5,cw2,cw0,cw24,cw1,cw3],[[10001,10002],[10006,9,2],[10005,10018],[4,9,30000],[10014],[10010],[10006,10043,10044],[10005,10045,10046],[30000,10001,32],[10002,10008,10041],[10001,10002],[10015,10006,10005],[10004],[10006,10022,10007],[10006,10021,10013],[10003],[10005,10026,10008],[10005,10018],[5,10008,4],[10013,10021],[10008,10013,10038]]),
([cw117,cw2,cw0,cw1,cw3],[[10,10006,10019],[7,10023,10005],[13,10014,10008],[6,10010,10009],[7,10005,10003],[10,10006,10004],[6,10010,10009],[7,10003,10005],[6,10009,10010],[6,10013,10010]]),
([cw36,cw5,cw2,cw0,cw15,cw1,cw3],[[10000,10001],[10004],[10005],[2,10],[10007,10008],[10009,10010],[10006,10043,10044],[10001,10003,10040],[10001,11,30000],[10002,10008,10041],[10001,10010,10042],[10003,10006,10020],[10006,9,2],[10006,10022,10007],[10006,10010,10009],[10003,30000,7],[10008,10007],[10003,10009,10010],[10014],[10013],[10033,10010,10008]]),
([cw36,cw5,cw2,cw0,cw1,cw3,cw6],[[10000,10001],[10004],[10005],[10014,10024],[10013,10021],[2,4,10],[10006,10043,10044],[10001,10003,10040],[10002,10001],[10001,10002],[30000,10001,11],[10003,10006,10020],[10006,10016],[10006,10021,10013],[10006,10016],[10012,10003],[10003,10012],[7,10003,30000],[10033,10014,10013],[10008],[10010]]),
([cw118,cw5,cw0,cw1,cw3],[[2,10019,10006],[2,10006,10004],[2,10004,10006],[2,10011,10006],[7,10023,10005],[13,10014,10008],[6,10010,10009],[7,10003,10005],[6,10009,10010],[6,10013,10010]]),
([cw56,cw5,cw2,cw0,cw1,cw3,cw17],[[10000,10001],[10006,10004],[13],[10008],[10009,30000,6],[5,4],[10006,10043,10044],[10001,10000],[10002,10001],[10001,10002],[10001,10000],[10004,10006],[10006,10022,10004],[10006,10011],[10004,10006],[10012,10007,10049],[10030,10012,10009],[10005],[10007,10033,10009],[5,10007,4],[10010]]),
([cw56,cw5,cw2,cw0,cw3,cw6],[[10000,10014,10001,10036],[10006,10014,10004,10024],[4],[10033,5,10014,6],[5,4,10008],[10006,10000,10019,10001],[10005,10001,10023,10000],[10033,10001,10037,10002],[39,4,30000],[10012,10004,10005,10006],[10033,10006,10021,10011],[10007,10006,4,10],[10013,10005,10033,10012],[7,10005,10007,10012],[5]]),
([cw121,cw5,cw2,cw0,cw3],[[5,10008,10014],[5,10008,10007],[5,10007,10008],[5,10014,10008],[10,10006,10019],[7,10023,10005],[6,10010,10009],[7,10005,10003],[6,10010,10009],[6,10009,10010]]),
([cw67,cw5,cw2,cw0,cw1,cw3],[[10000,33,10001,0],[10006,2,10004,9],[4],[10007,4,10014],[10009,6,10013,5],[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10007,10001],[10009,10001,10027,10002],[30000,10004,10005,10006],[10007,10006,10024,10004],[10009,10006,10021,10011],[10014,10005,10007,4],[10013,10005,10009,13],[10009,10007,10013,10014]]),
([cw49,cw2,cw0,cw1,cw3],[[2,10004,10006],[7,10003,10005],[33,10002,34,10001],[33,10001,34,10002],[1,2,10006,10004],[2,10004,10006],[2,10011,10006],[7,10003,10005],[7,10012,10005],[30000,10010,10008,10013,10014]]),
([cw41,cw5,cw2,cw0,cw15,cw1,cw3],[[10001,10000],[10006],[10003],[5,30000,7],[10008,10007],[10010,10009],[10000,10004,10039],[10005,10045,10046],[10001,3,30000],[10002,10008,10041],[10001,10010,10042],[10004,10005,10020],[10004,9,2],[10007,10008],[10004,10010,10029],[10005,30000,7],[10005,10026,10008],[10005,10030,10010],[10014],[10013],[10033,10010,10008]]),
([cw41,cw5,cw2,cw0,cw1,cw3,cw6],[[10001,10000],[10006],[10003],[10014,4,5],[10013,10031],[7,4,30000],[10000,10004,10039],[10005,10045,10046],[10002,10001],[10001,10002],[30000,10001,3],[10004,10005,10020],[10011,10004],[10004,10011],[2,10004,9],[10005,10017],[10005,10018],[10005,10017],[10033,10014,10013],[10008],[10010]]),
([cw138,cw5,cw2,cw0,cw3],[[5,10008,10014],[2,10004,10006],[5,10007,10008],[5,10014,10008],[2,10019,10006],[7,10023,10005],[34,10001,10002],[2,10006,10004],[2,10011,10006],[7,10012,10005]]),
([cw139,cw5,cw2,cw0,cw1],[[6,10010,10009],[2,10011,10006],[6,10009,10010],[6,10013,10010],[2,10019,10006],[7,10023,10005],[13,10014,10008],[2,10006,10004],[2,10004,10006],[7,10003,10005]]),
([cw151,cw2,cw0,cw1,cw3],[[9,10006,10019],[10,10023,10005],[13,10014,10008],[6,10010,10009],[9,10004,10006],[9,10006,10004],[6,10010,10009],[10,10003,10005],[6,10009,10010],[6,10013,10010]]),
([cw28,cw2,cw0,cw1,cw3],[[8,9],[8,10,10005],[33,10002,30000,10008,10001],[33,10001,30000,10010,10002],[9,10,10012],[9,10006,10016],[9,10006,30000,10009],[10,10017,10005],[10,10012,10005],[30000,10010,10008,10013,10014]]),
([cw152,cw2,cw0,cw1,cw3],[[10,10006,10004],[7,10003,10005],[4,10014,10008],[13,10010,10009],[7,10005,10003],[4,10014,10008],[10,10006,10011],[4,10008,7,10005],[7,10012,10005],[4,10008,10014]]),
([cw153,cw2,cw0,cw1,cw3],[[9,10006,10004],[10,10023,10005],[4,10014,10008],[13,10010,10009],[9,10004,10006],[4,10014,10008],[9,10006,13,10009],[4,10008,10,10005],[10,10012,10005],[4,10008,10014]]),
([cw29,cw2,cw0,cw1,cw3],[[33,10000,30000,10004,10001],[33,10001,30000,10003,10000],[4,10014,10036],[13,10037,10009],[30000,10003,10004,10005,10006],[4,10014,10024],[13,10021,10009],[4,10014,30000,10005],[13,10009,10013],[4,13,10009]]),
([cw5,cw30,cw2,cw0,cw15,cw1,cw3],[[10001,29,30000],[10000,10004,10039],[10001,10003,10040],[10001,1,30000],[10002,10008,10041],[10001,10010,10042],[10006],[10005],[2,30000,5],[10008,4,5],[10010,30000,6],[10015,10003,10004],[10004,9,2],[10007,10008],[10004,10010,10029],[10003,30000,7],[10008,10007],[10003,10009,10010],[10014],[10013],[10033,10010,10008]]),
([cw5,cw30,cw2,cw0,cw1,cw3,cw6],[[10001,30,30000],[10000,10004,10039],[10001,10003,10040],[10002,10001],[10001,10002],[30000,10001,1],[10006],[10005],[10014,4,5],[10013,30000,6],[2,4,30000],[10015,10003,10004],[10011,10004],[10004,10011],[2,10004,9],[10012,10003],[10003,10012],[7,10003,30000],[10033,10014,10013],[10008],[10010]]),
([cw5,cw18,cw2,cw0,cw1,cw3,cw17],[[10000,10001],[10006,10043,10044],[10001,10000],[10002,10001],[10001,10002],[10001,10000],[10004],[10012,30000,7],[10008],[10009,30000,6],[2,30000],[10011,10006],[10022,10007,10006],[10006,10011],[2,10006,9],[10012,10007,10014],[10030,10012,10009],[10005],[10007,10033,10009],[5,10007,4],[10010]]),
([cw5,cw50,cw2,cw0,cw1,cw3,cw17],[[10001,10002],[10000,10004,10039],[10001,10000],[10002,10008,10041],[10001,10002],[10001,10000],[10006],[10012,10018],[10008,10024],[10009,7,6],[9],[10004,10018,10012],[10007,10008],[10004,10,10009],[10,2],[10008,10007],[10030,10012,10009],[10003],[10008,10033,10009],[10008,10007],[10013]]),
([cw5,cw2,cw0,cw85,cw1,cw3],[[10006,10000,10019,10001],[10005,10001,10023,10000],[33,10002,0,10001],[10014,10002,10008,10001],[10009,10001,10027,10002],[2,10006,10011],[2,10006,10011],[10007,10006,10008,10016],[10009,10006,2,10011],[2],[10008,10005,10007,10017],[10013,10005,10009,30000,10],[10014,5,10008,4],[10013,6,10009,9],[10009,10008,10013,10014]]),
([cw5,cw2,cw0,cw177,cw1,cw3],[[10006,10000,10019,10001],[10005,10001,10023,10000],[33,10001,0,10000],[10014,10002,10007,10001],[10009,10001,10010,10002],[2,10006,10004],[2,10006,10004],[10007,10006,2,10004],[10009,10006,10010,10,2],[2],[10014,10005,10007,4],[10010,10005,10009,10018],[10014,4,10007],[10013,6,10010,13],[10010,10007,10013,10014]]),
([cw5,cw2,cw0,cw178,cw1,cw3],[[10006,10000,10019,10001],[10012,10001,10034,10000],[33,10001,0,10000],[40,10002,10001],[10009,10001,10027,10002],[10012,10004,10018,10006],[2,10004,9,10006],[10007,10006,10008,10004],[10009,10006,10021,10011],[4],[10008,10012,10007,4],[10013,6,10009],[10008,4,10007],[10013,5,10009,6],[10009,10008,10013,4,6]]),
([cw5,cw2,cw0,cw69,cw1,cw3],[[10006,10000,10019,10001],[10017,10001,36,10000],[33,10002,0,10001],[10014,10002,10007,10001],[10009,10001,10010,10002],[2,10006,10011],[2,10006,10011],[10007,10006,2,10016],[10009,10006,10010,10011],[2],[10014,5,10007],[10010,10017,10009,30000,10],[10014,5,10007],[10010,6,10009,30000],[10010,10007,10013,10014]]),
([cw5,cw2,cw0,cw60,cw1,cw3],[[10006,10000,10019,10001],[10018,10001,38,10000],[33,10001,0,10000],[10014,10002,10008,10001],[10009,10001,10027,10002],[2,10006,10004],[2,10006,10004],[10007,10006,10008,10004],[10009,10006,2,6,10028],[2],[10008,10018,10007,13],[10013,6,10009],[10008,5,10007,4],[10013,6,10009],[10009,10008,10013,10014]]),
([cw5,cw2,cw0,cw24,cw15,cw1,cw3],[[10006,10043,10044],[10005,10045,10046],[30000,10001,29],[10001,8,30000],[10002,10008,10041],[10001,10010,10042],[10015,10006,10005],[10004],[10006,9,2],[10006,10022,10007],[10006,10010,10009],[10003],[10005,30000,7],[10005,10026,10008],[10005,10030,10010],[5,9,30000],[5,10008,4],[6,10010,30000],[10014],[10013],[10033,10010,10008]]),
([cw5,cw2,cw0,cw24,cw1,cw3,cw6],[[10006,10043,10044],[10005,10045,10046],[30000,10001,30],[10002,10001],[10001,10002],[30000,10001,8],[10015,10006,10005],[10004],[10006,10016],[10006,10021,10013],[10006,10016],[10003],[10005,10017],[10005,10018],[10005,10017],[10014,10024],[10013,10021],[30000,4,9],[10033,10014,10013],[10008],[10010]]),
([cw5,cw2,cw0,cw76,cw1,cw3,cw17],[[10006,10043,10044],[10001,10000],[10001,10000],[10002,10008,10041],[10001,10002],[10001,10000],[10004,10006],[10006,10016],[10006,10008,10025],[10006,10011],[10004,10006],[10012,6,7],[10008,13,10012],[10030,10012,10009],[10005],[10007],[10009,10031],[4],[10008,10031,10009],[13,5],[10010]]),
([cw5,cw2,cw0,cw1,cw19,cw3],[[10006,10000,10019,10001],[40,10001,10000],[5,10008,13],[33,10001,0,10000],[10009,10001,10010,10002],[30000,10004,10006],[10007,10006,10008,10004],[2,10004,9,10006],[10009,10006,10010,10011],[10008,5,10007],[5],[10010,6,10009],[5,10007,10008],[10010,10008,10031,6],[10010,4,10009,6]]),
([cw5,cw2,cw0,cw1,cw3,cw93],[[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10007,10001],[10013,10001,10037,10002],[33,10000,0,10001],[10012,10004,10005,10006],[10007,10006,10024,10004],[10013,10006,10021,10011],[2,10006,9,10004],[10014,10005,10007,5],[10013,10005,30000,10012,13],[6,10005,4,10012],[5,10014,10007],[5,10014,10007],[5]]),
([cw5,cw2,cw0,cw1,cw3,cw212],[[34,10000,10001],[10005,10001,10023,10000],[10014,10002,10008,10001],[10009,10001,10027,10002],[33,10001,0,10000],[10012,10004,10005,7],[10007,10011,10008,10004],[10009,10004,9,10011],[2,10004,9,10011],[10008,10005,10007,10017],[7,10012,10005],[2,10005,6,10012],[10009,10008,10031,10014],[5,10008,4,10007],[7]]),
([cw5,cw2,cw0,cw1,cw3,cw213],[[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10008,10001],[10013,10001,10037,10002],[33,10001,0,10000],[10003,10011,10005,10006],[10014,10006,10008,5],[10013,10006,9,10011],[2,10006,4,10011],[10008,10005,10,10003],[10013,10005,10031,10012],[7,10005,10,10003],[5,10014,10008],[2,10008,4,10014],[5]]),
([cw5,cw2,cw0,cw1,cw3,cw20],[[2,10004,10],[10012,10001,10003,10000],[10014,10002,10008,10001],[34,10001,10002],[33,10001,0,10002],[10003,10004,10018,7],[10007,10011,10008,10004],[2,10011,10004],[2,10011,10004],[10008,10012,10007,10003],[7,10012,10003],[7,10012,10003],[30000,10008,10014],[5,10008,4,10014],[2]]),
([cw5,cw2,cw0,cw1,cw3,cw79],[[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10007,10001],[10021,10001,37,10002],[33,10000,0,10001],[10003,10011,10005,10006],[10007,10006,10024,5],[2,10011,10006],[2,10011,10006],[10014,10005,10007,10003],[10021,10005,30000,10012,13],[7,10005,30000,10017],[5,10014,10007],[5,10014,10007],[2]]),
([cw5,cw2,cw0,cw1,cw3,cw21],[[10006,10000,10019,10001],[10005,10001,10023,10000],[10014,10002,10008,10001],[10031,10001,34,10002],[33,10001,0,10000],[10012,10004,10005,10006],[10014,10006,10008,10004],[10031,10006,10,10011],[2,10006,9,10016],[10008,10005,7,5,10026],[7,10012,10005],[4,10005,6,10012],[5,10014,10008],[5,10014,10008],[5]]),
([cw5,cw2,cw0,cw1,cw20],[[2,10004,10],[7,10003,10030],[34,10002,10001],[34,10001,10002],[2,7,10030],[2,10004,10011],[2,10011,10004],[7,10003,10030],[7,10030,10003],[30000,10010,10008,10013,10014]]),
([cw5,cw2,cw0,cw63,cw3],[[2,10004,10022],[7,10003,10026],[4,10014,10008],[13,10010,10009],[2,10022,10004],[2,10022,10011],[2,10011,10022],[4,10008,10007],[7,10012,10026],[4,10008,10014]]),
([cw5,cw2,cw0,cw46,cw3],[[10,10006,10019],[7,10023,10005],[4,10014,10008],[6,10010,10033],[7,10005,10003],[4,10007,10008],[6,10010,10033],[4,10008,10007],[6,10033,10010],[4,10008,10014]]),
([cw5,cw2,cw1,cw19,cw3],[[40,10000,10001],[5,10008,13],[40,10001,10000],[6,10010,10009],[5,10008,10007],[30000,10003,10004,10005,10006],[6,10010,10009],[5,10007,10008],[5,6,10033],[6,10009,10010]]),
([cw5,cw0,cw182,cw1,cw3],[[7,10023,10005],[9,10006,10019],[13,10014,10008],[6,10010,10013],[7,10005,10003],[7,10003,10005],[6,7,10030],[9,10006,10004],[6,10010,10013],[6,10013,10010]]),
([cw5,cw0,cw1,cw194,cw3],[[10,10023,10005],[5,10008,10050],[9,10006,10019],[6,10010,10009],[5,10007,10008],[9,10004,10006],[6,10009,10010],[5,10008,10007],[5,10050,10008],[6,10010,10009]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C6x0 : levelOK true f20_T f20_t 5 (f20_D5.map Prod.fst) ((f20_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C6x1 : levelOK true f20_T f20_t 5 (f20_D5.map Prod.fst) ((f20_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C6x2 : levelOK true f20_T f20_t 5 (f20_D5.map Prod.fst) ((f20_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C6x3 : levelOK true f20_T f20_t 5 (f20_D5.map Prod.fst) ((f20_D6.drop (3*16)).take 16) = true := by decide +kernel
theorem f20_I6 : LevelN true f20_T 6 f20_D6 := levelStep f20_B f20_W f20_I5 (chunks 16 f20_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f20_C6x0
  · exact f20_C6x1
  · exact f20_C6x2
  · exact f20_C6x3
))
noncomputable def f20_D7 : List StD := [
([cw55,cw5,cw2,cw0,cw1,cw3],[[2,0,19,10001],[2,10006],[2,30000,10005,7],[2,4,10008,5],[2,9],[2,10011,19,10001],[10,10005,19,10000],[19,10002,10001],[6,10009,19,10002],[2,30000,10005,10011],[2,13,10008,10011],[2,10011,6,10029],[10,10005,13,10007,10008,30000],[6,10013,30000,10009,10012,10],[6,10009,13,10013,10014]]),
([cw102,cw5,cw2,cw0,cw1,cw3],[[7,0,27,10000],[7,9,10006,2],[6],[7,4,10007,5],[7,26],[10,10006,10019],[7,10034,10012],[27,10002,10001],[6,10013,27,10002],[7,10018,10012],[10,10006,10004],[6,10013,10,10011],[7,13,10007,10012],[6,10010,7,10012,10035],[6,10010,13,10013,10014]]),
([cw35,cw5,cw2,cw0,cw1,cw3],[[5,0,13],[5,9,10004,2],[5,13],[5,10008],[4],[31,10000,10001],[31,10001,10000],[5,10036,10014],[6,10009,13,10010],[30000,10003,10004,10005,10006],[5,10024,10014],[6,10009,13,10010],[5,13],[6,10010,13,10009],[5,10014,6,10038]]),
([cw106,cw5,cw2,cw0,cw1,cw3],[[2,0,15,10002],[2,10006],[2,30000,10005,7],[2,4,10008],[2,13,10010],[2,10004,10016],[10,10005,15,10000],[4,10014,10007],[13,10010,10009],[2,10016,10004],[2,10004,4,10025],[2,13,10010],[4,10014,10007],[10,10005,13,10009,10010],[4,10007,10014]]),
([cw109,cw5,cw2,cw0,cw1,cw3],[[4,0,23,30000],[4,9,10006,2],[4,5],[4,10007],[4,13,10009],[10,10006,10019],[7,10003,10017],[4,10014,10008],[13,10010,10009],[7,10017,10003],[4,10014,10008],[10,10006,10011],[4,10008,7,10032],[7,13,10009],[4,10008,10014]]),
([cw40,cw5,cw2,cw0,cw1,cw3],[[4,0,32,10002],[4,9,10011,2],[4,30000,10012,7],[4,10014],[4,5],[32,10000,10001],[32,10001,10000],[4,32,10002],[6,10037,10013],[30000,10003,10004,10005,10006],[4,10007,10008],[6,10021,10013],[4,10008,10007],[6,10031,10013],[4,10008,6,10038]]),
([cw36,cw5,cw2,cw0,cw1,cw3],[[2,0,10],[2,10004],[2,8],[2,4,10008,5],[2,10],[2,10019,10006],[7,10012,10,10003],[11,10002,10001],[11,10001,10002],[2,10006,7,10020],[2,10016,10006],[2,10],[7,10012,10,10003],[7,10003,10,10012],[30000,10010,10008,10013,10014]]),
([cw56,cw5,cw2,cw0,cw1,cw3],[[5,0,24,10001],[5,9,10004,2],[4],[5,10008],[5,30000,10013,6],[24,10000,10001],[7,10005,24,10000],[5,10007,24,10001],[13,10009,24,10002],[7,10012,10,10005,10006],[5,10,10022,10007],[13,10009,10,10011,30000,10006],[5,10007,7,10032],[7,10005,30000,10009,10012,13],[5,30000,10033,10007]]),
([cw125,cw5,cw2,cw0,cw1,cw3],[[6,0,28,10002],[6,9,10011,2],[6,26],[6,4,10014,5],[6,10010],[28,10000,10001],[7,10005,28,10000],[13,10014,10008],[6,10027,10009],[7,10003,10,10005,10006],[13,10007,10008],[6,10,10011,10009],[7,10005,13,10007],[6,10009,7,10035],[6,10031,10009]]),
([cw41,cw5,cw2,cw0,cw1,cw3],[[3,10001,10000],[7,8],[2],[7,4,10007,5],[7,30000,10009,6],[2,3,10000,10001],[3,10001,10000],[3,10002,10001],[3,10001,10002],[2,10004,7,10005,10020],[2,10011,9,10004],[2,10004,9,10011],[7,10017,10005],[7,10018,10005],[30000,10010,10008,10013,10014]]),
([cw131,cw5,cw2,cw0,cw1,cw3],[[5,0,16,10000],[4],[5,10,10003],[2],[5,30000,10013,6],[2,10006,9,10019],[10,10023,10005],[5,10008,10024],[13,10009,16,10002],[2,10011,9,10006],[2,10006,4,10008,10025],[2,10006,9,10011],[5,10,10026],[10,10012,10005],[5,10024,10008]]),
([cw136,cw5,cw2,cw0,cw1,cw3],[[6,0,20,30000],[6,9,10011],[6,10,10012],[6,4,10014,5],[2],[2,10006,9,10019],[10,10023,10005],[13,10014,10008],[6,10010,10021],[2,10004,9,10006],[2,10006,9,10004],[2,10006,6,10010,10029],[10,10003,10005],[6,10,10030],[6,10021,10010]]),
([cw5,cw30,cw2,cw0,cw1,cw3],[[1,10001,2,30000],[1,10000,10001],[1,10001,10000],[1,10002,10001],[1,10001,10002],[2,10006],[2,3],[2,4,30000,5],[2,30000,6],[2,7,10015],[2,10004,10011],[2,10011,10004],[7,10003,10012],[7,10012,10003],[30000,10010,10008,10013,10014]]),
([cw5,cw18,cw2,cw0,cw1,cw3],[[2,0,12,10001],[2,10019,10006],[10,10005,12,10000],[5,10007,10014],[12,10001,10002],[2,10004],[2,30000,10017,7],[2,5,10008],[2,30000,10021,6],[2,10006,10011],[2,4,10022,10006],[2,10011,10006],[5,10007,10014],[10,10005,30000,10009,10012,13],[5,10014,10007]]),
([cw5,cw16,cw2,cw0,cw1,cw3],[[2,0,17,10002],[2,10019,10006],[10,10005,17,10000],[13,10014,10008],[6,10027,10009],[2,10011],[2,30000,10018,7],[2,4,10024,5],[2,6,10010],[2,10006,10004],[2,10004,10006],[2,6,10028],[10,10005,13,10007],[6,10009,10013],[6,10013,10009]]),
([cw5,cw2,cw23,cw0,cw1,cw3],[[10,10006,10019],[5,0,21,10000],[7,10023,10005],[5,10008,10014],[13,10009,21,10002],[5,9,10016,2],[7,10005,10012],[5,10008,10014],[10,10006,10011],[4],[5,10007],[5,30000,10031,6],[4,7,10026,10005],[7,10012,10005],[5,10014,10008]]),
([cw5,cw2,cw26,cw0,cw1,cw3],[[10,10006,10019],[6,0,25,30000],[7,10023,10005],[13,10014,10008],[6,10010,10013],[6,9,30000,2],[7,10005,10003],[10,10006,10004],[6,10010,10013],[6,7,10012],[6,4,30000,5],[6,10009],[7,10003,10005],[6,7,10030],[6,10013,10010]]),
([cw5,cw2,cw0,cw24,cw1,cw3],[[2,10006,8,10001],[7,10005,8,10000],[8,9,30000],[8,10002,10001],[8,10001,10002],[2,7,10015,10006,10005],[7],[2,10006,9,10016],[2,10006,9,30000,10009],[2],[7,10005,10,10017],[7,10005,10,10018],[9,5,10014,4],[9,6,10013,30000],[30000,10010,10008,10013,10014]]),
([cw5,cw2,cw0,cw15,cw1,cw3],[[29,10000,10001],[29,10001,10000],[5,0,29,30000],[5,10008,13],[6,10010,10009],[30000,10003,10004,10005,10006],[5,9,30000,2],[5,10008,10007],[6,10010,10009],[5,30000,7],[5,10007,10008],[6,10009,10010],[5,10014],[4],[4,6,10033,10010]]),
([cw5,cw2,cw0,cw1,cw42,cw3],[[2,10016,9,10004],[10,10023,10005],[4,10024,10008],[4,14,30000],[13,10010,10009],[2,10004,9,10016],[2,4,10022,10008],[4,5],[2,10004,9,13,10009],[4,10008,10,10005],[4,7,10012,10],[10,10012,10005],[2],[4,10008,10024],[4,6,10009,13]]),
([cw5,cw2,cw0,cw1,cw12,cw3],[[22,10000,10001],[7,10017,22,10000],[4,22,10002],[4,22,10002],[13,10010,10009],[7,10003,10,10017,10006],[4,10007,10,10006],[4,2,10011,9],[13,10010,10009],[4,7,10026,10007],[4,5],[7,10003,13,10009,10010],[4,10008],[4,10007,13,10010],[4,6,10010,13]]),
([cw5,cw2,cw0,cw1,cw3,cw216],[[2,18,10000,10001],[10,10023,10005],[18,10002,10001],[6,10021,18,10002],[9,18,10000],[2,10011,9,10,10003],[2,10011,9,13,10007],[2,6,10028,10011,10010],[6],[10,10003,10005],[6,10010,10,10012,10005],[9,7,10003,10],[6,10010,13,10021,10014],[9,5,10007,4],[2]]),
([cw5,cw2,cw0,cw1,cw3,cw17],[[26,10000,10001],[7,10012,26,10000],[26,10002,10001],[6,10009,26,10002],[26,10001,10000],[7,10012,10,10018,10006],[30000,10007,10006,10,10004,13],[6,10009,10,10011,30000,10006],[30000,2,10004,10,10006],[7,10012,13,10007,10008,30000],[6,7,10030,10012,10009],[6],[6,10009,13,10031,10014],[30000,5,10008,13,10007],[7]]),
([cw5,cw2,cw0,cw1,cw3,cw6],[[30,10000,10001],[30,10001,10000],[4,10014,10036],[6,10013,13,10037],[4,30,30000],[30000,10003,10004,10005,10006],[4,10014,10024],[6,10013,13,10021],[4,2,10006,9],[4,10014,30000,10005],[6,10013,13,10031],[4,7,10005,30000],[4,6,10033,10014],[4,10008],[4,5]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C7x0 : levelOK true f20_T f20_t 6 (f20_D6.map Prod.fst) ((f20_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C7x1 : levelOK true f20_T f20_t 6 (f20_D6.map Prod.fst) ((f20_D7.drop (1*16)).take 16) = true := by decide +kernel
theorem f20_I7 : LevelN true f20_T 7 f20_D7 := levelStep f20_B f20_W f20_I6 (chunks 16 f20_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f20_C7x0
  · exact f20_C7x1
))
noncomputable def f20_D8 : List StD := [
([cw5,cw2,cw0,cw1,cw3],[[0,10000,10001],[0,10001,10000],[0,10002,10001],[0,10001,10002],[30000,10003,10004,10005,10006],[30000,10007,10006,10008,10004],[30000,10009,10006,10010,10011],[30000,10008,10005,10007,10003],[30000,10010,10005,10009,10012],[30000,10010,10008,10013,10014]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem f20_C8x0 : levelOK true f20_T f20_t 7 (f20_D7.map Prod.fst) ((f20_D8.drop (0*16)).take 16) = true := by decide +kernel
theorem f20_I8 : LevelN true f20_T 8 f20_D8 := levelStep f20_B f20_W f20_I7 (chunks 16 f20_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f20_C8x0
))
theorem f20_L : LowN true f20_R f20_T 9 := lowSearch f20_B f20_I8 (by decide +kernel)
def m21_T : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def m21_R : List Nat := [0,1,2]
def m21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m21_B : baseOK m21_T m21_R m21_E = true := by decide +kernel
theorem m21_L : LowN false m21_R m21_T 2 := lowCount m21_B (by decide +kernel)
def m22_T : Nat := 0xfea8fea8fea8fea8fea8fea8fea8fea8
def m22_R : List Nat := [0,1,2,3]
def m22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m22_B : baseOK m22_T m22_R m22_E = true := by decide +kernel
theorem m22_L : LowN false m22_R m22_T 5 := lowLift (vs:=[0,2,3]) (w:=0) (ss:=[1]) m22_B f7_B (lower_down f7_L) (by decide +kernel)
def m23_T : Nat := 0xecc0ecc0ecc0ecc0ecc0ecc0ecc0ecc0
def m23_R : List Nat := [0,1,2,3]
def m23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem m23_B : baseOK m23_T m23_R m23_E = true := by decide +kernel
theorem m23_L : LowN false m23_R m23_T 5 := lowLift (vs:=[1,2,3]) (w:=1) (ss:=[0]) m23_B f7_B (lower_down f7_L) (by decide +kernel)
def m24_T : Nat := 0xfffcecc0fffcecc0fffcecc0fffcecc0
def m24_R : List Nat := [0,1,2,3,4]
def m24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem m24_B : baseOK m24_T m24_R m24_E = true := by decide +kernel
theorem m24_L : LowN false m24_R m24_T 8 := lowLift (vs:=[1,2,3,4]) (w:=1) (ss:=[0]) m24_B f9_B (lower_down f9_L) (by decide +kernel)
def m25_T : Nat := 0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def m25_R : List Nat := [0,1,2,3]
def m25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem m25_B : baseOK m25_T m25_R m25_E = true := by decide +kernel
theorem m25_L : LowN false m25_R m25_T 3 := lowCount m25_B (by decide +kernel)
def m26_T : Nat := 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0
def m26_R : List Nat := [0,1,2,3]
def m26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem m26_B : baseOK m26_T m26_R m26_E = true := by decide +kernel
theorem m26_L : LowN false m26_R m26_T 3 := lowCount m26_B (by decide +kernel)
def m27_T : Nat := 0xfff8c8c0fff8c8c0fff8c8c0fff8c8c0
def m27_R : List Nat := [0,1,2,3,4]
def m27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem m27_B : baseOK m27_T m27_R m27_E = true := by decide +kernel
theorem m27_S0 : SliceN false m27_R m27_T (0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]) := mkSlice (w:=2) m27_B f13_B (lower_down f13_L) (by decide +kernel)
theorem m27_S1 : SliceN false m27_R m27_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := mkSlice (w:=1) m27_B m22_B m22_L (by decide +kernel)
theorem m27_S2 : SliceN false m27_R m27_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) m27_B f14_B (lower_down f14_L) (by decide +kernel)
def m27_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem m27_Y : ∀ s ∈ m27_Z, SliceN false m27_R m27_T s := by
  unfold m27_Z
  simp only [List.forall_mem_cons]
  exact ⟨m27_S0,m27_S1,m27_S2,by simp⟩
def m27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def m27_t : Tabs := (m27_C.map (mkCut false m27_Z),[(6,4),(6,2),(11,10),(6,3),(24,16),(19,18),(11,3),(20,4),(19,3),(20,16),(11,9),(6,12),(19,17),(6,10),(6,18),(20,12)],[(20,3,16,6,4,19),(6,17,4,19,2,20),(6,17,4,19,3,20),(11,17,9,19,3,24),(11,18,10,19,3,24),(19,4,17,6,3,20)],[[]])
theorem m27_W : TabsP false m27_R m27_T m27_t := ⟨cutsGood m27_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def m27_D5 : List StD := []
theorem m27_I5 : LevelN false m27_T 5 m27_D5 := by intro s h; cases h
noncomputable def m27_D6 : List StD := [
([cw5,cw2,cw0,cw1,cw3],[[20000,10000,0],[20001,10001,10002,20002,10003,1],[20001,10004,10005,10006,10002],[20001,10007,10002,10008,10005],[20003,10009,10010,20004,10001,10000],[20001,10004,10000,20004,10006,10011],[20004,10007,10000,10008,10012],[20001,10006,10001,20005,2,10013],[20003,10008,10001,10007,10014],[20001,10008,10006,10015,10004]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m27_C6x0 : levelOK false m27_T m27_t 5 (m27_D5.map Prod.fst) ((m27_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem m27_I6 : LevelN false m27_T 6 m27_D6 := levelStep m27_B m27_W m27_I5 (chunks 16 m27_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m27_C6x0
))
theorem m27_L : LowN false m27_R m27_T 7 := lowSearch m27_B m27_I6 (by decide +kernel)
def m28_T : Nat := 0xfee0fee0fee0fee0fee0fee0fee0fee0
def m28_R : List Nat := [0,1,2,3]
def m28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem m28_B : baseOK m28_T m28_R m28_E = true := by decide +kernel
theorem m28_L : LowN false m28_R m28_T 5 := lowLift (vs:=[1,2,3]) (w:=0) (ss:=[0]) m28_B f7_B (lower_down f7_L) (by decide +kernel)
def m29_T : Nat := 0xfef0fef0fef0fef0fef0fef0fef0fef0
def m29_R : List Nat := [0,1,2,3]
def m29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem m29_B : baseOK m29_T m29_R m29_E = true := by decide +kernel
theorem m29_L : LowN false m29_R m29_T 3 := lowCount m29_B (by decide +kernel)
def m30_T : Nat := 0xfffefffefffefffefffefffefffefffe
def m30_R : List Nat := [0,1,2,3]
def m30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem m30_B : baseOK m30_T m30_R m30_E = true := by decide +kernel
theorem m30_L : LowN false m30_R m30_T 3 := lowCount m30_B (by decide +kernel)
def m31_T : Nat := 0xfffefef0fffefef0fffefef0fffefef0
def m31_R : List Nat := [0,1,2,3,4]
def m31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem m31_B : baseOK m31_T m31_R m31_E = true := by decide +kernel
theorem m31_L : LowN false m31_R m31_T 6 := lowLift (vs:=[0,2,3,4]) (w:=0) (ss:=[1]) m31_B f13_B (lower_down f13_L) (by decide +kernel)
def m32_T : Nat := 0xe000e000e000e000e000e000e000e000
def m32_R : List Nat := [0,1,2,3]
def m32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13)]
theorem m32_B : baseOK m32_T m32_R m32_E = true := by decide +kernel
theorem m32_L : LowN false m32_R m32_T 3 := lowCount m32_B (by decide +kernel)
def m33_T : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def m33_R : List Nat := [0,1,2,3]
def m33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem m33_B : baseOK m33_T m33_R m33_E = true := by decide +kernel
theorem m33_L : LowN false m33_R m33_T 3 := lowCount m33_B (by decide +kernel)
def m34_T : Nat := 0xffe0e000ffe0e000ffe0e000ffe0e000
def m34_R : List Nat := [0,1,2,3,4]
def m34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,5,21)]
theorem m34_B : baseOK m34_T m34_R m34_E = true := by decide +kernel
theorem m34_L : LowN false m34_R m34_T 6 := lowLift (vs:=[0,2,3,4]) (w:=0) (ss:=[1]) m34_B f14_B (lower_down f14_L) (by decide +kernel)
def m35_T : Nat := 0xffe0f000ffe0f000ffe0f000ffe0f000
def m35_R : List Nat := [0,1,2,3,4]
def m35_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,8,12),(3,4,12),(4,5,21)]
theorem m35_B : baseOK m35_T m35_R m35_E = true := by decide +kernel
theorem m35_L : LowN false m35_R m35_T 6 := lowLift (vs:=[0,2,3,4]) (w:=0) (ss:=[1]) m35_B f16_B (lower_down f16_L) (by decide +kernel)
def m36_T : Nat := 0xfce0fce0fce0fce0fce0fce0fce0fce0
def m36_R : List Nat := [0,1,2,3]
def m36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem m36_B : baseOK m36_T m36_R m36_E = true := by decide +kernel
theorem m36_L : LowN false m36_R m36_T 5 := lowLift (vs:=[1,2,3]) (w:=0) (ss:=[0]) m36_B f7_B (lower_down f7_L) (by decide +kernel)
def m37_T : Nat := 0xfffffce0fffffce0fffffce0fffffce0
def m37_R : List Nat := [0,1,2,3,4]
def m37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,0,16)]
theorem m37_B : baseOK m37_T m37_R m37_E = true := by decide +kernel
theorem m37_L : LowN false m37_R m37_T 6 := lowLift (vs:=[0,1,2,3]) (w:=0) (ss:=[4]) m37_B m36_B m36_L (by decide +kernel)
def m38_T : Nat := 0xfce0f000fce0f000fce0f000fce0f000
def m38_R : List Nat := [0,1,2,3,4]
def m38_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,8,12),(3,4,12),(4,5,21)]
theorem m38_B : baseOK m38_T m38_R m38_E = true := by decide +kernel
theorem m38_S0 : SliceN false m38_R m38_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := mkSlice (w:=1) m38_B m23_B m23_L (by decide +kernel)
theorem m38_S1 : SliceN false m38_R m38_T (0x55555555555555555555555555555555,5,[1,2,3,4]) := mkSlice (w:=0) m38_B f18_B (lower_down f18_L) (by decide +kernel)
theorem m38_S2 : SliceN false m38_R m38_T (0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) m38_B m36_B m36_L (by decide +kernel)
def m38_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m38_Y : ∀ s ∈ m38_Z, SliceN false m38_R m38_T s := by
  unfold m38_Z
  simp only [List.forall_mem_cons]
  exact ⟨m38_S0,m38_S1,m38_S2,by simp⟩
def m38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def m38_t : Tabs := (m38_C.map (mkCut false m38_Z),[(22,20),(21,20),(26,25),(12,8),(12,4),(12,5),(22,6),(26,24),(12,10),(12,6),(21,5),(26,18),(21,17),(26,10),(12,24),(12,20)],[(12,18,8,22,4,26),(12,19,8,21,5,26),(12,19,8,21,4,26),(12,18,10,22,4,26),(21,10,17,12,5,26),(22,25,20,26,18,21),(21,10,25,12,5,26),(26,20,24,22,18,12),(22,24,20,26,18,12)],[[]])
theorem m38_W : TabsP false m38_R m38_T m38_t := ⟨cutsGood m38_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def m38_D5 : List StD := []
theorem m38_I5 : LevelN false m38_T 5 m38_D5 := by intro s h; cases h
noncomputable def m38_D6 : List StD := [
([cw5,cw2,cw0,cw1,cw3],[[20000,10000,10001,10002,0],[20000,10003,1,10001],[20000,10004,10001,20001,10005,0],[20000,10006,1,10001],[20002,10003,10007,20003,10008,10000],[20004,10004,10000,10009,10007],[20000,10010,2],[20005,10011,10012,20006,10004,10003],[20007,10013,10003,10010,10014],[20008,10010,10004,10013,10015]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m38_C6x0 : levelOK false m38_T m38_t 5 (m38_D5.map Prod.fst) ((m38_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem m38_I6 : LevelN false m38_T 6 m38_D6 := levelStep m38_B m38_W m38_I5 (chunks 16 m38_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m38_C6x0
))
theorem m38_L : LowN false m38_R m38_T 7 := lowSearch m38_B m38_I6 (by decide +kernel)
def m39_T : Nat := 0xffffffe0ffffffe0ffffffe0ffffffe0
def m39_R : List Nat := [0,1,2,3,4]
def m39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
theorem m39_B : baseOK m39_T m39_R m39_E = true := by decide +kernel
theorem m39_L : LowN false m39_R m39_T 4 := lowCount m39_B (by decide +kernel)
def m40_T : Nat := 0xffffffe0fce0f000ffffffe0fce0f000
def m40_R : List Nat := [0,1,2,3,4,5]
def m40_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,8,12),(3,4,12),(4,5,21),(5,5,37)]
theorem m40_B : baseOK m40_T m40_R m40_E = true := by decide +kernel
theorem m40_S0 : SliceN false m40_R m40_T (0x55555555555555555555555555555555,9,[1,2,3,4,5]) := mkSlice (w:=0) m40_B f20_B (lower_down f20_L) (by decide +kernel)
theorem m40_S1 : SliceN false m40_R m40_T (0x44444444444444444444444444444444,7,[2,3,4,5]) := mkSlice (w:=2) m40_B f9_B (lower_down f9_L) (by decide +kernel)
theorem m40_S2 : SliceN false m40_R m40_T (0x88888888888888888888888888888888,7,[2,3,4,5]) := mkSlice (w:=3) m40_B f9_B (lower_down f9_L) (by decide +kernel)
theorem m40_S3 : SliceN false m40_R m40_T (0x33333333333333333333333333333333,7,[0,2,3,4,5]) := mkSlice (w:=0) m40_B m27_B m27_L (by decide +kernel)
theorem m40_S4 : SliceN false m40_R m40_T (0x5050505050505050505050505050505,5,[1,3,4,5]) := mkSlice (w:=0) m40_B f11_B (lower_down f11_L) (by decide +kernel)
theorem m40_S5 : SliceN false m40_R m40_T (0x30303030303030303030303030303030,5,[0,3,4,5]) := mkSlice (w:=4) m40_B f13_B (lower_down f13_L) (by decide +kernel)
theorem m40_S6 : SliceN false m40_R m40_T (0x3333000033330000333300003333,5,[0,2,3,5]) := mkSlice (w:=0) m40_B f16_B (lower_down f16_L) (by decide +kernel)
theorem m40_S7 : SliceN false m40_R m40_T (0x330033003300330033003300330033,5,[0,2,4,5]) := mkSlice (w:=0) m40_B f14_B (lower_down f14_L) (by decide +kernel)
theorem m40_S8 : SliceN false m40_R m40_T (0xffffffff00000000ffffffff,7,[0,1,2,3,4]) := mkSlice (w:=0) m40_B m38_B m38_L (by decide +kernel)
theorem m40_S9 : SliceN false m40_R m40_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) m40_B m36_B m36_L (by decide +kernel)
theorem m40_S10 : SliceN false m40_R m40_T (0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]) := mkSlice (w:=4) m40_B m28_B m28_L (by decide +kernel)
theorem m40_S11 : SliceN false m40_R m40_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1,3,4,5]) := mkSlice (w:=1) m40_B f11_B (lower_down f11_L) (by decide +kernel)
theorem m40_S12 : SliceN false m40_R m40_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,3,4,5]) := mkSlice (w:=1) m40_B m24_B m24_L (by decide +kernel)
theorem m40_S13 : SliceN false m40_R m40_T (0x550055005500550055005500550055,5,[1,2,4,5]) := mkSlice (w:=0) m40_B f14_B (lower_down f14_L) (by decide +kernel)
theorem m40_S14 : SliceN false m40_R m40_T (0x55550000555500005555000055550000,5,[1,2,3,5]) := mkSlice (w:=16) m40_B f17_B (lower_down f17_L) (by decide +kernel)
def m40_Z : List SliceD := [(0x55555555555555555555555555555555,9,[1,2,3,4,5]),(0x44444444444444444444444444444444,7,[2,3,4,5]),(0x88888888888888888888888888888888,7,[2,3,4,5]),(0x33333333333333333333333333333333,7,[0,2,3,4,5]),(0x5050505050505050505050505050505,5,[1,3,4,5]),(0x30303030303030303030303030303030,5,[0,3,4,5]),(0x3333000033330000333300003333,5,[0,2,3,5]),(0x330033003300330033003300330033,5,[0,2,4,5]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1,3,4,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,3,4,5]),(0x550055005500550055005500550055,5,[1,2,4,5]),(0x55550000555500005555000055550000,5,[1,2,3,5])]
theorem m40_Y : ∀ s ∈ m40_Z, SliceN false m40_R m40_T s := by
  unfold m40_Z
  simp only [List.forall_mem_cons]
  exact ⟨m40_S0,m40_S1,m40_S2,m40_S3,m40_S4,m40_S5,m40_S6,m40_S7,m40_S8,m40_S9,m40_S10,m40_S11,m40_S12,m40_S13,m40_S14,by simp⟩
def m40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,1,2)]),(1,[(0,0,1)]),(10,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(0,[(0,1,4)]),(1,[(0,0,3)]),(0,[(1,1,4)]),(1,[(1,0,3)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(1,[(1,1,3)]),(0,[(0,3,4)]),(1,[(0,2,3)]),(0,[(1,3,4)]),(1,[(1,2,3)]),(8,[(1,0,1)]),(11,[]),(1,[(0,1,3)]),(12,[(1,1,2)]),(8,[(1,0,3)]),(12,[(1,1,3)]),(12,[(1,1,4)]),(2,[(1,1,2)]),(12,[(1,3,4)]),(2,[(1,0,2)]),(2,[(1,0,3)]),(12,[(1,2,4)]),(2,[(1,1,3)]),(2,[(1,2,3)]),(0,[(0,1,2),(1,5,3)]),(1,[(0,0,1),(1,4,2)]),(0,[(0,1,2),(1,5,4)]),(1,[(0,0,1),(1,4,3)]),(12,[(0,3,4)]),(0,[(1,1,2),(0,5,0)]),(0,[(0,1,3),(1,5,2)]),(0,[(1,1,2),(0,5,3)]),(0,[(1,1,2),(0,5,4)]),(1,[(0,0,2),(1,4,1)]),(0,[(0,1,3),(1,5,4)]),(1,[(0,0,2),(1,4,3)]),(0,[(1,1,3),(0,5,0)]),(0,[(0,1,4),(1,5,2)]),(1,[(0,0,3),(1,4,1)]),(0,[(0,1,4),(1,5,3)]),(1,[(1,0,3),(1,2,3)]),(0,[(1,1,4),(0,5,3)]),(0,[(0,2,3),(1,5,4)]),(1,[(0,1,2),(1,4,3)]),(0,[(0,2,3),(1,2,3)]),(1,[(1,1,2),(1,1,3)]),(0,[(1,2,3),(1,2,4)]),(0,[(1,2,3),(1,3,4)]),(1,[(1,1,2),(1,2,3)]),(0,[(1,2,3),(1,5,4)]),(0,[(0,2,4),(1,5,1)]),(0,[(0,2,4),(1,5,3)]),(0,[(1,2,4),(0,5,3)]),(0,[(0,3,4),(1,5,1)]),(1,[(0,2,3),(1,4,0)]),(0,[(0,3,4),(1,5,2)]),(1,[(0,2,3),(1,4,1)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,5,2)]),(10,[(1,0,1)]),(7,[(0,0,1)]),(8,[(1,0,1),(0,5,4)]),(12,[(1,1,2),(0,5,0)]),(2,[(1,0,1)]),(13,[]),(12,[(0,3,4),(1,5,2)]),(14,[]),(1,[(1,0,1),(1,1,2)])]
def m40_t : Tabs := (m40_C.map (mkCut false m40_Z),[(26,25),(21,20),(12,5),(37,36),(12,8),(26,24),(22,20),(12,4),(21,5),(38,36),(37,5),(26,18),(21,17),(26,10),(12,24),(40,8),(37,33),(12,20),(12,36),(40,24),(48,32),(26,19),(22,18),(40,33),(12,6),(21,7),(37,7),(12,10),(40,10),(40,32),(21,19),(48,18),(37,35),(40,34),(48,34),(40,36),(21,25),(48,16),(48,20),(48,36),(38,6),(40,9),(22,6),(48,24),(21,18),(37,6),(12,9),(21,6),(37,34),(48,33),(40,25),(21,24),(12,7),(38,34),(40,35),(26,11),(40,11),(48,19),(21,9),(48,35),(48,17),(12,25),(26,9),(21,16),(37,32),(12,32),(22,24),(22,10),(38,10),(22,7),(38,7),(12,17),(40,17),(37,9),(37,25),(26,8),(21,11),(21,33),(48,25),(26,34),(21,36),(22,36),(12,18),(12,34),(48,8),(22,16),(38,32),(26,17),(40,20),(26,35),(37,11),(22,34),(21,35),(21,1),(26,33),(26,6),(12,16),(40,16)],[(21,33,17,37,5,48),(21,34,18,37,5,48),(26,32,18,40,10,48),(37,17,33,21,5,48),(21,36,20,37,5,48),(37,25,33,21,5,40),(40,18,32,26,24,48),(21,10,25,12,5,26),(40,5,36,12,8,37),(37,20,36,21,5,48),(40,20,36,12,24,48),(12,33,8,37,4,40),(12,34,10,37,4,40),(12,33,8,37,5,40),(37,8,33,12,5,40),(26,36,18,12,10,48),(12,33,8,37,36,40),(12,18,24,21,4,26),(40,5,32,12,8,37),(12,18,24,21,5,26),(12,18,24,21,20,26),(12,18,8,21,4,26),(12,18,10,21,4,26),(21,10,17,12,5,26),(26,5,18,12,10,21),(12,18,8,21,20,26),(12,18,10,21,20,26),(12,34,10,37,36,40),(48,10,32,26,24,40),(12,18,8,21,5,26),(12,18,8,21,6,26),(21,34,19,38,5,48),(21,34,17,38,7,48),(22,34,18,38,6,48),(26,33,19,40,10,48),(22,24,20,26,18,21),(21,10,24,12,5,26),(21,10,24,12,7,26),(22,36,20,38,6,48),(26,36,24,38,10,48),(12,35,10,37,5,40),(12,35,8,37,7,40),(12,19,24,21,5,26),(22,24,20,26,18,12),(12,19,8,21,5,26),(12,19,10,21,5,26),(26,5,19,12,10,21),(26,7,19,12,10,21),(37,10,35,12,5,40),(37,10,33,12,7,40),(38,18,34,22,6,48),(22,24,20,26,19,12),(21,10,19,12,5,26),(21,10,17,12,7,26),(12,19,8,21,7,26),(40,19,33,26,24,48),(48,5,32,21,16,37),(12,18,8,22,4,26),(12,19,8,21,4,26),(12,18,10,22,4,26),(12,18,8,22,6,26),(22,25,20,26,18,21),(12,18,24,22,4,26),(26,20,24,22,18,12),(12,18,8,22,20,26),(12,34,8,38,4,40),(12,19,10,21,4,26),(12,19,8,21,6,26),(12,19,24,21,4,26),(12,19,8,21,20,26),(12,33,8,37,6,40),(12,19,10,21,20,26),(12,19,24,21,20,26),(21,33,9,37,5,48),(12,35,10,37,36,40),(38,20,36,22,6,48),(40,20,32,12,24,48),(12,34,8,38,6,40),(12,33,10,37,4,40),(40,20,32,12,8,48),(21,10,5,26,17,12),(37,17,33,21,5,40),(12,33,8,37,20,40),(12,34,8,38,36,40),(12,33,24,37,4,40),(12,33,8,21,4,40),(21,11,17,12,5,26),(38,24,36,26,34,12),(21,33,19,37,5,48),(12,18,4,26,8,22),(12,18,8,22,5,26),(12,18,24,22,20,26),(40,18,32,26,8,48),(26,5,18,12,11,21),(26,6,18,12,10,22),(22,10,18,12,6,26),(22,25,18,21,20,26),(22,25,20,26,18,12),(26,36,24,38,18,40),(37,18,35,22,5,48),(12,33,24,37,20,40),(37,10,33,12,5,40),(37,20,36,21,5,40),(12,18,9,22,5,26),(12,18,10,22,6,26),(21,34,17,38,5,48),(21,11,25,12,5,26),(21,10,25,12,7,26),(21,36,20,37,7,48),(40,20,36,12,8,48),(21,10,5,26,25,12),(21,11,5,26,25,12),(21,10,7,26,25,12),(38,24,36,26,6,40),(12,34,10,38,4,40),(21,33,25,37,5,48),(26,20,24,22,7,12),(12,34,4,40,10,38),(26,20,24,22,6,12),(22,36,20,38,7,48),(26,20,18,12,24,22),(12,18,4,26,24,22),(12,19,5,26,24,21),(12,19,4,26,24,21),(12,18,20,26,24,22),(12,33,24,37,36,40),(12,18,24,22,6,26),(12,18,10,22,20,26),(12,18,20,26,8,22),(12,33,10,37,36,40),(48,5,32,21,20,37),(22,24,20,26,10,12),(21,34,11,38,7,48),(21,34,11,38,5,48),(21,34,9,38,7,48),(12,19,9,21,20,26),(37,8,33,12,7,40),(26,34,18,40,10,48),(12,34,10,38,36,40),(12,33,9,37,36,40),(12,33,8,21,36,40),(12,19,8,21,36,26),(12,18,8,22,36,26),(40,18,34,26,24,48),(40,5,33,12,8,37),(40,5,32,12,9,37),(21,33,18,37,5,48),(12,18,4,26,8,21),(48,5,32,21,8,37),(48,6,32,21,18,37),(48,10,32,26,16,40),(26,32,18,40,6,48),(21,10,24,12,6,26),(40,6,32,12,10,37),(26,32,6,40,10,48),(12,34,8,37,4,40),(21,32,16,37,5,48),(37,16,32,21,5,48),(37,24,32,21,5,40),(21,32,20,37,5,48),(26,32,18,12,10,48),(37,20,32,21,5,48),(12,34,8,37,36,40),(26,5,10,21,18,12),(37,18,34,21,5,48),(12,18,9,21,5,26),(12,18,10,21,6,26),(37,10,34,12,5,40),(37,10,33,12,6,40),(12,18,20,26,24,21),(21,10,18,12,5,26),(21,10,5,26,17,40),(37,20,36,21,5,12),(26,20,18,12,25,48),(26,33,18,40,10,48),(12,18,4,26,10,21),(12,18,20,26,8,21),(12,18,4,26,24,21),(12,33,4,40,8,37),(12,18,5,26,8,21),(12,33,36,40,8,37),(40,18,33,26,24,48),(40,18,33,26,8,48),(12,19,10,21,7,26),(37,20,36,12,5,48),(21,36,20,12,5,48),(12,36,8,37,5,40),(21,10,20,12,5,22),(21,10,24,12,5,22),(37,8,36,12,5,40),(12,36,20,37,5,48),(12,36,20,37,5,40),(26,33,19,40,7,48),(37,19,33,26,5,48),(12,20,36,21,5,48),(21,10,5,26,24,12),(38,18,34,21,6,48),(12,18,24,22,5,26),(26,32,7,40,10,48),(22,34,18,37,6,48),(22,34,18,38,5,48),(26,7,18,12,10,22),(38,18,34,22,5,48),(37,8,32,12,5,40),(21,10,16,12,5,26),(12,18,10,21,5,26),(12,19,8,22,5,26),(12,34,24,38,5,40),(12,19,24,21,7,26),(12,19,5,26,8,21),(22,33,18,37,6,48),(37,18,33,22,5,48),(22,33,18,37,7,48),(26,33,19,12,10,48),(12,33,24,37,5,40),(21,33,8,37,5,48),(12,34,10,38,5,48),(12,34,8,38,7,48),(22,34,10,38,6,48),(21,33,8,37,5,40),(26,20,24,22,19,48),(12,33,8,37,5,48),(12,19,5,26,10,21),(12,33,8,21,5,40),(12,33,5,40,8,37),(12,19,7,26,8,21),(26,5,10,21,19,12),(40,19,33,26,8,48),(26,20,24,22,19,12),(12,19,8,22,4,26),(12,33,8,37,6,48),(12,33,8,37,7,40),(48,6,32,22,16,38),(26,6,18,12,10,48),(21,10,17,12,5,48),(12,18,8,21,36,26),(12,18,8,22,4,40),(21,36,20,37,5,12),(12,5,36,21,20,37),(12,18,11,22,7,26),(12,18,25,22,5,26),(22,24,18,21,20,26),(26,36,24,38,18,12),(12,18,32,26,8,48),(26,33,19,37,7,48),(26,33,18,37,6,48),(12,34,8,38,20,40),(12,19,4,26,8,21),(26,20,8,22,18,12),(12,10,24,22,20,26),(21,33,9,37,5,40),(12,11,24,21,20,26),(21,34,11,38,5,40),(21,36,20,37,5,40),(26,20,24,22,10,12),(12,34,24,38,36,40),(12,19,9,21,5,26),(22,24,20,26,18,40),(21,11,5,26,17,40),(21,10,17,38,5,26),(26,5,19,12,11,21),(48,11,33,26,24,40),(26,20,24,22,10,48),(12,19,4,26,8,48),(12,18,4,26,8,48),(12,34,8,38,4,26),(12,18,8,38,4,26),(26,36,20,38,18,40),(12,33,8,21,20,40),(12,34,8,22,4,40),(26,36,24,22,10,48),(12,34,8,22,20,40),(40,18,32,12,8,48),(26,5,10,21,24,37),(40,5,32,12,10,37),(26,36,24,37,10,48),(21,10,5,26,20,40),(21,10,20,26,17,12),(21,36,18,37,5,48),(37,18,36,21,5,48),(40,18,32,12,24,48),(26,5,18,12,24,37),(48,5,32,21,18,37),(12,18,8,21,4,40),(26,36,24,37,18,12),(21,32,20,40,5,48),(37,18,36,26,5,48),(40,18,5,26,8,48),(48,5,32,12,8,37),(21,32,8,37,5,48),(26,32,18,37,6,48),(12,32,8,37,5,40),(37,20,32,12,5,48),(37,18,36,26,6,48),(37,18,32,26,5,48),(26,36,6,12,10,37),(26,32,6,12,10,37),(12,6,8,21,20,26),(26,32,18,12,6,48),(37,24,32,21,5,12),(12,18,32,26,10,48),(12,18,32,26,24,48),(48,5,32,21,20,12),(37,20,32,21,5,12),(21,10,24,12,20,26),(12,34,10,37,5,40),(26,4,10,21,18,12),(21,10,16,12,5,22),(38,16,32,22,6,48),(22,32,16,38,6,48),(22,36,20,38,7,40),(22,10,18,38,6,26),(12,36,5,40,8,37),(21,34,24,38,5,48),(26,33,18,12,10,48),(12,35,8,37,5,26),(12,18,8,22,20,40),(21,36,20,37,17,12),(22,24,20,26,2,12),(12,33,8,37,5,26),(40,18,5,12,8,21),(21,32,18,37,5,48),(12,33,8,37,36,26),(12,36,18,37,5,48),(12,32,20,37,5,48),(12,20,32,21,5,48),(38,16,32,22,5,40),(22,32,16,38,7,40)],[[]])
theorem m40_W : TabsP false m40_R m40_T m40_t := ⟨cutsGood m40_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def m40_D4 : List StD := []
theorem m40_I4 : LevelN false m40_T 4 m40_D4 := by intro s h; cases h
noncomputable def m40_D5 : List StD := [
([cw31,cw25,cw3,cw6,cw4],[[10004,10085,10027,20326],[20291,10086,10067],[10002,10086,10052,10085],[10010,10085,10026,10086],[10067,10004,20327,10096],[10029,10064,10002,10004],[10040,10004,10010,10064],[],[10010,10067,10097,20291],[10010,10002,10068,10029]]),
([cw16,cw0,cw27,cw6,cw4],[[10004,10075,20323,20190,83],[10017,20190,10075],[],[10010,10075,10031,20190],[10011,20288,10004],[10020,20294,10002,10004],[10015,10004,10010,20324],[10020,10003,10002,10017],[10084,10017,10003],[10010,10002,10015,10020]]),
([cw2,cw0,cw1,cw199,cw3,cw4],[[10004,10027],[10007,10024],[10001,10005],[10020,10005],[10005,10031],[10051],[10004,10014],[10004,10014],[10004,10038],[10007,20002],[10007,10017],[10007,10018],[10003,10001],[10001,10003],[10019]]),
([cw2,cw0,cw27,cw53,cw6,cw4],[[10004,10027],[10017,10011],[20190,10013],[10002,10024],[10005,10045],[10011,10004],[10004,10014],[10095],[10004,10010],[10017],[20154,10002],[10017,10010],[10002],[10013,10010],[10002,10015]]),
([cw2,cw27,cw3,cw13,cw8],[[10065,20325,10005],[10008,20325,10047],[10004,10005,10027,20325],[10002,20325,10005],[10020,10065,10008,10001],[10043,20325],[10038,10001,10002,10065],[10004,10013,10014,10008],[10002,10008,10038,10013],[20325,10051]]),
([cw11,cw60,cw1,cw3,cw4,cw54],[[],[10007,10002],[10003,10008],[20320],[],[10029,10007],[10004,10014],[10004,10010],[10004,20321],[10007,10082],[10007,10018],[10007,10002],[10008,10020],[20018,10008],[]]),
([cw7,cw0,cw1,cw6,cw38,cw10],[[10004,10046],[10017,20319],[10003,10001],[10001,10000],[10028],[10012,10004],[10016,10004],[10004,10027],[10004,10014],[],[10017,10000],[10017],[20023,10000],[20023],[20073,10013]]),
([cw7,cw0,cw6,cw39,cw8],[[10004,20237,10046],[10018,10003,10008,10001],[10015,10001,10062,10003],[10017,10001,10011,10003],[10094,10016,10018,10004],[10062,10004,20238,10044],[10011,10058,10017],[20238,10018,10062],[20025,10008,10017],[10017,20322,10062]]),
([cw0,cw181,cw1,cw3,cw4],[[10005,20001,10044],[10011,10044,10002,20186],[10020,10048,10008,10044],[10015,10044,10010,10048],[10029,10001,10002,10005],[10020,10003,10008,10001],[10015,10001,10010,10003],[10008,10002,20001,10011],[10010,10002,10015,10029],[10010,10008,10019,10020]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C5x0 : levelOK false m40_T m40_t 4 (m40_D4.map Prod.fst) ((m40_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem m40_I5 : LevelN false m40_T 5 m40_D5 := levelStep m40_B m40_W m40_I4 (chunks 16 m40_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C5x0
))
noncomputable def m40_D6 : List StD := [
([cw5,cw31,cw0,cw1,cw6,cw4,cw10],[[10001,10000],[10004,10046],[10017,20013],[10003,10001],[10001,10003],[10013,10001],[10004,10027],[10017,10005],[10009,10006],[10006,10009],[20073,10006],[10012,10004],[10016,10004],[10004,10016],[10004,10014],[],[10017,10019],[10017],[20023,10019],[20023],[]]),
([cw5,cw2,cw75,cw1,cw33,cw4],[[10006,10001,10000,20268],[10004,20271,10001],[10017,10001,10023,20318],[10013,10001,10055,20268],[10015,10001,10041,10080],[10004,10005,10027,10006],[10017,10006,10033,10005],[10020,10006,10013,10005],[10015,10006,10028,10081],[10029,10093,10017,10004],[10013,10004,10039,10014],[10015,10004,20262,10077],[10020,10017,10013,20268],[10043,10017,10018],[10015,10013,10019,10020]]),
([cw5,cw2,cw0,cw1,cw71,cw6,cw4],[[10001,10000],[10004,10046],[10017,20190],[10013,10001],[10003,10001],[10001,10003],[10004,10027],[10017,10005],[20073,10006],[10009,10006],[10006,10009],[10036],[10004,10014],[10020,10004],[10004,10038],[10017],[],[10017,10019],[10020,10013],[10013,10019],[20007,10019]]),
([cw5,cw2,cw0,cw1,cw33,cw13,cw10],[[10001,10000],[10091,10001],[10007,10002],[10001,10049],[10019,10001],[10042,10008],[10077,10092],[10007,10024],[10006,10005],[10005,10006],[10008,10025],[10077,10007],[10077,10038],[],[20262,10008],[10007,20024],[10043],[10007,10017],[10019],[],[20085,10008]]),
([cw5,cw2,cw0,cw1,cw6,cw38,cw10],[[10001,30000],[10004,10046],[10017,20013],[10003,10001],[10001,10003],[10013,10001],[10004,10027],[10017,20230],[10009,10006],[10006,10009],[10028],[10012,10004],[10016,10004],[10004,10027],[10004,10014],[],[10017,10019],[10017],[20023,10019],[20023],[20073,10013]]),
([cw5,cw2,cw0,cw3,cw94,cw8],[[10006,10001,10000,20172],[10068,20063,10001],[10013,10003,10055,10001],[10018,10003,10041,10001],[10017,10001,10021,10003],[10073,10005,10090,10006],[20238,10009,10013,10006],[10018,10005,10028,10006],[10017,10006,10011,10005],[10013,10073,20238,10074],[10015,10073,10018,20063],[10011,20317,10017,10073],[10018,10013,10019,20063],[10017,20238,10013],[10011,20259,10017,10018]]),
([cw5,cw2,cw0,cw3,cw22,cw14],[[10006,10001,10000,20005],[10022,20242,10012],[10042,10003,10008,10001],[10018,10001,10021,20035],[10040,10001,10010,10003],[10012,10005,10030,10006],[10008,10009,10025,10006],[10018,10006,10011,10005],[10010,10006,10026,10009],[10013,10016,10008,10012],[10011,10012,10018,10036],[10015,10012,10010,10016],[10018,10008,10011,10013],[10010,10008,10019,20061],[10010,10011,10015,10018]]),
([cw5,cw2,cw0,cw6,cw39,cw8],[[10009,10001,20064,30000],[10004,20064,10001],[10018,10003,10008,10001],[10013,10001,10055,10003],[10017,10001,10021,10003],[10004,20069,10009],[10018,10009,10025,20064],[10015,20064,10013],[10017,20316,10009],[10079,10016,10018,10004],[10013,10004,20238,10030],[10011,10058,10017],[20238,10018,10013],[20064,10008,10017],[10017,20016,10013]]),
([cw5,cw2,cw1,cw71,cw3,cw4,cw13],[[10001,10000],[10007,10002],[10053,10001],[10003,10001],[10001,10003],[10004,10046],[10007,10024],[10016,10006],[10009,10006],[10006,10009],[10004,10027],[10007,10017],[10007,10017],[10007,10065],[10036],[10016,10039],[10038],[10004,10014],[20110,10038],[10004,10014],[]]),
([cw18,cw11,cw0,cw1,cw3,cw4,cw54],[[10005,20275],[10004,10027],[],[10008,10013],[10005,20273],[10005,20274],[],[10007,10002],[10013,10008],[20276],[],[10029,10007],[10004,10014],[10004,10010],[10004,20159],[10007,10017],[10007,10018],[10007,10002],[10008,10020],[10013,10008],[]]),
([cw18,cw44,cw0,cw1,cw3,cw4],[[10001,20011,10000],[10004,10000,10027,20079],[],[10020,20011,10000],[10015,10000,10028,20011],[10004,20079,10061],[10007,10001,10023,20150],[10020,10003,10049,10001],[10015,10001,10050,10003],[10029,10012,10007,10004],[10020,10004,10039,10014],[10015,10004,10038,10016],[10020,10007,20277,10017],[10037,10007,10015,10018],[10015,20085,10019]]),
([cw18,cw7,cw0,cw1,cw6,cw4,cw10],[[],[10004,10027],[],[],[10000,30000],[20073,10013],[10004,10046],[10017,20013],[10003,10001],[10001,10003],[20277],[10012,10004],[10016,10004],[10004,10016],[10004,10014],[],[10017,10019],[10017],[20023,10019],[20023],[]]),
([cw31,cw25,cw1,cw3,cw4],[[20291,10004,10085,20018,10027,87],[20291,10002,10085,20307,10052,10066],[20291,10008,10086,10025,10085],[20291,10010,10085,10026,10086],[20156,10029,10063,20188,10002,10004],[20291,10042,10004,20308,10008,10014],[20307,10040,10004,20309,10010,10064],[20291,10008,10002,20203,10067,30000],[20307,10010,10002,10068,10029],[20291,10010,10008,10019,10020]]),
([cw31,cw0,cw1,cw27,cw3,cw4],[[10004,10005,10027,20004],[10002,20036,10024],[],[10008,20004,10005],[10010,10005,10045,20036],[20285,10051,10002],[20004,20036,14],[10013,10004,10008,10014],[10015,10004,10010,20195],[],[10008,10002,10013,20184],[10010,10002,10015,20036],[10020,10003,10008,10001],[10037,10001,10010,10003],[10010,10008,10019,10020]]),
([cw31,cw0,cw9,cw3,cw6,cw4],[[10004,10087,10027,10006],[10017,10006,20013,10087],[20013,10009,10006],[10002,10009,10052,10006],[10010,10006,10026,10009],[20191,20013,30000,10004],[10013,10004,20190,10071],[10023,10016,10002,10004],[10015,10004,10010,10016],[20013,10017],[20013,10003,10002],[10040,10017,10010,10003],[],[10010,10013,10072,20013],[10010,10002,10015,10023]]),
([cw16,cw11,cw0,cw1,cw3,cw4,cw54],[[10005,20284],[10004,30000],[10007,10011],[],[10005,20281],[10005,20282],[],[10007,10002],[10003,10008],[20287],[],[10011,10007],[10004,10014],[10004,10010],[10004,20159],[10007,10017],[10007,10018],[10007,10002],[10008,10020],[20018,10008],[]]),
([cw16,cw11,cw0,cw1,cw6,cw4],[[10001,10075,20025,20148,83],[10004,10075,20278,20004,83],[10017,20004,10075],[],[10010,10075,10031,20004],[],[10017,10001,20288,20004,30000],[10020,10003,10008,10001],[10015,10001,10010,10003],[10011,20289,10017,10004],[10020,20161,10008,10004],[10015,10004,10010,20159],[],[10010,10017,10015,20237],[10010,10008,10015,10020]]),
([cw16,cw44,cw0,cw1,cw3,cw4],[[],[10004,10000,10044,20092],[10007,20011,10000],[],[10015,10000,10031,20021],[10004,20092,10061],[10007,10001,10011,20182],[10020,10003,10049,10001],[10015,10001,10050,10003],[10011,10012,10007,10004],[10020,10004,10039,10014],[10015,10004,10038,10016],[10020,10007,20025,10017],[10037,10007,10015,10018],[10015,20021,10019]]),
([cw16,cw7,cw0,cw6,cw4,cw8],[[],[10004,10062,10044,20237],[],[10015,10062,20025,30000],[10017,20016,10062],[10004,20237,10046],[10018,10003,10008,10001],[10015,10001,10041,10003],[10017,10001,10011,10003],[10029,10016,10018,10004],[10015,10004,20238,10016],[10011,10058,10017],[20238,10018,10015],[20025,10008,10017],[]]),
([cw16,cw0,cw1,cw27,cw3,cw4],[[10004,10005,20278,20004,83],[10002,20004,10005],[10001,20004,10005],[],[10010,10005,10031,20004],[20285,10051,10002],[20004,20056,1,10004],[10020,10004,10008,10014],[10015,10004,10010,20159],[],[10008,10002,20004,20286,30000],[10010,10002,10015,20285],[10020,10003,10008,10001],[10037,10001,10010,10003],[10010,10008,10019,10020]]),
([cw32,cw25,cw0,cw1,cw3,cw4],[[10001,10006,20001,20200,30000],[20029,10005,10022,10006],[10002,10006,10011,10005],[10008,10009,10034,10006],[10010,10006,10031,10009],[],[10011,10001,10002,20313],[10020,10003,10008,10001],[10015,10001,10010,10003],[10011,10022,10002,20186],[10020,10053,10008,10022],[10015,10022,10010,10053],[10008,10002,20004,10011],[10010,10002,10015,10029],[10010,10008,10019,10020]]),
([cw32,cw0,cw1,cw77,cw3,cw4],[[10004,10005,10030,10006],[10007,10006,10021,10005],[10001,10006,20021,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[10021,10012,10007,10004],[20057,10004,10001,10014],[10020,10004,10039,10014],[10019,10004,10038,10016],[10001,10007,20043,10021],[10020,10007,20069,10017],[10037,10007,10019,10018],[10020,10003,10049,10001],[10037,10001,10019,10003],[10019,20058]]),
([cw2,cw11,cw0,cw1,cw3,cw22,cw4],[[10001,20170],[10004,10027],[20018,10005],[10008,10047],[20004,10005],[10005,10045],[],[10001,20036],[10013,10008],[10001,20036],[10001,10010],[20158,10004],[10004,10014],[20156,10004],[10004,10010],[10008,10013],[],[10010,10015],[10008,10013],[10008,10019],[10010,10015]]),
([cw2,cw11,cw0,cw1,cw53,cw6,cw4],[[10001,20025],[10004,10027],[10017,10011],[20004,10013],[10008,10047],[10005,10045],[],[10017,30000],[],[20154,10008],[10001,10010],[10011,10004],[10004,10014],[20297],[10004,10010],[10017],[],[10017,10015],[20004,10008],[10013,10010],[10008,10015]]),
([cw2,cw11,cw0,cw1,cw37,cw4],[[10001,10005,20021,20024,75],[10004,10005,10027,20004],[10007,20004,10024],[10008,20004,10005],[10010,10005,10045,20004],[],[10007,10001,10002,20036],[10013,10003,10008,10001],[10019,10001,10010,10003],[10011,20156,10007,10004],[10013,10004,10008,10014],[10019,10004,10010,20159],[10008,10007,10013,10017],[10010,10007,10019,10018],[10010,10008,10019,10020]]),
([cw2,cw11,cw0,cw1,cw6,cw4,cw10],[[10001,20025],[10004,10027],[10017,10011],[10020,10005],[10005,10031],[20004,10013],[],[10017,20190],[10003,10001],[10001,10003],[10013,10001],[10011,10004],[10020,10004],[10004,10038],[10004,10014],[],[10017,10019],[10017],[20024,10019],[20004],[]]),
([cw2,cw11,cw0,cw27,cw3,cw6,cw4],[[10005,91],[10004,10027],[10017,10011],[20288,10013],[10002,10024],[10005,10045],[],[],[10013,30000],[10002],[10015,10010],[10011,10004],[10004,10014],[20151,10002],[10004,10010],[10017],[20002,10002],[10017,10010],[],[10013,10019],[10002,10015]]),
([cw2,cw11,cw0,cw3,cw22,cw4],[[10001,10005,20021,20163,79],[10004,10005,10027,20163],[10008,20018,10047],[10007,20018,10005],[10010,10005,10045,20163],[],[10013,10003,10008,10001],[10007,10001,10002,20036],[10015,10001,10010,10003],[10013,10004,10008,10014],[10011,20158,10007,10004],[10015,10004,10010,20163],[10007,10008,10017,10013],[10010,10008,10019,20024],[10010,10007,10015,10018]]),
([cw2,cw11,cw0,cw3,cw6,cw4,cw8],[[10001,20025],[10004,10027],[20237,10013],[10018,10005],[10005,10028],[10017,10011],[],[10013,10001],[10018,10001],[10001,10003],[10017,10003],[10004,10014],[10029,10004],[10004,20303],[10011,10004],[],[10013,10019],[10017],[10018],[20163,10017],[]]),
([cw2,cw11,cw1,cw3,cw53,cw4,cw13],[[10001,20147],[10007,10024],[10008,10047],[20159,10005],[10005,10045],[10004,10027],[10007,10002],[20296],[],[10001,10010],[],[10007,10017],[10007,10002],[10007,10065],[10011,10007],[],[10008,10038],[10004,10014],[20024,10010],[10004,10014],[]]),
([cw2,cw11,cw1,cw3,cw4,cw14],[[10063,10005,10044,20001],[10065,20156,10083],[10008,20156,10005],[20243,10005,20156,51],[10004,10005,10027,20156],[10065,10063,20298,10051],[10013,10064,10008,10063],[20243,10063,20160,10064],[10004,10063,20024,10064],[10008,10065,10013,10011],[20243,10065,20156],[20156,10011,10004],[20299,10008,20243,10020],[10004,10008,10014,10020],[]]),
([cw2,cw11,cw1,cw3,cw4,cw13,cw10],[[10001,10048],[10007,10024],[10020,10005],[10005,20264],[10004,10027],[20159,10005],[10007,10002],[10064,10001],[10001,10064],[],[20160,10001],[10007,10017],[10007,10065],[10011,10007],[10007,10017],[20024],[10004,10014],[],[],[],[10004,10014]]),
([cw2,cw11,cw1,cw3,cw14],[[20243,10063,10005,10044,4],[20156,10065,83,10083,10005],[20243,10008,84,10005],[20243,10004,10005,20300,10027,51],[20243,10065,10063,20056,4,10051],[20243,10013,10064,10008,10063],[20243,10004,10063,20160,10010,10064],[20156,10008,10065,20157,10013,10011],[20156,10010,10011,10004,10065],[20299,10004,10008,20301,10014,10020]]),
([cw2,cw11,cw1,cw3,cw13,cw8],[[10001,10005,10048,20130],[10065,20159,10083],[10008,20159,10005],[10004,10005,10027,20159],[10010,20159,10005],[10065,10001,20302,20195,30000],[10013,10064,10008,10001],[],[10038,10001,10010,10064],[10008,10065,10013,20303],[10043,20159],[],[10004,10013,10014,10008],[10010,10008,10038,10013],[20159,4,10004]]),
([cw2,cw167,cw0,cw1,cw3,cw4],[[10001,20021,10000],[10004,10000,10027,20022],[10007,20079,10000],[10020,20021,10000],[10015,10000,10028,20021],[10004,20002,10061,10001],[10007,10001,10011,20150],[10020,10003,20021,10001],[10015,10001,10050,10003],[10011,10012,10007,10004],[10020,10004,10039,10014],[10015,10004,10038,20147],[10020,10007,20025,10017],[10037,10007,10015,10018],[10015,20021,10019]]),
([cw2,cw84,cw0,cw1,cw6,cw4],[[10001,20025,10013],[10004,10000,10027,20026],[10017,20277,10011],[10008,20025,10047],[10010,10000,10045,20025],[10004,10013,10061,10001],[10017,10001,10011,10013],[10020,10003,10008,10001],[10015,10001,10010,10003],[10011,10012,10017,10004],[10020,20025,10004],[10015,10004,10010,20176],[],[10010,10017,10015,20025],[10010,10008,10015,10020]]),
([cw2,cw169,cw0,cw1,cw3,cw4],[[10001,10005,20021,20011,0],[10004,10005,10027,20012],[10007,20011,10005],[10020,20011,10013],[10015,10005,10028,20011],[10004,20002,10001],[10007,10001,10023,20150],[10013,10003,10049,10001],[10015,10001,20011,10003],[10011,10016,10007,10004],[10013,10004,10039,10014],[10015,10004,10038,10016],[10020,10007,10013,10017],[10037,10007,10015,10018],[10015,10013,10019,10020]]),
([cw2,cw44,cw0,cw62,cw1,cw3,cw4],[[10001,10000],[10004,10027],[20011,10000],[10007,10024],[10020,10000],[10000,10031],[10004,10061],[10001,20021],[10007,20181],[10003,10001],[10001,10003],[10004,10014],[10012,10007],[10004,10014],[10004,10016],[],[10020,20021],[10037,10019],[10007,10017],[10007,10018],[10019]]),
([cw2,cw44,cw0,cw1,cw3,cw4,cw13],[[10001,10000],[10000,10048],[10007,10024],[10020,10000],[10000,20173],[10000,20022],[20160,10001],[10007,10011],[10003,10001],[10001,10003],[20011,10001],[10011,10007],[10016,10039],[10038],[],[10007,10017],[10007,10018],[10011,10007],[20306,10038],[20011,10020],[]]),
([cw2,cw44,cw0,cw1,cw6,cw4],[[10001,20025,10013],[10004,10000,10027,20026],[10017,20277,10011],[10020,20025,10000],[10015,10000,10028,20025],[10004,10013,10061,10001],[10017,10001,10011,10013],[10020,10003,10049,10001],[10015,10001,10050,10003],[10011,10012,10017,10004],[10020,10016,10039,10004],[10015,10004,10038,10016],[],[10084,10017,20025],[20025,85,10015]]),
([cw2,cw172,cw0,cw1,cw3,cw4],[[10001,20021,10000],[10004,10000,10027,20022],[10007,20011,10000],[10020,20021,10013],[10015,10000,10028,20021],[10004,20002,10046],[10007,10001,10011,20174],[10020,10003,10013,10001],[10015,10001,10041,10003],[10011,10012,10007,10004],[10013,10004,10039,10014],[10015,10004,10038,10016],[10020,10007,10013,10017],[10037,10007,10015,10018],[10015,10013,10019,10020]]),
([cw2,cw25,cw0,cw1,cw6,cw4,cw10],[[10001,72],[10005,10022],[10006,10011],[10009,10006],[10006,10009],[20004,10006],[],[10001,20064],[10003,10001],[10001,10003],[10013,10001],[10022,20186],[10053,10022],[10022,10053],[10013,10022],[],[10011,10019],[20190,10013],[20024,10019],[20004],[]]),
([cw2,cw25,cw0,cw3,cw22,cw4],[[10001,10006,20205,20163,80],[20029,10005,10022,10006],[10008,10009,10025,10006],[10002,10006,10052,10005],[10010,10006,10026,10009],[],[10042,10003,10008,10001],[10011,10001,10002,20036],[10040,10001,10010,10003],[10013,10053,10008,10022],[10011,10022,10002,20186],[10015,10022,10010,10053],[10002,10008,10011,10013],[10010,10008,10019,20024],[10010,10002,10015,10029]]),
([cw2,cw25,cw0,cw3,cw6,cw4,cw8],[[10001,69],[10005,10022],[10009,10006],[10009,10006],[10006,10009],[10006,10011],[],[10013,10001],[10003,10001],[10001,10003],[10001,10003],[10013,10022],[10053,10022],[10022,10053],[10022,10053],[],[10013,10019],[20191,10013],[20311,10015],[20163,10011],[]]),
([cw2,cw25,cw12,cw3,cw6,cw4],[[10004,10006,10027,20202],[20291,20186,30000,10022],[20186,10009,10067],[10002,10009,10052,10006],[10010,10006,10026,10009],[],[10067,10004,20310,10017],[10035,10003,10002,10004],[10040,10004,10010,10003],[20186,10053,10067],[20186,10053,10002],[10037,10022,10010,10053],[],[10010,10067,10088,20186],[10010,10002,10068,10035]]),
([cw2,cw176,cw0,cw3,cw22,cw4],[[10001,10006,20205,20163,80],[20029,10005,10022,10006],[10008,10009,10025,10006],[10002,10006,10052,10005],[10010,10006,10026,10009],[],[10042,10003,10008,10001],[10011,10001,10002,20036],[10040,10001,10010,10003],[10013,10053,10008,10022],[10011,10022,10002,20186],[10015,10022,10010,10053],[10002,10008,10011,10013],[10010,10008,10019,20024],[10010,10002,10015,10029]]),
([cw2,cw0,cw1,cw90,cw3,cw4,cw10],[[10005,10022],[10002,10052],[10001,20205],[10009,10006],[10006,10009],[20004,10006],[10022,10002],[10022,10001],[10016,10022],[10022,10016],[20314,10022],[10001,10002],[10002,10011],[10002,10023],[10002,10011],[10003,10001],[10001,10003],[20057,10001],[20024],[],[]]),
([cw2,cw0,cw1,cw9,cw71,cw3,cw4],[[10004,10027],[10002,10052],[10001,10005],[20013,10006],[10009,10006],[10006,10009],[10051],[20186],[10004,10014],[10004,10014],[10004,10038],[],[10002,20034],[10002,20190],[10002,10019],[20043,10001],[10003,10001],[10001,10003],[10020,10039],[10037,10019],[10019]]),
([cw2,cw0,cw1,cw196,cw27,cw3,cw4],[[10004,10027],[10002,10024],[20004,10005],[10003,10005],[10020,10005],[10005,10045],[10051],[10004,10014],[20291,10004],[10004,10014],[10004,10010],[10002,20150],[],[10002,20190],[10002,10015],[],[],[10010,10019],[20036],[10037,10010],[10010,10019]]),
([cw2,cw0,cw1,cw197,cw3,cw4],[[10004,10005,10027,20004],[10007,20004,10024],[10001,20004,10005],[10008,20004,10005],[10010,10005,10045,20004],[10029,10051,10007],[20004,10004,10014],[10020,10004,10008,10014],[10015,10004,10010,20159],[10001,10007,20036,10002],[10008,10007,20304,10017],[10010,10007,10015,10018],[10020,10003,10008,10001],[10015,10001,10010,10003],[10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw198,cw3,cw4],[[10004,10005,10027,20004],[10007,20004,10024],[10001,10005,20021,20024,1],[10008,20004,10005],[10010,10005,10045,20004],[10011,20156,10007,10004],[20004,10004,10001],[10013,10004,10008,10014],[10037,10004,10010,20159],[10001,10007,20036,10002],[10008,10007,10013,10017],[10010,10007,10043,10018],[10013,10003,10008,10001],[10037,10001,10010,10003],[10010,10008,10037,10020]]),
([cw2,cw0,cw1,cw27,cw3,cw53,cw4],[[10004,10027],[10002,10024],[10001,10005],[10008,10047],[20004,10005],[10005,10045],[10051],[20029,10004],[10004,10014],[10004,10014],[10004,10010],[],[10002,30000],[10002],[10002,10015],[20018,10008],[20004,10001],[10001,10010],[],[10008,10019],[10015,10010]]),
([cw2,cw0,cw1,cw27,cw3,cw4,cw54],[[10004,10027],[10002,10024],[10003,10005],[10008,10047],[10005,10045],[10005,20282],[20290,10002],[20291,10004],[10004,10014],[10004,10010],[10004,20195],[],[10002,10013],[10002,20028],[10002],[10003,10008],[20024,10010],[20004],[10008,10020],[10013,10008],[]]),
([cw2,cw0,cw1,cw27,cw3,cw4,cw10],[[10004,10027],[10002,10024],[10001,10005],[10020,10005],[10005,10031],[20004,10005],[10051],[20029,10004],[10004,10014],[10004,10038],[10004,10014],[],[10002,20190],[10002,10019],[10002,20002],[10003,10001],[10001,10003],[30000,10001],[10019],[],[]]),
([cw2,cw0,cw1,cw200,cw3,cw4],[[10004,10005,10027,20205],[10002,20023,10024],[10001,20029,10005],[10008,20029,10047],[10010,10005,10045,20029],[10011,10012,10002,10004],[20004,20029,1,10004],[10013,10004,10008,10014],[10015,10004,10010,20179],[],[10008,10002,10013,10011],[10010,10002,10015,20029],[10020,10003,10008,10001],[10037,10001,10010,10003],[10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw201,cw3,cw4],[[10004,10005,10027,20305],[10002,20013,10005],[10001,20013,10005],[10008,20013,10047],[10010,10005,10045,20013],[10023,10051,10002],[20004,20013,1,10004],[10013,10004,10008,10014],[10015,10004,10010,10016],[],[10008,10002,10013,20013],[10010,10002,10015,10023],[10020,10003,10008,10001],[10037,10001,10010,10003],[10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw202,cw3,cw4],[[10004,10005,10027,20174],[10023,20150,10011],[10001,20174,10005],[10020,20182,10013],[10015,10005,10028,20174],[10011,10012,20174,10004],[20002,20174,4,10004],[10013,10004,10039,10014],[10015,10004,10038,10016],[],[10020,10023,10013,10011],[10037,10011,10015,10023],[10020,10003,10013,10001],[10037,10001,10015,10003],[10015,10013,10019,10020]]),
([cw2,cw0,cw1,cw3,cw217,cw4],[[10004,10005,10027,20024],[10007,20018,10005],[10008,20018,10047],[10001,10005,20021,20024,1],[10010,10005,10045,20024],[10011,20158,10007,10004],[10013,10004,10008,10014],[20004,10004,20024,10001],[10015,10004,10010,20024],[10008,10007,10013,10017],[10001,10007,20036,10002],[10010,10007,10015,10018],[10003,10013,10001,10008],[10010,10008,10019,20024],[10015,10001,10010,10003]]),
([cw2,cw0,cw1,cw3,cw53,cw4,cw54],[[10004,10027],[10007,10024],[10008,10047],[10003,10005],[10005,10045],[10001,20021],[10011,10007],[10004,10014],[10004,10014],[10004,10010],[10004,10001],[10007,10017],[10007,10002],[10007,10018],[10007,10002],[],[10008,20006],[20295,10008],[20276,10010],[20024,10001],[]]),
([cw2,cw0,cw1,cw3,cw219,cw4],[[20179,10005,10022,10006],[10002,10006,10052,10005],[10008,10009,10025,10006],[10001,10006,20205,20024,1],[10010,10006,10026,10009],[10011,10022,10002,20312],[10013,10053,10008,10022],[20004,10022,20024,10001],[10015,10022,10010,10053],[10008,10002,10013,10011],[10001,10011,20036,10002],[10010,10002,10015,10029],[10003,10042,10001,10008],[10010,10008,10019,20024],[10040,10001,10010,10003]]),
([cw2,cw0,cw9,cw51,cw6,cw4],[[10004,10005,10027,10006],[10017,10006,20013,10005],[20013,10009,10006],[10002,10009,10052,10006],[10010,10006,10026,10009],[20191,10053,10004],[10013,10004,20190,10014],[10023,10016,10002,10004],[10015,10004,10010,10016],[20013,10017],[10020,10003,10002,10017],[10040,10017,10010,10003],[],[10010,10013,10019,20013],[10010,10002,10015,10023]]),
([cw2,cw0,cw9,cw33,cw6,cw4],[[10004,10005,10027,10006],[10017,10006,20013,10005],[20013,10006,10013],[10002,10009,10052,10006],[10010,10006,10026,10009],[20191,10067],[10013,10004,20190,10014],[10023,10016,10002,10004],[10015,10004,10010,10016],[20013,10017,10013],[10042,10003,10002,10017],[10040,10017,10010,10003],[],[10010,10013,10019,20013],[10010,10002,10015,10023]]),
([cw2,cw0,cw9,cw3,cw95,cw4],[[10004,10005,10027,10006],[10017,10006,20013,10005],[20013,10009,10006],[10002,10009,10052,10006],[10010,10006,10026,10009],[20191,10053,10004],[10013,10004,20190,10014],[10021,10016,10002,10004],[10015,10004,10010,10016],[20013,10017],[20206,10003,10017],[10040,10017,10010,10003],[10002,20013,10013],[10010,10013,10019,20013],[10010,10002,10015,10023]]),
([cw2,cw0,cw9,cw6,cw4,cw47],[[10004,10005,10027,10006],[10017,10006,20013,10005],[10002,10009,10052,10006],[10019,10006,20013,10009],[20013,10006,10013],[20191,10067],[10089,10016,10002,10004],[10019,10004,20190,10016],[10013,10004,20214,10014],[10042,10003,10002,10017],[10043,10017,10003],[20013,10017,10013],[20315,10002,10019],[20131,10002,10013],[]]),
([cw2,cw0,cw27,cw3,cw6,cw4],[[10004,10005,10027,20286],[10017,20184,10005],[20190,20286,30000,10013],[10002,20286,10024],[10010,10005,10045,20293],[10011,91],[10013,10004,20190,10014],[20151,20294,4,10002,10004],[10015,10004,10010,20292],[20190,10017,10013],[20150,10003,10002,10017],[10037,10017,10010,10003],[],[10010,10013,10019,20190],[10010,10002,10015,20002]]),
([cw2,cw0,cw27,cw3,cw4,cw8],[[10004,10005,10027,20285],[10018,20036,10005],[10008,20285,10005],[10015,10005,10028,20036],[10002,20036,10024],[10029,20036,10004],[10013,10004,10008,10014],[10015,10004,20194,20195,30000],[20285,10051],[10020,10018,10008,10001],[10043,10018],[20036,10001,10002],[10015,10008,10019,10020],[10002,10008,20002,10013],[]]),
([cw2,cw1,cw27,cw3,cw4,cw13],[[10002,20195,10024],[10001,20195,10005],[10008,20159,10005],[10010,10005,10045,20195],[10004,10005,10027,20159],[],[10008,10002,10013,20292],[10010,10002,20195,30000],[10051,20159],[10020,10064,10008,10001],[10038,10001,10010,10064],[20036,20159,84,10004],[10010,10008,10038,10020],[10004,10013,10014,10008],[]]),
([cw11,cw164,cw0,cw1,cw3,cw4],[[],[],[10007,20004,10002,20056],[10013,20275,10008,20018],[10015,20079,20275,10010],[10027,20004],[10007,20004,10002,10005],[10020,20018,10008],[10015,10005,10010,20274],[10029,20056,10007],[10013,10004,10008,10014],[10015,10004,10010,20130],[10008,10007,10013,10017],[10010,10007,10015,10018],[10010,10008,10019,10020]]),
([cw11,cw165,cw0,cw1,cw3,cw4],[[],[],[10007,20021,10002,20056],[10020,20284,10008,20021],[10015,20021,10010,20284],[20018,5],[10007,20004,10002,10005],[10020,20018,10008],[10015,10005,10010,20282],[10011,20092,10004],[10020,10004,10008,10014],[10015,10004,10010,20130],[10008,10007,20148,10017],[10010,10007,10015,10018],[10010,10008,10019,10020]]),
([cw11,cw0,cw1,cw3,cw4,cw38],[[],[10007,10001,10002,20036],[10013,10003,10008,10001],[10028,10001,20273,10003],[10005,10001,20274,10003],[10029,20156,10007,10004],[10013,10004,10008,10014],[10028,10004,20004,5],[10005,10004,20004,10027],[10008,10007,10013,10017],[20004,10007,10018],[20004,10007,10018],[10028,10008,20076,10020],[20018,10008,10005,10013],[]]),
([cw11,cw0,cw1,cw3,cw4,cw39],[[],[10007,10001,10002,20004],[10020,10003,10008,10001],[10031,10001,20281,10003],[10005,10001,20282,10003],[10011,20156,10007,10004],[10020,10004,10008,10014],[10031,10004,20004,5],[10005,10004,20004,5],[10008,10007,20004,10017],[10031,10007,20004,10018],[20004,10007,10018],[20281,10008,10031,10020],[20018,10008,10005,10020],[]]),
([cw11,cw60,cw1,cw3,cw4],[[],[20278,10007,10044,20056,10002,83],[20018,10020,10003,10008,10044],[20272,10015,10044,30000,10010,10003],[20278,10029,83,10007],[20279,10020,10004,10008,10014],[20278,10015,10004,10010,5],[20278,10008,10007,20279,83,10082],[20278,10010,10007,10015,10018],[20018,10010,10008,20280,10019,10020]]),
([cw7,cw0,cw86,cw1,cw3,cw4],[[10004,20004,10046],[20023,10001,10000],[10007,10001,10002,20023],[10020,10003,10008,10001],[10015,10001,10041,10003],[10000,10004,20004,10027],[10029,10012,10007,10004],[10013,10004,10008,10014],[10015,10004,10038,20080],[10007,20011,10018,10000],[10008,20011,10013,10000],[10015,10000,10028,20011],[10008,10007,10013,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw7,cw0,cw87,cw1,cw3,cw4],[[10004,20004,10046],[20021,10001,10000],[10007,10001,10002,20029],[10020,10003,10008,10001],[10015,10001,10041,10003],[10000,10004,20004,10044],[10011,10012,10007,10004],[10020,10004,10008,10014],[10015,10004,10038,20147],[10007,20011,10018,10000],[10008,20021,10000],[10015,10000,10031,20021],[10008,10007,20025,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw7,cw0,cw1,cw3,cw6,cw4,cw38],[[10004,10046],[10017,20013],[10003,10001],[10003,10001],[10001,10003],[10001,10000],[10012,10004],[10004,10014],[10016,10004],[10004,10016],[10004,10027],[10017],[],[10017,10028],[10017,10000],[],[10013,30000],[20014,10013],[20023,10028],[20023,10000],[]]),
([cw7,cw0,cw1,cw3,cw38,cw10],[[10004,20076,10046],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10000,10003],[10028,20011],[10029,10012,10007,10004],[10020,10004,10039,10014],[10000,10004,10038,10027],[10028,10004,20084,10014],[10020,10007,30000,10017],[10037,10007,10000,10018],[20234,10007,10028,10017],[10019,20085],[],[20011,3,10000]]),
([cw7,cw0,cw1,cw3,cw39,cw8],[[10004,20004,10046],[10018,10001,10023,20000],[10020,10003,10008,10001],[10015,10001,10000,10003],[10031,10001,10003],[10029,10012,10018,10004],[10020,10004,10008,10014],[10000,10004,20146,10044],[10031,10012,20011,10004],[10008,10018,20073,20025,30000],[10043,10018],[],[10015,10008,10000,10020],[20283,10008,10031,10020],[20011,20016,3,10000]]),
([cw7,cw0,cw1,cw6,cw4,cw39],[[10004,20004,10046],[10017,10001,10011,20215],[10020,10003,10008,10001],[10031,10001,10003],[20025,10001,10062],[10011,10058,10017],[10020,10016,10008,10004],[10031,10004,20004,10016],[10062,10004,20146,10044],[],[10031,10017,20073,30000],[20073,10017,10062],[20025,10008,10031],[20025,10008,10062],[]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C6x0 : levelOK false m40_T m40_t 5 (m40_D5.map Prod.fst) ((m40_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C6x1 : levelOK false m40_T m40_t 5 (m40_D5.map Prod.fst) ((m40_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C6x2 : levelOK false m40_T m40_t 5 (m40_D5.map Prod.fst) ((m40_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C6x3 : levelOK false m40_T m40_t 5 (m40_D5.map Prod.fst) ((m40_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C6x4 : levelOK false m40_T m40_t 5 (m40_D5.map Prod.fst) ((m40_D6.drop (4*16)).take 16) = true := by decide +kernel
theorem m40_I6 : LevelN false m40_T 6 m40_D6 := levelStep m40_B m40_W m40_I5 (chunks 16 m40_D6 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C6x0
  · exact m40_C6x1
  · exact m40_C6x2
  · exact m40_C6x3
  · exact m40_C6x4
))
noncomputable def m40_D7 : List StD := [
([cw5,cw18,cw2,cw0,cw1,cw6,cw4,cw10],[[10001,20069],[10001,30000],[10004,10046],[10017,20013],[10003,10001],[10001,10003],[10013,10001],[],[10004,10027],[],[],[10019,30000],[20073,10013],[10004,10027],[20230],[10009,10006],[10006,10009],[20073,10006],[10012,10004],[10016,10004],[10004,10016],[10004,10014],[],[10017,10019],[10017],[20023,10019],[20023],[]]),
([cw5,cw31,cw34,cw0,cw1,cw3,cw4],[[10006,10001,10000,20023],[20023,10001,10003],[10004,20004,10046],[10007,10001,10002,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10006,20023,10009],[10004,10005,10027,10006],[10007,10006,10024,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[],[10007,20011,10018,20023],[10008,20011,10039,20079],[],[10029,10012,10007,10004],[10013,10004,10008,10014],[10038,20080],[10008,10007,10013,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw31,cw0,cw1,cw78,cw3,cw4],[[10006,10001,10000,20023],[10004,20004,10046],[10007,10001,10002,20023],[20023,10001,10003],[10042,10003,10008,10001],[10037,10001,10060,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,10006,20023,10009],[10008,10009,10025,10006],[10037,10006,20023,10009],[10035,10012,10004],[20023,10004,20004,5],[10013,10004,10008,10014],[10037,10004,10038,20080],[20023,10007,10018],[10008,10007,10013,10017],[10037,10007,10043,10018],[10008,20011,10039,20010],[],[20023,10008,10037]]),
([cw5,cw31,cw0,cw1,cw3,cw6,cw4],[[10006,10001,10000,20014],[10004,20009,10046],[10017,10001,20013,20014,30000],[10013,10003,10055,10001],[20011,10003,20013,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20014,10005],[20073,10009,10013,10006],[20011,10009,20053,10006],[10010,10006,10026,10009],[20081,10012,10017,10004],[10013,10004,20004,10014],[20039,10016,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20016],[],[10010,10013,10019,30000],[10010,20023,10015,20082]]),
([cw5,cw31,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20004,10046],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10004,10005,10027,10006],[10018,10006,20016,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw5,cw31,cw0,cw1,cw3,cw4,cw10],[[10006,10001,10000,20011],[10004,20076,10046],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20011,14,10001],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,20011,10006],[10019,10006,20011,10009],[20011,3,10006],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20039,10004,20084,10014],[10020,10007,30000,10017],[10037,10007,10019,10018],[20000,10007,20082,10017],[10019,20085],[],[]]),
([cw5,cw16,cw2,cw0,cw6,cw4,cw8],[[10013,10001,10055,20025],[10009,10001,20064,30000],[10004,20064,10001],[10018,10003,10008,10001],[10015,10001,10041,10003],[10017,10001,10021,10003],[],[10004,10013,10030,20237],[],[10015,10013,20064,30000],[10017,20016,10013],[10004,20069,10009],[10018,10009,10025,20064],[10015,20064,10009],[10017,20016,10011],[10029,10016,10018,10004],[10015,10004,20238,10016],[10011,10058,10017],[20238,10018,10015],[20064,10008,10017],[]]),
([cw5,cw50,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20004,10046],[10018,10001,10023,20000],[10042,10003,10008,10001],[10015,10001,10041,10003],[20057,10001,20044,10003],[10004,10005,10030,10006],[10018,10006,20060,10005],[10008,10009,10025,10006],[10015,10006,20016,10009],[20011,10006,20060,10005],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,20073,20064,9],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20064,10020],[]]),
([cw5,cw50,cw0,cw1,cw6,cw4],[[20064,10006,10001,10062,7],[20064,10004,12],[20064,10017,10001,20073,10021,7],[20064,10042,10003,10008,10001],[20064,10040,10001,10010,10003],[20069,10004,10075,20004,10030,10006],[20073,10017,10006,10011,10075],[20064,10008,10009,10025,10006],[20064,10010,10006,10026,10009],[20073,10011,10058,20004,10017],[20248,10020,10016,10008,10004],[20064,10015,10004,20004,10010,10016],[],[20064,10010,10017,20073,10015,9],[20064,10010,10008,10015,10020]]),
([cw5,cw160,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw5,cw32,cw57,cw0,cw1,cw3,cw4],[[10006,10001,10000,20092],[20057,20063,33,10001],[10004,20063,10046],[10007,10001,10002,20227],[10020,10003,10049,10001],[10015,10001,10041,10003],[20058,10005,10006],[10004,10005,20272,10006],[10007,10006,10011,10005],[10020,10009,10034,10006],[10015,10006,10031,10009],[],[10007,20057,10017,20109],[10020,20011,10039,20057],[10015,20057,10038,20011],[10011,20061,10007,10004],[10020,10004,10039,10014],[10015,10004,10038,20063],[10020,10007,20248,10017],[10037,10007,10015,10018],[10015,20248,10019,10020]]),
([cw5,cw32,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20000],[10020,10003,10008,10001],[10015,10001,10041,10003],[20057,10001,20044,10003],[10004,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10034,10006],[10015,10006,20016,10009],[20011,10006,20142,10005],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,20073,20064,9],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20064,10020],[]]),
([cw5,cw32,cw0,cw1,cw6,cw4],[[20064,10006,10001,10062,7],[20064,10004,90,10001],[20064,10017,10001,20073,10021,7],[20064,10020,10003,10008,10001],[20064,10015,10001,10010,10003],[20069,10004,10075,20031,10030,10006],[20073,10017,10006,10011,10075],[20064,10008,10009,10034,10006],[20064,10010,10006,10031,10009],[20073,10011,10058,20004,10017],[20248,10020,10016,10008,10004],[20064,10015,10004,20004,10010,10016],[],[20064,10010,10017,20073,10015,9],[20064,10010,10008,10015,10020]]),
([cw5,cw161,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20023],[10013,10003,10008,10001],[10015,10001,10041,10003],[20057,10001,20044,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[10008,10009,10013,10006],[10015,10006,10028,10009],[20011,10006,20142,10005],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20064],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20064,10013],[]]),
([cw5,cw2,cw23,cw0,cw3,cw22,cw4],[[10006,10001,10000,20005],[20057,10001,20103,20061,89],[10022,20098,10012],[10042,10003,10008,10001],[10011,10001,10021,20035],[10040,10001,10010,10003],[20057,10006,20104,20096,80],[10012,10005,10030,10006],[10008,10009,10025,10006],[10029,10006,10011,10005],[10010,10006,10026,10009],[],[10008,20057,20061,9],[],[10010,20057,20061,30000],[10013,10016,10008,10012],[10011,10012,10035,10036],[10015,10012,10010,10016],[10029,10008,10011,10013],[10010,10008,10019,20061],[10010,10011,10015,10029]]),
([cw5,cw2,cw26,cw0,cw1,cw37,cw4],[[10006,10001,10000,20015],[20057,10003,20058,10001],[10004,20063,10046],[10007,10001,10002,20039],[10013,10003,10055,10001],[10040,10001,10010,10003],[20058,10005,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10013,10006],[10010,10006,10026,10009],[],[10007,20057,10017,20039],[],[10010,20057,10038,20063],[10011,10016,10007,10004],[10013,10004,10039,10014],[10019,10004,10010,10016],[10020,10007,10013,10017],[10010,10007,10019,10018],[10010,10013,10019,10020]]),
([cw5,cw2,cw26,cw1,cw52,cw3,cw4],[[10006,10001,10000,20015],[20089,10003,20247,10001],[10007,10001,10002,20039],[10004,20063,10046],[10013,10003,10055,10001],[10040,10001,10010,10003],[20247,10005,10006],[10007,10006,10024,10005],[10004,10005,10027,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[10007,20089,10017,20039],[],[],[10010,20089,10038,20063],[10016,10011,10004,10007],[10020,10007,10013,10017],[10010,10007,10043,10018],[10013,10004,10039,10014],[10037,10004,10010,10016],[10010,10013,10037,10020]]),
([cw5,cw2,cw174,cw0,cw3,cw22,cw4],[[10006,10001,10000,20005],[20057,10001,20103,20061,89],[10022,20098,10012],[10042,10003,10008,10001],[10011,10001,10021,20035],[10040,10001,10010,10003],[20057,10006,20104,20096,80],[10012,10005,10030,10006],[10008,10009,10025,10006],[10029,10006,10011,10005],[10010,10006,10026,10009],[],[10008,20057,20061,9],[],[10010,20057,20061,30000],[10013,10016,10008,10012],[10035,10036],[10015,10012,10010,10016],[10029,10008,10011,10013],[10010,10008,10019,20061],[10010,10011,10015,10029]]),
([cw5,cw2,cw175,cw0,cw1,cw37,cw4],[[10006,10001,10000,20015],[20057,10003,20058,10001],[10004,20063,10046],[10007,10001,10002,20039],[10013,10003,10055,10001],[10040,10001,10010,10003],[20058,10005,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10013,10006],[10010,10006,10026,10009],[],[10007,20057,10017,20039],[],[10010,20057,10038,20063],[10011,10016,10007,10004],[10039,10014],[10019,10004,10010,10016],[10020,10007,10013,10017],[10010,10007,10019,10018],[10010,10013,10019,10020]]),
([cw5,cw2,cw74,cw1,cw12,cw3,cw4],[[10006,10001,10000,20009],[10004,10003,10046,10001],[10017,10001,20244,20039,35],[10053,20039,10001],[10013,10003,10055,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20245,10005],[10016,20039,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[10035,10036,10017],[],[10013,10004,20039,10014],[10010,10004,10038,20039],[],[10020,10017,10013],[10010,10017,10073,10035],[10020,10016,10013,20064],[10037,20064,10010,10016],[10010,10013,10074,10020]]),
([cw5,cw2,cw68,cw1,cw3,cw4,cw13],[[10006,10001,10000,20004],[10053,10001,10016,10003],[10018,10001,10021,20004],[10042,10003,10008,10001],[10038,10001,20258,10003],[10022,20004,10012],[10016,10006,10032,10009],[10018,10006,10011,10005],[10008,10009,10025,10006],[10038,10006,20171,10009],[10012,10005,10030,10006],[10011,10016,10018,20080],[10008,10016,10039,20124],[10038,20089,20004,10016],[],[10008,10018,10013,10011],[10038,10018,20171],[10012,10011,10036,10018],[20171,10008,10038,10077],[20016,10013,10012,10008],[]]),
([cw5,cw2,cw68,cw1,cw3,cw13,cw8],[[10006,10001,10000,20171],[10053,10001,10016,10003],[10018,10001,10023,20171],[10042,10003,10008,10001],[10022,20004,10012],[10038,10001,20171,10003],[10016,10006,10032,10009],[10018,10006,10033,10005],[10008,10009,10025,10006],[10012,10005,10030,10006],[10038,10006,20171,10005],[10029,10016,10018,20080],[10008,10016,10039,20043],[],[],[10008,10018,10013,20257],[10012,20004,10018],[],[10015,10013,10012,10008],[20257,10008,10077],[20004,10012,10036]]),
([cw5,cw2,cw57,cw0,cw62,cw1,cw3,cw4],[[10001,10000],[20043,10001],[10004,10046],[10001,20228],[10007,10002],[10003,10001],[10001,10003],[10005,10006],[10004,10027],[10006,10005],[10007,10024],[10009,10006],[10006,10009],[],[20057,20010],[10007,10017],[10020,10039],[10019,10038],[10004,10014],[20061,10007],[10004,10014],[10004,10038],[],[10020,20063],[10037,10019],[10007,10017],[10007,10018],[10019]]),
([cw5,cw2,cw57,cw1,cw3,cw4,cw13],[[10006,10001,10000,20160],[10053,20063,10001],[10007,10001,10002,20213],[10013,10003,10055,10001],[10038,10001,20263,10003],[10004,20063,10046],[10016,10005,10032,10006],[10007,10006,10024,10005],[10020,10009,10013,10006],[10038,10006,20264,10009],[10004,10005,10027,10006],[10007,10016,10017,20039],[10013,10016,10039,20089],[10038,20089,10016],[],[10020,10007,10013,10017],[10038,10007,20039,10065],[20061,10011,10004,10007],[20063,10013,10038],[10004,10013,10014,10020],[]]),
([cw5,cw2,cw75,cw1,cw3,cw4],[[20064,10006,10001,10000,35],[20064,10004,4,10046],[20064,10017,10001,20043,10021,35],[20064,10013,10003,10055,10001],[20064,10015,10001,10041,10003],[20069,10004,10005,20127,10027,10006],[20082,10017,10006,20137,10011,10005],[20064,10020,10009,10013,10006],[20064,10015,10006,10028,10009],[20061,10011,10012,20039,10017,10004],[20082,10013,10004,20091,10039,10014],[20064,10015,10004,20063,10038,10016],[20082,10020,10017,20064,10013],[20064,10037,10017,20016,10015,10018],[20064,10015,10013,10019,10020]]),
([cw5,cw2,cw75,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20043],[10013,10003,10055,10001],[10015,10001,10041,10003],[20064,10001,20141,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[10020,10009,10013,10006],[10015,10006,10028,10009],[20082,10006,20142,10005],[10029,10012,10018,10004],[10013,10004,10039,10014],[10015,10004,20039,10016],[20061,10012,20082,10004],[10020,10018,10013,20064],[10043,10018],[],[10015,10013,10019,10020],[20082,20140,30000,10013],[]]),
([cw5,cw2,cw0,cw86,cw1,cw3,cw4],[[10006,10001,20023,30000],[10004,20004,10046],[20057,10001,20058,10003],[10007,10001,10002,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[10004,20023,10006],[20011,10006,20057,10009],[10007,10006,10024,20023],[10008,10009,10025,10006],[10015,10006,10028,10009],[20057,10004,20004,10027],[10029,10012,10007,10004],[10013,10004,10008,10014],[10015,10004,10038,20080],[10007,20011,10018,20023],[10008,20011,10013,20057],[10015,20057,10028,20011],[10008,10007,10013,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw2,cw0,cw87,cw1,cw3,cw4],[[10009,10001,20057,30000],[10004,20057,10001],[20057,10001,10003],[10007,10001,10002,20044],[10020,10003,10008,10001],[10015,10001,10041,10003],[10004,20058,10009],[20057,3,10009],[10007,10009,10024,20060],[10008,10009,10025,20057],[10015,20057,10009],[20058,10004,20004,10030],[10011,10012,10007,10004],[10020,10004,10008,10014],[10015,10004,10038,20089],[10007,20011,10018,20142],[10008,20057,10039],[10015,20057,10031],[10008,10007,20064,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw2,cw0,cw15,cw6,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10013,10001,10055,20016],[10018,10003,10008,10001],[10015,10001,10041,10003],[10017,10001,20013,10003],[10004,10005,10027,10006],[20016,10006,10013],[10018,10009,10025,10006],[10015,10006,10028,10009],[10017,10006,20070,10005],[10013,10004,20237,10014],[10029,10016,10018,10004],[10015,10004,20238,10016],[20237,10058],[],[10015,10013,10019,20016],[],[20238,10018,10015],[20131,10008,10017],[]]),
([cw5,cw2,cw0,cw76,cw6,cw4],[[20249,10006,10001,10000,7],[20249,10014,12],[20249,10017,10001,20250,10055,7],[20249,10042,10003,10008,10001],[20249,10040,10001,10010,10003],[20251,10014,10005,20252,10076,10006],[20250,10017,10006,10013,10005],[20249,10008,10009,10025,10006],[20249,10010,10006,10026,10009],[20250,10013,10058,20253,10017,10014],[20254,10029,10016,10008,10014],[20249,10015,10014,20253,10010,10016],[],[20249,10010,10017,20250,10019,9],[20249,10010,10008,10015,10029]]),
([cw5,cw2,cw0,cw88,cw3,cw4,cw8],[[10006,10001,10000,20000],[10022,20004,10012],[10018,10001,10023,20000],[10042,10003,10008,10001],[10043,10001,10078,10003],[10011,10001,10021,10003],[10012,10005,10030,10006],[10018,10006,10033,20000],[10008,10009,10025,10006],[10043,10006,20259,10009],[20000,10006,10011],[10029,10012,10018,20000],[10013,10016,10008,10012],[10043,10012,20004,10016],[10011,10012,20115,10036],[10008,10018,20000,20091,9],[10043,10018,20000],[],[20259,10008,10043,10079],[20061,10008,10013],[]]),
([cw5,cw2,cw0,cw188,cw3,cw4],[[20062,10006,10001,10000,5],[20062,10014,5],[20062,10007,10001,20042,10002,7],[20062,10042,10003,10008,10001],[20062,10040,10001,10010,10003],[20068,10014,10005,20031,10030,10006],[20084,10007,10006,20126,10024,10005],[20062,10008,10009,10025,10006],[20062,10010,10006,10026,10009],[20000,10011,10012,20004,10007,10014],[20084,10020,10014,20062,10008],[20062,10019,10014,20004,10010,10016],[20084,10008,10007,20091,7,10017],[20062,10010,10007,20125,10019,10018],[20062,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw63,cw3,cw4,cw10],[[10001,10000],[10004,10046],[10024,10052],[10001,20044],[10003,10001],[10001,10003],[20232,10001],[10004,10027],[10024],[20011,10005],[10020,10005],[10005,10031],[20000,10005],[10012,10024],[10012,10004],[10004,10014],[10004,10016],[10004,10014],[],[10024,20069],[10024,10019],[10024,20069],[10020,20060],[10037,10019],[20000,20060],[10019],[],[]]),
([cw5,cw2,cw0,cw1,cw51,cw78,cw3,cw4],[[10001,10000],[10004,10046],[10007,10002],[10003,10001],[10001,10003],[10003,10001],[10001,10003],[10004,10027],[10007,10024],[10009,10006],[10006,10009],[10009,10006],[10006,10009],[10036],[10004,10014],[10004,20009],[10004,10014],[10004,10038],[10007,10017],[10007,10018],[10007,10017],[10007,10018],[20057,20010],[],[10037,10038],[10020,10039],[],[20007,10037]]),
([cw5,cw2,cw0,cw1,cw51,cw6,cw4],[[10006,10001,10000,20014],[10004,20009,10046],[10017,10001,20013,20014,30000],[10013,10003,10055,10001],[10020,10003,10049,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20230,10005],[20073,10009,10013,10006],[10020,10009,10034,10006],[10010,10006,10026,10009],[20102,10036],[10013,10004,20004,10014],[10020,10016,10039,10004],[10015,10004,10010,10016],[20073,10017,10013],[],[10010,10017,10015,20016],[],[10010,10013,10019,20087],[10010,20007,10015,10020]]),
([cw5,cw2,cw0,cw1,cw205,cw3,cw4],[[10006,10001,10000,20004],[10004,20004,10046],[10007,10001,10002,20004],[20057,10001,20058,10003],[10042,10003,10008,10001],[10015,10001,10041,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,10006,20057,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[10029,10012,10007,10004],[20057,10004,20004,10014],[10020,10004,10008,10014],[10015,10004,10038,20004],[20011,10007,20023,10018],[10008,10007,20004,10017],[10037,10007,10015,10018],[10008,20011,10039,20057],[10015,20057,10019,20011],[10015,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw206,cw3,cw4],[[10006,10001,10000,20015],[10004,20063,10046],[10007,10001,10002,20039],[20057,10003,20058,10001],[10013,10003,10055,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20058,10005,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[10011,10016,10007,10004],[20011,10004,20004,20063,5],[10013,10004,10039,10014],[10037,10004,10010,10016],[20057,10007,20039,10017],[10020,10007,10013,10017],[10010,10007,10043,10018],[10013,20011,20063,7],[10010,20057,10038,20011],[10010,10013,10037,10020]]),
([cw5,cw2,cw0,cw1,cw71,cw3,cw4],[[10006,10001,10000,20010],[10004,20010,10046],[10007,10001,10002,30000],[20057,20010,0,10001],[10020,10003,10049,10001],[10019,10001,10050,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,20010,3,10006],[10020,10009,10034,10006],[10019,10006,10031,10009],[10035,10036],[20063,10004,20004,10014],[10020,10004,10039,10014],[10019,10004,10038,30000],[20000,10007,20039,10017],[10020,10007,30000,10017],[10037,10007,10019,10018],[10020,20011,10039,20057],[10037,20057,10019,20011],[10019,20007,10020]]),
([cw5,cw2,cw0,cw1,cw207,cw3,cw4],[[10006,10001,10000,20109],[10004,20039,10046],[10017,10001,20034,20039,35],[20057,20039,0,10001],[10013,10003,10055,10001],[10015,10001,10041,10003],[10004,10005,10027,10006],[10017,10006,20137,10005],[20011,20039,3,10006],[10020,10009,10013,10006],[10015,10006,10028,10009],[10035,10036],[20063,20039,4,10004],[10013,10004,10039,10014],[10015,10004,10038,20039],[],[10020,10017,10013],[10037,10017,10015,10018],[10020,20011,10013,20064],[10037,20057,10015,20082],[10015,10013,10019,10020]]),
([cw5,cw2,cw0,cw1,cw12,cw6,cw4,cw10],[[10001,10000],[10004,10046],[10017,20190],[20064,10001],[10003,10001],[10001,10003],[10013,10001],[10004,10027],[10017,10005],[30000,10006],[10009,10006],[10006,10009],[20004,10006],[10036],[],[10020,10004],[10004,10038],[10004,10014],[],[],[10017,10019],[10017],[10020,10039],[10037,10019],[30000,10013],[20007,10019],[20007],[]]),
([cw5,cw2,cw0,cw1,cw43,cw3,cw14],[[10006,10001,10000,20005],[10022,20242,10012],[10018,10001,10021,20035],[20000,10001,20061,35],[10042,10003,10008,10001],[10040,10001,10010,10003],[10012,10005,10030,10006],[10018,10006,10011,10005],[20000,10006,20105,20096,51],[10008,10009,10025,10006],[10010,10006,10026,10009],[10011,10012,10018,10036],[20000,10012,20004,20061,12],[10013,10016,10008,10012],[10015,10012,10010,10016],[20000,10018,20061,30000],[10008,10018,10013,10011],[10010,10011,10015,10018],[],[],[10010,10008,10019,20061]]),
([cw5,cw2,cw0,cw1,cw211,cw3,cw14],[[10006,10001,10000,20005],[10022,20242,10012],[10018,10001,10021,20035],[20000,10001,20061,35],[10042,10003,10008,10001],[10040,10001,10010,10003],[10012,10005,10030,10006],[10018,10006,10011,10005],[20000,10006,20105,20096,51],[10008,10009,10025,10006],[10010,10006,10026,10009],[10011,10012,10018,10036],[20000,10012,20004,20061,12],[10013,10016,10008,10012],[10015,10012,10010,10016],[20000,10018,20061,30000],[10008,10018,10013,10011],[10010,10011,10015,10018],[],[],[10019,20061]]),
([cw5,cw2,cw0,cw1,cw72,cw4,cw10],[[10006,10001,10000,20011],[10004,20265,10001],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[10013,20011,10001],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10005,10034,10006],[10019,10006,20266,10009],[20011,5,10006],[10011,10016,10007,10004],[10020,10004,10039,20178],[10019,10004,10038,10016],[10013,10004,20084,10014],[10020,10007,20087,10017],[10038,10007,10019,10018],[20004,10007,10013,10017],[10019,20057,10038,10020],[],[]]),
([cw5,cw2,cw0,cw1,cw33,cw3,cw4,cw13],[[10001,10000],[10053,10001],[10007,10002],[10001,20260],[10042,10008],[10001,10010],[20011,10001],[10005,10006],[10007,10024],[10006,10005],[10008,10025],[10006,10026],[10005,10006],[10016,10007],[10016,20004],[10016,10008],[20043],[],[10007,20163],[10007,10017],[10007,10018],[20061,10007],[],[10010,20004],[20057,20084],[10008,30000],[20011,10008],[]]),
([cw5,cw2,cw0,cw1,cw33,cw3,cw13,cw8],[[10001,10000],[10053,10001],[10018,10023],[10001,20261],[10042,10008],[10015,10001],[10001,10010],[10005,10006],[10018,10005],[10006,10005],[10008,10025],[10005,10006],[10006,10005],[10016,10018],[10016,20004],[10016,10008],[],[20257,10010],[10018,8],[10018,20238],[10043],[],[],[10015,10019],[],[10015,10008],[20262],[20061,10010]]),
([cw5,cw2,cw0,cw1,cw33,cw6,cw4],[[10006,10001,10000,20014],[10004,20131,10001],[10017,10001,20013,20131,30000],[10013,10001,10055,20131],[10042,10003,10008,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20077,10005],[20073,10006,10013,10005],[10008,10009,10025,10006],[10010,10006,10026,10009],[20250,10058,10017],[10013,10004,20004,10014],[20039,10016,10004],[10015,10004,10010,10016],[20073,10017,10013,20131],[],[10010,10017,10015,20016],[],[10010,10013,10019,20073],[10010,10008,10015,20268]]),
([cw5,cw2,cw0,cw1,cw33,cw4,cw10],[[10006,10001,10000,20085],[10004,20269,10001],[10007,10001,10002,20223],[10020,10001,10049,20085],[10019,10001,10050,10080],[10042,20085,10008],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10006,10034,10005],[10019,10006,20236,10081],[10008,20085,10025],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,30000,10077],[20270,10004,10008,10014],[10020,10007,20023,20085,8],[10043,10007,10018],[10008,10007,20268,10017],[10019,20057,10020],[],[]]),
([cw5,cw2,cw0,cw1,cw33,cw4,cw65],[[10006,10001,10000,20268],[10004,20271,10001],[10017,10001,10023,20131],[10013,10001,10055,20268],[10015,10001,10041,10080],[10042,20268,10008],[10004,10005,10027,10006],[10017,10006,10033,10005],[10020,10006,10013,10005],[10015,10006,10028,10081],[10008,20268,10025],[10029,10058,10017],[10013,10004,10039,10014],[10015,10004,20262,10077],[20270,30000,10004],[10020,10017,10013,20268],[10043,10017,10018],[],[10015,10013,10019,10020],[],[]]),
([cw5,cw2,cw0,cw1,cw92,cw4],[[20011,10006,10001,10000,5],[20065,10004,5],[20011,10007,10001,20013,10002,12],[20011,10042,10003,10008,10001],[20011,10040,10001,10010,10003],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,10008,10009,10025,10006],[20011,10010,10006,10026,10009],[20115,10029,10036,20007,10007],[20011,10013,10004,20004,10008,10014],[20007,10015,10004,20004,10010,10016],[20011,10008,10007,20014,10013,10017],[20007,10010,10007,10015,10018],[20011,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw92,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20036],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[10029,10036,10018],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10036],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw218,cw4],[[10006,10001,10000,20005],[10022,20098,10012],[10011,10001,10021,20035],[10042,10003,10008,10001],[20057,10001,20103,20061,2],[10040,10001,10010,10003],[10012,10005,10030,10006],[10029,10006,10011,10005],[10008,10009,10025,10006],[20057,10006,20104,20096,1],[10010,10006,10026,10009],[10011,10012,10035,10036],[10013,10016,10008,10012],[20000,10012,20004,20061,5],[10015,10012,10010,10016],[10008,10029,10013,10011],[20000,10011,20023,20061,6],[10010,10011,10015,10029],[20057,10008,20091,20061,4],[10010,10008,10019,20061],[10010,20057,20061,4]]),
([cw5,cw2,cw0,cw1,cw3,cw21,cw14],[[10006,10001,10000,20003],[10022,20098,10012],[10011,10001,10021,20035],[20061,10003,10001],[20061,10003,10001],[10040,10001,10010,10003],[10012,10005,10030,10006],[10029,10006,10011,10005],[20000,10009,20032,10006],[20000,10009,20032,10006],[10010,10006,10026,10009],[10011,10012,10035,10036],[20002,10016,20004,10012],[20002,10016,20004,10012],[10015,10012,10010,10016],[20000,10029,20061,10011],[20000,10029,20061,10011],[10010,10011,10015,10029],[],[10010,20061,10019],[10010,20061,10019]]),
([cw5,cw2,cw0,cw1,cw3,cw221,cw4],[[10006,10001,10000,20004],[10014,20004,10061],[10018,10001,10023,20004],[10042,10003,10008,10001],[20057,10001,20256,10003],[10015,10001,10041,10003],[10014,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[20011,10006,20104,10005],[10015,10006,10028,10009],[10029,10012,10018,10014],[10039,10014],[20004,10012,10014],[10015,10014,20004,12],[10008,10018,20004,20091,9],[20000,10029,20023,10018],[10043,10018],[20011,10008,20091,10039],[10015,10008,10019,10039],[10015,20057,10019,20125]]),
([cw5,cw2,cw0,cw1,cw3,cw94,cw4],[[10006,10001,10000,20009],[10053,20063,10001],[10017,10001,10021,20009],[10013,10003,10055,10001],[20057,10003,20256,10001],[10040,10001,10010,10003],[10016,10005,10032,10006],[10017,10006,10011,10005],[20004,10009,10013,10006],[20058,10005,20104,10006],[10010,10006,10026,10009],[10011,10016,10017,20009],[10013,10016,20004,20124,9],[20063,10016,5],[10038,20128,10016],[20004,10017,10013],[20000,10011,20014,10017],[10010,10017,20009,20063,30000],[20011,10013,20091,20063,7],[10010,10013,10038,20063],[10010,20057,10038,20063]]),
([cw5,cw2,cw0,cw1,cw3,cw95,cw4],[[10006,10001,10000,20014],[10004,20009,10046],[10017,10001,20013,20014,30000],[10013,10003,10055,10001],[20057,10003,20044,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20077,10005],[20073,10009,10013,10006],[20011,10009,20060,10006],[10010,10006,10026,10009],[20267,10036,10017],[10013,10004,20004,10014],[20063,10016,20007,10004],[10015,10004,10010,10016],[20073,10017,10013],[],[10010,10017,10015,20016],[20011,20014,5,10013],[10010,10013,10019,20087],[10010,20057,10015,20082]]),
([cw5,cw2,cw0,cw1,cw3,cw6,cw4,cw38],[[10001,30000],[10004,10046],[10017,20013],[10013,10001],[10003,10001],[10001,10003],[10001,10003],[10004,10027],[10017,20077],[10009,10006],[10009,10006],[10006,10009],[10006,10009],[10012,10004],[10004,10014],[10016,10004],[10004,10016],[10004,10027],[10017],[],[10017,10028],[10017,20064],[],[10013,30000],[20014,10013],[20023,10028],[20023,20064],[]]),
([cw5,cw2,cw0,cw1,cw3,cw6,cw14],[[10006,10001,10000,20003],[10022,20009,10012],[10011,10001,10021,20035],[10013,10003,10055,10001],[20061,10003,10001],[10040,10001,10010,10003],[10012,10005,10030,10006],[20081,10006,10011,10005],[20073,10009,10013,10006],[20000,10009,20032,10006],[10010,10006,10026,10009],[10011,10012,20172,10036],[10013,10016,20004,10012],[20002,10016,20004,10012],[10015,10012,10010,10016],[20073,20061,7],[],[10010,10011,10015,20061],[],[10010,10013,10019,20061],[10010,20061,10015]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw97],[[10006,10001,10000,20021],[10004,20057,10001],[10007,10001,10002,20044],[10042,10003,10008,10001],[20057,10001,10003],[20057,10001,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[10008,10009,10025,10006],[20057,10006,10009],[20057,10006,10009],[10011,10012,10007,10004],[10013,10004,10008,10014],[20057,10004,20004,10016],[20057,10004,20004,10016],[10008,10007,10013,10017],[20057,10007,20016,10018],[20057,10007,20016,10018],[20057,10008,10020],[20057,10008,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw228],[[10006,10001,10000,20002],[10053,20063,10001],[10017,10001,10021,20034],[10013,10003,10055,10001],[10038,10001,20063,10003],[20057,20063,0,10001],[10016,10005,10032,10006],[10017,10006,10011,10005],[10020,10009,10013,10006],[10038,10006,20002,10009],[20058,10005,20104,10006],[10011,10016,10017,20039],[10013,10016,10039,20124],[10038,20128,10016],[20063,4,10016],[10020,10017,10013],[10038,10017,20039,10018],[20000,10011,20082,10017],[20063,10013,10038],[20011,10013,20091,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw229],[[10006,10001,10000,20125],[10014,20255,10001],[10018,10001,10023,20000],[10042,10003,10008,10001],[10019,10001,10050,10003],[20057,10001,20256,10003],[10014,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10019,10006,20125,10009],[20011,10006,20104,10005],[10029,10012,10018,10014],[10020,10014,10008],[10019,10014,20004,10016],[20004,10012,10014],[10008,10018,20073,20091,9],[10043,10018],[20000,5,10018],[10019,10008,10020],[20011,10008,20091,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw230],[[10005,10001,10000,20070],[10004,20077,10001],[10024,10001,10052,20231],[10042,10003,10008,10001],[10040,10001,10026,10003],[20057,10001,20044,10003],[10004,10005,10027,10009],[10024,10009,10005],[10008,10009,10025,10005],[10026,10005,10009],[20011,20070,3,10005],[10029,10012,10024,10004],[10013,10004,10008,10014],[10015,10004,10026,10016],[20004,10012,10004],[10008,10024,10013,20069],[10026,10024,10015,10018],[],[10026,10008,10019,10020],[20011,10008,20060,10025],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw231],[[10005,10001,10000,20235],[10004,20142,10001],[10018,10001,10021,20023],[10013,10003,10008,10001],[10015,10001,10041,10003],[20057,10001,20090,10003],[10004,10005,10027,10009],[10018,10009,10011,10005],[10008,10009,10025,10005],[10015,10005,10028,10009],[20057,20142,3,10005],[10011,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,10011],[10031,10018,10015],[],[10015,10008,10019,10020],[20057,10008,20064,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw232],[[10006,10001,10000,20011],[10004,20065,10001],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20057,20011,0,10001],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10034,10006],[10019,10006,20011,10009],[20011,3,10006],[10029,10036,10007],[10020,10004,10039,10014],[10019,10004,10038,10016],[20063,10004,20084,10014],[10020,10007,20087,10017],[10038,10007,10019,10018],[20000,10007,20082,10017],[10019,20085],[20011,5,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw233],[[10006,10001,10000,20082],[10004,20246,10001],[10017,10001,10023,20039],[10013,10003,10055,10001],[10015,10001,10041,10003],[20057,20082,0,10001],[10004,10005,10027,10006],[10017,10006,10033,10005],[10020,10009,10013,10006],[10015,10006,10028,10009],[20011,20082,3,10006],[10029,10036,10017],[10013,10004,10039,10014],[10015,10004,10038,10016],[20063,20082,4,10004],[10020,10017,10013],[10038,10017,10015,10018],[],[10015,10013,10019,10020],[20011,20082,5,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw81,cw8],[[10005,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[10040,10001,10026,10003],[10004,10005,10027,10009],[10018,10009,10033,10005],[10008,10009,10025,10005],[10015,10005,10028,10009],[10026,20016],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20069],[10043,10018],[],[10015,10008,10019,10025],[10026,10008,20069,10013],[20058,20016,3,10026]]),
([cw5,cw2,cw0,cw1,cw3,cw81,cw10],[[10005,10001,10000,20021],[10004,20065,10001],[10007,10001,10002,20044],[10020,10003,10049,10001],[10019,10001,10050,10003],[10040,20058,10001],[10004,10005,10027,10009],[10007,10009,10024,10005],[10020,10009,10034,10005],[10019,10005,10031,10009],[10026,20058],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20233,10004,10026,10014],[10020,10007,20069,10017],[10037,10007,10019,10024],[10026,10007,20069,10017],[10019,20058],[],[20058,3,10026]]),
([cw5,cw2,cw0,cw1,cw3,cw38,cw10],[[10006,10001,20011,30000],[10004,20065,10001],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[10028,20011,10001],[10004,20011,10006],[10007,10006,10024,20077],[10020,10009,10034,10006],[10019,10006,10031,10009],[10028,20011],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10027],[10028,10004,20084,10014],[10020,10007,30000,10017],[10037,10007,10019,10018],[20234,10007,10028,10017],[10019,20085],[],[20011,3,10028]]),
([cw5,cw2,cw0,cw1,cw3,cw39,cw8],[[10009,10001,20016,30000],[10004,20083,10001],[10018,10001,10023,20000],[10020,10003,10008,10001],[10015,10001,10041,10003],[10031,10001,10057,10003],[10004,20016,10009],[10018,10009,10033,20000],[10008,10009,10025,20016],[10015,20016,10009],[10031,20016],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20088,10030],[10031,10012,20011,10004],[10008,10018,20073,20064,30000],[10043,10018],[],[10015,10008,10019,10020],[20236,10008,10031,10020],[20011,20016,3,10015]]),
([cw5,cw2,cw0,cw1,cw3,cw97],[[20057,10006,10001,10000,6],[20057,10004,4,10046],[20057,10007,10001,20044,10002,7],[20057,10042,10003,10008,10001],[20057,10040,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20011,10007,10006,20060,10024,10005],[20057,10008,10009,10025,10006],[20057,10010,10006,10026,10009],[20000,10011,10012,20007,10007,10004],[20011,10013,10004,20062,10008,10014],[20057,10015,10004,20004,10010,10016],[20011,10008,10007,20064,10013,10017],[20057,10010,10007,20016,10015,10018],[20057,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw3,cw14,cw8],[[10006,10001,10000,20000],[10022,20004,10012],[10018,10001,10023,20000],[10042,10003,10008,10001],[10015,10001,10041,10003],[20000,10001,10003],[10012,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20000,10006,10005],[10029,10012,10018,10036],[10013,10016,10008,10012],[10015,10012,20004,10016],[20004,10012,10036],[10008,10018,10013,20061],[10043,20000],[],[10015,10008,10019,10020],[20061,10008,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw14,cw10],[[10006,10001,10000,20006],[10022,20242,10012],[10018,10001,10021,20035],[10020,10003,10049,10001],[10019,10001,10050,10003],[20061,4,10001],[10012,10005,10030,10006],[10018,10006,10011,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20000,20061,7,10006],[10011,10012,10018,10036],[10020,10016,10039,10012],[10019,10012,10038,10016],[20002,20243,4,20000,10012],[10020,10018,20061,10011],[10037,10011,10019,10018],[20000,10018,20061],[10019,20061],[],[20000,20057,4,20061,10019]]),
([cw5,cw2,cw0,cw1,cw3,cw14,cw234],[[10006,10001,10000,20006],[10022,20242,10012],[10018,10001,10021,20035],[10020,10003,10049,10001],[10019,10001,10050,10003],[20061,4,10001],[10012,10005,10030,10006],[10018,10006,10011,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20000,20061,7,10006],[10011,10012,10018,10036],[10020,10016,10039,10012],[10019,10012,10038,10016],[20002,20061,4,10012],[10020,10018,20061,10011],[10037,10011,10019,10018],[20000,20061,7,10018],[10019,20061],[],[]]),
([cw5,cw2,cw0,cw1,cw3,cw64,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20039],[10013,10003,10055,10001],[10015,20016,10001],[10038,10001,20013,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[10020,10009,10013,10006],[10015,10005,10028,10006],[10038,10006,20070,10005],[10029,10016,10018,10004],[10013,10004,10039,10014],[10015,10004,20004,10016],[10038,20016],[10020,10018,10013,20016],[10043,10018],[],[10015,10013,10019,10020],[20011,20140,6,10038],[20011,20016,4,10015]]),
([cw5,cw2,cw0,cw1,cw3,cw13,cw8,cw10],[[10001,10000],[10053,10001],[10018,10023],[10003,10001],[10019,10001],[10001,10003],[20038,10001],[10005,10006],[10018,10005],[10009,10006],[10005,10006],[10006,10005],[20004,10006],[10016,10018],[10016,10039],[],[10038],[20039,10016],[10018,20063],[10043],[],[10018],[10019],[30000,10038],[],[20061,10019],[20016,10019],[20004,10038]]),
([cw5,cw2,cw0,cw1,cw21,cw4,cw14],[[10006,10001,10000,20000],[10022,20004,10012],[10011,10001,10021,20000],[10042,10003,10008,10001],[20000,10001,10003],[20091,10001,20000,10003],[10012,10005,10030,10006],[10029,10006,10011,10005],[10008,10009,10025,10006],[20000,10006,10009],[20091,10006,20000,10009],[10011,10012,10035,10036],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[10008,10029,10013,10011],[20000,10011,10029],[20000,10011,10029],[20061,10008,10020],[20061,10008,10020],[]]),
([cw5,cw2,cw0,cw1,cw21,cw4,cw8],[[10006,10001,10000,20000],[10014,20004,10061],[10029,10001,10023,20000],[10042,10003,10008,10001],[10015,10001,10041,10003],[20091,10001,20000,10003],[10014,10005,10030,10006],[10029,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20100,10006,20000,10005],[10029,10012,10035,10014],[10013,10016,10008,10014],[10015,10014,20004,10016],[20004,10012,10014],[10008,10029,10013,20091],[10043,20091],[],[10015,10008,10019,10020],[20043,10008,10013],[]]),
([cw5,cw2,cw0,cw1,cw21,cw14],[[20000,10006,10001,10000,7],[20033,10022,4,10012],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10012,10005,20031,10030,10006],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10011,10012,20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10008,10029,20061,10013,10011],[20000,10010,10011,10015,10029],[20061,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw223,cw4],[[20091,10006,10001,10000,7],[20091,10014,12],[20091,10017,10001,20000,10021,7],[20091,10042,10003,10008,10001],[20091,10040,10001,10010,10003],[20072,10014,10005,20031,10030,10006],[20000,10017,10006,10011,10005],[20091,10008,10009,10025,10006],[20091,10010,10006,10026,10009],[20000,10011,10012,20004,10017,10014],[20063,10013,10016,10008,10014],[20091,10019,10014,20004,10010,10016],[20000,10008,7,10017],[20091,10010,10017,20000,10019,9],[20091,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw6,cw4,cw39],[[10009,10001,20064,30000],[10004,20064,10001],[10017,10001,10021,20215],[10020,10003,10008,10001],[10031,10001,10057,10003],[10013,10001,10055,10003],[10004,20069,10009],[10017,10009,10011,20073],[10008,10009,10025,20064],[10031,20064],[20064,7,10013],[10011,10058,10017],[10020,10016,10008,10004],[10031,10004,20004,10016],[10013,10004,20088,10030],[],[10031,10017,20073,30000],[20073,10017,10013],[20064,10008,10031],[20064,10008,10013],[]]),
([cw5,cw2,cw0,cw1,cw6,cw4,cw47],[[10006,10001,10000,20073],[10004,20004,10046],[10017,10001,20013,20215,30000],[10042,10003,10008,10001],[10019,10001,10050,10003],[10013,10001,10055,10003],[10004,10005,10027,10006],[10017,10006,20230,10005],[10008,10009,10025,10006],[10019,10006,20073,10009],[20073,10006,10013],[20250,10058,10017],[10020,10016,10008,10004],[10019,10004,20004,10016],[10013,10004,20115,10014],[],[10043,10017,20016],[20073,10017,10013],[20131,10008,10019],[20131,10008,10013],[]]),
([cw5,cw2,cw0,cw63,cw3,cw6,cw4],[[10005,10001,10000,20025],[10004,20009,10046],[10017,10001,10021,20014],[10013,10003,10055,10001],[10024,10003,10052,10001],[10040,10001,10010,10003],[10004,10005,10027,20071],[10017,20014,10011],[20069,7,10013],[10024,20069],[10010,10005,10026,20069],[10011,10012,10017,10004],[10013,10004,20072,10014],[20151,10016,10024,10004],[10015,10004,10010,10016],[20230,10017,10013],[20023,20069,3,10024],[10010,10017,10026,20069],[],[10010,10013,10019,20069],[10010,10024,10015,20069]]),
([cw5,cw2,cw0,cw63,cw3,cw4,cw8],[[10005,10001,10000,20016],[10004,20004,10046],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[10024,10001,10052,10003],[10004,10005,10027,20074],[10018,20016,10005],[10008,20016,10025],[10015,10005,10028,20016],[10024,20016],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10024],[10008,10018,10025,20060],[10043,10018],[20023,3,10024],[10015,10008,10019,10020],[10024,10008,20069,10013],[]]),
([cw5,cw2,cw0,cw91,cw3,cw4,cw8],[[10005,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20023],[10013,10003,10008,10001],[10015,10001,10041,10003],[10011,10001,10021,10003],[10004,10005,10027,10009],[10018,10009,10033,10005],[10008,10009,10025,10005],[10015,10005,10028,10009],[20011,20016,3,10011],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[10011,10012,20011,10004],[10008,10018,10013,20064],[10043,10018],[20023,3,10018],[10015,10008,10019,10020],[20011,10008,10011,10013],[]]),
([cw5,cw2,cw0,cw46,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10003,10023,10001],[10013,10003,10055,10001],[10015,10001,10041,10003],[10017,10001,20013,10003],[10004,10005,10027,10006],[10018,10009,10033,10006],[10020,10009,10013,10006],[10015,10006,10028,10009],[10017,10006,20070,10005],[10029,10016,10018,10004],[10013,10004,10039,10014],[10015,10004,20039,10016],[20002,10036,10017],[10020,10018,10013,20064],[10043,10018],[20039,4,10017],[10015,10013,10019,10020],[10017,20016],[]]),
([cw5,cw2,cw0,cw12,cw3,cw22,cw4],[[10006,10001,10000,20007],[10004,20113,10046],[20057,20007,79,10001],[10042,10003,10008,10001],[10007,10001,10002,20036],[10040,10001,10010,10003],[10004,10005,10027,10006],[20011,20007,6,10006],[10008,10009,10025,10006],[10007,10006,10024,10005],[10010,10006,10026,10009],[],[10013,10004,10008,10014],[10035,10036],[10015,10004,10010,20110],[20007,20011,6,10008],[20007,4,10007],[10043,20057,20011],[10007,10008,10017,10013],[10010,10008,10019,20007],[10010,10007,10015,10018]]),
([cw5,cw2,cw0,cw12,cw3,cw6,cw4,cw8],[[10001,10000],[10004,10046],[20064,10001],[10013,10001],[10018,10001],[10001,10003],[10017,10003],[10004,10027],[20016,10006],[10009,10006],[10018,10006],[10006,10009],[10017,10005],[],[10004,10014],[10035],[10004,20172],[10036],[20016,10013],[20016,10018],[10043],[20064,10017],[],[10013,10019],[10017],[10018],[20007,10017],[]]),
([cw5,cw2,cw0,cw33,cw6,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10013,10001,10055,20016],[10018,10003,10008,10001],[10015,10001,10041,10003],[10017,10001,20013,10003],[10004,10005,10027,10006],[20016,10006,10013],[10018,10009,10025,10006],[10015,10006,10028,10009],[10017,10006,20070,10005],[10013,10004,20237,10014],[10029,10016,10018,10004],[10015,10004,20238,10016],[20237,10058],[],[10015,10013,10019,20016],[],[20238,10018,10015],[20131,10008,10017],[]]),
([cw5,cw2,cw0,cw3,cw22,cw225,cw4],[[10006,10001,10000,20007],[10004,20113,10046],[10042,10003,10008,10001],[10007,10001,10002,20036],[20057,20007,79,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10008,10009,10025,10006],[10007,10006,10024,10005],[20011,20007,6,10006],[10010,10006,10026,10009],[10013,10004,10008,10014],[10035,10036],[],[10015,10004,10010,20110],[10007,10008,10017,10013],[20011,20007,6,10008],[10010,10008,10019,20007],[],[10010,10007,10015,10018],[20007,8,10010]]),
([cw5,cw2,cw0,cw3,cw6,cw13,cw8],[[10006,10001,10000,20172],[10053,20063,10001],[10013,10003,10055,10001],[10018,10003,10023,10001],[10015,20063,10001],[10017,10001,10021,10003],[10016,10005,10032,10006],[20238,10009,10013,10006],[10018,10009,10033,10006],[10015,10005,10028,10006],[10017,10006,10011,10005],[10013,10016,20238,20091,9],[10029,10016,10018,20064],[],[10011,20257,10017,10016],[],[10015,10013,10019,20238],[10017,20238,10013],[20063,30000,10018],[10010,8,10017,10018],[10011,20061,10017,10015]]),
([cw5,cw2,cw1,cw204,cw52,cw3,cw4],[[10006,10001,10000,20015],[10007,10001,10002,20039],[20089,10003,20247,10001],[10004,20063,10046],[10013,10003,10055,10001],[10040,10001,10010,10003],[10007,10006,10024,10005],[20247,10005,10006],[10004,10005,10027,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[20089,10007,20039,10017],[10016,10011,10004,10007],[10020,10007,10013,10017],[10010,10007,10043,10018],[],[],[10010,20089,10038,20063],[10039,10014],[10037,10004,10010,10016],[10010,10013,10037,10020]]),
([cw5,cw2,cw1,cw12,cw3,cw4,cw13,cw10],[[10001,10000],[10007,10002],[10053,10001],[10003,10001],[10001,10003],[10004,10046],[20038,10001],[10007,10024],[10016,10006],[10009,10006],[10006,10009],[10004,10027],[20004,10006],[],[10007,10017],[10007,10018],[10036],[10007,10017],[10016,10039],[10038],[20089,10004],[30000,10016],[20007],[10004,10014],[],[],[],[10004,10014]]),
([cw5,cw0,cw59,cw1,cw3,cw21,cw4],[[10022,20098,10012],[10006,10001,10000,20003],[10011,10001,10021,20241],[20096,10003,10001],[20104,10003,20239,10001],[10040,10001,10010,10003],[10005,10012,10006,10030],[10011,10012,10035,10036],[20002,10016,20004,10012],[20002,10016,20004,10012],[10015,10012,10010,10016],[10029,10006,10011,10005],[20000,10009,20032,10006],[20000,10009,20104,10006],[10010,10006,10026,10009],[20000,10029,20096,10011],[20000,10029,20096,10011],[10010,10011,10015,10029],[],[10010,20096,10019],[10010,20104,10019,20096]]),
([cw5,cw0,cw59,cw1,cw3,cw4,cw14],[[10022,20004,10012],[10006,10001,10000,20000],[10011,10001,10021,20000],[10042,10003,10008,10001],[20000,10001,10003],[20104,10001,20239,10003],[10005,10012,10006,10030],[10011,10012,10035,10036],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[10029,10006,10011,10005],[10008,10009,10025,10006],[20000,10006,10009],[20000,10006,10009],[10008,10029,10013,10011],[20000,10011,10029],[20000,10011,10029],[20096,10008,10020],[20104,10008,20096,10020],[]]),
([cw5,cw0,cw59,cw1,cw3,cw14],[[20033,10022,4,10012],[20000,10006,10001,10000,7],[20000,10011,10001,10021,7],[20096,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10005,10012,20031,10006,10030],[20000,10011,10012,20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10008,10029,20096,10013,10011],[20000,10010,10011,10015,10029],[20096,10010,10008,10019,10020]]),
([cw5,cw0,cw59,cw1,cw21,cw4],[[20033,10022,4,10012],[20000,10006,10001,10000,7],[20000,10011,10001,10021,7],[20096,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10005,10012,20031,10006,10030],[20000,10011,10012,20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10008,10029,20096,10013,10011],[20000,10010,10011,10015,10029],[20096,10010,10008,10019,10020]]),
([cw18,cw11,cw0,cw1,cw3,cw4],[[20004,10001,10005,20018,5,30000,53],[20004,10004,10005,10027,5],[],[20004,10008,5,10005],[20004,10010,10005,10028,30000],[],[20004,10007,10001,20056,10002,83],[20018,10013,10003,10008,10001],[20079,10015,10001,30000,10010,10003],[20004,10029,83,10007],[20009,10013,10004,10008,10014],[20004,10015,10004,10010,5],[20004,10008,10007,20009,10013,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20076,10019,10020]]),
([cw18,cw7,cw34,cw0,cw1,cw3,cw4],[[],[20011,10000,20023,30000],[10004,10000,10027,20004],[],[10008,20004,10000],[10015,10000,10028,20023],[20023,10001,10003],[10004,20004,10046],[10007,10001,10002,20023],[10020,10003,10008,10001],[10015,10001,10041,10003],[],[10007,20011,10018,20023],[10008,20011,10039,20079],[],[10029,10012,10007,10004],[10013,10004,10008,10014],[10038,20080],[10008,10007,10013,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw18,cw7,cw0,cw1,cw3,cw6,cw4],[[],[10004,10000,10027,20009],[],[20073,20014,7,10013],[],[10010,10000,10028,30000],[10004,20009,10046],[10017,10001,20013,20014,26],[20014,10003,10001],[20011,10003,20013,10001],[10015,10001,10010,10003],[20081,10012,10017,10004],[10013,10004,20004,10014],[20009,10016,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20016],[],[10010,10013,10019,30000],[10010,20023,10015,20082]]),
([cw18,cw7,cw0,cw1,cw3,cw4,cw8],[[],[10004,10000,10027,20004],[],[10008,20016,10013],[10015,10000,10028,20016],[],[10004,20004,10046],[10018,10001,10023,20023],[10020,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw18,cw7,cw0,cw1,cw3,cw4,cw10],[[],[10004,10000,10027,20076],[],[10020,20011,10000],[10019,10000,20011,30000],[20011,3,10000],[10004,20076,10046],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20011,30000,10001],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20079,10004,20084,10014],[10020,10007,30000,10017],[10037,10007,10019,10018],[20000,10007,20082,10017],[10019,20085],[],[]]),
([cw31,cw0,cw1,cw9,cw3,cw4],[[20013,10004,10005,20004,10027,10006],[20013,10002,10006,20023,10052,10005],[20013,10001,10006,7,10005],[20013,10008,10009,10025,10006],[20013,10010,10006,10026,10009],[20000,10023,10012,20036,10002,10004],[20038,12,86,30000],[20013,10013,10004,20004,10008,10014],[20023,10015,10004,20004,10010,10016],[],[20013,10008,10002,20014,10013,30000],[20023,10010,10002,10015,10023],[20013,10042,10003,10008,10001],[20013,10040,10001,10010,10003],[20013,10010,10008,10019,10020]]),
([cw16,cw11,cw0,cw1,cw3,cw4],[[20004,10001,10005,20018,5,30000,60],[20004,10004,10005,5,30000],[20004,10007,5,10005],[],[20004,10010,10005,10031,30000],[],[20004,10007,10001,20056,10002,30000],[20018,10020,10003,10008,10001],[20092,10015,10001,30000,10010,10003],[20004,10011,84,10007,10004],[20009,10020,10004,10008,10014],[20004,10015,10004,10010,5],[20004,10008,10007,20009,30000,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20006,10019,10020]]),
([cw16,cw7,cw34,cw0,cw1,cw3,cw4],[[],[20021,10000,30000],[10004,10000,10044,20004],[10007,20004,10011],[],[10015,10000,10031,20021],[20021,10001,10003],[10004,20004,10046],[10007,10001,10002,20029],[10020,10003,10008,10001],[10015,10001,10041,10003],[],[10007,20021,20004,10018],[10008,20021,10039],[],[10011,10012,10007,10004],[10020,10004,10008,10014],[10038,20147],[10008,10007,20025,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw16,cw7,cw0,cw1,cw3,cw6,cw4],[[],[10004,10000,10044,20009],[10017,20014,10011],[],[],[10010,10000,10031,20025],[10004,20009,10046],[10017,10001,10011,20014],[20025,10003,10001],[20021,10003,20029,10001],[10015,10001,10010,10003],[10011,10012,10017,10004],[20014,10004,20020,10014],[20009,10016,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20025],[],[10010,20025,10019],[10010,20021,10015,20025]]),
([cw16,cw7,cw0,cw1,cw3,cw4,cw8],[[],[10004,10000,10044,20004],[10018,20016,10000],[],[10015,10000,20016,30000],[20011,20016,3,10000],[10004,20004,10046],[10018,10001,10023,20000],[10020,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20029,10003],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,20073,20025,30000],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20025,10020],[]]),
([cw16,cw7,cw0,cw1,cw3,cw4,cw10],[[],[10004,10000,10044,20006],[10007,20011,10000],[],[10019,10000,10031,20021],[],[10004,20006,10046],[10007,10001,10002,20029],[10020,10003,10049,10001],[10019,10001,10050,10003],[20021,30000,10001],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20017,10014],[10020,10007,20025,10017],[10037,10007,10019,10018],[20000,10007,20025,10017],[10019,20021],[],[]]),
([cw16,cw7,cw0,cw1,cw6,cw4],[[],[20025,10004,10062,20004,10044,83],[20073,10017,7,10062],[],[20025,10010,10062,10031,30000],[20148,10004,30000,10046,10001],[20073,10017,10001,10011,7],[20025,10020,10003,10008,10001],[20025,10015,10001,10010,10003],[20073,10011,10058,20004,10017],[20009,10020,10016,10008,10004],[20025,10015,10004,20004,10010,10016],[],[20025,10010,10017,20073,10015,30000],[20025,10010,10008,10015,10020]]),
([cw50,cw0,cw1,cw9,cw3,cw4],[[20044,10004,10005,20004,10030,10006],[20013,10002,10006,20054,10052,10005],[20044,10001,10006,7,10005],[20044,10008,10009,10025,10006],[20044,10010,10006,10026,10009],[20000,10021,10012,20004,10002,10004],[20038,12,10022],[20013,10020,10004,20042,10008,10014],[20044,10015,10004,20004,10010,10016],[],[20013,10008,10002,20043,7,10021],[20044,10010,10002,20000,10015,10023],[20044,10042,10003,10008,10001],[20044,10040,10001,10010,10003],[20044,10010,10008,10019,10020]]),
([cw82,cw7,cw0,cw1,cw3,cw6,cw4],[[],[10004,10000,10027,20026],[10017,20014,10011],[20025,7,10013],[],[10010,10000,10028,20025],[10004,20009,10046],[10017,10001,10011,20014],[20025,10003,10001],[20021,10003,20029,10001],[10015,10001,10010,10003],[10011,10012,10017,10004],[10013,10004,20020,10014],[20002,10016,20021,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20025],[],[10010,10013,10019,20025],[10010,20021,10015,20025]]),
([cw83,cw7,cw0,cw1,cw3,cw4,cw8],[[],[10004,10000,10027,20027],[10018,20016,10000],[10008,20016,10013],[10015,10000,10028,20016],[],[10004,20004,10046],[10018,10001,10023,20023],[10020,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw32,cw171,cw0,cw1,cw3,cw4,cw10],[[],[10004,10000,10044,20006],[10007,20011,10000],[10020,20021,10000],[10019,10000,10031,20021],[],[10004,20006,10046],[10007,10001,10002,20029],[10020,10003,10049,10001],[10019,10001,10050,10003],[20021,81],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20017,10014],[10020,10007,20025,10017],[10037,10007,10019,10018],[20000,10007,20025,10017],[10019,20021],[],[]]),
([cw32,cw7,cw0,cw1,cw3,cw4,cw10],[[],[10004,10000,10044,20006],[10007,20011,10000],[10020,20021,10000],[10019,10000,10031,20021],[],[10004,20006,10046],[10007,10001,10002,20029],[10020,10003,10049,10001],[10019,10001,10050,10003],[20021,81,10001],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20017,10014],[10020,10007,20025,10017],[10037,10007,10019,10018],[20000,10007,20025,10017],[10019,20021],[],[]]),
([cw32,cw0,cw1,cw9,cw3,cw4],[[20044,10004,10005,20031,10030,10006],[20013,10002,10006,20000,10021,10005],[20044,10001,10006,7,10005],[20044,10008,10009,10034,10006],[20044,10010,10006,10031,10009],[20000,10021,10012,20004,10002,10004],[20144,30000,10022,10001,10004],[20013,10020,10004,20042,10008,10014],[20044,10015,10004,20004,10010,10016],[],[20013,10008,10002,20043,7,10021],[20044,10010,10002,20000,10015,10023],[20044,10020,10003,10008,10001],[20044,10037,10001,10010,10003],[20044,10010,10008,10019,10020]]),
([cw32,cw0,cw1,cw9,cw3,cw4,cw10],[[10004,10005,10030,10006],[10002,10006,10021,10005],[10001,10006,20029,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[],[10021,10012,10002,10004],[20098,10022,10001,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20227,10004,20042,10014],[],[10020,10002,20043,10021],[10037,10002,10019,10023],[20000,10002,20043,10021],[10020,10003,10049,10001],[10037,10001,10019,10003],[20044,30000,10001],[10019,20044],[],[]]),
([cw2,cw11,cw23,cw1,cw3,cw4],[[20156,10063,10005,20001,10044,4],[20156,10004,10005,10027,4],[20156,10029,83,10011,10005],[20156,10008,84,10005],[20156,10010,10005,10045,11],[20156,10004,10063,20002,1,4],[20156,10011,10063,20056,4,10051],[20002,10013,10064,20092,10008,10063],[20002,10015,10063,10010,10064],[],[20156,10008,10004,20157,4,10014],[20156,10010,10004,4,30000],[20156,10008,10029,20157,10013,10011],[20156,10010,10011,10015,10029],[20158,10010,10008,20006,10019,10020]]),
([cw2,cw11,cw0,cw15,cw1,cw3,cw4],[[10001,10005,20155,20018,23],[10004,10005,10027,20004],[20004,5,10005],[10007,20004,10024],[10008,20004,10005],[10010,10005,10045,20004],[],[20004,10001,20018,30000],[10007,10001,10002,20004],[10020,10003,10008,10001],[10015,10001,10010,10003],[20004,10004,10014],[10029,20156,10007,10004],[10020,10004,10008,10014],[10015,10004,10010,20159],[],[],[10010,20004,10019],[20004,10017],[10010,10007,10015,10018],[10010,10008,10019,10020]]),
([cw2,cw11,cw0,cw61,cw1,cw3,cw4],[[10001,10005,20021,20024,27],[10004,10005,10027,20004],[20004,10005,1],[10007,20004,10024],[10008,20004,10005],[10010,10005,10045,20004],[],[20004,10001,20024,30000],[10007,10001,10002,20036],[10013,10003,10008,10001],[10037,10001,10010,10003],[20004,10004,5],[10011,20156,10007,10004],[10013,10004,10008,10014],[10037,10004,10010,20159],[],[10008,20004,20009,30000],[],[10008,10007,10013,10017],[10043,10018],[10010,10008,10037,10020]]),
([cw2,cw11,cw0,cw1,cw27,cw3,cw4],[[20036,10005,20056,14],[10004,10005,10027,20056],[10002,20056,10024],[20004,20056,5,10005],[10008,20056,10005],[10010,10005,10045,20149],[],[10002,20036],[],[10013,20150,30000,10008],[10015,20036,10010,30000],[20151,20056,4,10002],[20024,20056,1,10004],[10013,10004,10008,10014],[10015,10004,10010,20130],[],[10008,10002,10013,30000],[10010,10002,10015,20028],[10020,20018,10008,20024],[10037,20024,10010,20018],[10010,10008,10019,10020]]),
([cw2,cw11,cw0,cw1,cw43,cw3,cw4],[[10001,10005,20021,20024,30],[10004,10005,10027,20024],[10007,20018,10005],[20004,10005,20024,1],[10008,20018,10047],[10010,10005,10045,20024],[],[10007,10001,10002,20036],[20004,10001,20024,30000],[10013,10003,10008,10001],[10015,10001,10010,10003],[10011,20158,10007,10004],[20004,10004,20024,5],[10013,10004,10008,10014],[10015,10004,10010,20024],[20004,10007,30000,20163],[10008,10007,10013,10017],[10010,10007,10015,10018],[],[],[10019,20024]]),
([cw2,cw11,cw0,cw1,cw3,cw53,cw4],[[10001,10005,20021,20018,18],[10004,10005,10027,20018],[10007,20018,10005],[10008,20018,10047],[20004,20018,5,10005],[10010,10005,10045,20153],[],[10007,10001,10002,30000],[20154,20018,4],[],[10015,10001,10010,30000],[10011,20092,10004],[20154,10004,10008,10014],[20024,10004,20004,10014],[10015,10004,10010,30000],[10008,10007,30000,10017],[20004,10007,20024,10002],[10010,10007,10015,10018],[],[10010,10008,10019,20006],[10015,20024,10010,20004]]),
([cw2,cw11,cw0,cw1,cw3,cw6,cw4],[[10001,10005,20025,26],[10004,10005,10027,20009],[10017,20009,10011],[20004,20009,30000,10013],[20004,20009,5,10005],[10010,10005,10045,26],[],[10017,10001,30000,20009],[10013,10003,30000,10001],[20002,10003,20024,10001],[10015,10001,10010,10003],[10011,20157,10017,10004],[10013,10004,20004,10014],[20002,20161,4,20004,10004],[10015,10004,10010,20161],[20004,10017],[],[10010,10017,10015,30000],[],[10010,10013,10019,30000],[10010,20024,10015,20002]]),
([cw2,cw11,cw0,cw1,cw3,cw4,cw54],[[10003,10005,20155,20024,22],[10004,10005,10027,20024],[10007,30000,10024,10005],[10008,30000,10047,10005],[10010,10005,10045,20024],[20004,10005,20024,1],[],[10007,10003,10002,30000],[10013,10003,10008,30000],[20024,4],[],[10011,20002,10004],[10013,10004,10008,10014],[20024,10004,10010],[20024,10004,5],[10008,10007,10013,10017],[10010,10007,20028,10018],[20004,10007,20018,10002],[10010,10008,20006,10020],[20018,10013,20004,10008],[]]),
([cw2,cw11,cw0,cw1,cw3,cw4,cw8],[[10001,10005,20162,20028,28],[10004,10005,10027,20004],[10018,20004,10005],[10008,20004,10005],[10015,10005,10028,20004],[20004,5,10005],[],[10018,10001,20028,30000],[10013,10003,10008,10001],[10015,10001,20028,10003],[20024,10001,20018,10003],[10029,20156,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,30000],[20004,4,10004],[10008,10018,10013,30000],[10043,10018],[],[10015,10008,10019,10020],[20018,10008,20002,10013],[]]),
([cw2,cw11,cw0,cw1,cw3,cw4,cw10],[[10001,10005,20021,20006,32],[10004,10005,10027,20006],[10007,20076,10005],[10020,20006,10005],[10019,10005,10031,33],[20004,20006,5,10005],[],[10007,10001,10002,30000],[10020,10003,20006,10001],[10019,10001,20006,10003],[20002,20006,4,10001],[10011,20006,10004],[10020,10004,10039,10014],[10019,10004,10038,30000],[20002,10004,20004,10014],[10020,10007,30000,10017],[10037,10007,10019,10018],[20004,10007,20002,10017],[10019,20024],[],[]]),
([cw2,cw11,cw1,cw3,cw4,cw13],[[20159,10001,10005,20024,10048,22],[20159,10007,5,10005],[20159,10008,5,10005],[20159,10010,10005,10045,22],[20159,10004,10005,10027,5],[20159,10007,10001,20130,10002,30000],[20160,10013,10064,30000,10008,10001],[20024,10038,10001,10010,10064],[],[20159,10008,10007,20161,10013,10017],[20159,10010,10007,30000,10065],[20159,84,10011,10004,10007],[20024,10010,10008,30000,10038,10020],[20161,10004,10013,10014,10008],[]]),
([cw2,cw166,cw0,cw1,cw3,cw4],[[20007,10001,5,10000],[20007,10004,10000,20004,10027,5],[20007,10007,5,10000],[20004,10008,5,10000],[20007,10010,10000,10045,14],[20018,10004,1,10046,10001],[20007,10007,10001,10002,14],[20018,10020,10003,10008,10001],[20007,10015,10001,10010,10003],[20004,10029,10036,10007],[20009,10013,10004,10008,10014],[20007,10015,10004,20004,10010,5],[20004,10008,10007,20009,10013,10017],[20007,10010,10007,10015,10018],[20007,10010,10008,20076,10019,10020]]),
([cw2,cw84,cw0,cw1,cw3,cw4],[[20021,10001,5,10000],[20021,10004,10000,20022,10027,5],[20004,10007,5,10000],[20021,10008,5,10000],[20021,10010,10000,10045,18],[20018,10004,1,10061,10001],[20004,10007,10001,20029,10002,30000],[20021,10020,10003,10008,10001],[20021,10015,10001,10010,10003],[20004,10011,10012,10007,10004],[20009,10020,10004,10008,10014],[20021,10015,10004,20004,10010,5],[20004,10008,10007,20025,30000,10017],[20021,10010,10007,20004,10015,10018],[20021,10010,10008,10019,10020]]),
([cw2,cw170,cw0,cw1,cw3,cw4],[[20011,10001,10005,0,22],[20011,10004,10005,20012,10027,5],[20011,10007,5,10005],[20011,10008,5,10005],[20011,10010,10005,10045,22],[20024,10004,1,10016,10001],[20011,10007,10001,20013,10002,30000],[20011,10013,10003,10008,10001],[20011,10015,10001,10010,10003],[20004,10011,10016,10007,10004],[20011,10013,10004,20004,10008,10014],[20004,10015,10004,10010,10016],[20011,10008,10007,20014,10013,10017],[20004,10010,10007,10015,10018],[20011,10010,10008,10019,10020]]),
([cw2,cw44,cw0,cw1,cw3,cw4],[[20021,10001,81],[20021,10004,10000,20022,10027,33],[20011,10007,30000,20030,10024,10000],[20021,10020,30000,10034,10000],[20021,10015,10000,10028,33],[20092,10004,4,10061,10001],[20011,10007,10001,20182,10011,30000],[20021,10020,10003,10049,10001],[20021,10015,10001,10050,10003],[20092,10011,10012,20109,10007,10004],[20011,10020,10004,20017,10039,10014],[20021,10015,10004,30000,10038,10016],[20011,10020,10007,20025,30000,10017],[20021,10037,10007,20016,10015,10018],[20021,10015,85,10019,10020]]),
([cw2,cw44,cw0,cw1,cw3,cw4,cw10],[[10001,20021,10000],[10004,10000,10027,20022],[10007,20011,10000],[10020,20021,10000],[10019,10000,10031,20021],[20021,81,10000],[10004,20006,10061],[10007,10001,10011,20181],[10020,10003,10049,10001],[10019,10001,10050,10003],[],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20017,10014],[10020,10007,20025,10017],[10037,10007,10019,10018],[30000,10007,20025,10017],[10019,20021],[],[]]),
([cw2,cw7,cw0,cw62,cw1,cw3,cw4,cw10],[[],[10004,10027],[20011,10000],[10007,10024],[10020,10000],[10000,10031],[20000,10000],[10004,10046],[10001,20021],[10007,10002],[10003,10001],[10001,10003],[30000,10001],[10004,10014],[10012,10007],[10004,10014],[10004,10016],[10004,10014],[],[10020,20021],[10037,10019],[],[10007,10017],[10007,10018],[10017],[10019],[],[]]),
([cw2,cw7,cw0,cw1,cw46,cw3,cw4],[[],[10004,10000,10027,20167],[10017,20014,10000],[20011,20014,3,10000],[10020,20014,10013],[10010,10000,10045,20168],[10004,20009,10046],[10017,10001,20013,20014,35],[20011,10003,20029,10001],[10020,10003,10013,10001],[10015,10001,10010,10003],[20002,10036,10017],[20002,10016,20007,10004],[10013,10004,10039,10014],[10015,10004,10010,10016],[],[10020,10017,10013],[10010,10017,10015,20016],[10020,20011,10013,20025],[10010,20021,10015,20082],[10010,10013,10019,10020]]),
([cw2,cw7,cw0,cw1,cw70,cw3,cw4],[[],[10004,10000,10027,20170],[10018,20023,10000],[20011,20023,3,10000],[10008,20004,10000],[10015,10000,10028,20023],[10004,20004,10046],[10018,10001,20029,20023,35],[20023,10001,10003],[10020,10003,10008,10001],[10015,10001,10041,10003],[10035,10012,10004],[20004,10012,10004],[10013,10004,10008,10014],[10015,10004,10038,20080],[],[10008,10018,10013,20025],[10037,10018,10015],[10008,20011,10013,20025],[10037,20021,10015,20016],[10015,10008,10019,10020]]),
([cw2,cw7,cw0,cw1,cw3,cw21,cw4],[[],[10014,10000,10044,20164],[10017,20100,10000],[20020,7,10000],[20021,20020,3,10000],[10010,10000,10045,20020],[10014,20009,10061],[10017,10001,10011,20003],[20020,10003,10001],[20021,10003,20165,10001],[10015,10001,10010,10003],[10011,10012,10017,10014],[20100,10014,20020],[20002,10016,20017,10014],[10015,10014,10010,10016],[20100,10017,20020],[20000,10029,20025,10017],[10010,10017,10015,10029],[],[10010,20020,10019],[10010,20021,10019,20020]]),
([cw2,cw7,cw0,cw1,cw3,cw80,cw4],[[],[10004,10000,10027,20022],[10007,20079,10000],[10039,20021,10000],[20021,3,10000],[10015,10000,10028,20021],[10004,20092,10046],[10007,10001,10002,20029],[10039,10003,20021,10001],[20021,30000,10001],[10015,10001,10041,10003],[10011,10012,10007,10004],[10039,10004,10014],[20002,10004,20017,10014],[10015,10004,10038,20147],[10039,10007,20025,10017],[20011,10007,20025,10017],[10037,10007,10015,10018],[],[10015,20021,10019],[10015,20021,10019]]),
([cw2,cw7,cw0,cw1,cw3,cw22,cw4],[[],[10004,10000,10027,20170],[20011,20023,6,10000],[10008,20014,10047],[20011,20023,3,10000],[10010,10000,10045,20023],[10004,30000,10046,10001],[20011,10001,20029,20023,80],[20080,10003,10008],[20011,10001,20029,20023,1],[10015,10001,10010,10003],[20005,10012,20007,10004],[10013,10004,10008,10014],[20000,10012,20007,10004],[10015,10004,10010,10016],[10008,20011,10013,20025],[],[10010,20021,10015,20016],[20011,10008,20025,10013],[10010,10008,10019,20023],[10010,20021,10015,20016]]),
([cw2,cw7,cw0,cw1,cw3,cw37,cw4],[[],[10004,10000,10027,20022],[10007,20003,10024],[20021,7,10000],[20021,3,10000],[10010,10000,10045,20021],[10004,20009,10046],[10007,10001,10002,20029],[20021,10003,10001],[20021,10003,10001],[10019,10001,10010,10003],[10011,10012,10007,10004],[20015,10004,20017,10014],[20011,10004,20017,10014],[10019,10004,10010,10016],[20000,10007,20025,10017],[20000,10007,20025,10017],[10010,10007,10019,10018],[],[10010,20021,10019],[10010,20021,10019]]),
([cw2,cw7,cw0,cw1,cw3,cw6,cw4,cw8],[[],[10004,10027],[20016,10000],[20073,10013],[20016,10000],[10000,10028],[20014,10000],[10004,10046],[10001,69],[10003,10001],[10003,10001],[10001,10003],[10001,10003],[10012,10004],[10004,10014],[10016,10004],[10004,10016],[10012,10004],[20016],[],[10043],[],[],[10013,10019],[20014,10013],[20023,10015],[20023,20025],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw14],[[],[10012,10000,10044,20001],[10018,20000,10011],[10008,20000,10000],[20000,10000,51],[20021,10000,20166,20000,1],[20000,20004,30000,10012],[10018,10001,10011,20000],[10020,10003,10008,10001],[20000,10001,10003],[20021,10001,20165,10003],[10011,10012,10018,10036],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[10008,10018,10013,10011],[20000,10018],[20000,10011,10018],[20005,10008,20006,10020],[20021,10008,20020,10020],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw64],[[],[10004,10000,10027,20012],[10007,20011,10000],[10020,20011,10013],[10038,10000,20011,59],[20021,10000,20011,1],[10004,20002,10046],[10007,10001,10002,20013],[10020,10003,10013,10001],[10038,10001,20011,10003],[20011,30000,10001],[10011,10016,10007,10004],[10013,10004,10039,10014],[10038,10004,10016],[20002,10004,10016],[10020,10007,10013,10017],[10038,10007,20016,10018],[20021,10007,20082,10017],[20011,10013,10038],[20011,10013,10020],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw13,cw10],[[],[10000,10048],[10007,10024],[10020,10000],[10000,20173],[10000,20022],[20004,10000],[30000,10001],[10007,10002],[10003,10001],[10001,10003],[20011,10001],[30000,10001],[10011,10007],[10016,10039],[10038],[],[20160,10016],[10007,10017],[10007,10018],[10011,10007],[10007,10017],[20024],[20011,10020],[],[],[],[20011,20017]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw47],[[],[10004,10000,10027,20012],[10007,20011,10000],[10008,20011,10047],[10019,10000,20011,67],[20011,3,10000],[10004,20004,10046],[10007,10001,10002,20013],[10020,10003,10008,10001],[10019,10001,10050,10003],[20011,10001,10003],[10029,10012,10007,10004],[10020,10004,10008,10014],[10019,10004,20004,10016],[20021,10004,20084,10014],[10008,10007,20073,10017],[10043,10007,10018],[20000,10007,10018],[10019,10008,10020],[20011,10008,10020],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw65],[[],[10004,10000,10027,20026],[10017,20082,10000],[10020,20025,10013],[10015,10000,10028,20025],[20021,20025,3,10000],[10004,20002,10046],[10017,10001,10011,20174],[10020,10003,10013,10001],[10015,10001,10041,10003],[20021,20025,30000,10001],[10011,10012,10017,10004],[10013,10004,10039,10014],[10015,10004,10038,10016],[20002,35,10004],[10020,10017,10013],[10037,10017,10015,10018],[],[10015,10013,10019,10020],[],[]]),
([cw2,cw7,cw0,cw1,cw3,cw14],[[],[20000,10012,10000,20001,10044,35],[20000,10018,7,10011],[20000,10008,7,10000],[20000,10010,10000,10045,51],[20002,35,30000,10012],[20000,10018,10001,10011,7],[20003,10020,10003,10008,10001],[20000,10015,10001,10010,10003],[20000,10011,10012,20004,10018,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10008,10018,20003,10013,10011],[20000,10010,10011,10015,10018],[20005,10010,10008,20006,10019,10020]]),
([cw2,cw7,cw0,cw1,cw3,cw13,cw8],[[],[10016,10000,10048,20004],[10018,20004,10000],[10008,20004,10000],[10015,10000,10028,20004],[10010,20004,10000],[20130,30000,10001],[10018,10001,10023,20004],[10020,10003,10008,10001],[10015,20004,10001],[10038,10001,10010,10003],[10029,10016,10018,20110],[10013,10016,10008,20004],[],[10038,20171,10016],[10008,10018,10013,20172],[10043,20004],[],[10015,10013,10019,10008],[10010,10008,10038,10013],[20004,7,10010]]),
([cw2,cw7,cw0,cw1,cw21,cw4],[[],[20020,10014,10000,20001,10044,35],[20100,10017,7,10011],[20020,10008,7,10000],[20020,10010,10000,10045,49],[20002,10014,4,10061,10001],[20100,10017,10001,20000,10011,7],[20020,10020,10003,10008,10001],[20020,10015,10001,10010,10003],[20000,10011,10012,20004,10017,10014],[20002,10013,10016,20020,10008,10014],[20020,10015,10014,20004,10010,10016],[20000,10008,10029,20020,10013,10017],[20020,10010,10017,20000,10015,10029],[20020,10010,10008,10019,10020]]),
([cw2,cw7,cw0,cw1,cw17,cw6,cw4],[[],[10014,10000,10044,20004],[10017,20004,10011],[20025,20020,7,10013],[10008,20020,10047],[10010,10000,10045,20020],[10014,20004,10061],[10017,10001,10011,20004],[20025,20020,30000,10001],[10039,10003,10008,10001],[10015,10001,10010,10003],[10011,10012,10017,10014],[],[10039,20020],[10015,10014,10010,20169],[20073,20020,7,10017],[],[10010,10017,10015,20020],[20020,7,10008],[10015,10013,10010,20020],[10010,10008,10015,10039]]),
([cw2,cw7,cw0,cw1,cw37,cw4],[[],[20021,10004,10000,20022,10027,83],[20023,10007,7,10024],[20021,10008,7,10000],[20021,10010,10000,10045,34],[20024,10004,30000,10046,10001],[20023,10007,10001,10002,7],[20021,10020,10003,10008,10001],[20021,10019,10001,10010,10003],[20000,10011,10012,20007,10007,10004],[20015,10013,10004,20017,10008,10014],[20021,10019,10004,20004,10010,10016],[20000,10008,10007,20025,10013,10017],[20021,10010,10007,20023,10019,10018],[20021,10010,10008,10019,10020]]),
([cw2,cw7,cw0,cw1,cw6,cw4,cw10],[[],[10004,10000,10027,20026],[10017,30000,10011,10000],[10020,20025,10000],[10019,10000,10031,20025],[20025,7,10013],[10004,30000,10046,10001],[10017,10001,10011,72],[10020,10003,10049,10001],[10019,10001,10050,10003],[20025,30000,10001],[10011,10012,10017,10004],[10020,10016,10039,10004],[10019,10004,10038,10016],[10013,10004,20020,10014],[],[10037,10017,10019,20025],[20073,10017,10013],[20025,34,10019],[20025,7,10013],[]]),
([cw2,cw7,cw0,cw3,cw22,cw4],[[],[20021,10004,10000,20022,10027,80],[20021,10008,6,10047],[20011,10007,6,10000],[20021,10010,10000,10045,34],[20163,10004,30000,10046,10001],[20021,6,10008],[20011,10007,10001,20029,10002,80],[20021,10015,10001,10010,10003],[20011,10013,10004,20017,10008,10014],[20005,10011,10012,20007,10007,10004],[20021,10015,10004,20163,10010,10016],[20011,10007,10008,20025,10017,10013],[20021,10010,10008,10019,34],[20021,10010,10007,20016,10015,10018]]),
([cw2,cw7,cw0,cw3,cw6,cw4,cw8],[[],[10004,10000,10027,20026],[20025,30000,10013],[10018,20025,10000],[10015,10000,10028,20025],[10017,20016,10011],[10004,30000,10046,10001],[20025,10003,10001],[10018,10003,10023,10001],[10015,10001,10041,10003],[10017,10001,10011,10003],[10013,10004,20020,10014],[10029,10016,10018,10004],[10015,10004,20172,10016],[10011,10012,10017,10004],[],[10015,10013,10019,20025],[10017,20016],[20025,10018],[20025,20016,6,10017],[]]),
([cw2,cw7,cw1,cw52,cw3,cw4],[[],[20023,10007,5,10000],[20147,10004,10000,20175,10027,5],[20147,10008,5,10000],[20147,10010,10000,10045,34],[20023,10007,10001,10002,7],[20024,10004,5],[20147,10020,10003,10008,10001],[20147,10037,10001,10010,10003],[20000,10012,10011,20007,10004,10007],[20000,10008,10007,20176,10013,10017],[20147,10010,10007,20023,10043,10018],[20015,10013,10004,20177,10008,10014],[20147,10037,10004,20004,10010,10016],[20147,10010,10008,10037,10020]]),
([cw2,cw7,cw1,cw3,cw73,cw4],[[],[20178,10007,5,10000],[20147,10008,5,10000],[20147,10004,10000,20175,10027,5],[20147,10010,10000,10045,34],[20178,10007,10001,20179,10002,78],[20147,10039,10003,10008,10001],[20024,10004,5],[20147,10015,10001,10010,10003],[20178,10008,10007,20176,10013,10017],[20004,10012,10011,10004,10007],[20147,10010,10007,20180,10015,10018],[20178,10004,10013,20177,10014,10008],[20147,10010,10008,10019,10039],[20147,10015,10004,20004,10010,10016]]),
([cw2,cw25,cw0,cw1,cw43,cw3,cw4],[[10001,10006,20205,20024,31],[20029,10005,10022,10006],[10002,10006,10052,10005],[20004,10006,20033,20024,2],[10008,10009,10025,10006],[10010,10006,10026,10009],[],[10011,10001,10002,20036],[20004,10001,20024,30000],[10042,10003,10008,10001],[10040,10001,10010,10003],[10011,10022,10002,20186],[20004,10022,20024,12],[10013,10053,10008,10022],[10015,10022,10010,10053],[20004,10002,20113,30000],[10008,10002,10013,10011],[10010,10002,10015,10029],[],[],[10019,20024]]),
([cw2,cw25,cw0,cw1,cw3,cw220,cw4],[[10001,10006,20196,20098,43],[20019,10005,10022,10006],[10002,10006,10052,10005],[10008,10009,10025,10006],[20004,10009,20033,10006],[10010,10006,10026,10009],[],[10011,10001,10002,20043],[10069,20197],[],[10040,10001,10010,20098],[10011,10022,10002,20050],[20198,10053,10008,10022],[20119,10053,10022],[10015,10022,10010,10053],[10008,10002,20050,10011],[20004,10029,20024,10002],[10010,10002,10015,10029],[],[10010,10008,10019,20098],[10040,20024,10010,20004]]),
([cw2,cw25,cw0,cw1,cw3,cw6,cw4],[[10001,10006,20167,20202,26],[20203,10005,10022,10006],[20191,10006,10011,10005],[20004,10009,10013,10006],[20004,10009,20033,10006],[10010,10006,10026,10009],[],[10011,10001,20050,25],[10013,10003,20050,10001],[20033,10003,20024,10001],[10040,10001,10010,10003],[10011,10022,20191,20189,30000],[10013,10053,20004,10022],[20002,10053,20004,10022],[10015,10022,10010,10053],[20004,20191,12],[],[10010,10011,10015,30000],[],[10010,10013,10019,30000],[10010,20024,10015,20002]]),
([cw2,cw25,cw0,cw1,cw3,cw4,cw227],[[10003,10006,20199,20200,44],[20033,10005,10022],[10002,10006,10052,10005],[10008,10009,10025,10006],[10010,10006,10026,10009],[20004,10006,20033,10009],[],[10011,10003,10002,20033],[10042,10003,10008,20098],[10070,20033],[],[10011,10022,10002,20033],[10013,10053,10008,10022],[20038,10022,10010],[20038,10022,10053],[10008,10002,10013,10011],[10010,10002,20033,10029],[20004,10011,20033,10002],[10010,10008,20098,10020],[20201,10042,20004,10008],[]]),
([cw2,cw25,cw0,cw1,cw3,cw4,cw8],[[10001,10006,20170,20200,29],[20204,10005,10022,10006],[10029,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20004,10006,10005],[],[10029,10001,20033,28],[10042,10003,10008,10001],[10015,10001,20033,10003],[20033,10001,10003],[10029,10022,10035,20187],[10013,10053,10008,10022],[10015,10022,20004,10053],[20004,10022,10053],[10008,10029,10013,30000],[10043,20185],[],[10015,10008,10019,10020],[20113,10008,20002,10013],[]]),
([cw2,cw25,cw0,cw1,cw3,cw4,cw10],[[10001,10006,20205,20098,33],[20029,10005,10022,10006],[10002,10006,10052,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20004,20098,30000,10006],[],[10011,10001,10002,20043],[10020,10003,20098,10001],[10019,10001,20098,10003],[20033,20057,4,20004,10001],[10011,10022,10002,20186],[10020,10053,10039,10022],[10019,10022,10038,10053],[20002,20186,4,20004,10022],[10020,10002,30000,10011],[10037,10002,10019,10029],[20004,10002,20002,10011],[10019,20024],[],[]]),
([cw2,cw25,cw1,cw12,cw3,cw4],[[20186,10004,10006,20033,10027,87],[20186,10002,10006,20187,10052,10066],[20186,84,12,30000],[20186,10008,10009,10025,10006],[20186,10010,10006,10026,10009],[20004,10035,10001,20188,10002,10004],[],[20186,10042,10004,20050,10008,10014],[20187,10040,10004,20033,10010,10003],[],[20186,10008,10002,20189,10067,30000],[20187,10010,10002,10068,10035],[20186,10020,10053,10008,10022],[20186,10037,10022,10010,10053],[20186,10010,10008,10019,10020]]),
([cw2,cw0,cw58,cw1,cw3,cw21,cw4],[[10061,10005,10030,10006],[10001,10006,20003,10000],[10029,10006,10011,10005],[20000,10009,20032,10006],[20103,10009,20239,10006],[10010,10006,10026,10009],[20098,10022,10061],[10011,10012,10035,10061],[20002,10061,20004],[20002,10016,20240,10061],[10015,10061,10010,10016],[10011,10001,10021,20043],[20097,10003,10001],[20097,10003,10001],[10040,10001,10010,10003],[20000,10029,20097,10011],[20000,10029,20097,10011],[10010,10011,10015,10029],[],[10010,20097,10019],[10010,20103,10019,20097]]),
([cw2,cw0,cw58,cw1,cw3,cw4,cw14],[[10012,10005,10030,10006],[10001,10006,20000,10000],[10029,10006,10011,10005],[10008,10009,10025,10006],[20000,10006,10009],[20103,10006,20239,10009],[20004,10022,10012],[10011,10012,10035,10036],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[10011,10001,10021,20000],[10042,10003,10008,10001],[20000,10001,10003],[20000,10001,10003],[10008,10029,10013,10011],[20000,10011,10029],[20000,10011,10029],[20061,10008,10020],[20103,10008,20097,10020],[]]),
([cw2,cw0,cw58,cw1,cw3,cw14],[[20000,10012,10005,20031,10030,10006],[20000,10001,10006,7,10000],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20033,4,10022,10012],[20000,10011,10012,20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10008,10029,20061,10013,10011],[20000,10010,10011,10015,10029],[20061,10010,10008,10019,10020]]),
([cw2,cw0,cw58,cw1,cw21,cw4],[[20000,10061,10005,20031,10030,10006],[20000,10001,10006,7,10000],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20033,4,10022,10061],[20000,10011,10012,20004,10035,10061],[20002,10013,10016,20004,10008,10061],[20004,10015,10061,10010,10016],[20000,10011,10001,10021,7],[20097,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10008,10029,20097,10013,10011],[20000,10010,10011,10015,10029],[20097,10010,10008,10019,10020]]),
([cw2,cw0,cw15,cw9,cw3,cw6,cw4],[[10004,10005,10027,10006],[20013,10006,10021],[10017,10006,20013,10005],[20013,10009,10006],[10002,10009,10052,10006],[10010,10006,10026,10009],[10021,10004,20184,10014],[20191,10022,10004],[20013,10004,20190,10071],[10023,10016,10002,10004],[10015,10004,10010,10016],[],[],[],[10010,10021,10019,20013],[20013,10017],[20013,10003,10002],[10040,10017,10010,10003],[],[10010,20013,10072],[10010,10002,10015,10023]]),
([cw2,cw0,cw15,cw9,cw6,cw4],[[20013,10004,10005,20216,10027,10006],[20013,7,10006,10013],[20013,10017,10006,7,10005],[20013,10002,10009,20217,10052,10006],[20013,10010,10006,10026,10009],[20013,10013,10004,20190,12,10014],[20218,12,10067],[20184,10023,10016,10002,10004],[20190,10015,10004,10010,10016],[],[],[20013,10010,10013,10019,30000],[20131,10042,10003,10002,10017],[20013,10040,10017,10010,10003],[20131,10010,10002,10015,10023]]),
([cw2,cw0,cw1,cw89,cw3,cw4,cw47],[[10004,10005,10027,10006],[10007,10006,10024,10005],[10001,10006,20011,10005],[10008,10009,10025,10006],[10019,10006,20011,10009],[20011,10006,10005],[10029,10012,10007,10004],[20065,10004,10001],[10020,10004,10008,10014],[10019,10004,20004,10016],[20058,10004,20084,10014],[10001,10007,20013,10002],[10008,10007,20073,10017],[10043,10007,10018],[20000,10007,10018],[10042,10003,10008,10001],[10019,10001,10003],[20011,10001,10003],[10019,10008,10020],[20011,10008,10020],[]]),
([cw2,cw0,cw1,cw192,cw3,cw4],[[20042,10014,10005,20031,10030,10006],[20207,10002,10006,20208,10052,10005],[20042,10001,10006,1,10005],[20042,10008,10009,10025,10006],[20042,10010,10006,10026,10009],[20105,10021,10012,20004,10002,10014],[20033,2,10022,20042,10001,10014],[20207,10020,10014,20042,10008],[20042,10015,10014,20004,10010,10053],[20105,10001,10029,0,10002],[20207,10008,10002,20043,12,10021],[20042,10010,10002,20105,10015,10029],[20042,10042,10003,10008,10001],[20042,10040,10001,10010,10003],[20042,10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw90,cw3,cw4],[[20004,10016,10005,10022,10006],[20004,10002,10006,10052,10005],[20004,10001,10006,20210,1,44],[20004,10008,10009,20033,10025,10006],[20004,10010,10006,10026,10009],[20004,10011,10022,10002,12],[20033,2,10022,20004,10001,10016],[20174,10013,10016,20004,10008,10022],[20004,10037,10022,10010,10016],[20004,10001,10011,20210,0,10002],[20004,10008,10002,20211,10013,10011],[20004,10010,10002,10043,10023],[20210,10042,10003,20212,10008,10001],[20210,10040,10001,10010,10003],[20024,10010,10008,30000,10037,10020]]),
([cw2,cw0,cw1,cw77,cw3,cw4],[[20058,10004,10005,20066,10027,10006],[20011,10007,10006,20067,10024,10005],[20058,10001,10006,1,10005],[20058,10020,10009,10042,10006],[20058,10019,10006,10040,10009],[20035,10021,10012,20038,10007,10004],[20229,4,10004,20068,10001,10014],[20011,10020,10004,20068,10042,10014],[20058,10019,10004,20038,10040,10016],[20043,10001,10007,0,10021],[20011,10042,10007,20069,88,10017],[20058,10040,10007,20016,10019,10018],[20058,10042,10003,10049,10001],[20058,10040,10001,10019,10003],[20058,10040,10042,10019,10020]]),
([cw2,cw0,cw1,cw77,cw3,cw4,cw10],[[10004,10005,10027,10006],[10007,10006,10024,10005],[10001,10006,20021,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20058,30000,10006],[10021,10012,10007,10004],[20057,10004,10001,10014],[10020,10004,10039,10014],[10019,10004,10038,10016],[20228,10004,10014],[10001,10007,20043,10021],[10020,10007,20069,10017],[10037,10007,10019,10018],[20043,10007,10017],[10020,10003,10049,10001],[10037,10001,10019,10003],[],[10019,20058],[],[]]),
([cw2,cw0,cw1,cw9,cw51,cw3,cw4],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20013,10005],[20013,10009,10006],[10020,10009,10034,10006],[10010,10006,10026,10009],[10023,10051,10002],[20009,10053,10004],[20013,10004,20004,10014],[10020,10004,10039,10014],[10015,10004,10010,10016],[],[20013,10002,20039,35],[10020,10002,20014,30000],[10010,10002,10015,10023],[20013,10003,10001],[10020,10003,10049,10001],[10040,10001,10010,10003],[],[10010,20044,10019,20013],[10010,20013,10019]]),
([cw2,cw0,cw1,cw9,cw46,cw3,cw4],[[10004,10005,10027,10006],[20013,10006,20041,10005],[10001,10006,20014,10005],[20013,10009,20054,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[20034,10051,20039],[20039,10053,10004],[20034,10016,20036,10004],[10013,10004,10039,10014],[10015,10004,10010,10016],[],[],[10020,20013,10013,20014],[10010,20039,10015],[20095,10003,20044,10001],[10020,10003,10013,10001],[10040,10001,10010,10003],[10020,20013,10013,20043],[10010,20044,10015,20039],[10010,10013,10019,10020]]),
([cw2,cw0,cw1,cw9,cw70,cw3,cw4],[[10004,10005,10027,10006],[20023,10006,10005],[10001,10006,20023,10005],[20013,10006,20054,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20004,10012,10004],[20004,10022,10004],[20004,10012,10004],[10013,10004,10008,10014],[10015,10004,10038,20080],[],[],[10008,20185,10013,20043],[10037,20044,10015,20023],[20023,10001,10003],[10042,10003,10008,10001],[10037,10001,10015,10003],[10008,20013,10013,20043],[10037,20044,10015,20023],[10015,10008,10019,10020]]),
([cw2,cw0,cw1,cw9,cw12,cw3,cw4,cw10],[[10004,10027],[10002,10052],[10001,10005],[20013,10006],[10009,10006],[10006,10009],[20004,10006],[10051],[20186],[],[10004,10014],[10004,10038],[10004,10014],[],[],[10002,20190],[10002,10019],[10002,20034],[20043,10001],[10003,10001],[10001,10003],[20038,10001],[10020,10039],[10037,10019],[30000,20044],[10019],[],[]]),
([cw2,cw0,cw1,cw9,cw72,cw3,cw4],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20013,10005],[20044,10005,10006],[20013,10009,10006],[10010,10006,10026,10009],[10021,10016,10002,10004],[20098,10053,10001,10004],[20013,10004,20004,12],[10013,10004,20004,10014],[10015,10004,10010,10016],[],[20044,10002,20014,30000],[20013,10002,10013],[10010,10002,10015,10023],[20206,10003,10001],[20013,10003,10001],[10040,10001,10010,10003],[],[10010,20044,10038,20013],[10010,10013,10019,20013]]),
([cw2,cw0,cw1,cw9,cw33,cw3,cw4],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20013,10005],[20013,10006,10005],[10008,10009,10025,10006],[10010,10006,10026,10009],[10023,10012,10002,10004],[20113,10022,10004],[20044,10004,20004,10014],[20013,10004,10008],[10015,10004,10010,10016],[],[20013,10002,20023,38],[10008,10002,20131,20013,30000],[10010,10002,10015,10023],[20013,10001,2],[10042,10003,10008,10001],[10040,10001,10010,10003],[],[10010,20044,10019,20013],[10010,10008,10019,20223]]),
([cw2,cw0,cw1,cw9,cw3,cw21,cw4],[[10014,10005,10030,10006],[10023,10006,10021,10005],[10001,10006,20003,10005],[20000,10009,20032,10006],[20044,10009,20183,10006],[10010,10006,10026,10009],[10021,10012,20184,10014],[20098,10022,10001,10014],[20034,10014,20004],[20034,10016,20042,10014],[10015,10014,10010,10016],[],[20000,10023,20043,10021],[20000,10023,20043,10021],[10010,10021,10015,10023],[20043,10003,10001],[20043,10003,10001],[10040,10001,10010,10003],[],[10010,20043,10019],[10010,20044,10019,20043]]),
([cw2,cw0,cw1,cw9,cw3,cw80,cw4],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20029,10005],[10039,10009,20044,10006],[20044,7,10006],[10015,10006,10028,10009],[10021,10012,10002,10004],[20098,10022,10001,10004],[10039,10004,10014],[20034,10004,20042,10014],[10015,10004,10038,20209],[],[10039,10002,20043,10021],[20013,10002,20043,10021],[10037,10002,10015,10023],[10039,10003,20044,10001],[20044,88,10001],[10037,10001,10015,10003],[],[10015,20044,10019],[10015,20044,10019]]),
([cw2,cw0,cw1,cw9,cw3,cw22,cw4],[[10004,10005,10027,10006],[20013,10006,20054,10005],[10001,10006,20023,10005],[10008,10009,10025,10006],[20013,10006,20054,10005],[10010,10006,10026,10009],[20035,10012,20036,10004],[20113,10022,10004],[10013,10004,10008,10014],[20000,10012,20036,10004],[10015,10004,10010,10016],[],[10008,20013,10013,20043],[],[10010,20044,10015,20023],[10042,10003,10008,10001],[20023,10001,2],[10040,10001,10010,10003],[20013,10008,20043,10013],[10010,10008,10019,20023],[10010,20044,10015,20023]]),
([cw2,cw0,cw1,cw9,cw3,cw37,cw4],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20029,10005],[20044,10009,10006],[20044,10009,10006],[10010,10006,10026,10009],[10021,10012,10002,10004],[20009,10022,10004],[20039,10004,20042,10014],[20013,10004,20042,10014],[10019,10004,10010,10016],[],[20000,10002,20043,10021],[20000,10002,20043,10021],[10010,10002,10019,20044],[20044,10003,10001],[20044,10003,10001],[10040,10001,10010,10003],[],[10010,20044,10019],[10010,20044,10019]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw14],[[10012,10005,10030,10006],[10023,10006,10021,10005],[10001,10006,20000,10005],[10008,10009,10025,10006],[20000,10006,10009],[20044,10006,20183,10009],[10021,10012,20185,10051],[20004,10022,10012],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[],[10008,10023,10013,10021],[20000,10021,10023],[20000,10021,10023],[10042,10003,10008,10001],[20000,10001,10003],[20000,10001,10003],[20035,10008,10020],[20044,10008,20043,10020],[]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw64],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20013,10005],[10020,10009,10013,10006],[10038,10006,20013,10009],[20044,10005,10006],[10021,10016,10002,10004],[20002,10053,10001,10004],[10013,10004,10039,10014],[10038,10004,10016],[20034,10004,10016],[],[10020,10002,10013,10021],[10038,10002,20039,10023],[20044,10002,20039,10023],[10020,10003,10013,10001],[10038,10001,20013,10003],[20206,20011,88,10001],[20013,10013,10038],[20013,10013,10020],[]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw13,cw10],[[10005,10006],[10002,10052],[10001,10005],[10009,10006],[10006,10009],[10005,10006],[20004,10006],[10021,10002],[10053,10001],[10016,10039],[10038],[],[20213,10016],[],[10002,10021],[10002,10023],[10021,10002],[10002,10021],[10003,10001],[10001,10003],[30000,10001],[20038,10001],[20046],[20013,10020],[],[],[],[20013,20042]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw47],[[10004,10005,10027,10006],[10002,10006,10052,10005],[10001,10006,20013,10005],[10008,10009,10025,10006],[10019,10006,20013,10009],[20013,10006,10005],[10023,10012,10002,10004],[20004,10022,10004],[10020,10004,10008,10014],[10019,10004,20004,10016],[20044,10004,20214,10014],[],[10008,10002,20215,20013,30000],[10043,10002,10023],[20000,10002,10023],[10042,10003,10008,10001],[10043,10001,10003],[20013,10001,10003],[10019,10008,10020],[20013,10008,10020],[]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw65],[[10004,10005,10027,10006],[10023,10006,10021,10005],[10001,10006,20174,10005],[10020,10009,10013,10006],[10015,10006,10028,10009],[20044,20043,7,10006],[10021,10012,20034,10004],[20002,10022,10001,10004],[10013,10004,10039,10014],[10015,10004,10038,10016],[20034,35,10004],[],[10020,10023,10013,10021],[10037,10021,10015,10023],[],[10020,10003,10013,10001],[10037,10001,10015,10003],[20095,20043,0,10001],[10015,10013,10019,10020],[],[]]),
([cw2,cw0,cw1,cw9,cw3,cw14],[[20000,10012,10005,20031,10030,10006],[20000,10023,10006,10021,10005],[20000,10001,10006,7,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10021,10012,20004,12,10051],[20033,4,10022,20000,10001,10012],[20034,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[],[20000,10008,10023,20035,10013,10021],[20000,10010,10021,10015,10023],[20035,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20035,10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw9,cw21,cw4],[[20000,10014,10005,20031,10030,10006],[20000,10023,10006,10021,10005],[20000,10001,10006,7,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10021,10012,20004,12,10014],[20033,4,10022,20000,10001,10014],[20034,10013,10016,20004,10008,10014],[20004,10015,10014,10010,10016],[],[20000,10008,10023,20043,10013,10021],[20000,10010,10021,10015,10023],[20043,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20043,10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw9,cw37,cw4],[[20044,10004,10005,20045,10027,10006],[20023,10002,10006,10052,10005],[20044,10001,10006,7,10005],[20044,10008,10009,10025,10006],[20044,10010,10006,10026,10009],[20000,10021,10012,20036,10002,10004],[20033,12,10022],[20039,10013,10004,20042,10008,10014],[20044,10019,10004,20004,10010,10016],[],[20000,10008,10002,20043,10013,10021],[20044,10010,10002,20023,10019,38],[20044,10042,10003,10008,10001],[20044,10040,10001,10010,10003],[20044,10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw9,cw6,cw4,cw10],[[10004,10005,10027,10006],[20013,10006,10021,10005],[10001,10006,72,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20215,20043,7,10006],[10021,10012,20190,10004],[30000,10022,10001,10004],[10020,10016,10039,10004],[10019,10004,10038,10016],[10013,10004,20000,10014],[],[],[10037,10021,10019,20043],[20215,20221,7,10013,10021],[10020,10003,10049,10001],[10037,10001,10019,10003],[20131,20069,88,10001],[20043,38,10019],[20043,7,10013],[]]),
([cw2,cw0,cw1,cw27,cw3,cw4],[[20036,10004,10005,20004,10027,14],[20036,10002,83,10024,10005],[20036,10001,30000,1,10005],[20004,10008,30000,20152,10047,10005],[20036,10010,10005,10045,14],[20004,4,10051,10002],[20056,1,14],[20009,10013,10004,10008,10014],[20036,10015,10004,20004,10010,30000],[],[20004,10008,10002,20009,10013,30000],[20036,10010,10002,10015,30000],[30000,10020,10003,20036,10008,10001],[20036,10037,10001,10010,10003],[20036,10010,10008,30000,10019,10020]]),
([cw2,cw0,cw1,cw3,cw22,cw96,cw4],[[10004,10005,10027,10006],[20013,10006,20054,10005],[10008,10009,10025,10006],[20013,10006,20054,10005],[10001,10006,20023,10005],[10010,10006,10026,10009],[20035,10012,20036,10004],[10013,10004,10008,10014],[20000,10012,20036,10004],[20113,10022,10004],[10015,10004,10010,10016],[10008,20013,10013,20043],[],[],[10010,20044,10015,20023],[20013,10008,20043,10013],[10003,10042,10001,10008],[10010,10008,10019,20023],[],[10010,20044,10015,20023],[10040,10001,10010,10003]]),
([cw2,cw0,cw9,cw46,cw3,cw4],[[20013,10004,10005,20040,10027,10006],[20013,10017,10006,35],[20013,10002,10009,20041,10052,10006],[20013,10020,10009,10013,10006],[20013,10010,10006,10026,10009],[20034,4,10053,10017,10004],[20034,10021,10016,20039,10002,10004],[20013,10013,10004,20184,10039,10014],[20034,10015,10004,10010,10016],[20039,0,10003,10002,10017],[20013,10020,10017,10013],[20013,10040,10017,10010,10003],[20013,10020,10002,20014,10013,10021],[20039,10010,10002,10015,10023],[20013,10010,10013,10019,10020]]),
([cw2,cw0,cw9,cw70,cw3,cw4],[[20044,10004,10005,20045,10027,10006],[20044,10018,10006,35],[20023,10002,10006,10052,10005],[20044,10008,10009,10025,10006],[20044,10015,10006,10028,10009],[20038,10035,10022,10004],[20185,10021,10012,10002,10004],[20034,10013,10004,20042,10008,10014],[20044,10015,10004,20185,10038,38],[20023,0,10001,10002,10018],[20044,10042,10018,10008,10001],[20044,10037,10018,10015],[20185,10008,10002,20043,10013,10021],[20044,10037,10002,20023,10015,10023],[20044,10015,10008,10019,10020]]),
([cw2,cw0,cw9,cw12,cw3,cw6,cw4],[[10004,10005,10027,10006],[10017,10006,20184,10005],[20013,20184,30000,10006],[20190,10009,10013,10006],[10002,10009,10052,10006],[10010,10006,10026,10009],[20191,20050,30000,10004],[],[10013,10004,20190,10014],[20192,20193,35,10002,10004],[10015,10004,10010,20184],[20043,20184,25,10017],[20190,10017,10013],[20038,10003,10002,10017],[10040,10017,10010,10003],[20190,20013,30000,10021],[20039,20014,35,10021],[10037,10021,10010,20013],[],[10010,10013,10019,20190],[10010,10002,10015,20034]]),
([cw2,cw0,cw9,cw12,cw3,cw4,cw8],[[10004,10005,10027,10006],[10018,10006,20036,10005],[10023,20036,10006],[10008,10009,10025,10006],[10015,10006,10028,10009],[10002,10006,10052,10005],[10035,20188],[],[10013,10004,10008,10014],[10015,10004,20194,20195,12],[20185,10051],[20036,28,10018],[10042,10018,10008,10001],[10043,10018],[20036,10001,10002],[10020,10023,10008,20044],[10043,20044,10023],[20036,35,10002],[10015,10008,10019,10020],[10002,10008,20034,10013],[]]),
([cw2,cw0,cw9,cw3,cw22,cw4],[[20044,10004,10005,20045,10027,10006],[20044,10001,10006,80,10005],[20044,10008,10009,10025,10006],[20013,10002,10006,20054,10052,10005],[20044,10010,10006,10026,10009],[20226,30000,10022,10001,10004],[20013,10013,10004,20042,10008,10014],[20035,10021,10012,20036,10002,10004],[20044,10015,10004,20226,10010,10016],[20044,10042,10003,10008,10001],[20023,0,10001,10002,38],[20044,10040,10001,10010,10003],[20013,10002,10008,20043,10021,10013],[20044,10010,10008,10019,38],[20044,10010,10002,20023,10015,10023]]),
([cw2,cw0,cw9,cw3,cw6,cw4,cw8],[[10004,10005,10027,10006],[10001,10006,69,10005],[20219,10009,10013,10006],[10023,10009,10054,10006],[10015,10006,10028,10009],[20013,10006,10021,10005],[30000,10022,10001,10004],[10013,10004,20004,10014],[10023,10016,20044,10004],[10015,10004,20220,10016],[10021,10012,20013,10004],[20131,10003,10001],[20095,10003,10023,10001],[10043,10001,10003],[20043,10001,10021],[],[10015,10013,10019,20043],[20013,20219,30000,10021,10013],[20043,38,10015],[20043,38,10021],[]]),
([cw2,cw0,cw3,cw22,cw96,cw4],[[20044,10004,10005,20045,10027,10006],[20044,10008,10009,10025,10006],[20013,10002,10006,20054,10052,10005],[20044,10001,10006,80,10005],[20044,10010,10006,10026,10009],[20013,10013,10004,20042,10008,10014],[20035,10021,10012,20036,10002,10004],[20226,30000,10022,10001,10004],[20044,10015,10004,20226,10010,10016],[20013,10002,10008,20043,10021,10013],[20044,10003,10042,10001,10008],[20044,10010,10008,10019,38],[],[20044,10010,10002,20023,10015,10023],[20044,10040,10001,10010,10003]]),
([cw2,cw1,cw9,cw52,cw3,cw4],[[20023,10002,10006,10052,10005],[20209,10001,10006,7,10005],[20209,10004,10005,20222,10027,10006],[20209,10008,10009,10025,10006],[20209,10010,10006,10026,10009],[],[20000,10012,10021,20036,10004,10002],[20000,10008,10002,20043,10013,10021],[20209,10010,10002,20023,10043,38],[20033,10022,12],[20209,10042,10003,10008,10001],[20209,10040,10001,10010,10003],[20039,10013,10004,20122,10008,10014],[20209,10037,10004,20004,10010,10016],[20209,10010,10008,10037,10020]]),
([cw2,cw1,cw9,cw3,cw73,cw4],[[20224,10002,10006,20225,10052,10005],[20209,10001,10006,78,10005],[20209,10008,10009,10025,10006],[20209,10004,10005,20222,10027,10006],[20209,10010,10006,10026,10009],[],[20224,10008,10002,20043,10013,10021],[20004,10012,10021,10004,10002],[20209,10010,10002,20080,10015,10023],[20209,10042,10003,10008,10001],[20038,10022,12],[20209,10040,10001,10010,10003],[20224,10004,10013,20122,10014,10008],[20209,10010,10008,10019,10039],[20209,10015,10004,20004,10010,10016]]),
([cw7,cw0,cw69,cw1,cw3,cw4],[[20018,10027,5],[20018,14,5,53],[20004,10007,10001,20144,10002,14],[20018,10020,10003,10008,10001],[20079,10015,10001,20145,10010,10003],[],[20004,10029,7,10007,10027],[20009,10013,10027,10008,5],[20004,10015,10027,10010,5],[20004,10029,1,10007,10000],[20009,10020,6,10008,10000],[20004,10015,10000,10010,5],[20004,10008,10007,20009,10013,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20076,10019,10020]]),
([cw7,cw0,cw60,cw1,cw3,cw4],[[20018,18,5,30000],[20018,18,5,60],[20004,10007,10001,20144,10002,18],[20018,10020,10003,10008,10001],[20092,10015,10001,20145,10010,10003],[],[20004,10011,10044,10007,5],[20009,10020,6,10008,10044],[20004,10015,10044,10010,5],[20004,10029,7,10007,10000],[20009,10020,1,10008,10000],[20004,10015,10000,10010,5],[20004,10008,10007,20009,83,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20006,10019,10020]]),
([cw7,cw0,cw1,cw3,cw4,cw38],[[29,30000,10004],[20011,10007,10001,20013,10002,29],[20011,10020,10003,10008,10001],[20011,10028,10001,10003],[20011,29,10001],[20000,10029,10012,20007,10007,10004],[20011,10013,10004,20004,10008,10014],[20023,10028,10004,20004,5,10016],[20023,10000,10004,20078,5,10027],[20011,10008,10007,30000,10013,10017],[20023,7,10007,10028,10018],[20023,1,10007,10000,10018],[20011,10028,10008,30000,10020],[20011,6,10008,10000,10013],[]]),
([cw7,cw0,cw1,cw3,cw4,cw39],[[33,30000,10004],[20011,10007,10001,20029,10002,33],[20021,10020,10003,10008,10001],[20021,10031,10001,10003],[20021,33,10001],[20000,10011,10012,20004,10007,10004],[20011,10020,10004,20017,10008,10014],[20021,10031,10004,20004,5,10016],[20021,10000,10004,20146,5,10044],[20011,10008,10007,20025,30000,10017],[20021,10031,10007,20016,30000,10018],[20000,7,10007,10000,10018],[20021,6,10008,10031,10020],[20021,1,10008,10000,10020],[]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x0 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x1 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x2 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x3 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x4 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x5 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x6 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x7 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x8 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x9 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x10 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x11 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C7x12 : levelOK false m40_T m40_t 6 (m40_D6.map Prod.fst) ((m40_D7.drop (12*16)).take 16) = true := by decide +kernel
theorem m40_I7 : LevelN false m40_T 7 m40_D7 := levelStep m40_B m40_W m40_I6 (chunks 16 m40_D7 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C7x0
  · exact m40_C7x1
  · exact m40_C7x2
  · exact m40_C7x3
  · exact m40_C7x4
  · exact m40_C7x5
  · exact m40_C7x6
  · exact m40_C7x7
  · exact m40_C7x8
  · exact m40_C7x9
  · exact m40_C7x10
  · exact m40_C7x11
  · exact m40_C7x12
))
noncomputable def m40_D8 : List StD := [
([cw5,cw30,cw2,cw0,cw1,cw3,cw6,cw4],[[20064,10001,20069,41],[10005,10001,10000,20025],[10004,20009,10046],[10017,10001,10021,20014],[10013,10003,10055,10001],[20058,10003,20044,10001],[10040,10001,10010,10003],[],[],[10017,20064,20069,20014,30000],[10013,20069,9],[20058,20069,3,9],[10010,20064,10026,20069],[10027,20071],[10017,20014,10011],[20069,7,10013],[20058,20069,3,10005],[10010,10005,10026,20069],[10011,10012,10017,10004],[10013,10004,20072,10014],[20002,10016,20058,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20069],[],[10010,10013,10019,20069],[10010,20058,10015,20069]]),
([cw5,cw30,cw2,cw0,cw1,cw3,cw4,cw8],[[20016,10001,45],[10005,10001,10000,20016],[10004,20004,10046],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20058,10001,20044,10003],[],[],[10018,20016,20023,30000],[10008,20016,10025],[10015,20016,30000],[20058,20016,3,30000],[10027,20074],[10018,20016,10005],[10008,20016,10025],[10015,10005,10028,20016],[20011,20016,3,10005],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20069],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20069,10013],[]]),
([cw5,cw30,cw2,cw0,cw1,cw3,cw4,cw10],[[20057,10001,20058,42],[10005,10001,10000,20021],[10004,20006,10046],[10007,10001,10002,20044],[10020,10003,10049,10001],[10019,10001,10050,10003],[20058,1,10001],[],[],[10007,20057,10024,30000],[10020,20058,9],[10019,20057,20058,30000],[20058,3,9],[10027,20066],[10007,20011,10005],[10020,20058,10005],[10019,10005,10031,20058],[20058,3,10005],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20002,10004,20068,10014],[10020,10007,20069,10017],[10037,10007,10019,10018],[20000,10007,20069,10017],[10019,20058],[],[]]),
([cw5,cw18,cw2,cw34,cw0,cw1,cw3,cw4],[[20057,10001,20058,20023,35],[10006,10001,20023,30000],[20065,10001,20011,10003],[10004,20004,10046],[10007,10001,10002,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[],[20011,20057,3,20023,30000],[10004,20057,10027,20004],[],[10008,20004,20057,10013],[10015,20057,10028,20023],[20011,10006,20065,10009],[10004,20023,10006],[10024,20023],[10008,10009,10025,10006],[10015,10006,10028,10009],[],[10007,20011,10018,20023],[10008,20011,10039,20079],[],[10029,10012,10007,10004],[10013,10004,10008,10014],[10038,20080],[10008,10007,10013,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw18,cw2,cw0,cw1,cw3,cw6,cw4],[[20064,10001,20069,20014,41],[10006,10001,20014,30000],[10004,20009,10046],[10017,10001,20013,20014,41],[10013,10003,10055,10001],[20011,10003,20013,10001],[10040,10001,10010,10003],[],[10004,20064,10027,20009],[],[20073,20014,7,10013],[],[10010,20064,10028,30000],[10004,20014,10006],[20077,20014,26],[20073,10009,10013,10006],[20011,10009,20077,10006],[10010,10006,10026,10009],[20081,10012,10017,10004],[10013,10004,20004,10014],[20009,10016,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20016],[],[10010,10013,10019,30000],[10010,20023,10015,20082]]),
([cw5,cw18,cw2,cw0,cw1,cw3,cw4,cw8],[[20016,10001,45],[10006,10001,20016,30000],[10004,20083,10001],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[],[10004,20016,20004,10027],[],[10008,20016,10013],[10015,20016,10028],[],[10004,20016,10006],[10033,20023],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10009],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw5,cw18,cw2,cw0,cw1,cw3,cw4,cw10],[[20057,10001,20058,20011,42],[10006,10001,20011,30000],[10004,20065,10001],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20011,1,10001],[],[10004,20057,10027,20076],[],[10020,20011,9],[10019,20057,20011,30000],[20011,3,9],[10004,20011,10006],[10024,20077],[10020,10009,10034,10006],[10019,10006,10031,10009],[20011,3,10006],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20079,10004,20084,10014],[10020,10007,30000,10017],[10037,10007,10019,10018],[20000,10007,20082,10017],[10019,20085],[],[]]),
([cw5,cw31,cw0,cw1,cw12,cw3,cw4],[[20007,10006,10001,10000,5],[20038,10004,5],[20007,10007,10001,10002,12],[20007,14,5,53],[20038,10042,10003,20106,10008,10001],[20007,10040,10001,10010,10003],[20007,10004,10005,20004,10027,10006],[20007,10007,10006,10024,10005],[],[20004,10008,10009,20107,10025,10006],[20007,10010,10006,10026,10009],[20004,10035,10036],[],[20039,10013,10004,20004,10008,10014],[20007,10015,10004,20004,10010,5],[],[20004,10008,10007,20009,10013,10017],[20007,10010,10007,10015,10018],[20009,10020,6,10008,5],[20007,10037,30000,10010,5],[20007,10010,10008,20010,10019,10020]]),
([cw5,cw31,cw0,cw1,cw3,cw4],[[3,10000],[14,53,10001],[7,10007,53,30000,10002],[6,10042,53,10001],[14,10001,53,10003],[3,10006],[3,10005],[3,10006],[3,10009],[7,10029,5,10004],[6,10013,5,10014],[30000,10015,10004,5,10016],[6,10008,30000,10013,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw5,cw16,cw2,cw34,cw0,cw1,cw3,cw4],[[20057,10001,35],[10009,10001,20057,30000],[20057,10001,10003],[10004,20057,10001],[10007,10001,10002,20044],[10020,10003,10008,10001],[10015,10001,10041,10003],[],[20057,3,30000],[10004,20058,20004,10030],[10007,20004,10011],[],[10015,20057,10031],[20057,3,10009],[10004,20058,10009],[10007,10009,10024,20060],[10025,20057],[10015,20057,10009],[],[10007,20057,20004,10018],[10008,20057,10039],[],[10011,10012,10007,10004],[10020,10004,10008,10014],[10038,20089],[10008,10007,20064,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw16,cw2,cw0,cw1,cw3,cw6,cw4],[[20064,10001,41],[10009,10001,20064,30000],[10004,20064,10001],[10017,10001,10021,20014],[20064,10003,10001],[20057,10003,20090,10001],[10040,10001,10010,10003],[],[10004,20069,20009,10030],[10017,20014,10011],[],[],[10010,20064,10031],[10004,20069,10009],[10017,10009,10011,20014],[20064,9],[20057,10009,20060,20064,1],[10010,20064,10026],[10011,10012,10017,10004],[20014,10004,20091,10014],[20009,10016,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20064],[],[10010,20064,10019],[10010,20057,10015,20064]]),
([cw5,cw16,cw2,cw0,cw1,cw3,cw4,cw8],[[20016,10001,45],[10009,10001,20016,30000],[10004,20083,10001],[10018,10001,10023,20000],[10020,10003,10008,10001],[10015,10001,10041,10003],[20057,10001,20044,10003],[],[10004,20016,20004,10030],[10018,20016,20023,30000],[],[10015,20016,30000],[20011,20016,3,30000],[10004,20016,10009],[10018,10009,10033,20000],[10025,20016],[10015,20016,10009],[20011,20016,3,10009],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,20073,20064,30000],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20064,10020],[]]),
([cw5,cw16,cw2,cw0,cw1,cw3,cw4,cw10],[[20057,10001,42],[10009,10001,20057,30000],[10004,20057,10001],[10007,10001,10002,20044],[10020,10003,10049,10001],[10019,10001,10050,10003],[20057,1,10001],[],[10004,20058,20006,10030],[10007,20011,20087,10011],[],[10019,20057,10031],[],[10004,20058,10009],[10007,10009,10024,20060],[10034,20057],[10019,20057,10009],[20057,3,10009],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20062,10014],[10020,10007,20064,10017],[10037,10007,10019,10018],[20000,10007,20064,10017],[10019,20057],[],[]]),
([cw5,cw16,cw2,cw0,cw1,cw6,cw4],[[20064,10013,10001,10055,7],[20064,10009,10001,26,30000],[20064,10004,26,10001],[20064,10017,10001,20073,10021,7],[20064,10020,10003,10008,10001],[20064,10040,10001,10010,10003],[],[20069,10004,10013,20004,10030,12],[20073,10017,7,10013],[],[20064,10010,10013,10031,30000],[20069,10004,7,10009],[20073,10017,10009,10011,7],[20064,10008,10009,10025,9],[20064,10010,7,10009],[20073,10011,10058,20004,10017],[20009,10020,10016,10008,10004],[20064,10015,10004,20004,10010,10016],[],[20064,10010,10017,20073,10015,30000],[20064,10010,10008,10015,10020]]),
([cw5,cw50,cw0,cw1,cw3,cw17,cw4],[[20062,10006,10001,10000,5],[20062,10014,5],[20062,10007,10001,20042,10002,12],[20062,10042,10003,10008,10001],[20062,18,5,60],[20062,10040,10001,10010,10003],[20068,10014,10005,20004,10030,10006],[20004,10007,10006,10024,10005],[20062,10008,10009,10025,10006],[],[20062,10010,10006,10026,10009],[20004,10011,10012,10007,10014],[20063,10039,10014],[],[20062,10015,10014,20004,10010,5],[20004,10008,10007,20091,9],[20004,7,10029,5],[20062,10010,10007,20004,10015,10018],[],[20062,10010,10008,10019,10039],[20062,10015,9,10010]]),
([cw5,cw50,cw0,cw1,cw3,cw4],[[3,10000],[18,60,10001],[7,10007,43,30000,10002],[6,10042,9,10008],[9,10040,43,10003],[3,10006],[3,10005],[3,10006],[3,10009],[7,10011,5,10004],[6,10020,5,10014],[9,10015,5,10016],[6,10008,9,30000,10017],[7,10007,30000,10015,10018],[6,10008,9,10019,10020]]),
([cw5,cw82,cw2,cw0,cw1,cw3,cw6,cw4],[[20064,10001,41],[10009,10001,20064,30000],[10004,20064,10001],[10017,10001,10021,20014],[10013,10003,10055,10001],[20057,10003,20090,10001],[10040,10001,10010,10003],[],[10004,20069,20127,10027],[10017,20014,10011],[20064,7,10013],[],[10010,20064,10028],[10004,20069,10009],[10017,10009,10011,20014],[20064,10009,10013],[20060,20064,9],[10010,20064,10026],[10011,10012,10017,10004],[10013,10004,20091,10014],[20002,10016,20057,10004],[10015,10004,10010,10016],[20073,10017],[],[10010,10017,10015,20064],[],[10010,10013,10019,20064],[10010,20057,10015,20064]]),
([cw5,cw83,cw2,cw0,cw1,cw3,cw4,cw8],[[20016,10001,45],[10006,10001,20016,30000],[10004,20083,10001],[10018,10001,10023,20023],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[],[10004,20016,20138,10027],[10018,20016,20023,10033],[10008,20016,10013],[10015,20016,10028],[],[10004,20016,10006],[10018,10006,10033,20023],[10008,20016,10025],[10015,10006,10028,20016],[20070,20016,29],[10029,10012,10018,10004],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[10008,10018,10013,20016],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[]]),
([cw5,cw32,cw2,cw0,cw1,cw3,cw4,cw10],[[20057,10001,42],[20057,10001,30000],[10004,20057,10001],[10007,10001,10002,20044],[10020,10003,10049,10001],[10019,10001,10050,10003],[20057,33,10001],[],[10004,20058,20006,10030],[10007,20011,20143,10011],[10020,20057,10034],[10019,20057,10031],[],[10004,20058,20059,10027],[10007,20011,20060,10024],[10020,20057,10034],[10019,20057,10031],[20057,9],[10011,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20092,10004,20062,10014],[10020,10007,20064,10017],[10037,10007,10019,10018],[20000,10007,20064,10017],[10019,20057],[],[]]),
([cw5,cw32,cw0,cw1,cw3,cw4],[[3,10000],[33,81,10001],[7,10007,47,30000,10002],[6,10020,9,10008],[9,10015,47,10003],[3,10006],[3,10005],[3,10006],[3,10009],[7,10011,5,10004],[6,10020,5,10014],[9,10015,5,10016],[6,10008,9,30000,10017],[7,10007,30000,10015,10018],[6,10008,9,10019,10020]]),
([cw5,cw32,cw0,cw1,cw3,cw4,cw10],[[20057,10006,10001,10000,30000],[20057,10004,81,10001],[20057,10007,10001,20044,10002,30000],[20057,10020,10003,10049,10001],[20057,10019,10001,10050,10003],[20057,33,9,81],[20058,10004,10005,20006,10030,10006],[20011,10007,10006,20143,10011,10005],[20057,10020,10009,10034,10006],[20057,10019,10006,10031,10009],[],[20061,10011,10012,20010,10007,10004],[20011,10020,10004,20062,10039,10014],[20057,10019,10004,20063,10038,10016],[20063,30000,10004,5,10014],[20011,10020,10007,20064,9],[20057,10037,10007,20016,10019,10018],[20043,7,10007,9],[20057,10019,9],[],[]]),
([cw5,cw2,cw173,cw0,cw1,cw3,cw4],[[20057,10006,10001,10000,6],[20057,0,10001,2,4],[20057,10004,4,10046],[20057,10007,10001,20044,10002,7],[20057,10042,10003,10008,10001],[20057,10040,10001,10010,10003],[20057,3,10006,1,4],[20058,10004,10005,20059,10027,10006],[20011,10007,10006,20060,10024,10005],[20057,10008,10009,10025,10006],[20057,10010,10006,10026,10009],[],[],[],[20057,10010,4,30000],[20000,10011,10012,20007,10007,10004],[20011,10013,10004,20062,10008,10014],[20057,10015,10004,20004,10010,10016],[20011,10008,10007,20064,10013,10017],[20057,10010,10007,20016,10015,10018],[20057,10010,10008,10019,10020]]),
([cw5,cw2,cw23,cw0,cw1,cw43,cw3,cw4],[[10006,10001,10000,20005],[20057,10001,20103,20061,52],[10022,20098,10012],[10011,10001,10021,20035],[20000,10001,20061,35],[10042,10003,10008,10001],[10040,10001,10010,10003],[20057,10006,20104,20096,31],[10012,10005,10030,10006],[10029,10006,10011,10005],[20000,10006,20105,20096,11],[10008,10009,10025,10006],[10010,10006,10026,10009],[],[],[20000,20057,4,20061,30000],[10008,20057,20061,9],[10010,20057,20061,30000],[10035,10036],[20000,10012,20004,20061,12],[10013,10016,10008,10012],[10015,10012,10010,10016],[20000,10011,20061,30000],[10008,10029,10013,10011],[10010,10011,10015,10029],[],[],[10019,20061]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw21,cw4],[[10006,10001,10000,20003],[20091,10001,20097,20061,30000],[10022,20098,10012],[10011,10001,10021,20035],[20061,10003,10001],[20061,10003,10001],[10040,10001,10010,10003],[20091,10006,20003,30000],[10012,10005,10030,10006],[10029,10006,10011,10005],[20000,10009,20032,10006],[20000,10009,20032,10006],[10010,10006,10026,10009],[],[],[20000,20091,4],[],[10010,20091,20061,30000],[10035,10036],[20002,10016,20004,10012],[20002,10016,20004,10012],[10015,10012,10010,10016],[20000,10029,20061,10011],[20000,10029,20061,10011],[10010,10011,10015,10029],[],[10010,20061,10019],[10010,20061,10019]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw6,cw4],[[10006,10001,10000,20003],[20064,10001,20097,20061,41],[10022,20009,10012],[10011,10001,10021,20035],[10013,10003,10055,10001],[20061,10003,10001],[10040,10001,10010,10003],[20064,10006,20101,20096,26],[10012,10005,10030,10006],[20081,10006,10011,10005],[20073,10009,10013,10006],[20000,10009,20032,10006],[10010,10006,10026,10009],[],[],[10013,20064,20061,9],[],[10010,20064,20061,30000],[20102,10036],[10013,10016,20004,10012],[20002,10016,20004,10012],[10015,10012,10010,10016],[20073,20061,7],[],[10010,10011,10015,20061],[],[10010,10013,10019,20061],[10010,20061,10015]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw4,cw14],[[10006,10001,10000,20000],[20000,10001,30000],[10022,20004,10012],[10011,10001,10021,20000],[10042,10003,10008,10001],[20000,10001,10003],[20000,10001,10003],[20000,10006,30000],[10012,10005,10030,10006],[10029,10006,10011,10005],[10008,10009,10025,10006],[20000,10006,10009],[20000,10006,10009],[],[],[10008,20000,20061,30000],[20000,4],[],[10035,10036],[10013,10016,10008,10012],[20004,10012,10016],[20004,10012,10016],[10008,10029,10013,10011],[20000,10011,10029],[20000,10011,10029],[20061,10008,10020],[20061,10008,10020],[]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20000],[20016,10001,20086,20000,45],[10022,20004,10012],[10029,10001,10023,20000],[10042,10003,10008,10001],[10015,10001,10041,10003],[20000,10001,10003],[20016,10006,20023,20000,29],[10012,10005,10030,10006],[10029,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20000,10006,10005],[],[],[10008,20016,20000,20043,30000],[10015,20016,20000,30000],[],[10035,10036],[10013,10016,10008,10012],[10015,10012,20004,10016],[20004,10012,10036],[10008,10029,10013,20061],[10043,20000],[],[10015,10008,10019,10020],[20061,10008,10013],[]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw4,cw10],[[10006,10001,10000,20006],[20057,10001,20103,20061,42],[10022,20098,10012],[10011,10001,10021,20035],[10020,10003,10049,10001],[10019,10001,10050,10003],[20061,4,10001],[20057,10006,20104,20096,33],[10012,10005,10030,10006],[10029,10006,10011,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20000,20061,7,10006],[],[],[10020,20057,20061,9],[10019,20057,20061,30000],[20000,20057,4,20061,9],[10035,10036],[10020,10016,10039,10012],[10019,10012,10038,10016],[20002,20061,4,10012],[10020,10029,20061,10011],[10037,10011,10019,10029],[20000,20061,7,10011],[10019,20061],[],[]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw14],[[20000,10006,10001,10000,7],[20000,4,10001,30000],[20033,10022,4,10012],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,4,7,30000],[20000,10012,10005,20031,10030,10006],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[],[],[20000,10008,4,30000],[],[20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10008,10029,20061,10013,10011],[20000,10010,10011,10015,10029],[20061,10010,10008,10019,10020]]),
([cw5,cw2,cw23,cw0,cw1,cw21,cw4],[[20000,10006,10001,10000,7],[20000,4,10001,30000],[20033,10022,4,10012],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,4,7,30000],[20000,10012,10005,20031,10030,10006],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[],[],[],[20000,10010,4,30000],[20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10008,10029,20061,10013,10011],[20000,10010,10011,10015,10029],[20061,10010,10008,10019,10020]]),
([cw5,cw2,cw26,cw0,cw61,cw1,cw3,cw4],[[10006,10001,10000,20015],[20057,10003,20058,10001],[10004,20063,10046],[20011,10001,20063,35],[10007,10001,10002,20039],[10013,10003,10055,10001],[10040,10001,10010,10003],[20058,10005,10006],[10004,10005,10027,10006],[20011,10006,20065,20120,16],[10007,10006,10024,10005],[10020,10009,10013,10006],[10010,10006,10026,10009],[],[20011,20057,4,20063,30000],[10007,20057,10017,20039],[],[10010,20057,10038,20063],[20011,10004,20063,30000],[10011,10016,10007,10004],[10039,10014],[10037,10004,10010,10016],[],[10013,20011,20063,30000],[],[10020,10007,10013,10017],[10043,10018],[10010,10013,10037,10020]]),
([cw5,cw2,cw26,cw0,cw1,cw46,cw3,cw4],[[10006,10001,10000,20014],[20039,10003,10001],[10004,20039,10046],[10017,10001,20013,20039,35],[20011,10003,20013,10001],[10013,10003,10055,10001],[10040,10001,10010,10003],[20039,10005,20014,10006],[10004,10005,10027,10006],[10017,10006,20077,10005],[20011,10009,20077,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[],[10017,20039],[],[],[10010,20039,10038],[20002,10016,10017,10004],[20063,10016,20039,10004],[10039,10014],[10015,10004,10010,10016],[],[10020,10017,10013],[10010,10017,10015,20016],[10020,20011,10013,20063],[10010,20063,10015,20082],[10010,10013,10019,10020]]),
([cw5,cw2,cw26,cw0,cw1,cw12,cw3,cw4],[[10006,10001,10000,20009],[20038,10003,20007,10001],[10004,20039,10046],[10007,10001,10002,20039],[20065,20039,4,10001],[10013,10003,10055,10001],[10040,10001,10010,10003],[20007,10005,20108,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,20039,6,10006],[10020,10009,10013,10006],[10010,10006,10026,10009],[],[10007,20007,10017,20039],[],[],[10010,20007,10038,20039],[10035,20039],[],[10039,10014],[10015,10004,10010,20039],[],[10020,10007,10013,10017],[10010,10007,10015,10018],[10020,20011,10013,20063],[10037,20063,10010,20011],[10010,10013,10019,10020]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw17,cw4],[[10006,10001,10000,20009],[20062,10003,20068,10001],[10014,20063,10061],[10007,10001,10002,20009],[10039,10003,20116,10001],[20065,20063,4,10001],[10040,10001,10010,10003],[20068,10005,10006],[10014,10005,20117,10006],[10007,10006,10024,10005],[10039,10009,20118,10006],[20011,20063,6,10006],[10010,10006,10026,10009],[],[10007,20062,10017,20009],[],[],[10010,20062,10038,20063],[10011,20061,10007,10014],[],[],[10015,10014,10010,20063],[10039,10007,20063,10017],[20009,10029,10007],[10010,10007,10015,10018],[],[10010,20118,10019,10039],[10015,20063,10010]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw6,cw4],[[10006,10001,10000,20014],[20064,10003,20069,10001],[10004,20063,10046],[10017,10001,10021,20014],[10013,10003,10055,10001],[20011,10003,20013,10001],[10040,10001,10010,10003],[20069,10005,10006],[10004,10005,10027,10006],[10017,10006,10011,10005],[20014,10009,10006],[20011,10009,20077,10006],[10010,10006,10026,10009],[],[10017,20064,20014],[],[],[10010,20064,10038,20063],[10011,10016,10017,10004],[20063,10014],[20063,10016,10004],[10015,10004,10010,10016],[20014,10017],[],[10010,10017,10015,20016],[],[10010,10013,10019,20063],[10010,20063,10015]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw4,cw64],[[10006,10001,10000,20011],[20011,10003,10001],[10004,20065,10001],[10007,10001,10002,20013],[10013,10003,10055,10001],[10038,10001,20011,10003],[20011,4,10001],[20011,10005,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10013,10006],[10038,10006,20011,10009],[20011,10005,10006],[],[10007,20011,20039,10017],[],[10038,20011],[],[10011,10016,10007,10004],[10039,10014],[10038,10004,10016],[20063,10004,10016],[10020,10007,10013,10017],[10038,10007,20016,10018],[20063,10007,20082,10017],[20011,10013,10038],[20011,10013,10020],[]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw4,cw13],[[10006,10001,10000,20002],[20038,10003,20119,10001],[10053,20063,10001],[10007,10001,10002,20034],[10013,10003,10055,10001],[10040,10001,10010,10003],[20011,20063,4,10001],[20004,10005,20108,10006],[10016,10005,10032,10006],[10007,10006,10024,10005],[10020,10009,10013,10006],[10010,10006,10026,10009],[20011,10005,20078,10006],[],[10007,20004,10017,20039],[],[10010,20004,10038,20063],[],[10011,10016,10007,20039],[10039,20063],[10038,20063],[],[10020,10007,10013,10017],[10010,10007,20039,10018],[20039,10011,10007],[10010,10013,10038,10020],[20011,10013,20084,10020],[]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[20016,10003,10001],[10004,20083,10001],[10018,10001,10023,20039],[10013,10003,10055,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[20016,10005,10006],[10004,10005,10027,10006],[10018,10006,10033,10005],[10020,10009,10013,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[],[10018,20016,20039,30000],[],[10015,20016,30000],[20011,20016,4,30000],[10029,10016,10018,10004],[10039,10014],[10015,10004,20039,10016],[20002,20016,4,10004],[10020,10018,10013,20016],[10043,10018],[],[10015,10013,10019,10020],[20011,20016,6,10013],[]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw4,cw10],[[10006,10001,10000,20011],[20057,10003,20058,10001],[10004,20065,10001],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20011,4,10001],[20058,10005,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20011,6,10006],[],[10007,20057,10017,20087],[],[10019,20057,10038,20011],[],[10011,10016,10007,10004],[10039,10014],[10019,10004,10038,10016],[20063,10004,10014],[10020,10007,20063,10017],[10037,10007,10019,10018],[20009,10007,20082,10017],[10019,20011],[],[]]),
([cw5,cw2,cw74,cw0,cw1,cw3,cw6,cw4],[[10006,10001,10000,20009],[20064,10003,20135,10001],[10053,20063,10001],[10017,10001,10021,20009],[10013,10003,10055,10001],[20063,10003,10001],[10040,10001,10010,10003],[20069,10005,20127,10006],[10016,10005,10032,10006],[10017,10006,10011,10005],[20009,10009,10006],[20002,10009,20063,10006],[10010,10006,10026,10009],[],[10011,20061,10017,20014],[10013,20063,9],[],[10010,20064,10038,20063],[10011,10016,10017,20009],[10013,10016,20063,9],[20063,9],[10015,20064,10010,10016],[20009,10017],[],[10010,10017,10015,20063],[],[10010,10013,10019,20063],[10010,20063,10015]]),
([cw5,cw2,cw74,cw0,cw1,cw3,cw4],[[20063,10006,10001,20002,10000,35],[20063,0,10003,2,10001],[20063,10053,4,10001],[20063,10017,10001,20034,10021,35],[20063,10013,10003,10055,10001],[20063,10040,10001,10010,10003],[20002,3,10005,1,10006],[20002,10016,10005,10032,10006],[20009,10017,10006,10011,10005],[20009,10020,10009,10013,10006],[20063,10010,10006,20002,10026,10009],[],[20002,10011,4,54],[20063,10013,4,9,48],[20063,10010,4,30000,10038],[20002,10011,10016,20039,10017,30000],[20063,10013,10016,10039,9],[20063,10015,4,10016],[20009,10020,10017,10013],[20063,10010,10017,20039,10015,10029],[20063,10010,10013,10019,10020]]),
([cw5,cw2,cw34,cw0,cw15,cw1,cw3,cw4],[[10006,10001,10000,20004],[20065,10001,20011,10003],[10004,20004,10046],[20057,10001,20058,20004,35],[10007,10001,10002,20004],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10006,20065,10009],[10004,10005,10027,10006],[20004,10006,10005],[10007,10006,10024,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[],[20057,20011,4,20004,30000],[10007,20011,10018,20004],[10008,20011,10039,20043],[],[20057,10004,20004,10014],[10029,10012,10007,10004],[10020,10004,10008,10014],[10038,20004],[],[],[10015,20057,10019,20004],[20004,10017],[10037,10007,10015,10018],[10015,10008,10019,10020]]),
([cw5,cw2,cw34,cw0,cw1,cw12,cw3,cw4],[[10006,10001,10000,20007],[20007,10001,10003],[10004,20004,10046],[10007,10001,10002,20036],[20057,20007,4,10001],[10042,10003,10008,10001],[10015,10001,10041,10003],[20007,10006,10009],[10004,10005,10027,10006],[10007,10006,10024,10005],[20023,20007,30000,10006],[10008,10009,10025,10006],[10015,10006,10028,10009],[],[10007,20007,10018],[],[10008,20007,20109,10039],[],[10035,10036],[],[10013,10004,10008,10014],[10038,20110],[],[10008,10007,10013,10017],[10037,10007,10015,10018],[10020,20079,10008,20057],[10037,20057,10015,20007],[10015,10008,10019,10020]]),
([cw5,cw2,cw68,cw0,cw1,cw3,cw4],[[20004,10006,10001,20002,10000,35],[20061,0,10001,2,10003],[20038,10022,4,10012],[20004,10018,10001,20061,10021,35],[20061,10042,10003,10008,10001],[20061,10015,10001,10041,10003],[20004,3,10006,1,10009],[20004,10012,10005,10030,10006],[20004,10018,10006,10011,10005],[20004,10008,10009,20061,10025,10006],[20004,10015,10006,10028,10009],[],[20004,10011,4,8],[20004,10008,4,9,10039],[20004,10015,4,50],[20004,10011,10012,10018,10036],[20002,10013,4,10012],[20004,10015,10012,10038,30000],[20004,10008,10018,20061,10013,10011],[20004,10037,10018,10015],[20061,10015,10008,10019,10020]]),
([cw5,cw2,cw68,cw0,cw1,cw3,cw4,cw8],[[10006,10001,10000,20004],[20083,10001,20139,10003],[10022,20004,10012],[10018,10001,10023,20004],[10042,10003,10008,10001],[10015,10001,10041,10003],[20061,10001,10003],[20016,10006,20138,10009],[10012,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20004,10006,10005],[],[10029,20000,10018,20023],[10008,20016,10039,20043],[10015,20023,20004,30000],[],[10029,10012,10018,10036],[10013,20016,10008,10012],[10015,10012,20004,30000],[20004,10036],[10008,10018,10013,20061],[10043,10018],[],[10015,10008,10019,10020],[20061,10008,10013],[]]),
([cw5,cw2,cw57,cw0,cw1,cw3,cw4],[[20063,10006,10001,20002,10000,35],[20063,0,4,10001],[20063,10004,4,10046],[20063,10007,10001,20034,10002,35],[20063,10013,10003,10055,10001],[20063,10015,10001,10041,10003],[20002,3,10005,1,10006],[20002,10004,10005,10027,10006],[20079,10007,10006,20137,10024,10005],[20092,10020,10009,10013,10006],[20063,10015,10006,20002,10028,10009],[],[20063,10007,4,30000,10017],[20063,10013,4,8],[20063,10015,4,58],[20002,10011,4,10004],[20063,10013,10004,10039,10014],[20063,10015,10004,10038,30000],[20079,10020,10007,20063,10013,10017],[20063,10037,10007,20039,10015,10018],[20063,10015,10013,10019,10020]]),
([cw5,cw2,cw57,cw0,cw1,cw3,cw4,cw10],[[10006,10001,10000,20006],[20057,20063,32,10001],[10004,20063,10046],[10007,10001,10002,20055],[10020,10003,10049,10001],[10019,10001,10050,10003],[20063,4,10001],[20058,10005,10006],[10004,10005,10027,10006],[10007,10006,10024,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20092,20063,30000,10006],[],[10007,20057,10017,20010],[10020,20011,10039,20057],[10019,20057,10038,20011],[],[10011,20061,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,20063],[20063,10014],[10020,10007,20063,10017],[10037,10007,10019,10018],[30000,10007,20063,10017],[10019,20063],[],[]]),
([cw5,cw2,cw0,cw69,cw1,cw3,cw4],[[20004,10006,10001,20018,14,30000],[20038,10027,5],[20038,0,5],[20004,10007,10001,20038,10002,12],[20038,10042,10003,20075,10008,10001],[20038,10040,10001,10010,10003],[20004,10027,3,10006],[20004,3,10006],[20004,10007,10006,10024,12],[20004,10008,10009,20009,10025,10006],[20004,10010,10006,10026,10009],[],[20004,10029,7,10007,10027],[20009,10013,10027,10008,5],[20004,10015,10027,10010,5],[20004,10029,1,10007,5],[20009,10020,6,10008,5],[20004,10015,8,10010,5],[20004,10008,10007,20009,10013,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20076,10019,10020]]),
([cw5,cw2,cw0,cw60,cw1,cw3,cw4],[[20004,10006,10001,20018,18,30000],[20038,10022,5],[20038,0,5],[20004,10007,10001,20038,10002,12],[20038,10042,10003,20075,10008,10001],[20038,10040,10001,10010,10003],[20004,10030,3,10006],[20004,3,10006],[20004,10007,10006,10024,12],[20004,10008,10009,20009,10025,10006],[20004,10010,10006,10026,10009],[],[20004,10011,10030,10007,5],[20009,10020,6,10008,10030],[20004,10015,10030,10010,5],[20004,10029,7,10007,5],[20009,10020,1,10008,5],[20004,10015,8,10010,5],[20004,10008,10007,20009,12,10017],[20004,10010,10007,10015,10018],[20018,10010,10008,20006,10019,10020]]),
([cw5,cw2,cw0,cw184,cw1,cw3,cw4],[[20004,10006,10001,20024,10000,3],[20038,10053,5],[20038,0,5],[20004,10007,10001,20038,10002,12],[20038,10042,10003,20093,10008,10001],[20038,10040,10001,10010,10003],[20004,10032,10005,10006],[20004,3,10006],[20004,10007,10006,10024,10005],[20004,10008,10009,20094,10025,10006],[20004,10010,10006,10026,10009],[],[20004,10011,10032,10007,5],[20063,10013,10032,10008,5],[20004,10015,8,10010],[20004,10011,7,10007,5],[20063,10013,6,10008,5],[20004,10015,1,10010,5],[20004,10008,10007,20063,10013,10017],[20004,10010,10007,10015,10018],[20024,10010,10008,20063,10019,10020]]),
([cw5,cw2,cw0,cw15,cw1,cw3,cw6,cw4],[[10006,10001,10000,20014],[10004,20043,10001],[20064,10001,20069,20043,41],[10017,10001,20013,20043,30000],[20131,10003,20073,10001],[20011,10003,20013,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[20014,10006,10005],[10017,10006,20077,10005],[20073,10009,20132,10006],[20011,10009,20077,10006],[10010,10006,10026,10009],[20064,10004,20009,10014],[20061,10012,10017],[20014,10004,20004,10014],[20009,10016,10004],[10015,10004,10010,10016],[],[],[],[10010,20064,10019,20043],[],[],[10010,10017,10015,20016],[],[10010,20131,10019,20043],[10010,20043,10015]]),
([cw5,cw2,cw0,cw15,cw1,cw3,cw4,cw47],[[10006,10001,10000,20011],[10004,20065,10001],[20011,10001,30000],[10007,10001,10002,20013],[10042,10003,10008,10001],[10019,10001,10050,10003],[20011,10001,10003],[10004,10005,10027,10006],[20011,10006,10005],[10007,10006,10024,10005],[10008,10009,10025,10006],[10019,10006,20011,10009],[20011,10006,10005],[20011,10004,20004,10014],[10029,10012,10007,10004],[10020,10004,10008,10014],[10019,10004,20004,10016],[20004,10004,10014],[],[],[10019,20011],[],[20073,10017],[10043,10007,10018],[20000,10007,10018],[10019,10008,10020],[20011,10008,10020],[]]),
([cw5,cw2,cw0,cw15,cw1,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[20016,10001,45],[10018,10001,10023,20000],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10004,10005,10027,10006],[20016,10006,10005],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[20016,10004,20004,10014],[10029,10012,10018,10004],[10020,10004,10008,10014],[10015,10004,20004,10016],[20004,10012,10004],[],[],[10015,20016,10019],[],[20073,20016,30000],[10043,10018],[],[10015,10008,10019,10020],[20011,10008,20082,10020],[]]),
([cw5,cw2,cw0,cw15,cw1,cw3,cw4,cw10],[[10006,10001,10000,20011],[10004,20065,10001],[20057,10001,20058,20011,42],[10007,10001,10002,20013],[10020,10003,10049,10001],[10019,10001,10050,10003],[20011,23,10001],[10004,10005,10027,10006],[20011,10006,10005],[10007,10006,10024,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20011,6,10006],[20057,10004,20076,10014],[10029,10012,10007,10004],[10020,10004,10039,10014],[10019,10004,10038,10016],[20079,10004,20084,10014],[],[],[10019,20057,20011],[],[20043,10017],[10037,10007,10019,10018],[20000,10007,20082,10017],[10019,20085],[],[]]),
([cw5,cw2,cw0,cw15,cw1,cw6,cw4],[[20073,10006,10001,10000,7],[20131,10004,12],[20073,10013,10001,10055,7],[20073,10017,10001,68,7,30000],[20131,10042,10003,10008,10001],[20073,10040,10001,10010,10003],[20073,10004,10005,20133,10027,10006],[20073,7,10006,10013],[20073,10017,10006,7,10005],[20073,10008,10009,20134,10025,10006],[20073,10010,10006,10026,10009],[20073,10013,10004,20004,12,10014],[20073,7,10017],[20009,10020,10016,10008,10004],[20004,10015,10004,10010,10016],[],[],[20073,10010,10013,10019,30000],[],[20073,10010,10017,10015,30000],[20131,10010,10008,10015,10020]]),
([cw5,cw2,cw0,cw76,cw1,cw3,cw4],[[20000,10006,10001,10000,7],[20043,10014,12],[20000,0,10001,2,7],[20000,10029,10001,10023,7],[20043,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10014,10005,20031,10030,10006],[20000,3,10006,1,10005],[20000,10029,10006,10033,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,4,10012,20004,5,10014],[20000,10029,10012,20004,10035,10014],[20009,10020,10014,10008],[20004,10015,10014,10010,10016],[],[20000,10008,6,20043,7,9,48],[20000,10010,7,30000,10019],[20000,10008,10029,20043,7,9,30000],[20000,10010,7,10029],[20043,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw88,cw1,cw3,cw4],[[20000,10006,10001,10000,7],[20033,10022,12],[20000,0,10001,2,7],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10012,10005,20031,10030,10006],[20000,3,10006,1,7],[20000,5,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,4,10012,20004,5,7,8],[20000,10011,10012,20004,5,10036],[20039,10013,10016,20004,10008,10012],[20004,10037,10012,10010,10016],[],[20000,10008,6,20061,7,9,30000],[20000,10010,7,50],[20000,10008,7,10011],[20000,10010,10011,10043,30000],[20061,10010,10008,10037,10020]]),
([cw5,cw2,cw0,cw62,cw1,cw3,cw4],[[20000,10006,10001,10000,7],[20043,10004,12],[20000,0,10001,2,7],[20000,10007,10001,10002,7],[20043,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10004,10005,20031,10027,10006],[20000,3,10006,1,10005],[20000,10007,10006,10024,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,4,10004,20004,5,10014],[20000,7,10007],[20009,10020,10004,10008,10014],[20004,10019,10004,10010,10016],[],[20000,10008,6,20043,7,8],[20000,10010,7,66],[20000,10008,10007,20043,7,10017],[20000,10010,10007,10019,10018],[20043,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw62,cw1,cw3,cw4,cw10],[[10006,10001,10000,30000],[10004,20043,10001],[20057,10001,20058,20043,42],[10007,10001,10002,20043],[10020,10003,10049,10001],[10019,10001,10050,10003],[20043,82,10001],[10004,10005,10027,10006],[20011,10006,20057,10005],[10007,10006,10024,10005],[10020,10009,10034,10006],[10019,10006,10031,10009],[20000,20043,7,10006],[20057,10004,20010,10014],[20061,10012,10007],[10020,10004,10039,10014],[10019,10004,10038,10016],[30000,10004,20000,10014],[],[10020,20011,20043,8],[10037,20057,10019,20011],[],[10020,10007,20043,10017],[10037,10007,10019,10018],[20043,10017],[10019,20043],[],[]]),
([cw5,cw2,cw0,cw1,cw63,cw3,cw4],[[20023,10005,10001,10000,3],[20056,10004,14,10001],[20023,10024,10001,10052,7],[20023,0,10001,2,7],[20014,10042,10003,10008,10001],[20023,10040,10001,10010,10003],[20023,10004,10005,20052,10027,12],[20023,10024,3,10005],[20023,3,10005],[20000,10008,3,10005],[20023,10010,10005,10026,14],[20000,4,10012,20007,10024,10004],[20000,1,10012,20007,5,10004],[20014,10013,10004,20004,10008,10014],[20023,10015,10004,20004,10010,10016],[],[20000,10008,10024,20014,10013,30000],[20023,10010,10024,10015,30000],[20000,10008,6,20053,10025,9],[20023,10010,7,30000,10026],[20023,10010,10008,30000,10019,10020]]),
([cw5,cw2,cw0,cw1,cw91,cw3,cw4],[[20023,10005,10001,10000,3],[20039,10004,26,10001],[20023,10011,10001,10021,7],[20023,0,10001,2,7],[20039,10013,10003,20086,10008,10001],[20023,10040,10001,10010,10003],[20023,10004,10005,20052,10027,10009],[20023,3,10005],[20023,3,10005],[20000,10008,10009,20053,10025,10005],[20023,10010,10005,10026,10009],[20000,10011,10012,20007,5,10004],[20000,4,10012,20052,5,10004],[20039,10013,10004,20004,10008,10014],[20023,10015,10004,20004,10010,10016],[],[20000,10008,6,20014,10013,10011],[20023,10010,10011,10015,30000],[20000,10008,1,20014,10013,9],[20023,10010,7,30000,10015],[20023,10010,10008,20087,10019,10020]]),
([cw5,cw2,cw0,cw1,cw195,cw3,cw4],[[20023,10006,10001,10000,3],[20095,10004,29,10001],[20023,10033,10001,10054,7],[20023,0,10001,2,7],[20095,10042,10003,20086,10008,10001],[20023,10015,10001,10010,10003],[20023,10004,10005,20052,10027,10006],[20023,10033,10006,10005],[20023,3,10005],[20000,10008,3,10006],[20023,10010,10006,10026,8],[20000,10033,10012,20007,5,10004],[20000,4,10012,20007,5,10004],[20014,10013,10004,20004,10008,10014],[20023,10015,10004,20004,10010,10016],[],[20000,10008,10033,20043,10013,9],[20023,10010,7,10033],[20000,10008,6,20043,10013,9],[20023,10010,1,10015,8],[20023,10010,10008,20043,10019,10020]]),
([cw5,cw2,cw0,cw1,cw51,cw12,cw3,cw4],[[10006,10001,10000,20009],[10004,20009,10046],[10007,10001,10002,20009],[20038,10003,20106,10001],[20065,20009,55,10001],[10020,10003,10049,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20004,10009,20107,10006],[20011,20009,6,10006],[10020,10009,10034,10006],[10010,10006,10026,10009],[10035,10036],[20039,10004,20004,10014],[],[10020,10004,10039,10014],[10015,10004,10010,20009],[20004,10007,20039,10017],[],[10020,10007,20009,10017],[10010,10007,10015,10018],[],[],[10010,20007,10019,20010],[10039,20009],[10037,30000,10010,20011],[10010,20007,10019,10020]]),
([cw5,cw2,cw0,cw1,cw51,cw3,cw4],[[20011,10006,10001,10000,6],[20065,10004,55,10001],[20011,10007,10001,20013,10002,30000],[20011,0,10003,2,10001],[20011,10020,10003,10049,10001],[20011,10040,10001,10010,10003],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,3,10009,1,10006],[20011,10020,10009,10034,10006],[20011,10010,10006,10026,10009],[20009,10029,10036,10007],[20011,4,10004,20009,5,10014],[20011,10020,10004,20009,10039,10014],[20079,10015,10004,20009,10010,10016],[20011,6,54],[20011,10020,10007,20014,30000,10017],[20009,10010,10007,20016,10015,10018],[],[20011,10010,6,30000,10019],[20011,10010,6,10020]]),
([cw5,cw2,cw0,cw1,cw19,cw3,cw4],[[20004,10006,10001,20018,10000,5],[20038,10014,5],[20004,10007,10001,20038,10002,12],[20038,0,5],[20038,10042,10003,20075,10008,10001],[20038,10040,10001,10010,10003],[20004,10014,10005,5,10006],[20004,10007,10006,10024,10005],[20004,3,5,10006],[20004,10008,10009,20009,10025,10006],[20004,10010,10006,10026,10009],[20004,10029,10036,10007],[],[20009,10020,10014,10008],[20004,10015,10014,10010,5],[20004,7,10029,5],[20004,10008,10007,20009,12,10017],[20004,10010,10007,10015,10018],[20009,10020,6,10008,5],[20004,10015,8,10010,5],[20113,10010,10008,20076,10019,10020]]),
([cw5,cw2,cw0,cw1,cw46,cw3,cw4],[[20039,10006,10001,20014,10000,30000],[20039,10004,54,10001],[20039,10017,10001,35,30000],[20039,0,10003,2,10001],[20039,10013,10003,20014,10055,10001],[20039,10040,10001,10010,10003],[20014,10004,10005,20048,10027,10006],[20014,10017,10006,57,10005],[20014,3,10009,1,10006],[20014,10020,10009,10013,10006],[20014,10010,10006,20049,10026,10009],[20039,4,10036,10017],[20039,4,10016,5,10004],[20039,10013,10004,20009,10039,10014],[20039,10015,10004,10010,10016],[],[20014,10020,10017,10013],[20039,10010,10017,10015,30000],[20014,10020,6,10013,9],[20039,10010,8,10015,30000],[20014,10010,10013,20087,10019,10020]]),
([cw5,cw2,cw0,cw1,cw78,cw12,cw3,cw4],[[10006,10001,10000,20007],[10004,20004,10046],[10007,10001,10002,20036],[20007,10001,10003],[20057,20007,56,10001],[10042,10003,10008,10001],[10037,10001,10060,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20007,10006,10009],[20023,20007,30000,10006],[10008,10009,10025,10006],[10037,10006,10031,10009],[10035,10036],[20007,10004,20004,5],[],[10013,10004,10008,10014],[10037,10004,10038,20110],[20007,10007,10018],[],[10008,10007,10013,10017],[10037,10007,10043,10018],[],[10008,20007,20010,10039],[],[10020,30000,10008,20057],[10038,20007],[20007,10008,10037]]),
([cw5,cw2,cw0,cw1,cw52,cw3,cw4],[[20004,10006,10001,20024,10000,5],[20038,74,10001],[20004,10007,10001,20038,10002,12],[20038,0,5],[20038,10042,10003,20093,10008,10001],[20038,10040,10001,10010,10003],[20004,5,10005,10006],[20004,10007,10006,10024,10005],[20004,3,10005,1,10006],[20004,10008,10009,20094,10025,10006],[20004,10010,10006,10026,10009],[20004,10011,7,10007,5],[],[20063,10013,30000,10008,5],[20004,10037,8,10010],[20004,7,10011,5],[20004,10008,10007,20063,10013,10017],[20004,10010,10007,10043,10018],[20063,10013,6,10008,5],[20004,10037,8,10010],[20024,10010,10008,20063,10037,10020]]),
([cw5,cw2,cw0,cw1,cw70,cw3,cw4],[[20023,10006,10001,10000,30000],[20095,10004,61,10001],[20023,10018,10001,35,30000],[20023,0,10001,2,10003],[20095,10042,10003,20086,10008,10001],[20023,10015,10001,10041,10003],[20023,10004,10005,20052,10027,10006],[20023,10018,10006,62,10005],[20023,3,10006,1,10005],[20004,10008,10009,20053,10025,10006],[20023,10015,10006,10028,10009],[20004,10035,10012,10004],[20004,4,10012,5,10004],[20039,10013,10004,20004,10008,10014],[20023,10015,10004,20004,10038,8],[],[20004,10008,10018,20043,10013,9],[20023,10037,10018,10015],[20004,10008,6,20043,10013,9],[20023,10037,8,10015],[20023,10015,10008,20043,10019,10020]]),
([cw5,cw2,cw0,cw1,cw12,cw43,cw3,cw4],[[10006,10001,10000,20007],[10004,20113,10046],[10007,10001,10002,20036],[20057,20007,30,10001],[20007,10001,37],[10042,10003,10008,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,20007,6,10006],[20007,10006,14],[10008,10009,10025,10006],[10010,10006,10026,10009],[10035,10036],[],[20007,10004,20004,5],[10013,10004,10008,10014],[10015,10004,10010,20110],[],[20007,10007,30000],[10008,10007,10013,10017],[10010,10007,10015,10018],[20007,6,5],[20007,20011,6,10008],[20007,8,10010],[],[],[10019,20007]]),
([cw5,cw2,cw0,cw1,cw12,cw3,cw6,cw4],[[10006,10001,10000,20009],[10004,20009,10046],[10017,10001,20075,30000],[20064,20009,25,10001],[10013,10003,10055,10001],[20038,10003,20007,10001],[10040,10001,10010,10003],[10004,10005,10027,10006],[10017,10006,20009,10005],[20014,20009,30000,10006],[20004,10009,10013,10006],[20007,10009,20107,10006],[10010,10006,10026,10009],[20102,10036],[],[10013,10004,20004,10014],[20039,20009,30000,10004],[10015,10004,10010,20009],[],[20004,10017],[],[10010,10017,10015,30000],[20009,30000,10013],[20039,20014,54,20064,5],[10037,20064,10010,20014],[],[10010,10013,10019,30000],[10010,20007,10015,20039]]),
([cw5,cw2,cw0,cw1,cw12,cw3,cw4,cw8],[[10006,10001,10000,20007],[10004,20004,10046],[10018,10001,20007,30000],[20083,20007,28,10001],[10042,10003,10008,10001],[10015,10001,10041,10003],[20007,10001,10003],[10004,10005,10027,10006],[10018,10006,20007,10005],[20016,20007,30000,10006],[10008,10009,10025,10006],[10015,10006,10028,10009],[20007,10006,10005],[10035,10036],[],[10013,10004,10008,10014],[10015,10004,20004,12],[20004,10036],[],[10008,10018,10013,30000],[10043,10018],[],[10020,20016,10008,20023],[10043,20023,20016],[20007,8,5],[10015,10008,10019,10020],[20113,10008,20039,10013],[]]),
([cw5,cw2,cw0,cw1,cw12,cw3,cw4,cw10],[[10006,10001,10000,20010],[10004,20010,10046],[10007,10001,10002,30000],[20057,20010,32,10001],[10020,10003,10049,10001],[10019,10001,10050,10003],[20038,20010,13,10001],[10004,10005,10027,10006],[10007,10006,10024,10005],[20011,20010,30000,10006],[10020,10009,10034,10006],[10019,10006,10031,10009],[20004,20010,5,10006],[10035,10036],[],[10020,10004,10039,10014],[10019,10004,10038,30000],[20039,10004,20004,10014],[],[10020,10007,30000,10017],[10037,10007,10019,10018],[20004,10007,20039,10017],[10020,20011,10039,20057],[10037,20057,10019,20011],[20010,30000,5],[10019,20007],[],[]]),
([cw5,cw2,cw0,cw1,cw72,cw3,cw4],[[20011,10006,10001,10000,6],[20065,10004,65,10001],[20011,10007,10001,20013,10002,30000],[20011,0,10003,2,10001],[20011,10013,10003,10055,10001],[20011,10040,10001,10010,10003],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,3,10005,1,10006],[20011,5,10009,10013,10006],[20011,10010,10006,10026,10009],[20098,10011,10016,20009,10007,10004],[20011,4,10004,20063,5,6,8],[20011,10013,10004,20063,5,10014],[20063,10015,10004,10010,10016],[20011,6,30000,10017],[20011,6,10013],[20063,10010,10007,20016,10015,10018],[],[20011,10010,6,58],[20011,10010,10013,10019,30000]]),
([cw5,cw2,cw0,cw1,cw72,cw3,cw4,cw13],[[10006,10001,10000,20009],[10053,20063,10001],[10007,10001,10002,20009],[20038,10003,20024,10001],[10013,10003,10055,10001],[10040,10001,10010,10003],[20011,20063,65,10001],[10016,10005,10032,10006],[10007,10006,10024,10005],[20004,10005,20094,10006],[20004,10009,10013,10006],[10010,10006,10026,10009],[20011,10005,20078,10006],[10011,10016,10007,20009],[20063,10016,5],[10013,10016,20004,20063,5],[10038,20063],[],[20004,10007,20009,10017],[20004,10007,10013,10017],[10010,10007,20009,10018],[20009,10011,10007],[],[10010,20024,10038,20063],[],[10010,10013,10038,20063],[20084,20004,5],[]]),
([cw5,cw2,cw0,cw1,cw33,cw3,cw4],[[20011,10006,10001,10000,6],[20065,10004,76,10001],[20011,10007,10001,20013,10002,30000],[20011,0,10001,2,6],[20011,10042,10003,10008,10001],[20011,10040,10001,10010,10003],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,3,10006,1,10005],[20011,10008,10009,10025,10006],[20011,10010,10006,10026,10009],[20061,10029,10012,20113,10007,10004],[20011,4,10004,20113,5,10014],[20011,6,10008],[20043,10015,10004,30000,10010,10016],[20011,6,8],[20011,10008,10007,20043,30000,10017],[20043,10010,10007,10015,10018],[],[20011,10010,6,66],[20011,10010,10008,10019,30000]]),
([cw5,cw2,cw0,cw1,cw33,cw3,cw4,cw8],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20043],[20016,10001,45],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[10004,10005,10027,10006],[10018,10006,10033,10005],[20016,10006,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[10029,10012,10018,10004],[20016,10004,20004,10014],[20016,10004,10008],[10015,10004,30000,10016],[20061,10012,20011,10004],[20016,10018,20023,8],[10008,10018,20131,20016,30000],[10043,10018],[],[],[10015,20016,10019],[],[10015,10008,10019,20140],[20082,20140,30000],[]]),
([cw5,cw2,cw0,cw1,cw3,cw20,cw4],[[20057,10006,10001,10000,3],[20057,10004,18,10001],[20057,10007,10001,20044,10002,43],[20057,10042,10003,10025,10001],[20057,0,10003,2,10001],[20057,10040,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20011,10007,10006,20060,10024,10005],[20057,10025,3,10006],[20057,3,10006],[20057,10010,10006,10026,9],[20061,10011,10012,20009,10007,10004],[20011,4,10004,20062,10025,10014],[20011,1,10004,20062,5,10014],[20057,10015,10004,20063,10010,10016],[20011,10025,10007,20064,9],[20011,6,9],[20057,10010,10007,20016,10015,10018],[],[20057,10010,10025,10019,9],[20057,10010,6,9,10026]]),
([cw5,cw2,cw0,cw1,cw3,cw79,cw4],[[20057,10006,10001,10000,3],[20057,10004,26,10001],[20057,10007,10001,20044,10002,41],[20057,10013,10003,10055,10001],[20057,0,10003,2,10001],[20057,10040,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20011,10007,10006,20060,10024,10005],[20057,3,10006],[20057,3,10006],[20057,10010,10006,10026,10009],[20061,10011,10012,20009,10007,10004],[20011,10013,10004,20062,5,10014],[20011,4,10004,20059,5,10027],[20057,10015,10004,20063,10010,10016],[20011,6,10013],[20011,1,10007,20064,9],[20057,10010,10007,20016,10015,10018],[],[20057,10010,10013,10019,9],[20057,10010,6,9,10028]]),
([cw5,cw2,cw0,cw1,cw3,cw215,cw4],[[20057,10006,10001,10000,3],[20057,10004,33,10001],[20057,10007,10001,20044,10002,47],[20057,10034,10003,10059,10001],[20057,0,10003,2,10001],[20057,10015,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20011,10007,10006,20060,10024,10005],[20057,10034,3,10006],[20057,3,10006],[20057,10010,10006,10026,8],[20061,10011,10012,20009,10007,10004],[20011,10034,10004,20062,5,10014],[20011,4,10004,20062,5,10014],[20057,10015,10004,20063,10010,10016],[20011,10034,10007,20064,9],[20011,6,9],[20057,10010,10007,20016,10015,10018],[],[20057,10010,6,10034],[20057,10010,1,10019,8]]),
([cw5,cw2,cw0,cw1,cw3,cw21,cw4],[[20091,10006,10001,10000,30000],[20091,10014,48,10001],[20091,10017,10001,20043,10021,30000],[20091,4,10003,9],[20091,0,10003,2,10001],[20091,10040,10001,10010,10003],[20072,10014,10005,20099,10030,10006],[20100,10017,10006,20003,10011,10005],[20091,7,10009,9],[20091,3,10009,1,10006],[20091,10010,10006,10026,10009],[20061,10011,10012,20009,10017,10014],[20100,4,10014,20091,9],[20063,4,10016,5,10014],[20091,10015,10014,20063,10010,10016],[20100,7,10017,20091,9],[20043,7,10029,9],[20091,10010,10017,20043,10015,10029],[],[20091,10010,9,10019],[20091,10010,8,10019,9]]),
([cw5,cw2,cw0,cw1,cw3,cw73,cw4],[[20004,10006,10001,20024,10000,5],[20038,77,10001],[20004,10007,10001,20038,10002,12],[20038,10042,10003,20093,10008,10001],[20038,0,5],[20038,10040,10001,10010,10003],[20004,5,10005,10006],[20004,10007,10006,10024,10005],[20004,10008,10009,20094,10025,10006],[20004,3,10005,1,10006],[20004,10010,10006,10026,10009],[20004,10011,12,10007],[20063,10013,6,10008,5],[],[20004,10015,8,10010],[20004,10008,10007,20063,10013,10017],[20004,7,10011,5],[20004,10010,10007,10015,10018],[20063,6,10013,5],[20024,10010,10008,20063,10019,10039],[20004,10015,8,10010]]),
([cw5,cw2,cw0,cw1,cw3,cw80,cw4],[[20057,10006,10001,10000,30000],[20057,10004,63,10001],[20057,10007,10001,20044,10002,30000],[20057,10039,10003,9],[20057,0,9],[20057,10015,10001,10041,10003],[20058,10004,10005,20059,10027,10006],[20079,10007,10006,20060,10024,10005],[20057,10039,10009,9],[20057,3,9],[20057,10015,10006,10028,10009],[20061,10011,10012,20109,10007,10004],[20063,10039,10004,10014],[20063,4,10004,5,10014],[20057,10015,10004,20063,10038,8],[20043,10039,10007,9],[20043,7,10007,9],[20057,10037,10007,20043,10015,10018],[],[20057,10015,8,10019],[20057,10015,8,10019]]),
([cw5,cw2,cw0,cw1,cw3,cw17,cw4,cw8],[[10006,10001,10000,20004],[10014,20004,10061],[10018,10001,10023,20004],[10042,10003,10008,10001],[20083,20004,28,10001],[10015,10001,10041,10003],[20062,10001,20042,10003],[10014,10005,10030,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[20016,20004,30000,10006],[10015,10006,10028,10009],[20004,10006,10005],[10029,10012,10018,10014],[10039,10014],[],[10015,10014,20004,12],[20004,10012,10014],[10008,10018,20004,20091,9],[20000,10029,20023,10018],[10043,10018],[],[],[10015,10008,10019,10039],[20043,10008,10039],[10015,20023,10019,20125],[20004,30000,5],[]]),
([cw5,cw2,cw0,cw1,cw3,cw22,cw4],[[20023,10006,10001,10000,30000],[20095,10004,79,10001],[20023,79,30000],[20095,10042,10003,20086,10008,10001],[20023,0,10001,2,30000],[20023,10040,10001,10010,10003],[20023,10004,10005,20052,10027,10006],[20023,6,10006,80,10005],[20014,10008,10009,10025,10006],[20023,3,10006,1,10005],[20023,10010,10006,10026,10009],[20061,30000,10012,20007,10004],[20014,10013,10004,20043,10008,10014],[20061,4,10012,20007,5,10004],[20023,10015,10004,8,10010],[20043,10008,6,10013,9],[],[20023,10010,8,10015],[20043,6,10008,9,10013],[20023,10010,10008,20043,10019,8],[20023,10010,8,10015]]),
([cw5,cw2,cw0,cw1,cw3,cw37,cw4],[[20057,10006,10001,10000,30000],[20057,10004,75,10001],[20057,10007,10001,20044,10002,30000],[20057,75,10001],[20057,0,10003,2,10001],[20057,10040,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20003,10007,10006,10024,10005],[20057,7,10009,9],[20057,3,10009,1,10006],[20057,10010,10006,10026,10009],[20061,10011,10012,20009,10007,10004],[20063,30000,10004,9],[20063,4,10004,5,10014],[20057,10019,10004,20063,10010,10016],[20043,7,10007,9],[20043,7,10007,9],[20057,10010,10007,20043,10019,10018],[],[20057,10010,8,10019],[20057,10010,8,10019]]),
([cw5,cw2,cw0,cw1,cw3,cw6,cw4,cw13],[[10006,10001,10000,20009],[10053,20063,10001],[10017,10001,10021,20009],[10013,10003,10055,10001],[20038,10003,20024,10001],[10040,10001,10010,10003],[20064,20063,25,10001],[10016,10005,10032,10006],[10017,10006,10011,10005],[20004,10009,10013,10006],[20004,10009,20094,10006],[10010,10006,10026,10009],[20069,10005,20127,10006],[10011,10016,10017,20009],[10013,10016,20004,20124,9],[20063,10016,5],[10038,20128],[],[20004,10017],[],[10010,10017,20009,20063,30000],[20061,10011,20014,10017],[],[10010,10013,10038,20063],[20063,10013,9],[10010,20024,10038,20063],[20063,30000,5],[]]),
([cw5,cw2,cw0,cw1,cw3,cw6,cw4,cw8],[[10006,10001,10000,30000],[10004,20043,10001],[20064,10001,20043,30000],[10013,10003,10055,10001],[20016,10003,20023,10001],[10015,10001,10041,10003],[20064,10001,20043,10003],[10004,10005,10027,10006],[20016,10006,69,10005],[20073,10009,10013,10006],[20016,10009,20053,10006],[10015,10006,10028,10009],[20014,10006,20136,10005],[20061,10012,30000,10004],[10013,10004,20004,10014],[20039,10016,10004],[10015,10004,20009,10016],[20061,10012,20014,10004],[20073,20016,30000],[],[10043,20064],[],[],[10015,10013,10019,20043],[20043,30000,10013],[20043,8,10015],[20043,8,9],[]]),
([cw5,cw2,cw0,cw1,cw3,cw226,cw4],[[20057,10006,10001,10000,5],[20057,10004,5],[20057,10007,10001,20044,10002,12],[20057,10042,10003,10008,10001],[20057,0,5],[20057,10040,10001,10010,10003],[20058,10004,10005,20059,10027,10006],[20023,10007,10006,10024,10005],[20057,10008,10009,10025,10006],[20057,3,5,10006],[20057,10010,10006,10026,10009],[20004,10011,10012,10007,10004],[20063,10013,10004,10008,10014],[],[20057,10015,10004,20004,10010,5],[20004,10008,10007,20064,10013,10017],[],[20057,10010,10007,20023,10015,10018],[],[20057,10010,10008,10019,10039],[20057,5,8]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw81],[[20058,10005,10001,10000,3],[20065,10004,22,10001],[20058,10007,10001,20044,10002,44],[20058,10042,10003,10008,10001],[20058,10040,10001,10026,10003],[20058,0,10001,2,10003],[20058,10004,10005,20066,10027,10009],[20011,10007,10009,20067,10024,10005],[20058,10008,10009,10025,10005],[20058,10026,10005,10009],[20058,3,10009],[20000,10011,10012,20007,10007,10004],[20011,10013,10004,20068,10008,10014],[20058,4,10004,20004,10026,10016],[20058,1,10004,20004,5,10016],[20011,10008,10007,20069,10013,10017],[20058,10026,10007,20016,30000,10018],[20058,7,10007,20070,30000,10024],[20058,10026,10008,30000,10020],[20058,6,10008,9,10025],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw38],[[20011,10006,10001,29,30000],[20065,10004,29,10001],[20011,10007,10001,20013,10002,46],[20011,10042,10003,10008,10001],[20011,10028,10001,10056,10003],[20011,0,10001,2,10003],[20011,10004,3,10006],[20011,10007,10006,20077,10024,29],[20011,10008,10009,10025,10006],[20011,10028,10006,10009],[20011,3,10009],[20000,10029,10012,20007,10007,10004],[20011,10013,10004,20004,10008,10014],[20023,10028,10004,20004,5,10016],[20023,4,10004,20078,5,10027],[20011,10008,10007,30000,10013,10017],[20023,7,10007,10028,10018],[20023,1,10007,8,10018],[20011,10028,10008,30000,10020],[20011,6,10008,9,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw39],[[20057,10009,10001,33,30000],[20057,10004,33,10001],[20057,10007,10001,20044,10002,47],[20057,10020,10003,10008,10001],[20057,10031,10001,10057,10003],[20057,0,10001,2,10003],[20058,10004,3,10009],[20011,10007,10009,20060,10024,33],[20057,10008,10009,10025,9],[20057,10031,3,10009],[20057,3,10009],[20000,10011,10012,20004,10007,10004],[20011,10020,10004,20062,10008,10014],[20057,10031,10004,20004,5,10016],[20058,4,10004,20088,5,10030],[20011,10008,10007,20064,30000,10017],[20057,10031,10007,20016,30000,10018],[20000,7,10007,30000,10018],[20057,6,10008,10031,10020],[20057,1,10008,8,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw14],[[20000,10006,10001,10000,30000],[20033,10022,50,10001],[20000,10018,10001,10021,30000],[20061,10042,10003,10008,10001],[20000,4,10001,35,10003],[20000,0,10001,2,10003],[20000,10012,10005,20031,10030,10006],[20000,10018,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,7,10006,51,10009],[20000,3,10006,1,10009],[20000,10011,10012,20004,10018,10036],[20002,10013,10016,20004,10008,10012],[20004,4,10012,12,10016],[20004,4,10012,5,10016],[20000,10008,10018,20061,10013,10011],[20000,7,10018,30000],[20000,7,10011,8,10018],[20061,30000,10008,10020],[20061,6,10008,9,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw64],[[20011,10006,10001,10000,30000],[20065,10004,58,10001],[20011,10007,10001,20013,10002,30000],[20011,10013,10003,10055,10001],[20011,10038,10001,35,10003],[20011,0,58,10001],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,10020,10009,10013,10006],[20011,10038,10006,59,10009],[20011,3,10005,1,10006],[20002,10011,10016,20039,10007,10004],[20011,10013,10004,20063,10039,10014],[20063,10038,10004,10016],[20063,4,10004,5,10016],[20011,10020,10007,20063,10013,10017],[20063,10038,10007,20016,30000,10018],[20063,7,10007,20082,30000,10017],[20011,6,10013,10038,10020],[20011,6,10013,8,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw13,cw8],[[10006,10001,10000,20004],[10053,20004,10001],[10018,10001,10023,20004],[10042,10003,10008,10001],[20038,10001,10003],[20016,20004,28,10001],[20038,10001,10003],[10016,10005,10032,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[20004,10006,10009],[20016,10005,20129,10006],[20004,10006,10005],[10029,10016,10018,20110],[10013,10016,10008,20004],[20004,8],[],[20004,30000,10016],[10008,10018,10013,20063],[20004,10018],[20000,20004,30000,10018],[],[8,30000,10020],[20016,10013,20125,10008],[30000,10008,20063,10013],[],[],[20004,50,5]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw13,cw10],[[10006,10001,10000,30000],[10053,20063,10001],[10007,10001,10002,30000],[10020,10003,10049,10001],[10038,10001,20063,10003],[20057,20063,32,10001],[20038,20063,21,10001],[10016,10005,10032,10006],[10007,10006,10024,10005],[10020,10009,10034,10006],[10038,10006,64,10009],[20058,10005,20059,10006],[20004,20063,5,10006],[10011,10016,10007,30000],[10020,10016,10039,20121],[10038,20089],[],[20063,30000,10016],[10020,10007,20063,10017],[10038,10007,30000,10018],[20061,10011,20011,10007],[20004,10007,20063,10017],[20063,8],[20011,20063,30000,10020],[],[],[],[20063,58,5]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw47],[[20011,10006,10001,10000,30000],[20065,10004,66,10001],[20011,10007,10001,20013,10002,30000],[20011,10042,10003,10008,10001],[20011,10019,10001,10050,10003],[20011,0,10001,2,10003],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,10008,10009,10025,10006],[20011,10019,10006,67,10009],[20011,3,10006,1,10005],[20000,10029,10012,20004,10007,10004],[20011,10020,10004,20004,10008,10014],[20004,10019,10004,12,10016],[20004,4,10004,5,10014],[20011,10008,10007,20043,30000,10017],[20000,10043,10007,10018],[20000,7,10007,8,10018],[20011,10019,10008,10020],[20011,6,10008,8,10020],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw8,cw98],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20036],[10042,10003,10008,10001],[10015,10001,10041,10003],[20011,10001,20013,10003],[20016,28,10001],[10004,10005,10027,10006],[10018,10006,10033,10005],[10008,10009,10025,10006],[10015,10006,10028,10009],[20011,10006,20070,10005],[20016,30000,10006],[10029,10036,10018],[10013,10004,10008,10014],[10015,10004,20004,10016],[20004,10036],[],[10008,10018,10013,20016],[10043,10018],[],[],[10015,10008,10019,10020],[20011,10008,20082,10013],[20016,30000,10008],[],[],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw8,cw10],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20043],[10020,10003,10049,10001],[10019,10001,10050,10003],[20057,10001,20044,10003],[20016,28,10001],[10004,10005,10027,10006],[10018,10006,10033,10005],[10020,10009,10034,10006],[10019,10006,20016,10009],[20011,10006,20060,10005],[20016,30000,10006],[10029,10012,10018,10004],[10020,10004,10039,10014],[10019,10004,30000,10016],[20061,10012,20011,10004],[20039,10004,20125,10014],[10020,10018,20043,9],[10043,10018],[],[20000,10018,20016],[10019,20140],[20011,20140,30000,20064,10020],[],[],[],[20016,66,9]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw8,cw65],[[10006,10001,10000,20016],[10004,20083,10001],[10018,10001,10023,20043],[10013,10003,10055,10001],[10015,10001,10041,10003],[20064,10001,20141,10003],[20016,28,10001],[10004,10005,10027,10006],[10018,10006,10033,10005],[10020,10009,10013,10006],[10015,10006,10028,10009],[20082,10006,20142,10005],[20016,30000,10006],[10029,10012,10018,10004],[10013,10004,10039,10014],[10015,10004,20039,10016],[20061,10012,20082,10004],[20039,30000,10004],[10020,10018,10013,20064],[10043,10018],[],[],[10015,10013,10019,10020],[20082,20140,30000],[],[],[],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw98],[[20011,10006,10001,10000,5],[20065,10004,5],[20011,10007,10001,20013,10002,12],[20011,10042,10003,10008,10001],[20011,10040,10001,10010,10003],[20011,0,5],[20011,10004,10005,20114,10027,10006],[20011,10007,10006,20077,10024,10005],[20011,10008,10009,10025,10006],[20011,10010,10006,10026,10009],[20011,3,5,10006],[20115,10029,10036,20007,10007],[20011,10013,10004,20004,10008,10014],[20007,10015,10004,20004,10010,10016],[],[20011,10008,10007,20014,10013,10017],[20007,10010,10007,10015,10018],[],[20011,10010,10008,10019,10020],[20011,6,5,30000],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw235],[[20062,10006,10001,10000,5],[20062,10014,5],[20062,10007,10001,20042,10002,12],[20062,10042,10003,10008,10001],[20062,10040,10001,10010,10003],[20062,0,5],[20068,10014,10005,20031,10030,10006],[20084,10007,10006,20126,10024,10005],[20062,10008,10009,10025,10006],[20062,10010,10006,10026,10009],[20062,3,5,10006],[20000,10011,10012,20004,10007,10014],[20084,10020,10014,20062,10008],[20062,10019,10014,20004,10010,10016],[],[20084,10008,10007,20091,9],[20062,10010,10007,20125,10019,10018],[20000,7,5,30000],[20062,10010,10008,10019,10020],[],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw65],[[20064,10006,10001,10000,30000],[20064,10004,73,10001],[20064,10017,10001,20043,10021,30000],[20064,10013,10003,10055,10001],[20064,10015,10001,10041,10003],[20064,0,9],[20069,10004,10005,20127,10027,10006],[20082,10017,10006,20137,10011,10005],[20064,10020,10009,10013,10006],[20064,10015,10006,10028,10009],[20064,3,9],[20061,10011,10012,20039,10017,10004],[20082,10013,10004,20091,10039,10014],[20064,10015,10004,20063,10038,10016],[20063,4,9,30000],[20082,10020,10017,20064,10013],[20064,10037,10017,20016,10015,10018],[],[20064,10015,10013,10019,10020],[],[]]),
([cw5,cw2,cw0,cw1,cw3,cw14],[[4,10001,35,30000,10000],[4,10022,50,10001],[4,10001,35,30000,10021],[4,10003,35,10001],[4,10001,35,10003],[4,10012,12,10030],[7,10018,10006,10011,10005],[7,10009,51,10006],[7,10006,51,10009],[4,10012,12,10018,10036],[4,10016,12,10012],[4,10012,12,10016],[7,10018,30000,10013,10011],[7,10011,30000,10015,10018],[30000,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw3,cw13,cw8],[[20004,10006,10001,20130,10000,30000],[20038,10053,12],[20004,10018,10001,20038,10023,12],[20038,10042,10003,20075,10008,10001],[20038,10015,12],[20038,10040,10001,10010,10003],[20004,10016,10005,10032,10006],[20004,10018,10006,10033,10005],[20004,10008,10009,20009,10025,10006],[20004,10015,10005,10028,10006],[20004,10010,10006,10026,10005],[20004,10029,10016,10018,12],[20039,10013,10016,20004,10008,12],[],[20004,10038,30000,10016],[20004,10008,10018,20009,10013,30000],[20004,10043,12],[],[20009,10015,10013,10019,10008],[30000,10010,10008,20039,10038,10013],[20004,12,30000,50]]),
([cw5,cw2,cw0,cw1,cw21,cw4],[[4,10001,35,30000,10000],[4,10014,48,10001],[4,10001,35,30000,10021],[4,10003,9,10008],[4,10001,35,10003],[4,10014,12,10030],[7,10017,10006,10011,10005],[7,10009,9,10025],[7,10006,49,10009],[4,10012,12,10017,10014],[4,10016,9,10008],[4,10014,12,10016],[7,10029,9,10013],[7,10017,30000,10015,10029],[9,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw17,cw6,cw4],[[20091,10006,10001,10000,30000],[20091,10014,12],[20091,10017,10001,20043,10021,12],[20091,10013,9],[20091,10042,10003,10008,10001],[20091,10040,10001,10010,10003],[20072,10014,10005,20004,10030,10006],[20004,10017,10006,10011,10005],[20091,7,9,30000],[20091,10008,10009,10025,10006],[20091,10010,10006,10026,10009],[20004,10011,10012,10017,10014],[],[20063,10039,9],[20091,10015,10014,20004,10010,9],[20004,7,9,30000],[],[20091,10010,10017,20004,10015,9],[20091,9,48,10008],[20091,10015,10013,10010,9],[20091,10010,10008,10015,10039]]),
([cw5,cw2,cw0,cw1,cw37,cw4],[[7,10006,75,30000,10000],[75,10001],[7,10007,75,30000,10002],[75,10001],[8,10010],[7,10005,12,10027],[7,10007,10006,10024,10005],[7,10009,9,10025],[7,10006,8,10026],[7,10011,12,10007,10004],[30000,10013,10004,9,10008],[8,10010],[7,10007,9,10013],[7,10007,8,10019],[8,10019]]),
([cw5,cw2,cw0,cw1,cw6,cw4,cw10],[[20064,10006,10001,10000,30000],[20064,10004,71,10001],[20064,10017,10001,20043,10021,30000],[20064,10020,10003,10049,10001],[20064,10019,10001,10050,10003],[20064,10013,9],[20069,10004,10005,20127,10027,10006],[30000,10017,10006,72,10005],[20064,10020,10009,10034,10006],[20064,10019,10006,10031,10009],[20064,7,9,30000],[20061,10011,10012,30000,10017,10004],[20063,10020,10016,10039,10004],[20064,10019,10004,20063,10038,10016],[20063,10013,10004,9],[],[20064,10037,10017,20043,10019,9],[20043,7,10017,10013],[20064,9,8,10019],[20064,9,8,10013],[]]),
([cw5,cw2,cw0,cw3,cw22,cw4],[[6,10006,79,30000,10000],[79,10001],[6,10042,9,10008],[79,30000,10002],[8,10010],[6,10005,80,10006],[6,10008,10009,10025,10006],[6,10006,80,10005],[6,10006,8,10026],[6,10013,9,10008],[30000,10011,10012,10007,10004],[8,10010],[6,10008,9,10013],[6,10008,8,10019],[8,10015]]),
([cw5,cw2,cw0,cw3,cw6,cw4,cw8],[[20064,10006,10001,10000,30000],[20064,10004,70,10001],[20064,10013,10003,10055,10001],[20064,10018,10003,10023,10001],[20064,10015,10001,10041,10003],[20064,10017,10001,20016,10021,10003],[20069,10004,10005,20127,10027,10006],[20064,30000,10009,10013,10006],[20064,10018,10009,10033,10006],[20064,10015,10006,10028,10009],[20016,10017,10006,10011,10005],[20016,10013,10004,20091,9],[20063,10029,10016,10018,10004],[20064,10015,10004,20063,30000,10016],[20061,10011,10012,20016,10017,10004],[],[20064,10015,10013,10019,9],[20016,10017,30000,10013],[20064,9,10018],[20043,9,8],[]]),
([cw5,cw2,cw1,cw52,cw3,cw4],[[5,10006,74,30000,10000],[7,10007,74,30000,10002],[74,10001],[74,10001],[8,10010],[5,10006,7,10024,10005],[5,10004,10005,10027,10006],[5,10009,9,10025],[5,10006,8,10026],[7,10011,5,10004],[7,10007,9,10013],[7,10007,8,10043],[30000,10013,10004,5,10014],[8,10010],[8,10037]]),
([cw5,cw2,cw1,cw12,cw3,cw4,cw13],[[20110,10006,10001,10000,5],[20110,10007,10001,10002,12],[20110,10053,5],[20038,10042,10003,20111,10008,10001],[20110,10040,10001,10010,10003],[20038,10004,5],[20110,10007,10006,10024,10005],[20110,10016,5,10006],[20004,10008,10009,20112,10025,10006],[20110,10010,10006,10026,10009],[20110,10004,10005,20004,10027,10006],[],[20004,10008,10007,20009,10013,10017],[20110,10010,10007,12,10018],[20004,10036,5],[20009,10020,10016,10008,5],[20110,10038,8,10016],[20004,5,8,10004],[20110,10010,10008,30000,10038,10020],[20009,10004,10013,10014,10008],[]]),
([cw5,cw2,cw1,cw3,cw73,cw4],[[5,10006,77,30000,10000],[12,10007,77,30000,10002],[6,10042,9,10008],[77,10001],[8,10010],[5,10006,78,10005],[5,10009,6,10025,10006],[5,10004,10005,10027,10006],[5,10006,8,10026],[6,10008,9,10013],[12,10012,10011,10004,10007],[8,10015],[6,10013,5,10014],[6,10008,8,10019],[8,10010]]),
([cw5,cw2,cw1,cw3,cw17,cw4,cw13],[[20121,10006,10001,10000,5],[20121,10007,10001,20122,10002,12],[20121,10042,10003,10008,10001],[20121,10053,5],[20121,10040,10001,10010,10003],[20121,10014,5],[20004,10007,10006,10024,10005],[20121,10008,10009,10025,10006],[20121,10016,5,10006],[20121,10010,10006,10026,10009],[20123,10014,10005,20004,10030,10006],[20004,10008,10007,20124,9],[20004,10016,10029,5],[20121,10010,10007,20004,12,10018],[20004,10012,10011,10014,10007],[],[20121,10010,10008,10038,10039],[20063,10014,5],[20121,5,8],[20004,5,8,10014],[]]),
([cw5,cw23,cw0,cw59,cw1,cw3,cw4],[[20000,1,10001,2,4],[20033,10022,4,10012],[20000,10006,10001,10000,7],[20000,10011,10001,10021,7],[20096,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[],[],[],[20000,10008,4,30000],[20000,10010,4,30000],[20000,10005,10012,20031,10006,10030],[20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[20000,10008,10029,20096,10013,10011],[20000,10010,10011,10015,10029],[20096,10010,10008,10019,10020]]),
([cw18,cw7,cw0,cw1,cw3,cw4],[[],[3,30000,10027],[],[3,10000],[3,30000,10028],[1,30000,10004],[1,10001],[1,10003],[1,10001],[7,10029,5,10004],[6,10013,5,10014],[30000,10015,10004,5,10016],[6,10008,30000,10013,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw16,cw7,cw0,cw1,cw3,cw4],[[],[3,30000,10044],[3,10000],[],[3,30000,10031],[1,30000,10004],[1,10001],[1,10003],[1,10001],[7,10011,5,10004],[6,10020,5,10014],[30000,10015,10004,5,10016],[6,10008,30000,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw2,cw11,cw0,cw1,cw3,cw4],[[1,10005],[1,10005],[1,30000,10007],[1,30000,10008],[1,10005],[],[4,10001,30000,10002],[4,10003,30000,10008,10001],[4,10001,30000,10010,10003],[4,30000,10011,5,10004],[4,10004,5,10014],[4,10004,5,30000,10010],[30000,10008,10007,10013,10017],[30000,10010,10007,10015,10018],[30000,10010,10008,10019,10020]]),
([cw2,cw7,cw23,cw0,cw1,cw3,cw4],[[],[20000,3,10000,1,7],[20000,10012,10000,20001,10044,11],[20000,10029,7,10011],[20000,10008,7,10000],[20000,10010,10000,10045,11],[20000,7,1],[20002,11,4,30000],[20000,10029,10001,10011,7],[20003,10020,10003,10008,10001],[20000,10015,10001,10010,10003],[],[],[20000,10008,6,20003,7,30000],[20000,10010,7,30000],[20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10008,10029,20003,10013,10011],[20000,10010,10011,10015,10029],[20005,10010,10008,20006,10019,10020]]),
([cw2,cw7,cw26,cw0,cw1,cw3,cw4],[[],[20011,3,10000,1,6],[20011,10004,10000,20012,10027,16],[20011,10007,6,10000],[20011,10020,6,10013],[20011,10010,10000,10045,16],[20011,6,1],[20002,10004,4,10046,10001],[20011,10007,10001,20013,10002,16],[20011,10020,10003,10013,10001],[20011,10015,10001,10010,10003],[],[20011,10007,6,30000,10017],[],[20011,10010,6,30000,10038],[20002,10011,10016,20009,10007,10004],[20009,10039,10014],[20002,10015,10004,10010,10016],[20011,10020,10007,20014,10013,10017],[20015,10010,10007,20016,10015,10018],[20011,10010,10013,10019,10020]]),
([cw2,cw7,cw34,cw0,cw1,cw3,cw4],[[],[20021,3,10000,1,20],[20021,10004,10000,20022,10027,20],[20023,10007,30000,10024,10000],[20021,10008,30000,10047,10000],[20021,10015,10000,10028,20],[20021,20,10001],[20024,10004,4,10046,10001],[20023,10007,10001,10002,20],[20021,10020,10003,10008,10001],[20021,10015,10001,10041,10003],[],[20021,10007,7,20023,10018,30000],[20021,10008,6,10039,30000],[],[20004,10011,10012,10007,10004],[20002,10013,10004,20017,10008,10014],[20004,10038,34],[20004,10008,10007,20025,10013,10017],[20021,10037,10007,20023,10015,10018],[20021,10015,10008,10019,10020]]),
([cw2,cw7,cw0,cw15,cw1,cw3,cw4],[[],[20011,10004,10000,20012,10027,24],[20011,3,6,10000],[20011,10007,6,10000],[20011,10008,6,10047],[20011,10010,10000,10045,24],[20018,10004,30000,10046,10001],[20011,6,1],[20011,10007,10001,20013,10002,7],[20011,10020,10003,10008,10001],[20011,10015,10001,10010,10003],[20011,6,5,10014],[20000,10029,10012,20004,10007,10004],[20011,10020,10004,20004,10008,10014],[20004,10015,10004,10010,10016],[],[],[20011,10010,6,30000,10019],[20014,7,10017],[20000,10010,10007,10015,10018],[20011,10010,10008,10019,10020]]),
([cw2,cw7,cw0,cw61,cw1,cw3,cw4],[[],[20021,10004,10000,20022,10027,36],[20021,3,10000,1,7],[20023,10007,7,10024],[20021,10008,7,10000],[20021,10010,10000,10045,34],[20024,10004,30000,10046,10001],[20021,7,1],[20023,10007,10001,10002,7],[20021,10020,10003,10008,10001],[20021,10037,10001,10010,10003],[20021,7,5,30000],[20000,10011,10012,20007,10007,10004],[20015,10013,10004,20017,10008,10014],[20021,10037,10004,20004,10010,10016],[],[20021,10008,6,7,30000],[],[20000,10008,10007,20025,10013,10017],[20023,10043,10018],[20021,10010,10008,10037,10020]]),
([cw2,cw7,cw0,cw1,cw12,cw3,cw4],[[],[20007,10004,10000,20004,10027,5],[20007,10007,5,10000],[20007,3,5,10000],[20004,10008,5,10000],[20007,10010,10000,10045,14],[20008,10004,5],[20007,10007,10001,10002,14],[20007,14,5,30000],[20008,10020,10003,10008,10001],[20007,10015,10001,10010,10003],[20004,10035,10036],[],[20009,10013,10004,10008,10014],[20007,10015,10004,20004,10010,5],[],[20004,10008,10007,20009,10013,10017],[20007,10010,10007,10015,10018],[20009,10020,6,10008,5],[20007,10037,34,10010,5],[20007,10010,10008,20010,10019,10020]]),
([cw2,cw7,cw0,cw1,cw43,cw3,cw4],[[],[20021,10004,10000,20022,10027,31],[20011,10007,6,10000],[20021,3,10000,1,6],[20021,10008,6,10047],[20021,10010,10000,10045,31],[20024,10004,30000,10046,10001],[20011,10007,10001,20029,10002,31],[20021,6,1],[20021,6,10008],[20021,10015,10001,10010,10003],[20005,10011,10012,20007,10007,10004],[20021,6,5,30000],[20011,10013,10004,20017,10008,10014],[20021,10015,10004,20024,10010,10016],[20021,6,30000],[20011,10008,10007,20025,10013,10017],[20021,10010,10007,20016,10015,10018],[],[],[20021,10019,34]]),
([cw2,cw7,cw0,cw1,cw3,cw17,cw4],[[],[20017,10014,10000,20004,10044,5],[20004,10007,5,10000],[20017,10008,5,10000],[20017,3,5,10000],[20017,10010,10000,10045,18],[20018,10014,5],[20004,10007,10001,20019,10002,18],[20017,10039,10003,10008,10001],[20017,18,5,30000],[20017,10015,10001,10010,10003],[20004,10011,10012,10007,10014],[20009,10039,10014],[],[20017,10015,10014,20004,10010,5],[20004,10008,10007,20020,30000,10017],[20004,7,10029,5],[20017,10010,10007,20004,10015,10018],[],[20017,10010,10008,10019,10039],[20017,10015,34,10010,5]]),
([cw2,cw7,cw0,cw1,cw3,cw6,cw4],[[],[20025,10004,10000,20026,10027,26],[20014,10017,30000,10011,10000],[20025,7,30000,10013,10000],[20025,3,30000,1,10000],[20025,10010,10000,10045,26],[26,30000,10004],[20014,10017,10001,10011,26],[20025,26,10003],[20025,26,10003],[20025,10015,10001,10010,10003],[20003,10011,10012,20009,10017,10004],[20014,10013,10004,20020,30000,10014],[20009,35,10016,5,10004],[20025,10015,10004,20009,10010,10016],[20014,7,10017],[],[20025,10010,10017,30000,10015],[],[20025,10010,10013,10019,30000],[20025,10010,34,10015,30000]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw13],[[],[20004,10016,10000,10048,5],[20004,10007,5,10000],[20004,10008,5,10000],[20004,10010,10000,10045,22],[20004,3,10000,1,5],[20024,22,5,30000],[20004,10007,10001,20024,10002,22],[22,10003],[20024,10038,10001,10010,10003],[20024,22,5,30000],[20004,10011,10016,10007,5],[20002,10013,10016,20004,10008,5],[20004,10038,34],[],[20004,10008,10007,20009,10013,10017],[20004,10010,10007,30000,10018],[20004,7,10011,5],[20024,10010,10008,30000,10038,10020],[20009,6,10013,5],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw8],[[],[20016,10004,10000,20027,10027,29],[20016,10018,30000,20023,10033,10000],[20016,10008,30000,10047,10000],[20016,10015,10000,10028,29],[20016,3,30000,1,10000],[20028,10004,30000,10046,10001],[20016,10018,10001,20023,10023,29],[20016,10020,10003,10008,10001],[20016,10015,10001,10041,10003],[20016,29,10001],[20000,10029,10012,20007,10018,10004],[20016,10013,10004,20004,10008,10014],[20023,10015,10004,20004,30000,10016],[20004,35,10012,5,10004],[20016,10008,10018,30000,10013],[20023,10043,10018],[],[20016,10015,10008,10019,10020],[20016,6,10008,30000,10013],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4,cw10],[[],[20021,10004,10000,20022,10027,33],[20011,10007,30000,20030,10024,10000],[20021,10020,30000,10034,10000],[20021,10019,10000,10031,33],[20021,3,30000,1,10000],[20006,10004,30000,10046,10001],[20011,10007,10001,20029,10002,33],[20021,10020,10003,10049,10001],[20021,10019,10001,10050,10003],[20021,33,30000],[20006,10011,10012,20010,10007,10004],[20011,10020,10004,20017,10039,10014],[20021,10019,10004,30000,10038,10016],[20006,35,10004,5,10014],[20011,10020,10007,20025,30000,10017],[20021,10037,10007,20016,10019,10018],[30000,7,10007,20025,10017],[20021,10019,34],[],[]]),
([cw2,cw23,cw0,cw58,cw1,cw3,cw4],[[20000,4,2],[20000,10012,10005,20031,10030,10006],[20000,10001,10006,7,10000],[20000,10029,10006,10011,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[],[],[],[20000,10008,4,30000],[20000,10010,4,30000],[20033,4,10022,10012],[20004,10035,10036],[20002,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[20000,10011,10001,10021,7],[20061,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20000,10008,10029,20061,10013,10011],[20000,10010,10011,10015,10029],[20061,10010,10008,10019,10020]]),
([cw2,cw23,cw0,cw1,cw9,cw3,cw4],[[20000,7,10006,1],[20000,10012,10005,20031,10030,10006],[20000,10023,10006,10021,10005],[20000,10001,10006,7,10005],[20000,10008,10009,20032,10025,10006],[20000,10010,10006,10026,10009],[],[],[],[20000,10008,7,30000],[20000,10010,7,30000],[20004,12,10051],[20033,4,10022,20000,10001,10012],[20034,10013,10016,20004,10008,10012],[20004,10015,10012,10010,10016],[],[20000,10008,10023,20035,10013,10021],[20000,10010,10021,10015,10023],[20035,10042,10003,10008,10001],[20000,10040,10001,10010,10003],[20035,10010,10008,10019,10020]]),
([cw2,cw25,cw0,cw1,cw3,cw4],[[2,10006],[2,10005],[2,10006],[2,10009],[2,10006],[],[4,10001,10],[4,10003,30000,10008,10001],[4,10001,30000,10010,10003],[4,10022,12,10002,30000],[4,10053,12,10022],[4,10022,12,10053],[12,10002,30000,10013,10011],[12,10002,30000,10015,10029],[30000,10010,10008,10019,10020]]),
([cw2,cw26,cw0,cw1,cw9,cw3,cw4],[[20013,7,10005,1,10006],[20013,10004,10005,20040,10027,10006],[20013,10002,10006,20041,10052,10005],[20013,10001,10006,16,10005],[20013,10020,10009,10013,10006],[20013,10010,10006,10026,10009],[],[20013,10002,7,20039,35,30000],[20013,10003,35,10001],[],[20013,10010,35,30000,10038],[20034,10021,10016,20039,10002,10004],[20034,4,10053,10001,10004],[20009,10039,10014],[20034,10015,10004,10010,10016],[],[20013,10020,10002,20014,10013,10021],[20039,10010,10002,10015,10023],[20013,10020,10003,10013,10001],[20013,10040,10001,10010,10003],[20013,10010,10013,10019,10020]]),
([cw2,cw34,cw0,cw1,cw9,cw3,cw4],[[20044,7,10006,1,10009],[20044,10004,10005,20045,10027,10006],[20023,10002,10006,10052,10005],[20044,10001,10006,20,10005],[20044,10008,10009,10025,10006],[20044,10015,10006,10028,10009],[],[20044,10002,7,20023,35,30000],[20044,10001,35,10003],[20044,10008,35,30000,10039],[],[20004,10021,10012,10002,10004],[20038,4,10022,10001,10004],[20034,10013,10004,20042,10008,10014],[20004,10038,38],[],[20004,10008,10002,20043,10013,10021],[20044,10037,10002,20023,10015,10023],[20044,10042,10003,10008,10001],[20044,10037,10001,10015,10003],[20044,10015,10008,10019,10020]]),
([cw2,cw0,cw15,cw1,cw89,cw3,cw4],[[20011,10004,10005,20114,10027,10006],[20011,6,10006,10005],[20011,10007,10006,20077,10024,10005],[20011,10001,10006,6,10005],[20011,10008,10009,10025,10006],[20011,10010,10006,10026,10009],[20011,6,12,10014],[20000,10029,10012,20004,10007,10004],[20065,12,10004],[20011,10020,10004,20004,10008,10014],[20004,10015,10004,10010,10016],[],[],[],[20011,10010,6,30000,10019],[20011,10001,10007,20013,7,10002],[20043,7,10017],[20000,10010,10007,10015,10018],[20011,10042,10003,10008,10001],[20011,10040,10001,10010,10003],[20011,10010,10008,10019,10020]]),
([cw2,cw0,cw15,cw1,cw9,cw3,cw4],[[20013,10004,10005,20040,10027,10006],[20013,7,10006,10005],[20013,10002,10006,20041,10052,10005],[20013,10001,10006,7,10005],[20013,10008,10009,10025,10006],[20013,10010,10006,10026,10009],[20013,7,12,10014],[20000,10023,10012,20004,10002,10004],[20033,12,10022],[20013,10020,10004,20004,10008,10014],[20004,10015,10004,10010,10016],[],[],[],[20013,10010,7,30000,10019],[],[20043,7,30000],[20000,10010,10002,10015,10023],[20013,10042,10003,10008,10001],[20013,10040,10001,10010,10003],[20013,10010,10008,10019,10020]]),
([cw2,cw0,cw61,cw1,cw9,cw3,cw4],[[20044,10004,10005,20045,10027,10006],[20044,7,10006,1],[20023,10002,10006,10052,10005],[20044,10001,10006,7,10005],[20044,10008,10009,10025,10006],[20044,10010,10006,10026,10009],[20044,7,12,30000],[20000,10021,10012,20036,10002,10004],[20033,12,10022],[20039,10013,10004,20042,10008,10014],[20044,10037,10004,20004,10010,10016],[],[],[20044,10008,7,30000],[],[],[20000,10008,10002,20043,10013,10021],[20023,10043,38],[20044,10042,10003,10008,10001],[20044,10040,10001,10010,10003],[20044,10010,10008,10037,10020]]),
([cw2,cw0,cw1,cw9,cw12,cw3,cw4],[[20036,10004,10005,20004,10027,10006],[20036,10002,10006,10052,10005],[20036,10001,10006,14,10005],[20036,7,12,30000],[20004,10008,10009,20037,10025,10006],[20036,10010,10006,10026,10009],[20004,12,10051],[20038,12,37,30000],[],[20039,10013,10004,20004,10008,10014],[20036,10015,10004,20004,10010,12],[],[],[20004,10008,10002,20009,10013,30000],[20036,10010,10002,10015,30000],[20036,0,12],[20038,10042,10003,20036,10008,10001],[20036,10040,10001,10010,10003],[20009,10020,30000,10008,12],[20036,10037,38,10010,12],[20036,10010,10008,30000,10019,10020]]),
([cw2,cw0,cw1,cw9,cw43,cw3,cw4],[[20044,10004,10005,20045,10027,10006],[20013,10002,10006,20054,10052,10005],[20044,10001,10006,31,10005],[20044,7,10006,1,38],[20044,10008,10009,10025,10006],[20044,10010,10006,10026,10009],[20035,10021,10012,20036,10002,10004],[20046,30000,10022,10001,10004],[20044,35,10004,20046,12,38,30000],[20013,10013,10004,20042,10008,10014],[20044,10015,10004,20046,10010,10016],[],[20044,7,10002,20023,30000,38],[20013,10008,10002,20043,10013,10021],[20044,10010,10002,20023,10015,10023],[20044,38,2],[20044,10042,10003,10008,10001],[20044,10040,10001,10010,10003],[],[],[20044,10019,38]]),
([cw2,cw0,cw1,cw9,cw3,cw17,cw4],[[20042,10014,10005,20004,10030,10006],[20004,10002,10006,10052,10005],[20042,10001,10006,18,10005],[20042,10008,10009,10025,10006],[20042,7,12,30000],[20042,10010,10006,10026,10009],[20004,10021,10012,10002,10014],[20038,12,10022],[20009,10039,10014],[],[20042,10015,10014,20004,10010,12],[],[20004,10008,10002,20043,12,10021],[20004,7,10023,12,10002],[20042,10010,10002,20004,10015,10023],[20042,10042,10003,10008,10001],[20042,39,12,30000],[20042,10040,10001,10010,10003],[],[20042,10010,10008,10019,10039],[20042,10015,38,10010,12]]),
([cw2,cw0,cw1,cw9,cw3,cw6,cw4],[[20014,10004,10005,20048,10027,10006],[20014,41,10006],[20014,10001,10006,26,10005],[20014,7,10009,10013,10006],[20014,7,10009,1,10006],[20043,10010,10006,20049,10026,10009],[20035,10021,10012,20009,30000,10004],[20050,30000,10022,20051,10001,10004],[20014,10013,10004,20043,12,10014],[20009,35,10016,12,10004],[20043,10015,10004,20009,10010,10016],[],[20043,7,30000],[],[20043,10010,10021,10015,30000],[20043,41,10003],[20043,0,10003,2,10001],[20043,10040,10001,10010,10003],[],[20043,10010,10013,10019,30000],[20043,10010,38,10015,30000]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw13],[[20004,10016,10005,10032,10006],[20004,10002,10006,10052,10005],[20004,10001,10006,20046,22,10005],[20004,10008,10009,20047,10025,10006],[20004,10010,10006,10026,10009],[20004,7,10005,1,10006],[20004,10021,10016,10002,12],[20038,12,10053],[20034,10013,10016,20004,10008,12],[20004,10038,38],[],[],[20004,10008,10002,20009,10013,10021],[20004,10010,10002,12,10023],[20004,7,10021,12,10002],[20038,10042,10003,20046,10008,10001],[20038,10040,10001,10010,10003],[20038,40,12,30000],[20046,10010,10008,30000,10038,10020],[20009,30000,10013,12],[]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw8],[[20023,10004,10005,20052,10027,10006],[20023,10023,10006,10054,10005],[20023,10001,10006,29,10005],[20000,10008,10009,20053,10025,10006],[20023,10015,10006,10028,10009],[20023,7,10006,1,10005],[20000,10023,10012,20036,30000,10004],[20033,30000,10022,20023,10001,10004],[20039,10013,10004,20004,10008,10014],[20023,10015,10004,20004,12,10016],[20004,35,10012,12,10004],[],[20000,10008,10023,20043,10013,30000],[20023,10043,38],[],[20043,10042,10003,10008,10001],[20023,10043,10001,10003],[20023,0,10001,2,10003],[20023,10015,10008,20043,10019,10020],[20043,30000,10008,10013],[]]),
([cw2,cw0,cw1,cw9,cw3,cw4,cw10],[[20044,10004,10005,20045,10027,10006],[20013,10002,10006,20054,10052,10005],[20044,10001,10006,33,10005],[20044,10020,10009,10034,10006],[20044,10019,10006,10031,10009],[20044,7,30000,1,10006],[20035,10021,10012,30000,10002,10004],[20055,30000,10022,10001,10004],[20013,10020,10004,20042,10039,10014],[20044,10019,10004,30000,10038,10016],[20055,35,10004,12,10014],[],[20013,10020,10002,20043,30000,10021],[20044,10037,10002,20043,10019,10023],[20043,7,10002,30000,10021],[20044,10020,10003,10049,10001],[20044,10037,10001,10019,10003],[20044,42,30000],[20044,10019,38],[],[]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x0 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x1 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x2 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x3 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x4 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x5 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x6 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x7 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x8 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C8x9 : levelOK false m40_T m40_t 7 (m40_D7.map Prod.fst) ((m40_D8.drop (9*16)).take 16) = true := by decide +kernel
theorem m40_I8 : LevelN false m40_T 8 m40_D8 := levelStep m40_B m40_W m40_I7 (chunks 16 m40_D8 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C8x0
  · exact m40_C8x1
  · exact m40_C8x2
  · exact m40_C8x3
  · exact m40_C8x4
  · exact m40_C8x5
  · exact m40_C8x6
  · exact m40_C8x7
  · exact m40_C8x8
  · exact m40_C8x9
))
noncomputable def m40_D9 : List StD := [
([cw5,cw30,cw2,cw0,cw1,cw3,cw4],[[1,2],[1,10001,10000],[1,10001],[1,2],[1,10001],[1,10003],[],[],[3,30000,10024],[3,30000,10025],[3,30000,10026],[1],[1,3],[1,3],[1,10005],[4,10012,5,10004],[4,10004,5,10014],[4,10004,5,10016],[6,10008,30000,10013,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw5,cw18,cw2,cw0,cw1,cw3,cw4],[[1,2],[1,10001,30000],[1,10001],[1,2],[1,10001],[1,10003],[],[3,30000,10027],[],[3,30000,10013],[3,30000,10028],[1,3],[1],[1,10009],[1,10006],[7,10029,5,10004],[6,10013,5,10014],[30000,10015,10004,5,10016],[6,10008,30000,10013,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw5,cw16,cw2,cw0,cw1,cw3,cw4],[[1,2],[1,10001,30000],[1,10001],[1,2],[1,10001],[1,10003],[],[3,30000,10030],[3,30000,10011],[],[3,30000,10031],[1,3],[1,10009],[1],[1,3],[7,10011,5,10004],[6,10020,5,10014],[30000,10015,10004,5,10016],[6,10008,30000,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw5,cw159,cw2,cw0,cw1,cw3,cw4],[[1,2],[1,10001,10000],[1,10001],[1,2],[1,10001],[1,10003],[],[3,30000,10032],[3,30000,10033],[3,30000,10034],[],[1,10005],[1,10006],[1,3],[1],[7,10011,5,10004],[6,10013,5,10014],[8,10010],[6,10008,9,10013],[7,10007,8,10015],[6,10008,8,10019]]),
([cw5,cw2,cw23,cw0,cw1,cw3,cw4],[[4,10001,10,30000,10000],[4,0,10001,2,30000],[4,10022,10,10001],[4,10001,10,30000,10021],[4,10003,10,10001],[4,10001,10,10003],[4,3,10006,7,1,30000],[4,10012,11,10006],[7,10029,10006,10011,10005],[7,10009,11,10006],[7,10006,11,10009],[],[],[4,30000,10008],[4,8,10010,30000],[12,10035,10036],[4,10016,12,10012],[4,10012,12,10016],[7,10029,30000,10013,10011],[7,10011,30000,10015,10029],[30000,10010,10008,10019,10020]]),
([cw5,cw2,cw26,cw0,cw1,cw3,cw4],[[4,10001,15,30000,10000],[4,0,10003,2,10001],[4,10004,15,10001],[4,10001,15,30000,10002],[4,10003,15,10001],[4,10001,15,10003],[4,3,10005,6,1,10006],[4,10004,16,10006],[6,10006,16,10005],[6,10020,10009,10013,10006],[6,10006,16,10009],[],[4,30000,10007,10017],[],[4,8,10010,30000,10038],[4,10016,30000,10007,10004],[30000,10039,10014],[4,10004,30000,10010,10016],[6,10020,30000,10013,10017],[30000,10010,10007,10015,10018],[6,10013,30000,10019,10020]]),
([cw5,cw2,cw34,cw0,cw1,cw3,cw4],[[4,10001,19,30000,10000],[4,0,10001,2,10003],[4,10004,19,10001],[4,10001,19,30000,10002],[4,10003,9,10008],[4,10001,8,10041],[4,3,10006,8,1],[4,10004,20,10006],[30000,10007,10006,20,10005],[30000,10008,10009,9,10025],[8,10028],[],[4,8,30000,10018],[4,8,30000,10039],[],[4,10012,30000,10007,10004],[4,10004,9,10008],[8,10038],[30000,10008,10007,9,10013],[8,10015],[8,10019]]),
([cw5,cw2,cw0,cw15,cw1,cw3,cw4],[[6,10006,23,30000,10000],[23,10001],[6,0,23,30000,2],[7,10007,23,30000,10002],[6,10042,23,10001],[23,10003],[6,10005,12,10027],[6,3,10006,1,10005],[6,10006,7,10024,10005],[6,10008,10009,10025,10006],[6,10006,24,10009],[6,30000,10004,12,10014],[7,10029,12,10007,10004],[6,10020,12,10014],[30000,10015,10004,12,10016],[],[],[6,8,10010,30000,10019],[30000,10017],[7,10007,30000,10015,10018],[6,10008,30000,10019,10020]]),
([cw5,cw2,cw0,cw61,cw1,cw3,cw4],[[7,10006,27,30000,10000],[27,10001],[7,0,8,2],[7,10007,27,30000,10002],[27,10001],[8,10010],[7,10005,12,10027],[7,3,10006,1,8],[7,10007,10006,10024,10005],[7,10009,9,10025],[7,10006,8,10026],[7,8,30000],[7,10011,12,10007,10004],[30000,10013,10004,9,10008],[8,10010],[],[7,8,30000],[],[7,10007,9,10013],[8,10043],[8,10037]]),
([cw5,cw2,cw0,cw1,cw12,cw3,cw4],[[5,10006,13,30000,10000],[13,10001],[12,10007,13,30000,10002],[13,10001],[13,10001],[13,10003],[5,10004,10005,10027,10006],[5,10006,14,10005],[5,3,30000,1,10006],[5,10009,14,10006],[5,10006,14,10009],[12,10035,10036],[],[30000,10013,10004,5,10014],[30000,10015,10004,5,10010],[],[12,10007,30000,10013,10017],[12,10007,30000,10015,10018],[30000,10020,5,10008],[30000,10037,8,5,10010],[30000,10010,10008,10019,10020]]),
([cw5,cw2,cw0,cw1,cw43,cw3,cw4],[[6,10006,30,30000,10000],[30,10001],[30,30000,10002],[6,0,8,2],[6,10042,9,10008],[8,10010],[6,10005,31,10006],[6,10006,31,10005],[6,3,10006,1,8],[6,10008,10009,10025,10006],[6,10006,8,10026],[30000,10011,10012,10007,10004],[6,8,30000],[6,10013,9,10008],[8,10010],[6,8,30000],[6,10008,9,10013],[8,10015],[],[],[8,10019]]),
([cw5,cw2,cw0,cw1,cw3,cw17,cw4],[[5,10006,17,30000,10000],[17,10001],[12,10007,17,30000,10002],[17,10001],[17,10001],[9,10040,17,10003],[5,10014,10005,10030,10006],[5,10006,18,10005],[5,10009,9,10025],[5,3,30000,1,10006],[5,10006,18,10009],[12,10011,10012,10007,10014],[30000,10039,10014],[],[9,10015,5,30000,10010],[12,10007,9,30000,10017],[12,30000,10029,10007],[9,10010,30000,10015,10018],[],[9,10010,10008,10019,10039],[9,10015,8,10010,30000]]),
([cw5,cw2,cw0,cw1,cw3,cw6,cw4],[[25,30000,10000],[25,10001],[25,30000,10021],[25,10001],[25,10001],[9,10040,25,10003],[30000,10004,10005,26,10006],[30000,10017,10006,26,10005],[30000,10009,9,10013],[30000,3,10009,9,1],[9,10010,26,10009],[30000,10011,10012,10017,10004],[30000,10013,10004,9,10014],[30000,10016,9,10004],[9,10015,30000,10010,10016],[30000,10017],[],[9,10010,30000,10015],[],[9,10010,10013,10019,30000],[9,10010,8,10015,30000]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw13],[[5,10006,21,30000,10000],[21,10001],[12,10007,21,30000,10002],[21,10001],[8,10040,21,10003],[21,10001],[5,10016,10005,10032,10006],[5,10006,22,10005],[5,10009,22,10006],[5,10006,22,10009],[5,3,10005,1,10006],[12,10011,10016,10007,30000],[30000,10013,10016,5,10008],[8,10038],[],[12,10007,30000,10013,10017],[8,10010,30000,10018],[12,30000,10011,10007],[8,10010,30000,10038,10020],[30000,10013,5,10008],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw8],[[28,30000,10000],[28,10001],[28,30000,10023],[28,10001],[8,10015,28,10003],[28,10003],[30000,10004,10005,29,10006],[30000,10018,10006,29,10005],[30000,10008,10009,29,10006],[8,10015,29,10009],[30000,3,10006,29,10005],[30000,10029,10012,10018,10004],[30000,10013,10004,10008,10014],[8,10015,30000,10016],[30000,10012,10004],[30000,10008,10018,10013],[8,10043],[],[8,10015,30000,10019,10020],[30000,10008,10013],[]]),
([cw5,cw2,cw0,cw1,cw3,cw4,cw10],[[32,30000,10000],[32,10001],[32,30000,10002],[32,10001],[8,10019,32,10003],[32,10001],[30000,10004,10005,33,10006],[30000,10007,10006,33,10005],[30000,10020,10009,9,10034],[8,10019,33,10009],[30000,3,9,1],[30000,10011,10012,10007,10004],[30000,10020,10004,9,10039],[8,10019,30000,10038,10016],[30000,10004,9,10014],[30000,10020,10007,9,10017],[8,10037,30000,10019,10018],[30000,10007,9,10017],[8,10019],[],[]]),
([cw2,cw7,cw0,cw1,cw3,cw4],[[],[1,10000],[1,30000,10007],[1,30000,10008],[1,10000],[1,30000,10004],[1,10001],[1,10003],[1,10001],[30000,10011,10012,10007,10004],[30000,10013,10004,10008,10014],[30000,10015,10004,10010,10016],[30000,10008,10007,10013,10017],[30000,10010,10007,10015,10018],[30000,10010,10008,10019,10020]]),
([cw2,cw0,cw1,cw9,cw3,cw4],[[2,10005],[2,10006],[2,10001,10005],[2,10009],[2,10006],[30000,10021,10012,10002,10004],[2,30000,10022],[30000,10013,10004,10008,10014],[30000,10015,10004,10010,10016],[],[30000,10008,10002,10013,10021],[30000,10010,10002,10015,10023],[2,10003],[2,10001],[30000,10010,10008,10019,10020]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C9x0 : levelOK false m40_T m40_t 8 (m40_D8.map Prod.fst) ((m40_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C9x1 : levelOK false m40_T m40_t 8 (m40_D8.map Prod.fst) ((m40_D9.drop (1*16)).take 16) = true := by decide +kernel
theorem m40_I9 : LevelN false m40_T 9 m40_D9 := levelStep m40_B m40_W m40_I8 (chunks 16 m40_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C9x0
  · exact m40_C9x1
))
noncomputable def m40_D10 : List StD := [
([cw5,cw2,cw0,cw1,cw3,cw4],[[0,30000,10000],[0,10001],[0,30000,10002],[0,10001],[0,10003],[30000,10004,10005,1,10006],[30000,10007,10006,1,10005],[30000,10008,10009,1,10006],[30000,10010,10006,1,10009],[30000,10011,10012,10007,10004],[30000,10013,10004,10008,10014],[30000,10015,10004,10010,10016],[30000,10008,10007,10013,10017],[30000,10010,10007,10015,10018],[30000,10010,10008,10019,10020]])]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem m40_C10x0 : levelOK false m40_T m40_t 9 (m40_D9.map Prod.fst) ((m40_D10.drop (0*16)).take 16) = true := by decide +kernel
theorem m40_I10 : LevelN false m40_T 10 m40_D10 := levelStep m40_B m40_W m40_I9 (chunks 16 m40_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m40_C10x0
))
theorem m40_L : LowN false m40_R m40_T 11 := lowSearch m40_B m40_I10 (by decide +kernel)

def topT : Nat := 0xfffffffffffffa00fcf0f800cc000000
def topR : List Nat := [0,1,2,3,4,5,6]
def topE : List (Nat × Nat × Nat) := [(0,42,43),(1,24,26),(2,40,44),(3,18,26),(4,10,26),(5,11,43),(6,9,73)]
theorem topB : baseOK topT topR topE = true := by decide +kernel
theorem stopL : LowN true topR topT 11 :=
  lowLift (vs:=[2,3,4,5,6]) (w:=2) (ss:=[0,1]) topB f20_B f20_L (by decide +kernel)
theorem mtopL : LowN false topR topT 12 :=
  lowLift (vs:=[0,2,3,4,5,6]) (w:=2) (ss:=[1]) topB m40_B m40_L (by decide +kernel)

open PEqualNP.MetaComplexity

def tableFunction (x : Fin 7 → Bool) : Bool :=
  (340282366920938435147402050588171567104 : ℕ).testBit (tableIndex x)

def fastIdx7 (x : Fin 7 → Bool) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
  (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
  (if x 6 then 64 else 0)

theorem tableIndex_eq_fastIdx7 (x : Fin 7 → Bool) : tableIndex x = fastIdx7 x := by
  simp [tableIndex, fastIdx7, Fin.sum_univ_succ]
  omega

def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W topT
theorem graph_proper : proper graph := (baseOK_ok topB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = tableFunction (sample r) := by
  intro r
  unfold tableFunction
  rw [tableIndex_eq_fastIdx7]
  revert r
  decide +kernel

theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=tableFunction x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok topB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W topT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] topT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q,bank,built,hit,limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 tableFunction 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=12) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run

def tableWitness : Circuit :=
  ⟨[⟨.or,[0,2]⟩,⟨.and,[1,3]⟩,⟨.or,[8,2]⟩,⟨.and,[8,4]⟩,
    ⟨.or,[10,5]⟩,⟨.and,[7,3]⟩,⟨.or,[12,4]⟩,⟨.and,[9,13]⟩,
    ⟨.and,[14,11]⟩,⟨.or,[15,6]⟩,⟨.or,[13,11]⟩,⟨.and,[17,16]⟩],18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 tableFunction 12 := by
  refine ⟨tableWitness,by simp [FanInTwo,tableWitness],by decide,?_⟩
  intro x
  unfold tableFunction
  rw [tableIndex_eq_fastIdx7]
  revert x
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 tableFunction t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C,legal,size,eval⟩ := h
  exact tooSmall ⟨C,legal,by omega,eval⟩

end PEqualNP.Outside.V_meta_112054__k12

theorem PEqualNP.Outside.V_meta_112054__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938435147402050588171567104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938435147402050588171567104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112054__k12.upper, PEqualNP.Outside.V_meta_112054__k12.lower⟩
