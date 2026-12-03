import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127807__k14
namespace CertificateWords
def fromWords (words : List ℕ) : ℕ :=
  words.foldl (fun value limb => value * 2 ^ 64 + limb) 0
end CertificateWords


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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := (CertificateWords.fromWords [0xffffffffffffffff, 0xffffffffffffffff])
def xN : Nat → Nat
  | 0 => (CertificateWords.fromWords [0xaaaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa])
  | 1 => (CertificateWords.fromWords [0xcccccccccccccccc, 0xcccccccccccccccc])
  | 2 => (CertificateWords.fromWords [0xf0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0])
  | 3 => (CertificateWords.fromWords [0xff00ff00ff00ff00, 0xff00ff00ff00ff00])
  | 4 => (CertificateWords.fromWords [0xffff0000ffff0000, 0xffff0000ffff0000])
  | 5 => (CertificateWords.fromWords [0xffffffff00000000, 0xffffffff00000000])
  | _ => (CertificateWords.fromWords [0xffffffffffffffff, 0x0])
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
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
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
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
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
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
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
        rw [Bool.cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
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
  · rw [kept,ite_eq_left rfl,mass_cons]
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
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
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
  dsimp at *; omega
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
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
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
  · rw [hc,Bool.cond_false] at h3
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
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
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
    · simp only [Bool.cond_false,List.mem_cons,ih]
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
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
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
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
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
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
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
        · simp only [kept,ite_true,List.mem_cons,not_or]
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
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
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
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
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
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def tabRow (rs : List Nat) (r : Nat) : Nat := rs.getD (r % rs.length) 0
def phaseWire {A} (b : Bool) (v : Wire A) : Wire A := if b then inv v else v
def phaseBit (b x : Bool) : Bool := if b then !x else x
theorem phaseWire_apply {A} (b : Bool) (v : Wire A) (a : A) :
    phaseWire b v a = phaseBit b (v a) := by cases b <;> rfl
def sliceTabChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs rs : List Nat) (b : Bool) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := tabRow rs r
    Nat.blt q 128 && d.testBit q && (T.testBit q == phaseBit b (G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (tabRow rs r))) ||
    (List.range 128).all (fun r => (xN i).testBit (tabRow rs r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (tabRow rs r) == (xN j).testBit r) ||
      (List.range 128).all (fun r => (xN i).testBit (tabRow rs r) == !((xN j).testBit r))))
theorem mkSliceTab {R T R' G E' d L vs rs b} (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceTabChk R T R' G d vs rs b = true) : SliceN true R T (d,L,vs) := by
  have bp := baseOK_ok hB'
  simp only [sliceTabChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨tabRow rs r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (tabRow rs r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = phaseWire b (observe (W G)) := by
    funext r
    rw [phaseWire_apply]
    change bit (f r) (W T) = phaseBit b (bit r (W G))
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (hh | hh) | ⟨j,hj,hh | hh⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (hh r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (hh r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((hh r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    · have e : restrictRows f (observe (W (xN i))) = inv (observe (W (xN j))) := by
        funext r
        change bit (f r) (W (xN i)) = !(bit r (W (xN j)))
        rw [fe,bit_W]
        exact hh r.val r.isLt
      rw [e]
      exact avail_inv rfl (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj)))
  · rw [obs]
    cases b with
    | false => exact observe_proper bp.prop
    | true =>
      intro hc
      have hc' := inv_constant hc
      change Constant (inv (inv (observe (W G)))) at hc'
      rw [inv_inv'] at hc'
      exact observe_proper bp.prop hc'
  · rw [obs]
    cases b with
    | false => exact hL
    | true =>
      intro q bank hr' hit
      have hit' := avail_inv rfl hit
      change Available true bank (inv (inv (observe (W G)))) at hit'
      rw [inv_inv'] at hit'
      exact hL q bank hr' hit'

def gateProg : Nat → Nat → List (Nat × Nat × Nat)
  | 0,_ => []
  | j+1,v => if v=0 then [] else
      let p := v-1
      (p%4,p/4%16,p/64%16) :: gateProg j (p/1024)
def certCut (v : Nat) : Nat × List (Nat × Nat × Nat) := (v%128,gateProg 5 (v/128))
def certPair (x : Nat) : Nat × Nat := (x%128,x/128)
def treeHalves {A : Type} : List A → List A × List A
  | [] => ([],[])
  | [x] => ([x],[])
  | x::y::xs => let z := treeHalves xs; (x::z.1,y::z.2)
def makeCertTree {A : Type} (f : Nat → A) : Nat → List Nat → RTree A
  | _,[] => RE
  | 0,x::_ => RL (f x)
  | _+1,[x] => RL (f x)
  | fuel+1,x::y::xs =>
    let z := treeHalves (x::y::xs)
    RN (makeCertTree f fuel z.1) (makeCertTree f fuel z.2)
def limbValue (xs : List Nat) := xs.foldr (fun x y => Nat.lor x (Nat.shiftLeft y 64)) 0
def readFields (b c mask cmask : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n =>
    let x := Nat.land n mask
    let rest := Nat.shiftRight n b
    if Nat.beq c 0 || !(Nat.beq x mask) then x :: readFields b c mask cmask k rest
    else (Nat.add mask (Nat.land rest cmask)) :: readFields b c mask cmask k (Nat.shiftRight rest c)
def fields (b c n : Nat) (xs : List Nat) :=
  readFields b c ((2^b)-1) ((2^c)-1) n (limbValue xs)
def restoreIds (a : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => let v := Nat.add a x; v::restoreIds v xs
def groupsOf (wires : RTree Nat) (shared : List Nat) : Nat → List Nat → List StP
  | 0,_ => []
  | fuel+1,n::m::data =>
    let vs := (restoreIds 0 (data.take n)).map fun i => (wires.get? i).getD 0
    let tail := data.drop n
    (vs,(restoreIds 0 (tail.take m)) ++ shared) :: groupsOf wires shared fuel (tail.drop m)
  | _+1,_ => []

def r2 (a : Nat) := a * (CertificateWords.fromWords [0x1111111111111111, 0x1111111111111111])

def r3 (a : Nat) := a * (CertificateWords.fromWords [0x101010101010101, 0x101010101010101])

def r4 (a : Nat) := a * (CertificateWords.fromWords [0x1000100010001, 0x1000100010001])

def r5 (a : Nat) := a * (CertificateWords.fromWords [0x100000001, 0x100000001])

def r6 (a : Nat) := a * 18446744073709551617

namespace S0
def T := (r2 6)
def R : List Nat := [0,1]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  intro s h; cases h
def C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def tab : Tabs := (0,4,C.map (mkCut true Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RL (r2 10)) (RL (r2 12)))
def shared : List Nat := []
def D1 : BTree StP := BL []
theorem I1 : LevelNT true T 1 D1 := levelEmpty
def g2x0 := groupsOf bank shared 1 (fields 2 1 8 [0xaa9e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h2x0 : K true T tab 1 D1 g2x0 = true := rfl
def D2 : BTree StP := (BL g2x0)
theorem I2 : LevelNT true T 2 D2 := (LL B good I1 h2x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 3 := lowSearchT B I2 0 rfl
end S0
namespace S1
def T := (r3 22)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r3 15),3,[0,1]),((r3 51),3,[0,2]),((r3 85),3,[1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,1,2,3]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,1,4,5]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,2,4,6]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (certCut 0)) (RL (certCut 2))) (RL (certCut 1)))
def tab : Tabs := (3,9,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 3 10 9 [0x3efbefaf7e7aebd7,0x457ef3])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r3 5 (fields 8 0 10 [0xfaf0eeccaa54320e,0xfefc]))
def shared : List Nat := []
def D1 : BTree StP := BL []
theorem I1 : LevelNT true T 1 D1 := levelEmpty
def g2x0 := groupsOf bank shared 1 (fields 2 2 11 [0x1a396bf3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h2x0 : K true T tab 1 D1 g2x0 = true := rfl
def D2 : BTree StP := (BL g2x0)
theorem I2 : LevelNT true T 2 D2 := (LL B good I1 h2x0)
def g3x0 := groupsOf bank shared 7 (fields 2 3 91 [0x3aab32b3d2b23167,0x655872399c6ab2cb,0x61ece9d594468f67,0xc355454fb3c36552])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 3 (fields 2 4 51 [0xe31d569545438c7,0x554a438c75956519,0x1435])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 1 (fields 2 3 15 [0x1472aa48fe3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 6 := lowSearchT B I5 63 rfl
end S1
namespace S2
def T := (r3 126)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r3 165),3,[0,1]),((r3 195),3,[0,1]),((r3 153),3,[0,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,5,2,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,1,6,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,4,7]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (certCut 0)) (RL (certCut 2))) (RL (certCut 1)))
def tab : Tabs := (3,6,C.map (mkCut true Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RL (3,7))) (RN (RN (RL (2,0)) (RL (6,7))) (RL (4,0)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r3 5 (fields 8 0 9 [0xfaf0eeccc0aaa088,0xfc]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 6 (fields 2 3 78 [0xaab4b338d556a267,0xaaab533caab2d33a,0x55aa99d5556a99c6,0x25])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 1 (fields 2 3 15 [0x55554abe3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 5 := lowSearchT B I4 63 rfl
end S2
namespace S3
def T := (r3 6)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r3 15),3,[0,1])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,1,2,3]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,6,C.map (mkCut true Z),(RN (RN (RN (RL (1,0)) (RL (2,3))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,6))) (RL (2,0)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r3 170)) (RL (r3 240))) (RL (r3 204)))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 1 (fields 2 3 12 [0x15555263])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 4 := lowSearchT B I3 63 rfl
end S3
namespace S4
def T := (r3 100)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r3 240),3,[0,1])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[4,5,6,7]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,5,C.map (mkCut true Z),(RN (RN (RN (RL (2,0)) (RL (5,7))) (RL (5,1))) (RN (RL (2,3)) (RL (5,4)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r3 170)) (RL (r3 240))) (RL (r3 204)))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 1 (fields 2 2 11 [0x15554f3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 4 := lowSearchT B I3 63 rfl
end S4
namespace S5
def T := (r3 30)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r3 51),3,[0,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,1,4,5]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,6,C.map (mkCut true Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RL (2,0))) (RN (RN (RL (1,5)) (RL (4,6))) (RL (2,6)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r3 170)) (RL (r3 240))) (RL (r3 204)))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 1 (fields 2 3 12 [0x15555263])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 4 := lowSearchT B I3 63 rfl
end S5
namespace S6
def T := (r4 47064)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 52275),6,[0,1,2]),((r4 15420),6,[0,1,3]),((r4 52428),6,[0,2,3]),((r4 61680),5,[0,1,3]),((r4 65280),4,[0,1,2]),((r4 21930),4,[0,1,2]),((r4 4080),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 23130),4,[0,1,3]),((r4 39321),4,[0,2,3]),((r4 26214),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 43690),4,[1,2,3]),((r4 20640),3,[0,1]),((r4 49200),3,[0,1]),((r4 20490),3,[0,1]),((r4 16770),3,[0,1]),((r4 60),3,[0,1]),((r4 52224),3,[0,2]),((r4 3084),3,[0,3]),((r4 2313),3,[0,3]),((r4 24672),3,[0,3]),((r4 17425),3,[1,2]),((r4 2720),3,[1,2]),((r4 16705),3,[1,3]),((r4 2570),3,[1,3]),((r4 10280),3,[1,3]),((r4 17476),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[14,15,4,5,10,11,0,1]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[3,2,5,4,11,10,13,12]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[10,11,14,15,2,3,6,7]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[5,4,7,6,13,12,15,14]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[10,11,14,15,8,9,12,13]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[3,10,1,8,7,14,5,12]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[9,11,5,7,8,10,4,6]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[3,2,1,0,11,10,9,8]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[6,4,14,12,3,1,11,9]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,0,11,8,7,4,15,12]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[6,5,2,1,14,13,10,9]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[8,12,0,4,10,14,2,6]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[13,15,5,7,9,11,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[12,5,14,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,5,14,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[12,1,14,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,1,14,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,5,2,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,11,14,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,3,10,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,8,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,5,14,13]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,10,4,14]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[9,11,5,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,6,8,14]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[5,3,13,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,6,10,14]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (makeCertTree certCut 5 (fields 15 25 19 [0x3410f02080038012,0x82fffe82121c1c18,0x1991a183ffff03a0,0xc38441e041ffff43,0x42038407fffd0c0,0xf840397a102fffe0,0x220487e1c1fff])) (makeCertTree certCut 5 (fields 25 36 18 [0x8408000004000019,0x2004102c91081000,0x2140e58820800870,0xbffffff08440200,0x80001040e13a1082,0x85098e41820010,0x2824110c08010600,0x4206844]))) (RN (makeCertTree certCut 5 (fields 25 36 19 [0x5c000036000003,0x8004182002101800,0x10408010a0000881,0xb30440192220242,0x6218200000d21110,0x8080102031884059,0xffffff8c40820020,0x2205c41080f])) (makeCertTree certCut 5 (fields 25 35 18 [0x5800001c000011,0x4002083001040800,0x220080000532c440,0xd04440396208300,0x443828511006190e,0xffffffc0044158,0x1816390606138411,0x2183002])))) (RN (RN (makeCertTree certCut 5 (fields 25 34 19 [0x5400000000000b,0x1962102c52080000,0x1101800002400440,0x80087010a220200,0x8430200000780086,0xffc0882021884058,0x80607982102ffff,0x5c72101639])) (makeCertTree certCut 5 (fields 25 0 18 [0xa0c008404000013,0x584440200000c001,0x11008010a0b08850,0xc00420394208300,0x438200218062904,0xc0e39060000000c0,0x2442079421024120,0x3]))) (RN (makeCertTree certCut 5 (fields 25 34 19 [0x400001a00000c,0x2080001045800,0x1040e39080000430,0x800880084420286,0x24182c7204022110,0x80a0886031c81070,0xffffff8e4082c520,0x420b83c21100f])) (makeCertTree certCut 5 (fields 15 25 18 [0x34405100a0458004,0x341050402100408,0x7fffe46820ffffc3,0x407fffe180c26821,0x3a102ffff0a332f4,0x3ffff97a202ffff9,0x880707c18])))))
def tab : Tabs := (148,49,C.map (mkCut true Z),(RN (makeCertTree certPair 5 (fields 11 0 25 [0xc490301163d42004,0x122204208951bc3e,0x3587b11c3446f070,0xca3ec600d20821c0,0x288b0])) (makeCertTree certPair 5 (fields 11 0 24 [0x8558ae0c20ec1f0c,0xc0338200320ca1f,0x528950641c851085,0xfc2781d8d519c200]))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RN (makeCertTree r4 5 (fields 16 0 18 [0x3f080ff008cc0050,0x888c777055504c4c,0xc000ae00aa008f00,0xf800f050ea00c8c8,0xffa0faf0])) (makeCertTree r4 5 (fields 16 0 18 [0x440030f00c0800cc,0x88f880cc5f0050dc,0xc4c4afaaaaaaa0aa,0xfa00f0faeaeecc88,0xfff0ff0c]))) (RN (makeCertTree r4 5 (fields 16 0 18 [0x40c82a220aaa00aa,0x88cc80885a5a5000,0xc0ccaeaeaa22a000,0xf8f8f0aaeac0cc0c,0xffc0ff00])) (makeCertTree r4 5 (fields 16 0 17 [0x44cc37000ccc00fa,0x8c888800707050fa,0xc840bb00aaf0a0f0,0xfa50f500f000cccc,0xff50])))) (RN (RN (makeCertTree r4 5 (fields 16 0 18 [0x404422aa0a0a00a0,0x88c87f5055aa4f00,0xc0c0aeaaaa0a8f88,0xf888f0a0eaaacc00,0xffaafafa])) (makeCertTree r4 5 (fields 16 0 17 [0x444433220c0c00f0,0x8c0080f05f5050f0,0xc800b0b0aaeea0ec,0xfa32f300eeaaccc0,0xff44]))) (RN (makeCertTree r4 5 (fields 16 0 18 [0x40cc2a2a0c0000c8,0x88f080aa5d005050,0xc0eaaf00aaa0a0a0,0xf8fcf0f0eaeacc44,0xffc8ff0a])) (makeCertTree r4 5 (fields 16 0 17 [0x4c003f000f0004cc,0x8c8c888877005500,0xc888bf88aafaa2a2,0xfaaaf7f0f030d050,0xff88])))))
def shared : List Nat := (List.range 49).map Nat.succ
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 3 (fields 7 0 23 [0x847ff840c185c104,0x8b8209fa814185c0,0xb7f4b0c6])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 2 (fields 6 3 18 [0xc8c414dc46b42005,0x673fc80a6220])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def g4x1 := groupsOf bank shared 4 (fields 5 6 31 [0x965fbc8fd40fe025,0xbf0161fe2638dbf0,0x2be74b7e12be6295,0x59f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x1 : K true T tab 3 D3 g4x1 = true := rfl
def g4x2 := groupsOf bank shared 5 (fields 6 4 39 [0x7abfc0cfd4317104,0x5ca11cea630451,0x255eb8015c4c77ed,0xd69132f00551])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x2 : K true T tab 3 D3 g4x2 = true := rfl
def g4x3 := groupsOf bank shared 3 (fields 7 0 27 [0xf6825092a288c105,0xcb41e4ca1d5e0c2,0x10b60f265a502088])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x3 : K true T tab 3 D3 g4x3 = true := rfl
def g4x4 := groupsOf bank shared 1 (fields 6 3 12 [0xd17f005a62523145,0x2ee])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x4 : K true T tab 3 D3 g4x4 = true := rfl
def g4x5 := groupsOf bank shared 22 (fields 5 7 177 [0xbbbef11f1ff83825,0xc22a4fbdabbe7904,0x84b56df788fd417e,0xfee3297fbcefc9cb,0xa11472fe0a08fd40,0xff00a559f7ce84ff,0xbfa1813e22bdb22f,0xf8ba98f84beadf90,0x3efb46a63e12cbfb,0x3e02be50d18f80ab,0x40bf98f80af937a6,0x59f7e5d237f115ea,0xe7df2ab8ffc254df,0x539f7caab45f094,0x675bf095ed9295fc,0xf41456fc258dfa36,0xbf4bed15bf09567d,0x94e7df214d6fc25b,0x59fc48345bf0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x5 : K true T tab 3 D3 g4x5 = true := rfl
def g4x6 := groupsOf bank shared 7 (fields 6 7 61 [0xa0bfca1a9460b085,0x8521fb4e98a1e08,0xe08a523fe1a9450f,0x6970c571fc2d52a1,0x9188203abf01c69b,0xfc017776909fd11a,0x2990e0b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x6 : K true T tab 3 D3 g4x6 = true := rfl
def g4x7 := groupsOf bank shared 11 (fields 7 6 91 [0xea009ca88305c185,0x93d3238eaf06101,0xd490e0e55b820af,0x6fe0c61254dc0856,0x165831834e4a0216,0x213e181a248cc02,0x1398042c030588cc,0x891598042cb0a3ca,0xe1469a98042bb121,0xb162469a98042cb1,0x4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x7 : K true T tab 3 D3 g4x7 = true := rfl
def D4 : BTree StP := (BN (BN (BN (BL g4x0) (BL g4x4)) (BN (BL g4x2) (BL g4x6))) (BN (BN (BL g4x1) (BL g4x5)) (BN (BL g4x3) (BL g4x7))))
theorem I4 : LevelNT true T 4 D4 := (LN (LN (LN (LL B good I3 h4x0) (LL B good I3 h4x4)) (LN (LL B good I3 h4x2) (LL B good I3 h4x6))) (LN (LN (LL B good I3 h4x1) (LL B good I3 h4x5)) (LN (LL B good I3 h4x3) (LL B good I3 h4x7))))
def g5x0 := groupsOf bank shared 1 (fields 7 0 10 [0xb91e34c020920106,0x30])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 1 (fields 6 2 13 [0x5a3bf3cf61fcc185,0x180cd])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def g5x2 := groupsOf bank shared 4 (fields 6 3 45 [0x863099b93f64a084,0x30cc7403898f4a87,0x220390040e6b4ede,0x301935a76f1453f8,0x8d6bf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x2 : K true T tab 4 D4 g5x2 = true := rfl
def g5x3 := groupsOf bank shared 8 (fields 5 6 97 [0xc2afc0f9d2bf88c5,0xf7b50fbc9f88a713,0x9bef6ea8cfd05227,0xdafa0b74a3f0b44e,0xfb027314d5fdedd4,0x96fbe556c1f194a,0x2b7c0f9d094fca5f,0x5bef417d4fc8561e,0x12f9d2df94b4fc43,0x29f32d6f8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x3 : K true T tab 4 D4 g5x3 = true := rfl
def g5x4 := groupsOf bank shared 3 (fields 5 6 30 [0xda4ffcb8e0fb445,0x7845f03e55aa4ff9,0x22c7dedd1e6f88b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x4 : K true T tab 4 D4 g5x4 = true := rfl
def g5x5 := groupsOf bank shared 32 (fields 6 6 381 [0xe17b3cd686fc7105,0x7f3cd685fc80c5c4,0x3d2555b0b106e922,0x257e384154982fc0,0x1af100842011723d,0x34c3ba4841aeff27,0xc3b36431863f400f,0xb16c614b67f00f34,0x1462520880f83cd6,0x50540bf3d25556dc,0xc5ccf495b9e14520,0x1486ae78719cfc70,0xf0c50953512b300f,0xa7085101dcf35ab5,0x39ac8418bc8f37d0,0x40851c66c4fcf34c,0x15dc5191dcf35a63,0x10620a17200f4893,0x50dbc8014f68d577,0xc40b200f64e5771c,0x3c535557710604c2,0x44955771858cadc0,0x7714514150107f01,0x15f345542fcf3d85,0xd1451b23d2552e82,0x548119af4f35a3f,0x2cc63f00f35a3be2,0x86822ff1467942c2,0x7f14650607300f14,0xac683d00f3454053,0x6c803d21ce37f145,0xc718c38dfc418624,0x25137f185a463f43,0x91481c9141fc03cd,0xc13fb00f3474cdfc,0x51337f10410c0c20,0x554dfc418a2f500f,0xc65e003ca0c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x5 : K true T tab 4 D4 g5x5 = true := rfl
def g5x6 := groupsOf bank shared 10 (fields 6 7 106 [0xe002990d09fc40c6,0xcc16daf8e185762f,0x42bf74312c2d0bcd,0x9ad3d7063080e491,0xabf70c49427e00a7,0x9260dfc319707248,0xe18c0b1fc0fe0b62,0x12f3b2053205546f,0xefe3e6d82d0dfc3,0xefe0f2914d0dfc31,0x8029039ad0dfc518,0x7a4899])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x6 : K true T tab 4 D4 g5x6 = true := rfl
def g5x7 := groupsOf bank shared 8 (fields 5 7 93 [0xf88b7db33a9f9065,0x9fd836e94fc8230f,0xef69a85ff6298b7e,0xb5a04f9cc6298257,0x29ae42b064fe07ca,0xea927c0fd36a821f,0x27f04ab5410f8ca3,0x7e04bda6a2df90cf,0x7e55374b7e32a2e5,0x4dc8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x7 : K true T tab 4 D4 g5x7 = true := rfl
def g5x9 := groupsOf bank shared 2 (fields 6 1 20 [0x3191dcf9ec704085,0x6ffcc8308695dc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x9 : K true T tab 4 D4 g5x9 = true := rfl
def g5x10 := groupsOf bank shared 4 (fields 6 6 45 [0xa7f371a12550f0c6,0xffd8f35a405dc218,0xc802074955771868,0xf35a43c0c5bd004e,0xb98c8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x10 : K true T tab 4 D4 g5x10 = true := rfl
def g5x11 := groupsOf bank shared 2 (fields 6 0 27 [0x62f500f4d4d961c5,0xf4aa52318598c04,0x52820f20])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x11 : K true T tab 4 D4 g5x11 = true := rfl
def g5x12 := groupsOf bank shared 1 (fields 6 5 11 [0xf114c80a62523144,0x5f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x12 : K true T tab 4 D4 g5x12 = true := rfl
def g5x13 := groupsOf bank shared 17 (fields 6 6 192 [0x6fcf3531c9fc4086,0xff3b66b54850c43e,0xcc03cd6ae3cf106d,0xf4955683c4180feb,0x5a4ab3c718f3f200,0x1468cb0d00f200f3,0x8987cc03cd682ecf,0x83e0f3531f16c31a,0x61fcf35aa24145a,0x4e4f37da4210a513,0x9a6733cd6a1ac314,0x1aee0f35a608b021,0x518fc8f495548bc2,0xd11bd00f3531d5dc,0xd403cd48c27f0c50,0x4d4f3531cdfc3148,0xf34534837f1861e,0x68dfc614319a2350,0x12086083cc42cd])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x13 : K true T tab 4 D4 g5x13 = true := rfl
def g5x14 := groupsOf bank shared 4 (fields 6 5 47 [0x7ff971aa542c4086,0xe66e0397a8a1e20a,0xcbf80e35498b882b,0x1e6b4b8d78e3322f,0x1c0c1433fe60])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x14 : K true T tab 4 D4 g5x14 = true := rfl
def g5x15 := groupsOf bank shared 17 (fields 6 6 209 [0x51b2340fd8342085,0xff0d8c8f6a2d4210,0xd0624d68bfc21068,0xd689fc41064bf3c1,0x913441435b500330,0xfcd1855c50723e7b,0x80cd5a30bf3cf600,0x4acc035a7603c515,0xf36f20c8c7195e,0xd32318692b1ce0f2,0x60c6041c803cd69,0x2dce0028535a5771,0xf47f24635a5770c6,0x3500330dbf71c524,0x2cf37f0c554b28d2,0x554dfc51894b23cd,0xc514f448d400cc34,0xfc8205e0f24468df,0x600918d68dfc6168,0x8d68dfc719845317,0xe289701e401413])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x15 : K true T tab 4 D4 g5x15 = true := rfl
def g5x16 := groupsOf bank shared 1 (fields 6 4 12 [0x4c1e0f3580b7f145,0x88f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x16 : K true T tab 4 D4 g5x16 = true := rfl
def g5x18 := groupsOf bank shared 4 (fields 6 5 42 [0xfc8070556960b0c6,0x7a00e1875318a28b,0xf35a73010587ec0,0x30434dfc21302a0e,0x119])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x18 : K true T tab 4 D4 g5x18 = true := rfl
def g5x19 := groupsOf bank shared 3 (fields 5 6 38 [0x96b7c0f9d29f90e5,0x3e74ab1f2146609,0x1f31c6df98abc2df,0x4131e1f8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x19 : K true T tab 4 D4 g5x19 = true := rfl
def g5x20 := groupsOf bank shared 2 (fields 4 6 21 [0x39bde34bf0febf46,0x63fe4a2ffdf2567])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x20 : K true T tab 4 D4 g5x20 = true := rfl
def g5x21 := groupsOf bank shared 12 (fields 6 4 141 [0x63f3cd194afc3106,0xf4d4afc31851ac2,0x3a3861a90c61c7f0,0x14d6a023200f35a1,0x316213371a9d63c3,0xc61950b571a1b73c,0x8507200138d69db,0xd0f34c3849fc41be,0x3cf6049fc5156183,0x584dfc5146504235,0xdfc21b44d0a753cd,0xdfc5158e843cd4c7,0x14ff6566753cb09a,0x2aab23c131adfc3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x21 : K true T tab 4 D4 g5x21 = true := rfl
def g5x22 := groupsOf bank shared 1 (fields 6 0 11 [0xe0761c81cdbf70c6,0x3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x22 : K true T tab 4 D4 g5x22 = true := rfl
def g5x23 := groupsOf bank shared 4 (fields 6 6 41 [0xf145cc0377b42144,0xbf35a1392c4086f7,0x14accd6a3a421119,0x20f500d14e1cdfc5,0x98])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x23 : K true T tab 4 D4 g5x23 = true := rfl
def g5x24 := groupsOf bank shared 1 (fields 6 0 9 [0x3a11c6a950f046])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x24 : K true T tab 4 D4 g5x24 = true := rfl
def g5x25 := groupsOf bank shared 4 (fields 6 0 52 [0xe046cdc69e7cf145,0xc014f36f5231c619,0x6a98c71b7607382c,0x529d0450730053cd,0x344c8aa4d5770c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x25 : K true T tab 4 D4 g5x25 = true := rfl
def g5x26 := groupsOf bank shared 6 (fields 6 5 63 [0x3fbfb84fc638f145,0xc6955143c41bd488,0xb4a87883506c3f01,0x4f08567e4640382a,0x8098c215ac9c5c3f,0xf35a82c04613371a,0x3a18])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x26 : K true T tab 4 D4 g5x26 = true := rfl
def g5x27 := groupsOf bank shared 1 (fields 6 0 10 [0x46d8f35a9a60c5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x27 : K true T tab 4 D4 g5x27 = true := rfl
def g5x28 := groupsOf bank shared 2 (fields 6 0 23 [0x60f401c69f2a30c5,0x50723cd69d06e14,0x398])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x28 : K true T tab 4 D4 g5x28 = true := rfl
def g5x29 := groupsOf bank shared 21 (fields 6 7 249 [0xba9e6a638bfc2106,0x9e6b5050206378f8,0x4409fc410631b4ff,0x7a7882ca36a01e6a,0xe9e28ad885e479ec,0xc30a9d63660286b5,0x7e29c66801e6b5b2,0x600f35a65c5c318d,0x3200f9d58171052b,0x7cea909b820c5ff1,0x5aae110557fb466a,0x5509c318a50ee8f3,0x2767145161d4f495,0x8c335fd0101ccf36,0xf761e801e69874b3,0x85e479ad474842c4,0x164fe3eae3515418,0x51ac1f33cd6a0b03,0xd87f2001392555dc,0xf500f3527771c55,0xad1807f1c504305b,0x8e2a008c104cf479,0xe214fc03cd68b05f,0x38d705fe30aa1612,0x66701b3001])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x29 : K true T tab 4 D4 g5x29 = true := rfl
def g5x30 := groupsOf bank shared 7 (fields 6 6 74 [0x74ff71aa543420c6,0xb248a6bd3c2149fc,0x341c816dad571454,0x238e6a59c317efc4,0x3c05b6a0b0215907,0x1782c435a76f0c68,0xfc8f49e33714557f,0x13fc724])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x30 : K true T tab 4 D4 g5x30 = true := rfl
def g5x31 := groupsOf bank shared 7 (fields 5 6 75 [0x9167cc96ea9f9046,0x52b9f325ba9be711,0x16a34fef8daac7c6,0xe43453fbdd9ab1f1,0x32f8cfc064b75563,0xcb0fc0f69871b7e2,0x63ad6f81f20d2df9,0x210])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x31 : K true T tab 4 D4 g5x31 = true := rfl
def D5 : BTree StP := (BN (BN (BN (BN (BN (BL g5x0) (BL g5x16)) (BN (BL []) (BL g5x24))) (BN (BN (BL g5x4) (BL g5x20)) (BN (BL g5x12) (BL g5x28)))) (BN (BN (BN (BL g5x2) (BL g5x18)) (BN (BL g5x10) (BL g5x26))) (BN (BN (BL g5x6) (BL g5x22)) (BN (BL g5x14) (BL g5x30))))) (BN (BN (BN (BN (BL g5x1) (BL [])) (BN (BL g5x9) (BL g5x25))) (BN (BN (BL g5x5) (BL g5x21)) (BN (BL g5x13) (BL g5x29)))) (BN (BN (BN (BL g5x3) (BL g5x19)) (BN (BL g5x11) (BL g5x27))) (BN (BN (BL g5x7) (BL g5x23)) (BN (BL g5x15) (BL g5x31))))))
theorem I5 : LevelNT true T 5 D5 := (LN (LN (LN (LN (LN (LL B good I4 h5x0) (LL B good I4 h5x16)) (LN levelEmpty (LL B good I4 h5x24))) (LN (LN (LL B good I4 h5x4) (LL B good I4 h5x20)) (LN (LL B good I4 h5x12) (LL B good I4 h5x28)))) (LN (LN (LN (LL B good I4 h5x2) (LL B good I4 h5x18)) (LN (LL B good I4 h5x10) (LL B good I4 h5x26))) (LN (LN (LL B good I4 h5x6) (LL B good I4 h5x22)) (LN (LL B good I4 h5x14) (LL B good I4 h5x30))))) (LN (LN (LN (LN (LL B good I4 h5x1) levelEmpty) (LN (LL B good I4 h5x9) (LL B good I4 h5x25))) (LN (LN (LL B good I4 h5x5) (LL B good I4 h5x21)) (LN (LL B good I4 h5x13) (LL B good I4 h5x29)))) (LN (LN (LN (LL B good I4 h5x3) (LL B good I4 h5x19)) (LN (LL B good I4 h5x11) (LL B good I4 h5x27))) (LN (LN (LL B good I4 h5x7) (LL B good I4 h5x23)) (LN (LL B good I4 h5x15) (LL B good I4 h5x31))))))
def g6x0 := groupsOf bank shared 6 (fields 5 6 73 [0xc29fc0f6eacf8485,0xa7c0f6ea4f948731,0x260f90a62bf278c6,0x8f90ca2898f81edd,0x2a249fc0a7b7437c,0xc2653e07b74993e5,0x29fdedd0eaf8cac7,0xc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 5 (fields 6 4 54 [0xb201c683f2050c5,0x13201c34d8fc5105,0xf0f33cd6b94c3145,0x4dc03cd6ac80417b,0x300f35a163f14504,0xe0507])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def g6x2 := groupsOf bank shared 1 (fields 4 6 12 [0x718fd80fd2ffdf55,0x38f5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x2 : K true T tab 5 D5 g6x2 = true := rfl
def g6x3 := groupsOf bank shared 5 (fields 4 6 66 [0x8fc00fd2fd2cfd86,0x4bf57d9f55d37132,0xfdc3d9708a3f003f,0x650bcd0a6f003f4b,0x5218fc00fd41ffdf,0x8fc00fd12bfdf55d,0x111])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x3 : K true T tab 5 D5 g6x3 = true := rfl
def g6x4 := groupsOf bank shared 3 (fields 6 4 36 [0xb13201c34da63105,0xf300f35a549b8619,0xc425adfc41553010,0x3610f63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x4 : K true T tab 5 D5 g6x4 = true := rfl
def g6x5 := groupsOf bank shared 31 (fields 5 6 399 [0x5014fef6fa7f8865,0x630d3fd9baafe219,0x898f81e546a9f90c,0xf03dba8fea194245,0x81ed2d62facc632f,0xa0fb50607eb2193f,0xf88c30853f80ef6e,0xa7f03dba7fee315c,0xba1bf8794c27c230,0xfc4a57fe212bf03d,0xc630429fc0f6e9c,0xa0953f81ed2d51ff,0x893fbdba47fc394a,0xf23f5d74e518ce30,0xffe317272952253e,0x329868127f03dba3,0x3096f81edd17f0fe,0x4a9fc0f696b65fe7,0xfbdbab2ff394c238,0x6ac7cc518ce40853,0xfa8c319489fc0f95,0x8210a7f03ca8d558,0x7b7526fe729cac08,0xa3f94a61a4424fe0,0xf8caa2114f81edd2,0xfe82a94f82cdd129,0x4084a153e07b742a,0xd7fbdb90dbf2146,0xf03da54b2df98c33,0xb58eb7e72b4812a7,0xdf98d5a04214fe07,0x9023127f03ca82d6,0x28127f7b477b7e42,0x127f03da2c5bf295,0x13f81efc5bf19102,0x1127f798fab7e529,0xa9f7951ab7e7284a,0x1df084610])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x5 : K true T tab 5 D5 g6x5 = true := rfl
def g6x6 := groupsOf bank shared 3 (fields 4 6 33 [0x5463f0ee2ffbf235,0xc8e5f0113e0bff7d,0x63f00fe8bff7d52,0x35])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x6 : K true T tab 5 D5 g6x6 = true := rfl
def g6x7 := groupsOf bank shared 9 (fields 5 6 115 [0xc434fe77b6aff485,0x9fc0f6eab413e631,0x96a57c4fa4cf08c2,0x5d2c8110449fc0f6,0x1894fb7440be47cc,0xdedd558f90df7c43,0xa87d8f98a9227f01,0xfc65404614fe03bd,0xbf295044fe77bf16,0x5f7e21a9f0306dd5,0x848157e77b756fcc,0x1b0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x7 : K true T tab 5 D5 g6x7 = true := rfl
def g6x8 := groupsOf bank shared 4 (fields 5 5 52 [0x19fc0f6eab3f94a6,0x7f53dba87fa53206,0x749bb7e4323e838e,0xeab8f98c2253e07b,0x548833f814f6])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x8 : K true T tab 5 D5 g6x8 = true := rfl
def g6x9 := groupsOf bank shared 1 (fields 5 6 9 [0x65fef6aa16fc45])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x9 : K true T tab 5 D5 g6x9 = true := rfl
def g6x10 := groupsOf bank shared 2 (fields 5 5 26 [0x81dfe07b75e7fc85,0x33f81076eab8f9cd,0x57e75cc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x10 : K true T tab 5 D5 g6x10 = true := rfl
def g6x11 := groupsOf bank shared 5 (fields 6 4 67 [0x143c8f35adfc0145,0x3c329abfc21060c1,0xd6a97c42467c1c80,0x4748f082041cc03c,0x81c803cdbd48c61,0x400f35aa631853c2,0x1704407])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x11 : K true T tab 5 D5 g6x11 = true := rfl
def g6x12 := groupsOf bank shared 1 (fields 5 6 11 [0x89fc01db5b6fc85,0x4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x12 : K true T tab 5 D5 g6x12 = true := rfl
def g6x13 := groupsOf bank shared 15 (fields 5 6 204 [0x53f81edd3df688c6,0xf6c1f1be2214fc18,0x3755fc4530c29fc0,0x4f90e6b0c6bfc017,0x68c620aff7b7437c,0x7f03dba43ee79cce,0x527ef4983fb48222,0x8cb184214fe07b75,0x9fc0f696af7de737,0x102f91f19842490c,0xdf23e728c6bfdedd,0x334a108c4a7dedd0,0x829fc0f6eaa843e7,0x33dba4c9f1988810,0x5cdd129f98c453e0,0x7b7e82f46112ff00,0x4e5920435be07b66,0x21093fbdb055bf31,0xfe0571adb7e42846,0x27e44])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x13 : K true T tab 5 D5 g6x13 = true := rfl
def g6x14 := groupsOf bank shared 1 (fields 6 0 13 [0x307301c6a950f185,0x2308])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x14 : K true T tab 5 D5 g6x14 = true := rfl
def g6x15 := groupsOf bank shared 4 (fields 5 6 44 [0x4cbfc1cd15fd2465,0x53adf0077a4c9f19,0x9649fc0aa2356fc6,0x650abf00d8dd5bf3,0x5dc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x15 : K true T tab 5 D5 g6x15 = true := rfl
def g6x16 := groupsOf bank shared 2 (fields 6 4 23 [0x80c2c9c6a958d145,0x2c8f35a073f105ad,0x320])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x16 : K true T tab 5 D5 g6x16 = true := rfl
def g6x17 := groupsOf bank shared 3 (fields 5 6 35 [0xabf0734907e27c85,0x2a7c4f6eadf94a20,0x43dbab7e52fff204,0x41f87e31a9f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x17 : K true T tab 5 D5 g6x17 = true := rfl
def g6x18 := groupsOf bank shared 2 (fields 6 4 23 [0x20f401421aa63145,0x1c813cd6b7f1052c,0xb04])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x18 : K true T tab 5 D5 g6x18 = true := rfl
def g6x19 := groupsOf bank shared 5 (fields 5 7 62 [0x27f03dad6abf8886,0x23dba15f09f21842,0x6b48a7e6308257e0,0x7e422842094f81ed,0x7e72c4257e07ce8b,0xd81204afc0f4174b,0x2cf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x19 : K true T tab 5 D5 g6x19 = true := rfl
def g6x21 := groupsOf bank shared 9 (fields 4 6 125 [0x18fc00fdebccf255,0xfc00fd83e6f255c3,0xf582ffbf2467418,0xfd2ffbf265228fc0,0xd7d258bf15193c00,0xd8d8867f003f4bf4,0xc00fd2fe35f4510b,0xf546f4e7e18bf897,0xe7e99a448863f003,0xc45064f003d60bf4,0xfd2fd39f7553c94,0x35114193c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x21 : K true T tab 5 D5 g6x21 = true := rfl
def g6x22 := groupsOf bank shared 9 (fields 5 7 106 [0x93f824ad2bf8885,0x94fbdba51f294a1,0x696a93e9319ffc81,0xa08b03eb20884fef,0x37c85213fbdba33f,0xc6104bfc0f6e847c,0x2527f03da5aa527c,0xf6e8c9fe42c9f90,0xed8a56fce5104bfc,0x6fc84372a1216f81,0x4089fc0e769])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x22 : K true T tab 5 D5 g6x22 = true := rfl
def g6x23 := groupsOf bank shared 11 (fields 5 6 133 [0xa9f037437c6f8865,0x24ff446a8f94651,0x1a7f03db27cdd296,0x1edd106f89f298e2,0xdd558f98c118d7f8,0x7e5311040a7f015e,0x52a069fc077b744a,0x1569fc077b7d4fc6,0xac227f03db71dbf2,0x8429fda26eadf98,0x95f8dedd5bf29422,0x15edd5bf4164918,0x17204250a9f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x23 : K true T tab 5 D5 g6x23 = true := rfl
def g6x24 := groupsOf bank shared 4 (fields 4 6 48 [0x8fc00fd2fd34f536,0xf03f4bf453d6f464,0x3f4bf4e7d5858a5,0xacbff7d55dcc63fa,0xebd88e3f03c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x24 : K true T tab 5 D5 g6x24 = true := rfl
def g6x27 := groupsOf bank shared 4 (fields 5 6 52 [0x7e07b7457c2f88a6,0xf7b753fcc428c625,0xb7437f4d399a1127,0xdf98a369c21227f7,0x1cd2053f81e356a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x27 : K true T tab 5 D5 g6x27 = true := rfl
def g6x29 := groupsOf bank shared 15 (fields 5 6 213 [0xfe07b7437c6f8886,0x705baafe2298614,0xe9efac87360e14fe,0x449a211b06bfc0f6,0x346353e00b9baa7e,0xf6e88d7de9320f21,0xcc519ca408c4a7c0,0x110c29fc0f6e96fd,0xa9f03dbaac08f98d,0xf6ea5323e435cc31,0xa8df23e7340444fe,0xc541c240a7f03da5,0x21a9f03dba07e6fc,0xfe07b75d43e72ea8,0xdd558f9cc5110214,0xca53ae030a7f005c,0x607c2afc0f6c916f,0x4fe00b9a5adbf518,0x56fcc53614151063,0x1041469fc047b7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x29 : K true T tab 5 D5 g6x29 = true := rfl
def g6x30 := groupsOf bank shared 3 (fields 6 6 40 [0x5c45c8f36399d0c5,0x8107200f36333720,0x35a109fc71991c75,0xaff35008107808d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x30 : K true T tab 5 D5 g6x30 = true := rfl
def g6x31 := groupsOf bank shared 10 (fields 5 6 123 [0xa9fdedd41f58886,0x9fc1cd3df514651e,0xfe03bdba7bef3984,0x8fb1fa90b01b1414,0xf89f29b621aff3bc,0xca21055f81ed99ca,0xa61a7f3bdb07c8f8,0x4095f81fa6d58f98,0xc0f6d0d6fca583ef,0xf69a96fcc5c102af,0xeadf9caa0982afc0,0x198a1855f80c96])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x31 : K true T tab 5 D5 g6x31 = true := rfl
def D6 : BTree StP := (BN (BN (BN (BN (BN (BL g6x0) (BL g6x16)) (BN (BL g6x8) (BL g6x24))) (BN (BN (BL g6x4) (BL [])) (BN (BL g6x12) (BL [])))) (BN (BN (BN (BL g6x2) (BL g6x18)) (BN (BL g6x10) (BL []))) (BN (BN (BL g6x6) (BL g6x22)) (BN (BL g6x14) (BL g6x30))))) (BN (BN (BN (BN (BL g6x1) (BL g6x17)) (BN (BL g6x9) (BL []))) (BN (BN (BL g6x5) (BL g6x21)) (BN (BL g6x13) (BL g6x29)))) (BN (BN (BN (BL g6x3) (BL g6x19)) (BN (BL g6x11) (BL g6x27))) (BN (BN (BL g6x7) (BL g6x23)) (BN (BL g6x15) (BL g6x31))))))
theorem I6 : LevelNT true T 6 D6 := (LN (LN (LN (LN (LN (LL B good I5 h6x0) (LL B good I5 h6x16)) (LN (LL B good I5 h6x8) (LL B good I5 h6x24))) (LN (LN (LL B good I5 h6x4) levelEmpty) (LN (LL B good I5 h6x12) levelEmpty))) (LN (LN (LN (LL B good I5 h6x2) (LL B good I5 h6x18)) (LN (LL B good I5 h6x10) levelEmpty)) (LN (LN (LL B good I5 h6x6) (LL B good I5 h6x22)) (LN (LL B good I5 h6x14) (LL B good I5 h6x30))))) (LN (LN (LN (LN (LL B good I5 h6x1) (LL B good I5 h6x17)) (LN (LL B good I5 h6x9) levelEmpty)) (LN (LN (LL B good I5 h6x5) (LL B good I5 h6x21)) (LN (LL B good I5 h6x13) (LL B good I5 h6x29)))) (LN (LN (LN (LL B good I5 h6x3) (LL B good I5 h6x19)) (LN (LL B good I5 h6x11) (LL B good I5 h6x27))) (LN (LN (LL B good I5 h6x7) (LL B good I5 h6x23)) (LN (LL B good I5 h6x15) (LL B good I5 h6x31))))))
def g7x0 := groupsOf bank shared 4 (fields 4 6 50 [0x28fc00fd2ff8f565,0xc00fd2ff4f955352,0xf4bf9d3dd7ef2193,0xff7d15dc4864f003,0x28a3f0a03f4b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def g7x1 := groupsOf bank shared 14 (fields 5 6 170 [0xc49fc0f6eabf88c5,0xf81edd53f214a209,0x1edd41f68ca31155,0x7b74f7de32a95f8,0x81edd21fe9cb557e,0x5f13e629c412895f,0x214e71055f81edd1,0xa44afc0f6e86f91f,0xe153e07b75563e62,0xfc0f6e894fc8538c,0xe07b5adb7e52890a,0x7b4b5b7e629d0257,0x356fcc538ce24fe0,0xf94a73844afc0f2a,0x8a84855f802e6ead,0x51093f80ef6eadf9,0x6])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x1 : K true T tab 6 D6 g7x1 = true := rfl
def D7 : BTree StP := (BN (BL g7x0) (BL g7x1))
theorem I7 : LevelNT true T 7 D7 := (LN (LL B good I6 h7x0) (LL B good I6 h7x1))
def g8x0 := groupsOf bank shared 1 (fields 5 6 8 [0x7fe07b756fc44])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x0 : K true T tab 7 D7 g8x0 = true := rfl
def D8 : BTree StP := (BL g8x0)
theorem I8 : LevelNT true T 8 D8 := (LL B good I7 h8x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 9 := lowSearchT B I8 5 rfl
end S6
namespace S7
def T := (r4 49416)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 21930),6,[0,1,2]),((r4 39321),6,[0,2,3]),((r4 3855),5,[0,1,3]),((r4 65280),4,[0,1,2]),((r4 13260),4,[0,1,2]),((r4 42405),4,[0,1,3]),((r4 23130),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 43690),4,[1,2,3]),((r4 1290),3,[0,1]),((r4 780),3,[0,1]),((r4 42240),3,[0,1]),((r4 17544),3,[0,2]),((r4 18504),3,[0,3]),((r4 21760),3,[1,2]),((r4 34952),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[10,3,8,1,14,7,12,5]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[11,8,15,12,3,0,7,4]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[3,2,1,0,11,10,9,8]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[11,9,15,13,10,8,14,12]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[9,8,3,2,13,12,7,6]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[13,8,15,10,5,0,7,2]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[6,3,14,11,4,1,12,9]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[6,2,14,10,7,3,15,11]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[10,8,14,12,2,0,6,4]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[7,3,15,11,5,1,13,9]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[8,1,10,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,9,2,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,13,10,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,3,14,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,3,14,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,10,12,14]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[3,7,11,15]) (b:=true) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (makeCertTree certCut 5 (fields 15 25 19 [0x100080040006000b,0x2ffff060a1c0218,0xe0404082440185c4,0x105ffff2f4203fff,0x5c283fffe88060b8,0x987e044ffff000d8,0x6a18])) (makeCertTree certCut 5 (fields 15 36 18 [0xf000310080078003,0x620080082e080fff,0xfe081a101430f020,0x1fffe003274203ff,0xbfffc1818110fc38,0x830e860e06437100,0x20c4c408]))) (RN (makeCertTree certCut 5 (fields 15 25 18 [0x882010e080070002,0xfffe0f0e07fff800,0x3fffd1014370407,0xc081ffff0c0b2f44,0x40e100c10143018d,0x862bfffc208820e8,0x406])) (makeCertTree certCut 5 (fields 4 25 18 [0x82e3f20004273f7,0x431079780083cfc0,0x7e2042e5e0020f1f,0xf1f441078f80081c,0x9cff1882e5f8443,0x407af00203cfae11,0x1400]))))
def tab : Tabs := (73,38,C.map (mkCut true Z),(RN (makeCertTree certPair 5 (fields 11 0 19 [0x8730e70782041903,0x1e83b4768f90723e,0x460fd0622104283b,0x23d8])) (makeCertTree certPair 5 (fields 11 0 19 [0x8760ea1160c04488,0x6c3c0758e71ec0c,0x7108d11239c75030,0xa3c4]))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (makeCertTree r4 5 (fields 16 0 30 [0x808030000cc000c,0xf000e000c0c0c00,0xa2a25500330022aa,0xcc00c4c4c0c8aaaa,0xee00cfccce0accc0,0xf3f0f100f0faeeee,0xfef0fcf4fc00fa08,0xfff0ff0c])) (makeCertTree r4 5 (fields 16 0 29 [0xa0a050000fa00aa,0xf0c0e0e0cae0c04,0xaa088888454432fa,0xcc44c5c4c0ccafaa,0xeeaae0eecececccc,0xfa00f300f0fcf0f0,0xff00fcfcfcf0fafa,0xffcc])))
def shared : List Nat := (List.range 38).map Nat.succ
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 7 (fields 5 5 46 [0x320488f9182f8024,0xe8f9fe750868ff28,0x534680877dd4023f,0x7c337087623dc023,0x2ff4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 6 (fields 4 6 54 [0xa15cb7c3a05fc135,0xfd99ea2567c8f9a4,0x63c19308fa3523da,0x2f34afcee249f15a,0x24f73c39c5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def g4x1 := groupsOf bank shared 1 (fields 4 6 8 [0x23fca9ea15])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x1 : K true T tab 3 D3 g4x1 = true := rfl
def g4x2 := groupsOf bank shared 4 (fields 4 6 39 [0x895ff0607c8fa025,0x8f6a4a4456be6920,0x1607c8fa455c3c5,0x3e98f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x2 : K true T tab 3 D3 g4x2 = true := rfl
def g4x3 := groupsOf bank shared 3 (fields 4 6 23 [0xada158ffa240f915,0x3a276c173fe8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x3 : K true T tab 3 D3 g4x3 = true := rfl
def g4x4 := groupsOf bank shared 2 (fields 5 4 21 [0x20a098f9a1712085,0x40c7c069d144])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x4 : K true T tab 3 D3 g4x4 = true := rfl
def g4x5 := groupsOf bank shared 14 (fields 4 6 119 [0x891fc8152248f105,0x74563c3b8c5f4254,0x350be298f1fc4f61,0xf7745963c07f6d77,0xcc152fe58f013cc4,0x5abfa397856dfe89,0xfe6b8963f9d9ae1,0xf05ee360fc15a4f4,0x35e44927c17874c9,0x5d3c3445d2f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x5 : K true T tab 3 D3 g4x5 = true := rfl
def g4x6 := groupsOf bank shared 7 (fields 4 7 57 [0x28554d790f644a25,0xf36a4a1533e37ce9,0x42a6bc57b5250a9b,0x84fca4a1533f9349,0x85e3b1227c54cf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x6 : K true T tab 3 D3 g4x6 = true := rfl
def g4x7 := groupsOf bank shared 10 (fields 5 7 89 [0x4511f01109c0045,0x39c841ff05a6719,0x28ee508a3088f807,0x92497284505f21f7,0x8bfd92a0b445794f,0xaf8ef8ca9538457,0x12c207c0e442232,0x1a13809527dc838b,0x77eb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x7 : K true T tab 3 D3 g4x7 = true := rfl
def D4 : BTree StP := (BN (BN (BN (BL g4x0) (BL g4x4)) (BN (BL g4x2) (BL g4x6))) (BN (BN (BL g4x1) (BL g4x5)) (BN (BL g4x3) (BL g4x7))))
theorem I4 : LevelNT true T 4 D4 := (LN (LN (LN (LL B good I3 h4x0) (LL B good I3 h4x4)) (LN (LL B good I3 h4x2) (LL B good I3 h4x6))) (LN (LN (LL B good I3 h4x1) (LL B good I3 h4x5)) (LN (LL B good I3 h4x3) (LL B good I3 h4x7))))
def g5x0 := groupsOf bank shared 3 (fields 4 5 30 [0x9a97db9fd00fb735,0xd7ee6a98f0e8347b,0x717fbf85])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 3 (fields 4 5 31 [0xee6abaf0e89ea036,0xa89f35727f3f9897,0x23c7bfd0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def g5x2 := groupsOf bank shared 2 (fields 5 4 19 [0x114210d7ec94bc84,0x1a3f140cd8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x2 : K true T tab 4 D4 g5x2 = true := rfl
def g5x3 := groupsOf bank shared 4 (fields 4 5 50 [0xd50db7dfe89e4636,0x9591148875e1d06d,0x4f9ad39e3c07a27a,0x15ed8fe818])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x3 : K true T tab 4 D4 g5x3 = true := rfl
def g5x4 := groupsOf bank shared 4 (fields 4 5 42 [0x1a27c79fd0a6f735,0xb27c9533e0c1f47d,0xe185129f758c7965,0x1108cb5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x4 : K true T tab 4 D4 g5x4 = true := rfl
def g5x5 := groupsOf bank shared 23 (fields 4 6 274 [0x550fcbc385d1f145,0x35e07e0f68847c4d,0xaa4364173da210f2,0xfa26a54d91bf0e89,0x3d81f2fdc908f973,0x4e98f0e89a685617,0x84449ffe8907e196,0x462163c29227a918,0x6b8d8c5bf0e8964e,0xe863ae469367fa20,0xbc3a0daba18458f0,0xe539ae569153116,0x7c385e6b95b5c98f,0xf63fa0f81f559326,0xc3a18c9f75a07c50,0xfa0d89f556be2387,0xc3a09c9f556e556b,0x7c38d649f5596167,0x6bc346249f759326,0x898cff55710be87f,0xcff35b70bcbf63f,0x563c1a2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x5 : K true T tab 4 D4 g5x5 = true := rfl
def g5x6 := groupsOf bank shared 4 (fields 4 6 54 [0xf1167c07f9a4a65,0xd01f6fc3a26f5d4b,0xf0958927dd41f40b,0x4a8927d9514c89b,0x3e4658f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x6 : K true T tab 4 D4 g5x6 = true := rfl
def g5x7 := groupsOf bank shared 15 (fields 4 6 177 [0x1a5859f0e89e9156,0xc285236bc3a27a09,0x52f37c8c45af089a,0x34e13ddf6883fccd,0x8a158d9f01fc4f77,0xf68a8547963c3a27,0x637ccf32216bc382,0xba956d19fe892ca3,0xdab9568f7163c3ad,0x9903d16ef5163c20,0xa48927dd4445afe8,0x249f35437e4462f0,0x98927cd4df27be1a,0xcf62684bcd4e18f5,0xcfc5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x7 : K true T tab 4 D4 g5x7 = true := rfl
def D5 : BTree StP := (BN (BN (BN (BL g5x0) (BL g5x4)) (BN (BL g5x2) (BL g5x6))) (BN (BN (BL g5x1) (BL g5x5)) (BN (BL g5x3) (BL g5x7))))
theorem I5 : LevelNT true T 5 D5 := (LN (LN (LN (LL B good I4 h5x0) (LL B good I4 h5x4)) (LN (LL B good I4 h5x2) (LL B good I4 h5x6))) (LN (LN (LL B good I4 h5x1) (LL B good I4 h5x5)) (LN (LL B good I4 h5x3) (LL B good I4 h5x7))))
def g6x0 := groupsOf bank shared 4 (fields 4 5 43 [0xd0a173e1d122f755,0x129f453cf8742fdc,0x1f44a7d15873e059,0x32cf8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 12 (fields 4 5 142 [0x15e5b5e1d128f155,0xea6533df87449fc9,0x135cca72c39f0e89,0x44b0fd95e4cb3e1d,0xd1285f255412df87,0x52f7f4499bc94bdf,0x4cc9471e1d06c9f7,0x55893df870bca7d5,0x7e154973e0d1129f,0x34361111cf81744a,0x133e0d112f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def D6 : BTree StP := (BN (BL g6x0) (BL g6x1))
theorem I6 : LevelNT true T 6 D6 := (LN (LL B good I5 h6x0) (LL B good I5 h6x1))
def g7x0 := groupsOf bank shared 1 (fields 4 5 10 [0xeb3e1d129f44])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S7
namespace S8
def T := (r4 42108)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 52428),6,[0,2,3]),((r4 39321),6,[0,2,3]),((r4 255),4,[0,1,2]),((r4 65280),4,[0,1,2]),((r4 21930),4,[0,1,2]),((r4 61680),4,[0,1,3]),((r4 43690),4,[1,2,3]),((r4 12480),3,[0,1]),((r4 165),3,[0,1]),((r4 1440),3,[0,1]),((r4 17425),3,[1,2]),((r4 170),3,[1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[15,14,11,10,7,6,3,2]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[7,4,3,0,15,12,11,8]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[4,6,0,2,5,7,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[9,8,13,12,11,10,15,14]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[14,12,10,8,7,5,3,1]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,5,12,13,6,7,14,15]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,1,11,9,7,5,15,13]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[12,13,6,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,5,2,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,5,10,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,10,4,14]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,5,7]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (makeCertTree certCut 5 (fields 4 25 20 [0x80e7e002071fa825,0x12178fe3901c7c00,0x440e3e8004371fc,0xfcc1078f80101c7e,0xc7f1085e3f8a40f1,0x1f1f0010f8fc090d,0x82efe38e4])) (makeCertTree certCut 5 (fields 15 25 19 [0xe002c0030003,0xff83010a00004a10,0x7fff800040e100ff,0x6468407fffe56820,0xffff43010c02080,0xe0e2004200c2e1c,0x1])))
def tab : Tabs := (39,29,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 29 [0xc540a009811c3385,0x1f23706b83b07c2a,0x1605e05c1ac10027,0xa23402c0410820dc,0x58f81b8280500610])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 30 [0xa0a00fa00f000aa,0x44cc40c00f000ccc,0x5550550050f05050,0xaa0aaa00a0f0a0a0,0xccccb030aaaaaaa0,0xf5a0f0f0f0a0f000,0xffa0ff00fafafa00,0xfff0ffaa]))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 6 (fields 3 4 105 [0x2e1ca671269fc57c,0x243924ba9394f53d,0x9a49329f393dde51,0x124987e875f210e9,0x93213e1cfd2f3bad,0x965875e5e9f4ca64,0x3f26a28])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 9 (fields 3 5 189 [0x2494692434cdcb3d,0x3c5cfe979fa24dc9,0xf5b49afa28a24c68,0x24c92492230743e9,0x88ea2f4fa0e0ecbe,0x1723e5e510724924,0xb7b24964c6a1b93d,0x4924931a48e8f71c,0xd14f27aceeb2f0f6,0x3cde1b95f3112498,0xd372be4b24924c6d,0x8fea2512cc292b97,0x10e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 7 (fields 3 5 143 [0x4c9449223549cabe,0x925a4745f09260fb,0x94de1bc87383d16a,0x8f23c3e3c9289249,0x4af4a449244a3e0e,0x4a24c61e4e5f31ca,0x1aa5e9fa9c8787c6,0xc3e47c1c92892593,0x5d126124a695cbe4,0xee9])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def D5 : BTree StP := (BN (BL g5x0) (BL g5x1))
theorem I5 : LevelNT true T 5 D5 := (LN (LL B good I4 h5x0) (LL B good I4 h5x1))
def g6x0 := groupsOf bank shared 4 (fields 3 5 98 [0x249251244693ca7d,0x498d1fb67a4f09fd,0x774c924e43c92492,0x6492492446a97abd,0x438d2bafd4611f0f,0x8f445d0392492512])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 8 (fields 3 5 187 [0x84924924c695c23d,0x4931a2fa8f47e279,0x87a3dbfa7f112492,0xca783a2892498d0b,0x92488d038fa7d91e,0x67ecf6fca4f4c924,0x8946ea324924911a,0x924888a574fa0e2e,0x5d5eb0fa2e4e4924,0x8f8b925124920b69,0x9249214695d7ee24,0x1fd13785124])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def D6 : BTree StP := (BN (BL g6x0) (BL g6x1))
theorem I6 : LevelNT true T 6 D6 := (LN (LL B good I5 h6x0) (LL B good I5 h6x1))
def g7x0 := groupsOf bank shared 1 (fields 2 6 18 [0x5555501c0e3b2707,0x93])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S8
namespace S9
def T := (r3 142)
def R : List Nat := [0,1,2]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  intro s h; cases h
def C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def tab : Tabs := (0,6,C.map (mkCut true Z),(RN (RN (RN (RL (1,0)) (RL (7,5))) (RL (2,0))) (RN (RN (RL (1,5)) (RL (7,6))) (RL (2,6)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r3 170)) (RL (r3 240))) (RL (r3 204)))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 1 (fields 2 2 11 [0x15554f3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 4 := lowSearchT B I3 63 rfl
end S9
namespace S10
def T := (r4 46040)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 61680),5,[0,1,3]),((r4 52275),4,[0,1,2]),((r4 4080),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 39321),4,[0,2,3]),((r4 26214),4,[0,2,3]),((r4 43690),4,[1,2,3]),((r4 1290),3,[0,1]),((r4 20640),3,[0,1]),((r4 49200),3,[0,1]),((r4 60),3,[0,1]),((r4 1632),3,[0,2]),((r4 2313),3,[0,3]),((r4 24672),3,[0,3]),((r4 16962),3,[0,3]),((r4 2720),3,[1,2]),((r4 16705),3,[1,3]),((r4 2570),3,[1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[5,4,7,6,13,12,15,14]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[5,4,15,14,1,0,11,10]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[6,4,10,8,7,5,11,9]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,2,8,10,1,3,9,11]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[2,3,6,7,10,11,14,15]) (b:=false) S9.B S9.L rfl,
    mkSliceTab (rs:=[3,0,11,8,7,4,15,12]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[1,2,9,10,5,6,13,14]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[13,15,5,7,9,11,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,1,10,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[12,5,14,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,5,14,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,5,2,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,9,6,5]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,8,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,5,14,13]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,1,14,9]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[9,11,5,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,6,8,14]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (makeCertTree certCut 5 (fields 4 25 25 [0x85e3f476000002f4,0x21b8fb00109c7c00,0x81e3f8643f1f500,0x20ba780081c7c0,0x7f2c40e3e004278f,0x1fc0021f97e4103c,0x3c7e1884e3e00407,0x43f1f8420b8fe488,0x40f1f84])) (makeCertTree certCut 5 (fields 5 25 25 [0x20b0fe4d00507,0x20041e1f8008193f,0xf1481c3f0021f0fd,0xff2840c3f0010f27,0x7080043c3fcc1070,0xf001070ff1c80c3f,0x5fc321b0fc0042c3,0x3c0084c])))
def tab : Tabs := (50,50,C.map (mkCut true Z),(RN (makeCertTree certPair 5 (fields 11 0 25 [0x8370fb06a1081804,0x962044a8db13c30,0x1904e1141a87a891,0x6a200608700ca314,0x8ce0])) (makeCertTree certPair 5 (fields 11 0 25 [0x43f06106022c7d08,0x1340c44003211c11,0x3d0911a41d47a860,0xdc36c370700f432c,0xd10]))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (makeCertTree r4 5 (fields 16 0 22 [0x33aa303000f00088,0x80aa5f4c50dc44cc,0xaaeeaa22a0ec88aa,0xcf00cc88c0f0bb00,0xff22f050eeaadd00,0xffaaff50])) (makeCertTree r4 5 (fields 16 0 22 [0x40cc3300222200cc,0x8800770055cc4c4c,0xaf8caaaaa0fa8c8c,0xd0d0cccccc0cbbaa,0xff44f0faeeeeee00,0xffccff8c]))) (RN (makeCertTree r4 5 (fields 16 0 22 [0x3f0030f00ccc00aa,0x80cc7350550044ee,0xaf00aa88a0f088cc,0xd050ccaacc00bb88,0xff30f0f0eecceca0,0xffc0ff88])) (makeCertTree r4 5 (fields 16 0 21 [0x4444332222aa00ee,0x888877225f005050,0xb3a0aaccaa00a0a0,0xdc50cceecc44c0c0,0xff4cff00f000ee22,0xffa0]))))
def shared : List Nat := (List.range 50).map Nat.succ
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 8 (fields 5 4 48 [0xd1be1013955f8404,0xfeaa01075faa8048,0xc1f01030afc40455,0x1f01073b07c04722,0x3d2c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 2 (fields 3 7 16 [0xe2d0e11ff07707d5,0x8476379c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def g4x2 := groupsOf bank shared 2 (fields 6 0 17 [0x117300808f6df085,0x3b1823d78c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x2 : K true T tab 3 D3 g4x2 = true := rfl
def g4x3 := groupsOf bank shared 3 (fields 5 6 22 [0x11c84ab101fc4805,0x209f02fe02d1f13e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x3 : K true T tab 3 D3 g4x3 = true := rfl
def g4x4 := groupsOf bank shared 1 (fields 3 6 8 [0xcfa2393f3bcd])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x4 : K true T tab 3 D3 g4x4 = true := rfl
def g4x5 := groupsOf bank shared 26 (fields 5 6 195 [0xf0084a2797f78405,0x8054b78222804f2b,0x57f89f907e10966f,0x7096ff89e67d0709,0xa27c38e01402a5b0,0x9f0d400513e59780,0xe84b15fe27fb8220,0x16b03e12e5f13e0d,0x54516b03e02b3f15,0x889f80a22bec07c0,0x9f8a8b095f094545,0x2fe1289ef097f015,0xcab2fe02b3f1446b,0xf80a879565fc052b,0xd14597f0904672cb,0xf015629b0bf80ae7,0x3c2f2fe1289e3697,0xbf389f02fe12cdf1,0x5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x5 : K true T tab 3 D3 g4x5 = true := rfl
def g4x6 := groupsOf bank shared 10 (fields 4 7 81 [0xaffc040f9cfe125,0x33c87921f01f33e4,0x807da9bf2581e07c,0x150e35b37e2b523c,0xf8f4df9281f2d9bf,0x40f9e9bf050feffc,0x8aadf3d103e6fc54,0x38f101e207cdf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x6 : K true T tab 3 D3 g4x6 = true := rfl
def g4x7 := groupsOf bank shared 17 (fields 6 5 131 [0x1084a763e3581084,0x106020054b63e064,0x53cd0e808014f4,0xb2c568114f286a02,0xbf2425167c117850,0x822f04847a540228,0x6095002e64847a34,0x9f821285d408a11e,0x8117818250ba8116,0x48da8117808b50ba,0x818244ea811782c2,0x2a0452c244ea8017,0xe0608f4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x7 : K true T tab 3 D3 g4x7 = true := rfl
def g4x8 := groupsOf bank shared 3 (fields 6 5 24 [0x17600a3d080a085,0x8f42a0450881d0a8,0x11fc32])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x8 : K true T tab 3 D3 g4x8 = true := rfl
def g4x9 := groupsOf bank shared 3 (fields 5 6 22 [0x10104a2793f88405,0x13e12c00bdfc407f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x9 : K true T tab 3 D3 g4x9 = true := rfl
def g4x10 := groupsOf bank shared 1 (fields 6 0 9 [0x13f0b0ce42a085])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x10 : K true T tab 3 D3 g4x10 = true := rfl
def g4x11 := groupsOf bank shared 3 (fields 5 5 25 [0x30979f00a9664c45,0xb05fc25dfc4f197f,0x35f128])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x11 : K true T tab 3 D3 g4x11 = true := rfl
def g4x13 := groupsOf bank shared 11 (fields 5 6 90 [0x4b17c022ff548445,0x27c40281af1bf408,0x5af89f0f30658c0a,0x573e613c8fcc2538,0x296015bf89f0b502,0x6c456be13b80a27c,0xeb03e12c54f89fb2,0x289fb03e22a9f160,0x97e0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x13 : K true T tab 3 D3 g4x13 = true := rfl
def g4x14 := groupsOf bank shared 3 (fields 6 0 28 [0x4176001425501085,0x453cad800ce42028,0xec251211f0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x14 : K true T tab 3 D3 g4x14 = true := rfl
def g4x15 := groupsOf bank shared 6 (fields 5 6 49 [0x6c357e08d45f8484,0xa0173f9df027e209,0x88bfd541288bfb12,0xa05c6051be12cdf4,0xef2acbf84])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x15 : K true T tab 3 D3 g4x15 = true := rfl
def D4 : BTree StP := (BN (BN (BN (BN (BL g4x0) (BL g4x8)) (BN (BL g4x4) (BL []))) (BN (BN (BL g4x2) (BL g4x10)) (BN (BL g4x6) (BL g4x14)))) (BN (BN (BN (BL []) (BL g4x9)) (BN (BL g4x5) (BL g4x13))) (BN (BN (BL g4x3) (BL g4x11)) (BN (BL g4x7) (BL g4x15)))))
theorem I4 : LevelNT true T 4 D4 := (LN (LN (LN (LN (LL B good I3 h4x0) (LL B good I3 h4x8)) (LN (LL B good I3 h4x4) levelEmpty)) (LN (LN (LL B good I3 h4x2) (LL B good I3 h4x10)) (LN (LL B good I3 h4x6) (LL B good I3 h4x14)))) (LN (LN (LN levelEmpty (LL B good I3 h4x9)) (LN (LL B good I3 h4x5) (LL B good I3 h4x13))) (LN (LN (LL B good I3 h4x3) (LL B good I3 h4x11)) (LN (LL B good I3 h4x7) (LL B good I3 h4x15)))))
def g5x0 := groupsOf bank shared 2 (fields 5 5 25 [0x6a7c027c0e2f8886,0x17f89f00fcc42984,0xb585])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 2 (fields 5 5 27 [0x1086ff009f0c4905,0xdf509f05fca59946,0xa1086])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def g5x2 := groupsOf bank shared 2 (fields 3 6 23 [0x58fc5671bc27c7e4,0xe976700f44727c7f,0xb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x2 : K true T tab 4 D4 g5x2 = true := rfl
def g5x3 := groupsOf bank shared 4 (fields 3 6 48 [0x13974470385e1e9e,0x67088e4f4385c3fb,0xe111c9e0f6fdaca3,0x1e111e0be3f2a46d,0x3b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x3 : K true T tab 4 D4 g5x3 = true := rfl
def g5x5 := groupsOf bank shared 43 (fields 3 6 510 [0x6265dc22393e3e2d,0x3b26ce111c9f0f27,0xa8dbc223c9c7e751,0x9b3844753afc81ee,0x7844733bfcca3724,0xe111e89e2e762fab,0x11d8de2e6603a46c,0x10fc93e2e5e26ce1,0xb3844727c5cea6de,0x11c9ea71ba781f49,0x393c4eb7530df1e1,0xe4f6f74705e5bc22,0xde111c9e9fe9e088,0x73bba238fd43d2d2,0x87a76ce88f44f0f4,0x93e1e96b6708de27,0x393e1eb57bedd21b,0x1c9f0772c559b7a2,0x8e4f7bdb52f4d9d1,0x8de2777e7692b2e8,0x1e89dce07d8bf670,0xf7381f503966ce11,0xc8f339d1377088e4,0xef0fe59c223d13a9,0xf5d9c22393da1c9,0x4936f088e4f4f93c,0x377088e4f17afe5a,0xd9c223d1389d8f71,0xc23789c4ec7943ec,0xe111c9e2763eb0d9,0x8e4f0fb3ed37a26c,0x474fb3ec2792ace8,0x2785dafa93c95674,0x93dc1d6d13b78447,0x88e4f70796fe1413,0x44727a8781ea3670,0x9e62f6a7c6e5ab38,0xe3f307c0eace111c,0x9e3faa5670a87e89,0xc7f503b26ce111e8,0xe3fae2cdbc223b1b,0xb06e074ade111d0f,0xca6f4ade115c7f1f,0x1df4d9d01c1e4f8f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x5 : K true T tab 4 D4 g5x5 = true := rfl
def g5x6 := groupsOf bank shared 5 (fields 3 6 56 [0x83eddc31f93e2e65,0x909eee093c9f1732,0xf9b6744727bfd2b,0xf088f44e0773dc5f,0x3be18fc9f1f51956])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x6 : K true T tab 4 D4 g5x6 = true := rfl
def g5x7 := groupsOf bank shared 13 (fields 3 6 160 [0x1f75dc223c1cbe75,0x6702744727c5cdd4,0xba2393e1ea60793,0x11e89d0e67da1b38,0x393c4ec7b9946ce1,0x23a9d8faa26ce322,0xf707387e49b380ba,0x47a278fcc04e88e4,0x3789e3f6a3670174,0x93e3e739ccb3813a,0x4727c7f5f389d21b,0xe4f8feac6f159c14,0x9f1f03d491b38688,0x10e593671911c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x7 : K true T tab 4 D4 g5x7 = true := rfl
def g5x8 := groupsOf bank shared 4 (fields 5 6 45 [0x995fc4f2ac7f9046,0x6bc1f13cab0be911,0xc2257e013e07ca8a,0xa7c0b13e0713e430,0x202])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x8 : K true T tab 4 D4 g5x8 = true := rfl
def g5x9 := groupsOf bank shared 1 (fields 5 5 13 [0x60d3e0589f0bcca6,0x4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x9 : K true T tab 4 D4 g5x9 = true := rfl
def g5x10 := groupsOf bank shared 1 (fields 3 6 12 [0x6b3813a2393dff26,0x2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x10 : K true T tab 4 D4 g5x10 = true := rfl
def g5x11 := groupsOf bank shared 2 (fields 5 5 23 [0x10ebe013e1788886,0x14857e013f6c990a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x11 : K true T tab 4 D4 g5x11 = true := rfl
def g5x13 := groupsOf bank shared 17 (fields 3 6 204 [0xce111c9ecf0b907e,0x3bdcde650f83ca26,0x3cee674b09cdfc22,0x7139dc3f2f9c2239,0xc76389e40bdb384c,0x3d6e3703d5ba3674,0xa1c0f5244ddc2239,0x86e89567088e4f33,0xeace111c9e27a9fb,0x11c9e4f4f83e8dc2,0xebde40793d226ce1,0xe3771fb53b782b93,0x87f47ed2bb367088,0xba27c7ed35dbc223,0xbe27c7e5849b3a1,0x8e4f8f81e93cab3a,0x4f8fbc07259b38a8,0x7d7d4367082e88e,0x4f67447])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x13 : K true T tab 4 D4 g5x13 = true := rfl
def g5x14 := groupsOf bank shared 3 (fields 3 6 37 [0x7b1dbc223a1dbe75,0x39b3844743c63ea3,0xe911c9f1f940e170,0x626c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x14 : K true T tab 4 D4 g5x14 = true := rfl
def g5x15 := groupsOf bank shared 3 (fields 5 5 36 [0x1a7c0913e01fa8c6,0xe0589f0ad4668884,0x454fc4ca5fca4363,0x208])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x15 : K true T tab 4 D4 g5x15 = true := rfl
def D5 : BTree StP := (BN (BN (BN (BN (BL g5x0) (BL g5x8)) (BN (BL []) (BL []))) (BN (BN (BL g5x2) (BL g5x10)) (BN (BL g5x6) (BL g5x14)))) (BN (BN (BN (BL g5x1) (BL g5x9)) (BN (BL g5x5) (BL g5x13))) (BN (BN (BL g5x3) (BL g5x11)) (BN (BL g5x7) (BL g5x15)))))
theorem I5 : LevelNT true T 5 D5 := (LN (LN (LN (LN (LL B good I4 h5x0) (LL B good I4 h5x8)) (LN levelEmpty levelEmpty)) (LN (LN (LL B good I4 h5x2) (LL B good I4 h5x10)) (LN (LL B good I4 h5x6) (LL B good I4 h5x14)))) (LN (LN (LN (LL B good I4 h5x1) (LL B good I4 h5x9)) (LN (LL B good I4 h5x5) (LL B good I4 h5x13))) (LN (LN (LL B good I4 h5x3) (LL B good I4 h5x11)) (LN (LL B good I4 h5x7) (LL B good I4 h5x15)))))
def g6x0 := groupsOf bank shared 3 (fields 3 6 36 [0xc03d9c22393dff25,0x27b3844727b7c1ee,0xb384472781dce0fa,0x11649])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 15 (fields 3 6 193 [0xa9559c22393e2e75,0x49a6ce111c9f0f5a,0x84d9c22393ddf81f,0x11c9ecf0f83eb7d1,0xd4e47d49e4966ce1,0x33da8f74d9c22393,0xef69a6ce111c9e87,0x3eb1cb38447279dc,0x4fcaace111c9e276,0x9367088e4f70707d,0x111c0e178fdacf44,0xe111e89e3fac72ce,0x7098bc9f1f77266c,0x67090dc9f1fb44f6,0x9c05d11c9f1fd639,0x4e88e4f8fda4f68d,0x4a6ce0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def D6 : BTree StP := (BN (BL g6x0) (BL g6x1))
theorem I6 : LevelNT true T 6 D6 := (LN (LL B good I5 h6x0) (LL B good I5 h6x1))
def g7x0 := groupsOf bank shared 1 (fields 2 6 8 [0x37c8ccde7e07])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S10
namespace S11
def T := (r4 54168)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 43605),6,[0,1,2]),((r4 23130),6,[0,1,3]),((r4 255),4,[0,1,2]),((r4 65280),4,[0,1,2]),((r4 13260),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 61680),4,[0,1,3]),((r4 15420),4,[0,1,3]),((r4 39321),4,[0,2,3]),((r4 26214),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 43690),4,[1,2,3]),((r4 1290),3,[0,1]),((r4 240),3,[0,1]),((r4 42240),3,[0,1]),((r4 8721),3,[0,2]),((r4 26112),3,[0,2]),((r4 18504),3,[0,3]),((r4 2313),3,[0,3]),((r4 43520),3,[1,2]),((r4 2570),3,[1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[13,4,15,6,9,0,11,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[3,6,1,4,11,14,9,12]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[1,0,3,2,5,4,7,6]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[14,12,10,8,15,13,11,9]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,9,2,3,12,13,6,7]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,2,8,10,1,3,9,11]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[15,14,13,12,7,6,5,4]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[10,11,12,13,2,3,4,5]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,0,11,8,7,4,15,12]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[10,9,14,13,2,1,6,5]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[4,6,0,2,12,14,8,10]) (b:=true) S9.B S9.L rfl,
    mkSliceTab (rs:=[9,13,1,5,11,15,3,7]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[8,1,10,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,5,6,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,13,10,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,9,4,13]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,9,14,13]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,3,14,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,8,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[9,11,13,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (makeCertTree certCut 5 (fields 5 15 19 [0xf41c3f2480f18a6d,0xe1fa061fb16840c5,0x66fc3e3fa162fa1,0x2169fa])) (makeCertTree certCut 5 (fields 5 15 19 [0xf42c3f386113168a,0xb0fdd0fb3e985c7,0xd0b27d0f17e0317e,0x20357e1b3f])))
def tab : Tabs := (38,39,C.map (mkCut true Z),(RN (makeCertTree certPair 5 (fields 11 0 20 [0x8768961c022c1903,0x18a0d4380360e226,0x250cd0e41d448870,0xd1ca308])) (makeCertTree certPair 5 (fields 11 0 19 [0x4268c60942041804,0x7426c4a8fd1f63d,0x430311161c87108a,0x3b4]))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (makeCertTree r4 5 (fields 16 0 22 [0x22220ccc0a0a00cc,0x5050333033002f22,0xc0c0aa00a0aa8c8c,0xdcdccf00ccc0cc00,0xff00fcccf0f0f000,0xfff0ffaa])) (makeCertTree r4 5 (fields 16 0 21 [0x22aa0f000c0c00f0,0x8888444433223030,0xc0ccaaaaa8a88f88,0xeeeecfcccccccc88,0xff30fcfcf0fcf030,0xffcc])))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 3 (fields 3 5 52 [0x517d8928e2f9413d,0x984c07c6e1e3f5df,0x2603e8ae3f75e164,0x2bc3d4259])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 4 (fields 3 5 85 [0x4924880f8bc5c1fe,0xf0b979fd343d3e1a,0xcde91e724944a301,0xa2d14492c1f6473f,0x683e773f8cf01c5e,0xd2be2f8c2494])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 14 (fields 3 5 305 [0x925924927c5f9a3d,0xf95e1fdc43d1c9d,0x57f48cd7d2612498,0xf56494492203e473,0x3ec3f57f37b281c9,0x461f91f649449220,0x492603b68f8ff3fb,0xde0e5f31c5e128a2,0x47c69d124948980e,0x48924924980fb51f,0x980f87c9cfed3adf,0xf97cca17eba24968,0x377e5124a26038ba,0x5224929c07a5dcff,0x789dd3e83838f96,0x96c3cdc1d128a44c,0x2c924c0751dcde87,0x4cab3ba7d3f78e49,0x37ace9b47da32492,0xee9d944a25191e77,0x9])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def g5x2 := groupsOf bank shared 1 (fields 3 4 17 [0xf6325126071f9d3c,0x1e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x2 : K true T tab 4 D4 g5x2 = true := rfl
def g5x3 := groupsOf bank shared 12 (fields 3 5 259 [0xd24924807c9f433d,0x847a3e8fd92ae2f4,0xfd44a249441f138f,0x4980f91db47d487b,0x959ec3cbf8894514,0xe0ec96892413e2f,0x3bbe57a1e613a2ae,0x4ae2e8924a2512a0,0x9301cbc9fabd3757,0xe9bb39ace8a48928,0x1e228924c07d53cf,0x44c0735dcbe974bf,0x9c73b97cb4e9124b,0x76773f86dd424924,0xb97d34dbd2592493,0x869d24d1249481f3,0x387a25c2587e7727,0x29f8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x3 : K true T tab 4 D4 g5x3 = true := rfl
def D5 : BTree StP := (BN (BN (BL g5x0) (BL g5x2)) (BN (BL g5x1) (BL g5x3)))
theorem I5 : LevelNT true T 5 D5 := (LN (LN (LL B good I4 h5x0) (LL B good I4 h5x2)) (LN (LL B good I4 h5x1) (LL B good I4 h5x3)))
def g6x0 := groupsOf bank shared 4 (fields 3 4 93 [0x9249249303ecea3d,0x440f9797af5a77f0,0xcf5b71d3b2892492,0xea65144924161f77,0x491207dddfd53239,0x23f9c924a2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 10 (fields 3 5 242 [0x964924880f9dc2bd,0x80f93eabd6d3fa68,0xad9257cdc9251248,0x9449489101f23e6f,0xc4e3eaf4b4d18f48,0xbf83924924924407,0x12603e0f3757a0e4,0xdbe8b92ee5524929,0x7a48924924407d91,0x1f16f3fa5165338,0x67a93e0792494893,0xe89289249101db77,0x4c733babd8b122eb,0xfd0f259d18ca2522,0x3fc49251244573b9,0x31f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def g6x2 := groupsOf bank shared 1 (fields 3 4 24 [0x9249249303ede6bd,0x3ad74e4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x2 : K true T tab 5 D5 g6x2 = true := rfl
def g6x3 := groupsOf bank shared 5 (fields 3 4 120 [0x9251249103ebeebd,0x3e0efe3da8c72f4,0xcf5b78e992492491,0xa12492492440f4f7,0x90a07dde3d0e9bcf,0x77cf5e74e8928924,0xf1e125124924381f,0xb1a2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x3 : K true T tab 5 D5 g6x3 = true := rfl
def D6 : BTree StP := (BN (BN (BL g6x0) (BL g6x2)) (BN (BL g6x1) (BL g6x3)))
theorem I6 : LevelNT true T 6 D6 := (LN (LN (LL B good I5 h6x0) (LL B good I5 h6x2)) (LN (LL B good I5 h6x1) (LL B good I5 h6x3)))
def g7x0 := groupsOf bank shared 1 (fields 3 6 20 [0x9249248807c771fc,0x70724])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S11
namespace S12
def T := (r4 19128)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 23130),6,[0,1,3]),((r4 50115),6,[0,1,3]),((r4 26214),6,[0,2,3]),((r4 65280),4,[0,1,2]),((r4 21930),4,[0,1,2]),((r4 61455),4,[0,1,2]),((r4 61680),4,[0,1,3]),((r4 13107),4,[0,2,3]),((r4 52428),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 43690),4,[1,2,3]),((r4 90),3,[0,1]),((r4 8721),3,[0,2]),((r4 52224),3,[0,2]),((r4 49344),3,[0,3]),((r4 34850),3,[1,2]),((r4 20560),3,[1,3]),((r4 8738),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[4,1,6,3,12,9,14,11]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[15,14,9,8,7,6,1,0]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[13,14,9,10,5,6,1,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[13,12,9,8,15,14,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,10,1,8,7,14,5,12]) (b:=true) S9.B S9.L rfl,
    mkSliceTab (rs:=[2,3,14,15,0,1,12,13]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[6,7,4,5,14,15,12,13]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[12,8,4,0,13,9,5,1]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[14,10,6,2,15,11,7,3]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[6,4,14,12,2,0,10,8]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[7,3,15,11,5,1,13,9]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,1,6,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,9,4,13]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,11,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,7,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,11,5,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,6,12,14]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,5,9,13]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (makeCertTree certCut 5 (fields 5 25 17 [0x4161fb02038d6d,0xe004362f8010787e,0xe1c84c5f821070fd,0x21357d040010f27])) (makeCertTree certCut 5 (fields 15 25 17 [0x200140024008000e,0x81fffe0046080000,0x10800006850383c3,0x20002c40381050e0,0x87130a])))
def tab : Tabs := (34,32,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 32 [0x44e0ec0902402083,0x1de2d82787206c1c,0x1c0461de3b44885a,0x742f42e84209a1c0,0xc0ef0a01442783a0,0xf1342581])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (makeCertTree r4 5 (fields 16 0 18 [0x22220ccc00f000aa,0xaa88a0f0505040f0,0xeeccccccc0c0b0b0,0xfcfcf500f0f0f030,0xfff0ffaa])) (makeCertTree r4 5 (fields 16 0 17 [0x33000f000a0a00cc,0xaaaaaa0055004444,0xf000cfcccc00bb00,0xff00faaaf444f0a0,0xffcc])))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 3 (fields 3 4 50 [0x7f722613750e3c3d,0xfd79d891248f70c7,0xbc51261d638fa1d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 4 (fields 3 5 87 [0x1d144a24dd597a3d,0x22e851d7eb3a243e,0xf51d230aba249449,0xd9c3c9249354a8e6,0x451269b51cded078,0x2fa4ebea1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 12 (fields 3 5 242 [0x47224926b749e1fe,0x5c0f05cfe839ba5f,0x2ebf98fa6a128b25,0xe1e5c491248addc,0x251549f0b9bd2c92,0x763f1f863d1db293,0xcd239fd90e4a4495,0xff07c4af4b449245,0xdea25a45929b751c,0xe24924d6ea3b3d88,0x1c9e144e4d076f44,0xe8bbfc6892490795,0x919d188965ad51c7,0xaee1d224936e472f,0x74513603a38fc61e,0x517d0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def D5 : BTree StP := (BN (BL g5x0) (BL g5x1))
theorem I5 : LevelNT true T 5 D5 := (LN (LL B good I4 h5x0) (LL B good I4 h5x1))
def g6x0 := groupsOf bank shared 4 (fields 3 4 89 [0xd26492491756ea3d,0x4a245d57b9f631e9,0x358efe961d7a2c92,0x9f5b71e494492493,0x67b4c924924bbac7,0x277])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 14 (fields 3 4 325 [0x6949b2493758e1fd,0x249248babf3beb4e,0x3f6fd6879453d5d2,0xc91e9cc449249175,0x9449249ba97d3ea6,0x93751e1e7d84fd8c,0x8bc7b21abd325224,0xe968c74ca49a22eb,0x7e91249249bad3ef,0x249445d627cf4f97,0x4de7d8496978f2c9,0xaa32eb5651249175,0xbe64a28926e4e3cf,0x24924dc6477f7345,0x2b763dfadcfc1e4a,0x7d2c933d13892492,0x2f0928924906eb1e,0x249215d63c7a4397,0x42e3ba92])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def D6 : BTree StP := (BN (BL g6x0) (BL g6x1))
theorem I6 : LevelNT true T 6 D6 := (LN (LL B good I5 h6x0) (LL B good I5 h6x1))
def g7x0 := groupsOf bank shared 1 (fields 3 5 19 [0xfd2249248baa39bc,0x26])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S12
namespace S13
def T := (r4 35128)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 21930),6,[0,1,2]),((r4 42405),6,[0,1,3]),((r4 39321),6,[0,2,3]),((r4 255),4,[0,1,2]),((r4 65280),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 61680),4,[0,1,3]),((r4 13107),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 43690),4,[1,2,3]),((r4 3840),3,[0,1]),((r4 41040),3,[0,1]),((r4 90),3,[0,1]),((r4 170),3,[1,2]),((r4 41120),3,[1,3]),((r4 4369),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[1,8,3,10,5,12,7,14]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[13,8,15,10,5,0,7,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[4,7,0,3,12,15,8,11]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[0,2,4,6,1,3,5,7]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[13,12,15,14,9,8,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[1,0,3,2,9,8,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[12,14,4,6,13,15,5,7]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[13,9,5,1,12,8,4,0]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,4,8,12,2,6,10,14]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[5,1,13,9,7,3,15,11]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[8,9,10,11]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,13,6,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,1,6,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,5,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[5,7,13,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,4,8,12]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 4 15 29 [0xf18045263eda7,0xb86f5e87cfe079f8,0xf0dc7d0b8fa0f1fc,0xcfd0b97c272f43e3,0x1fb7c2f5f40e9f0d,0x81dfe]))
def tab : Tabs := (29,33,C.map (mkCut true Z),(RN (makeCertTree certPair 5 (fields 11 0 17 [0x270fc10c11c1c88,0x6e174210410ba17,0x60f91621345f080])) (makeCertTree certPair 5 (fields 11 0 16 [0x250871e02041903,0x721782305907a3c,0xa1ee2f41d0b6]))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (makeCertTree r4 5 (fields 16 0 17 [0x30f00f0000f000aa,0xaa0a88f855003300,0xf000ddccccccc0c0,0xff0cfcfcfcccf300,0xfff0])) (makeCertTree r4 5 (fields 16 0 16 [0x323230300c0c00cc,0xaaaaa0a088883330,0xf0f0eeeeccfccc00,0xffccff00fcf0fafa])))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 2 (fields 4 4 37 [0x141111111a3762d5,0x121116533ca58ab5,0xaf8211])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 7 (fields 3 5 155 [0xa8924944560f92bd,0x35705d27e1f4e47f,0xbd4615f072c92492,0x1cc24924823ecdd2,0xd60e1eaf87cba8bd,0xa51c5eda2d924906,0xcfa251249d5e1727,0x724a24a27587e5f2,0x492492742d1d1edb,0x18f92ce5e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 10 (fields 3 4 192 [0x6e7d424925a7493c,0x76c924929d97cbe1,0x948927563c3bfae7,0xa8727dfd2edb8f4c,0xeaf3e9dc1e514893,0x5d12892498a874ef,0x924e69c77f5faf0f,0x9ae3b785ccde5125,0x5c74f4cdf4924924,0x71d3cbfd329124b7,0x8ede3b7ce249843d,0x32339c924928bb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def D5 : BTree StP := (BN (BL g5x0) (BL g5x1))
theorem I5 : LevelNT true T 5 D5 := (LN (LL B good I4 h5x0) (LL B good I4 h5x1))
def g6x0 := groupsOf bank shared 5 (fields 3 5 118 [0x251249246acdd33d,0xab1facf4fc930a87,0xeb445cbca2512493,0x249649d5a3737a2e,0x4836b474fa89d8ba,0x474fa51576994492,0x2f272492492487ab,0x11])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 13 (fields 3 5 306 [0x44a24924ead1c1fd,0x94493ab3f29f4a7e,0x65edde90f27f8b24,0x645c7cd249249235,0x24923564f11ecb49,0x58387a7d30e49249,0x5927e2e49289248d,0x914512491aba3e8f,0x249235709d5ea2bf,0x51d3ea30a4f0f449,0x2e55d52492492754,0x49249246a523bbd2,0xa39fda1ec9657db2,0xb347d8b924a24e4d,0x12512892318d1d3e,0x28455a3a3d24bc3d,0x8ecf4b2f17689449,0x12be912496492b56,0x68e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def D6 : BTree StP := (BN (BL g6x0) (BL g6x1))
theorem I6 : LevelNT true T 6 D6 := (LN (LL B good I5 h6x0) (LL B good I5 h6x1))
def g7x0 := groupsOf bank shared 1 (fields 3 5 20 [0xe49249248d5a39fc,0x277])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def D7 : BTree StP := (BL g7x0)
theorem I7 : LevelNT true T 7 D7 := (LL B good I6 h7x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 8 := lowSearchT B I7 5 rfl
end S13
namespace S14
def T := (r4 23202)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 52428),6,[0,2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[15,14,11,10,7,6,3,2]) (b:=false) S1.B S1.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,7,C.map (mkCut true Z),(RN (RN (RN (RL (1,3)) (RL (11,3))) (RN (RL (7,6)) (RL (12,8)))) (RN (RN (RL (7,3)) (RL (12,4))) (RL (9,8)))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r4 43690)) (RL (r4 61680))) (RN (RL (r4 52428)) (RL (r4 65280))))
def shared : List Nat := []
def D5 : BTree StP := BL []
theorem I5 : LevelNT true T 5 D5 := levelEmpty
def g6x0 := groupsOf bank shared 1 (fields 2 3 14 [0x1555552e7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S14
namespace S15
def T := (r4 42764)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 39321),6,[0,2,3]),((r4 65280),4,[0,1,2]),((r4 43605),4,[0,1,2]),((r4 52275),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 15420),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 43690),4,[1,2,3]),((r4 2565),3,[0,1]),((r4 15360),3,[0,1]),((r4 52224),3,[0,2]),((r4 2570),3,[1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[11,8,15,12,3,0,7,4]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[8,9,12,13,10,11,14,15]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[2,0,6,4,11,9,15,13]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[11,10,15,14,1,0,5,4]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[8,10,0,2,9,11,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[13,12,5,4,11,10,3,2]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[11,10,3,2,15,14,7,6]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[3,1,7,5,11,9,15,13]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[0,9,2,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[12,13,10,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,11,14,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 15 25 23 [0x200050e04005800a,0x8300120022042438,0x2070e13fffc3,0x5e040ffff8100820,0x4268607fffa1808,0x428005000800060c,0x430f021a0]))
def tab : Tabs := (23,30,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 30 [0x6808c116240158a,0x563d46a0260560f,0x100d410e0c46a0db,0x22141803e058084,0xe0a01582504809e1,0x1c7])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 13 [0xf000c0c0c000a00,0xccccaaaaaa005500,0xfcfcfaf0f300f0f0,0xff00]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 5 (fields 3 5 64 [0x1f2a4f2f4494507b,0x5b40f112c1db2d94,0x49255681e47c6d16,0x3224b49d82eee])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 7 (fields 3 5 125 [0xf63d3489261540bd,0x1b93d4492498a124,0x8af839449233289e,0x53bb6492488da379,0xd12492432a22fa8e,0xb44905264f01c9d9,0x144909154bea68ee,0x1f073f4d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 7 (fields 3 5 135 [0x1cfd124a261311fd,0x924922288de07bb8,0x491096cfeab97f28,0x4c2e13c247ed44a2,0x849a7f49e3cc4492,0x9bcb2e172f651249,0x9e26ce5a2492442a,0x38b8397c24924b58,0x1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 3 4 19 [0xccfac924922139bc,0x5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S15
namespace S16
def T := (r4 7000)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 52275),5,[0,1,2]),((r4 61455),5,[0,1,2]),((r4 23130),5,[0,1,3]),((r4 26214),5,[0,2,3]),((r4 255),4,[0,1,2]),((r4 21930),4,[0,1,2]),((r4 4080),4,[0,1,2]),((r4 50115),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 39321),4,[0,2,3]),((r4 1290),3,[0,1]),((r4 8721),3,[0,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[11,10,1,0,15,14,5,4]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[3,2,1,0,15,14,13,12]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[1,4,3,6,9,12,11,14]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[6,5,2,1,14,13,10,9]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[0,1,4,5,2,3,6,7]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[14,7,12,5,10,3,8,1]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[9,8,5,4,11,10,7,6]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[1,7,9,15,0,6,8,14]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[15,14,11,10,7,6,3,2]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[11,8,15,12,3,0,7,4]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,1,10,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,9,4,13]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 4 15 18 [0x97c2f1fb6a318402,0x1f4f43e7f05cfe0b,0x2607cfbaa]))
def tab : Tabs := (18,26,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 26 [0x4210370601041f06,0x1002285f0cd12225,0x338620c00f4468ca,0x1b42384a06a0e8,0x3c5a8951])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 14 [0x44440c0c0a0a00aa,0xccccc0c0aaaa5050,0xff00f0faf0f0eaea,0xfff0ffaa]))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 4 (fields 3 3 65 [0x7a8ec5a28a51433d,0xa9f7628d24a2932e,0x4494a8f4c4492512,0x125b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 8 (fields 2 5 201 [0xf372acaa950b218b,0x554a83b0c59306a8,0xe6e2c1aa833ec87a,0x2c1ac8756ab2ad40,0x51b21d506a55037e,0xaaa9521df8b0f035,0x45c3162c1b4ac3aa,0x5c9d52f0b9565529,0x97260d59556a16dc,0x59652a85c7167d06,0x1483552e4d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 22 [0x557b55954a8bdc7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S16
namespace S17
def T := (r4 4952)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 26214),5,[0,2,3]),((r4 43605),4,[0,1,2]),((r4 50115),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 43690),4,[1,2,3]),((r4 204),3,[0,2]),((r4 2570),3,[1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[6,5,2,1,14,13,10,9]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[2,11,6,15,0,9,4,13]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[1,7,9,15,0,6,8,14]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[2,3,6,7,10,11,14,15]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[1,3,9,11,5,7,13,15]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[2,3,6,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (certCut 0)) (RL (certCut 2))) (RN (RL (certCut 6)) (RL (certCut 8580)))) (RN (RN (RL (certCut 5)) (RL (certCut 16771))) (RL (certCut 1))))
def tab : Tabs := (7,13,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 13 [0x44f06b06e0c81883,0xda1004004e19a33,0x5060])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RN (RL (r4 170)) (RL (r4 61680))) (RN (RL (r4 43690)) (RL (r4 65520)))) (RN (RN (RL (r4 3084)) (RL (r4 65280))) (RL (r4 52428))))
def shared : List Nat := []
def D4 : BTree StP := BL []
theorem I4 : LevelNT true T 4 D4 := levelEmpty
def g5x0 := groupsOf bank shared 3 (fields 2 4 62 [0xcb98355555558ccb,0x68cb83695555555c,0x62d55555])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 20 [0x51d5555456bc7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S17
namespace S18
def T := (r4 8024)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 61455),5,[0,1,2]),((r4 23130),5,[0,1,3]),((r4 255),4,[0,1,2]),((r4 52275),4,[0,1,2]),((r4 52428),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 60),3,[0,1]),((r4 8721),3,[0,2]),((r4 204),3,[0,2]),((r4 17476),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[3,2,1,0,15,14,13,12]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[1,4,3,6,9,12,11,14]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[0,1,4,5,2,3,6,7]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[15,5,11,1,14,4,10,0]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[2,3,10,11,6,7,14,15]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[8,12,0,4,10,14,2,6]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,5,2,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,9,4,13]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,3,6,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,6,10,14]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 4 25 13 [0xe7e58a40f2f95801,0x7af980085cfc0040,0x760020]))
def tab : Tabs := (13,26,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 26 [0x83103009c31c1883,0x1002142689d18227,0x1803519c2944e881,0xe1803704d09e0d4,0x8500951])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 10 [0xc0c0aaaa50500c0c,0xff00f0f0cccccc88,0xfff0ffaa]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 2 (fields 3 1 28 [0x5a4be1511c594cfc,0x17a1f2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 4 (fields 2 5 76 [0x60d0f2aa8a87538b,0x6a5aa83551a97874,0x8b972c83555a918b,0x27585aca8c8393])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 5 (fields 2 4 108 [0xd91eb55555438ccb,0x6f0d95551435ccb6,0x72db5555566acb83,0x30d5555150eccb4d,0x7439995250eccb57,0x56])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 20 [0x97f5555450ebc7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S18
namespace S19
def T := (r4 37784)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 43605),6,[0,1,2]),((r4 65280),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 39321),4,[0,2,3]),((r4 43690),4,[1,2,3]),((r4 240),3,[0,1]),((r4 2313),3,[0,3]),((r4 43520),3,[1,2]),((r4 2570),3,[1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[13,4,15,6,9,0,11,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[13,12,9,8,15,14,11,10]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[0,2,8,10,1,3,9,11]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,0,11,8,7,4,15,12]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[9,13,1,5,11,15,3,7]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[4,5,6,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,8,11]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[9,11,13,15]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,9,11]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 4 14 10 [0x432183c7e071f875,0x6]))
def tab : Tabs := (10,17,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 17 [0x430400960c81883,0x7a32c3d8fa10a10,0x70fd13425448890])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 8 [0xaaaa888822220f00,0xfff0ff00f0f0cccc]))
def shared : List Nat := []
def D4 : BTree StP := BL []
theorem I4 : LevelNT true T 4 D4 := levelEmpty
def g5x0 := groupsOf bank shared 4 (fields 2 4 78 [0x772e5e555550c8c7,0xcb2d1d0d0d555556,0x31cb471e5555556b,0x471c3555650e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 20 [0x92d399554543bc7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S19
namespace S20
def T := (r4 11840)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 61680),5,[0,1,3]),((r4 43605),4,[0,1,2]),((r4 13260),4,[0,1,2]),((r4 52428),4,[0,2,3]),((r4 21845),4,[1,2,3]),((r4 12480),3,[0,1]),((r4 42240),3,[0,1]),((r4 34884),3,[0,2]),((r4 18504),3,[0,3]),((r4 17476),3,[2,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[6,7,4,5,14,15,12,13]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[6,4,2,0,15,13,11,9]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[3,2,9,8,7,6,13,12]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[3,7,11,15,2,6,10,14]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[2,6,10,14,0,4,8,12]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[12,13,6,7]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,13,10,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,11,6,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,3,14,11]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,6,10,14]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (makeCertTree certCut 5 (fields 15 25 21 [0xe00140000009,0xff000c82121c0428,0x21004100c1e140ff,0x800142810003100,0x610002410300070a,0x110]))
def tab : Tabs := (21,23,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 23 [0x5089e0c41a04b86,0x14a378520600de2e,0x598af12e2cc4f8d0,0x1c3706f09f0d818c])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 14 [0x55003f0000cc00c0,0xcc00c0c0c000aaaa,0xff00f0f0eeaacccc,0xffc0ffaa]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 2 (fields 3 3 24 [0xb253c3b2a6262434,0x13ddd])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 6 (fields 3 5 111 [0x2f49524921a5013d,0x92e9124921a4913d,0x2f29264925a261bd,0x29e4928910a84f0a,0x1736124929a50de9,0x138920921e5f0fe1,0x582fb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 5 (fields 2 4 105 [0xeaf5a5555870ddcb,0xb9665561d0f32c36,0x55503a1e31d74d38,0xe9555190c7bcb775,0x6555871f32df1cb5,0x24e1d1ea])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 18 [0x631e555461c79c7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S20
namespace S21
def T := (r4 15658)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 771),3,[0,3]),((r4 43520),3,[1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,1,8,9]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[9,11,13,15]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (certCut 0)) (RL (certCut 1)))
def tab : Tabs := (2,17,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 17 [0x2903e14e15c1c81,0x1b2238620c916429,0x78500be0c018019])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 8 [0x330022220f000a0a,0xff00f0f0ccccaaaa]))
def shared : List Nat := []
def D4 : BTree StP := BL []
theorem I4 : LevelNT true T 4 D4 := levelEmpty
def g5x0 := groupsOf bank shared 4 (fields 2 4 80 [0xb60c35595551cacb,0xcb431d5955550dac,0x43acb4759a5555aa,0x52d0d55555])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
def g6x0 := groupsOf bank shared 1 (fields 2 4 21 [0x13d555554547cc7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def D6 : BTree StP := (BL g6x0)
theorem I6 : LevelNT true T 6 D6 := (LL B good I5 h6x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 7 := lowSearchT B I6 5 rfl
end S21
namespace S22
def T := (r4 23304)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 65280),4,[0,1,2]),((r4 15420),4,[0,1,3]),((r4 52428),4,[0,2,3]),((r4 1290),3,[0,1])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[9,8,13,12,11,10,15,14]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[5,4,3,2,13,12,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[7,6,3,2,15,14,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,1,10,3]) (b:=true) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (certCut 3)) (RL (certCut 2))) (RL (certCut 17280))) (RN (RL (certCut 0)) (RL (certCut 1))))
def tab : Tabs := (5,17,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 17 [0xc1e8c11342041903,0x603141d0ed12021,0x30e419a21041086])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 8 [0xccccaaaa0c0c0a0a,0xff00fafaf300f0f0]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 2 (fields 2 2 23 [0x19b7597dcd56d4b7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 3 (fields 2 4 53 [0x9c71e955503588cb,0x967cb68f835540e5,0x355555])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 1 (fields 2 4 19 [0x355d95540d6ac7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 6 := lowSearchT B I5 5 rfl
end S22
namespace S23
def T := (r4 58918)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 65280),4,[0,1,2]),((r4 15),3,[0,1]),((r4 34884),3,[0,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[14,15,12,13,10,11,8,9]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,1,2,3]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,11,6,15]) (b:=true) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (certCut 1)) (RL (certCut 17280))) (RN (RL (certCut 0)) (RL (certCut 2))))
def tab : Tabs := (4,18,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 18 [0xc0d8f71ec3981182,0x303a04b81002008,0x780ab12e1582a05b,0x30])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RN (RL (r4 3084)) (RL (r4 52428))) (RN (RL (r4 34952)) (RL (r4 65280)))) (RN (RN (RL (r4 17476)) (RL (r4 61680))) (RL (r4 43690))))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 3 (fields 2 4 53 [0x32e5d4355590c8c7,0x55a32cf0d5555566,0x30c35555])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 1 (fields 3 3 20 [0x22ca6d12490497fc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 6 := lowSearchT B I5 5 rfl
end S23
namespace S24
def T := (r4 6936)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 255),5,[0,1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[3,2,1,0,7,6,5,4]) (b:=true) S2.B S2.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,10,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 10 [0x4304508011c1883,0x285e89113420])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r4 43690)) (RL (r4 61680))) (RN (RL (r4 52428)) (RL (r4 65280))))
def shared : List Nat := []
def D4 : BTree StP := BL []
theorem I4 : LevelNT true T 4 D4 := levelEmpty
def g5x0 := groupsOf bank shared 1 (fields 2 4 17 [0x155555548c7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 6 := lowSearchT B I5 5 rfl
end S24
namespace S25
def T := (r4 13046)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 255),4,[0,1,2]),((r4 21930),4,[0,1,2]),((r4 3855),4,[0,1,3]),((r4 20485),3,[1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[1,0,3,2,5,4,7,6]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[1,8,3,10,5,12,7,14]) (b:=true) S9.B S9.L rfl,
    mkSliceTab (rs:=[11,10,9,8,3,2,1,0]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,2,12,14]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (certCut 0)) (RL (certCut 3))) (RL (certCut 1))) (RN (RL (certCut 2)) (RL (certCut 17282))))
def tab : Tabs := (5,20,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 20 [0xc3804003408c1181,0x901200802f0f604,0x640c01942604f07e,0xf19c328])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (makeCertTree r4 5 (fields 16 0 8 [0xccccaaaa444400cc,0xff00f4f4f0f0eeee]))
def shared : List Nat := []
def D2 : BTree StP := BL []
theorem I2 : LevelNT true T 2 D2 := levelEmpty
def g3x0 := groupsOf bank shared 1 (fields 2 3 14 [0x4f5aaa8dae7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3x0 : K true T tab 2 D2 g3x0 = true := rfl
def D3 : BTree StP := (BL g3x0)
theorem I3 : LevelNT true T 3 D3 := (LL B good I2 h3x0)
def g4x0 := groupsOf bank shared 3 (fields 2 4 56 [0x72c36c75555988c7,0x656acba355554a56,0x8faa555])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 1 (fields 3 3 18 [0xca4f264909157c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def D5 : BTree StP := (BL g5x0)
theorem I5 : LevelNT true T 5 D5 := (LL B good I4 h5x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 6 := lowSearchT B I5 5 rfl
end S25
namespace S26
def T := (r4 22664)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 65280),4,[0,1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[8,9,12,13,10,11,14,15]) (b:=false) S4.B S4.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,9,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 9 [0xc5d0b917e1d83a87,0x68c818833])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r4 43690)) (RL (r4 61680))) (RN (RL (r4 52428)) (RL (r4 65280))))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 1 (fields 2 3 16 [0x15555553e7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 5 := lowSearchT B I4 5 rfl
end S26
namespace S27
def T := (r4 62344)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 3855),4,[0,1,3])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,2,8,10,1,3,9,11]) (b:=false) S4.B S4.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,8,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 8 [0x650860ea1ec1903,0xb1f439])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r4 43690)) (RL (r4 61680))) (RN (RL (r4 52428)) (RL (r4 65280))))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 1 (fields 2 3 15 [0x555555367])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 5 := lowSearchT B I4 5 rfl
end S27
namespace S28
def T := (r4 6938)
def R : List Nat := [0,1,2,3]
def E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r4 255),4,[0,1,2])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[7,6,3,2,5,4,1,0]) (b:=false) S4.B S4.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,8,C.map (mkCut true Z),(makeCertTree certPair 5 (fields 11 0 8 [0x84008608a1002383,0xa17a26])),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RL (r4 43690)) (RL (r4 61680))) (RN (RL (r4 52428)) (RL (r4 65280))))
def shared : List Nat := []
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 1 (fields 2 3 15 [0x555555367])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 5 := lowSearchT B I4 5 rfl
end S28
namespace S29
def T := (r5 468932744)
def R : List Nat := [0,1,2,3,4]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r5 1515870810),9,[0,1,3,4]),((r5 3435934515),8,[0,1,2,3]),((r5 252702960),8,[0,1,2,3]),((r5 1437226410),8,[0,1,2,4]),((r5 869020620),8,[0,1,2,4]),((r5 3435973836),8,[0,2,3,4]),((r5 2576980377),8,[0,2,3,4]),((r5 2863289685),7,[0,1,2,3]),((r5 16776960),7,[0,1,2,3]),((r5 4278255360),7,[0,1,2,4]),((r5 4027576335),7,[0,1,2,4]),((r5 4042322160),7,[0,1,3,4]),((r5 1010580540),7,[0,1,3,4]),((r5 1717986918),7,[0,2,3,4]),((r5 2863311530),7,[1,2,3,4]),((r5 579342660),6,[0,1,2]),((r5 1212682770),6,[0,1,3]),((r5 673715220),6,[0,1,3]),((r5 2290631748),6,[0,2,3]),((r5 202162368),6,[0,2,3]),((r5 2290618641),6,[0,2,3]),((r5 151621776),6,[0,2,3]),((r5 10066176),6,[0,2,3]),((r5 1212696648),6,[0,3,4]),((r5 4294901760),6,[0,1,2,3]),((r5 1431677610),6,[0,1,2,3]),((r5 4278190335),6,[0,1,2,3]),((r5 1431655765),6,[1,2,3,4]),((r5 3422565120),5,[0,1,2]),((r5 4026535680),5,[0,1,2]),((r5 4026531855),5,[0,1,2]),((r5 4026532080),5,[0,1,3]),((r5 2768240805),5,[0,1,3]),((r5 1352683680),5,[0,1,4]),((r5 1509972480),5,[0,1,4]),((r5 1711302144),5,[0,2,4]),((r5 65535),5,[0,1,2,3]),((r5 16711935),5,[0,1,2,4]),((r5 252645135),5,[0,1,3,4]),((r5 5570730),4,[0,1,2]),((r5 983280),4,[0,1,2]),((r5 65280),4,[0,1,2]),((r5 1426106880),4,[0,1,2]),((r5 251719680),4,[0,1,2]),((r5 2857697280),4,[0,1,2]),((r5 52275),4,[0,1,2]),((r5 13260),4,[0,1,2]),((r5 869007360),4,[0,1,2]),((r5 855638220),4,[0,1,2]),((r5 61455),4,[0,1,2]),((r5 986880),4,[0,1,3]),((r5 61680),4,[0,1,3]),((r5 3233820720),4,[0,1,3]),((r5 1515847680),4,[0,1,3]),((r5 15420),4,[0,1,3]),((r5 1010565120),4,[0,1,3]),((r5 983055),4,[0,1,4]),((r5 3224420400),4,[0,1,4]),((r5 817901760),4,[0,1,4]),((r5 3271607040),4,[0,1,4]),((r5 572657937),4,[0,2,3]),((r5 52428),4,[0,2,3]),((r5 3435921408),4,[0,2,3]),((r5 39321),4,[0,2,3]),((r5 3422604288),4,[0,2,4]),((r5 1149781128),4,[0,2,4]),((r5 10027161),4,[0,2,4]),((r5 2566953216),4,[0,2,4]),((r5 3233857728),4,[0,3,4]),((r5 151587081),4,[0,3,4]),((r5 1616928864),4,[0,3,4]),((r5 1145311505),4,[1,2,3]),((r5 2863267840),4,[1,2,3]),((r5 289673540),4,[1,2,4]),((r5 11141290),4,[1,2,4]),((r5 1347440720),4,[1,3,4]),((r5 168430090),4,[1,3,4]),((r5 1145324612),4,[2,3,4]),((r5 2290649224),4,[2,3,4]),((r5 327690),3,[0,1]),((r5 83888640),3,[0,1]),((r5 1342177440),3,[0,1]),((r5 12480),3,[0,1]),((r5 2181054720),3,[0,1]),((r5 15360),3,[0,1]),((r5 1006632960),3,[0,1]),((r5 570429696),3,[0,2]),((r5 52224),3,[0,2]),((r5 201375744),3,[0,2]),((r5 2286157824),3,[0,2]),((r5 49164),3,[0,2]),((r5 39168),3,[0,2]),((r5 538972176),3,[0,3]),((r5 49344),3,[0,3]),((r5 1212678144),3,[0,3]),((r5 4718664),3,[0,4]),((r5 589833),3,[0,4]),((r5 1075855392),3,[0,4]),((r5 655520),3,[1,2]),((r5 579338240),3,[1,2]),((r5 1077940240),3,[1,3]),((r5 657920),3,[1,3]),((r5 673710080),3,[1,3]),((r5 1074806800),3,[1,4]),((r5 1090535680),3,[1,4]),((r5 655370),3,[1,4]),((r5 2290614272),3,[2,3]),((r5 134774912),3,[2,3]),((r5 1077952576),3,[3,4])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[4,1,6,3,12,9,14,11,20,17,22,19,28,25,30,27]) (b:=false) S6.B S6.L rfl,
    mkSliceTab (rs:=[8,9,26,27,0,1,18,19,12,13,30,31,4,5,22,23]) (b:=false) S7.B S7.L rfl,
    mkSliceTab (rs:=[16,17,18,19,4,5,6,7,24,25,26,27,12,13,14,15]) (b:=true) S8.B S8.L rfl,
    mkSliceTab (rs:=[8,1,10,3,12,5,14,7,24,17,26,19,28,21,30,23]) (b:=false) S10.B S10.L rfl,
    mkSliceTab (rs:=[8,9,2,3,12,13,6,7,24,25,18,19,28,29,22,23]) (b:=false) S11.B S11.L rfl,
    mkSliceTab (rs:=[18,19,2,3,22,23,6,7,26,27,10,11,30,31,14,15]) (b:=false) S12.B S12.L rfl,
    mkSliceTab (rs:=[27,11,24,8,31,15,28,12,19,3,16,0,23,7,20,4]) (b:=true) S13.B S13.L rfl,
    mkSliceTab (rs:=[0,17,2,19,4,21,6,23,8,25,10,27,12,29,14,31]) (b:=false) S14.B S14.L rfl,
    mkSliceTab (rs:=[16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15]) (b:=true) S15.B S15.L rfl,
    mkSliceTab (rs:=[8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31]) (b:=false) S16.B S16.L rfl,
    mkSliceTab (rs:=[0,1,2,3,12,13,14,15,16,17,18,19,28,29,30,31]) (b:=false) S17.B S17.L rfl,
    mkSliceTab (rs:=[4,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31]) (b:=false) S18.B S18.L rfl,
    mkSliceTab (rs:=[4,5,2,3,12,13,10,11,20,21,18,19,28,29,26,27]) (b:=false) S19.B S19.L rfl,
    mkSliceTab (rs:=[2,1,6,5,10,9,14,13,18,17,22,21,26,25,30,29]) (b:=false) S20.B S20.L rfl,
    mkSliceTab (rs:=[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31]) (b:=false) S21.B S21.L rfl,
    mkSliceTab (rs:=[29,12,23,6,25,8,19,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[30,27,12,9,22,19,4,1]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[29,12,27,10,21,4,19,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[31,14,27,10,23,6,19,2]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[15,14,27,26,7,6,19,18]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[31,12,27,8,23,4,19,0]) (b:=false) S1.B S1.L rfl,
    mkSliceTab (rs:=[7,4,19,16,15,12,27,24]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[11,8,15,12,19,16,23,20]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[22,19,30,27,6,3,14,11]) (b:=true) S1.B S1.L rfl,
    mkSliceTab (rs:=[24,28,25,29,16,20,17,21,26,30,27,31,18,22,19,23]) (b:=true) S22.B S22.L rfl,
    mkSliceTab (rs:=[16,1,18,3,20,5,22,7,24,9,26,11,28,13,30,15]) (b:=true) S23.B S23.L rfl,
    mkSliceTab (rs:=[31,29,30,28,7,5,6,4,27,25,26,24,3,1,2,0]) (b:=false) S24.B S24.L rfl,
    mkSliceTab (rs:=[14,6,30,22,10,2,26,18,12,4,28,20,8,0,24,16]) (b:=true) S25.B S25.L rfl,
    mkSliceTab (rs:=[27,26,9,8,31,30,13,12]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[11,10,9,8,31,30,29,28]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[3,2,1,0,31,30,29,28]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[7,6,5,4,31,30,29,28]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[7,2,5,0,31,26,29,24]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[5,12,7,14,21,28,23,30]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[9,12,11,14,25,28,27,30]) (b:=false) S2.B S2.L rfl,
    mkSliceTab (rs:=[14,13,10,9,30,29,26,25]) (b:=true) S2.B S2.L rfl,
    mkSliceTab (rs:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) (b:=false) S26.B S26.L rfl,
    mkSliceTab (rs:=[0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23]) (b:=false) S27.B S27.L rfl,
    mkSliceTab (rs:=[19,17,18,16,3,1,2,0,27,25,26,24,11,9,10,8]) (b:=false) S28.B S28.L rfl,
    mkSliceTab (rs:=[7,22,5,20,3,18,1,16]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,6,16,18,5,7,17,19]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,9,12,13,10,11,14,15]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[30,15,28,13,26,11,24,9]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[25,24,13,12,27,26,15,14]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[25,16,29,20,27,18,31,22]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[10,11,14,15,0,1,4,5]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[9,8,3,2,13,12,7,6]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[22,28,18,24,23,29,19,25]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[24,25,2,3,28,29,6,7]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[0,1,12,13,2,3,14,15]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[8,10,16,18,9,11,17,19]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,5,12,13,6,7,14,15]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[31,13,23,5,30,12,22,4]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[22,19,30,27,20,17,28,25]) (b:=true) S3.B S3.L rfl,
    mkSliceTab (rs:=[5,4,3,2,13,12,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[29,28,21,20,27,26,19,18]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[0,2,16,18,1,3,17,19]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[5,15,21,31,4,14,20,30]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[23,22,29,28,7,6,13,12]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[9,15,25,31,8,14,24,30]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[12,8,4,0,29,25,21,17]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[14,10,6,2,15,11,7,3]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[30,26,22,18,31,27,23,19]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[12,8,4,0,15,11,7,3]) (b:=true) S5.B S5.L rfl,
    mkSliceTab (rs:=[31,30,27,26,15,14,11,10]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[10,3,14,7,26,19,30,23]) (b:=false) S9.B S9.L rfl,
    mkSliceTab (rs:=[20,23,4,7,16,19,0,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[27,24,31,28,11,8,15,12]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[6,7,22,23,14,15,30,31]) (b:=false) S5.B S5.L rfl,
    mkSliceTab (rs:=[24,27,8,11,16,19,0,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[5,13,21,29,6,14,22,30]) (b:=false) S4.B S4.L rfl,
    mkSliceTab (rs:=[4,22,12,30,0,18,8,26]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[21,17,29,25,23,19,31,27]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[12,6,8,2,28,22,24,18]) (b:=true) S9.B S9.L rfl,
    mkSliceTab (rs:=[21,23,5,7,17,19,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[20,28,4,12,22,30,6,14]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[25,27,9,11,17,19,1,3]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[6,14,22,30,2,10,18,26]) (b:=false) S3.B S3.L rfl,
    mkSliceTab (rs:=[7,3,15,11,23,19,31,27]) (b:=true) S4.B S4.L rfl,
    mkSliceTab (rs:=[16,1,18,3]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[24,9,26,11]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[28,5,30,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[12,13,6,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,25,14,31]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[12,13,10,11]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[28,29,26,27]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,25,12,29]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[10,11,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[26,27,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[18,27,22,31]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[2,3,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,11,12,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,21,12,29]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,7,14,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[22,19,30,27]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,3,22,19]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[0,3,16,19]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[14,5,30,21]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[17,19,5,7]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[25,19,29,23]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,22,12,30]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[17,19,9,11]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[21,19,29,27]) (b:=true) S0.B S0.L rfl,
    mkSliceTab (rs:=[4,14,20,30]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[8,14,24,30]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[1,3,17,19]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[19,23,27,31]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[19,7,27,15]) (b:=false) S0.B S0.L rfl,
    mkSliceTab (rs:=[6,14,22,30]) (b:=false) S0.B S0.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (makeCertTree certCut 5 (fields 26 46 27 [0x4058298424000029,0x61030008404006,0xb20663808498414,0x10c060e658b0000,0x81ffffffd0e22090,0x660820b0665d0820,0x510018a35986385,0x122101ffffffc000,0x6381ffffffc00a76,0x82ffffffc00a2504,0x18c0800a250460,0x2896110e13ffffff,0x981996150e608500,0x638e438882d94408,0x1087e04])) (makeCertTree certCut 5 (fields 26 36 26 [0x8b000822c000008,0x60830019898004,0x8090a22058298414,0x3982150620808390,0x84881060216219b6,0x439388106261a20,0x7ffffff61902000,0x1ffffffe8d60886,0x20d0c6201a250442,0xfffffe0c41846608,0x4306a75026306f,0x84e0e608e0019828,0x6390]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x810010af400006c,0x429800001a0006,0x8000062038688200,0x498a0800651b6210,0xff42104021c218e6,0xe19974208213ffff,0xfffffe0e658e8190,0xffffffa55862081f,0xffffffd0d6190407,0xbffffff65d082201,0x46598e0a8b8498c0,0x44056618a1484208,0x7ffffff4410e258a,0x60010c3e85661103,0x4])) (makeCertTree certCut 5 (fields 26 36 26 [0x4d8319204006509,0x462808498c14000,0x82bffffff868863a,0x3806590a16896119,0x6666196161c4,0xa8d824201ffffffc,0xe916310a1bffffff,0xa0000411d8710a2,0xffffffe1c4180869,0xe166082a75086201,0xfa4e0a6104ffffff,0x169b848821bfffff,0x1842c00628783186,0x6410a6e08430e66])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x281000820000005d,0x84408b0019614006,0x4021420820018c39,0x5988061e418e6390,0x288102018a438b8,0x84406ffffffe1261,0x5082021a430ea350,0x8d6208407ffffff6,0xffe1c21018688802,0x2036458e4383ffff,0x864286ffffffd8c4,0x429881bffffffa2d,0x800608c86184258f,0x42a6651883])) (makeCertTree certCut 5 (fields 26 36 26 [0x3890018800000055,0x643890010600006,0x8120664058790e26,0x218a07ffffff0008,0x20a28598a169d4,0x21bffffff6588800,0x1180010229894290,0x846081ffffffc006,0xffffffd962180a25,0xe1e2082a35884201,0x1017ffffff0010a0,0x4386878861691871,0xc82428cffffffc00,0x6210c5e16628ea6]))) (RN (makeCertTree certCut 5 (fields 36 0 27 [0x6000000002,0xa608500000661800,0x3020000042800010,0x10018a4285001924,0x4300192438,0x663980000065830,0x4203a29042180002,0x9200108208987984,0xa7a1820804290220,0x9824200a69046100,0x66202002204381a4,0x105a721621040021,0xa0021066056610a6,0x658d00000208,0x21cd0010a41920])) (makeCertTree certCut 5 (fields 26 36 26 [0x17000001c000028,0x6283001088c000,0x8161a418e0018694,0x48821a2042004410,0x54390a050420808,0x30848882e1863,0xfe0e61808518a000,0xff655822082fffff,0x40ea3619920fffff,0x11021bffffff8219,0x41888118e150d6,0x87214218e839062c,0x8]))))) (RN (RN (RN (makeCertTree certCut 5 (fields 26 46 27 [0x400000158000009,0x61058110a14000,0xffd9242810010c24,0x400a6d082081ffff,0x8a2e1e4381001883,0xffffffe182080819,0x8881400a75026483,0x1ffffffe0c608e43,0x58840000a0d92208,0x828598a058222006,0x24204ffffffe1821,0x286ffffffc00a8c8,0x961108171a4158a4,0x420e880882e1a428,0x828e1e])) (makeCertTree certCut 5 (fields 26 36 26 [0x2800018e2c00608e,0x41050000116066,0x63d0a4186ffffffc,0x80879080d0a6205,0x1c4286ffffffd884,0xffffffc00641ba46,0x61e4404a6d086381,0xfffc004317870882,0xffffa7c884081fff,0xffffe998508607ff,0x22082a650e4201ff,0xfe1c4204611020e1,0x86a35886506fffff,0x4428e850822d0221,0x10a5a0]))) (RN (makeCertTree certCut 5 (fields 26 56 27 [0x489001820000003d,0x20a56290800006,0x2061c44048298400,0x20820c0021a18398,0x81ffffffe06660e4,0x438300000a350221,0xd98640e0010a2204,0x645082081ffffff,0xfffffe1041000000,0x1e1998a74824201f,0x6284878880a1e218,0xbffffff000841590,0xffc000029b409901,0xa6d0e220affff,0x8420824800650d00,0x41c])) (makeCertTree certCut 5 (fields 36 46 26 [0x418e00000001c,0x440900000438500,0x1980019261810000,0x50021c420b000004,0x7882420000194218,0x8a20800018a4205a,0x4285a190e4200a19,0xa100220410ba1998,0xfffffffff0018643,0x186032b848826281,0x807ffffffffe9e41,0x8826482cad082099,0xe2085002024303a6,0x5870021c43850021,0xe00212630b000006,0x441b00202650])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x11829842c00004b,0x660b0008248000,0xe000040836290a6c,0x3982090a40938190,0x1ffffffc00440b8,0xa19924202a350821,0xfffffd92418e8190,0xa4100a5e1c2081f,0xa95942201ffffffd,0xfff0018e0a0a6101,0xfffe856610813fff,0xffffa4d884286fff,0x86268f651881bff,0x7651903800638c00,0x40b])) (makeCertTree certCut 5 (fields 26 36 26 [0x160010e6c0020a9,0x650e6498e04000,0x2140064870010a34,0xfffffe0263008598,0x2aa15986106f,0xa1bffffff8808800,0x31b848822e9b4090,0x866081ffffffc006,0x8788607ffffffa55,0x50a6201ffffffe93,0xf001040d064082a7,0x16a36611017fffff,0x18a2d8a440643906,0x18c6210410e85]))) (RN (makeCertTree certCut 5 (fields 26 36 26 [0x180000013c000004,0x666000018a6c006,0x20a0243050018412,0x10c110220808219,0xff61886000000190,0xc250d6190813ffff,0xfffffd8e40930018,0x24300a958a4081f,0xa650a4201ffffffe,0x504868820e1a4201,0x1c42868398414006,0xffe16208e0010c2a,0x8050c4294ffff])) (makeCertTree certCut 5 (fields 26 36 26 [0x18000082e0004292,0x8e44048110e00002,0x82400219b8710401,0x49820bffffff8710,0x1c20800010e228b6,0xa318e61850019006,0x4884018a41380010,0x836590e07ffffff6,0xa55882082ffffffe,0xe95621920fffffff,0xfffd984085880860,0x2089a15986386fff,0xe1c418e8198e2d02,0x827])))))) (RN (RN (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x3980019038000018,0x60840018a10006,0x18d8642000018614,0x119833ffffff0000,0x1662090010606896,0xa0d982081ffffffe,0x206ffffffd966282,0xfffc00220da6e122,0xffffa1d8a2081fff,0x19602a16508407ff,0xf850860910608181,0xfea34210e13fffff,0x5a35024286fffff,0xe220b61982262022,0x4221811963a1])) (makeCertTree certCut 5 (fields 36 46 26 [0x1926081000000023,0x2f00000005800,0x1850000061840000,0x30021c4205000002,0x7908208000000210,0x6639ba29844285a,0x6184a71084380002,0x1300204438900110,0x18e40800000042,0xfffffff002122180,0x20b05a69064201ff,0x29c209020d926088,0xe4218c14008598e1,0x28822e82829941a8,0x652946290a3a846,0x1]))) (RN (makeCertTree certCut 5 (fields 36 0 27 [0x4200000000026,0x64800010a408500,0x28000000619b0000,0x1002106104a39086,0x21c219b6490a608,0x6440e0000065020,0x4083a29844300002,0xe000006507aa194,0xa48882080a190a64,0x2182200661084100,0x26582a99922181a7,0x485001106084a399,0x9a298444050020c6,0x18a428d00102220,0x43c78190e440f0])) (makeCertTree certCut 5 (fields 26 36 26 [0x201001062400003c,0xe64800010224006,0xffe04628b879103a,0xfffa8d904286ffff,0x8816a56608807fff,0xffffffd822080858,0xd0e4285a75044201,0xfffc00439f651922,0x4180a55864281fff,0xd96428285190018e,0x821bffffff439840,0x4387661861689650,0xd98630e861842c00,0x809946])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x189000019c000048,0xe408b0000036146,0x4019664820019462,0x1100400220e8299,0x8285982021c438b0,0xfffff83998159261,0xfffffe858498c3ff,0x202100a85942081f,0xe0a2021016508802,0xfffffe0e42036610,0xffffff81e064286f,0xffffffe97631881b,0x800210ca2584650a,0x2d859883])) (makeCertTree certCut 5 (fields 26 36 26 [0x48e0018a38006481,0x1e408e6610800006,0x214004086871022e,0x3984160a41006390,0x1ffffffc0022234,0x22d924085a350822,0x5182000044184088,0x9b8588607ffffff8,0xa35984201ffffffe,0xfff001920e182082,0x6161b8191017fff,0x6390a2e166386869,0x629826000210e]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x54000882c00429b,0xe42008299414000,0x806046485000820d,0xfffffc0000616498,0x2218a650e4204f,0xa1d942181ffffffc,0x11265184261c4203,0x824081ffffffc004,0x4218407ffffffa4c,0x5824201ffffffe9b,0x4851900800220143,0xffff64984150a610,0x8822989429021fff,0xa439024c00660d62,0x5])) (makeCertTree certCut 5 (fields 36 46 26 [0xf000006098,0x410000000005e00,0x3f0000042840000,0x60020e6098000000,0x20810010a408,0x420800000062860,0x2185a198e6481619,0x3600214640b00196,0xa710864800000044,0x9942081a79086180,0x66483fffffffffa8,0x400868860f016519,0x8198e1400839021,0x110e2c0085888200,0xe750a4188638008,0x1]))))) (RN (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x2008790a1400004a,0x1c43894298615824,0x200006501870822e,0x31880400610e8790,0x81ffffffe0a650b8,0x8160a6482a9d8a40,0xfffffe0e648e6608,0x1e2100a361a2081f,0xa35922201ffffffe,0xe8d659920bffffff,0x3655926183ffffff,0xffff6510a1592420,0x90a2685641081bff,0x5631883a20420b43,0x42a])) (makeCertTree certCut 5 (fields 26 36 26 [0x3840010e94000069,0xa61050000190006,0x6121662058191015,0xfffffe1c42808398,0x20a55884286f,0x21bffffff8399600,0x986518826a76508,0x826081ffffffd966,0x6188607ffffffa6c,0x4884201ffffffe8d,0xf619020d962082a6,0x16916111017fffff,0x9822d0a218687086,0xd8190a3fffffff61,0x10a5e1]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x18b001020800003e,0x2e001860c004,0x21bffffff8690800,0x356498a05096110,0x10858840c000,0x813ffffff4108600,0x10f00198229f2090,0x882081ffffffc002,0x4298407ffffffa8d,0x5824201ffffffe9d,0x3ffffffe1c438142,0x161c210464582420,0x1082612640543884,0xa0010c4a04438d88,0x19620c])) (makeCertTree certCut 5 (fields 26 46 26 [0x8b0010ea40020b3,0x4302001103c006,0x61606660b429826c,0x1908150a42008598,0x76288207ffffff6,0x4219807ffffffc79,0x1062e1a41050029b,0x8098a000064a687,0xffff839980214618,0x30029f431920fff,0xa4086ffffffe0863,0x886610e14004350,0x8650e661942d926,0x8472])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x5988190a3800001b,0x43920011130006,0x8000022030008730,0x810a080022178488,0x243904021c408e8,0xe418e848861a0e62,0x7c862081ffffffe0,0x9d8290407ffffffa,0xc0bffffff8788802,0x6038118e0a8b8690,0x9862056518a16046,0xffe16620c8390625,0x41a458c660fffff])) (makeCertTree certCut 5 (fields 26 36 26 [0x390008728004404,0x659b619080c000,0xffe1261098198a38,0x180a65064286ffff,0x41388790616202,0xa5c824201ffffffc,0xe956290a1bffffff,0xfffe06659b420822,0x2180a6d086081fff,0xfffffff831880188,0x4639040e8d649820,0xffff62986160c660,0x9922e8d421101fff,0x1086190610e81]))) (RN (makeCertTree certCut 5 (fields 26 36 26 [0x8e001862c000001,0x6601001066c002,0xe0a1663856611010,0x108207ffffff8598,0xa209b8419412894,0xa9d982181ffffffd,0x5976190813ffffff,0x200002113651062,0x6199407ffffff611,0x58a4201ffffffe93,0xd409880bffffffa1,0x15102184858820e8,0x90a1fffffff8210c,0xe408e0018e2a8187,0x439064e0])) (makeCertTree certCut 5 (fields 26 36 26 [0x200879080000004e,0x1a428500196061c4,0x82400001e8690602,0x9920bffffff8199,0x1620808198a268d6,0x831924385648820a,0xfffffc0020cd0010,0x204380a9d922101f,0x60c0041028690206,0x2996161260854398,0x8e850882e1620898,0x1067e0e61]))))))) (RN (RN (RN (RN (RN (makeCertTree certCut 5 (fields 26 46 27 [0x605000017c000033,0x9842030010808006,0x807ffffff0019415,0xc00442eca9972090,0x8826026501859882,0xffffffd902080858,0x8881400655926083,0x1ffffffc00648d84,0xfffffc00a750a208,0xfffc00a4e1a2101f,0xfc00a3d046381fff,0xa160e6082fffff,0x2161c43838618c08,0x8102261422058398,0xa18518e398e220b8,0x20])) (makeCertTree certCut 5 (fields 26 36 26 [0x40e001886000000c,0x63040010e9c004,0xffd0a42056418414,0x80625082084ffff,0x6439b8090a15862,0xa6c826181ffffffe,0x21383986260e6084,0x864081ffffffc002,0x6488607ffffffa35,0xe1a44016110802a7,0x8c161a4384860820,0x428822e024306809,0x865216608e]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x582000822400001f,0x82081ffffffc006,0x8808200006298625,0x19b42982058a2084,0x16638e66192090a2,0xa4e0a6101ffffffe,0xa896110213ffffff,0x820198658e819981,0x4210407ffffff658,0x5982201ffffffd0d,0x3ffffffe186301a8,0xfd0e2084a8d82658,0x5a6d0a6486fffff,0x640c8198e261a44,0x42c74410e3c0])) (makeCertTree certCut 5 (fields 26 36 26 [0x65001921400428e,0xffffff8199814000,0x1963a8b4218a07,0xfff8210a161e208b,0x8816a16508807fff,0x4088207ffffff628,0xbffffff649080189,0xf811922e956190a1,0x41808110a0000409,0xc004282811900186,0x5a5e0a6104ffffff,0x6487851861504208,0x598610cffffffe0e,0x839926e20430ea1])))) (RN (RN (makeCertTree certCut 5 (fields 36 0 27 [0x660e00000000e,0x620b0021c208900,0x18ea2984408b0000,0x20664820010a4,0x206438e00220410,0x1a438b0019862010,0x4302001866080002,0xea910a660500220,0xa299420800021263,0x9042200a89982100,0x64382002162101a6,0x285a790e42030019,0x96610a6205a39864,0x648c00202650,0x40a8a4194620e0])) (makeCertTree certCut 5 (fields 26 36 26 [0x6090018a260e6481,0x658b0019600006,0x2161664058399624,0x3992160664808710,0x8542088000041a28,0x2651800194298a40,0x1d946081ffffffe0,0x1ffffffe162180a,0xa0d882082a8d9842,0xfffffe0644048118,0x63866250a4186f,0xe5d94648e8190a2c,0x10]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x44a0010824000027,0x65008190a14004,0xa1bffffff6498e08,0x5b8198e061b6490,0x8a4204ffffffc000,0xffffffe0e6598a15,0x3ffffff65d042181,0x28390226a7611081,0x4081ffffffc00211,0xffffd0e6100a6482,0xfffff615824201ff,0x1100a8d609960bf,0x8662984161e21040,0x8420d408822a1820,0x53428824d8])) (makeCertTree certCut 5 (fields 26 36 26 [0xcb001922c00218e,0x63830010ecc004,0x8140021920008298,0x1821a0664000018,0x894108207ffffff0,0x82e1065058119205,0x598a000000316190,0x8b8598607ffffff8,0x20fffffff6488206,0xfff000860e856399,0x8e1509619021bfff,0x831862e0e4188851,0x10c7506218e]))))) (RN (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x800019208000057,0x60898810a158a2,0x2021e21010018824,0x410a3fffffff6608,0xa410b8598e05976,0x20fffffff6290202,0x206ffffffe8d6099,0x82021a428ea76162,0x6588407ffffff848,0xe0a64816488802a1,0x3a35926183ffffff,0x4286ffffffd82420,0x10a258e4205a3592,0x4001883984420b87,0x20a])) (makeCertTree certCut 5 (fields 36 0 26 [0x64a4000004285,0x620020e658100,0x2050020a41050000,0x30020e6205000002,0x3908608000000660,0x419da39084285a,0x6604a79086380000,0x170018e220900206,0xa999040800000044,0x21e4200a4a1c2180,0xc40830010e208288,0x5050020c62040018,0xb001822186002086,0x7206428ea7082408,0x44168]))) (RN (makeCertTree certCut 5 (fields 26 46 27 [0x10b0010e0400001d,0x43a60019800004,0x65d824201ffffffc,0x1966081001981000,0x863e06628300000d,0x8190e0d922180000,0xfff0010a3e064388,0xf002a34208207fff,0x2836610407fffff,0x16090807ffffff0,0x88088098c4381c79,0x4056488414006484,0x438d8690826026,0x494290248])) (makeCertTree certCut 5 (fields 26 46 26 [0x2056498260000024,0x60820010238004,0x61400640b0018660,0x90807ffffff4398,0xfffd924205c19976,0x31c41d8a2081fff,0x862e04628583988,0x1ffffffc0040a685,0xffffff2c41c82628,0xfffc00a25846181f,0x800a1d946601fff,0xffffe02630380992,0xe1400a0d0a4086ff,0xfffffc0060888210,0xfffc00a2584650cf,0x7000a160a650ffff,0x82])))) (RN (RN (makeCertTree certCut 5 (fields 15 36 27 [0x281250a4e105806a,0x1ffff0e0d054419,0xffff8015a8991a2,0x1ffff08340065782,0xd0c3620200181c10,0xfffe0030b831ffff,0x80ffff62885a081,0x64e8807fffd0cc4e,0xe00423c205fffe88,0x7fff65991e383fff,0xa1bfffd14c1f302,0x31fc40dfffc0043f,0xc00213a18afffe00,0xa9c427983ffffe58,0x108f])) (makeCertTree certCut 5 (fields 26 36 26 [0x62500000ec004289,0x1e438e8399208006,0xffe1e2089878823a,0x180a45844286ffff,0x20b20018c161a2,0xa8c824201ffffffc,0xea36290a1bffffff,0x820212631b858822,0x8788607ffffff439,0x5046201ffffffe95,0x4629040e0e4082a2,0x4406839061620440,0x212610e6618a2e06,0x866]))) (RN (makeCertTree certCut 5 (fields 26 36 26 [0x2850018e04000005,0x1a4381001926d904,0x60a1621850010e12,0x488207ffffff0010,0x209b4390c12a16,0xa9d962181ffffffc,0x6956190813ffffff,0x2010e42938498c2,0x4098c07ffffff869,0xd0a4201ffffffe8d,0x4870820e1e4201a0,0x6106ffffffd8a218,0x1862a1e4286a9590,0x6090c4d0a408e00])) (makeCertTree certCut 5 (fields 26 36 26 [0x380000880000438b,0x1e40850008604006,0x82400639b6288602,0x118a260c60818390,0x8d6588207ffffff8,0x4320243858199806,0xfffffc0020cc0018,0x1e4380a85922101f,0x20fffffff8808206,0x85851860e8d8219,0x1420898618e158a6,0xa7d0e418e6618e2e,0x10])))))) (RN (RN (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x1b80000148000038,0x62856490a14004,0x20bffffff8390814,0x81ffffffe8d6498,0x860400440ca1d942,0xffffffe0e608b001,0xfffffffa9d982081,0xe87088169b409920,0x210064882021a408,0xd866581ffffffe14,0x387086098e6281a4,0x4286ffffffe0e658,0x982260a420586d8a,0x2001083a18220b83,0x21a])) (makeCertTree certCut 5 (fields 26 36 26 [0x800018a2c000000,0x8440850010af1082,0x40d9042050010615,0xfffffd8820804210,0x621ba261c4286f,0xe240042048118e00,0x3902000044136518,0x814108607ffffff8,0xa4d864201ffffffd,0xd95608820fffffff,0x8c150e2204629020,0x868822e106506821,0x10e5592428e]))) (RN (makeCertTree certCut 5 (fields 26 46 27 [0x850010a2c006498,0x661b0010e00006,0xffc0021848119200,0x4006450e6082ffff,0xfffc0061820010a8,0xa150a660ffff,0x822000650380994,0x1ffffffe06640e00,0xfffffc00a5c88208,0xfffc00a15904101f,0x714a74824201fff,0x18a1192220286886,0x9641101594648581,0x4211621843612220,0x872000])) (makeCertTree certCut 5 (fields 26 36 26 [0x185001962400609b,0x4660000104250a4,0x41612610b0008262,0x6088161822008810,0x836288207ffffff8,0xa65064201ffffffe,0xe994410a1bffffff,0xa000043a1839922,0x4118607ffffff819,0x5086401ffffffe89,0xf661840e166282a3,0x169b858821bfffff,0x90c2d9243878690e,0x829946e18630e62])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x18e001842c00000b,0x16618b0018e38006,0xffc004382001026e,0x93a25842181ffff,0x824083ffffffc004,0x8790a020e420b645,0x18e8110a1a166182,0x942081ffffffe162,0x2090407ffffffa8d,0xd942201ffffffe9f,0xf8810e08006101a8,0xfea36610813fffff,0x587e1e4286fffff,0x630c82194259462,0x3687110380])) (makeCertTree certCut 5 (fields 26 36 26 [0x140010e60000013,0x1c428e8810a04000,0x214004286811982e,0x4184158641006590,0x8566088020666264,0x649a628822d8640,0x4d866081ffffffc0,0x9d8588607ffffffa,0xa36204201ffffffe,0x404870840d044082,0x42068710616084,0xc6000410e8790a2c,0x10]))) (RN (makeCertTree certCut 5 (fields 26 36 26 [0x10000000c8004389,0x8e42000011014006,0x209986105439080d,0x39080c00006b6490,0xff87086021662186,0x426936190813ffff,0xfffffc0020938418,0x106100a6c824081f,0xa35824201ffffffe,0x304648820c004201,0xe408643184158a4,0xa4e1a208e0018a29,0x4310])) (makeCertTree certCut 5 (fields 26 36 26 [0x8000000ac00650b,0x21048219400004,0x42400431b6290400,0x84198220816618,0x896108207ffffff0,0x82d8e41858790606,0x2192000000378399,0x876510e07ffffff8,0xa75082082ffffffe,0xe9d421920fffffff,0x21bffffff860860,0x42086418e169b839,0x586218e6518e2c00,0x887]))))) (RN (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x281000008400004c,0xa0018e14004,0x4020e66016610a38,0x3988061e218e8690,0x82871020220418b4,0x8210e65910160464,0x9d042081ffffffe1,0x1ffffffd882100a,0x40bffffffa6e1222,0x383ffffffe8d6488,0xfffd844203a54824,0x4205a8d064286fff,0xc00408c641842598,0x5a5d8c620fffffff,0x64a])) (makeCertTree certCut 5 (fields 36 46 26 [0x50000000003,0x210000000408500,0x6050000043050000,0x40021e4405002046,0x7108628000000658,0x41a1a91984285a,0x2085a99922200000,0x18002146409a9198,0xa790260800021a41,0x884200a59862180,0xe4083002162082a6,0x405fffffffff0018,0xc85886170d64a1c4,0x59822c00440861a9,0x845c008518a38008]))) (RN (makeCertTree certCut 5 (fields 26 36 27 [0x38e001080c000012,0x3a6291010004,0xc050e40856498208,0x29840c0040be0018,0x81ffffffc0021938,0x2250a42036250421,0xfffffd0220926288,0xffffffa8d982081f,0xffffffe894118407,0xa064381645824201,0x416162104869080,0x611981bffffff629,0x800638d8119826a7,0x18642ca6090c4])) (makeCertTree certCut 5 (fields 26 36 26 [0x18b0000108006109,0x9243820011046146,0x81606648e0010285,0x610807ffffff6488,0xffffff8711016856,0x43982068d8488207,0x1a68518e2e1a4305,0x126281ffffffc004,0xffffffd0e6180a0e,0xfffffff645822082,0xf809940e81651920,0x158f429021bfffff,0x862c0064888498e,0x10c7210650e61])))) (RN (RN (makeCertTree certCut 5 (fields 26 36 27 [0x2808790a38000025,0x42120000164006,0xffd8a42030000180,0x98a64824201ffff,0x90428e0018a08004,0x6198a20838790401,0xfffffd92438e0018,0x92410041d062081f,0xa75082201ffffffd,0x6038518e0a204301,0xffffff8518a16066,0x6290e269b409101b,0x144001023d98440c,0x4])) (makeCertTree certCut 5 (fields 26 46 26 [0x4400001721c4285,0xffffff0008210000,0x218e001974208207,0x18e428585986250a,0x11098e4385629060,0x2090807ffffff001,0x90a1bffffffc7a97,0x2761e408b0019762,0x618207ffffff0008,0x8802182180002836,0x629840e146082639,0x186ffffffe0e6604,0xb000821c00a8d8a6,0xffff661843994610,0x29d2190a73ff]))) (RN (makeCertTree certCut 5 (fields 26 36 26 [0x30e8690a04006189,0x66020000088004,0x80a0e65850019010,0x410e118420800008,0x342106010e609b4,0x431387106240044,0x858c4081ffffffc0,0x1ffffffd822180a,0x80bffffff86e1a42,0x84ffffffe8d6498,0xc14004184a64882,0x4210a1fffffff881,0xd86608e851902a8d,0x648884])) (makeCertTree certCut 5 (fields 26 36 26 [0x2006610a14002209,0x66485000820a0e4,0xc2c0041278598602,0x1192260664810010,0x814208207ffffff8,0xa351043858688209,0xfffffc00444e8210,0xffffffa6e122101f,0x83902068d4098e07,0x184ffffffd964302,0x9615846085a8d086,0x870882e182089811,0x887e1c438e]))))))))
def tab : Tabs := (1691,158,C.map (mkCut true Z),(RN (RN (RN (makeCertTree certPair 5 (fields 12 0 20 [0xc29541801040c916,0x11207107f87f9bf0,0x90769140e216d030,0x919490f99683])) (makeCertTree certPair 5 (fields 12 0 20 [0x8110d18e9cf1c78b,0xe69c410e94e9101,0x69400b31410e2102,0x49cf1528bf10]))) (RN (makeCertTree certPair 5 (fields 12 0 20 [0x400c49930791099b,0xbf1469969509901,0x29700741c08c094d,0x79b21501cf8e])) (makeCertTree certPair 5 (fields 12 0 19 [0xb316991f1608368c,0x94116911d0ef8b91,0x98e97419518d192,0x49828ed11])))) (RN (RN (makeCertTree certPair 5 (fields 12 0 20 [0xe08bd16e95103983,0x1c990d1028c78e50,0x50c49b79799648c2,0x11b114f1b487])) (makeCertTree certPair 5 (fields 12 0 20 [0xb30e783e9928720c,0x1868b28309030310,0x317914918f97917f,0xf9cf9510c491]))) (RN (makeCertTree certPair 5 (fields 12 0 20 [0x350b091997787f0e,0x87e9898798b68e00,0x19f0740b30c78c6,0x29c915f03e90])) (makeCertTree certPair 5 (fields 12 0 19 [0xc90308721448bd1b,0x3f17483095503e8,0xd1ce9bf8351b90e2,0x69848e495]))))),RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RN (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xccf0fc00000aaa,0xf00afaa0ace0ace,0x4444ff443222faaa,0x5fff500050ff5050,0xaaaaa0008f8f8888,0xcc00c000bbbbbb00,0xf000f000ccfc00f0,0xf7f35500f0f0fafa,0xff55f050ff003300,0xffff0a0a])) (makeCertTree r5 5 (fields 32 0 19 [0x40c44cc0088faaa,0xfff0aaa0c0ccccc,0x4f444f443f3f2a2a,0x8808880855ff0000,0xaeeeaeeea2ffa2a2,0xcc88cc88c0c0ffc0,0xf0cc00cce000a000,0xfafaf0f0f333a222,0xffccff00ff0cae0c,0xffffc0c0]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xf300a20000ff00,0xf0f0f000c0c0808,0x44ff444433ff0000,0x777777005500ffaa,0xaaee00cca0ecaaee,0xcc0c8808c088c088,0xf030fabad5d5c0c0,0xfaaa0000f0ff8088,0xffaaf0a0ff00f000,0xffff8888])) (makeCertTree r5 5 (fields 32 0 18 [0xa00aaaa00cc0000,0x3000f0000ccc0ccc,0x5050f0f044044404,0x88cc88cc5d5d5d00,0xb0b0b0b0aa22aa22,0xcccc4444c0ffc000,0xf0f05000ee22aaaa,0xfcccf000f444f444,0xfff0fff0ff330000])))) (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf0aafa0000cccc,0xf0affaa0c00cccc,0x44cc44cc3330fff0,0x7770777055005500,0xaaaaf0f0a000f000,0xcc00fcf0c000c888,0xf000faaacf0fc000,0xf8f8f8f8f0fc00cc,0xffaa0000ff008800,0xffff4444])) (makeCertTree r5 5 (fields 32 0 19 [0x888088800aaaaaa,0x22aa22aa0ccc0000,0x5000ff0040f040f0,0x8888f8f85d0c0000,0xafaf0000aa00eecc,0xcccc0000c0ccc0cc,0xf0f000c0eaeaaaaa,0xfc00f000f3f3a200,0xfff03330ff0f8808,0xfffff0f0]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xfc00f80044cccc,0xfcf00cc0c0c4444,0x4c444c443f003f00,0x8800888855dd0000,0xaaffa0f0a2a2a222,0xcc444444c0c0c000,0xf0a0ffaadd005500,0xfaf0aa00f222faaa,0xffafaaaaff00fff0,0xffffaaaa])) (makeCertTree r5 5 (fields 32 0 18 [0xa0acece00cc44cc,0x3030f0f00cff0c0c,0x50f000f044444c4c,0x8c8c00005f0f5000,0xbb330000aaaa0000,0xccccc400c888c888,0xf0f0aaaaeeeeaaaa,0xff000000f5f05500,0xffff00ccff33f030]))))) (RN (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf050f0000044cc,0xf00cfcc0aff0a0a,0x44cc00003300ff00,0x7070707054fc50f8,0xaaaaaa00a000a000,0xcc00ccccc0008888,0xf000f0f0cece0a0a,0xf888f888f0f0fff0,0xff88ff88ff005000,0xffff0ccc])) (makeCertTree r5 5 (fields 32 0 19 [0x4440ccc00aa00aa,0x1f005f000c4c0c4c,0x4f4f4f003fff0000,0x8888888855ff50f0,0xaf0faa00aa00aa00,0xccc00000c0cc8088,0xf0f00000e2e2aaaa,0xfaffaaaaf3f30000,0xfff00000ff0f4404,0xfffff000]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xfa00f00000fff0,0xfaf00aa0c0c0c0c,0x4c0c440033ff30f0,0x8080f0f055550000,0xaafa00f0a0f0ecfc,0xcc0ccc0cc0c08080,0xf0a0f000dccc5000,0xfaaaf222f0ffc000,0xffaaff00ff00ff00,0xffffa222])) (makeCertTree r5 5 (fields 32 0 18 [0xa0a0a0a00cc00cc,0x303070700ccccccc,0x5088508844444444,0x88ff00005f000f00,0xb3f30000aaa0aaa0,0xccccc000c4c40000,0xf0f08080eeccaa00,0xfcfcf0f0f500f500,0xffff0000ff33aa22])))) (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf0ccfc0000f0f0,0xf0c0f080c080c08,0x44f444f4333f0000,0x777770005500f5f0,0xaaaaff00a0a0f0f0,0xcc0c0c0cc000ff00,0xf000ff00cfcc0f00,0xfa00faaaf0ff0000,0xffaa3322ff00aaaa,0xffff5050])) (makeCertTree r5 5 (fields 32 0 19 [0x8cc08cc00aaf0fa,0x22f2aafa0ccc0888,0x505050504400cccc,0x88cc00005d5d0000,0xafff0000aa00ff00,0xcccc0c0cc0f000f0,0xf0f03030eaeaeaea,0xfc0c0c0cf3f3f000,0xfff0aaa0ff0fc000,0xfffff500]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xff00f00088aaaa,0xfff04440c0caeae,0x4c4c44443f330000,0x8800cccc55dd5000,0xae0cae0ca2a2aaaa,0xcc880000c0c0cccc,0xf0c0f000dd55cc00,0xfaf0fafaf300fbaa,0xffc0c0c0ff0c0c0c,0xffffbb00])) (makeCertTree r5 5 (fields 32 0 18 [0xaaa000000ccaaee,0x30f030f00f000f00,0x50ff00004444cccc,0x8ccc8ccc5f550000,0xbbbb0000aaaa0a0a,0xcccccccccc008800,0xf0f0f000f0005000,0xff000c00f5f5f500,0xffff0444ff505050])))))) (RN (RN (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf000f000000ccc,0xf00cf000aff0000,0x444c444c33007700,0x7030703054cc5000,0xaaaaa0a08fff8888,0xcc00cc00bbffaaaa,0xf000f0a0ce0ace0a,0xf800f800f0f0ff00,0xff888888ff004400,0xffff0c0c])) (makeCertTree r5 5 (fields 32 0 19 [0x444044400a0aaaa,0x10f050f00c0cff0c,0x4f4f44443f3f3f00,0x8888000055ff5000,0xaf00af00aa00a000,0xcc8c8888c0cc0000,0xf0ccf0cce0e0a0a0,0xfafafaaaf3a2f3a2,0xffccff88ff0f0000,0xffffcc00]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xf800f80000ffaa,0xf0fff000c0c0c00,0x4c0c000033ff22aa,0x7f3f55005550fff0,0xaaeeaaaaa0f0a0f0,0xcc0cc000c0c00000,0xf080f080dc50dc50,0xfaaaf000f0ffa0aa,0xffaafaaaff00f0f0,0xffffa0f0])) (makeCertTree r5 5 (fields 32 0 18 [0xa00ff0000cc0088,0x303030f00cccaeee,0x5050ff5044440000,0x88f888f85ddd0ccc,0xb0ffb0b0aa22aaaa,0xcccc8888c0ffc0c0,0xf0f05050eeaacc00,0xfcf0cc00f4f44444,0xfff3ffa2ff335010])))) (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf0c0f00000f000,0xf0c0f000c00ff00,0x44cc4ccc33330000,0x777700005500ddcc,0xaaaafafaa0a0aaaa,0xcc0c0000c000cccc,0xf000fccccf0fcc00,0xfa00f000f0fca0ec,0xffaa0f0aff00aa00,0xffff5000])) (makeCertTree r5 5 (fields 32 0 19 [0x8880ccc00aaccee,0x22aaaaaa0ccc0444,0x5050500044004444,0x8888ff885d0c5d0c,0xafafaf00aa00faf0,0xcccc00ccc0eac0ea,0xf0f000f0eaeac0c0,0xfc00f800f3f3a2a2,0xfff05550ff0faa0a,0xfffff300]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xff000000888888,0xfff00000c0c4c4c,0x4c4c0c0c3f2a3f2a,0x8800aaaa55dd00cc,0xaaffaaaaa2a2a2a2,0xcc44cc44c0c0c0c0,0xf0aaf0aadd550000,0xfaf0aaaaf300f300,0xffbbaaaaff0a0a0a,0xffffaf00])) (makeCertTree r5 5 (fields 32 0 18 [0xa0aff0a00cc88cc,0x307030700eee0aaa,0x50f050504444cc44,0x8c8c8c8c5f0f5500,0xbbb0bbb0aaaa00aa,0xcccccc00cc000000,0xf0f0c000f0000000,0xff000a00f5f50000,0xffff00f0ff444444]))))) (RN (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf0a0f00000aaaa,0xf00ff000c000ccc,0x44cc44443322ffaa,0x7700770055005000,0xaaaaaaaaa000aaaa,0xcc00eeaac000c000,0xf000fa00cf000f00,0xf8f88888f0fa00aa,0xffa2a2a2ff005500,0xffff0f00])) (makeCertTree r5 5 (fields 32 0 19 [0x808cccc00aa0aaa,0x2222aaaa0cae0cae,0x500050004040cccc,0x8888cccc5c0c5c0c,0xafaa0f00aa00aaaa,0xccc0ccc0c0ccc000,0xf0f00050eac0eac0,0xfbf3aa00f3f35100,0xfff000f0ff0f5000,0xfffff030]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xfc00f0000ccccc,0xfcf00000c0c0ccc,0x4c0c4c0c3b3b0000,0x80c0cccc555f0000,0xaaff0000a222a222,0xcc440000c0c08888,0xf0a0f0a0dcdc5050,0xfaaafaaaf0fff000,0xffaaffaaff00ffaa,0xffffaa00])) (makeCertTree r5 5 (fields 32 0 18 [0xa0a0aaa00cc0ccc,0x3030f0300cff0000,0x50dc50dc444444cc,0x88ff88885f0f0000,0xbb00bb00aaa0fff0,0xccccc0c0c4c4c4c4,0xf0f0a0a0eeccaaaa,0xfcfcf8f8f555f000,0xffff00aaff33f000])))) (RN (RN (makeCertTree r5 5 (fields 32 0 19 [0xf0f0f00000faaa,0xf0f00000c0c0000,0x44ff000033bb0000,0x777770705500ff00,0xaaaaffaaa0aaa0aa,0xcc0c4404c080c080,0xf030f030d5c0d5c0,0xfa22fa22f0ff5000,0xffaaaaaaff00c000,0xffff5500])) (makeCertTree r5 5 (fields 32 0 19 [0xa000aaa00c0cccc,0x2a2a2a2a0ccc0c0c,0x5050dcdc4400ff00,0x88cc88885d5d0c0c,0xafffaaaaaa0aa000,0xcccc0cccc0ff0000,0xf0f04040ee00aa00,0xfc0cfc0cf3f3f300,0xfff0f0f0ff0ff000,0xffffff00]))) (RN (makeCertTree r5 5 (fields 32 0 19 [0xfff0f00088cccc,0xfff08880c0ccc0c,0x4f004f003f3f0000,0x8800ff0055f500f0,0xaeae0c0ca2ffa222,0xcc888888c0c0eaea,0xf0c0f080ddcc5500,0xfaf2aa22f3330000,0xffc0ffc0ff0c5d0c,0xffffc000])) (makeCertTree r5 5 (fields 32 0 18 [0xaaa0aaa00cccccc,0x30f0bafa0f005f00,0x50ff50004444f4f4,0x8f888f885f550f00,0xbbbbb0b0aaaa2222,0xccee00aacc008888,0xf0f0f0f0f000a000,0xff000f00f777f000,0xffff0888ff550000])))))))
def shared : List Nat := (List.range 158).map Nat.succ
def D3 : BTree StP := BL []
theorem I3 : LevelNT true T 3 D3 := levelEmpty
def g4x0 := groupsOf bank shared 5 (fields 7 11 38 [0x5472f1026ffb4005,0x8564f9ff0069fc00,0xa7f648ade4081fc0,0xfacc444417f00163,0xccb27cfc527f0414,0x47ffac9f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4x0 : K true T tab 3 D3 g4x0 = true := rfl
def D4 : BTree StP := (BL g4x0)
theorem I4 : LevelNT true T 4 D4 := (LL B good I3 h4x0)
def g5x0 := groupsOf bank shared 9 (fields 8 10 84 [0x3034585be43f0006,0x9a225b6458670206,0x2f20006487fdd5ff,0x2f202067b1f14188,0x10628b5306a0f1d8,0xd50d04889ac14ff0,0x89ac14ff060524ff,0x53fe34248bbd3534,0x51093fc0419ebff4,0x1bbbff303a114b,0x6303634225b093fc,0x898d8896c24ff010,0x2d15])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x0 : K true T tab 4 D4 g5x0 = true := rfl
def g5x1 := groupsOf bank shared 5 (fields 8 10 46 [0x7c899812ff070106,0x2795801060abfdec,0xc041a33ff7b415b5,0x48ffcc12d05b28db,0xff304b46b7c20205,0x814ff03055fffca9,0x2a26355ec7c9d9])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x1 : K true T tab 4 D4 g5x1 = true := rfl
def g5x2 := groupsOf bank shared 9 (fields 8 11 85 [0x1f7d7f3769040006,0x9a225b47af2d0206,0x8f79a008319effab,0x80c18087fa425a5a,0x10bfe68896d4a1d2,0x1cb580106081ffbe,0x8342eff4a494b5,0x5c7f9da5a5a8e5ac,0x2d18dc7ed9b4041a,0x11027fe040d4fbfd,0x7ff805ff6436225b,0xa644b6093fc0c157,0x364ff4e2bdfe8e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x2 : K true T tab 4 D4 g5x2 = true := rfl
def g5x3 := groupsOf bank shared 4 (fields 7 10 35 [0xd59836c65fefc006,0x67d16c093fef0219,0x61120bf810cd1fff,0x6527f021807b3e8b,0x1eeff0391aa2b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x3 : K true T tab 4 D4 g5x3 = true := rfl
def g5x4 := groupsOf bank shared 10 (fields 8 9 88 [0x931f7d7fa0040006,0x3e58a209ff1b0006,0x995c0bfe3e000d26,0xf5fd6928001a4c7c,0x728ca16000186269,0x888215b40818c12e,0x6818348ffc007cb1,0x87f801411a5a8db3,0x4b6c582040d47ff0,0x831ebfe43fef63e4,0x7fc98f9631107900,0x44b62810ff0006ee,0xf63e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x4 : K true T tab 4 D4 g5x4 = true := rfl
def g5x5 := groupsOf bank shared 7 (fields 8 10 66 [0x7c896c14ff100006,0x9d5af0e8b41015ec,0x14aec9ff52543fc,0x2a7fe689d9ead9c1,0x6ca56d02060113b6,0x41802ff00582341,0xabfd3cb1059aadb4,0x4bb61749a901060,0x5b093fc001b24ff3,0x7d0c1f22])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x5 : K true T tab 4 D4 g5x5 = true := rfl
def g5x6 := groupsOf bank shared 2 (fields 8 10 17 [0x304b853117f20006,0x304b2f1c82f20106,0x394ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x6 : K true T tab 4 D4 g5x6 = true := rfl
def g5x7 := groupsOf bank shared 4 (fields 8 11 34 [0x9a225b47c21a0006,0x486a2c51d84b0106,0x14619df80034c7ff,0x12da9e80102bd8f9,0x6bbfc02ffbb9])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x7 : K true T tab 4 D4 g5x7 = true := rfl
def g5x8 := groupsOf bank shared 7 (fields 8 11 67 [0x934b51cb46120006,0x1932225bf62d0506,0xa2078ffa500dff00,0xa4d2d4446e960001,0xe68896d49a99c0c1,0x8974000d7c60697f,0x5e4060cb0463e45,0x8242d6af63e1247,0xfab32226b029fe04,0x551f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x8 : K true T tab 4 D4 g5x8 = true := rfl
def g5x9 := groupsOf bank shared 7 (fields 9 10 70 [0xa68445b798c00605,0xd944801816dd496b,0x405648a3009a1399,0xd6ba68fa7f2a1400,0x96cc8672c0040c2,0xa9bc02064cffe7b2,0x2e7fff1812c82ba2,0x50fc1c111b224070,0x974a69e002866bc,0xe9000c87c3f9180c,0xc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x9 : K true T tab 4 D4 g5x9 = true := rfl
def g5x10 := groupsOf bank shared 9 (fields 8 11 83 [0x32225b70862d0206,0x5b64754a0206ab00,0xc0083260ff009a22,0xa187fa4262528e5a,0xd2d2e08fd19b4041,0xa2313cda000c957f,0x970500e4000c9696,0x44d6ad7a060c6096,0x9effe83abfe3134,0xbd8f9135a1688103,0x9fe000c11bfd5eff,0x6f0c1b265b04])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x10 : K true T tab 4 D4 g5x10 = true := rfl
def g5x11 := groupsOf bank shared 4 (fields 8 10 39 [0x9a3e3f70694a0206,0x2767c84a0405c100,0x699bfc07c481ff9a,0xf891f226ca56d020,0xe0a05c400194123f,0xc12d2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x11 : K true T tab 4 D4 g5x11 = true := rfl
def g5x12 := groupsOf bank shared 5 (fields 8 9 44 [0x4b4b51b639340106,0x966b17945e0006c8,0x415ba3136d000630,0x1f225b55ce02064b,0xc80418f5ff21ff7b,0x43fcac812d44c7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x12 : K true T tab 4 D4 g5x12 = true := rfl
def g5x13 := groupsOf bank shared 2 (fields 9 10 23 [0x90cae7d3fa900205,0x888b72304017a2ff,0xadc8e3c026224b27,0x5d785])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x13 : K true T tab 4 D4 g5x13 = true := rfl
def g5x14 := groupsOf bank shared 5 (fields 8 11 48 [0xa79a533abb580205,0x898c1b78083509ff,0xfc8041a33ffa5a5a,0xc0c1aa4c1a8b1ac5,0x963e58a24400bf,0xc62027fe040c8f90,0x1dcff0058231f2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x14 : K true T tab 4 D4 g5x14 = true := rfl
def g5x15 := groupsOf bank shared 6 (fields 8 10 61 [0xab308ca29d3f0405,0x65280c1818fdffa1,0xf63bfc013d2cf8ff,0x16d1e1160081b64f,0xd10106a1ffeacc23,0x1815ff7b1f228c21,0xacc1a88a305b7004,0xf1b226b053fc1016,0x83fe55ff2fb47])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5x15 : K true T tab 4 D4 g5x15 = true := rfl
def D5 : BTree StP := (BN (BN (BN (BN (BL g5x0) (BL g5x8)) (BN (BL g5x4) (BL g5x12))) (BN (BN (BL g5x2) (BL g5x10)) (BN (BL g5x6) (BL g5x14)))) (BN (BN (BN (BL g5x1) (BL g5x9)) (BN (BL g5x5) (BL g5x13))) (BN (BN (BL g5x3) (BL g5x11)) (BN (BL g5x7) (BL g5x15)))))
theorem I5 : LevelNT true T 5 D5 := (LN (LN (LN (LN (LL B good I4 h5x0) (LL B good I4 h5x8)) (LN (LL B good I4 h5x4) (LL B good I4 h5x12))) (LN (LN (LL B good I4 h5x2) (LL B good I4 h5x10)) (LN (LL B good I4 h5x6) (LL B good I4 h5x14)))) (LN (LN (LN (LL B good I4 h5x1) (LL B good I4 h5x9)) (LN (LL B good I4 h5x5) (LL B good I4 h5x13))) (LN (LN (LL B good I4 h5x3) (LL B good I4 h5x11)) (LN (LL B good I4 h5x7) (LL B good I4 h5x15)))))
def g6x0 := groupsOf bank shared 8 (fields 8 9 110 [0x304b4656cd560906,0x179e785112510b8,0x232851cb5805078c,0xfef4ff4a4dc8304b,0x6889aeb19c0c16d7,0xc43794101c8092ae,0xfc5324012c7cb144,0x5a4b2107902030e7,0xcce91ff2f0e7f982,0x6609682f21bf0080,0x858377ffe91ff659,0xc0304b460f47127f,0x9d53e0464607181f,0x6c49fe0a0cadff1d,0x4bfc1a7c816c7c89,0x5feb0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x0 : K true T tab 5 D5 g6x0 = true := rfl
def g6x1 := groupsOf bank shared 6 (fields 8 10 82 [0x831f225bf62d0206,0x415bb46f0c06c5e0,0x588c0bffc800304b,0x1c4c07f22c48100b,0xc0ac81056cc7c810,0x1806ff0b3ff9c00,0x7b1f223b30053fc1,0x24ff030784b133af,0x9ffcc0ac807c896c,0x93fc1c1ac5ff812,0x2704b0302b20415b,0x703fc32c441ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x1 : K true T tab 5 D5 g6x1 = true := rfl
def g6x2 := groupsOf bank shared 13 (fields 9 9 168 [0x87c5453848680e06,0x95e41fff3d48b43d,0x6518406c0c063b01,0x50b8a46f21191249,0x594596580101a596,0x78080707b4476102,0xfc30258c0225b629,0xbc3380c0e03de4fa,0x17468606602088b6,0x96c22a5368180ece,0x5ec2c5b450307b20,0x47f398140ea1ffc2,0x2b7000604b0f8b10,0xb500a07e97ffc60,0x39943025904b64e0,0x240503cdfbdffa60,0x1091ec3e220518a,0x2018c741ffa394d,0xa80604b11878cb19,0x6460303350226cff,0x21e731ec3e221b09,0xb208b05f2303019d,0xdae9a21a0cae0604,0xc8924128cb406055,0x214485c0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x2 : K true T tab 5 D5 g6x2 = true := rfl
def g6x3 := groupsOf bank shared 5 (fields 8 10 58 [0x4b9c1a5ea7040207,0x4030798ffc7fff30,0x6d1303b10415bef3,0x56f90fc141d4aff4,0x4bfc67f8c0ec410,0x250960041d3affb0,0x4053fffcc0ec4272,0xc00e04d05ac14ff0,0x3a8ff4e423f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x3 : K true T tab 5 D5 g6x3 = true := rfl
def g6x4 := groupsOf bank shared 6 (fields 8 10 77 [0x304b9c76931a0406,0xfc141facff8355c0,0xcf40c048e5056f90,0x6580606a87fce6b1,0xffcb6ff304b9c854,0x5804065aa5371e2d,0x4c36c8384b4b51cb,0xa1572d60101f6aff,0x2affd0b34c12c7c,0x464294424ff0307d,0x5a7c01ec7c2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x4 : K true T tab 5 D5 g6x4 = true := rfl
def g6x5 := groupsOf bank shared 14 (fields 8 10 179 [0x4b415bb666070306,0xfc78141b817dffc8,0xd1f9f7b1f225b01b,0xd7f5a4a040634a71,0x153fe9006ff306a7,0x8c5b1fba4a050623,0x18b1ffa9f22adb30,0x98c1a910e7652810,0x94a04062b3fc049b,0x8ff55b0306a2b52d,0x54d94a05069cffcf,0x6417ff5db0306a29,0x70896f652810180b,0x7060b3fd76c00159,0x69f3763225bd94a0,0x41ae005ff2c24a56,0x67cd594896f65281,0x1818e3ff223fd544,0xfb1cc1a8896de2ac,0x194eff40bfc8744,0x304c1a8896d434c1,0x5b093fc181887451,0xbc86ff9f302a2141,0xb093fc141b2055f4,0xe340fff210f4b415,0x1c58eff007f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x5 : K true T tab 5 D5 g6x5 = true := rfl
def g6x6 := groupsOf bank shared 14 (fields 9 10 177 [0x904b6e41d8100207,0xd40040181d4a4825,0xe3e520c0961f3e9f,0xb11aa956470281ae,0x57fc920f9ab2c604,0x96ce05f2a0040f1,0x6cb00303d64604b2,0x6f9c1812c9651580,0x450b3980c0e307ff,0xda41ffc601f1607c,0x2c31081e40503e39,0x378d83eac1812c3e,0x8a04682790100de0,0x80c120b2d4003025,0x302580c7c6c8902,0x6092dc589a043640,0x1918180c1fffd412,0xd0657030259184a3,0x6e4603031f36ad10,0xcccc4f8c0962d0a1,0xd0f888b7230181d,0x181ddbc95c8c07c,0xc0402b0f888b723,0x4b7230381898dd7b,0xc0f00ae0603e0690,0x443bffda86])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x6 : K true T tab 5 D5 g6x6 = true := rfl
def g6x7 := groupsOf bank shared 6 (fields 9 9 84 [0x12c825b5a9b81006,0x470968c0404cc818,0x45b08c481006c0a1,0x60b8815e00119dc4,0x64480c0647568300,0x38110c1812c36263,0x260403707ff1e7a0,0x15793c581f111ae,0xd902460203164c8,0x8200cf1521ec3e22,0x5e2301e03c825b91,0x7ff5d074a2018c03,0x7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x7 : K true T tab 5 D5 g6x7 = true := rfl
def g6x8 := groupsOf bank shared 16 (fields 9 9 201 [0x8044ba6080c0607,0x80f3e497fe523025,0x61f1116e220e0200,0x187010080707a952,0xfa9c00930f888b61,0x6e3e040181ef235f,0xfe09731ec240d111,0xbc140485a0503da3,0xffd0004b24d088b6,0xe85a0403c4ffe0a,0x556004d088b67026,0x6bc1d0b408075852,0x51009644f25888b,0x9ed2c2e1f8140ff,0x89cab15ac74604b2,0x445b08b20940603f,0x791fa8540000c268,0x1316db24a0181985,0xc0b330436c6066,0xc5ad709088b69b44,0x2ba0b2b80c0665ff,0xdaa476d8a31812c8,0xa302add01819d0b,0x1c1dff03a90604b2,0x96412205c3509030,0xc5e5903fea8000c0,0xf888cd180201b0e,0x8198cd78b0009e2c,0x8a6280f888b72301,0x51ff85b8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x8 : K true T tab 5 D5 g6x8 = true := rfl
def g6x9 := groupsOf bank shared 10 (fields 9 10 137 [0x12c825b778d00607,0xc080712eb71c0818,0x8081812c825b720f,0xa2c01c0f4609d9ec,0x3800307b2096c22b,0x37c9ff0a91c04115,0xc0d4272b2f0ce050,0x1007759b432b2000,0x301408c825b5b1b4,0xff8f8b96e03ac800,0x36081e40603de889,0x87628000c1ec3e22,0x4480c0622bfecd5d,0xca0cb1809c484136,0xc08064e0254c5d7f,0xaea44048445b0844,0x22dc8c08063f1f80,0xe0544cb437864242,0xd46a222dc8c0a067,0x1f4338194000180])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x9 : K true T tab 5 D5 g6x9 = true := rfl
def g6x10 := groupsOf bank shared 6 (fields 8 9 73 [0x6a96a209ff1b0306,0x245a0a0e81476a8c,0xfe274230f682b7c8,0x71f8183bddf3fcd7,0x528025a08528db1,0xf9628db0aac0203a,0x2069c7fd38be7258,0x6322e9682d813ff0,0x5056c49fe0a0dc1a,0xffc608a9800c0e84,0x66])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x10 : K true T tab 5 D5 g6x10 = true := rfl
def g6x11 := groupsOf bank shared 1 (fields 8 11 12 [0xd931d10824ff0307,0x22d7fed5e18258])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x11 : K true T tab 5 D5 g6x11 = true := rfl
def g6x12 := groupsOf bank shared 6 (fields 8 10 76 [0x6a225bd943070407,0x101a1eff155be630,0xfc02694cab2cacb4,0xcfc081dedff61037,0xbfc0060c2316f642,0x4b4b51cb58040703,0x5060697c8001230,0x23d4304b5d3f26fd,0xf0507317fc8fff17,0x1ec7c5038294424f,0x2943c8ad40])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x12 : K true T tab 5 D5 g6x12 = true := rfl
def g6x13 := groupsOf bank shared 4 (fields 8 10 51 [0x304bac709f040306,0x80207077fe5effa7,0x6c804304b415bcb5,0x84b415b53d007063,0xdabff5ba82b0f9f4,0x1f226c04ffc1818c,0xff141356ab000e7b,0xe])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x13 : K true T tab 5 D5 g6x13 = true := rfl
def g6x14 := groupsOf bank shared 4 (fields 8 11 55 [0x306a7d9437580406,0xc0283cfaff273ed7,0xe718091ca5a8e5a,0x1176203839130832,0x911548018258f964,0xffc101c1c057fc98,0x3ef63e083c14c404,0xa70a3fec5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x14 : K true T tab 5 D5 g6x14 = true := rfl
def g6x15 := groupsOf bank shared 18 (fields 8 10 230 [0x7c896c12ff120307,0x7055dffe3a9421ec,0x214cb7b4667f1210,0xc10185a5509ffa72,0xe7fc8c36316f90f,0x2d600c1d308958ff,0xf037fc8c35a8896f,0x4c6703078effc86f,0x5fff00306a228c3f,0x896c965d9c0c1eae,0x307710dfff1cc1a8,0x6306a222239bc670,0x6703077cffc1effe,0xa1ff302842225bbc,0x896cc7c8101ec18c,0x187070327c8c35a8,0x30d8c5b2100ffc18,0xbfd03ff1c4441ab2,0x1089b013ff030684,0x6058fbfdcebdec6c,0x800c12d199814ff0,0x4051fbfc70280f4,0x3748c12d197c1bff,0xc24ff06063dbfc30,0x3fe86acc1a889303,0xfc141a29ff974809,0x1a034471f225b093,0xc24ff0407ea1ecc0,0xb680060c0d0d8896,0x6c24ff030676ffd4,0x1924eed08c6d7089,0xf4c1c255b093fc2c,0x8a40420dcb42aff2,0x25263fcd9af1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x15 : K true T tab 5 D5 g6x15 = true := rfl
def g6x16 := groupsOf bank shared 13 (fields 9 10 173 [0x88b61a828100a07,0xb5265328655c3035,0x432096e121a0401,0xc152f9a4e27eaf07,0xb8207c10061effe3,0x7c48e6ae2412c825,0xfc08076492d3f4fe,0x301c0c8445b720,0x9401039823affdbc,0xff18230b6702308c,0x5b5b08c9403038c9,0x3a62d7561807cda,0xc0d4222db609606,0xfff55d007574000c,0xc92533fa900c0605,0x21d6f017a2a21812,0xb2096cf2aa0181b5,0x4038c7ff7a304604,0x80e064222d9c1660,0xc80a065c22d68001,0x12ca1812cb44218b,0xb8c0100ca011008,0x5481eb03025924a6,0xd8445b918180d2f,0x9b7ff1441000301a,0x22479ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x16 : K true T tab 5 D5 g6x16 = true := rfl
def g6x17 := groupsOf bank shared 5 (fields 8 10 68 [0x7b1f2756f62d0506,0x1c1809ff9823b200,0x7c004a6889b32128,0x50721ffe389f8006,0x6f0c1f225bcb580,0x1f203075c099630b,0x9a0006f0c1f225b3,0x888610c24ff06061,0x8bffc872566d0c1a,0xbf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x17 : K true T tab 5 D5 g6x17 = true := rfl
def g6x18 := groupsOf bank shared 14 (fields 9 10 195 [0x888d8a53500c0a07,0x80a0166e8a907b0f,0x61f1395a14190401,0x34b830281608294f,0xdaf0503f0101c48f,0x240c629c060608c2,0x3025918ceca240,0x302332050a113ae0,0xd5f1600a062affe,0xfffc050ed3d904b6,0x2d8462407031754c,0x8ec189f001a06422,0x8a3230201ed4022c,0x8c8000c0962f0902,0x451918100e15fff4,0xfd2320604b100841,0xa28c8c0a0799065f,0x8095c372207c440,0x8c8c0807067feba1,0x3542352307c440a2,0x46460503d57ff010,0xfe00251243e22051,0x460603b4012010ab,0x1d92c3e2205146,0x7bd468020cffd5c,0x1e87c44042bc8c0a,0x58e7bc1a7fc0056,0x87c44042bc8c0807,0xa296a269a3224])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x18 : K true T tab 5 D5 g6x18 = true := rfl
def g6x19 := groupsOf bank shared 5 (fields 8 10 69 [0x304b415bca590b06,0x181831ff019d36c8,0xeb10181c0a8f476c,0x72900038c12c7c8a,0x4ff040614bfc9c05,0xe8000c074b905ac1,0xac14ff04055b3fc4,0x1ffec33364dd2d05,0x838896c24ff0307b,0x30013fe8cc0492])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x19 : K true T tab 5 D5 g6x19 = true := rfl
def g6x20 := groupsOf bank shared 12 (fields 8 10 171 [0x7b1f7d7fa0040806,0xcbffd289a03ea400,0x1cb4612040722bfd,0xcf896ff007b1f2c5,0x225bec370407a4bf,0x7057c58b96f0c1f,0x304b4b516d5e5803,0xd0507e3bffe025ff,0x5004b410a5170466,0x4076c7fc12ffd0e,0x4b1f2c5131856d,0xf2d8201988ff06c8,0xa3a7ff54c12d55e0,0x1c7c85ff7a1b65b,0xcc12c7c881ad3101,0x883c8141ab479028,0x7fcdb2c01ec7cb18,0x7037fc141a02ff05,0x8b42dff304c405b1,0xeff0a06b83fe6db,0x6d4b68c131016c58,0xcdeff4932003fece,0x2a5b093fc241ada6,0x22b0b2bc8304b17,0x1a51ff6010])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x20 : K true T tab 5 D5 g6x20 = true := rfl
def g6x21 := groupsOf bank shared 4 (fields 8 11 47 [0x381341bac1030306,0xc1015a77f908ff9f,0x1740649282d6053f,0x25b049fe0c0dfade,0xb86139f00304e1c2,0x912d824ff020754e,0x3027f801116960f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x21 : K true T tab 5 D5 g6x21 = true := rfl
def g6x22 := groupsOf bank shared 7 (fields 9 10 96 [0xc8445b9000c0806,0x81fb8ffa58189f1c,0x6a162096df62802,0xd24fff244667d38c,0x45b381a43a2d0181,0xd0281c2cab002684,0x13c96222db643a2,0xb40407f80e0250c0,0xfe3025904b643399,0xa22b7c0140e06bff,0x2112a4604b0f8b0,0x2096e460b0308606,0xe1c4835ce05c324b,0x2d8011a1fcb83700])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x22 : K true T tab 5 D5 g6x22 = true := rfl
def g6x23 := groupsOf bank shared 11 (fields 8 10 155 [0xac225bbc3a2d0706,0x5bfcb6ff3b09ab00,0x9aeed60101996ff1,0xc1cbc4e9c01ec7c8,0xc12c6c996f2d601,0x81cffbc04fcb5971,0x60c131016f2d601,0x670507fe01ae840,0xb8304b4656b66d06,0x181835ff4d102610,0x56bdec7c89ad82cc,0xb0407052d7fdf441,0xf00304b41751717d,0x2018c3ff10bfd19f,0x300f3c466704ffc,0xd407a7affc927b80,0xa1ac14ff0305277f,0x60628bfc06cdec64,0x5509c7c896c24ff0,0x66d7fc945d21a69,0xc12c6c996c24ff08,0x4fcb4ac409832f0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x23 : K true T tab 5 D5 g6x23 = true := rfl
def g6x24 := groupsOf bank shared 12 (fields 8 10 170 [0x225b11a569040507,0xcbfe2434ffef001f,0xc415bb669040307b,0x80c1d396fffc81f2,0x931f220a5104bfc4,0xfc480c1fc6ffa000,0x9cc7b1f22045704b,0xb11a5234a05076ec,0xcff4f4807e29a225,0xcb12d472d60201c2,0xbff34dca71000c07,0x5b4ad90806272221,0x23ff6e06e7304b41,0xf06070c613fd21c0,0x5ec7c88e4884413f,0x720bfef922901ba,0x7c8829444413ff04,0xcd7ff0affe80024c,0x2204571104ffc181,0x4fc44ffaacc7b1f,0xa275b093fc181cb0,0xc57ff21a8301f2c1,0x24ff0607573d3e3f,0x600004bcd459056c,0x3c138ff803fc8f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x24 : K true T tab 5 D5 g6x24 = true := rfl
def g6x25 := groupsOf bank shared 8 (fields 9 9 100 [0x904b6e4128680607,0x80f56ffe1400183d,0x67b0f888b7090d00,0xb8406c0c07022c01,0x6e2c00183d87c445,0x2cb00503e772e403,0xd0f0c0c0964b28b,0xcb2c0100f30157a0,0x1f338303025914ae,0x810a6d0201c7c03,0xb61ff001ec3e2236,0x25b5b1b40a06c601,0x3ca8581ca41f12c8,0xd0342a5b918080b2,0x2a64])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x25 : K true T tab 5 D5 g6x25 = true := rfl
def g6x26 := groupsOf bank shared 12 (fields 9 10 160 [0x86c445b848680a06,0xc0d191a40028a03f,0x5f0e104b7090d00,0xb6c9281006138116,0x44450cbc18148745,0x2818380fffee6be3,0xd8964b288c50a6d0,0x100fac7fc200a0aa,0x601f16104f696368,0x806390183f5affc,0x9f3d87c445b2b334,0x103c80c06a7c440c,0xb6092cb44048446c,0xc8c0a071cffe18e1,0x8004826078440a28,0xc080731bfed929f5,0x6302607844042bc8,0xb9180c0e13f19a54,0xae4604a0e010445,0x96e4606033bdff3,0x19101a5109c124b2,0x825b9181c0ccf211,0x481b05550240612c,0x224617feac])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x26 : K true T tab 5 D5 g6x26 = true := rfl
def g6x27 := groupsOf bank shared 2 (fields 8 9 30 [0xc1f225be0430507,0xabffa204ff26ba6f,0xc12d056ceba42018,0xf81608c06bfc735c,0xeed7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x27 : K true T tab 5 D5 g6x27 = true := rfl
def g6x28 := groupsOf bank shared 5 (fields 8 11 71 [0x4b415b9e63220407,0x48344bff6e0fae30,0xc001825a333e4250,0xd7f982364145093d,0xd2d46d855601418d,0x7fe4e3ff1320012,0x4b4755cb5805064,0x342dff989ff26bd3,0xe968cac093fc1c19,0x213ffea8ccbbe520,0x7bff4d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x28 : K true T tab 5 D5 g6x28 = true := rfl
def g6x29 := groupsOf bank shared 8 (fields 8 10 110 [0x4b415bcb51070507,0x4053fa8799cc830,0x114dff415b3eb72e,0x639340607bdb6bfc,0x8ffc800304b415bb,0x7612c101e8664e02,0x502ffcc12c05294,0x5b11c25005067706,0x60c31079f009a22,0xff306a225b4ed504,0xf08060fbfe6c9c06,0xc010d5c896c4413f,0xd5bfe5018ec2c067,0xc12d551c24ff0806,0x4ff4619030a7fc38,0x1f3fd58262])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x29 : K true T tab 5 D5 g6x29 = true := rfl
def g6x30 := groupsOf bank shared 7 (fields 9 10 101 [0x96ce046348100407,0x8080e4b7fddc4b20,0x604b19860a3060e,0x211529b40a070574,0x20b3b8001f11028a,0xb569d80e06a5ffef,0x6864730b1812c825,0x2db00b0311a54231,0xc281cd0c096412d9,0x6b01020b0a424006,0x20f4d713040185a,0xb49300a6c800604b,0xc8c0e0616ffeec7e,0x839281b81c96412d,0x2306505fb11])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x30 : K true T tab 5 D5 g6x30 = true := rfl
def g6x31 := groupsOf bank shared 10 (fields 8 10 131 [0x7b9c7f831d040706,0x7fc28ff0d7fcaaff,0x68141df431ff4c0d,0x97b1b04225b02bfc,0x80c1925fbff2bd2b,0xb97b1b265b02bfc6,0x225bf62d04064e22,0x30667d8a7007f1b,0x51fa304b9c267588,0x6c9aeb10101a14ff,0x14181cd02f8cc12c,0x4e9e4c7c896d4f40,0x4201849ffc63fe4d,0xbe801ec7c896d4b4,0xc0c1bc02d7421886,0xb97b1b261d3e093f,0x896c24ff08064e22,0x1ffdb4ea84bd4864,0x34ff12ba880])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x31 : K true T tab 5 D5 g6x31 = true := rfl
def g6x32 := groupsOf bank shared 6 (fields 9 9 82 [0x6c9651768d80607,0x80ff0ffb8dda3018,0x4b0d898b6b63680,0x790180d8c0e7fc6,0x149f663025928c62,0x9e405038c7109a4,0x6a001812c3e04142,0x803818edff09059,0xa52c604b2096c37,0x1a5604677fe023d,0xc500825904b72304,0x787abc888c09243c,0x1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x32 : K true T tab 5 D5 g6x32 = true := rfl
def g6x33 := groupsOf bank shared 5 (fields 9 10 60 [0x9041451808880607,0x1917067fe883025,0x606a3ea14a84a02,0x4710281eee4a27a8,0x3000c09641051456,0x30201922ffa2c034,0x3c14606a11140172,0xdc8c0406f01adff1,0x64d318050ac222])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x33 : K true T tab 5 D5 g6x33 = true := rfl
def g6x34 := groupsOf bank shared 19 (fields 8 11 256 [0x4b4b51cb53050307,0x819177f810ffce30,0x6b9ed056c7fa8681,0x6177fe0abffd0a4b,0x8f912d805ff1f070,0xfc257f8c19528049,0x193f030739bfe44f,0xf87fa5304b4b51cb,0x4b1a275be43f0307,0x7028317821ffd030,0xfc1d01835112deaa,0xb0080e8e7fc17ffa,0x39a609696a35640,0x5b58050765fff7c,0x816ff00304b4b517,0xcd60101d73ffb02d,0x60e780c12d2d4462,0x81b96b0080e5f3ff,0xc8520f3a26096968,0x909696a396b00e0,0xff3fffe886a5f620,0x5c117332f018396e,0x1e7fc38ff801825a,0x96344eb6e166020e,0xb52d1070783dfe60,0xa03d700187b1f225,0x1c185c7f92182ff3,0x8b54c12d650cc7c8,0x12353fe3bbfc3858,0xd13ad90803ff0407,0x9abff81985918258,0x504682d804ffc101,0xff8daff011ff5860,0x22e88093fc2418e8,0x460118059fe60968,0x8937fc8094ffc023,0x1e2044b6093fc1c1,0xa0612dff8b0b5cf6,0x53])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x34 : K true T tab 5 D5 g6x34 = true := rfl
def g6x35 := groupsOf bank shared 4 (fields 8 11 52 [0x4b4b823c95210307,0xf62d06068329ac30,0x6f07b200891f225b,0xddb368303b13ffbd,0xe23e4001f258f912,0xb0ba3d581830d693,0x2bc7fd6001825d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x35 : K true T tab 5 D5 g6x35 = true := rfl
def g6x36 := groupsOf bank shared 11 (fields 8 10 144 [0x7c896c21ff030407,0x7ff2a7ff6801bc30,0x8896f64e048081d8,0xfc4c80c1c12c0626,0x307ff34c12c7c896,0x1f225bce550607a9,0xf2ffe37c42cd304b,0x7cf8ff2d60101a9c,0x78101d78884ee9ec,0xfc00c23029446aad,0x60718ffe02ff01f,0x304b1f225ba380,0x9ff52bfcd8ff26b5,0x411645093fc10186,0x1d3aff5b88d3304b,0x20d220a51093fc0c,0x7c93fcc005ff7b1,0xa08c7cb14424ff05,0x6897fd858eb000c0,0x6cc1056c24ff070,0x33143fcf6d2ac00c,0x80])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x36 : K true T tab 5 D5 g6x36 = true := rfl
def g6x37 := groupsOf bank shared 7 (fields 9 10 94 [0x1a8445b6b1340a06,0xc0ec58a05c64b118,0x4b2096d3c153801,0xd46209c7ff082e06,0x32096e4604030aa6,0xbffdd2874f8f4701,0xc04c825b918100d4,0x140c83353313e411,0xc6301b850825b918,0x2303019ce7917d05,0xb580060360a904b7,0x301952c2ffc509e,0x80060171a104b723,0x159ffacdc56a4f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x37 : K true T tab 5 D5 g6x37 = true := rfl
def g6x38 := groupsOf bank shared 8 (fields 8 11 113 [0x304b9c829d040506,0x8447f9dfffd298d1,0xdec7df6161068101,0xa0683ffe01bfd9e7,0x8b8304b4656cb580,0xd0179e08c1125080,0x49415b53d004058,0x141cd17fa9fff0ea,0xd44414a23402bfc,0xe100e8a47815c006,0x304b1f061c5b049f,0xf7fde022ff3264b5,0xb6093fc101cc61c6,0xb5ff9e303eb83e44,0xad824ff070623713,0xb87014ff930525a0,0x2e40b580e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x38 : K true T tab 5 D5 g6x38 = true := rfl
def g6x39 := groupsOf bank shared 8 (fields 8 10 109 [0x306a5b22d94a0506,0x6d02070d202339b0,0xff00304b418c3f46,0x56c9645b4101d64,0x7c67fdc1f720c12d,0x4b415b189e6d080,0xcb1ff064f16b2003,0x39b66d050701657f,0xff3620a8304b4122,0xb56bd06056ebfc1c,0xf010804a3009a226,0xc896d92fc1c1b53f,0xd7025f92ab801ec7,0x12cb8760bc814182,0x63ff0affc4b0c00c,0x1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x39 : K true T tab 5 D5 g6x39 = true := rfl
def g6x40 := groupsOf bank shared 12 (fields 8 11 156 [0x32225bf62d0605,0x83bf4ff98952fab,0x4bd8f910e1ff21f8,0x8262528ec2583037,0xbfc2ccd102c05ff9,0x5882b79ea80e0f0f,0x841017fe15b6603e,0xb4633aa0207c2c2f,0x83915ffa4304b415,0x3d8f910e1fb85982,0xc513fd29cc0fff80,0x60d444ea2fe40e0,0xfa1852ff017ff520,0x3c01bfc181b20fc7,0xff703152609880b6,0x8145fff9b8ff04b,0xd586514b63402bfc,0x225b11027fe0c0e9,0xff1f122da37b1a05,0xd9c09ff8202cf1b5,0x819244a9801ec7c9,0xf63e445660093fc1,0xa4a8ab2b5598])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x40 : K true T tab 5 D5 g6x40 = true := rfl
def g6x41 := groupsOf bank shared 7 (fields 8 11 96 [0x91136010ff030406,0x41e8affb85200440,0x61ed056f2d18481,0x6857fe06bfc56940,0xf7b410567f121060,0x3d583dffcca722d,0x3d8f912dbf9bb684,0xff869d89ae27f100,0x896c2eadb4141c5e,0x18a4143e9401ec7c,0xfc1cc12e71fe9018,0x587fe7cea7c2e2ab,0x304b4b6b17f20306,0x78ac00])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x41 : K true T tab 5 D5 g6x41 = true := rfl
def g6x42 := groupsOf bank shared 10 (fields 8 11 135 [0x4b4b515f6c580507,0x606170a6083ed30,0xa900308c7517945e,0x81cacb3ffd019fff,0x6268896c46ad9c1,0xe2afff8840ab680,0xf63e44d81f2cda0a,0x263ff0501cd3d7fe,0x4409112dbfd20283,0x101a187fd599d200,0x3ad4c12d2d0cffc8,0x29fe080cb0ffe54,0xff32a0304b241d6b,0xc2c0cff82830893a,0x137fe7c022048896,0x824ff07061b7fe04,0x9fb2ef9825a308a2,0x80e127fc437ff003,0x4f1b220a51049fe0,0x1267f8c7ff13a130])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x42 : K true T tab 5 D5 g6x42 = true := rfl
def g6x43 := groupsOf bank shared 5 (fields 7 9 72 [0xc25c1b64cff60107,0xfe6bc103b624ff0a,0x8097f8e612e08ef,0x1ab293f860d69ff3,0xaf1c0cc73fd8440f,0x53e8ada93f870c56,0x16ff1005fd69ffb0,0xdb527f16182ba0d,0xf4fa844d7fb08a1a,0x73e1f030c7ff01f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x43 : K true T tab 5 D5 g6x43 = true := rfl
def g6x44 := groupsOf bank shared 9 (fields 8 9 121 [0x4b410a51b3700407,0x80fe3ff1204b230,0x5260963e5904796c,0xe829fe080af61059,0x1820128c026888c4,0x93d8f9133067fc14,0x406643eff8a034f8,0x660cc4c625424ff0,0x3fc0c1dd1fe688fb,0x18350789852889,0x225b127f81838ad0,0x630ccaa4204351f,0x560a9682b624ff08,0xfd49f705dea00dfe,0x15b127f8583102b7,0x75c7e06ff2a064b4,0x4c6dfe490d14ba0,0x19])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x44 : K true T tab 5 D5 g6x44 = true := rfl
def g6x45 := groupsOf bank shared 3 (fields 9 7 37 [0x92cc420688840a06,0x690ae17c0cebff3d,0x812c82053344c080,0x680806cc83456a71,0x1ad21812c82052fc,0xfa830])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x45 : K true T tab 5 D5 g6x45 = true := rfl
def g6x46 := groupsOf bank shared 5 (fields 8 9 84 [0x304b4667ab670b06,0x120fa7c90621b800,0x6cda0c0f17ffb076,0x13ca003e588214a3,0x91fc201b46b859fe,0x2441535cc12d056e,0x906032ea57ff6364,0x5e8ff9825a0adb8d,0x1030102d9460d7d2,0xc49fe0a0e9bff030,0xccf0cc12c7c44456,0x1a3ca1bf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x46 : K true T tab 5 D5 g6x46 = true := rfl
def g6x47 := groupsOf bank shared 10 (fields 8 11 133 [0x12d80aff13070407,0x838523f1003d8f9,0xfbda0adb823298d0,0xd056fbcd0201d417,0xae1a56ed00060c12,0xb2940c0a07fffbcc,0x260c934001347c7f,0x9282b796b00c0ec3,0xe5fe7f5942003064,0xade5ac0383962ff0,0x8186d080059825a0,0x2d60141e92ff898b,0xabff2044c12d056f,0x4c8c0080ce1df561,0xff1c00ffe6096837,0x13655b381830e9f7,0x185dffd200094d1,0x24f63e44d6053fc1,0x184094e00])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x47 : K true T tab 5 D5 g6x47 = true := rfl
def g6x48 := groupsOf bank shared 11 (fields 9 9 139 [0x9043a3e7f8900806,0x40d7aaf863febe3d,0x230259049cfc1a01,0xf0181eef5b2e7a9a,0x860604b20979c23,0x64940203f47fe175,0x8b0058c0d4222db,0x6a1116db24a0281c,0xaaa65e9f0004460,0x910825b659600a06,0x4b6127b403fed11b,0xc3224a70fca50381,0x711cf924b0638d15,0x580c7c331448c080,0x68cdff51ffdea302,0x5622188aa4606032,0xabd5050f654581bc,0x1c04cba3f918100a,0x80c0e14ffd516600,0xc603e06904145191,0x3602b0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x48 : K true T tab 5 D5 g6x48 = true := rfl
def g6x49 := groupsOf bank shared 7 (fields 8 10 91 [0x415b705b2b2d0407,0x101c65ffe5e9007b,0x1ec7c8a30fe18b4,0x74fbfd51ff33ffc,0x7b1f225b25d12d05,0x141d27e1ff43a2e9,0x1ec7c896c6378b4,0xd02073c3fdad96e4,0xdaf7b1f222239f62,0x5c3a51d84b04065,0x4ff05073e4460b53,0x2f0c12c6c9829442,0x436abfcd83])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x49 : K true T tab 5 D5 g6x49 = true := rfl
def g6x50 := groupsOf bank shared 8 (fields 8 9 112 [0x304b415bf3300706,0x7deb9c9295ffd700,0x13444d792940a0b,0x203bc7fc73fe1740,0xa1825889d28ec258,0xfaa28048322410b7,0x1ff9951001825ce3,0xa0f2a442a35ff1dc,0xa609696a22374b00,0x80c1de1fe642c59d,0x400f92c7cb144c7c,0x1308ff83830e7ff7,0x86569dff304b415b,0xfc141c2be930e3fe,0x180f8c99112d893,0x1b3c7fadf30])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x50 : K true T tab 5 D5 g6x50 = true := rfl
def g6x51 := groupsOf bank shared 9 (fields 8 10 118 [0x591f225be43f0207,0x3954081c86ff0022,0x1cfb6cc12c6c996f,0xc12d056cc60dbc14,0x37fc3bff4a3fc00,0x1f225bb46f0607d9,0x66ff7c47c800304b,0x7c896cfb94101e84,0x701ff1ebfeb9212c,0xc7c896cf7980c1c0,0x60786ffc5b6cc12,0xc12c7c896c8802ff,0x67a41ffdf11f2000,0x9647c896c24ff050,0xc181b7e286ed000e,0xcf1f5c1f225b093f,0xf7fd289d24ffb6])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x51 : K true T tab 5 D5 g6x51 = true := rfl
def g6x52 := groupsOf bank shared 10 (fields 8 11 134 [0x304b9c78a7040406,0x68283c63ff1b07c0,0xc803d8d82112dfb1,0xc0c4c3fe381e7fd,0x6b74f63e44b7c086,0x4040606bff532b0e,0xf2dd1384b415bcf5,0xe9601c1c17ffbedf,0x53b401ec7cb14446,0x724fff4e02ffdd4,0x304b410a51c65d05,0x670306504d8c7bc8,0xff5ca43e4b41ba5d,0xf9628937e8283cce,0x3fffa7965498258,0x440ace04ffc1819c,0x3c5624054800f63e,0xa222f2c049fe0a0c,0xd5ff8a8ffcfc7306,0x2c4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x52 : K true T tab 5 D5 g6x52 = true := rfl
def g6x53 := groupsOf bank shared 3 (fields 8 10 41 [0x2c415bb6531a0407,0x1c1a87ff47e2004f,0xd400c1a89d5b6d20,0xfc181685d4885882,0x408b06d0e416b053,0x27c80ffa95])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x53 : K true T tab 5 D5 g6x53 = true := rfl
def g6x54 := groupsOf bank shared 21 (fields 8 11 291 [0x8c5b1aab5a040207,0xd168303261ffe230,0xa7ffe0025a32b5e1,0x680a0e653fc88c02,0x920060963e58a3de,0xe350706023fe1b35,0x42e2abd304b415be,0x101c37ff823ff420,0xdcc12d04e48b90fc,0x4790fc141ec8bfe7,0x5bfed401212d0429,0xf830383aff601fe0,0x4e71825a0822bf21,0x6ab03035020d6261,0x892885c1825a0ade,0xb2d600c1c157fa78,0xffc6334c12c7d6c8,0x3e58a396b0080f22,0xfff04bfe8f909096,0x8f932be5ac0183a3,0x141e2bffa1669825,0xc12c7cb208fecc,0xc7c8141c61ecd2a4,0x8eb001212c7cb144,0xf204071e3fe51bfd,0x1dac304b1f265731,0x892ff0283c4868ff,0xdf4125498258f962,0x4200ffc101d46ff8,0xc063686096827244,0x8c00cff0407619fe,0xcae20018258f9628,0x72093fc181c8f7f,0x3fe3b5860963e583,0x24ff03067282170a,0xbffd11ba2208a238,0x18b6093fc1c1c20c,0xff220b8660963e2c,0x868363989ff0d02d,0x84bd2c80896c127f,0x442ad404fcb441e2,0x1b22d75f3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x54 : K true T tab 5 D5 g6x54 = true := rfl
def g6x55 := groupsOf bank shared 10 (fields 8 10 119 [0x225b704c4d1a0207,0xbc4d1a0307af009a,0xfec104ff4f4b225b,0x15bcb2b2d030718b,0xc1d5bff35e94f2c4,0x5608c7c896fd8b40,0x600c1a46ff05bfee,0x741ba4c1a948af2d,0xa888c0adc2cc0c1e,0x93fc0c1c0dd71cc1,0xfe6301f4b22302b0,0x24ff06067e3fc1ef,0x4017fc8ddc8874f8,0xc1419d8f1785aff3,0xaf306a221546093f,0xfc0c14c47eff1024,0xa0fa6305b3656093,0x2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x55 : K true T tab 5 D5 g6x55 = true := rfl
def g6x56 := groupsOf bank shared 8 (fields 8 10 107 [0x7c9d580aff1a0806,0xce5c3050584295ec,0xed05b3c484141893,0xbfc4dff2700bfc39,0xecdb4141c04ff83,0x66dffec8c12d056c,0xad9b41c160421ff0,0x2549842e0012d195,0x226c04ffc1c194b3,0xe67c15ff0058231f,0x4ff0606317c7ff1c,0x6bc01509c7c89ac1,0xff0305bdfff85a99,0x604a9d313889ac14,0xb04225b093fc081d,0x8a32f4c1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x56 : K true T tab 5 D5 g6x56 = true := rfl
def g6x57 := groupsOf bank shared 10 (fields 8 11 134 [0x9a7d7f5a4a0705,0xeff9b5ff277d23e2,0xe68fcfb4d401414b,0xa0d2d7fd5954e27,0xffc46118b6f09abc,0x202848ff865e475,0x7f866f9848ab5eb3,0xcfad0080a273fda3,0xdcff0429bff18b67,0xf912dbfd20383dea,0xf954f9bd0000c3d8,0x33fe0e0e207fc1f7,0x187b1f225b0b0,0x33bdff61140203a,0xec7c8898d4127f83,0xd182c34edc2203fd,0x4407415b049fe060,0x24ff08068c07a43e,0x9a9da182104a0ad8,0x1d37ffa094c11])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x57 : K true T tab 5 D5 g6x57 = true := rfl
def g6x58 := groupsOf bank shared 4 (fields 9 10 50 [0x1ec3e2235c4c0e06,0x8e6063681146000c,0xe220e0fe460303b4,0x3033e32a00278b03,0x98a40e4b2713a460,0x88b7230281566f96,0xff1419a90004e260,0xb5f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x58 : K true T tab 5 D5 g6x58 = true := rfl
def g6x59 := groupsOf bank shared 6 (fields 8 10 81 [0xdf7b4656f72c0405,0xa0706027fe3cff0c,0xb500306a2756d94,0xc670406a17522162,0x50707a43e6a225bb,0x84b415bb66d09061,0x7b8c0020e0a1cc83,0xc89b013ff0507700,0xca0d6900038c12c7,0x411f3c093fc0c1c9,0xf0cffef1ff300447,0x15f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x59 : K true T tab 5 D5 g6x59 = true := rfl
def g6x60 := groupsOf bank shared 13 (fields 8 10 160 [0x415bb62e3b040207,0x6528141e76ffc84b,0xe093fcc19810896f,0xbd94a03075880551,0xc47ffb4302149225,0xc0cf96f5d30081e4,0x101978ffa63fcc12,0x3bf8c12d056f3954,0xf6151960081d60dc,0xfc041eab34c12c7d,0xd304b415b190102b,0xd2948580eff0406b,0x5c04ff3d183fcc12,0xf225b10053fc201d,0xc065b1603a0187b1,0xff030700bfc60ffc,0xbcc12c7c88e88424,0xc24ff060699fff9e,0x46866e0c12d189cb,0x24ff04077d2d7ff4,0x8bfcc0c06d040964,0x3fc0c1a2e4fffcc1,0xcca0304b271a5b09,0xeb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x60 : K true T tab 5 D5 g6x60 = true := rfl
def g6x61 := groupsOf bank shared 11 (fields 8 10 148 [0x9a225b0dcc4a0806,0x1d7a4853d40405ff,0xbc5114d040693bfc,0x7ffb279ffa3308c5,0x225b536967040527,0x20241805ffb1ef00,0xe53ab9052d056e6e,0xcff5636bff4d2929,0xd056c6982a4081c5,0xeb0207c93fc00c12,0x59ff304b415b1a1e,0x13024ff0306d53fd,0xd37fc2b5488392d4,0xc80896c24ff0706,0x63fd2b3c10da84dd,0x5b093fc0c1903ff6,0xe49c06ff2c046a22,0x308415b093fc2419,0x25f0121de1aa2304,0x56c24ff08062d090,0x1053fea0c1002d0,0xf61dc30961])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x61 : K true T tab 5 D5 g6x61 = true := rfl
def g6x62 := groupsOf bank shared 9 (fields 8 10 116 [0x4b1b26bac1030207,0xfc480c1fb1ffee30,0xfb042391f225b04b,0xcb58050729ffc54f,0xd297c810304b415b,0x47117c101fad0bff,0xfa96f7fcc12d0429,0xb66d060601ffc68f,0x953605b34b410556,0xa51b172050752cc,0xfea5bdff00304b41,0x31882f20606010cf,0x2ff27a5cb00304b3,0x5b1104ffc181d58c,0x27ffd00042391f22,0xc081693ff0100ffc,0x10a545364656093f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x62 : K true T tab 5 D5 g6x62 = true := rfl
def g6x63 := groupsOf bank shared 17 (fields 8 11 213 [0x302f5d5bd94a0306,0x4c0f5803072704b0,0x9a5fff00308c5b70,0xfb6adde07ac0183e,0xfffe227fc1eff980,0x4b811bcb5803061,0x1cb58020728abed3,0x40736c808304b4b5,0x430212a415bcb580,0x1018757f809fcffc,0xac95970896ef19c,0x896ef19c1c1924ec,0x25282952171cdd8c,0x4b778ce0c0c29ffc,0xeab630a2b646aca4,0x225bbc6704061fdf,0x7fc8858ffb2416a,0x12e70b1be2010183,0xe0d1a7fcaeb354c,0x8e0060d444b68fb8,0x2060c1c7fe269a4b,0x8a4306a225b46dd0,0x91135814ff0605a,0x307fe895a6518044,0x444b618063fc0c1c,0xa6ff76521fe461ad,0xd051458127f85030,0x4968c478203fcc12,0xfe040c1407ad4c56,0x9d3306a1c065b049,0x7])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6x63 : K true T tab 5 D5 g6x63 = true := rfl
def D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL g6x0) (BL g6x32)) (BN (BL g6x16) (BL g6x48))) (BN (BN (BL g6x8) (BL g6x40)) (BN (BL g6x24) (BL g6x56)))) (BN (BN (BN (BL g6x4) (BL g6x36)) (BN (BL g6x20) (BL g6x52))) (BN (BN (BL g6x12) (BL g6x44)) (BN (BL g6x28) (BL g6x60))))) (BN (BN (BN (BN (BL g6x2) (BL g6x34)) (BN (BL g6x18) (BL g6x50))) (BN (BN (BL g6x10) (BL g6x42)) (BN (BL g6x26) (BL g6x58)))) (BN (BN (BN (BL g6x6) (BL g6x38)) (BN (BL g6x22) (BL g6x54))) (BN (BN (BL g6x14) (BL g6x46)) (BN (BL g6x30) (BL g6x62)))))) (BN (BN (BN (BN (BN (BL g6x1) (BL g6x33)) (BN (BL g6x17) (BL g6x49))) (BN (BN (BL g6x9) (BL g6x41)) (BN (BL g6x25) (BL g6x57)))) (BN (BN (BN (BL g6x5) (BL g6x37)) (BN (BL g6x21) (BL g6x53))) (BN (BN (BL g6x13) (BL g6x45)) (BN (BL g6x29) (BL g6x61))))) (BN (BN (BN (BN (BL g6x3) (BL g6x35)) (BN (BL g6x19) (BL g6x51))) (BN (BN (BL g6x11) (BL g6x43)) (BN (BL g6x27) (BL g6x59)))) (BN (BN (BN (BL g6x7) (BL g6x39)) (BN (BL g6x23) (BL g6x55))) (BN (BN (BL g6x15) (BL g6x47)) (BN (BL g6x31) (BL g6x63)))))))
theorem I6 : LevelNT true T 6 D6 := (LN (LN (LN (LN (LN (LN (LL B good I5 h6x0) (LL B good I5 h6x32)) (LN (LL B good I5 h6x16) (LL B good I5 h6x48))) (LN (LN (LL B good I5 h6x8) (LL B good I5 h6x40)) (LN (LL B good I5 h6x24) (LL B good I5 h6x56)))) (LN (LN (LN (LL B good I5 h6x4) (LL B good I5 h6x36)) (LN (LL B good I5 h6x20) (LL B good I5 h6x52))) (LN (LN (LL B good I5 h6x12) (LL B good I5 h6x44)) (LN (LL B good I5 h6x28) (LL B good I5 h6x60))))) (LN (LN (LN (LN (LL B good I5 h6x2) (LL B good I5 h6x34)) (LN (LL B good I5 h6x18) (LL B good I5 h6x50))) (LN (LN (LL B good I5 h6x10) (LL B good I5 h6x42)) (LN (LL B good I5 h6x26) (LL B good I5 h6x58)))) (LN (LN (LN (LL B good I5 h6x6) (LL B good I5 h6x38)) (LN (LL B good I5 h6x22) (LL B good I5 h6x54))) (LN (LN (LL B good I5 h6x14) (LL B good I5 h6x46)) (LN (LL B good I5 h6x30) (LL B good I5 h6x62)))))) (LN (LN (LN (LN (LN (LL B good I5 h6x1) (LL B good I5 h6x33)) (LN (LL B good I5 h6x17) (LL B good I5 h6x49))) (LN (LN (LL B good I5 h6x9) (LL B good I5 h6x41)) (LN (LL B good I5 h6x25) (LL B good I5 h6x57)))) (LN (LN (LN (LL B good I5 h6x5) (LL B good I5 h6x37)) (LN (LL B good I5 h6x21) (LL B good I5 h6x53))) (LN (LN (LL B good I5 h6x13) (LL B good I5 h6x45)) (LN (LL B good I5 h6x29) (LL B good I5 h6x61))))) (LN (LN (LN (LN (LL B good I5 h6x3) (LL B good I5 h6x35)) (LN (LL B good I5 h6x19) (LL B good I5 h6x51))) (LN (LN (LL B good I5 h6x11) (LL B good I5 h6x43)) (LN (LL B good I5 h6x27) (LL B good I5 h6x59)))) (LN (LN (LN (LL B good I5 h6x7) (LL B good I5 h6x39)) (LN (LL B good I5 h6x23) (LL B good I5 h6x55))) (LN (LN (LL B good I5 h6x15) (LL B good I5 h6x47)) (LN (LL B good I5 h6x31) (LL B good I5 h6x63)))))))
def g7x0 := groupsOf bank shared 34 (fields 8 11 513 [0x5a0a882aff040406,0x301830e9526d9982,0xa88c2316c68027f8,0x56c7bf4200c1c101,0xe097fc1690c12d0,0xe4b415b02dfe1c08,0x3e4821ff1ea0220,0x2d04214c097f8904,0x7f6b65e83c1a80c1,0x2b604bfc48141a65,0xdbecc540d3e64928,0x49415b023fe26080,0x140407546f06a532,0x29825a0ad805ff0b,0x5ff8c8303e38a075,0xaad4c12d0415580,0x67068201e6c645c6,0x42c067dec7c896db,0x68201e2e985870c,0x27c01ec7c896d66c,0x4281e2815330c081,0x18609682b600ffc8,0x300a123ed6034400,0x2f42d040728dfe94,0xf0206a1304b415b0,0xa0adf51c820300af,0xeffc0f7f88cf9825,0x96ba7fb2940a0cf,0x4180e2e0e2740006,0xe00600e8882b7b29,0xce8d070982216073,0x2b7b294180e62701,0x4501f3e00600a8c8,0xdce2432b5aa0a5a0,0x4609682a3c6940c0,0x60400ffe5008357,0x9f304b4b51d35005,0xba581007e95a2a01,0x6ae00304b415b11,0x219290a07220204,0x8157f9d4ffd07c2d,0x8c2316e948178101,0x706243fe06bfc0e8,0x900308c5b1aab5e0,0x39012aff403e97a,0x9825a0ada03e3386,0xa17b3c0989808650,0xaee301837ca157ec,0x3e401501825a0ad,0x18258f9136107904,0x3888a0a20083d200,0x1825919441790383,0x6b7f84050a80da80,0x23a7c3c01bfc281e,0x728623c397060968,0x322bff02ffeceba6,0x925056c48097f840,0x916d8a8043a8000c,0x10a62204ffc281d2,0x4826054000609682,0x162ff5f59400e3fe,0x25056c4409ff8303,0x1feca8043a8000c9,0x6820a5e4e093fc14,0x80d6c92225d6a609,0x304b462c2a049fe0,0xf8283800ff2f10b5,0xc12c44c02944127,0x3fc0c192030067c0,0x7b486096265cb609,0xa6])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x0 : K true T tab 6 D6 g7x0 = true := rfl
def g7x1 := groupsOf bank shared 15 (fields 8 10 222 [0x56c03ff0d140406,0xb420191510a27ded,0x328400f92d056fd8,0x707e57fd54ce29ec,0x306a225b70694a0,0x70782cf3a194ca00,0x306a031f5bd94a0,0xe72ff1ac50b5db00,0x7d2c896f65281c1,0xc44789c9d1a8000c,0x12c60a56ee1ac101,0x6063effcc43a98c,0x6b1304b415ba67d,0x941818ccd817ffdc,0x37fc01352d056cfb,0x66bffc8bff5f045,0xa4304b415b3be808,0x4656ff9d78d91706,0xc12d056cabe4181b,0x65a877fc4c706e98,0xc7c896c4014ff060,0x818140c080a8c01e,0x304b415605093fc1,0x1f51fff01ed30b9f,0x14a01415b093fc28,0x2040c6c0ca1002f0,0x3fc1c1c07baff2b0,0x1c30301b415b09,0x406cd95032702ae,0x68c12d05442eff,0x2727f3c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x1 : K true T tab 6 D6 g7x1 = true := rfl
def g7x2 := groupsOf bank shared 29 (fields 8 10 443 [0x1f225bcb57010908,0x27170113ba00304b,0x140c081a4aff9f30,0x8043fe7cc12d06db,0xb1f225be43b040b0,0x52458080ca500304,0xf040a081c7794198,0x400304b1f225b70a,0x5358d0c3a01030aa,0xb415bb05b180507a,0x872ff43a326a0304,0x4b4b51017fc7c141,0x1884ff01171ba030,0x80c2316f14dc9c0c,0x6ef0e8b41c183c16,0x542c6c26ac026889,0xbbc3a2d070701bfc,0xfad08ab00424b415,0x281d5dff26bfc3bf,0xc12d2d44c6ad1c,0x51b5f814ac8c1b2c,0xbcb045407081a3fe,0x512ce00304b1f225,0xe7e6705065812270,0x8fff239f4b415b3,0xd05b2ad9c1c1fac2,0x80c7852900048c12,0x5bbc670a07bb3ff3,0x905a40018306a22,0xf01bfc05ff4b0b1d,0xc896ebdd0101860f,0x1c1a9c180691ec7,0xa8001ec7c896dfe9,0xb10181c447814200,0x82b04c038f50630b,0xf004073ebfc6c8c4,0xdd1304b41144733,0x231e8df105064104,0x7bfc8fff249f304b,0xce8c7c8241cf1ff2,0xec101b2cc12d2c5,0x30675167fc901c4,0x1ab304b445831f2,0x4b4b512bf8090611,0x512080812a90030,0x6c2c19ff07064d68,0x41c0e8001ec7c89,0x10a06bfc181c6dac,0x632a000304b410a5,0x8ac24ff0406c7883,0xcc07c527cc12d2c9,0x41051b3b093fc241,0x11083d0103a2304b,0x2824ff0606293585,0xb4041281ec7c8845,0x3fc14193cff82ffe,0x249f304b4b044d09,0x93fc281d02ff520e,0x10030074301415b0,0xfb41f100908090ca,0xc3f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x2 : K true T tab 6 D6 g7x2 = true := rfl
def g7x3 := groupsOf bank shared 4 (fields 8 10 65 [0x7b415b31c9290306,0x5bf62d06061b44ac,0x6fa0aa100374b41,0x56f2d60301d35ff,0x181c32c400c0ec41,0xf017fc5c44343c1c,0x225b093fc281f98f,0x9119f00303b101f,0x7aff5d04100710])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x3 : K true T tab 6 D6 g7x3 = true := rfl
def g7x4 := groupsOf bank shared 10 (fields 8 9 145 [0x7b415b9b67210606,0x1dffb9ff453e2e9f,0xc12d056fa4e8201e,0xe00ffd9014267c08,0x9d58398283d82d5,0x1e480cf801825a09,0x825a0adcb4682830,0x8028308b48401651,0x892531825a0adc9c,0xadb65b820324059,0x283028184519825a,0x1d01825a0ada66b8,0x4ff070736ff95058,0xb3e602c6a8214a22,0xe140ebe6a0c2e081,0xc048e47c896c49f,0x40854142030067c0,0xa0ad893fc1819362,0x908600cf98091c,0xb])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x4 : K true T tab 6 D6 g7x4 = true := rfl
def g7x5 := groupsOf bank shared 16 (fields 8 11 239 [0x4b415bc060030407,0x50707fdbb01a430,0xa400306a225bd945,0x807074c0b3f1e0c,0x9f00306a225bd942,0x40382eff55530a11,0x12d04155801ff908,0xc10684034129000c,0x82b7ec5a0e0c047f,0x604040d42006492,0x44b7b2167e0c0ed8,0x93a2801dfe0060d4,0xc225bd94a0706820,0x562010604a0003e5,0x4b415c889a04065,0x5be0606280904a93,0xd48019f304b415b6,0x1762078392aff765,0x989659825869a46,0xe895161cb89c8488,0xc8101cb9f0c89b7f,0xa90c12c28dd6cc7,0x56ca7e81c1828dc,0x83784c2c32a8c12d,0x3049fe0e0d04bfc,0xd05b019f304b4158,0xc081830ff8100dff,0x487c7a146eb6093f,0xa375b049fe0a0c19,0x7f80cff92a1304b0,0x2b6093fc1c1ec879,0xa26973e246070268,0xbfef8381])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x5 : K true T tab 6 D6 g7x5 = true := rfl
def g7x6 := groupsOf bank shared 14 (fields 8 10 203 [0x4b415bcb57010807,0x253e151b060eba30,0x415b7fa20203075f,0x2c1c49040fff304b,0x84b1f225b083fc10,0xc0616010305a9004,0x506667fdfcbafff,0x7cc12d056c0fff15,0xa0a06f910bfcb81a,0x800c12d19580aff1,0xc50a0303818583e9,0x1e5bdc47060708ff,0xdff559f00304b23,0x56f414c1419083c,0x63fdac941284c12d,0xb415bcb04540407f,0x409075c45a400304,0x304b1f225bcf5,0xfff430417150504b,0x12d2e09fdcc1c181,0x3fd3c282036d800c,0x4b4b51859e060620,0xfcd9ff781c179f30,0x15b7f02a20407a77,0x9cc28dc0fff304b4,0x4b461b3b093fc0c1,0x24ff03063710b530,0xdc42d4c12d1860f8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x6 : K true T tab 6 D6 g7x6 = true := rfl
def g7x7 := groupsOf bank shared 14 (fields 8 10 204 [0x304b41b7c4030206,0x43fc0c141c10ff9f,0xc18be300e3d416c0,0x7b068281fe9ff4a4,0x8468000c12d056c7,0x52ffdcdaa4072158,0x4214c03ff210507,0xf13bfc541a80c12d,0x1016fa4e8141807f,0xffcdcd01a80c13,0x9a225b11ab670706,0x11ff32050506a400,0xc12d056e721c1418,0xdc8ff1ebffd8ce80,0x12c7c896e6e20281,0x807c0804283e7cc,0x7da6050628bfeac9,0xa1e10a6304b415b,0x56c3417ff070779,0xb988a43e7c68c12d,0xc1dff020682bfd7a,0x81c1690c131016c1,0x4b1f22401b093fc1,0x7ce0405019f0030,0xc12c7c896c24ff09,0x44b41c1448428830,0xc24ff070666ffce8,0x983a7c18a92d056,0x5426bff98c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x7 : K true T tab 6 D6 g7x7 = true := rfl
def g7x8 := groupsOf bank shared 33 (fields 8 11 479 [0x12d812ff0e040807,0x2808081d0003d8f9,0xffc10301c147fd4c,0x4400f63e44b62203,0x1c3a26622e240605,0x30203859ff179fe,0xd6001825a0b61076,0x6c077f8b020315b7,0x82a7fc5280c12d05,0x415b009fe40060da,0x38388aff14a0304b,0x8c12d056c01ff908,0xffdb4680c0688005,0xbe5ab7b2940a0c84,0xe0fbc1c3c373e60,0x40609682b6dacca0,0x6269fe3dd81ca605,0xf3055375bc55e030,0x15bc45f09060b069,0x4010b02ae00304b4,0x308383026ff09572,0x8103541825a0ade1,0xde33840328368b81,0x7f80d08020a5a0ad,0x60d707c7fea64434,0x742609682b774d20,0x4b6412cda1010180,0x4041f3e0060963e4,0x6d0206133fe5e780,0x602a53d1f225bb6,0x424b415bb66d07,0x325bff3d05030aa6,0x9825a0adba57838,0xffc4dff8bc78186d,0x3e45185d88120e09,0xac38300b48006096,0xf283880e0d6650cb,0x1608153e00609682,0x82b693b40a0c1652,0xd08023205406096,0x609682b68dba10,0xf061640300a0544,0x60963a48b663e414,0x696e24281e041150,0xb31f203061a5fe8c,0x606460dac5922415,0x3a0304b415b2ff40,0x1b215e7f8afff0b0,0x9682b648003fc10,0x206903fe640d4a6,0x59825a0ad91801ff,0x51854127f850380d,0xd2042840074c12d0,0xf60049fe15bfe6cd,0x511c127f85838b7f,0x944a7c0048c12d04,0x1b90bd84537a4d34,0x96780ab6093fc14,0xe080d6db20c11406,0xa4304b3a075b049f,0x27f830307cff4509,0x28800c13c6c896c1,0xfe080c4cbfc70084,0x6a6301933405b049,0xad824ff060608e60,0x8082500018178e20,0x5b80])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x8 : K true T tab 6 D6 g7x8 = true := rfl
def g7x9 := groupsOf bank shared 13 (fields 8 10 217 [0x9a225bd938120a06,0x1d0127531604a000,0x516d95210708b6a8,0x30ca000304b410a,0x599c2e03061a0387,0x507c403a17b415b,0xd304b415bd94a,0xd94a0807270b28b0,0x1ad0011304b415b,0x301d5dff34200602,0x20c12d056f2d60,0x6d042db011001690,0x66d0607d2bfd8cf8,0x33da57b1f221d3eb,0xbb66d0a07f252c60,0xc01a500301f2c415,0x4064e1bfe4638330,0xc12d04c4e814ff0,0x53fc141874229c0,0x32a000304b410a61,0x294424ff08088836,0x67c0060c12c7c88,0xfc2c215504803404,0x8304b1f220457093,0xd13011a0310a1001,0xc24ff0c07fa1f0b2,0x6a40020c12c7c896,0x86ce0400c242c1c2,0x237fda])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x9 : K true T tab 6 D6 g7x9 = true := rfl
def g7x10 := groupsOf bank shared 18 (fields 8 11 281 [0xc14ad821ff030b07,0xf0e00814f8018258,0xc18e4ff8c0908278,0x102444b602bfc681,0x7fe95a6ee093e01,0xa0ad80aff1a08078,0x90130486d0031825,0xfc84181ccaffa492,0x40014609682b600f,0xb073affefc0e0d4,0x187b1f225bf62d,0x142c2804050204a3,0xdf69b04838b0ffcc,0x703d38018180da0a,0x28bfc06ff8501821,0x968214a36cda0a0c,0xda0a10128a033e00,0x603060963e44b76c,0x796c0e0fc230fc05,0x54e0060963e4518,0x2070727079fe6404,0xb00300e3d416c20f,0x394eff612b170ec,0xc12d056c7403ff84,0x64745808e8228074,0x703bfe100ef53fc,0x4a0a9f304b18295b,0x183193ff242a2238,0x220488874f8127f8,0xb6093fc1c18ce900,0x8253e0060966022,0x4ff0607055fe061c,0x801780a5831dad82,0xc182f7f9d858550,0x822429282b6093fc,0x24ff030621bfe755,0xfc4560791a4a0ad8,0x82b6093fc2c185ff,0x604a253e00402096,0x1f074a57c1c1a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x10 : K true T tab 6 D6 g7x10 = true := rfl
def g7x11 := groupsOf bank shared 6 (fields 8 9 87 [0x82387e21ff030607,0x1d0a32a03d406096,0x96820cabec5a0a0f,0xebff2bfe8b014e60,0x825a0b5aedb01836,0x5a4e50203081cd79,0x3bc5f86d01825a0b,0x4b415b16077f850,0xd0204270ca1001d3,0x9fe0e0f089f2effe,0x6b8c060b01d056c4,0x77f857fc4cc8141])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x11 : K true T tab 6 D6 g7x11 = true := rfl
def g7x12 := groupsOf bank shared 11 (fields 8 10 176 [0x6a225bd947030a07,0xd0f010a019f0030,0xaff1a0907cc5f1c,0x67c0049ec7c896c,0x301c30153e3cc414,0x48c12d05b32128,0x9e9c04087860067c,0x94a09060cb43fc6c,0xc10a500304b4656d,0x705063b0c0703041,0xaa1003e4b415bbc6,0xc3f6db60507d87d0,0xf4d04a700304b411,0xd041ad31018193cf,0xeb8f4502e9000c12,0x12d2cac98c7c8241,0xc08152810180728c,0xa824ff06076c21ff,0x84128860c1a888c4,0xf093fc1019b80814,0x61f13a0304b4b123,0x12d056c24ff07063,0x40bfc7c180a80309,0x2d3fc77ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x12 : K true T tab 6 D6 g7x12 = true := rfl
def g7x13 := groupsOf bank shared 14 (fields 8 10 203 [0x7c89b010ff030707,0x24483c427c00c12c,0x25b087fc0c201d24,0x70504a2003051192,0xc0c1c1c52ff22290,0x304b1e235b087f,0x5064a1d05070ca6,0x7e6888c4a812ff12,0xe0ac081a1894041e,0x818367ded042947,0x367ded042947d4b8,0xc12d056d8f000c18,0x6d7f10181c40e6bc,0xfc3a7c00c0e04d05,0xfe03c1c9cff2effc,0xeb8c12c34d16ca,0x14b58e1241830284,0x406087fe501944f,0x26888c4a84413ff,0x208bfc201c200698,0x101a0304b411d3e0,0xc1ed4ff43c70a275,0x304b1f225b093fc1,0x7303090102a3000a,0x2c2cd96c24ff0606,0x33fdc444241e84c1,0xc20e56c24ff04060,0x14c500684c12])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x13 : K true T tab 6 D6 g7x13 = true := rfl
def g7x14 := groupsOf bank shared 11 (fields 8 10 163 [0x4b043d5bf62d0707,0xff0b024106a10030,0x56d71f528201c59,0xfd5c0434067cc12d,0x95d6d0406de5f0a3,0x72f0c13a04b415b5,0xe3d415bb073050,0xf0706109636019f3,0xe079f424b415b948,0xeff08077c8906014,0xc038f5056c580,0xf5ffda3bca00c368,0x2c34d1ac14ff0506,0x201d22004e8000c1,0x4b410a430e093fc,0xf32110e0601ae003,0xf5b093fc101b37f,0x61ff0d019f304b32,0xb31105b093fc0c19,0x4ff0a07413da5304,0xe883808b92d056c2,0xbfcd4f012f5ec2,0x10aff96])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x14 : K true T tab 6 D6 g7x14 = true := rfl
def g7x15 := groupsOf bank shared 23 (fields 8 11 339 [0xad800ff21030407,0x3830ff789d59825a,0x1cfbda0add7a9908,0xc18758200ff8aaa0,0xc01ed056dfe0c842,0xe0636785460f00e7,0xdb125a060eb6c9bf,0xda8094ef63e44b6,0x3ef682b6b9345a0a,0xd06072fffe7baa03,0x3b3304b415b1ed82,0xc2e0606eb07ca1b1,0xb3d029f7b415b896,0xb81418fe7f9dfff1,0x2e8401ed056cc710,0x6e24cd9c141cf854,0xbfd2502bcc1a889,0x704c670b07275fe4,0x832b200306a225b,0x98e014ff0d031739,0x5112d98c5b38203d,0x38503d083d200183,0x9001835111d905e3,0xd65efa2822307195,0xfa5912dde338483b,0x227190104d480180,0xdeea00c18b5ff820,0x41c28bebcc12d056,0x6096823a7c093fc1,0x70cfff7c9a0b4012,0x25a08e9f024ff050,0x83c88e3a3f510698,0xc12d0474f8127f83,0x1f46401dde880044,0x6823a7c093fc241c,0xc16023a194a30609,0xff0507b307fff208,0x10b18258f912d824,0x27f84030e3d06025,0xe7c008c35a8896c1,0xc0c1825941020742,0x4860b00e5ab6093f,0x45b049fe080cb01b,0x6197055a63a4b0d3,0x188d20ad824ff070,0x157f9a232b055498,0xbcffc])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x15 : K true T tab 6 D6 g7x15 = true := rfl
def g7x16 := groupsOf bank shared 33 (fields 8 10 481 [0x4b415b9b85030507,0x1f17ffe279019f30,0xc12c18eeeb040c0c,0xf0304078c22007fc,0xc12c34d1b010f,0x87fc0c241d24d69,0x7b200304a20225b,0x6072c0c1604100e,0xc1101d056c21ff03,0xc1f68e84cdc527c,0x301b415b083fc10,0x60730ffc32ffa73,0xc12d04a8c41cff08,0xeff0affc20702e94,0x415b037fc5c08189,0xff1a09062ca7304b,0x500e7cdd11056c0a,0x6be2d7fcf1718c20,0x925056c0aff1a0b0,0xcf834840c2c067cc,0x241838ff66bfdb81,0x3249415b027fc6c,0xe073a04310402a50,0x4b9c897b1f07066,0xffe96ff95080ea53,0x6c05ff1f0d071c4c,0x443e7c00c12c7c89,0x31e5bd042d0c1838,0x2d056f7914101920,0x607527fc3c467cc1,0x306a225bb6234a0,0x705063f1e0507a40,0x1aa0304b415bcc5,0x12a948f0407642d1,0x6a80402a0306a223,0xf304b415b8c97040,0x7c8141dec63ff0f9,0x7eb0c038f52d44c,0x54cc7c81c1948082,0x1852c1a9800c12d2,0x5b2bf80b0714ffec,0x505a400304b1f22,0x72fbbe291040813,0xc12d056c680aff05,0x181ba2112416b03c,0x3249411e3d093fc,0x41860ff9d4d0401a,0x3744411d3e093fc1,0x18187dff532401a1,0x3249411d3e093fc,0x81860ff9d4d0401a,0x304b411942093fc1,0x8073b112d2aa000,0xc12c7c88214c24ff,0x93fc681004068000,0x4155824ff0707ab0,0x8bc040690c038f50,0x5b093fc181804405,0x3d0c03a330541622,0x896c24ff06062914,0x56082e7c00c0e0c8,0x92c2aff040624ffc,0xbf9148e80c12d042,0x4b4131200bbfc181,0x6c9122b342ca030,0xc12d04291c2eff04,0x3f9148e80])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x16 : K true T tab 6 D6 g7x16 = true := rfl
def g7x17 := groupsOf bank shared 8 (fields 8 9 127 [0x44b60e03ff1a0607,0xe25644353e00f63e,0x56c07fe043e100c,0xfd14e01818a27ded,0xd88e42504839ae3b,0x8500cf801835112,0x4bd0383279625878,0x61508529825a32b5,0x4ff0406427f95880,0x859407cb84462542,0x195449fe160e250,0xc3c8d4290c12c34d,0x3a98c38dffefd56b,0xc1f225b127f8383,0x2c21120202a3006f,0x7a1c82b624ff0707,0xaa644004155c3660,0x395fe])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x17 : K true T tab 6 D6 g7x17 = true := rfl
def g7x18 := groupsOf bank shared 41 (fields 8 11 645 [0x6a225bbc64030507,0x8065e1c07a40030,0xa400304b9c7fa004,0x40d4ffb05a415317,0xc896c4407ff82048,0xd404068800c12c7,0xa1210b53fedc08a,0x4b1f220a5103ffe,0xf96051513029f003,0xfc2c10183aff9f5f,0xc2566609682b6067,0x4b7968c240e0e601,0x2802034800f63e4,0x682b7e0660c0d033,0xb95c9010293e609,0x63e4414a3c87e161,0x23a9860294a00609,0x494100c0c1d440a4,0xc5f4400609738feb,0x32baff049fea6b4f,0x1825a5296ca5030,0x781032d030287510,0x306521825a0adea2,0x1825af1f69a8038,0x809ff95039401cf8,0xcc12d056f49440c1,0x9ea80c0c23ffc467,0x142c0960609682b7,0x82b796b0160e9846,0x602034800603e58,0x6bb05bfe560afc6e,0x4305f2d5bbc67030,0x15bbc670907053da,0x91c039f003007444,0x8603b08b000ff580,0x801802a320adde33,0xc9969f05878c86d0,0x314fb98203a40f2a,0x360a084f9825a085,0x8f910528d5bc0304,0x28a0a80cf801825,0x3d8f91363c4d0103,0xa0adc0d1030304d3,0x3da65f1900cf9825,0x1825a0adbc558483,0xa406f9850d8dd100,0x2945c2cc282067ff,0x43e7c00c12c7c88,0xc027fc15d830a054,0x8609682b66bdc0a0,0x806107ffec28074,0xac00304b4b6220f2,0x3083ff290b52071f,0x3d8f91361079028,0x8f901840b15a2d58,0xa529814118f912d9,0x120ad98f90183920,0x98503a306d618149,0xf8018258f912d987,0xf890b0383810180c,0xc896c9bf4301c647,0xc8008168800c12c7,0xc7bff4d72850cbc1,0x11d3e0d02ffe0a0c,0xb0bffb1d51da27b4,0x7c88e488127f8503,0xc4054128000c12c,0xe0c0c2e01bfde004,0xcc304b412932049f,0xd407f8efff235708,0x3e4414a2093fc301,0x60a12033e009096,0x220ff9765e243208,0x4b1f220457049fe,0x70d01010320a9003,0xb3f7832250354030,0x912d824ff050610d,0xffa00350003d8906,0xe44b6093fc281e00,0xc0c034a006050463,0x6255ff1044020c0,0x8190ca0ad824ff06,0xa0dff85e10107d29,0x504682b6093fc1c1,0x2ff371fe0d4c0060,0x93fc14185e7faa01,0x40d4260029482b60,0x55dfe4c0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x18 : K true T tab 6 D6 g7x18 = true := rfl
def g7x19 := groupsOf bank shared 7 (fields 9 9 102 [0x9040c55810840a07,0xe2c1405a90003025,0x6412dac08c2d0281,0x7b5819cc26500c09,0x5904b616700b4120,0x1048030628400302,0x368803819a1ad778,0x5b4f800960d1a16d,0x3019376affaf59e,0xa80604b2093c1923,0x40cb2ffb535a0b01,0xe4b068d0801b9181,0x603315bdfffb1a93,0xc09641178b2460,0x1305f08cc8c70])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x19 : K true T tab 6 D6 g7x19 = true := rfl
def g7x20 := groupsOf bank shared 6 (fields 8 10 89 [0x7c896c20ff040a08,0xc14169000c07cb0,0x406667fca179ac60,0x89f4b415b593b8f0,0xb60406c87fc56ff1,0x29ac00304b4b823c,0x4199813ff04064f,0x181de0a82e90c12d,0x4b41013129093fc,0xffc76ff230517b53,0x78294424ff0808da,0x54067c00c12c7c10,0x1aa701838])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x20 : K true T tab 6 D6 g7x20 = true := rfl
def g7x21 := groupsOf bank shared 21 (fields 8 10 289 [0x4b1f22bac1030a07,0x221d13121f9f0030,0x21ff0303079cec6b,0x5c0698c12c74916c,0x2d0630f254841c1c,0xb7fcc8080a9c00c1,0xb415be24108069a5,0x766571a1709b4304,0xc5b59626803060d0,0x96d0807c403a1308,0x207a7304b415b6d4,0x81bb0ff6353073e0,0x69a6888c4aa5e300,0x12d05ade6680c180,0x20268101828bebcc,0xbfd586f78c12d059,0x4b415d879a0406fc,0xc40407430904a930,0x48a4304407415b5f,0x415b54cf02069c89,0x51d2070602a4304b,0x22803ac304b415b,0xb08076e7fd74ff66,0x900304b415b1a2ed,0x80676649c013008a,0x48c12d05ac14ff0,0x3fe54880ca40aac0,0x2d05901bff07061f,0x5050a43a7c0048c1,0xc2024ff040782ffd,0x4b01280c12c7c894,0x41411a093fc141a3,0x6fd6a1e14a2304b,0xc12d04fc7024ff05,0xfc18190c20141a8c,0x39f302e1d415b093,0x4ff0606480513070,0x81a80c0b07d056c2,0xffd40145])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x21 : K true T tab 6 D6 g7x21 = true := rfl
def g7x22 := groupsOf bank shared 13 (fields 8 11 191 [0xf912d821ff030707,0xd8e8603d58017a60,0xadcdc0040183020,0xc18b77f81cfa5a,0x3e880e82b6073fc2,0x2b5b4920c0e160d,0x66aa2e0b6a609682,0xb11c2500b07023fe,0x841039f00304b415,0x908119d1fbf250f1,0x4b1f220a51b0730,0xa060e060f019f003,0xb5e3e26fd050652a,0x406b70c2fa200304,0x184618950e807ff0,0xfc1c14047fcd8150,0xdb20060968cce04f,0x50614dfe4468380,0xf9825a09697024ff,0x27f83833bb333b1c,0xe9800249d2d19581,0x120d01183fc30a83,0x304b033e5b049fe,0x5320a091c2103a10,0x25a0ad824ff07064,0xfffaab8495cf8a0e,0x1c85b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x22 : K true T tab 6 D6 g7x22 = true := rfl
def g7x23 := groupsOf bank shared 27 (fields 8 11 377 [0x720ad821ff030c07,0x1808480d000181e8,0xc23ff8e4b2ca9060,0x82b62003bfc18101,0x6109fe60054e6096,0xf7b415bc04221030,0xb59082030b8ff079,0xff8201cfbda0adcb,0x316c7794840c191c,0xfc840c1a480a88c2,0x2213ef6829a1c00f,0x4656007fe420e0c9,0xbe1a100da800304b,0x415b3eb82d050656,0x4069a0643c9a04b,0x19f7b415b0de92d,0x405be83b06063513,0xff501506079f304c,0x5a0ade1b00283447,0x8507f8502d000182,0x8c12d056efd900c1,0xd7d759c141d940a8,0x2a0068c00c1a8896,0x1a8896ef19c101d5,0x4241e500e840048c,0x290c12d056c4695b,0x3f7febedc197c203,0x3187ca7060705ffe,0x75d0a3ca2304b414,0x14d0e65be0607db9,0xf7f1e3d02a9304b4,0x89ac0a7f8282960f,0x180420128c01ec7c,0x9682b610073fc0c,0x3bfe120f38073e6,0x5a9303d0e415b07,0x8bff3e223c610802,0xd053438127f82838,0x3fcbcac06ac4cc12,0x12734049fe0a0c18,0x78ba477019f304b4,0x8d82112d824ff070,0x9486008151801825,0x48896c127f830384,0x8c2c0c0a9060c160,0xc44b6093fc1c1d0c,0x3a194c003060983,0x24ff0a0623ffe1a1,0xd28018258d932d8,0x31686021f1103860,0x12c34d144177f820,0xa9584e80c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x23 : K true T tab 6 D6 g7x23 = true := rfl
def g7x24 := groupsOf bank shared 12 (fields 8 11 183 [0x4b0d34bac1030407,0x40306091f3da430,0x4703a44b415bb669,0x1f225b6db2040708,0xad35da0405a2304b,0x4097f890503ba7ff,0xc067c01ec7c88294,0x4a7fc670c7594348,0x9682b6bf4a3e0e0e,0x40c1fe18103b4460,0x15b2b9a5e0a07be2,0xc150c1805a4304b4,0x1670607939e3c5f7,0xda400304b415b2b9,0xc4028394aff041c1,0x19d01825a0ad9b32,0xadab6683033587d7,0xffb1094f801825a0,0x22204ffc281c9819,0xc033e00f63e4414a,0x60d79ea303242021,0x304b411a41049fe0,0x27f8303c77ff02a0,0xc00386c1d2d056c1,0x1b1ac7c8ec])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x24 : K true T tab 6 D6 g7x24 = true := rfl
def g7x25 := groupsOf bank shared 6 (fields 8 11 87 [0xf912d80aff1a0a07,0x9381034f800c3d8,0x4181cb47f8a15860,0xe9cc0c06d056f890,0x7fc18198989bd001,0x3406e9682b60e07,0x83182700dff00bfe,0xc12d050864127f82,0x339fe5f7fc98067c,0xf910e9f024ff0607,0xf84938100d20c3d8,0x82b6093fc0c1aa8f,0x1101b3e243c96])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x25 : K true T tab 6 D6 g7x25 = true := rfl
def g7x26 := groupsOf bank shared 37 (fields 8 10 536 [0x1f225b5fc0040908,0x15c0101a200304b,0xff14060a07bf9029,0xe8001ec7c896c0a,0x96102f01bfc2420,0xd054428ff0604061,0x4141d60498280c12,0x300e3d415b05ffc3,0x1f0607c8595122a5,0x8848c12d056c05ff,0x28241b54d450380e,0x1a8000c131016f65,0x241da93488c08050,0x94c038f5056f2d60,0xfd78ec48e4882432,0xb4151c6670406fa7,0xa0807c2672eb3304,0x2b129074b415b899,0xd6bff189a7d712b0,0x38f5056dfe90141,0x8587fc87ec0a88c,0x4b1f220a515fc409,0x9e0c0c15049f0030,0x415b5ec50406bb05,0xc07c66026a4304b,0xa5300b40415b31f2,0x5b5284733e082f01,0xc7c8181cfcffafe0,0x180694c01915056c,0x6cc7c8081c70f854,0x141c06acc0092505,0xa41d2d056cc7c8,0xf0506403fc2c3e9c,0xc12d04296c1af,0x93fc101a20d8ca8,0xd02a07b1f224318,0x2b093fc181dd0ff,0xc231aad12304b413,0x93fc341d33ffda3,0xad0012304b412a31,0x1164160305140a01,0xf0807bfbfc9cacff,0xc12ccc38294424f,0xa9dc418a8745a7c0,0x4b39085b093fc0c1,0x24ff0206560ca030,0x180a94c830f5056c,0x90e3d415b093fc10,0xc0c18ffff7304a13,0xa13d0e3d415b093f,0x56c24ff0506a701,0x37ff6806850438f5,0x5b093fc101b41ff0,0x8cff01a1470e3d41,0x56c24ff060671bfd,0x9541284012038f50,0x6c24ff070678bfcd,0x383684c034f905,0x4ff06062d7fd9071,0x3684c030fd056c2,0x93fc18192f69486,0x6413a1300b40415b,0x6c24ff0406f3e342,0x4c500684c0250905,0x843415b093fc241a,0x23e08060da100300,0x56c24ff0506614d0,0xfbfc0684c019150,0xb093fc1c1b9eff50,0x60605a9300348415,0x606b33fccfff301,0x645d2d056c24ff,0xfc0c1b35f0081694,0x4a0151b4b415b093,0xb61])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x26 : K true T tab 6 D6 g7x26 = true := rfl
def g7x27 := groupsOf bank shared 11 (fields 8 10 157 [0x4b415bd34d030707,0x3fc1dff6c11e330,0x3fc0c101d20ff730,0x109f304b410a6204,0x5bb0522109079380,0x5a48249f00304b41,0xfd260206f87e1434,0x5062ca7304b415b,0x4b1304b415baa79,0xa5e8101888ffd10d,0xf423fe88c12d056e,0x958e05062cffca1f,0xa8ff0e9f304b415b,0xa441c1826ff6f7fc,0x4088aa0c12d056e4,0xff0806347fd8455b,0xac0038c12d05b013,0x7aeffdc4881d3cba,0xcb84c294424ff050,0x1d1438568000c12,0x4b043d0a51093fc2,0xf71e272102a00030,0x4e])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x27 : K true T tab 6 D6 g7x27 = true := rfl
def g7x28 := groupsOf bank shared 16 (fields 8 10 250 [0x88c4a821ff030607,0x146024128800c1a8,0xb415b063fc301818,0xd8cff031d8aa0304,0x5131da180807293f,0x77101427d5304b4b,0xd91d2d0706754cc0,0x442f0ba0009a225b,0x312af62d08067451,0x5205180fa0009a22,0x415bd94a08070b44,0x3a04090e9f01304b,0x424c101aea0cff16,0xfc821a90c12d056e,0xb415b76ad0606367,0xdff1d1803a000304,0xc58ad6cc7c80c1c6,0xff01018041698c12,0x3fc5e7cc12d056c9,0xc04ffc1c18eeffb8,0x206a000127b1f226,0xc1dff0807a8795c1,0x81a80c1a888c4a81,0x70ff44ffc387eac9,0x10e2924093fc301e,0x5050c170a9f304b4,0x1d1ff9cf51ce9de1,0x1f220a51093fc302,0xb1103b50012304b,0xe7ff520e5d1e1402,0xe3d4656093fc1c18,0x41116200f01a5300,0x459056c24ff08065,0x484c880e8000c0d,0x3d48])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x28 : K true T tab 6 D6 g7x28 = true := rfl
def g7x29 := groupsOf bank shared 42 (fields 8 11 633 [0xf912d824ff000907,0x1038681518018258,0x40c2c1f64817fa51,0xae800c12d056f2d5,0xc14dc1dc4281c206,0x74ccb6060c0e36ff,0x44a2213e00609683,0x8374bac806080e3c,0x100e1e207b486096,0x4b21205b043fe06,0xf301a221103a5003,0x6c10ff8182838a6f,0x2c0a9400f8f47c89,0x43fe06100e77ffc,0x3a20037441f225b,0x30807cf1d05070d,0x18258f912d821ff,0x39434061f8681518,0xc70956c10ff81830,0xc88881c369400c12,0x3250b6087fc0c0c1,0xe140e0c03486096,0x304b1f225b03bfe,0xd050f030c0102a30,0xad80aff1a09073f1,0xa40150001825821e,0x1418a07fa76f0714,0xe768082b600ffc84,0xe420a0d58f21c0f3,0x39f3a41415b007f,0xf9083831b1ff5a31,0xe7c00dd11056c01f,0xa0c55bfeb089a40,0xf3546415b007fe42,0xf220806a3098b039,0xd8801825a0ad802f,0x8383356304b88401,0x4d41825a0adff12,0x968283ad04840781,0x2539825a0c61e44,0xd0bc0c18b17f8599,0x1c341a84c12d056f,0xc12d04254ba4e828,0x948843affc1c3e7c,0x3e04070e5fec226a,0x2a4304b1f225be5,0x5bb62e3f0c070703,0x4330da500304b41,0x7c854565a3d1e34,0x304b415bb6155808,0x5c091c130c01a400,0x1f225b07c4580608,0xff261402a400304b,0x60528df3281033d2,0x8ddb4010306cf984,0x4038386cf9846052,0xcf891825a0adcdc,0xa03830408c8122e0,0x186d09825a0adc7c,0x141a0e7f90bf830,0x80e7cc12d056d9ef,0x40013fc241f19e86,0x7400060963e44b6,0x715123feec120204,0x8f912d8381dff080,0x96b9a58087d49825,0x6c0c10ff8283a73e,0x18129400c12c7c89,0x29620093fc20195c,0x26a0830033e60968,0x24ff030629943feb,0x681549825a0a4890,0xc89204c127f8283a,0xd807c341280c12c7,0x96826254093fc141,0xf24e4e651441a60,0x4b41312a049fe04,0x24ff09070da2113,0x4530c1825a09895,0x6e7fc81290058090,0x6542eb6093fc1018,0xe120f400a0d46609,0x12304407415b049f,0x3a132b070505ae00,0xd20ad824ff0706da,0x77f8f8301cf98089,0xbbfe57ffc3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x29 : K true T tab 6 D6 g7x29 = true := rfl
def g7x30 := groupsOf bank shared 17 (fields 8 11 245 [0xf913101aff030707,0xeff858b83d918258,0xd2080e0e48d2ffc1,0x194800963e44b76c,0x80e07cd37bfe2c04,0x400304b415b6d5e5,0x2ff21112b01020aa,0x583eb123f616083,0x1825a0adacb92c,0x2a300c818b8481d7,0x6ecdc01818fbffd1,0x2830069400c12d05,0x2d195a8a041c1984,0xfcf0309c0c3e98c1,0x682b6d572060d2f3,0x2060dffe073e609,0x2a53249415b59ca,0x474b415b59ca0406,0x50183486ff0301a1,0x300d2a425a0adace,0x825a0adac6582030,0x6eb03033e5a83569,0xa1385519825a0ada,0x4379418199aff9bc,0xc1c3af4012d2d44c,0x6254093fc1818200,0x6d2a304d4c609880,0x28824ff070828bfe,0xcf8018091c8f9105,0x7f81830b028a0a80,0x7c00c13100294412,0x52b6093fc181c36,0x858341d4c3260963,0x5e4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x30 : K true T tab 6 D6 g7x30 = true := rfl
def g7x31 := groupsOf bank shared 14 (fields 8 11 196 [0x7b416c7879210306,0x890838345dff2faf,0x80df8003da0b6106,0x60c05ffef40e7f8,0x33ef682b742aa5a,0x25bf62d04072e1fe,0x60204a100127b1f2,0xf304b415be63d040,0x141cb1ff81eff119,0xc1a8896d660128,0x180e0dffd4c6a80,0x800609682b60f88b,0xe2268581a38360b4,0xc1c757f86eff1e9f,0xc12d056d7d5db41,0x233ff1100bcf4369,0xf63e44b6a7a00e0c,0x2017fe4224094600,0x4b417517f208060,0x66ffc76f04a8003,0x6c1c0eff8303db08,0x43c2a7cc0949905,0x60e077fc0819bde4,0xe0a0c054e649282b,0x9f304b412833049f,0xf830307dff110909,0xe7c10b12d056c127,0x2adac5c680])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x31 : K true T tab 6 D6 g7x31 = true := rfl
def g7x32 := groupsOf bank shared 21 (fields 8 10 307 [0x304b41aecd030406,0xc10203400ff019f,0x4b1b04225b087fc,0xf0406061301a5003,0xc7290c12d551c20f,0x72affc91ff5f7fc4,0x4b416c20ea08080,0xdb22b170e2c9f003,0x9056c12ff120906b,0xc74a548303a81b43,0xff190a06ebb80dbf,0x3e9800c12d19580b,0x8ffc50a030381858,0xb415b1eeb1a0a070,0xa128a0508d400304,0xc6818190bff1156c,0x7a7601b415b02bf,0xf31f0d076b0e5e63,0x30aae304b415b11,0xd9652d1e0b431404,0x6face0101d2420ff,0xfd28527cc1101d05,0xc405bbc670406057,0xa06060302a400304,0xe0aa9304b41796b9,0x76d9a0706de56182,0xcef1d4cad304b417,0x4ffc1c1c96ccff7,0x9f00304b41095211,0xcff313fec039ff03,0x415b1104ffc18183,0x76030a030ba06d0e,0x5016c1c1dff0207,0x8ffc0c1c1690c12c,0x5a4304b0d345b010,0x8bc9c24ff0506d20,0xbf00cbc42d4c12d1,0x1b411d3e093fc181,0x81ff52f8440ea060,0x704415b093fc101b,0x81a71ff03039f304,0x30410a415b093fc1,0x4d2e1705a000])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x32 : K true T tab 6 D6 g7x32 = true := rfl
def g7x33 := groupsOf bank shared 7 (fields 8 11 117 [0xf9136010ff030806,0x209078601d0003d8,0x94410ff818684072,0x41abc00c12c7c882,0x549ac18b80c202c2,0x15fe34120e123fed,0x1ab007b0d12225b0,0x9074f2f05812f283,0x25a085288d00aff0,0x4e491d8181560018,0x116c127f83035208,0x70202c0e80c12cf4,0x5b049fe0a0d3bbfc,0xff69a40030135722,0x93fc181cd5ff9c5,0x40001a2a1c9682b6,0x6e5b013fe6d])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x33 : K true T tab 6 D6 g7x33 = true := rfl
def g7x34 := groupsOf bank shared 26 (fields 8 10 403 [0x74f803ff1e030c07,0x6064d07e7c01ed04,0xffdddcc2eff1cbfc,0x6c21ff030607c303,0x9c602ecc20a12d05,0x65a0406084ffffb0,0xfa400304b415b5f6,0x1c9aff047fc7817f,0xf225b02bfc54141c,0x16501190d02a57b1,0xf225be4251a05073,0xc05ff3014a5007b1,0xc7c896dc26468201,0x8e6460c4427c01e,0x1f5b02bfc68281cd,0xe1f40a5007b1f03,0x101a78ff1baa1b06,0xf7b19285b02bfc68,0xc7c18186dff310c9,0xa5007b1f225b017f,0xf62d0b0706141202,0x47a100304b414615,0x97fcbc73ff305611,0xfa4e8241d84ff570,0x41c0a905cc12d056,0x6683280193fc080,0x304b4656db4809,0x3b0c0703041c10a5,0x304b4b51cb580c06,0xf281c0d0403bd00,0xb07307072b59373d,0xa49f00304b413526,0xb0141ee0b9ff0b1d,0x3accc12d0470fcdf,0x1cc7c8281864c074,0x246c0e8c00c12d55,0xa41ff8326ffd481c,0xc12d0968c7c8101,0xff0a089e7fccc46b,0xc12c7c8829444413,0xc85c2c0824127c00,0xb0f057fc0c1aedc4,0x4068803a4304b415,0xdec64a074f824ff0,0xff050615ffd341a7,0xca80c12d044d2024,0xc181c16ff41bfcd8,0x304b28190a51093f,0x1a590cff0e169f00,0x4b1f2756093fc18,0x607140f0104a1003,0x12c6814896c24ff0,0x91ffc1c40569000c,0x3844896c24ff0406,0xfc101848080a8dec,0x3a4304b1a275b093,0x49ff010])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x34 : K true T tab 6 D6 g7x34 = true := rfl
def g7x35 := groupsOf bank shared 8 (fields 8 10 124 [0x4b41ba7a47030607,0x7ae1d0b399f0030,0x304b413189c10307,0xfcd9ff1b2259089f,0xa5111f1210b07b7b,0xf092b6c9f007b410,0x2fff05ffc09ff08e,0x2d056f1d70141be0,0x241dee34406a80c1,0x38c12d056f1578,0x1ffe183d7c6416ac,0xb415b9f840506470,0xf30ffcd4c179f304,0x12c34d230f2d8141,0x63dbfcf820aaacc,0xe304b41bac407,0xf157fc881ca001ff,0x27ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x35 : K true T tab 6 D6 g7x35 = true := rfl
def g7x36 := groupsOf bank shared 11 (fields 8 11 183 [0x304b9c85841a0806,0xf8a6ff14b6149f00,0xba8c0c0e75bfc05f,0x50153e6096821c9b,0x66d0907496cbfea4,0xf9f004b1f220a51b,0x7f8daff090116200,0x2d06e945cc1c19ab,0x1ffdae002c667cc1,0x5bb0730c07673fe1,0x3019f00304b1f22,0xff0516180a010e07,0x5a0add0418283517,0xc287fc009094f982,0x12c7c896e1678241,0x1745054040e8000c,0xb665e2120e4fffc8,0x218055460963e44,0xfe160f98e6266010,0x304b1f225b04041,0x8810726100709a90,0x127f830315b02fff,0x3006d8c12d04412c,0x6093fc181cecd044,0x7660024520e9682b,0x13e703e4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x36 : K true T tab 6 D6 g7x36 = true := rfl
def g7x37 := groupsOf bank shared 14 (fields 8 9 200 [0x2444b621ff030507,0xc4a1805480060b0,0xda1c82b7ec5a0e,0x100e4e24bc061740,0x2460d444b7b294,0xcc0b0466034033e,0x60d444b7a6a00c,0xb60c0c7c92280548,0x224168609682b790,0xb733140c0c4e6d20,0x1a144e21c4609682,0x9682b6f94e0a0d7b,0x140e43a690033e60,0xcc12d04c4a849fe,0xfe8065c85c1d4f30,0x4ff0506cb18ffdf3,0xb480060968236802,0x95849fe0a0c4360e,0xd4c9b140008b92d1,0x9f812d893fc0c1b9,0x7f82032e06cf9825,0x2fab4d3813415b12,0x93fc241a73fe2eff,0xd5018198c20ad8,0x283c090850c26981,0x40a3d415b127f8,0xa6231201a03])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x37 : K true T tab 6 D6 g7x37 = true := rfl
def g7x38 := groupsOf bank shared 13 (fields 8 10 191 [0x6c996c21ff030707,0x68c00c0e9400c12c,0x56d4f20201018d0,0xd64ff0b3fc0e7d2d,0x410a51043fc50141,0x67f8d32019f304b,0xa0304b415be14203,0x9c85544a08066b06,0xfff2b613a000304b,0x6f4d401c1c99e308,0x50100a80c12c7c89,0x50c578101810a524,0x7fff43967cc2316e,0xa22312ab66d0607b,0x60f54192604a2306,0xf304b415b5ac9060,0xddffc06ff0b8e1d9,0x3e4b4b5131f20806,0xff3f7b0b011cb500,0xa511e01bfc141c43,0x85d30339f304b410,0x429447008ff0907e,0xcb8087022b8c12d0,0xff0906263fcb91a3,0x8400c12d05402c24,0xca7ff1dbfc70a006,0xfe367f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x38 : K true T tab 6 D6 g7x38 = true := rfl
def g7x39 := groupsOf bank shared 28 (fields 8 11 437 [0x1f225bcb55030808,0x7c090422ba00304b,0x5810ff040406b531,0x3371953801825a0b,0x4d112dde268d038,0xc31ffa98d12064f8,0x9682b602bfc68141,0xf0e0501ffe001860,0xad98e890838387bf,0xa506a50ed21f1ea0,0x64e180e8b3fc75ff,0x34a00609682b6639,0x5fee224126a105e0,0xb16828305cff4904,0x8455803d8c942df,0x5a0b5e4a502837b8,0x383eb0785d000182,0x182580a02dec258,0x51ffb7a80a01520,0xc7c896ed85560202,0x41448740eb800c12,0xd056f1578241c78e,0x825c096880034c12,0xf1578201c4a110ce,0x8c58e8c44c12d056,0xc0e9b3fd7971321,0x2e609682b78abc,0xb07473fe64020742,0xe304b415b892d6d0,0x42e07283a010203a,0xb4281cb8ff830ff0,0xb800c12d056dc119,0x17fdbc24b814040e,0x31856d0807101fe0,0xf03a400304b415b,0x684838365003ff38,0x1d71825a09d905b3,0x7fcc17849402838,0xc7c896ed9b4301e4,0x2c20bc240790c12,0xe52b53fd8b10546,0x60963e44b723240e,0xcb29602522c0d3e,0x3e246096835da008,0x703bfe040c066c03,0x30702a75526415b0,0x71ea0ad81022ff0,0x127f8203e9815398,0xa88c12c7c892844,0xa7c093fc1c1c04ac,0xa090344186096823,0xff0506ed44ffe38d,0xf80182e180528824,0x3fc1c1a0b7f84824,0x4a00601e788cac09,0x2b0ff261fe185421,0xdcf5056c127f8103,0x6093fc2c1832901c,0xa03400060088e82b,0x70c8a421428246])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x39 : K true T tab 6 D6 g7x39 = true := rfl
def g7x40 := groupsOf bank shared 21 (fields 8 10 310 [0x54c201cff080306,0xa05071bffc0e7d2d,0x13cb07c896c0aff1,0x57810196cbf127c0,0xe540a80c150e16f1,0x415bb76c0506833f,0x7adbf2f0e9f304b,0x18304b415bb66d0d,0x903141c02119f00,0x201841ffeb49484b,0xe89092d056e6e20,0x6f73fde500c5515c,0x304b415b849f050,0x141bb0ffbc0b03a,0x84694c12d056dcec,0x72b10706037fc947,0x330506a3304b415b,0x6b56bd0506ca5618,0x1f2a08a700304b41,0x4b41302b5fc40407,0x281e47ff2b1da430,0x7cc12d04a8c57f10,0x94e47e252c6894a2,0x2d05ad0f40101a69,0x4080cbfc183680c1,0x12c7c896c1c1dff0,0xc242098101a7c60c,0x304b1f225b03087f,0x3717040b03a60018,0xf093fc141995ff1f,0x204a3007b1f221c3,0x3f093fc141f51ff1,0x512fa712304b411c,0x1093fc2c2039ffd4,0xc00301f2c1f220a5,0xf1f211e64180a02a,0x5b093fc181fd021f,0x5122a519170e3d41,0x93fc181a1fff5410,0x702a01c144b415b0,0xc24ff06067617130,0xc5c1a7c68592d056,0x37d885])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x40 : K true T tab 6 D6 g7x40 = true := rfl
def g7x41 := groupsOf bank shared 13 (fields 8 10 196 [0x415b11f11d040607,0x4ffc74ff5da4007b,0x96c12ff120707f78,0x4041a7c0061ec7c8,0x5b3c484281a060ca,0xdc580de7c0049ed0,0x1c84083ffff829ff,0xc12d2d44c714b414,0x3c201e6c9c0c9ab0,0x7c00c12d056d7cd6,0xc6bff2115173fc4a,0x416b70a3050610bf,0x9bff2f08a700304b,0xc12d056cff901c18,0x4ff173fcf82c5684,0xd056cf39c181b4aa,0x197fc0c10128cc12,0x56ca3ec101af1ff,0x7adbfc2c2ab0c12d,0xc7c896c4413ff0d0,0xc2c5c580a800061e,0xc18a84d706c084c9,0x306824312a093fc0,0x6c24ff07060224a6,0x5c680a80b40d2d05,0x4ff06062760ffea4,0xe7c00942d2d056c2,0x15c68581])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x41 : K true T tab 6 D6 g7x41 = true := rfl
def g7x42 := groupsOf bank shared 20 (fields 8 10 269 [0x1f225bf62a030707,0x932f0e070ba7007b,0x2d056c13ff110507,0x19b1acdc2ecca41d,0x7cc12d06d2d85010,0x17fc7c1c1fc83406,0x203a2131d4b415b0,0x80c1940ff4343842,0x2a7ded056c1fc8a,0xd056c1fb8b80c1ab,0x65178201eb02a7de,0xc1f1000c12d2d44c,0x5781c1d94d13c0c1,0x69000c12d04155b1,0x588101b482078404,0xd582690c12d056f0,0x225bc0630506627f,0x7fb1c0c01a47b1f,0x304b4b51318b6705,0x6705076422071fac,0x3da4304b410556bc,0x5b978c050632090a,0x7bff0c05a07b1f22,0xb822ec40a0670bfd,0x412080eb500304b4,0x782ffcecff551d7,0x38f5056c7806ff07,0xfd9108781006ccc0,0x256c24ff02060cf,0x3fc10181688c12ce,0x2cff304b370a5b09,0xb093fc1018441038,0x70308a3304b340d5,0x7c896c24ff02060,0x93fc10180a946d8,0xf807a73e221b415b,0x89])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x42 : K true T tab 6 D6 g7x42 = true := rfl
def g7x43 := groupsOf bank shared 9 (fields 8 10 148 [0x4511c21ff030d07,0x213c0c4ef800c12d,0x83fddc84537869c4,0x4c4a81bff0907076,0xdc9c40866c4c12d0,0x5ae93a090720bff8,0xa45c0fa6304b4101,0x2022edff444e2ab4,0x38c12c7c896cc7c8,0x114bfc5814069400,0xd345b26fd0807773,0x9ff272a33a2304b0,0xff0306827fc25489,0x12882e3c88c4a824,0xa51093fc101ea0,0x7480d9f00304b014,0x12c7c896c24ff0c0,0xc401c102e8c0038c,0xc1018da288275106,0x9f30580b295b093f,0x87ff0e04])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x43 : K true T tab 6 D6 g7x43 = true := rfl
def g7x44 := groupsOf bank shared 15 (fields 8 10 238 [0x7b415ba16a180406,0x84301ccbffa5019f,0xe304b415b00ffc,0x4870051d4227a20,0x23c1819f9ff5264c,0x41e7c00c1a8896e5,0x11db6d82c1db4802,0xc80067c00c12d045,0x8da726ffc58182c9,0x4b415b3108ea0b07,0x1b1f110302019f30,0xcc0c1891ffbe832b,0x345e7cc12d2d44c3,0xc12d2d449bf42018,0x70201038681e8800,0x38f5056c9bf4241d,0xb474200808be88c0,0x824ff0607153fc88,0x8128858c1a888c4a,0xff05068bbfd20609,0x4a7cc17cb4c4a824,0x1093fc2c1e1dc46c,0x39f00300744410a5,0x771062a0b0908140,0x904294424ff0907a,0xc4c840e7c00c0151,0xff0407967c7302bf,0x80c0092504294424,0xb093fc1c18d46c32,0x502a0002c044b415,0x7fc101817ff4d4eb,0x249f304b2b160a1d,0x403fc13ff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x44 : K true T tab 6 D6 g7x44 = true := rfl
def g7x45 := groupsOf bank shared 17 (fields 8 10 246 [0x4a0141bac1030807,0xff6985291fe10030,0xff030707217fd02,0x60e7cc12d04753c1,0x1a40ff96287fdc40,0x813415b087fc0c10,0x64d3fc5dffab003,0xc12d05ac0eff0603,0x6f2d60381ce4ca9c,0x88240eb8c12c34d1,0x2ed07c18e044a044,0xbac670406673fd5e,0x79508ab00304b416,0x4b0d345b7fa4070,0x1ff3c422d02a2003,0xc14f16cc7c8141dd,0xc1d1004140694c12,0xc12c05016cc7c80,0x13ff040728bfc56b,0x1e90c1101d056c44,0xc19ff05076bffc34,0x27c00c12c34d16c2,0x1dff05066dbfda03,0x5ada7ce04d056c1c,0x424ff0706900f3fc,0x438067cc12d05680,0xff0406183ffcbb13,0x6851d2c34d16c24,0x3fc2419c1ff633fc,0xa100304b073a5b09,0x46ff151d1b0b010f,0xb023f5b093fc1c18,0xfa215110107a9304,0x415b093fc181984f,0xffd702a200301e2d,0xfbff0f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x45 : K true T tab 6 D6 g7x45 = true := rfl
def g7x46 := groupsOf bank shared 12 (fields 8 10 157 [0x5343820ff040707,0x6c914c143684c12d,0xb9b82060306237fd,0xc1a3eff02a04b415,0x4b41401b07bfc180,0xfc90201896ffcaa0,0x8a600304b415b003,0x70406037f2028251,0xf019f308c5ba7354,0x74500b07d1bfc36f,0x10129f304b415b5f,0x2453ff3539f10c16,0x56d650a20101892,0xb65ff02ffc7e812d,0xcc12d05e4ef28101,0xd177810180eec3a7,0xad4183a7cc12d056,0x4c12d056d137c081,0xa51093fc10180a9,0x61e0ca000463541,0xc12cd82d6c24ff05,0xe37ff04c40684])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x46 : K true T tab 6 D6 g7x46 = true := rfl
def g7x47 := groupsOf bank shared 23 (fields 8 10 390 [0x896c0aff17030907,0x741448227c01ec7c,0x87fc0c201cbf7404,0x4a0007b1f221d3e0,0x41c41ff30734d010,0x1ec7c896ed94c682,0xc5068102c0a8c0,0x5b02023fc681c1c1,0x1b0b0d09a0304b41,0x6fd8b4141becffa1,0x4cad328c02204889,0xc12d056f90fc241d,0x94a004100a7c0060,0xbcb58090819ffe14,0x3ae0018304b1f225,0xe075c090e1408010,0x18304b415bcb580,0xe14090a020103a10,0x8080608185809040,0x5a0007b1f225b9b8,0x20b0844070614140,0x18304b1f225b31f,0xf301607060601a50,0x15b31f20507c5801,0xe0b0306ad08284b4,0x874f81c1dff08073,0x98ce404667dec7c8,0x24ff0706107fc788,0x581e7cc12d05501c,0xf0306f8ffd68fd3c,0x2b0c12d05482424f,0x8024ff0507eaffd0,0x74329460c12d04ec,0x25b093fc181e705c,0x202a500183e3d1f2,0x96c24ff08074a070,0x436940060c9247c8,0xb0742bfc802c601,0x2cc12c7c896c24ff,0x341c1448040eb800,0x4ff0a07567fd9021,0x28834c12c7c896c2,0xc20e84c1c1418304,0x896c24ff0b07077f,0x83a880044c12c7c,0x7ff9c38181c401c,0xc7c896c24ff07074,0x13c7004329454c12,0x225b093fc181d902,0xd250da517304b1f,0x4ff09073affe18ff,0x2b860c12c7c896c2,0x17db4b42d5804701])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x47 : K true T tab 6 D6 g7x47 = true := rfl
def g7x48 := groupsOf bank shared 63 (fields 8 11 1015 [0xad803ff1e030607,0xfa1078a87521f1ea,0xffc780c241d4bf,0x9a3803426e8882b6,0x8073d14fff3c073e,0x25a0ad801ff20030,0x7f9d51268c00d298,0x848060e0e7d7fc43,0xc30054a609682b7f,0xcd406101066165a6,0x1400060963e44b76,0x7067fe56ca0c042,0x304b415bb66a0306,0xc0749224201139f,0x304b415ba57b03,0xe710924500301a1,0x982850393dffde15,0x652801825a0ade5a,0xfbcf77f9c2f09850,0xb796a010120e36bf,0x724412194a609682,0x3a12ff01bff23d2,0x1825a0adbfce0404,0xc4a8c410ff851951,0x19fe300c0ecbbfc,0x5ca000304b231e5b,0xf8d0303628e83fff,0xe8800c12d254c057,0xc9cc42c1dc3602c4,0xb69000c12d056f2,0xbfffa2cac580d747,0x44b79648680c10c2,0x228c58774a60963e,0x82b7964868120e2a,0x823e385b48006096,0xf340a0726021fe56,0x69f00304b1f225be,0x7152179081605010,0x4b415bcb193f050,0x3836ff8f44a5003,0xc1835112deca504,0xff9a19861185d000,0x2e72250960281811,0x79b4a470470000c1,0x6b0100ea07fe609b,0xb4800609682b6e0b,0x7a103dfeaa1a5e1,0x304b415b18b35807,0x7d3c42d090fd100,0x304b414e0dcb5805,0x403846ff0409e000,0x29825910fade5ac0,0x3b8503ca7981a065,0xf1e8f912de5ac020,0x4ad03038f1a81529,0x280cf98258f912de,0x7332f0483e2d6c58,0xc02d2001825a0c61,0x41c3bffcf5cb18e0,0xcc160d16cc651782,0x42cbfed4e03c972,0xbc55e05061c323fe,0x99502a000304f3d5,0xb418c2e5d6706070,0xcff043207a400304,0x25a0add5bc030314,0x302840201835418,0x529924a0adc4cd02,0xadc34e84834b2802,0x30048185cf9825a0,0x80141ac8017f9e1a,0xe6e27cc12d056e0e,0xa40c07373fe163fe,0xa200304b1f225b7f,0xda3b18151d020602,0x415b77ac050644ac,0xdff251718a5304b,0x825a0adbad703030,0xc04ffef2b2ad2001,0x12c7c8a30fecc281,0x859434940aa400c,0x56dbed00c19e1954,0xe1bffc0e7cc12d0,0x609682b66207de14,0x68141620020a033e,0x82b669de0c0ce638,0x1ffe12101f3e6096,0x2918f9038341dff0,0x960f83d2801825a5,0x6cc7c8281ef454ff,0x701c3694f8f47c89,0xe0effec18c3c0468,0x963250b663e4120,0xeee2e02020e0d4a6,0x8f901030abff00ff,0x30300d59924a0ad9,0x5cf9825a0ad977a8,0x3491fe02ffc127f8,0xb1f225b25fe0807c,0x71803050a9f00304,0x7c02ff85030c1ff0,0x38067c00c12d056c,0xe167fe345004280c,0x1f225b18019fe160,0x53f070c9f00304b,0x383ba87eff2a4320,0x12c34d16c400a7f8,0x9212408d44e8000c,0x96827046093fc0c1,0xf0d0714ffe073e60,0x18258f91111c824f,0x890887808100d280,0x7f83030295aa9405,0x1a94c12d04492412,0x93fc201c98da7420,0xe0060963e4412a40,0xf187fe3a1608053,0xf9103aa024ff0a07,0xa820582508018258,0xc24180bff944b820,0x60963e52a8093f,0xfe082a0602160942,0x10ad824ff090625f,0x848081d700182590,0x127f81831e880a00,0x40e84c15454896c,0xa3e44b6093fc1c18,0x4281c880817467c7,0x1f225b049fe0c0c9,0xff48020ba500563d,0xc896c127f838303f,0x9146c043294ed007,0xb049fe0e0c907fc1,0x20e01a13a411f225,0x824ff09066c073d0,0xd0801ba20f912d,0xcffd027f8a038107,0x1f225b049fe100c7,0x1b020e01a1003546,0xbdff03])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x48 : K true T tab 6 D6 g7x48 = true := rfl
def g7x49 := groupsOf bank shared 11 (fields 8 9 191 [0x4b4b5131d1210c07,0x442f590718ac0030,0x1ccbe1fe34a2ff06,0xec7c896f9048b42c,0x3540201c082e9401,0x2cacb41c1c68093c,0x4c0a9401ec7c896f,0x25b4b4281c247c1c,0xb00c2a95ec7c896e,0xbffac7fc2984bc44,0xf225b70862d0b075,0x11a0c4604ae007b1,0xa0c0e60ff55080a6,0xe00f63e44b6638a5,0xc5a140e8b9010254,0xb4a00f63e447641e,0xf9a2404c23470341,0x963e44b7291e0e0,0x3feda1e3408073e6,0x92d2d44c7c8201c3,0xd7cbdcd481f2c08b,0x24ff05079b7fb9bf,0x253e6096285a14a2,0x5849fe0a0fbc4624,0x9b140008b92d0415,0x39d4c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x49 : K true T tab 6 D6 g7x49 = true := rfl
def g7x50 := groupsOf bank shared 20 (fields 8 11 278 [0x7b416cf11e030406,0xff120306780f109f,0x8034fbd8c942d812,0xc896c087f8a01834,0x68141a94129dec7,0x40e7c01ed056c37f,0xb7be88080c0cffdc,0x47feccbf48609682,0xa225b07d24a0a072,0x42a211a019f00306,0xa50303031ff093e3,0x8b8dcf9825a7a6ec,0x612c1c18817fa583,0xb4500a90c12d056f,0x6f59341c18a99c34,0x2cd4068800c12d05,0x294a00e0c91ffc44,0x42e1a09446097391,0xba580b0788bfed57,0x5a2007b1f225b11,0xff1b2d09040f1511,0x5a0adc6cb02030c3,0x3820310430250182,0x40c50091825a0dbe,0x56cb7d81818a77fa,0xc44082806d8c12d0,0x50b62204ffc1019b,0x140ddc121748f632,0x304b410567027fe,0x471223418043ba40,0x2d86817ff080640f,0x1948151003d8f91,0xe060c0d3fc2b7f93,0x304b2c155b049f,0xe2d824ff080605a2,0xe83084f801825928,0x40c6dbfd6c037f8,0x5033b5c225b049fe,0x2a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x50 : K true T tab 6 D6 g7x50 = true := rfl
def g7x51 := groupsOf bank shared 6 (fields 8 10 97 [0x2d056c06ff1e0b06,0x4d4020302e7c00c1,0xd05062b037fc7970,0xfab003813415bf62,0x4005064e3fd7001f,0x2e05a1304b415be3,0x6cfb94241c2cff3d,0xc067c00c12c7c89,0xb07c9bfc882c0824,0x4c12d048ce024ff0,0xa7fdd0189c1e987,0x18191855d2fff41d,0x22591f225b093fc,0x82271603a00])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x51 : K true T tab 6 D6 g7x51 = true := rfl
def g7x52 := groupsOf bank shared 7 (fields 8 10 102 [0x2d056c21ff030407,0x181a58607a808839,0x68ded056d4ebc84,0x50407813fc441148,0xbb3304b411c3f8e9,0x4478b9806071e122,0xdff0e04de304b411,0x3cb60907a47feb00,0x3e08d5300e3d418c,0x53fcaaaed84eff2e,0xf220a516db606083,0x302030ca000304b1,0x74b415b6db604071,0xd4034ea7290])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x52 : K true T tab 6 D6 g7x52 = true := rfl
def g7x53 := groupsOf bank shared 14 (fields 8 11 214 [0x4b411d9dc1030807,0xff710122421f9f30,0x3fc10141c10ff882,0x54e609682b62004,0x2ffe08100f85b060,0xb300304b415b090,0x3869ffa58a6a445,0x1825a0ad93681684,0x50ff8a0599025380,0x2b7ec5a060c30ffc,0x80c0c959d4ec0368,0xa1746609682b7ce7,0x4e070685bff5ca00,0x3a000304b415bd5,0xcb58060654080308,0x1e04a200306a532a,0x5b31856d09087203,0x14069f00304b1f22,0x303ee086ff1e5015,0x1825a0adb697440,0x477fc0fff8481500,0x949682b6a7a0100c,0xf4645ffe521d4000,0x4409ff8283e90b5f,0x327c00c0e04d056c,0xff06061a9fe403fc,0x8509825861aad824,0x27f8483150a9c058,0xc3a7c78492d056c1,0xe3fc31b81ce810b])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x53 : K true T tab 6 D6 g7x53 = true := rfl
def g7x54 := groupsOf bank shared 24 (fields 8 11 350 [0xad810ff10040307,0x81c277f90539825a,0x9682b63c00bfc101,0x8ffe4ed528155260,0xad8e004ff0409074,0x47268182d71825a0,0x3c0c184c7f969390,0x94e609682b6057fc,0x20aadb690080ef05,0xc0e8616476a60968,0x609682b61b98941,0x1ce205802541f3e0,0x2ff06dfef6b6326,0x58f9628e5ac05039,0x689820289d880182,0xfb32f04042cc1940,0xccf801825a08528a,0xa8283ae86172f150,0xcf9825a08528d73,0x60c517fc06ff990,0xb58609880b6db6c,0x9880b6b394040c8e,0xa263e4140e054860,0xa31580060963e58,0xa0e6b4a989e1404,0x4b410a511501ffe,0x839c00eff30339f3,0x2c54b16c1c0eff81,0x93fc1018141280c1,0x74860968272440,0x2e2d049fe060df2a,0x80628039f304b41,0x19825a0921b824ff,0xe037f970108038c5,0x823086093fc1c1ac,0xc85a500540006096,0x10c4f049fe0c0d5a,0xf6661062ed4304b4,0x2944127f8183108f,0x1818328000c92504,0xe90968214a2093fc,0xe0a0ec4400418033,0x300e3d410655049f,0x583975ffd92c03a4,0x12c7c881558127f8,0x38040404068c00c,0x93fc1818d0ac685,0x18173e60968002b6,0x7e5fffa38])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x54 : K true T tab 6 D6 g7x54 = true := rfl
def g7x55 := groupsOf bank shared 21 (fields 8 10 305 [0x2d056c21ff030507,0x20cc59642ecca41d,0x2d056db654741010,0xc072cffc637a9cc1,0x12d056c6806ff040,0x150f888640eb800c,0x506263fd4e02159,0x2ba49a225bbc5512,0x3ff210406680465,0xfe500e7ded050c60,0xf225bf62d0807007,0xc020704a5004f2c1,0xd5bd64d0607254f6,0x60a1236a2304b043,0x21d3ebc670406f51,0x80707c594a4009a2,0xf00304b415b118a8,0xc1f67ff5e5f16039,0xc12d056c697aac1,0x41d9270289c16b00,0x88392d056db6d81,0x8071127ffd342e8,0x304b1f225b53d0,0xb2ff2101140101a2,0x2c34f944c7c8141f,0x1c1c093c287eb0c1,0x249415b07077fc,0x76f63170a050a9f3,0x12d050c6024ff050,0x1af5a85aa68850c,0x306a22302b093fc1,0x24ff0706240ba400,0x180a80c12d0494d8,0x93fc0c1f3e08147c,0x2a4304b0d3405560,0x80d6c24ff06064e0,0xf1c289c7b50c12cf,0x6d6c24ff0406f53f,0x2ffde406a4c12c98,0xd2d056c24ff07061,0x7105ffcc40e7c14a,0x73ffcceff])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x55 : K true T tab 6 D6 g7x55 = true := rfl
def g7x56 := groupsOf bank shared 24 (fields 8 10 354 [0x4d056c21ff030407,0x3c1db84d2e7cc0e0,0xb8c12d056f2d4818,0x5495c4447018240e,0x7983fcacc022a514,0x4b415b7f9e060c0,0xb096422f02a0003,0x713644d7fcfaff3,0x2d056c2c13ff0606,0xe35bfc242e8000c1,0x8c5b1dbc4a0506a,0x41f746dff38a0003,0xc12d056d7db1603,0xd5428a4240c2a900,0x40737bfc3b50343,0xa4305812225bcb58,0x52c55e05071d1402,0xff28069f304b4109,0x18f630c07123fcd3,0x22501a5304b415b3,0xfeb4879b8571c3e1,0xd056ee5a80c1a2af,0x9b4181e401a7cc12,0x806ccc12d056c825,0xe2668101bd5ac1ce,0xa6cd40e98c131016,0x4c12d056da2ec141,0x40646bfc90a42a8,0xac003249415b60c3,0x415b5fc404063e02,0xd073e02ac003249,0x305812225b31f2,0xb8340f0124190ca6,0xc80c19820fff4b01,0xfc56b0c131016cc7,0xb414d3ff2060628b,0xf7ff7003a800304,0x410a6204ffc201ce,0x78563a9f0012304b,0xf0406317fdf4a7ff,0xc0068c12d05ac14f,0xe05bfc101890129,0xbbff02a0304b415b,0x3c24ff0506e17fc,0xc2c0a8800c12d053,0x896c24ff040635bf,0x1a54e0528cf92848,0x85812225b093fc08,0x9ba64])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x56 : K true T tab 6 D6 g7x56 = true := rfl
def g7x57 := groupsOf bank shared 11 (fields 8 10 178 [0x2d056c12ff120807,0x75bdc01a3e801cc1,0x6d7de928281eadfa,0xa468067c00c1a889,0x28181cc853d46424,0xe800c03970896f65,0x216c101d282c252a,0xd42e94c0f439056f,0x896c4695b42c1d80,0xc410480a8001ec7c,0xcc1c1c4d706ca014,0x2e7cc12c34d16ec1,0x808b82a7fc419075,0x4b1f225b310de50,0xf080e070106a5003,0xd056cfb94181b50f,0xe9ff04537fc01292,0x407ff030666ffc4c,0xe700a8008ba316c7,0x4b415b1104ffc2c1,0x12662b0ea0000730,0x1c19deff1228e454,0x302724415b093fc,0x7fc38ff020602a40,0x64])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x57 : K true T tab 6 D6 g7x57 = true := rfl
def g7x58 := groupsOf bank shared 20 (fields 8 10 282 [0x48896c12ff120206,0x27fc6c181c0a9220,0x519ae300249415b0,0xc70101d9aff793a1,0xa2300546415b023f,0xfc74141ce0ff9634,0xca2300744415b01f,0x20690ffc90ff091,0x2a53e5c225bfc27,0x306a225bfc270606,0x90610030f069f00,0xa400304c405bd84b,0xa3ff0a6549071402,0xc12d056f2d60301c,0x343068081ec40048,0x306563fc11884980,0xa9f308c5b07b4680,0xa225ba57e0506ac0,0x93fffaf330ca5306,0xc12d056d5f30101,0xd50806080c3fc368,0xaa200304b415b4e,0xf808077383140e1e,0x6a2300e3d415b2b,0x706397524372523,0xc1a8896c680aff,0x621ffe68508816a4,0x48896c4413ff050,0xc20183cc40a90022,0x12304b4166067f,0x6ee87af3d290e9f,0xec7c89343824ff04,0x93fc201c44083e81,0x1a4300e3d410f4c0,0x306ab8014252f010,0xf8bc39056c24ff0,0x5b093fc1c1858168,0x9d0a04a51d134b41,0xea8707])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x58 : K true T tab 6 D6 g7x58 = true := rfl
def g7x59 := groupsOf bank shared 11 (fields 8 10 161 [0x4b415bd941090607,0xfc89ff321e1b9f30,0xb415ba87b070620b,0xd59ff021e039f304,0x76181818d5ff0c3f,0x43862b4c12d056e,0x22c1c1ae4ff207fc,0x3b0c68cc12d056e6,0x8f06077cfffb9213,0x559f12304b415b94,0x42e105065d902a01,0xf3ff15a2304b415b,0x14ff0607913fcd8,0x8ca80c12d0429444,0x53fc1418c55c805,0x6a700301c2f416b,0x44241bff060729e5,0xc0705e7cc12d0429,0x956093fc201bf4f0,0x4160f01a5304b0d3,0xc24ff07068907151,0x80e7c00c11815056,0x229c313fc1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x59 : K true T tab 6 D6 g7x59 = true := rfl
def g7x60 := groupsOf bank shared 10 (fields 8 10 152 [0x56c5806ff080a07,0xa00c300a7c00c12d,0xc1e95ff2bbfca31c,0x48c12d056f4d400,0x56f45481819380a9,0x778386c0ee8c12d0,0x12d056e226c14184,0x141aa0a02c0aa4c,0xc36a4c12d056e1e7,0x82a10606227fce02,0xa17bd00304b415b,0x415b80a30406561b,0x1c96ff2f08a7304b,0xb231e0a6204ffc1c,0x423ff6c249f00304,0xa51093fc2c1cf99,0x10da00030301b41,0x765680e8f021b07,0x2c7c88195424ff0a,0x140c0c040a8400c1,0x6f3fc1068])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x60 : K true T tab 6 D6 g7x60 = true := rfl
def g7x61 := groupsOf bank shared 18 (fields 8 10 260 [0x56c05ff1c030607,0xd5700848d71cc12d,0x60d16f156c0c101c,0x10201ce84d1a90c1,0xf304b142d5b083fc,0x9ff7d1d443510029,0xd056c9b7084281e6,0xd3c9c5c081688c12,0x181c45ff003fd900,0xc12d04155bd8b4,0x281c18ac5024e29c,0x2a800268896c4721,0x65280c18b07cec04,0xc3fc6a80c1a0916f,0x8c5bc50e5003068,0x4b66d0607815fa43,0x73a01b3304b41471,0x15bb66d0807aa6b0,0x50102b00012304b4,0xe9b880707072f070,0xe33a000304b413d1,0xb899a03070b3a40a,0x73567af304407415,0x4b0d346c20f2080,0xdff7160420ecb003,0x5b31f205072e3fcd,0xb07a40030440741,0x16c04ffc101891ff,0x66e782aaf0a304b4,0x12d04f87424ff050,0x6473fde4a036a4c,0xc12409056c24ff04,0xf070733bff00da90,0x4888392d056c24f,0x457fc1844e8607a8])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x61 : K true T tab 6 D6 g7x61 = true := rfl
def g7x62 := groupsOf bank shared 11 (fields 8 10 156 [0x4511c1eff060907,0xb89f0c813298c12d,0x71f0a0776ffcab90,0x50ea0304b415b6d9,0xdff4085b02727200,0x12d195b157814182,0xc1c1b489842d400c,0xa7c012d056d4da59,0x18972c68ff0c3fc3,0xc12d195af19c28,0x68242808a8401284,0x8ca56ef19c141860,0xc1845b4784a7cc1,0x690c12d056e6a24,0x31016dbad40c185c,0x672808191c16b0c1,0x6a63fe99192d056d,0x13100c8a424ff060,0x517fcda54609a98c,0xe449056c24ff0606,0x3783838406684c0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x62 : K true T tab 6 D6 g7x62 = true := rfl
def g7x63 := groupsOf bank shared 21 (fields 8 10 303 [0xe3d41bac1030407,0x30607221844a430,0x64be30074441bac1,0x5b120307110f2a53,0xa02a47b1f225bb6,0x7b415b0df5210406,0x9c14186bff880aa4,0xfc0a80c2316fa44c,0x8b42819ecffe168f,0xc168400c12d195bd,0x41c8428440c2428b,0xc1a8896ef0a0fc1,0xd60201fc04ddabc0,0xe9000c1a8896ef03,0xc101f14b08c58a01,0xc00c1a8896c46ad9,0x96ef19c141aa0068,0x880a512ac00f9708,0xcc2316e24c9a0181,0xffff783fc6cf40a7,0xc2316cc629a01419,0x20181cf8542e8400,0xe7cc12d056d7cf2,0xf0507d7bfd52e864,0x74c12d056c7806f,0x50633ffc1cda900,0x68c2316c680aff,0xf05075a3fccc0ab0,0xc24c12d056c4413f,0xa07153fce4b406a,0x5cc12d056c4413ff,0x575c3c0870342a90,0x413ff0a0712fffc4,0xab00060c12d056c4,0x7fdddd4380428840,0x7c896c24ff040706,0x1c0c081280c088a4,0x12a1f225b093fc20,0xe08070302a400302,0x9056c24ff0406a04,0x1cffc181a80c084a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7x63 : K true T tab 6 D6 g7x63 = true := rfl
def D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL g7x0) (BL g7x32)) (BN (BL g7x16) (BL g7x48))) (BN (BN (BL g7x8) (BL g7x40)) (BN (BL g7x24) (BL g7x56)))) (BN (BN (BN (BL g7x4) (BL g7x36)) (BN (BL g7x20) (BL g7x52))) (BN (BN (BL g7x12) (BL g7x44)) (BN (BL g7x28) (BL g7x60))))) (BN (BN (BN (BN (BL g7x2) (BL g7x34)) (BN (BL g7x18) (BL g7x50))) (BN (BN (BL g7x10) (BL g7x42)) (BN (BL g7x26) (BL g7x58)))) (BN (BN (BN (BL g7x6) (BL g7x38)) (BN (BL g7x22) (BL g7x54))) (BN (BN (BL g7x14) (BL g7x46)) (BN (BL g7x30) (BL g7x62)))))) (BN (BN (BN (BN (BN (BL g7x1) (BL g7x33)) (BN (BL g7x17) (BL g7x49))) (BN (BN (BL g7x9) (BL g7x41)) (BN (BL g7x25) (BL g7x57)))) (BN (BN (BN (BL g7x5) (BL g7x37)) (BN (BL g7x21) (BL g7x53))) (BN (BN (BL g7x13) (BL g7x45)) (BN (BL g7x29) (BL g7x61))))) (BN (BN (BN (BN (BL g7x3) (BL g7x35)) (BN (BL g7x19) (BL g7x51))) (BN (BN (BL g7x11) (BL g7x43)) (BN (BL g7x27) (BL g7x59)))) (BN (BN (BN (BL g7x7) (BL g7x39)) (BN (BL g7x23) (BL g7x55))) (BN (BN (BL g7x15) (BL g7x47)) (BN (BL g7x31) (BL g7x63)))))))
theorem I7 : LevelNT true T 7 D7 := (LN (LN (LN (LN (LN (LN (LL B good I6 h7x0) (LL B good I6 h7x32)) (LN (LL B good I6 h7x16) (LL B good I6 h7x48))) (LN (LN (LL B good I6 h7x8) (LL B good I6 h7x40)) (LN (LL B good I6 h7x24) (LL B good I6 h7x56)))) (LN (LN (LN (LL B good I6 h7x4) (LL B good I6 h7x36)) (LN (LL B good I6 h7x20) (LL B good I6 h7x52))) (LN (LN (LL B good I6 h7x12) (LL B good I6 h7x44)) (LN (LL B good I6 h7x28) (LL B good I6 h7x60))))) (LN (LN (LN (LN (LL B good I6 h7x2) (LL B good I6 h7x34)) (LN (LL B good I6 h7x18) (LL B good I6 h7x50))) (LN (LN (LL B good I6 h7x10) (LL B good I6 h7x42)) (LN (LL B good I6 h7x26) (LL B good I6 h7x58)))) (LN (LN (LN (LL B good I6 h7x6) (LL B good I6 h7x38)) (LN (LL B good I6 h7x22) (LL B good I6 h7x54))) (LN (LN (LL B good I6 h7x14) (LL B good I6 h7x46)) (LN (LL B good I6 h7x30) (LL B good I6 h7x62)))))) (LN (LN (LN (LN (LN (LL B good I6 h7x1) (LL B good I6 h7x33)) (LN (LL B good I6 h7x17) (LL B good I6 h7x49))) (LN (LN (LL B good I6 h7x9) (LL B good I6 h7x41)) (LN (LL B good I6 h7x25) (LL B good I6 h7x57)))) (LN (LN (LN (LL B good I6 h7x5) (LL B good I6 h7x37)) (LN (LL B good I6 h7x21) (LL B good I6 h7x53))) (LN (LN (LL B good I6 h7x13) (LL B good I6 h7x45)) (LN (LL B good I6 h7x29) (LL B good I6 h7x61))))) (LN (LN (LN (LN (LL B good I6 h7x3) (LL B good I6 h7x35)) (LN (LL B good I6 h7x19) (LL B good I6 h7x51))) (LN (LN (LL B good I6 h7x11) (LL B good I6 h7x43)) (LN (LL B good I6 h7x27) (LL B good I6 h7x59)))) (LN (LN (LN (LL B good I6 h7x7) (LL B good I6 h7x39)) (LN (LL B good I6 h7x23) (LL B good I6 h7x55))) (LN (LN (LL B good I6 h7x15) (LL B good I6 h7x47)) (LN (LL B good I6 h7x31) (LL B good I6 h7x63)))))))
def g8x0 := groupsOf bank shared 8 (fields 7 8 143 [0x1cf60dba0fe10307,0xfdc1030645fc030,0x612e0db2317fc40b,0x7ac4281020883f80,0x21fca0a0d6f11c7f,0x43927f00c25c1b7,0x30392ffe80439104,0x180e7b06dad7f94,0x6428f021c08221fe,0x6cf437f0e1855770,0x6418724fe0184b83,0xd9c88fe203477fe8,0x1850845fc0309706,0x193fe243f44cfe64,0x123fe0184b8275f1,0x1fc97f867f065008,0x25c1b6365ff8c0c3,0xc1812610111ff00c,0x56c3a21])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x0 : K true T tab 7 D7 g8x0 = true := rfl
def g8x1 := groupsOf bank shared 5 (fields 8 11 82 [0x5a0ad820ff040b07,0xda804064f8001172,0xc03039e11b50a849,0xcf9825a0ad83b25,0xf7284832d2702048,0x180cf801825a0ad9,0x81e55ffc20481838,0xc09895056cc7c81,0xc181c60985006b00,0x601c7a1a68b6093f,0x25bfe0c18214600])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x1 : K true T tab 7 D7 g8x1 = true := rfl
def g8x2 := groupsOf bank shared 6 (fields 8 8 99 [0x4b415bd938120a07,0x4e0f1e1a019f0030,0x51b0730c072f2acd,0xb019f00304b410a,0x405c0f060106010a,0x4b41312aac770407,0xc40a077d1901a630,0x9f00300e3d415b5f,0xff83071606010102,0x410a5132f10707cc,0xf0d16019f00304b,0x4b41512eff040560,0x5fff05a30030])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x2 : K true T tab 7 D7 g8x2 = true := rfl
def g8x3 := groupsOf bank shared 1 (fields 7 8 15 [0x20ee08aa349fc307,0x4c58c0241fc030])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x3 : K true T tab 7 D7 g8x3 = true := rfl
def g8x4 := groupsOf bank shared 2 (fields 4 9 36 [0xf197853c53f14f96,0xc1719a253c043e3c,0x8cbd88df14fb696f,0x5c8dc925e021f1e7,0x3f92be1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x4 : K true T tab 7 D7 g8x4 = true := rfl
def g8x5 := groupsOf bank shared 7 (fields 8 9 111 [0x4b415bc55b030807,0xf05050401a00030,0x415bbc640306079c,0x40f0b03a100304b,0x146eb61cff080507,0xe0e180742006096,0x200d056c39fe1008,0x28141808068400c1,0x42a800c1a8896f65,0xd16d7f10281df828,0x1c040a7c00c12c34,0x60342ffc6014d438,0x304b0a375b127f8,0x70802030101029f0,0xb7c7090])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x5 : K true T tab 7 D7 g8x5 = true := rfl
def g8x6 := groupsOf bank shared 1 (fields 7 8 25 [0x967d15ba0fe10807,0x80c1810445fc030,0x5e65683010a48083])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x6 : K true T tab 7 D7 g8x6 = true := rfl
def g8x7 := groupsOf bank shared 6 (fields 7 10 104 [0xe0877fc42fe0c386,0x3aeac960a7f80612,0x6b4b6507f081c387,0xa72d0506117f612c,0xd925fc9070f99ff7,0x20420fe00d309706,0x9124ff8b0f0d00e0,0x421fe00d309706d,0x3ffc108400410904,0x25c1a620a4fe3033,0x4187810612ff00c,0xa4fe243694891687,0x4117f003184b836c,0x13602343850])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x7 : K true T tab 7 D7 g8x7 = true := rfl
def g8x8 := groupsOf bank shared 18 (fields 8 9 326 [0x4b415bf62a030e07,0x108110c01a00030,0x7063854091a1521,0x9682b612ff0c0608,0x9a469a48053e0060,0x6c441bfe0c180e25,0x1804068000c12d05,0x1e50501d98942010,0x5a0ad82867fc1818,0x35b05838080d0182,0x4b415b0f7f83040,0xf0454501809a1003,0x2b78aac10140e8ef,0x40202053e0060968,0x141e3fff2300240,0x400c12d056ef17c2,0x850403083fc140e8,0x2a1304b415b0d7f,0x7074a010f010207,0x1a304b415bf62d,0x807a524020206a1,0x304b415b11b45e,0x64c643e090d02a0,0x304b415bc0630d,0xb060203010201a1,0xab670a072d9b0301,0x1a100304b415b11,0x66e380502090101,0x304b415b978c0c,0xd040c07010204a1,0x5b5fc408070d208e,0x601a200304b1f22,0xc6160c4bff052127,0x34200609682b681,0x8ac6026224020410,0x2d04c4a849fe120e,0x414601e840048c1,0x8893fc301cf9a4d1,0xcf80091825a0852,0xbb0a0983040a008,0xd245b127f84830d4,0xf010103a300304b1,0x204050])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x8 : K true T tab 7 D7 g8x8 = true := rfl
def g8x9 := groupsOf bank shared 3 (fields 7 8 56 [0x612e0db5aff28607,0x3c3c5010241fc01d,0xa4fe243a8a375802,0x28fe00d301cf60db,0xc37fc410220c102,0x984b836e93f89,0x63fc50402141117f,0xe9fe])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x9 : K true T tab 7 D7 g8x9 = true := rfl
def g8x10 := groupsOf bank shared 5 (fields 7 9 84 [0xba5c1b6a1fe0c407,0xe8f04301083f8004,0xf456f68dff880e0f,0x430111ff00c259,0xb24bfe283bc3f8e3,0x443fc030967d15b,0x3423f9c040408104,0x24c25c1d893fe20,0xe8d57a440d70a7f8,0x974b836c3a77f860,0x5c03fc88912ff000])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x10 : K true T tab 7 D7 g8x10 = true := rfl
def g8x12 := groupsOf bank shared 2 (fields 6 8 33 [0xcfe9631ab93f187,0xc91ca09904463ff0,0xc033f8de284bfe4f,0xff1883c114160fc0,0x37])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x12 : K true T tab 7 D7 g8x12 = true := rfl
def g8x13 := groupsOf bank shared 6 (fields 8 6 100 [0x4b415bf627060507,0xc07690206a10030,0xc12c34d16caff1a,0x8b494341c040e7c0,0xd6728101cc0314c2,0xa6a900008b92d056,0x12d056d4f403018a,0x80c08040c068c00c,0x3fc201e88cc7ca44,0x200304b0d341d3e9,0x70623d801041302a,0x28c12d056e4ff0,0xf41c1c140a84])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x13 : K true T tab 7 D7 g8x13 = true := rfl
def g8x14 := groupsOf bank shared 4 (fields 7 7 74 [0x4b836efc1fe10507,0xc55b8604323fe018,0x36effa94243fc100,0xe221c121fe0184b8,0xfc5fe1c3d9ffa0a1,0x151ff00c25c162aa,0xbf17f8c0e5fe9704,0x8341fc0309704551,0x349a4d0948e18180])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x14 : K true T tab 7 D7 g8x14 = true := rfl
def g8x15 := groupsOf bank shared 5 (fields 7 10 77 [0xdff6c3cffa0285,0x6abff8704117f00c,0x184b836c8129fc48,0xadd0b82061c24fe0,0x5c1b6249bfe1832b,0xffc18704117f00c2,0x5c1b608a2fe24321,0xe0410704117f00c2,0xc1b6527f121a88a1,0x428208bf802cc25,0xa470d0c])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x15 : K true T tab 7 D7 g8x15 = true := rfl
def g8x16 := groupsOf bank shared 8 (fields 7 8 150 [0x9704ebe9cfe20407,0x2c080810441fc030,0x6dc2ff3e34316ff,0x38183064bfc03097,0x182ffb7329048a0a,0x184b836d5bcff16,0x98083041450429fe,0x582ba4fe2c307da,0x81860249fc03097,0x49fc506ce0f08410,0xca3f80612e0aa63,0x101f5501e0860206,0xc259f4475f527f,0xc24d050204091ff,0xc25c11d3693f8b,0x4e0c38a08100927f,0x82229d27f181b474,0x1e2410121fe0184b,0x3bf8bc841385])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x16 : K true T tab 7 D7 g8x16 = true := rfl
def g8x17 := groupsOf bank shared 2 (fields 7 9 32 [0xc352262a949fc386,0x398106820411ff00,0xf432c6b4b6a4fe20,0xeac150260847fc00,0x144f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x17 : K true T tab 7 D7 g8x17 = true := rfl
def g8x18 := groupsOf bank shared 8 (fields 7 8 142 [0x1cf60db9efe18207,0xc1439e0c45fc030,0x45fd80b8106dcf7f,0x840d0f17fc68404,0x83f80612e0db5aff,0xc8f0a0a044010204,0x6da37fbc143a1ba,0xfcc0226fe0180e7b,0xec1b67bff38a0ed1,0x208101083f806039,0x5527f101ecb74420,0x91ff00c259f44c5,0x93f900e10b03020c,0x83f80612cfa21546,0x1408e080c2070604,0x49fc4878b28a0308,0x49fc0303eb0fa2b7,0x390b7a0410104])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x18 : K true T tab 7 D7 g8x18 = true := rfl
def g8x19 := groupsOf bank shared 1 (fields 6 8 17 [0x33f6291cff93f246,0x8b3c20c262fc0c0,0x18])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x19 : K true T tab 7 D7 g8x19 = true := rfl
def g8x20 := groupsOf bank shared 1 (fields 7 8 17 [0x970452b4d49fc407,0xaa1ce860241fc030,0xf])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x20 : K true T tab 7 D7 g8x20 = true := rfl
def g8x21 := groupsOf bank shared 6 (fields 8 9 94 [0x82b603ff1b060a07,0x80802053e006096,0x84201dc5fe36b61a,0x7c00c12d056db654,0x3ebbfcf8d8641c0e,0x825a0adacd490830,0x202f8810100d1801,0x300304b416b0a7f8,0x4a224ff0707e30aa,0xe193e00045c96821,0xc49fe100d102058a,0x8068c00c0b479056,0x12808400c1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x21 : K true T tab 7 D7 g8x21 = true := rfl
def g8x22 := groupsOf bank shared 9 (fields 7 10 147 [0x5c1b7b431fe18287,0xc1e80b140422fec2,0xb09706dd9117f860,0x1c3d8a06c28108bf,0x612e08aa22eff8e,0x43f41e76b8c083f8,0xe0184b836ececbc1,0x3860ea01afe0826f,0x83f80612e0dbb38f,0x7f101c08fea82140,0xfc03097045177452,0xb0c9484d3c140841,0xc0309704e3f293f8,0x5a2828e060c2049f,0xe8149fc506ddbfa9,0x61c24fe0184b822,0x7f161a06aae20702,0x93f80612e083b052,0xda43410c06081840,0x4])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x22 : K true T tab 7 D7 g8x22 = true := rfl
def g8x23 := groupsOf bank shared 6 (fields 8 6 102 [0x4b415bbc3a2d0807,0x2c672a0408ab0030,0x4b415b899a070737,0x2f060404a1001a30,0x56c1d571c1c1caff,0x180c067c00c12d0,0xd056cc7c8201d381,0xc04042a840068c12,0xd5b93fc241824ac3,0x90502a100304b142,0x4ff0b06de2609060,0xa84000cc12d056e,0x83543c9c04401014,0x2])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x23 : K true T tab 7 D7 g8x23 = true := rfl
def g8x24 := groupsOf bank shared 9 (fields 7 8 154 [0x32e0dba1fe0c407,0x10204850e45fc02f,0x836e2bf940c343b7,0x20408120fe0184b,0x80e202451cdd411,0x80612e09d7d3dfc3,0x87e8b4507260487f,0xb097044539efe182,0x92101c408160487f,0x7f00c25c1b67bfea,0xfa1fe1126824092,0x612e09d7c8dfef07,0x13fd2a8021087f80,0x2e09d7c7bff3860e,0xea37f9c0493f8061,0x84b830cc527f161b,0x41f201c30122fe01,0xdba4fe203ad0647,0x61222fe0099d1cf6,0x393f900218])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x24 : K true T tab 7 D7 g8x24 = true := rfl
def g8x25 := groupsOf bank shared 5 (fields 7 8 79 [0x9706dad7f3ab4407,0x90787811443fc030,0x82c553bff5a243d4,0x184428328fe0184b,0xa2effd6870edea9c,0x106c87f80612e08a,0x836e93f860e61025,0x201093f8006b473d,0x9706dd27f081c308,0x195196ff00687a1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x25 : K true T tab 7 D7 g8x25 = true := rfl
def g8x26 := groupsOf bank shared 18 (fields 7 10 319 [0x84b83889afe0c306,0x81c485100420fe01,0x2e052e0db27bf860,0xfc4040e140845fc0,0x847fd80e7b06d939,0x6c8afe6850702040,0xe107f004984b83,0xf8f0ef98d11ca4a3,0x6039ec1b6057f06f,0x501040418108bf80,0xf7a7f42c08177430,0xe7b06db11cff8d0,0x24085080822fe018,0xc8bfc0ffe45d0416,0x625c1b6c473fe183,0x7c90c0810b3f8030,0x984b836c393bfc28,0xc1cc8210107f006,0x12612e09d7c527f,0xe785ffe841845fc,0x5269704551293f87,0x7fc789060420fe00,0xe9f456ca4fe24381,0x20408108bf806039,0xdb293f8b0c14a850,0x501045fc0301cf60,0x1e1943110f070710,0xf80602e041b6527f,0xe1018c060c081087,0x8b0c007f6e58bc8a,0xfc03015060db293f,0xd1210e0202140845,0xe241b6527f1819bb,0x1c0c40108bf80601,0x5061f7fa85161983,0xe018058d06d949fc,0xb80bfcd930c0422f,0x306d949fc606b058,0xd0a1022fe018029,0x18503ffd1090e102,0x521e5c1b6527f12,0xe4360c3c084093f8,0x159f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x26 : K true T tab 7 D7 g8x26 = true := rfl
def g8x27 := groupsOf bank shared 2 (fields 8 0 35 [0x304b415ba77c0906,0x30b020d0503a000,0x4b415b948f0a06a1,0x8080705049f0030,0x1c2c34])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x27 : K true T tab 7 D7 g8x27 = true := rfl
def g8x28 := groupsOf bank shared 3 (fields 8 6 53 [0x304b415bd94a0a07,0x12021c1505a00012,0x4aa4ff09073e9920,0x41e7c003c852d04c,0xc1c1e9d40305c080,0xf214b410a5193f,0x8f066b1d079f0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x28 : K true T tab 7 D7 g8x28 = true := rfl
def g8x29 := groupsOf bank shared 17 (fields 7 10 324 [0x59f456ca1fe0c807,0x40808204117f00c2,0xf08589050c303810,0xd2d925fc90a0e26f,0x2040823fe0184b1a,0x44063e3fe9177410,0xfe01f3d836c83fe8,0xa9015fdc59360424,0x612e0db1f7fa7181,0x28f020420108bf80,0xeb4507187fd00410,0xff00c25c1b7b40af,0xffe107c043810210,0xdbb20f7f5a183be5,0x88993087f80612e0,0xaa11bfde12187dfe,0xa0c28fe01801bfd8,0x8d0c2073fe1c0950,0xfc0309706d86fff6,0x404183860404184b,0xc26fff85861a7953,0x40422fe0184b836,0x870f85807083c102,0xd309706dd912ff,0x133fd402080820fe,0xc25c1b6688afe283,0xa042478602117f00,0x4493fe343d109bfa,0x108bf80612c6b4b6,0xca1281db0ea61010,0xe8ad87277f8f0e6a,0x82020c21fe0184b3,0xc1825a2c08a08041,0x19444a4fe203059f,0xc08302127f00c25c,0x62a8a4fe443820c3,0x302083f803ac25c1,0xa9bac1c307820a0c,0x4fe143bf7fca93a2,0x3f803ac25c11544a,0xb293f890c3c60108,0x41843fc0221d2e0d,0x34dff64503041])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x29 : K true T tab 7 D7 g8x29 = true := rfl
def g8x30 := groupsOf bank shared 5 (fields 8 9 78 [0x4b415b6dae080507,0x607040601a10030,0xa1304b415b59c208,0x2d0a0788c2220201,0xa000304b0d345bf6,0x412a21310403060a,0x4b410a51a1820507,0x8064d0f0d9f0030,0xa800304b418c3cb6,0xfe3dfe06ff183b04,0x34f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x30 : K true T tab 7 D7 g8x30 = true := rfl
def g8x31 := groupsOf bank shared 9 (fields 7 9 157 [0xc25c1b6a1fe0c486,0xc370810b07117f00,0x1b66afec84080fb3,0xf3120110ff00c25c,0x4aff10143927238f,0x441fc0309706d87,0xdb4dff121c35212,0x62a14108bf80612e,0x82bfed5a303c83fb,0x61445fc0309706d,0x97ff50817222958a,0x5c1b6c48dfd68d0f,0x10804202117f00c2,0x218e3fea1022f8a0,0xc0309706d874eff1,0x4f46ad98e323045f,0x612e0db02a3fe243,0x34101041c108bf80,0x74b836d49fc40796,0x44a1cf883f802409,0x11827fd])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x31 : K true T tab 7 D7 g8x31 = true := rfl
def g8x32 := groupsOf bank shared 9 (fields 7 10 151 [0x58d696ca1fe0c587,0xe6010202117f00c2,0xefe182872150d086,0x422fec25c1b2089,0x1233f980c1c70d0a,0x51843fc030970455,0xb6237fbc1c310111,0xd0602127f00c2c34,0xf00dff1219d043fd,0xf2f0c3f80612e0ec,0xe1c31c7e0dff1ca9,0x7f00c25c1d88073f,0xfc6071d584ba0416,0xf00c259f456c8927,0x45962e047070211f,0xb61c9dfe2039b401,0x38102107f612c6b4,0x9fc486f57f96802c,0x24fe00d959706d94,0xf67288030610])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x32 : K true T tab 7 D7 g8x32 = true := rfl
def g8x33 := groupsOf bank shared 2 (fields 8 2 39 [0x2d04c4abff210907,0x64040c040e7c00c1,0xa51ffc84301e3c10,0x20e049f00304b410,0x41861d082c3e011])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x33 : K true T tab 7 D7 g8x33 = true := rfl
def g8x34 := groupsOf bank shared 8 (fields 7 8 124 [0x432e0db9efe18387,0x45985010441fc00f,0xf67d15b8afe68286,0x2c3af7f308493f80,0xeb09706db57f74,0x209b0eeddd0120fe,0xd9effce1039c01ff,0x9bd25fe007a19706,0x84b97458b9ff0e1a,0x3ad4a540902dfe01,0xeb09706d879dfe14,0xf870c7428421fe00,0x1ff01ecfa23afa93,0x27f14192893e0809,0x524fe0184b8216b5,0x91d1383041868])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x34 : K true T tab 7 D7 g8x34 = true := rfl
def g8x35 := groupsOf bank shared 2 (fields 8 9 33 [0x4b0d345b6db60907,0x3318010702a00030,0xb6b3940c0f08ff14,0xa826033e60961a68,0xe9fe04])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x35 : K true T tab 7 D7 g8x35 = true := rfl
def g8x36 := groupsOf bank shared 1 (fields 7 10 22 [0x80e7b06d949fc687,0x4041810210ff0049,0xf6ffcf809921e0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x36 : K true T tab 7 D7 g8x36 = true := rfl
def g8x37 := groupsOf bank shared 11 (fields 7 9 176 [0x280c1b6a1fe0c387,0xd841024608bf8061,0xb836cd5fdb04101d,0xa54efd0c28fe0184,0xe99fe1018758ffa,0x1c68512ff612e0db,0x9309706d9dffad14,0xc04498050221fe00,0x94ffca141d37fcd1,0x1421fe0184b836c3,0x1c71ff95a3c10483,0xeb09706ded1bff0e,0x1ff1c2820429fe00,0x4b836ec92ff870e4,0xfe0818110ff00758,0xb83893bfc3862693,0x968081107f004984,0x154549fc287d2ff3,0x300883f8034c25c1,0x2e2da93f890c3bfe,0x80810222fe0184b1,0xdb527f0e194a2040,0xe1041fc030704e0,0x1c0e83])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x37 : K true T tab 7 D7 g8x37 = true := rfl
def g8x38 := groupsOf bank shared 6 (fields 7 10 99 [0x5c162a892fe48307,0xf5cb050e127f00c2,0x4b822a8925fc90b0,0xc06822c3820fe018,0xf42143ab08ff8758,0x3f80612c6b4b641f,0x124ff870ef810109,0x423fe0184b82c551,0xfe383c47fd0cc101,0xf80612e08aa24493,0x8c1010814083083,0x7f081412fe5c0ac6,0xe117f00c25c6ac52,0x150])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x38 : K true T tab 7 D7 g8x38 = true := rfl
def g8x39 := groupsOf bank shared 12 (fields 8 6 203 [0x308c5bbc61060306,0xd7ff0605070308ac,0x4067c00c12d056c1,0x56e25e484301d482,0x84c202a7c00c12d0,0x81cc00c68688c6c6,0xc12d056cc744843,0xc0c5410080c127c0,0x706b7ff612030608,0x1007b1f225bf62d0,0xe0807d906030402a,0x700304b415b07be5,0x7076443450a0106a,0xf304b415b07b5670,0x70762122e060c029,0x1d304b415bbc670,0xc07072f020503a10,0x304b1f225bb66d0,0x1060501010201a00,0xb899a05073920130,0x60ca300022e4b415,0xb415b31f20a07791,0x614010d9f00022e4,0x7ff080694883f182,0x68800c12d056c74,0x10143c0410])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x39 : K true T tab 7 D7 g8x39 = true := rfl
def g8x40 := groupsOf bank shared 9 (fields 8 6 147 [0xc18ed6e1ff030707,0xc202c24068400c12,0xd056db6c810281cf,0xd3c0418068400c12,0x71810101ea055102,0xc0c0e84c12d056d6,0xd056ef13468201e2,0x814c420127c00c12,0x56d660128201d4cf,0x7854168000c12d0,0x56e8608241ad1f24,0x82c08267c00c12d0,0x97f10241e8404182,0x4068800c12d0474f,0xc181d02382c48140,0x301a31415b0777f,0xf0607150402089f0,0x40812d056c1ddf,0x6410141280])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x40 : K true T tab 7 D7 g8x40 = true := rfl
def g8x41 := groupsOf bank shared 2 (fields 7 8 32 [0x2c6a5c1b749fc406,0x90d830f021093f80,0xec25c1b749fc406,0xbf681810c088bf80])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x41 : K true T tab 7 D7 g8x41 = true := rfl
def g8x42 := groupsOf bank shared 6 (fields 8 10 106 [0xf5056c10ff140807,0x42c2c1e8400c038,0xe6db6070706bfc18,0x502a200304b411d3,0xe59ca080770d9120,0x101a200304b411d3,0x3ff0c07fc1303010,0x400c038f5056c441,0x15c1c40100404068,0x5b093fc28188cd8c,0x309a10030301b41,0x182cff4111040d01,0x6304b415b093fc24,0x20810030702a1000,0x3efff5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x42 : K true T tab 7 D7 g8x42 = true := rfl
def g8x43 := groupsOf bank shared 9 (fields 7 9 164 [0x2e0b154a1fe0c587,0xc050408208ff8061,0x87f831c1c80fa014,0x220fe0184b822a8a,0x622118f0a24a010,0x544d5fdd0b0e79ac,0x828810ff00c25c11,0x872a7f3a25b0d045,0x1cc25c1b6c4e7fc3,0x8bfb6280408b3f80,0x7058aa0e9dfe2c3c,0xd4a74a1447fc0309,0xff101e33fc1e4243,0xfe0184b822a8874e,0x143e01e347080220,0xfb09635a3154a4fe,0x4fe203d51468208f,0x1fc0309635a0aa2a,0xc4861e59f8746044,0x7f003984b836d49f,0xf877fca0c2850211,0x20f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x43 : K true T tab 7 D7 g8x43 = true := rfl
def g8x44 := groupsOf bank shared 6 (fields 7 8 99 [0x97058aada6ffc287,0x1d1ff841a348ffb0,0xc25c1154769bff12,0x1853c2010311ff00,0x58aab297fc4074c,0x600810847fc03097,0x2a8d94bfe183d018,0x34b0120fe0184b82,0xf60b15549fc487de,0x1409e0243fc0301c,0x2a8d27f101cb2e0e,0xc0907f00c073d82,0xe668438])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x44 : K true T tab 7 D7 g8x44 = true := rfl
def g8x45 := groupsOf bank shared 6 (fields 7 10 120 [0x58d696c9cfe20307,0x1fc28202117f00c2,0x2d815fc1bfe3c38c,0x60422fe0184b1ad,0x51746d3841404101,0xd2db11cff8c0f30f,0x10c0c22fe0184b1a,0x7f840bff89446408,0xd248ad949fc50728,0x40810210ff00c258,0x293f8c0fb0d04040,0x20fe009309635a5b,0x2bfa528700830208,0xd949fc606f5ff9e0,0x60822fe0184b0302,0x43c918a3404b820])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x45 : K true T tab 7 D7 g8x45 = true := rfl
def g8x47 := groupsOf bank shared 12 (fields 7 10 214 [0x84b83b090fe0c386,0xc6c7820a1424fe01,0x7b8275f107fd0880,0xff0a510840849fc0,0xd815fc1bfe24380f,0x20827fe00eb09706,0x3d15fd4081fcdb50,0x4c25c1b77c45fe20,0xfe3a84109093f803,0x36d88e7fc487727f,0x840e117f007584b8,0xfc787ba7fbe0a3c0,0xf006184b3e8ad949,0x82810e0420204117,0x9fc4865b585810a4,0x24fe004289706d94,0x243338420506061c,0xf002584b836ca4fe,0x7f8b944008212117,0x9706d949fc40661,0x44012a1c22fe006b,0x1b6527f1418cffeb,0x828708bf8022c25c,0x60fbf88bfd8990c2,0xbb09706d949fc48,0x55fc504021c22fe0,0x93f8d0c5bff19bf9,0x45fc018612e0db2,0x4c8b240428b08141,0x5af])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x47 : K true T tab 7 D7 g8x47 = true := rfl
def g8x48 := groupsOf bank shared 36 (fields 8 9 636 [0x82b603ff1e030c07,0x204040f3e006096,0x160e2094301cde26,0x3c852d056c41fe08,0x544c29dc341e7c00,0xf828503f1e17fd9c,0x100304b1f225b0ff,0xd030201010b04a,0x682b61fff050b06a,0x60604080f4200609,0xc0c0c0f6ca00a021,0x34200609682b6bf7,0x324101a0f1c080c0,0x8034200609682b71,0x2386a3a366a02040,0xcc7a820281e01fe4,0x42e8400c12d056,0x3ea7fee0443cac6,0x4b415b060b7f8403,0x707010601029f30,0x9682ae081cff0805,0xa0e2c1804034260,0xc12d04254839fe10,0x202c1c30102c0a7c,0x18258f912d873fc,0x10302810080814f8,0xcff0807066cff828,0x20342007c7a82b61,0x9fe10100c1e08120,0x40a8400c12d056c3,0x4b4181c86843c3c1,0x69c00c12d056fa43,0xfbcb4201d8d90140,0xc068000c12d056c1,0xfc201ef0d418141,0xa8c00c12c7c896f9,0x8201e081484a8040,0xc003c852d056f652,0x81e3d70784424067,0xc12c7c896f2d602,0x3c1014282432940,0xd056f2d603019f81,0x8100c0806e800c12,0x8201c0d90402c481,0xc12d056d7d997,0x963fd5098741c0a8,0x25a0adafaeb38503,0x9c030080814f8018,0xaf740a06422bff85,0x603a100304b415b,0xe3dff0103150201,0x60963e44b7133410,0x2636020402054600,0x609682b6ff48160d,0x6a42041804075400,0xb6e1660e0e805412,0x60b520060963e44,0xc7c8401d41fe423e,0xa8c00c12c7c896c,0x7814600404080804,0xfc20197130140424,0x801825a0ad85867,0x503420a810083815,0x304b415b060f7f8,0x1090f020109029f0,0x4764024ff0507410,0x214194a0060963e4,0xd04452849fe140c1,0x38080c1e8c00c12,0x93fc3019f1a95c2,0x814f801825a084a9,0x81381b8282850104,0x3eb624ff08078eff,0x603400060963e06,0x49fe120cd8261802,0xa8400f8f47c896c,0x2c1810a48c0c0808,0x18258f912d893fc,0xa060684820381508,0x85b127f860302868,0xd0501a400304b192,0x511972b070301040,0x649282b624ff050,0x1b01a13420])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x48 : K true T tab 7 D7 g8x48 = true := rfl
def g8x49 := groupsOf bank shared 2 (fields 8 10 28 [0xe3d415bfc270707,0x615030402a10030,0x7b415bf52e0505,0x22eff0702a1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x49 : K true T tab 7 D7 g8x49 = true := rfl
def g8x50 := groupsOf bank shared 5 (fields 8 9 88 [0x3e44b612ff120806,0x7e7a2204074600f6,0x9682b7a6a0160c3a,0x1406042e03460060,0x78241f25fe18203a,0x800048c12d056f15,0x47fd0ce84c949006,0x825a0adde338483a,0x485988081d080091,0xb1109ff8483709a8,0xf0701a2007b1f225,0x3b1016170])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x50 : K true T tab 7 D7 g8x50 = true := rfl
def g8x51 := groupsOf bank shared 2 (fields 8 0 29 [0x4b415b3110e20407,0xe50707183b01ab30,0xab00304b415b310d,0xac36140101])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x51 : K true T tab 7 D7 g8x51 = true := rfl
def g8x52 := groupsOf bank shared 3 (fields 8 7 49 [0x4b410a518a990607,0x76f0d16019f0030,0x300e3d415b6db609,0x513916070101a000,0xa0adace50383ceff,0x80180cf8018071e,0x4506])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x52 : K true T tab 7 D7 g8x52 = true := rfl
def g8x54 := groupsOf bank shared 9 (fields 7 8 165 [0x9706dc97f1c10487,0xaac93d6124bfc030,0x463ff841c1e2ffa7,0x4091ff00c25c1b6,0x52583900a9d52c12,0x82c554e7f10203d3,0xa4078220fe0184b,0x4673f88061c73f87,0xd7f8d20fec25c115,0x5c1b64527fca141e,0x1010e04110ff00c2,0xdb074fe2836e3c34,0x830249fc0309706,0xfbf8a0d2d3850a38,0x2927f00c25c1b699,0x362ff060828a020c,0x309704a47a4fe30,0x28b3a281990249fc,0xaa4fe30377ff1170,0x60249fc03097040d,0x57fefc9b830e2810])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x54 : K true T tab 7 D7 g8x54 = true := rfl
def g8x55 := groupsOf bank shared 9 (fields 8 9 175 [0x7a82b621ff030f07,0xc1008034000601c,0x160aaa34105c1216,0x56c43fe06140e8a,0xc0c068400c01d11,0x10281c242024080c,0x1825a0ad80ffc74,0x99139d068c00d18,0x15b057f8d0583e52,0x40b019f001a304b4,0xe26ff750c45450d2,0x1c7a82b7d274140,0xe060606080344006,0x4a34ef80a0e70a41,0x6161940006096821,0x6826255291e120e9,0xe041434094400609,0xc1c3bfe120e2a1cb,0x804067cc038f5056,0xc3c1c1c141814140,0xd1825a08e9f093f,0x58410818401d000,0xd87fc34f9803df08])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x55 : K true T tab 7 D7 g8x55 = true := rfl
def g8x56 := groupsOf bank shared 16 (fields 8 8 287 [0x4b415b8994060c07,0x3501030301a10030,0x60b07908854191b,0xa100304b415b31ec,0x8c130f092209100b,0x5b1eff060b0721ff,0x101a000304b1f22,0xabff2d0508040301,0x4b415b5fbc080607,0x71a040601a10030,0x304b415b07fb2109,0x4a1835160202a400,0x415b893c5e0807d6,0x1b1a1506a900304b,0x5b31945e0b074447,0x10505a000304b41,0x9078a0923170101,0x304b415b893367,0xff18032b040604a5,0x415b318b670b0786,0x1010603a100304b,0xc409067f2f093a01,0x4a800304b418c2e,0x634ff366f036144,0x304b415b5cc70d,0x40e03010106039f,0xfe30507f2119732,0x1401ac304b415b31,0x4d0e24ff0b06642f,0x70601a100304b41,0x80648473903010c,0x305812225b24ff,0x74c0d2d040201a3,0x304b0d345b24ff08,0xf160a3105a4001d,0x4c405b24ff0705af,0x2195251c02a10030])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x56 : K true T tab 7 D7 g8x56 = true := rfl
def g8x57 := groupsOf bank shared 1 (fields 8 0 11 [0x7b415bf625080306,0xf04ac])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x57 : K true T tab 7 D7 g8x57 = true := rfl
def g8x58 := groupsOf bank shared 6 (fields 7 11 102 [0xe7b06d885fe7c307,0xff04581825fe0180,0xc162a8527f0e1c06,0x83b3c08ff8016965,0x4ebe149fc407588d,0x40822fe0180e7b0,0x6293f8a0f4689a04,0x45fc012612cfa2b,0x55feb46061804102,0x3d1d06d8a4fe2830,0x28520142022fe018,0x527f121814ff5608,0x8117f000584b836c,0x2427f842030a140])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x58 : K true T tab 7 D7 g8x58 = true := rfl
def g8x59 := groupsOf bank shared 2 (fields 7 7 34 [0x4b836ed7f8e0c587,0x20b02240a1fe018,0xff8fff0a1d18f341,0x40a110ff612e0db0,0x48])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x59 : K true T tab 7 D7 g8x59 = true := rfl
def g8x60 := groupsOf bank shared 5 (fields 7 8 91 [0x612e0db31ffcc586,0xe04402021c93f80,0xdfc7ff8c0c27a09,0xc0927f00c25c1b6,0xd50b610a2418104,0xc25c1b6c9cbf8a,0x8304830e0c0907f,0x9706d968efe1c36c,0xfe641870445fc030,0x2e0db0941fc58612,0x808602088bf8061,0xae08920])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x60 : K true T tab 7 D7 g8x60 = true := rfl
def g8x61 := groupsOf bank shared 11 (fields 7 9 200 [0x2e0db457f2e0c607,0xf0812144883f8061,0xfc18e0e2e88e2c84,0x17f00c25c13af943,0xf382db9306040821,0x7fd08a0e255070c7,0x107f004984b836d0,0x37fe646d7221cb09,0x5c13af8d5fdd070f,0xf5a28c0310ff00c2,0x6c39fc13fc506487,0x1080220fe0184b83,0xf121f97ff088140c,0xe0184b8275f074ef,0x4ff3c248351225f,0x2e0c62aa4fe20316,0x10f0a04088bf8061,0xb8300da93f8a0d7a,0x3c2830220fe0184,0x55293f870e25fb41,0xd11ff005984b82c,0xb6a4fe2436d18244,0x4088bf80612c23d,0xf8a0c8bfe2d5180a,0x4fe018440f06da93,0xbfd9c81028186022,0x11])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x61 : K true T tab 7 D7 g8x61 = true := rfl
def g8x62 := groupsOf bank shared 9 (fields 8 6 157 [0x4b415bc55a040d07,0x3a1b030701a30030,0x607380b1e1c0934,0x304b415bbc6304,0x60c079f5a0503a1,0xa80c12d04c4a9eff,0x40c7948282434200,0x17bfc180c1d1410a,0x71e0ca0304b410a5,0x4b415b6d9c1a090,0xf1b1c3307039f003,0x15b59b01a0807925,0x56d03049f00304b4,0x4715782c1e7ff0a5,0x102a8000c12d0429,0x1d10e84899105404,0xc12d042946f19c20,0x3c7484a830327c00,0x2d04c4aa5e30181c,0x2b81c14669c00c1])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x62 : K true T tab 7 D7 g8x62 = true := rfl
def g8x63 := groupsOf bank shared 5 (fields 8 2 86 [0x4b415bf629040607,0x78c120206a10030,0x304b415be9201a09,0xb5f02353c019f00,0x56c1fff1a0b0784,0x982428127c00c12d,0x8424182c748c7cdc,0x68801ed056c47c4,0x20182fb024ac554c,0x8400c1a8896ef19c,0x104c02818040a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8x63 : K true T tab 7 D7 g8x63 = true := rfl
def D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL g8x0) (BL g8x32)) (BN (BL g8x16) (BL g8x48))) (BN (BN (BL g8x8) (BL g8x40)) (BN (BL g8x24) (BL g8x56)))) (BN (BN (BN (BL g8x4) (BL g8x36)) (BN (BL g8x20) (BL g8x52))) (BN (BN (BL g8x12) (BL g8x44)) (BN (BL g8x28) (BL g8x60))))) (BN (BN (BN (BN (BL g8x2) (BL g8x34)) (BN (BL g8x18) (BL g8x50))) (BN (BN (BL g8x10) (BL g8x42)) (BN (BL g8x26) (BL g8x58)))) (BN (BN (BN (BL g8x6) (BL g8x38)) (BN (BL g8x22) (BL g8x54))) (BN (BN (BL g8x14) (BL [])) (BN (BL g8x30) (BL g8x62)))))) (BN (BN (BN (BN (BN (BL g8x1) (BL g8x33)) (BN (BL g8x17) (BL g8x49))) (BN (BN (BL g8x9) (BL g8x41)) (BN (BL g8x25) (BL g8x57)))) (BN (BN (BN (BL g8x5) (BL g8x37)) (BN (BL g8x21) (BL []))) (BN (BN (BL g8x13) (BL g8x45)) (BN (BL g8x29) (BL g8x61))))) (BN (BN (BN (BN (BL g8x3) (BL g8x35)) (BN (BL g8x19) (BL g8x51))) (BN (BN (BL []) (BL g8x43)) (BN (BL g8x27) (BL g8x59)))) (BN (BN (BN (BL g8x7) (BL g8x39)) (BN (BL g8x23) (BL g8x55))) (BN (BN (BL g8x15) (BL g8x47)) (BN (BL g8x31) (BL g8x63)))))))
theorem I8 : LevelNT true T 8 D8 := (LN (LN (LN (LN (LN (LN (LL B good I7 h8x0) (LL B good I7 h8x32)) (LN (LL B good I7 h8x16) (LL B good I7 h8x48))) (LN (LN (LL B good I7 h8x8) (LL B good I7 h8x40)) (LN (LL B good I7 h8x24) (LL B good I7 h8x56)))) (LN (LN (LN (LL B good I7 h8x4) (LL B good I7 h8x36)) (LN (LL B good I7 h8x20) (LL B good I7 h8x52))) (LN (LN (LL B good I7 h8x12) (LL B good I7 h8x44)) (LN (LL B good I7 h8x28) (LL B good I7 h8x60))))) (LN (LN (LN (LN (LL B good I7 h8x2) (LL B good I7 h8x34)) (LN (LL B good I7 h8x18) (LL B good I7 h8x50))) (LN (LN (LL B good I7 h8x10) (LL B good I7 h8x42)) (LN (LL B good I7 h8x26) (LL B good I7 h8x58)))) (LN (LN (LN (LL B good I7 h8x6) (LL B good I7 h8x38)) (LN (LL B good I7 h8x22) (LL B good I7 h8x54))) (LN (LN (LL B good I7 h8x14) levelEmpty) (LN (LL B good I7 h8x30) (LL B good I7 h8x62)))))) (LN (LN (LN (LN (LN (LL B good I7 h8x1) (LL B good I7 h8x33)) (LN (LL B good I7 h8x17) (LL B good I7 h8x49))) (LN (LN (LL B good I7 h8x9) (LL B good I7 h8x41)) (LN (LL B good I7 h8x25) (LL B good I7 h8x57)))) (LN (LN (LN (LL B good I7 h8x5) (LL B good I7 h8x37)) (LN (LL B good I7 h8x21) levelEmpty)) (LN (LN (LL B good I7 h8x13) (LL B good I7 h8x45)) (LN (LL B good I7 h8x29) (LL B good I7 h8x61))))) (LN (LN (LN (LN (LL B good I7 h8x3) (LL B good I7 h8x35)) (LN (LL B good I7 h8x19) (LL B good I7 h8x51))) (LN (LN levelEmpty (LL B good I7 h8x43)) (LN (LL B good I7 h8x27) (LL B good I7 h8x59)))) (LN (LN (LN (LL B good I7 h8x7) (LL B good I7 h8x39)) (LN (LL B good I7 h8x23) (LL B good I7 h8x55))) (LN (LN (LL B good I7 h8x15) (LL B good I7 h8x47)) (LN (LL B good I7 h8x31) (LL B good I7 h8x63)))))))
def g9x0 := groupsOf bank shared 12 (fields 8 6 186 [0x12d056deff060a06,0x4183408140a8400c,0xb73fc202418b1e01,0x20502a100304b415,0xf12080621a109130,0x168c00c12d056d2f,0x606f7fc10540c08,0xc00c12d056caff1a,0x578141ad84808168,0x1e8c00c12d056f1,0xd056ef19c181ae06,0x9742c341e8c00c12,0xc12d056e2668181,0x1819681850168c0,0x68c00c12d056d7f1,0xcc7c8281a3810681,0xc08168c00c12d056,0xc2018841014043c0,0x300304b415b114ff,0x706800415030205a,0xc12d0474fa4ff0,0x241bec044408168c,0x304b1f225b93fc,0x2d0207040d0205a3])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h9x0 : K true T tab 8 D8 g9x0 = true := rfl
def g9x1 := groupsOf bank shared 3 (fields 8 6 45 [0x12d056c3ff210706,0x91a446008168c00c,0xc12d056fd8b4181,0xc201951d808168c0,0x300304b0d345b93f,0x9b450b0d0205a])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h9x1 : K true T tab 8 D8 g9x1 = true := rfl
def g9x2 := groupsOf bank shared 9 (fields 7 9 139 [0xc25c1b6a0fe10406,0xf812408282117f00,0xe0db2d7f94143083,0x60c483893f80612,0xc25c1b7b46ffc3,0x60cc3fe60105127f,0xe0184b836ec92ff8,0x161a05fea9a0a24f,0xfc03097058aa527f,0x103020420d041449,0xb822a8a93f890d68,0x2106820a24fe0184,0x60db527f141b8810,0xd041449fc0301cf,0x527f0a1b0ca0e102,0x1449fc00f432e0db,0x36d49fc386417f34,0x282117f004984b8,0x317f0c5])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h9x2 : K true T tab 8 D8 g9x2 = true := rfl
def g9x3 := groupsOf bank shared 6 (fields 7 9 94 [0xc25c1b6a1fe0c586,0x3090608282117f00,0xb357f741c3040a04,0x6082893f80612e0d,0xe9dfe203303f950,0x82893f80612e0db,0xda93f850db021506,0x80e24fe0012e9706,0xc1b6a4fe1c3217f9,0x1a1c108bf8034c25,0x1b6a4fe20372ff8b,0x414108bf803ac25c,0x141ebf950])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h9x3 : K true T tab 8 D8 g9x3 = true := rfl
def D9 : BTree StP := (BN (BN (BL g9x0) (BL g9x2)) (BN (BL g9x1) (BL g9x3)))
theorem I9 : LevelNT true T 9 D9 := (LN (LN (LL B good I8 h9x0) (LL B good I8 h9x2)) (LN (LL B good I8 h9x1) (LL B good I8 h9x3)))
def g10x0 := groupsOf bank shared 1 (fields 3 9 10 [0x53c89c75ca9e39dd,0xcb5e0])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h10x0 : K true T tab 9 D9 g10x0 = true := rfl
def D10 : BTree StP := (BL g10x0)
theorem I10 : LevelNT true T 10 D10 := (LL B good I9 h10x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 11 := lowSearchT B I10 48 rfl
end S29
namespace Stop
def T := (r6 120470203498268680)
def R : List Nat := [0,1,2,3,4,5]
def E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,7,15),(4,7,23),(5,0,32)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B : baseOK T R E = true := rfl
def Z : List SliceD := [((r6 1085102592571150095),11,[0,1,3,4,5])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Y : ∀ s ∈ Z, SliceN true R T s := by
  unfold Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceTab (rs:=[0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59]) (b:=false) S29.B S29.L rfl,
    by simp⟩
def C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (certCut 0))
def tab : Tabs := (1,0,C.map (mkCut true Z),RE,RE)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : TabsP true R T tab := ⟨cutsGoodT Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
def bank : RTree Nat := (RN (RN (RN (RL (r6 12297829382473034410)) (RL (r6 18446462603027742720))) (RL (r6 17361641481138401520))) (RN (RN (RL (r6 14757395258967641292)) (RL (r6 18446744069414584320))) (RL (r6 18374966859414961920))))
def shared : List Nat := []
def D10 : BTree StP := BL []
theorem I10 : LevelNT true T 10 D10 := levelEmpty
def g11x0 := groupsOf bank shared 1 (fields 2 2 9 [0x5551f])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h11x0 : K true T tab 10 D10 g11x0 = true := rfl
def D11 : BTree StP := (BL g11x0)
theorem I11 : LevelNT true T 11 D11 := (LL B good I10 h11x0)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L : LowN true R T 12 := lowSearchT B I11 47 rfl
end Stop
def target (x : Fin 6 → Bool) : Bool := (120470203498268680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W Stop.T
def graphF : Sig := graph
theorem nrm_graphF : nrm true graphF = graph := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok Stop.B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨3, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨7, by omega⟩ ⟨15, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨15, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨3, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨15, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok Stop.B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] Stop.T 12) :
    ∀ k, k < 12 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 14 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes Stop.L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [1,5]⟩,⟨.and, [0,4]⟩,⟨.and, [3,4]⟩,⟨.or, [2,6]⟩,⟨.not, [8]⟩,⟨.or, [3,7]⟩,⟨.or, [5,8]⟩,⟨.and, [10,11]⟩,⟨.or, [7,9]⟩,⟨.not, [14]⟩,⟨.and, [0,1]⟩,⟨.or, [12,16]⟩,⟨.or, [13,15]⟩,⟨.and, [17,18]⟩], 19⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 14 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127807__k14

theorem PEqualNP.Outside.V_meta_127807__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (120470203498268680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (120470203498268680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127807__k14.Main.upper, PEqualNP.Outside.V_meta_127807__k14.LB.lower⟩
