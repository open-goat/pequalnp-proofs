import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129313__k13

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
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem inv_inv {R} (a : Wire R) : inv (inv a) = a := by
  funext r
  simp [inv]
theorem constant_inv {R} {a : Wire R} (h : Constant (inv a)) : Constant a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨!b,?_⟩
  rw [←inv_inv a,hb]
  rfl
theorem available_inv {R} {pool : List (Wire R)} {a : Wire R} (h : Available true pool (inv a)) :
    Available true pool a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (constant_inv h))
  · rw [inv_inv] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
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
    exact fun hc => observe_proper b'.prop (constant_inv hc)
  · rw [obs]
    exact fun p bank hp ha => hL p bank hp (available_inv ha)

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

def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w4:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w6:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w7:=0x50505050505050505050505050505050
def w8:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w9:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w10:=0x30003000300030003000300030003000
def w11:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w12:=0x30303030303030303030303030303030
def w13:=0xf000f000f000f000f000f000f000f000
def w14:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w15:=0x33003300330033003300330033003300
def w16:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w17:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w18:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w19:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w20:=0xccccdfccccccdfccccccdfccccccdfcc
def w21:=0xffffa080ffffa080ffffa080ffffa080
def w22:=0xffff80a0ffff80a0ffff80a0ffff80a0
def w23:=0xf000f000f000f000f000f000f000f0
def w24:=0xffff2020ffff2020ffff2020ffff2020
def w25:=0x22222222222222222222222222222222
def w26:=0xffff0030ffff0030ffff0030ffff0030
def w27:=0x50f050f050f050f050f050f050f050f0
def w28:=0x5f005f005f005f005f005f005f005f00
def w29:=0xf050f000f050f000f050f000f050f0
def w30:=0xffffa888ffffa888ffffa888ffffa888
def w31:=0xffff88a8ffff88a8ffff88a8ffff88a8
def w32:=0x5fff00a05fff00a05fff00a05fff00a0
def w33:=0x5f0000005f0000005f0000005f00
def w34:=0xa0a0ffeca0a0ffeca0a0ffeca0a0ffec
def w35:=0xffe00000ffe00000ffe00000ffe0
def w36:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w37:=0xffcca080ffcca080ffcca080ffcca080
def w38:=0xffffffa0ffffffa0ffffffa0ffffffa0
def w39:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w40:=0xffff0000ffff0000ffff0000ffff0000
def w41:=0xccecccecccecccecccecccecccecccec
def w42:=0xffcc0000ffcc0000ffcc0000ffcc
def w43:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w44:=0x5fa05fa05fa05fa05fa05fa05fa05fa0
def w45:=0x5f4c00005f4c00005f4c00005f4c
def w46:=0xa000a000a000a000a000a000a000a000
def w47:=0xffff00a0ffff00a0ffff00a0ffff00a0
def w48:=0xf0f00030f0f00030f0f00030f0f00030
def w49:=0x1f001f001f001f001f001f001f001f00
def w50:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w51:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w52:=0xceeeceeeceeeceeeceeeceeeceeeceee
def w53:=0xa888a888a888a888a888a888a888a888
def w54:=0xe000e000e000e000e000e000e000e000
def w55:=0xf0f000a0f0f000a0f0f000a0f0f000a0
def w56:=0xffff00aaffff00aaffff00aaffff00aa
def w57:=0x20202020202020202020202020202020
def w58:=0xecececececececececececececececec
def w59:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w60:=0x30103010301030103010301030103010
def w61:=0xa080a080a080a080a080a080a080a080
def w62:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w63:=0x77447744774477447744774477447744
def w64:=0xffccffccffccffccffccffccffccffcc
def w65:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w66:=0xf050f050f050f050f050f050f050f050
def w67:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0
def w68:=0xff00a000ff00a000ff00a000ff00a000
def w69:=0x70507050705070507050705070507050
def w70:=0xffff0022ffff0022ffff0022ffff0022
def w71:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w72:=0x50705070507050705070507050705070
def w73:=0xa000a000a000a000a000a000a000a0
def w74:=0xffffececffffececffffececffffecec
def w75:=0xff00a000ff00a000ff00a000ff00a0
def w76:=0xffc00000ffc00000ffc00000ffc0
def w77:=0xffff88aaffff88aaffff88aaffff88aa
def w78:=0x22322232223222322232223222322232
def w79:=0x88888888888888888888888888888888
def w80:=0xcceecceecceecceecceecceecceeccee
def w81:=0xe000e000e000e000e000e000e000e0
def w82:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w83:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w84:=0xff500000ff500000ff500000ff50
def w85:=0x33330022333300223333002233330022
def w86:=0xf0500000f0500000f0500000f050
def w87:=0xff440000ff440000ff440000ff44
def w88:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w89:=0x22022202220222022202220222022202
def w90:=0xdcfcdcfcdcfcdcfcdcfcdcfcdcfcdcfc
def w91:=0xaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8a
def w92:=0x88a888a888a888a888a888a888a888a8
def w93:=0x33203320332033203320332033203320
def w94:=0xaa880000aa880000aa880000aa88
def w95:=0xeeceeeceeeceeeceeeceeeceeeceeece
def w96:=0x300030003000300030003000300030
def w97:=0x33332020333320203333202033332020
def w98:=0x10301030103010301030103010301030
def w99:=0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def w100:=0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0
def w101:=0xffffcceeffffcceeffffcceeffffccee
def w102:=0xf0c00000f0c00000f0c00000f0c0
def w103:=0xffffa000ffffa000ffffa000ffffa000
def w104:=0x80a080a080a080a080a080a080a080a0
def w105:=0xaaaa0022aaaa0022aaaa0022aaaa0022
def w106:=0x2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a
def w107:=0xee00ee00ee00ee00ee00ee00ee00ee
def w108:=0x220022002200220022002200220022
def w109:=0xeecceecceecceecceecceecceecceecc
def w110:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w111:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w112:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w113:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w114:=0xddccddccddccddccddccddccddccddcc
def w115:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w116:=0x30f030f030f030f030f030f030f030f0
def w117:=0x70707070707070707070707070707070
def w118:=0xffff8888ffff8888ffff8888ffff8888
def w119:=0x77007700770077007700770077007700
def w120:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w121:=0x3f003f003f003f003f003f003f003f00
def w122:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w123:=0x44444444444444444444444444444444
def w124:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w125:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w126:=0x55005500550055005500550055005500
def w127:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w128:=0x5f5f00005f5f00005f5f00005f5f0000
def w129:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w130:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w131:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w132:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w133:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w134:=0x4444cccc4444cccc4444cccc4444cccc
def w135:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w136:=0xf5f50000f5f50000f5f50000f5f50000
def w137:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w138:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w139:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w140:=0xcccccc00cccccc00cccccc00cccccc00
def w141:=0xffff0a0affff0a0affff0a0affff0a0a
def w142:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w143:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w144:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w145:=0xf0f00000f0f00000f0f00000f0f0
def w146:=0xf0f00000f0f00000f0f00000f0f0000
def w147:=0xf0f00000f0f00000f0f00000f0f00000
def w148:=0xff000000ff000000ff000000ff0000
def w149:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w150:=0xaaaa0000aaaa0000aaaa0000aaaa
def w151:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w152:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w153:=0xffffff00ffffff00ffffff00ffffff00
def w154:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w155:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w156:=0xff30aa20ff30aa20ff30aa20ff30aa20
def w157:=0xff300000ff300000ff300000ff30
def w158:=0x500050005000500050005000500050
def w159:=0x33332222333322223333222233332222
def w160:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w161:=0x55550000555500005555000055550000
def w162:=0x33101010331010103310101033101010
def w163:=0xff00ff0000000000ff00ff0000000000
def w164:=0xff505050ff505050ff505050ff505050
def w165:=0xffff000000000000ffff000000000000
def w166:=0xff00ff0000000000ff00ff00
def w167:=0xf0f000f0f0f00000f0f000f0f0f0
def w168:=0xffff0000ff000000ffff0000ff000000
def w169:=0xff00ff0000000000ff00ff00000000
def w170:=0xffffffff00000000ffffffff00000000
def w171:=0x505050005050500050505000505050
def w172:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w173:=0x33303030333030303330303033303030
def w174:=0xa0a0b0b0a0b0b0b0a0a0b0b0a0b0b0b0
def w175:=0xf0f050f0f0f00000f0f050f0f0f0
def w176:=0xffff0000af000000ffff0000af000000
def w177:=0xffff5050ff505050ffff5050ff505050
def w178:=0x55505550555055505550555055505550
def w179:=0xff0fff000f0f0000ff0fff000f0f0000
def w180:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w181:=0xff0fff000f000000ff0fff000f000000
def w182:=0xafafafafafaaafaaafafafafafaaafaa
def w183:=0xffafaaaa00a0aaaaffafaaaa00a0aaaa
def w184:=0xff0fff0f00000000ff0fff0f00000000
def w185:=0xfffff0f0fff0f0f0fffff0f0fff0f0f0
def w186:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w187:=0xff0fff00ff00ff00ff0fff00ff00ff00
def w188:=0xc0c0f0f0c0f0f0f0c0c0f0f0c0f0f0f0
def w189:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w190:=0xf0ff0f00ff0f0f00f0ff0f00ff0f0f0
def w191:=0xafafaaaaafaaaaaaafafaaaaafaaaaaa
def w192:=0x33331010331010103333101033101010
def w193:=0xafaf0000af000000afaf0000af000000
def w194:=0xafaf8c8caf8c8c8cafaf8c8caf8c8c8c
def w195:=0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w196:=0xafaf8c8c8c8c8c8cafaf8c8c8c8c8c8c
def w197:=0xafafa0a0afa0a0a0afafa0a0afa0a0a0
def w198:=0xf0ffffff0f000000f0ffffff0f0000
def w199:=0xffffccccccccccccffffcccccccccccc
def w200:=0xfff0fff000000000fff0fff000000000
def w201:=0xff000000ff000000ff000000ff000000
def w202:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w203:=0x55505550505050505550555050505050
def w204:=0xffccffccccccccccffccffcccccccccc
def w205:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w206:=0xffffff00ff00ff00ffffff00ff00ff00
def w207:=0xaf00aaafafaaaa00af00aaafafaaaa
def w208:=0x500050505050500050005050505050
def w209:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w210:=0xff0000ffff000000ff0000ffff0000
def w211:=0xaaafaaaaafafaaaaaaafaaaaafafaaaa
def w212:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f0
def w213:=0x30ff30303030303030ff303030303030
def w214:=0xf000f0f0f0f0f0f0f000f0f0f0f0f0f0
def w215:=0x55554444444444445555444444444444
def w216:=0x54545454545454545454545454545454
def w217:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w218:=0xfcfc0000fc000000fcfc0000fc000000
def w219:=0xff0f0000cc0c0000ff0f0000cc0c0000
def w220:=0xff0fff00cc0ccc00ff0fff00cc0ccc00
def w221:=0xf0fffff0f00ff000f0fffff0f00ff00
def w222:=0xf0f0000ffff00000f0f0000ffff0000
def w223:=0xfff00000ff000000fff00000ff000000
def w224:=0xf0f0000ff0000000f0f0000ff000000
def w225:=0xa0a0b0b0b0b0b0b0a0a0b0b0b0b0b0b0
def w226:=0xffff0000ff000000ffff0000ff00
def w227:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w228:=0xcfcfcfcf00000000cfcfcfcf00000000
def w229:=0xf0f0c0c0f0c0c0c0f0f0c0c0f0c0c0c0
def w230:=0xf0ff0f0f0f0f0f00f0ff0f0f0f0f0f0
def w231:=0xf0f00000f0000000f0f00000f0000000
def w232:=0xf0f00000ff000000f0f00000ff000000
def w233:=0xf0f00000ffff0000f0f00000ffff0000
def w234:=0xf0f00000f0ff0000f0f00000f0ff0000
def w235:=0xf0f0f000f000f000f0f0f000f000f000
def w236:=0xffafff00ff00ff00ffafff00ff00ff00
def w237:=0x5000ff00ff00ff005000ff00ff00ff00
def w238:=0xefefefefccccccccefefefefcccccccc
def w239:=0xcfcfcfcfcf00cf00cfcfcfcfcf00cf00
def w240:=0xffffffffff00ff00ffffffffff00ff00
def w241:=0xf0000ffff0000000f0000ffff0000
def w242:=0x33330000333300003333000033330000
def w243:=0xccffccccccccccccccffcccccccccccc
def w244:=0xff30ff3030303030ff30ff3030303030
def w245:=0xff0fff0000000000ff0fff0000000000
def w246:=0xffffffffccccccccffffffffcccccccc
def w247:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w248:=0xff00000000000000ff000000000000
def w249:=0x55555050555050505555505055505050
def w250:=0xfff0f0f0ff000000fff0f0f0ff000000
def w251:=0xcc00cccccccccc00cc00cccccccccc
def w252:=0x50ff0000ffff000050ff0000ffff0000
def w253:=0x33330000330000003333000033000000
def w254:=0xffafffaaafafaaaaffafffaaafafaaaa
def w255:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w256:=0xf0f00000f0000000f0f00000f000000
def w257:=0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w258:=0xffff0000f0000000ffff0000f0000000
def w259:=0xfffff000f000f000fffff000f000f000
def w260:=0xff54ff5454545454ff54ff5454545454
def w261:=0x33303330333033303330333033303330
def w262:=0xffff333033303330ffff333033303330
def w263:=0x505550005055500050555000505550
def w264:=0xf0fff000f0fff000f0fff000f0fff0
def w265:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w266:=0xff0f0f0fff000000ff0f0f0fff000000
def w267:=0xffafafafffaaaaaaffafafafffaaaaaa
def w268:=0x33333030333030303333303033303030
def w269:=0xff0000afff000000ff0000afff0000
def w270:=0xff50ff5050505050ff50ff5050505050
def w271:=0xffffff00ffff0000ffffff00ffff0000
def w272:=0xff0f000000000000ff0f0000
def w273:=0xffafaaaaffafaaaaffafaaaaffafaaaa
def w274:=0xffcfffcfccccccccffcfffcfcccccccc
def w275:=0xff00ffff00ff0000ff00ffff00ff00
def w276:=0xaf00afaaaaaaaa00af00afaaaaaaaa
def w277:=0xcf00cfcccccccc00cf00cfcccccccc
def w278:=0xcc00cccccccccccccc00cccccccccccc
def w279:=0xf0fff0f0f0f0f0f0f0fff0f0f0f0f0f0
def w280:=0xffff303030303030ffff303030303030
def w281:=0x50505050ff50505050505050ff505050
def w282:=0xfffc0000ff000000fffc0000ff000000
def w283:=0xfff00000fff00000fff00000fff00000
def w284:=0xff00ff00ff000000ff00ff00ff00
def w285:=0xffff000000000000ffff0000
def w286:=0x33103310331033103310331033103310
def w287:=0xf0f0f0f000000000f0f0f0f000000000
def w288:=0x55554444554444445555444455444444
def w289:=0xffaf0000ff000000ffaf0000ff000000
def w290:=0xffff330033003300ffff330033003300
def w291:=0xff50505050505050ff50505050505050
def w292:=0xf00000f0f0000000f00000f0f00000
def w293:=0xffff3030ff303030ffff3030ff303030
def w294:=0xf00000ffff000000f00000ffff0000
def w295:=0xff00cccccccccc00ff00cccccccccc
def w296:=0xffcccccccccccc00ffcccccccccccc
def w297:=0xf0f0f0f000000000f0f0f0f0
def w298:=0xffffccccffccccccffffccccffcccccc
def w299:=0xffff00f0fff000f0ffff00f0fff000f0
def w300:=0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
def w301:=0xf0f000000f0f0000f0f000000f0f0000
def w302:=0xffffffff30303030ffffffff30303030
def w303:=0xff303030ff303030ff303030ff303030
def w304:=0xccff0000ccff0000ccff0000ccff0000
def w305:=0xffff0000cccc0000ffff0000cccc0000
def w306:=0xafaf0000afaf0000afaf0000afaf0000
def w307:=0xafafafaf8c8c8c8cafafafaf8c8c8c8c
def w308:=0xf3f0000033000000f3f0000033000000
def w309:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w310:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w311:=0xffcfccccccccccccffcfcccccccccccc
def w312:=0xff300000ff300000ff300000ff300000
def w313:=0xffff000030300000ffff000030300000
def w314:=0xffff000033000000ffff000033000000
def w315:=0xff330000ff000000ff330000ff000000
def w316:=0xff50505000000000ff50505000000000
def w317:=0xccffcccccccfccccccffcccccccfcccc
def w318:=0xffff00000f0f0000ffff00000f0f0000
def w319:=0xfcfc00fcfcfc0000fcfc00fcfcfc
def w320:=0xafafaf00aaaaaa00afafaf00aaaaaa
def w321:=0xff0f0f0f00000000ff0f0f0f00000000
def w322:=0xffcfcfcfccccccccffcfcfcfcccccccc
def w323:=0xffff00f0f0f0f0f0ffff00f0f0f0f0f0
def w324:=0xf0f0000f0f000000f0f0000f0f00000
def w325:=0xffff0000ff500000ffff0000ff500000
def w326:=0xffafafafff000000ffafafafff000000
def w327:=0xcfcf0000cf000000cfcf0000cf000000
def w328:=0xcfcfcf00cf00cf00cfcfcf00cf00cf00
def w329:=0xff0f0000ff000000ff0f0000ff000000
def w330:=0xf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c
def w331:=0xc0f0000ccff00000c0f0000ccff0000
def w332:=0xf0f0ffff00000000f0f0ffff00000000
def w333:=0xffffffff33003300ffffffff33003300
def w334:=0xf0f0fffff000ff00f0f0fffff000ff00
def w335:=0xff00fff0f0f0f0f0ff00fff0f0f0f0f0
def w336:=0xff00f0f0f0f0f0f0ff00f0f0f0f0f0f0
def w337:=0xf0000033f3000000f0000033f30000
def w338:=0xff545454ff545454ff545454ff545454
def w339:=0xf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
def w340:=0xffff00ff00ff0000ffff00ff00ff00
def w341:=0xcc404040cc404040cc404040cc404040
def w342:=0xf000ff00ff00ff00f000ff00ff00ff00
def w343:=0xff0f000000000000ff0f000000000000
def w344:=0xffffffffff0f0000ffffffffff0f0000
def w345:=0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w346:=0xf0f00000f3f30000f0f00000f3f30000
def w347:=0xffccccccccccccccffcccccccccccccc
def w348:=0xf0f0ffff30003300f0f0ffff30003300
def w349:=0xff00cc00cc00cc00ff00cc00cc00cc00
def w350:=0xf3f0ffff33003300f3f0ffff33003300
def w351:=0xfff0ccc0ccc0ccc0fff0ccc0ccc0ccc0
def w352:=0xffcf0000ff000000ffcf0000ff000000
def w353:=0xfff0f000f000f000fff0f000f000f00
def w354:=0xfff000f0fff00000fff000f0fff0
def w355:=0xffffffff00f000f0ffffffff00f000f0
def w356:=0xfffff0f0f0f00000fffff0f0f0f0
def w357:=0xf0f00000fff00000f0f00000fff0000
def w358:=0xfff0f0f0f0f0f000fff0f0f0f0f0f0
def w359:=0xffafaaaaffaaaaaaffafaaaaffaaaaaa
def w360:=0xf0f0f0f000000000f0f0f0f00000000
def w361:=0xf0f0f0f0f000f000f0f0f0f0f000f00
def w362:=0xf0fcccccccccccc0f0fcccccccccccc
def w363:=0xcc0fcc00cc0fcc00cc0fcc00cc0fcc00
def w364:=0xf0ffff00c0cccc00f0ffff00c0cccc
def w365:=0xcccccccccccc0000cccccccccccc
def w366:=0xff00ff00af000000ff00ff00af0000
def w367:=0xff00ff000f000000ff00ff000f0000
def w368:=0xff00ff00af000000ff00ff00af000000
def w369:=0xf0ffff0000000000f0ffff00000000
def w370:=0xffff0f000f000f00ffff0f000f000f00
def w371:=0x73507350735073507350735073507350
def w372:=0xafafafaf00000000afafafaf00000000
def w373:=0xaf000000af000000af000000af0000
def w374:=0xaf00af0000000000af00af00
def w375:=0xafaf000000000000afaf0000
def w376:=0xff00ff0050005000ff00ff0050005000
def w377:=0x50005000ff00ff0050005000ff00ff00
def w378:=0xfffcfffcff00ff00fffcfffcff00ff00
def w379:=0xffcfffcfff00ff00ffcfffcfff00ff00
def w380:=0x40404040cccccccc40404040cccccccc
def w381:=0x3030ffff000000003030ffff00000000
def w382:=0x30300000ffff000030300000ffff0000
def w383:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w384:=0x3f0f3f0f330033003f0f3f0f33003300
def w385:=0x3f3f0f0f000000003f3f0f0f00000000
def w386:=0xa0a0a0a0b0b0b0b0a0a0a0a0b0b0b0b0
def w387:=0xff000000cc000000ff000000cc0000
def w388:=0xf0f0f0f0ff00ff00f0f0f0f0ff00ff00
def w389:=0xff000000f0000000ff000000f00000
def w390:=0xff00ff00fff0fff0ff00ff00fff0fff0
def w391:=0xff0000000f000000ff0000000f0000
def w392:=0xf0000000ff000000f0000000ff0000
def w393:=0xaaafaaaaaaafaaaaaaafaaaaaaafaaaa
def w394:=0xcccfcccccccfcccccccfcccccccfcccc
def w395:=0xf00000f0f0000000f00000f0f0000
def w396:=0x3030000ffff000003030000ffff0000
def w397:=0x30303030ff30ff3030303030ff30ff30
def w398:=0x30303030ffff303030303030ffff3030
def w399:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w400:=0x55555555444444445555555544444444
def w401:=0xfff0000ffff00000fff0000ffff0000
def w402:=0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
def w403:=0xffffffff50505050ffffffff50505050
def w404:=0xfff0000000000000fff000000000000
def w405:=0xfff0fff0fff00000fff0fff0fff0
def w406:=0xf0f0000ff0fff000f0f0000ff0fff00
def w407:=0xf000000ff0000000f000000ff0000
def w408:=0x55555555505050505555555550505050
def w409:=0xf0f0000ff0f00000f0f0000ff0f0000
def w410:=0xfff00000f0f00000fff00000f0f0000
def w411:=0xff00ff00cc00cc00ff00ff00cc00cc
def w412:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w413:=0x50ff000050ff000050ff000050ff0000
def w414:=0x5050ffff000000005050ffff00000000
def w415:=0xcccc0000ffff0000cccc0000ffff0000
def w416:=0xfff0fff0ff00ff00fff0fff0ff00ff00
def w417:=0xff0fff0fff00ff00ff0fff0fff00ff00
def w418:=0xffccffcc00000000ffccffcc00000000
def w419:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w420:=0xffffffff00ff0000ffffffff00ff0000
def w421:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w422:=0xffffff00ff0fff00ffffff00ff0fff00
def w423:=0x50ff505050ff505050ff505050ff5050
def w424:=0x50505050ff50ff5050505050ff50ff50
def w425:=0x50505050ffff505050505050ffff5050
def w426:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w427:=0xffccffcc00000000ffccffcc
def w428:=0xccccffff00000000ccccffff00000000
def w429:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w430:=0xff50ff5000000000ff50ff50
def w431:=0x50500000ffff000050500000ffff0000
def w432:=0xff00000000000000ff000000
def w433:=0x50505050555055505050505055505550
def w434:=0x50505050555550505050505055555050
def w435:=0xff0fff0ff000f000ff0fff0ff000f000
def w436:=0xf000f0ffff00f000f000f0ffff00f0
def w437:=0xf0f0f0f000f0f0f0f0f0f0f000f0f0f0
def w438:=0xff50ff5000000000ff50ff5000000000
def w439:=0xffffff00ffccff00ffffff00ffccff00
def w440:=0xffff0000ff0f0000ffff0000ff0f0000
def w441:=0xfff0ff00ff00ff00fff0ff00ff00ff00
def w442:=0xff0fffffff00ff00ff0fffffff00ff00
def w443:=0xff0f00000f0f0000ff0f00000f0f0000
def w444:=0x33330000000000003333000000000000
def w445:=0xfff0fff0ffc0ffc0fff0fff0ffc0ffc0
def w446:=0xff00ff00f000f000ff00ff00f000f0
def w447:=0xf0f0f000f000f000f0f0f000f000f00
def w448:=0xfff0fff0ff00fff0fff0fff0ff00fff0
def w449:=0xfff00000fff00000fff00000fff0000
def w450:=0xf000f00ff00ff000f000f00ff00ff00
def w451:=0xff00ff000f000f00ff00ff000f000f00
def w452:=0xff00000000000000ff00000000000000
def w453:=0xff00ff000000ff00ff00ff000000ff00
def w454:=0xffafff00ffafff00ffafff00ffafff00
def w455:=0xccffccff00000000ccffccff00000000
def w456:=0xc0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0
def w457:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
def w458:=0xaf00af00af00af00af00af00af00af00
def w459:=0xcccfcccfcccccccccccfcccfcccccccc
def w460:=0xaf00af0000000000af00af0000000000
def w461:=0xcf00cf0000000000cf00cf00000000
def w462:=0xccff000000000000ccff000000000000
def w463:=0xf3f0f3f033003300f3f0f3f033003300
def w464:=0xffff0000f0f00000ffff0000f0f00000
def w465:=0xf0f0ffffc0c0ccccf0f0ffffc0c0cccc
def w466:=0xf0f00003f3f00000f0f00003f3f0000
def w467:=0x33333333000000003333333300000000
def w468:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w469:=0xfcfcfcfcfcfc0000fcfcfcfcfcfc
def w470:=0x5000ff005000ff005000ff005000ff00
def w471:=0xff00ff0050005000ff00ff00500050
def w472:=0xffafffafff00ff00ffafffafff00ff00
def w473:=0xffffff0000000000ffffff00000000
def w474:=0xff00000000000000ff0000
def w475:=0xff030000ff030000ff030000ff030000
def w476:=0xffff000003030000ffff000003030000
def w477:=0xfff0000000000000fff0000000000000
def w478:=0xffff0000000f0000ffff0000000f0000
def w479:=0xf0f0f0f00000f0f0f0f0f0f00000f0f0
def w480:=0xff0fffff00000000ff0fffff00000000
def w481:=0xff0f0000ffff0000ff0f0000ffff0000
def w482:=0xffff000000f00000ffff000000f00000
def w483:=0xffff00000f000000ffff00000f000000
def w484:=0xfff0ff0000000000fff0ff0000000000
def w485:=0xfff0ffffff00ff00fff0ffffff00ff00
def w486:=0xff0fff00ffffff00ff0fff00ffffff00
def w487:=0xaaafaaafaaaaaaaaaaafaaafaaaaaaaa
def w488:=0xcfcf000000000000cfcf000000000000
def w489:=0xfff0fff000f000f0fff0fff000f000f0
def w490:=0xfff0fff00000fff0fff0fff00000fff0
def w491:=0xc000c0cccccccc00c000c0cccccccc
def w492:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w493:=0xf0ff000000000000f0ff000000000000
def w494:=0xff00fff0fff0fff0ff00fff0fff0fff0
def w495:=0xafafaaaaaaaaaaaaafafaaaaaaaaaaaa
def w496:=0xffffffffaf00af00ffffffffaf00af00
def w497:=0xffffffffafaf0000ffffffffafaf0000
def w498:=0xcf000000cf000000cf000000cf0000
def w499:=0x3f0f3f0f000000003f0f3f0f00000000
def w500:=0x33030000330300003303000033030000
def w501:=0x33033300330333003303330033033300
def w502:=0x33330000030300003333000003030000
def w503:=0xcfcfcccccccccccccfcfcccccccccccc
def w504:=0xff500000ff500000ff500000ff500000
def w505:=0xffff000050500000ffff000050500000
def w506:=0xfff0fff000000000fff0fff00000000
def w507:=0xfff0fff000000000fff0fff0
def w508:=0xf0f0000000000000f0f0000000000000
def w509:=0xf0f0000000000000f0f000000000000
def w510:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w511:=0x50ff50ff5050505050ff50ff50505050
def w512:=0xf000f000f000f000f000f000f000f00
def w513:=0x33303330330033003330333033003300
def w514:=0x33033303330033003303330333003300
def w515:=0x33333300330033003333330033003300
def w516:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w517:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w518:=0xffffffff33330000ffffffff33330000
def w519:=0xf0f0f0f0f000f0f0f0f0f0f0f000f0f0
def w520:=0xaf000000af000000af000000af000000
def w521:=0xafaf000000000000afaf000000000000
def w522:=0xf000000ff0000000f000000ff000000
def w523:=0xffffcccccfcfccccffffcccccfcfcccc
def w524:=0xcfcf000000000000cfcf0000
def w525:=0xcc40cc40cc40cc40cc40cc40cc40cc40
def w526:=0xaf00af0000000000af00af00000000
def w527:=0xfff0fff0ccc0ccc0fff0fff0ccc0ccc0
def w528:=0xff03ff0300000000ff03ff0300000000
def w529:=0xff30ff3000000000ff30ff3000000000
def w530:=0xff0fff0fcc0ccc0cff0fff0fcc0ccc0c
def w531:=0x30303030333033303030303033303330
def w532:=0x30303030333330303030303033333030
def w533:=0xffffffffff50ff50ffffffffff50ff50
def w534:=0xfffffffff000f000fffffffff000f000
def w535:=0xffffffffff000000ffffffffff000000
def w536:=0xafafafafaf00af00afafafafaf00af00
def w537:=0xffff505050505050ffff505050505050
def w538:=0x50ff50ff0000000050ff50ff00000000
def w539:=0xffcfff00ffcfff00ffcfff00ffcfff00
def w540:=0xff33ff0000000000ff33ff0000000000
def w541:=0x3030000333300000303000033330000
def w542:=0xff00ffff00000000ff00ffff00000000
def w543:=0xffff000000ff0000ffff000000ff0000
def w544:=0xff000000ffff0000ff000000ffff0000
def w545:=0xff00ff00ffffff00ff00ff00ffffff00
def w546:=0x3f0f00003f0f00003f0f00003f0f0000
def w547:=0x3f0f33003f0f33003f0f33003f0f3300
def w548:=0x3f3f00000f0f00003f3f00000f0f0000
def w549:=0xf000f0fff0fff000f000f0fff0fff0
def w550:=0xffcfccccffcfccccffcfccccffcfcccc
def w551:=0xfffcfffcccccccccfffcfffccccccccc
def w552:=0xffafffafaaaaaaaaffafffafaaaaaaaa
def w553:=0xffff00f000f000f0ffff00f000f000f0
def w554:=0xf000ff0000000000f000ff00000000
def w555:=0xf0f0f0fff00ff000f0f0f0fff00ff00
def w556:=0x55505050555050505550505055505050
def w557:=0xfff0f0f000000000fff0f0f00000000
def w558:=0x55555050505050505555505050505050
def w559:=0xfcfcffffccccccccfcfcffffcccccccc
def w560:=0xfcfcccccccccccccfcfccccccccccccc
def w561:=0xfcfcfcfc00000000fcfcfcfc
def w562:=0xf000f00000000000f000f000
def w563:=0xf0000000f0000000f0000000f00000
def w564:=0xf0f0000000000000f0f00000
def w565:=0xf0000000f0000000f0000000f0000
def w566:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w567:=0xf0fff0ff00000000f0fff0ff00000000
def w568:=0xf000f00000000000f000f000000000
def w569:=0xf0fffff000000000f0fffff00000000
def w570:=0xf000f00000000000f000f00000000000
def w571:=0xffffffff0f000f00ffffffff0f000f00
def w572:=0xffffffff0f0f0000ffffffff0f0f0000
def w573:=0xf000f00000000000f000f00000000
def w574:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w575:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w576:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w577:=0xff00ff00f000f000ff00ff00f000f000
def w578:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w579:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w580:=0xfffffffff0f00000fffffffff0f00000
def w581:=0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w582:=0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0
def w583:=0xfcfcfcfc00000000fcfcfcfc00000000
def w584:=0xf00ff000f00ff000f00ff000f00ff00
def w585:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w586:=0xf0000000f0000000f0000000f0000000
def w587:=0xf000f00000000000f000f0
def w588:=0xf000ff00f000ff00f000ff00f000ff00
def w589:=0xf000f000ff00ff00f000f000ff00ff00
def w590:=0xf000f000f0f0f0f0f000f000f0f0f0f0
def s1_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (5,7)) (RL (5,4)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w1,w2],[1,2,3,4])]
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 63 (rfl)
def s2_T : Nat := 0x66666666666666666666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,4,s2_C.map (mkCut true s2_Z),(RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w0,w1],[1,2,3,4])]
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 (rfl)
def s3_T : Nat := 0x8ade8ade8ade8ade8ade8ade8ade8ade
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[3,0,1]),(0x330033003300330033003300330033,3,[0,2])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=4) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s3_t : Tabs := (2,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (2,0)) (RL (1,8))) (RL (4,0))) (RN (RL (1,0)) (RL (9,13)))) (RN (RN (RL (15,13)) (RL (2,10))) (RN (RL (15,14)) (RL (4,12))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w0,w1,w2,w3],[1,2,3,4,6,10]),([w0,w4,w2,w5],[1,2,3,4,6,8])]
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w6,w0,w1,w2,w5],[1,2,6,3,7,9,0,11,10]),([w7,w0,w1,w2,w5],[1,6,2,8,3,5,9,0,11,10]),([w0,w1,w2,w8],[1,2,5,7,4,6,9,10,11])]
noncomputable def s3_D4 : BTree StP := (BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
noncomputable def s3_G5x0:=[([w0,w1,w2,w5],[1,2,3,4,5,6,7,0,10,11])]
noncomputable def s3_D5 : BTree StP := (BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 5 (rfl)
def s4_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (6,4)) (RL (6,2))) (RL (5,4))) (RN (RN (RL (3,1)) (RL (5,1))) (RL (3,2)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w0,w1,w2],[1,2,3,4,5,6])]
noncomputable def s4_D3 : BTree StP := (BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xbeecbeecbeecbeecbeecbeecbeecbeec
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0x50505050505050505050505050505050,3,[1,3]),(0x55005500550055005500550055005500,3,[1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s4_B s4_L rfl,mkSlice (w:=4) s5_B s2_B s2_L rfl,mkSlice (w:=8) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s5_t : Tabs := (3,13,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (5,4)) (RL (9,8))) (RN (RL (9,1)) (RL (6,4)))) (RN (RN (RL (5,1)) (RL (12,4))) (RL (12,14)))) (RN (RN (RN (RL (10,14)) (RL (12,8))) (RL (15,14))) (RN (RN (RL (6,14)) (RL (10,8))) (RL (3,1))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w9,w1,w2,w5],[1,2,3,8,12,9])]
noncomputable def s5_D3 : BTree StP := (BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w10,w0,w1,w2,w5],[1,2,3,8,12,9,11,7,10,0,14]),([w0,w1,w11,w2,w5],[1,2,3,8,12,9,5]),([w12,w0,w1,w13,w5],[1,6,2,8,3,12,15,14,16]),([w0,w14,w1,w2,w5],[1,4,5,8,13,9,3]),([w15,w0,w1,w13,w2],[1,3,4,8,5,13,6,15,14,16]),([w0,w1,w2,w16,w5],[1,3,2,6,5,4,8])]
noncomputable def s5_D4 : BTree StP := (BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w0,w1,w17,w2,w5],[2,4,3,5,10,11,14,15,16]),([w12,w0,w1,w2,w5],[1,5,9,11,8,2,12,0,14,16,15]),([w15,w0,w1,w2,w5],[1,3,9,10,8,4,13,0,15,16,14]),([w0,w1,w13,w2,w5],[1,8,7,6,3,5,0,14,15,16])]
noncomputable def s5_D5 : BTree StP := (BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w0,w1,w2,w5],[1,2,3,4,5,8,6,9,0,14,15,16])]
noncomputable def s5_D6 : BTree StP := (BL s5_G6x0)
set_option maxHeartbeats 0 in theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0x88a8dfe888a8dfe888a8dfe888a8dfe8
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xf000f000f000f000f000f000f000f000,3,[4,0,1]),(0xffff0000ffff0000ffff0000ffff,7,[1,3,0,2]),(0x2222000022220000222200002222,3,[2,3]),(0x3030000030300000303000003030,3,[0,3]),(0xff000000ff000000ff000000ff,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s6_B s3_B s3_L rfl,mkSliceN (w:=12) s6_B s1_B s1_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,mkSlice (w:=1) s6_B s2_B s2_L rfl,mkSlice (w:=4) s6_B s2_B s2_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(2,3,1)]))) (RL (2,[(0,2,3),(2,4,1)]))) (RN (RL (5,[])) (RL (0,[(0,0,2)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,3)]))) (RN (RL (2,[(0,2,3)])) (RL (2,[(2,2,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (2,[(2,3,1),(3,4,2)]))) (RL (2,[(0,2,3),(2,4,1),(1,5,0)]))) (RN (RL (1,[])) (RL (2,[(2,2,1)])))) (RN (RN (RL (3,[])) (RL (2,[(0,2,3),(2,3,1)]))) (RN (RL (2,[(0,2,3),(1,4,1)])) (RL (2,[(1,0,1)]))))))
def s6_t : Tabs := (18,43,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (19,22))) (RL (3,1))) (RN (RN (RL (9,13)) (RL (31,29))) (RL (14,30)))) (RN (RN (RN (RL (6,2)) (RL (6,30))) (RL (3,2))) (RN (RL (12,13)) (RL (3,0))))) (RN (RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (23,22))) (RN (RN (RL (10,2)) (RL (10,0))) (RL (14,2)))) (RN (RN (RN (RL (6,22)) (RL (8,1))) (RL (31,30))) (RN (RL (14,13)) (RL (12,28)))))) (RN (RN (RN (RN (RN (RL (27,25)) (RL (5,13))) (RL (19,1))) (RN (RN (RL (21,29)) (RL (7,13))) (RL (21,25)))) (RN (RN (RN (RL (8,0)) (RL (19,17))) (RL (15,13))) (RN (RL (21,20)) (RL (31,13))))) (RN (RN (RN (RN (RL (27,26)) (RL (8,16))) (RL (8,24))) (RN (RL (21,17)) (RL (12,4)))) (RN (RN (RN (RL (9,25)) (RL (9,0))) (RL (12,24))) (RN (RL (11,13)) (RL (9,1))))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w18,w1,w2,w5,w19],[4,5,7,8,11,28,3,47,46]),([w0,w20,w2,w5,w19],[1,2,4,5,10,11,12,21]),([w0,w1,w2,w5,w21],[1,2,4,3,5,7,8,11,26]),([w0,w1,w2,w5,w22],[1,2,4,5,7,8,9,21])]
noncomputable def s6_G4x1:=[([w23,w0,w1,w5,w24],[1,2,4,7,8,19,46]),([w25,w0,w2,w5,w26],[1,8,11,2,4,19,17,46]),([w27,w0,w1,w5,w19],[1,22,4,5,7,8,11,10,21,12]),([w23,w28,w0,w1,w19],[1,2,4,7,8,21,5,10,26]),([w29,w0,w1,w5,w19],[1,2,4,5,7,8,11,10,21,47])]
noncomputable def s6_G4x2:=[([w0,w1,w2,w5,w30],[1,5,7,8,11,10,12,22]),([w0,w1,w2,w5,w31],[1,7,8,9,5,11,32,13,15])]
noncomputable def s6_G4x3:=[([w32,w0,w1,w2,w5],[1,4,5,7,8,11,22,12,21,28]),([w0,w14,w1,w5,w19],[4,5,7,8,14,11,46]),([w33,w23,w0,w1,w19],[1,4,2,5,10,11,21,32,8,28]),([w34,w0,w1,w2,w5],[2,4,7,8,11,10,13,22])]
noncomputable def s6_G4x4:=[([w35,w0,w1,w36,w5],[4,7,8,9,17,19,22,15,10,26]),([w0,w1,w2,w5,w37],[4,14,5,7,8,11,28,12]),([w23,w0,w1,w19,w38],[1,2,4,5,10,21,7])]
noncomputable def s6_G4x5:=[([w0,w39,w36,w5,w40],[4,7,8,17,19,22,1,15,49]),([w0,w41,w36,w5,w40],[4,5,7,8,9,17,19,22,15]),([w42,w25,w43,w2,w5],[1,8,4,5,9,11,47]),([w44,w0,w1,w2,w40],[1,2,4,7,8,11,49]),([w23,w0,w1,w3,w19],[1,2,5,10,7,8,21,23]),([w28,w0,w41,w2,w40],[1,2,7,8,11,21,49]),([w0,w41,w2,w5,w19],[1,2,7,8,11,21,23,28]),([w45,w0,w1,w2,w5],[4,5,7,8,14,11,10,12])]
noncomputable def s6_D4 : BTree StP := (BN (BN (BN (BN (BL s6_G4x0) (BL s6_G4x1)) (BL s6_G4x2)) (BL s6_G4x3)) (BN (BL s6_G4x4) (BL s6_G4x5)))
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x1 : K true s6_T s6_t 3 s6_D3 s6_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x2 : K true s6_T s6_t 3 s6_D3 s6_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x3 : K true s6_T s6_t 3 s6_D3 s6_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x4 : K true s6_T s6_t 3 s6_D3 s6_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x5 : K true s6_T s6_t 3 s6_D3 s6_G4x5 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LN (LN (LN (LN (LL s6_B s6_W s6_I3 s6_C4x0) (LL s6_B s6_W s6_I3 s6_C4x1)) (LL s6_B s6_W s6_I3 s6_C4x2)) (LL s6_B s6_W s6_I3 s6_C4x3)) (LN (LL s6_B s6_W s6_I3 s6_C4x4) (LL s6_B s6_W s6_I3 s6_C4x5)))
noncomputable def s6_G5x0:=[([w0,w1,w2,w5,w24],[1,2,4,5,7,8,11,10,19,0,47,46]),([w46,w0,w1,w2,w5,w19],[1,22,5,4,7,8,11,12,10,21,28,23,0]),([w23,w6,w0,w1,w3,w40],[1,5,10,7,22,8,21,9,0,49,48]),([w0,w1,w2,w5,w47],[1,2,4,5,7,8,10,11,13,12,49]),([w33,w0,w1,w2,w5,w19],[1,4,5,2,21,12,10,7,8,11,37,0,47,46]),([w42,w0,w1,w48,w2,w5],[2,3,11,4,8,41,12,13,22,46])]
noncomputable def s6_G5x1:=[([w49,w0,w1,w36,w5,w40],[4,7,8,17,19,22,2,5,9,6,15,10,27]),([w50,w0,w1,w2,w5,w19],[1,2,5,7,8,11,4,28,0,47,46]),([w51,w0,w1,w2,w5,w19],[1,5,7,8,12,17,11,28,21,47,48]),([w0,w1,w52,w2,w5,w40],[5,7,13,32,20,23,28,12,11,1,9,46]),([w53,w0,w1,w2,w5,w40],[1,5,7,11,8,22,12,32,4,9,10,26,0,46])]
noncomputable def s6_G5x2:=[([w0,w1,w54,w36,w5,w40],[4,7,17,8,22,19,23,25,5,9,6,15,10,26]),([w0,w1,w55,w2,w5,w56],[1,11,10,13,41,14,5,9,8,12,49]),([w0,w1,w2,w5,w26],[2,3,5,7,8,11,4,9,32,17,12,13,0,46])]
noncomputable def s6_G5x3:=[([w57,w0,w58,w2,w5,w40],[7,11,8,10,1,2,4,30,46,47]),([w28,w0,w1,w2,w5,w19],[1,2,4,5,7,8,21,10,11,12,0,47,46]),([w15,w0,w1,w2,w5,w19],[4,5,7,8,11,2,0,47,46]),([w23,w0,w1,w5,w19],[1,2,4,7,8,14,5,11,32,21,0,47,46]),([w23,w6,w59,w1,w5,w40],[1,7,22,8,9,14,4,21,28,47]),([w60,w0,w1,w2,w5,w40],[4,7,11,13,28,8,17,31,9,19,49])]
noncomputable def s6_G5x4:=[([w6,w0,w41,w2,w5,w40],[1,7,11,2,8,21,22,28,9,0,49,53]),([w61,w0,w1,w2,w5,w40],[1,7,11,2,8,4,3,22,5,9,26,0,48,49]),([w62,w0,w1,w2,w5,w40],[2,4,3,7,11,10,22,8,0,47,46])]
noncomputable def s6_G5x5:=[([w63,w0,w2,w5,w64,w40],[3,5,7,13,12,2,8,9,18,46]),([w25,w0,w65,w2,w5,w40],[7,8,11,1,2,4,19,5,17,46,47]),([w25,w0,w2,w16,w5,w40],[1,5,7,8,11,12,19,23,29,46,48,49]),([w6,w0,w1,w66,w5,w40],[1,7,11,2,8,12,21,10,22,35,49,47]),([w0,w1,w67,w2,w5,w40],[2,3,7,11,20,4,22,28,5,13,47,48]),([w23,w12,w0,w39,w5,w40],[3,7,31,4,2,11,5,13,46])]
noncomputable def s6_G5x6:=[([w0,w1,w36,w13,w5,w40],[7,17,19,8,22,23,24,46,48,49]),([w25,w43,w2,w5,w64,w40],[5,7,8,9,1,4,11,12,0,47]),([w6,w59,w1,w2,w5,w40],[1,7,11,21,2,8,3,28,22,9,14,49]),([w0,w1,w2,w5,w64,w19],[4,5,7,14,8,12,11,1,0,46]),([w0,w1,w2,w68,w5,w19],[1,2,4,5,21,12,11,7,8,10,28,36,0,47]),([w6,w0,w1,w2,w5,w56],[1,7,11,8,22,5,28,47,48,49,46])]
noncomputable def s6_G5x7:=[([w6,w0,w1,w65,w5,w40],[2,7,11,8,12,21,22,49,46]),([w42,w6,w0,w1,w2,w5],[2,7,11,8,22,4,0,46,47,48,49]),([w12,w0,w1,w66,w5,w40],[4,5,7,11,13,28,8,12,1,32,47,58]),([w12,w0,w1,w2,w5,w56],[4,7,11,13,28,8,31,1,5,47]),([w69,w0,w1,w2,w5,w40],[1,7,8,11,38,13,28,21,5])]
noncomputable def s6_G5x8:=[([w0,w1,w2,w5,w70],[1,2,4,9,11,13,12,47,49]),([w23,w28,w6,w0,w1,w40],[1,7,2,8,4,5,10,21,22,28,0,49,48]),([w6,w0,w14,w1,w5,w40],[1,5,7,2,8,9,4,21,16,0,46,48,47]),([w23,w6,w71,w1,w5,w40],[1,7,22,8,9,14,4,21,5,10,13,46]),([w72,w0,w1,w2,w5,w40],[2,1,3,4,7,8,11,28,5])]
noncomputable def s6_G5x9:=[([w0,w39,w17,w2,w5,w40],[5,7,17,20,4,1,9,19,15,0,46,49]),([w0,w1,w2,w5,w3,w19],[1,2,5,7,8,21,23,10,11,0,47,46]),([w73,w28,w0,w1,w2,w40],[1,7,2,8,11,21,10,3,12,0,49,48]),([w0,w1,w2,w5,w19,w74],[4,5,10,11,7,6,1,47,46])]
noncomputable def s6_G5x10:=[([w75,w0,w1,w2,w5,w19],[1,4,5,12,14,38,11,8,28,7,10,21,37]),([w0,w1,w2,w5,w56],[1,4,9,11,17,13,12,47,49]),([w76,w0,w1,w2,w5],[3,9,17,22,4,12,13,47,49]),([w0,w1,w2,w5,w77],[1,5,7,8,11,13,38,12,28,4,48,47]),([w23,w78,w0,w2,w5,w40],[1,2,3,4,7,8,9,11,10,12,27])]
noncomputable def s6_G5x11:=[([w42,w79,w0,w2,w5,w64],[5,3,13,2,12,9,4,16,18,46,48]),([w23,w0,w1,w36,w5,w40],[4,7,8,17,19,22,0,48,49,46]),([w42,w25,w0,w2,w5,w64],[5,12,11,2,4,7,9,0,47,46,48]),([w18,w6,w1,w2,w5,w40],[1,4,7,11,5,13,8,28,15,0,47,46,48]),([w0,w1,w80,w2,w5,w56],[4,5,7,8,9,11,13,47,49]),([w18,w0,w1,w2,w5,w77],[1,5,11,38,12,28,48,47])]
noncomputable def s6_G5x12:=[([w81,w0,w1,w36,w5,w40],[4,7,8,17,19,22,5,9,6,15,10,27,0,47]),([w0,w1,w82,w2,w5,w40],[1,4,7,8,9,6,17,19,5,22,27,47,46]),([w23,w25,w12,w0,w5,w40],[7,2,4,31,5,11,19,17,46,47]),([w0,w83,w1,w2,w5,w40],[1,4,5,7,8,9,11,10,13,2,47]),([w84,w0,w1,w2,w5],[1,2,9,21,13,12,47,49]),([w85,w0,w1,w2,w5,w56],[4,5,11,12,14,7,9,17,47]),([w86,w0,w1,w2,w5,w56],[1,4,11,13,17,10,28,5,8,49])]
noncomputable def s6_G5x13:=[([w57,w0,w1,w2,w5,w24],[11,10,1,2,4,30,47,46]),([w87,w0,w1,w2,w5],[2,4,9,11,13,12,22,47,49]),([w15,w0,w58,w2,w5,w40],[1,4,5,7,8,11,15,16,47,49,46]),([w57,w0,w1,w2,w5,w19],[10,11,1,2,4,22,47,46]),([w76,w0,w1,w2,w88],[3,9,17,22,4,12,13,47,46]),([w42,w43,w0,w1,w2,w5],[2,5,7,8,9,11,3,0,47,49,48])]
noncomputable def s6_G5x14:=[([w89,w0,w1,w2,w5,w40],[5,7,8,9,11,4,3,6,2,13,47,46]),([w23,w0,w1,w58,w5,w40],[4,7,8,5,11,1,21,12,46,49,47,48]),([w0,w1,w90,w2,w5,w40],[3,7,8,9,5,11,32,4,2,13,47]),([w12,w27,w0,w1,w5,w40],[3,4,7,11,5,31,9,32,8,47,56,48]),([w91,w0,w1,w2,w5,w40],[2,1,5,7,8,9,11,32,4]),([w92,w0,w1,w2,w5,w40],[1,7,9,11,8,5,32,3,13,12,15,0,46,49])]
noncomputable def s6_G5x15:=[([w23,w57,w0,w1,w5,w40],[7,8,1,2,4,19,22,0,48,49,46]),([w93,w0,w1,w2,w5,w40],[5,7,8,9,10,11,21,13,2]),([w0,w1,w41,w2,w5,w40],[4,5,7,8,9,11,32,13,1]),([w0,w41,w2,w5,w40],[1,2,4,5,7,8,11,9,13,32,49,53]),([w94,w42,w0,w1,w2,w5],[5,11,9,7,3,4,12,13,47,48]),([w0,w1,w95,w2,w5,w40],[3,7,9,11,20,19,5,32,1,12,46,48])]
noncomputable def s6_G5x16:=[([w96,w25,w0,w2,w5,w40],[7,8,2,4,11,1,19,17,12,0,46,47]),([w0,w1,w58,w2,w5,w19],[4,5,7,8,11,6,1,47,46]),([w97,w0,w1,w2,w5,w19],[4,5,10,11,7,2,47,46]),([w98,w0,w1,w2,w5,w40],[3,4,7,11,28,20,2,22,31,12,1])]
noncomputable def s6_G5x17:=[([w0,w1,w36,w5,w99,w40],[4,7,17,8,22,19,21,5,9,6,15,10,26,0,47]),([w15,w0,w1,w2,w3,w40],[5,7,8,9,21,13,11,2,6,47]),([w0,w100,w1,w2,w5,w40],[4,7,8,11,17,19,28,5,13,49,47]),([w0,w1,w2,w5,w56,w101],[4,5,11,13,9,7,1,12,47])]
noncomputable def s6_G5x18:=[([w42,w79,w0,w2,w5],[5,2,3,13,9,12,4,16,46,47,48]),([w42,w25,w0,w2,w5],[5,8,11,9,2,4,21,22,12,47,46,48]),([w6,w0,w1,w2,w5,w24],[1,10,11,2,30,47,46]),([w46,w0,w1,w2,w3,w40],[1,7,2,8,4,11,10,22,9,34,0,48,49]),([w6,w0,w1,w2,w5,w47],[1,7,10,11,2,8,22,21,9,49,47]),([w73,w0,w1,w2,w5,w19],[1,2,7,8,11,21,23,28,10,12,14,0,47,48]),([w0,w1,w2,w5,w19,w38],[1,2,4,5,21,12,10,7,8,11,36,0])]
noncomputable def s6_G5x19:=[([w23,w6,w0,w1,w5,w19],[1,22,4,5,11,7,8,21,0,47,46]),([w6,w43,w1,w2,w5,w40],[2,4,7,11,8,22,14,28,47,49]),([w102,w42,w0,w1,w2,w5],[2,3,11,22,13,4,8,5,46])]
noncomputable def s6_G5x20:=[([w27,w6,w0,w1,w5,w40],[1,5,7,11,22,8,9,4,10,21,0,49,48]),([w6,w0,w1,w2,w5,w103],[1,7,10,11,2,8,22,4,5,12,33,3,47]),([w50,w0,w1,w2,w3,w40],[1,2,5,7,8,9,11,13,32,47]),([w59,w0,w1,w2,w5,w40],[1,2,5,7,8,9,11,32,4]),([w104,w0,w1,w2,w5,w40],[1,7,2,8,4,5,9,21,3,12,0,47,49]),([w42,w105,w0,w1,w2,w5],[2,9,11,12,22,13,21,7,3,47]),([w106,w0,w1,w2,w5,w40],[1,7,8,9,5,11,32,38,4])]
noncomputable def s6_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s6_G5x0) (BL s6_G5x1)) (BN (BL s6_G5x2) (BL s6_G5x3))) (BL s6_G5x4)) (BN (BN (BL s6_G5x5) (BL s6_G5x6)) (BL s6_G5x7))) (BN (BN (BN (BL s6_G5x8) (BL s6_G5x9)) (BN (BN (BL s6_G5x10) (BL s6_G5x11)) (BL s6_G5x12))) (BN (BN (BN (BL s6_G5x13) (BL s6_G5x14)) (BN (BL s6_G5x15) (BL s6_G5x16))) (BN (BL s6_G5x17) (BN (BN (BL s6_G5x18) (BL s6_G5x19)) (BL s6_G5x20))))))
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x1 : K true s6_T s6_t 4 s6_D4 s6_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x2 : K true s6_T s6_t 4 s6_D4 s6_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x3 : K true s6_T s6_t 4 s6_D4 s6_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x4 : K true s6_T s6_t 4 s6_D4 s6_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x5 : K true s6_T s6_t 4 s6_D4 s6_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x6 : K true s6_T s6_t 4 s6_D4 s6_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x7 : K true s6_T s6_t 4 s6_D4 s6_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x8 : K true s6_T s6_t 4 s6_D4 s6_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x9 : K true s6_T s6_t 4 s6_D4 s6_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x10 : K true s6_T s6_t 4 s6_D4 s6_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x11 : K true s6_T s6_t 4 s6_D4 s6_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x12 : K true s6_T s6_t 4 s6_D4 s6_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x13 : K true s6_T s6_t 4 s6_D4 s6_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x14 : K true s6_T s6_t 4 s6_D4 s6_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x15 : K true s6_T s6_t 4 s6_D4 s6_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x16 : K true s6_T s6_t 4 s6_D4 s6_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x17 : K true s6_T s6_t 4 s6_D4 s6_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x18 : K true s6_T s6_t 4 s6_D4 s6_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x19 : K true s6_T s6_t 4 s6_D4 s6_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x20 : K true s6_T s6_t 4 s6_D4 s6_G5x20 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LN (LN (LN (LN (LN (LL s6_B s6_W s6_I4 s6_C5x0) (LL s6_B s6_W s6_I4 s6_C5x1)) (LN (LL s6_B s6_W s6_I4 s6_C5x2) (LL s6_B s6_W s6_I4 s6_C5x3))) (LL s6_B s6_W s6_I4 s6_C5x4)) (LN (LN (LL s6_B s6_W s6_I4 s6_C5x5) (LL s6_B s6_W s6_I4 s6_C5x6)) (LL s6_B s6_W s6_I4 s6_C5x7))) (LN (LN (LN (LL s6_B s6_W s6_I4 s6_C5x8) (LL s6_B s6_W s6_I4 s6_C5x9)) (LN (LN (LL s6_B s6_W s6_I4 s6_C5x10) (LL s6_B s6_W s6_I4 s6_C5x11)) (LL s6_B s6_W s6_I4 s6_C5x12))) (LN (LN (LN (LL s6_B s6_W s6_I4 s6_C5x13) (LL s6_B s6_W s6_I4 s6_C5x14)) (LN (LL s6_B s6_W s6_I4 s6_C5x15) (LL s6_B s6_W s6_I4 s6_C5x16))) (LN (LL s6_B s6_W s6_I4 s6_C5x17) (LN (LN (LL s6_B s6_W s6_I4 s6_C5x18) (LL s6_B s6_W s6_I4 s6_C5x19)) (LL s6_B s6_W s6_I4 s6_C5x20))))))
noncomputable def s6_G6x0:=[([w107,w0,w1,w2,w5,w40],[5,7,8,17,19,9,47,15,49]),([w108,w0,w1,w2,w5,w40],[7,9,8,1,2,4,11,12,3,17,47,49,0]),([w0,w1,w2,w5,w19],[1,2,4,5,7,8,10,11,21,0,54,47,46]),([w51,w0,w1,w2,w5,w40],[1,7,9,8,17,11,4,12,3,47,49,0]),([w0,w1,w109,w2,w5,w40],[3,4,5,7,11,20,12,28,2,22,47,0,48,56]),([w0,w1,w80,w2,w5,w40],[4,5,7,8,11,9,13,28,17,19,47,0,49]),([w43,w0,w1,w2,w5,w40],[2,1,5,7,8,11,9,3,28,47,0,49]),([w18,w0,w1,w2,w5,w40],[1,5,7,11,38,12,8,13,28,0,47,48,46])]
noncomputable def s6_G6x1:=[([w0,w1,w2,w110,w40],[1,2,3,4,5,7,8,9,46,47]),([w0,w1,w17,w13,w2,w5,w40],[7,4,17,20,22,5,6,23,25,1,9,19,0,46,48,49]),([w25,w0,w1,w13,w2,w5,w40],[7,8,1,19,5,11,12,23,25,2,9,0,46,48,49]),([w51,w0,w1,w80,w2,w5,w40],[5,7,8,9,4,11,13,12,19,47,0,49]),([w111,w0,w2,w5,w40],[1,2,3,7,8,10,32,21,47,40,48]),([w112,w0,w1,w2,w5,w40],[1,2,5,7,8,32,12,28,13,23,49,0,48,46])]
noncomputable def s6_G6x2:=[([w0,w1,w36,w5,w40],[4,5,7,8,6,17,9,10,22,19,47,15,0]),([w6,w0,w1,w2,w5,w3,w40],[1,7,2,8,5,21,10,22,11,9,0,49,45,47,48,51]),([w0,w1,w2,w5,w113,w40],[1,4,7,9,2,21,12,17,47,49,0]),([w0,w114,w2,w5,w40],[1,2,3,4,7,8,10,11,47,48]),([w115,w0,w1,w5,w40],[1,2,3,4,7,8,10,11,47,48]),([w116,w0,w1,w5,w40],[2,4,5,7,8,9,47,46,48]),([w23,w59,w0,w1,w2,w5,w40],[1,2,7,8,3,9,11,5,27,28,0,49,48,47])]
noncomputable def s6_G6x3:=[([w117,w0,w1,w5,w40],[1,2,3,4,5,7,8,9,46,47]),([w0,w1,w2,w5,w118],[1,2,3,4,5,7,8,9,46,47]),([w0,w1,w2,w5,w88,w40],[2,3,4,7,9,17,12,47,49,0]),([w23,w0,w1,w39,w2,w5,w40],[3,7,8,4,9,11,13,5,46,0,49,48])]
noncomputable def s6_G6x4:=[([w6,w0,w1,w58,w2,w5,w40],[7,10,8,11,4,5,6,1,0,47,46]),([w57,w6,w0,w1,w2,w5,w40],[7,10,11,1,2,8,22,0,47,46]),([w0,w1,w65,w2,w5,w40],[2,4,7,8,11,12,32,46,5,0,49,47]),([w0,w1,w2,w16,w5,w40],[4,3,5,7,8,11,12,32,22,1,46,0,49,47])]
noncomputable def s6_G6x5:=[([w0,w1,w2,w5,w110,w40],[1,2,3,4,5,7,8,9,46,47]),([w119,w0,w1,w2,w40],[1,5,7,8,11,47,15,46,48]),([w79,w0,w2,w5,w64,w40],[5,7,3,2,8,12,13,9,46,4,16,17,0,47,48]),([w25,w0,w2,w5,w64,w40],[5,7,8,1,11,12,2,4,19,9,0,47,46,48]),([w0,w1,w2,w5,w120,w40],[2,3,4,7,9,8,11,12,1,47,49,0]),([w121,w0,w1,w2,w40],[2,1,3,4,7,8,6,47,48,45]),([w43,w0,w1,w2,w5,w64,w40],[5,7,8,9,2,11,3,12,1,0,47,49,48])]
noncomputable def s6_G6x6:=[([w73,w6,w0,w1,w2,w5,w40],[1,7,2,8,11,21,22,28,0,10,9,49,47,48,52]),([w0,w1,w66,w2,w5,w40],[1,4,7,8,11,13,28,17,12,32,5,0,49,58,47,48]),([w0,w1,w2,w88,w40],[2,3,4,7,9,10,17,12,22,47,0,46])]
noncomputable def s6_G6x7:=[([w25,w12,w0,w2,w5,w40],[7,11,8,1,5,2,4,19,17,31,46,0,47]),([w0,w1,w2,w5,w3,w40],[1,2,5,7,8,21,9,13,10,11,0,49,51,47,45]),([w12,w50,w0,w1,w2,w5,w40],[7,8,2,5,3,11,21,28,17,31,1,4,0,47,46,48])]
noncomputable def s6_G6x8:=[([w0,w1,w36,w2,w5,w40],[4,7,8,6,17,10,22,19,47,0,46,48,49]),([w6,w50,w0,w1,w2,w5,w40],[1,7,8,22,5,11,28,0,47,49,45,48]),([w27,w0,w1,w2,w5,w40],[1,2,3,4,7,8,11,9,32,0,48,56,47,49]),([w51,w0,w1,w2,w5,w56],[1,5,12,17,7,11,4,13,9,40,49,47,0,48,57]),([w0,w1,w2,w5,w56],[1,4,5,7,8,11,9,13,17,28,12,0,40,47,49,48,57]),([w115,w0,w1,w2,w5,w40],[1,2,3,4,7,8,10,11,47,48]),([w42,w0,w1,w2,w5,w64],[3,5,4,7,12,11,2,9,13,42,0,49,47,48,59]),([w23,w0,w71,w1,w2,w5,w40],[1,7,2,8,3,9,11,20,10,12,27,0,49,48,46,56])]
noncomputable def s6_G6x9:=[([w57,w0,w1,w2,w5,w40],[7,11,10,8,1,2,4,5,19,22,0,47,46,48,49]),([w0,w1,w58,w2,w5,w40],[4,5,7,8,11,22,6,21,46,1,0,47,48,49]),([w51,w12,w0,w1,w2,w5,w40],[7,4,11,13,28,8,5,17,31,3,0,47,49,46]),([w96,w0,w1,w2,w5,w40],[3,4,7,8,2,5,11,9,32,1,12,0,46,49,47]),([w23,w12,w0,w1,w5,w40],[3,4,7,31,2,9,5,11,17,32,8,0,46,47,48,45]),([w0,w1,w39,w2,w5,w40],[3,7,8,9,11,5,4,32,1,13,0,46,49,47])]
noncomputable def s6_G6x10:=[([w23,w0,w1,w17,w2,w5,w40],[7,20,4,17,19,9,6,22,1,5,0,46,49,47,48]),([w23,w25,w0,w1,w2,w5,w40],[7,8,1,4,19,9,11,2,5,0,46,49,47,48]),([w28,w6,w0,w1,w2,w5,w40],[1,7,2,8,4,5,21,10,22,11,12,33,0,48,49,45,47]),([w6,w0,w1,w2,w5,w64,w40],[7,2,11,4,5,8,22,0,1,46,47,49,48]),([w15,w6,w0,w1,w2,w5,w40],[7,8,1,11,4,5,0,2,47,46,48]),([w0,w1,w122,w2,w5,w40],[1,4,7,10,11,2,8,47,49])]
noncomputable def s6_G6x11:=[([w46,w6,w0,w1,w2,w5,w40],[1,7,22,8,11,5,4,2,10,21,12,28,33,0,49,48,47]),([w73,w0,w1,w2,w5,w40],[1,7,2,8,4,5,11,9,13,32,10,3,12,0,49,52,47]),([w6,w0,w1,w2,w5,w19],[1,10,11,2,7,8,4,5,21,22,0,47,54,46]),([w51,w6,w0,w1,w2,w5,w40],[1,7,5,8,22,11,17,21,28,0,47,49,48,45]),([w23,w6,w0,w1,w5,w40],[1,7,22,8,9,4,5,11,21,32,0,46,55,47,48]),([w42,w0,w1,w2,w5],[2,3,5,7,8,11,4,9,12,13,0,42,47,49,48,46,59]),([w0,w14,w1,w2,w5,w40],[1,4,3,7,8,11,38,9,32,0,46,48,47]),([w59,w0,w1,w2,w5,w40],[1,2,7,8,9,11,5,32,3,19,0,56,61,49,46,48])]
noncomputable def s6_D6 : BTree StP := (BN (BN (BN (BN (BN (BL s6_G6x0) (BL s6_G6x1)) (BL s6_G6x2)) (BL s6_G6x3)) (BN (BN (BL s6_G6x4) (BL s6_G6x5)) (BL s6_G6x6))) (BN (BN (BL s6_G6x7) (BL s6_G6x8)) (BN (BL s6_G6x9) (BN (BL s6_G6x10) (BL s6_G6x11)))))
set_option maxHeartbeats 0 in theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x1 : K true s6_T s6_t 5 s6_D5 s6_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x2 : K true s6_T s6_t 5 s6_D5 s6_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x3 : K true s6_T s6_t 5 s6_D5 s6_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x4 : K true s6_T s6_t 5 s6_D5 s6_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x5 : K true s6_T s6_t 5 s6_D5 s6_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x6 : K true s6_T s6_t 5 s6_D5 s6_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x7 : K true s6_T s6_t 5 s6_D5 s6_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x8 : K true s6_T s6_t 5 s6_D5 s6_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x9 : K true s6_T s6_t 5 s6_D5 s6_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x10 : K true s6_T s6_t 5 s6_D5 s6_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x11 : K true s6_T s6_t 5 s6_D5 s6_G6x11 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LN (LN (LN (LN (LN (LL s6_B s6_W s6_I5 s6_C6x0) (LL s6_B s6_W s6_I5 s6_C6x1)) (LL s6_B s6_W s6_I5 s6_C6x2)) (LL s6_B s6_W s6_I5 s6_C6x3)) (LN (LN (LL s6_B s6_W s6_I5 s6_C6x4) (LL s6_B s6_W s6_I5 s6_C6x5)) (LL s6_B s6_W s6_I5 s6_C6x6))) (LN (LN (LL s6_B s6_W s6_I5 s6_C6x7) (LL s6_B s6_W s6_I5 s6_C6x8)) (LN (LL s6_B s6_W s6_I5 s6_C6x9) (LN (LL s6_B s6_W s6_I5 s6_C6x10) (LL s6_B s6_W s6_I5 s6_C6x11)))))
noncomputable def s6_G7x0:=[([w50,w0,w1,w2,w5,w40],[1,2,5,7,8,9,3,11,21,48,0,4,39,47,56]),([w51,w0,w1,w2,w5,w40],[1,5,7,8,12,11,17,4,13,28,0,9,40,47,49,57,48,45])]
noncomputable def s6_G7x1:=[([w79,w0,w1,w2,w5,w40],[5,7,11,8,9,1,3,13,46,0,2,4,15,47,44,45,48]),([w0,w1,w17,w2,w5,w40],[5,7,6,8,9,4,17,19,22,20,47,0,1,15,46,45,48]),([w25,w0,w1,w2,w5,w40],[5,7,8,11,9,1,4,19,47,0,2,29,46,48]),([w123,w0,w1,w2,w5,w40],[5,7,8,11,9,2,3,17,13,46,1,4,29,0,47,48]),([w0,w124,w1,w2,w5,w40],[4,5,7,8,9,25,46,2,11,42,47,0,48,45]),([w125,w0,w1,w2,w5,w40],[4,5,7,8,9,19,2,46,43,47,48,59]),([w0,w1,w13,w2,w5,w40],[1,4,7,8,13,11,5,22,12,32,25,48,9,0,45,46,47])]
noncomputable def s6_G7x2:=[([w126,w0,w1,w2,w5,w40],[1,7,2,8,3,10,32,21,20,47,4,11,40,0,48,45]),([w15,w0,w1,w2,w5,w40],[4,5,7,8,9,13,11,1,38,48,43,0,47,46,59])]
noncomputable def s6_G7x3:=[([w7,w0,w1,w2,w5,w40],[1,2,7,8,28,4,9,21,12,47,5,45,0,48]),([w0,w1,w2,w5,w8,w40],[1,2,5,7,8,9,4,10,32,47,11,39,0,49,48,45]),([w0,w127,w1,w2,w5,w40],[3,7,8,4,2,9,17,12,19,47,5,0,45,48]),([w0,w1,w2,w5,w64,w40],[3,4,5,7,8,12,11,2,9,0,42,47,49,48,59,46])]
noncomputable def s6_G7x4:=[([w6,w0,w1,w2,w5,w40],[1,7,10,11,2,8,4,5,0,21,22,47,45,50,46,48]),([w12,w0,w1,w2,w5,w40],[3,4,7,11,8,2,5,17,31,46,0,47,45,48]),([w23,w0,w1,w2,w5,w40],[1,2,3,4,7,8,9,11,32,0,46,48,60,49,45,47])]
noncomputable def s6_D7 : BTree StP := (BN (BN (BN (BN (BN (BL s6_G7x0) (BL s6_G7x1)) (BL s6_G7x2)) (BL [])) (BL s6_G7x3)) (BL s6_G7x4))
set_option maxHeartbeats 0 in theorem s6_C7x0 : K true s6_T s6_t 6 s6_D6 s6_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C7x1 : K true s6_T s6_t 6 s6_D6 s6_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C7x2 : K true s6_T s6_t 6 s6_D6 s6_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C7x3 : K true s6_T s6_t 6 s6_D6 s6_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C7x4 : K true s6_T s6_t 6 s6_D6 s6_G7x4 = true := rfl
theorem s6_I7 : LevelNT true s6_T 7 s6_D7 := (LN (LN (LN (LN (LN (LL s6_B s6_W s6_I6 s6_C7x0) (LL s6_B s6_W s6_I6 s6_C7x1)) (LL s6_B s6_W s6_I6 s6_C7x2)) levelEmpty) (LL s6_B s6_W s6_I6 s6_C7x3)) (LL s6_B s6_W s6_I6 s6_C7x4))
noncomputable def s6_G8x0:=[([w0,w1,w2,w5,w40],[1,2,3,4,5,7,8,10,11,9,0,44,45])]
noncomputable def s6_D8 : BTree StP := (BL s6_G8x0)
set_option maxHeartbeats 0 in theorem s6_C8x0 : K true s6_T s6_t 7 s6_D7 s6_G8x0 = true := rfl
theorem s6_I8 : LevelNT true s6_T 8 s6_D8 := (LL s6_B s6_W s6_I7 s6_C8x0)
theorem s6_L : LowN true s6_R s6_T 9 := lowSearchT s6_B s6_I8 48 (rfl)
def s7_T : Nat := 0xaeecaeecaeecaeecaeecaeecaeecaeec
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,10,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,4))) (RL (9,1))) (RN (RL (5,1)) (RL (3,1)))) (RN (RN (RN (RL (10,14)) (RL (10,8))) (RL (15,14))) (RN (RL (6,14)) (RL (9,8))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w1,w2,w5],[1,2,3,4,5,7,6,9,8,10])]
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xaeecfeecaeecfeecaeecfeecaeecfeec
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,12,28)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x50505050505050505050505050505050,3,[1,3,4]),(0x55005500550055005500550055005500,3,[1,2,4]),(0x3333000033330000333300003333,4,[0,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s8_B s1_B s1_L rfl,mkSlice (w:=8) s8_B s1_B s1_L rfl,mkSlice (w:=0) s8_B s4_B s4_L rfl,mkSlice (w:=16) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (3,[]))) (RN (RL (0,[])) (RL (1,[]))))
def s8_t : Tabs := (4,10,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (22,20))) (RN (RL (21,17)) (RL (3,1)))) (RN (RN (RN (RL (31,30)) (RL (9,1))) (RL (22,30))) (RN (RL (25,17)) (RL (9,8))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w0,w2,w16,w5,w40],[3,5,6,10,7,2,8,9])]
noncomputable def s8_D4 : BTree StP := (BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w0,w1,w13,w2,w5,w40],[1,5,2,3,4,7,9,10,6,0,14,11,13])]
noncomputable def s8_D5 : BTree StP := (BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w0,w1,w2,w5,w40],[1,3,4,5,7,6,8,11,14,0,13,12])]
noncomputable def s8_D6 : BTree StP := (BL s8_G6x0)
set_option maxHeartbeats 0 in theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xacacacacacacacacacacacacacacacac
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,5,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (2,6))) (RN (RL (7,6)) (RL (5,1)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w0,w1,w2],[1,2,3,4,5])]
noncomputable def s9_D2 : BTree StP := (BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
theorem s9_L : LowN true s9_R s9_T 3 := lowSearchT s9_B s9_I2 63 (rfl)
def s10_T : Nat := 0xaacaeac0aacaeac0aacaeac0aacaeac0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,3,[1,4,2]),(0xf0f00000f0f00000f0f00000f0f00000,3,[0,1,3]),(0xff000000ff000000ff000000ff0000,3,[1,0,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s10_B s7_B s7_L rfl,mkSlice (w:=1) s10_B s9_B s9_L rfl,mkSlice (w:=20) s10_B s9_B s9_L rfl,mkSlice (w:=16) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s10_t : Tabs := (4,14,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (6,4)) (RL (23,21))) (RN (RL (14,30)) (RL (13,5)))) (RN (RN (RL (22,30)) (RL (14,12))) (RL (31,30)))) (RN (RN (RN (RL (9,8)) (RL (17,16))) (RN (RL (17,1)) (RL (29,21)))) (RN (RN (RL (9,1)) (RL (14,10))) (RL (17,21))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w128,w0,w127,w5],[3,4,5,6,11,9]),([w59,w127,w5,w40],[5,6,8,7,11,16]),([w0,w127,w5,w129],[5,6,11,7,10,1])]
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w128,w0,w1,w2,w5],[2,3,4,5,6,11,12,9,0,17]),([w6,w0,w127,w5,w40],[3,13,5,11,9,2,0,17]),([w23,w0,w127,w5,w40],[5,11,7,6,8,10,3,0,16]),([w59,w1,w2,w5,w40],[2,5,6,11,12,7,0,16]),([w0,w1,w2,w5,w129],[2,5,6,11,12,7,0,18])]
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w6,w0,w1,w2,w5,w40],[3,5,11,4,6,9,12,13,2,8,0,17]),([w130,w0,w1,w2,w5,w40],[3,8,12,11,9,4,14,2,6,17]),([w0,w127,w2,w5,w40],[3,4,5,6,7,10,8,11,0,17,16,15]),([w23,w0,w1,w2,w5,w40],[2,5,11,12,1,3,0,16,18])]
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
noncomputable def s10_G6x0:=[([w0,w1,w2,w5,w40],[2,3,4,5,6,8,12,11,0,18,15,17,16])]
noncomputable def s10_D6 : BTree StP := (BL s10_G6x0)
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0x38a038a038a038a038a038a038a038a
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[3,2,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=1) s11_B s9_B s9_L rfl,mkSlice (w:=0) s11_B s1_B s1_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s11_t : Tabs := (2,8,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (8,10)) (RL (8,0))) (RN (RL (1,0)) (RL (7,6)))) (RN (RN (RL (7,5)) (RL (7,15))) (RN (RL (8,12)) (RL (1,5))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w51,w1,w2,w5],[1,2,4,8,6]),([w0,w1,w131,w5],[3,5,6,7,1])]
noncomputable def s11_D3 : BTree StP := (BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w0,w1,w2,w5],[1,2,3,4,5,6,7,8,0,9,10])]
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0xe80aa000e80aa000e80aa000e80aa
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,2,18)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x88888888888888888888888888888888,3,[4,3,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc,3,[0,4,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSliceN (w:=3) s12_B s9_B s9_L rfl,mkSlice (w:=2) s12_B s1_B s1_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s12_t : Tabs := (3,18,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (18,16)) (RL (15,27))) (RL (5,21))) (RN (RL (18,26)) (RL (15,31)))) (RN (RN (RL (1,0)) (RL (17,16))) (RN (RL (18,2)) (RL (17,25))))) (RN (RN (RN (RN (RL (15,13)) (RL (1,21))) (RL (15,14))) (RN (RL (5,13)) (RL (1,9)))) (RN (RN (RL (18,22)) (RL (17,21))) (RN (RL (15,11)) (RL (5,4)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w0,w132,w2,w5,w40],[1,2,4,5,6,7,13,19]),([w0,w133,w2,w5,w40],[1,2,4,8,5,7,13,19]),([w134,w0,w2,w5,w40],[1,2,4,8,5,6,7,19]),([w0,w1,w135,w5,w40],[1,2,4,8,10,11,13,7])]
noncomputable def s12_G4x1:=[([w0,w1,w2,w136,w5],[1,2,4,8,5,6,7,13]),([w0,w137,w2,w5,w40],[1,2,7,13,8,10,11,20]),([w138,w0,w2,w5,w40],[1,2,5,6,7,8,10,11,17]),([w0,w139,w2,w5,w40],[1,2,4,5,6,10,11,13,17]),([w0,w140,w2,w5,w40],[1,2,4,8,10,11,13,20])]
noncomputable def s12_G4x2:=[([w0,w1,w2,w5,w141],[1,2,5,6,7,13,11,10]),([w142,w1,w2,w5,w40],[1,2,4,8,5,6,10,11]),([w0,w1,w2,w143,w40],[1,2,5,6,7,13,10,11]),([w144,w0,w1,w5,w40],[1,2,4,8,6,5,10,11])]
noncomputable def s12_D4 : BTree StP := (BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BL s12_G4x2))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LL s12_B s12_W s12_I3 s12_C4x2))
noncomputable def s12_G5x0:=[([w51,w0,w1,w2,w5,w40],[1,4,7,2,8,13,9,12,5,11,0,19]),([w145,w0,w1,w2,w5,w40],[1,2,5,6,10,11,4,7,8,13,18]),([w146,w0,w1,w2,w5,w40],[1,2,5,6,10,11,4,7,8,13,18])]
noncomputable def s12_G5x1:=[([w23,w0,w1,w2,w5,w40],[1,7,10,2,11,13,9,16,6,8,0,20]),([w0,w1,w147,w2,w5,w40],[1,5,10,2,6,11,4,7,8,13,17,0,19,20]),([w148,w0,w1,w2,w5,w40],[1,2,4,8,10,11,5,13,20])]
noncomputable def s12_G5x2:=[([w6,w0,w1,w2,w5,w40],[1,2,5,6,7,13,4,10,19]),([w149,w0,w1,w2,w5,w40],[1,5,7,2,6,13,14,4,11,0,19]),([w130,w0,w1,w2,w5,w40],[1,4,5,2,6,8,12,15,7,11,0,19]),([w150,w0,w1,w2,w5,w40],[1,2,4,8,5,6,7,10,19]),([w0,w1,w2,w5,w151,w40],[1,2,7,13,10,11,5,8,20]),([w0,w1,w2,w5,w40,w152],[1,5,10,2,6,11,3,14,4,7,8,13,17,0,19]),([w0,w1,w2,w5,w40,w153],[1,4,10,2,8,11,3,6,13,0,20])]
noncomputable def s12_D5 : BTree StP := (BN (BL s12_G5x0) (BN (BL s12_G5x1) (BL s12_G5x2)))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LN (LL s12_B s12_W s12_I4 s12_C5x1) (LL s12_B s12_W s12_I4 s12_C5x2)))
noncomputable def s12_G6x0:=[([w0,w1,w2,w5,w40],[1,2,4,5,6,7,10,11,8,13,0,21,19,20])]
noncomputable def s12_D6 : BTree StP := (BL s12_G6x0)
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
theorem s12_L : LowN true s12_R s12_T 7 := lowSearchT s12_B s12_I6 48 (rfl)
def s13_T : Nat := 0xaacaffdaaacaffdaaacaffdaaacaffda
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,4,20)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0x44444444444444444444444444444444,3,[2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[4,3,1,0]),(0x30303030303030303030303030303030,3,[4,0,3]),(0x33000000330000003300000033,3,[0,2]),(0xf0f00000f0f00000f0f00000f0f00000,3,[0,1,3]),(0xff000000ff000000ff000000ff0000,3,[1,0,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s3_B s3_L rfl,mkSlice (w:=2) s13_B s1_B s1_L rfl,mkSliceN (w:=4) s13_B s11_B s11_L rfl,mkSliceN (w:=4) s13_B s1_B s1_L rfl,mkSlice (w:=0) s13_B s2_B s2_L rfl,mkSlice (w:=20) s13_B s9_B s9_L rfl,mkSlice (w:=16) s13_B s9_B s9_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,2),(1,4,1)]))) (RN (RL (0,[(0,0,2)])) (RL (2,[(1,2,1)])))) (RN (RN (RL (2,[])) (RL (2,[(3,3,0)]))) (RL (6,[])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,3)]))) (RL (5,[]))) (RN (RN (RL (1,[])) (RL (3,[]))) (RL (0,[(3,0,2)])))))
def s13_t : Tabs := (13,19,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (22,20)) (RL (4,5))) (RL (22,18))) (RN (RL (8,0)) (RL (27,26)))) (RN (RN (RN (RL (31,30)) (RL (7,2))) (RL (1,5))) (RN (RL (22,30)) (RL (8,2))))) (RN (RN (RN (RN (RL (1,0)) (RL (12,28))) (RL (7,5))) (RN (RL (4,20)) (RL (17,20)))) (RN (RN (RL (4,0)) (RL (13,5))) (RN (RL (10,26)) (RL (17,21)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w0,w154,w113,w40],[1,11,2,3,9,20]),([w96,w71,w8,w40],[6,8,1,3,9,10,4]),([w23,w0,w154,w155],[5,10,12,9,6,8,20]),([w0,w2,w5,w156],[5,12,8,10,13,3]),([w12,w71,w5,w155],[1,5,12,6,8,4,20]),([w96,w71,w5,w155],[6,8,9,13,12,4]),([w157,w96,w23,w0],[3,17,20])]
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w12,w0,w5,w113,w40],[1,2,6,3,11,7,5,8,0,20,25]),([w0,w2,w5,w154,w155],[1,12,6,13,8,3,5,10,0,20]),([w12,w0,w71,w5,w40],[1,5,6,12,8,10,3,9,17,0,31]),([w96,w0,w71,w5,w40],[6,8,17,5,1,3,9,10,12,4,7,0]),([w23,w78,w0,w5,w40],[1,3,17,6,8,5,9,12,31]),([w96,w158,w0,w5,w40],[6,8,3,1,10,2,17,12,7]),([w96,w23,w0,w154,w40],[3,6,17,8,2,0,20])]
noncomputable def s13_G4x1:=[([w23,w0,w1,w113,w40],[1,2,5,7,11,3,10,25]),([w158,w12,w0,w5,w40],[1,6,8,2,10,3,5,7,12,17]),([w7,w0,w5,w154,w40],[6,1,10,12,8,2,13,7,3,0,20]),([w23,w71,w1,w8,w40],[1,6,8,5,17,3,9,10,11,0,20]),([w23,w12,w0,w5,w155],[1,5,6,8,13,10,12,0,20,23]),([w23,w59,w1,w5,w155],[1,5,6,8,13,9,11,15,2,4,7,20]),([w96,w23,w0,w5,w155],[6,8,13,1,9,10,7,0,20])]
noncomputable def s13_G4x2:=[([w23,w0,w1,w8,w155],[9,1,11,6,8,10,20]),([w23,w0,w154,w40],[1,3,6,12,10,17,8,0,20,31,23]),([w23,w0,w95,w5,w40],[1,3,17,6,8,5,9,11,15,7])]
noncomputable def s13_G4x3:=[([w23,w0,w1,w3,w40],[2,6,8,12,3,1,10,23]),([w23,w12,w0,w8,w40],[1,6,9,12,10,8,3,20]),([w23,w59,w1,w8,w40],[1,6,8,9,3,10,11,5,2,4,7,20]),([w96,w23,w0,w8,w40],[6,8,3,5,1,9,10,7,0,20]),([w71,w1,w2,w5,w155],[1,5,6,8,13,11,12,15,0,20,25]),([w23,w71,w1,w5,w155],[1,6,8,5,13,9,11,15,12,0,20])]
noncomputable def s13_D4 : BTree StP := (BN (BN (BL s13_G4x0) (BL s13_G4x1)) (BN (BL s13_G4x2) (BL s13_G4x3)))
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x1 : K true s13_T s13_t 3 s13_D3 s13_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x2 : K true s13_T s13_t 3 s13_D3 s13_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x3 : K true s13_T s13_t 3 s13_D3 s13_G4x3 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LL s13_B s13_W s13_I3 s13_C4x0) (LL s13_B s13_W s13_I3 s13_C4x1)) (LN (LL s13_B s13_W s13_I3 s13_C4x2) (LL s13_B s13_W s13_I3 s13_C4x3)))
noncomputable def s13_G5x0:=[([w0,w1,w2,w5,w19],[1,2,5,6,4,12,10,23,26,25]),([w23,w7,w0,w1,w5,w40],[1,6,8,2,5,11,10,13,15,0,23,22,20])]
noncomputable def s13_G5x1:=[([w0,w1,w2,w5,w113,w40],[1,2,3,6,11,8,7,5,0,20,23,25,28]),([w7,w0,w2,w5,w64,w40],[6,8,1,7,2,15,10,11,13,5,3,23]),([w23,w0,w1,w8,w40],[1,6,9,11,10,8,3,5,0,20,22]),([w159,w0,w2,w5,w40],[5,9,11,12,20,25]),([w23,w0,w1,w2,w5,w155],[1,6,8,13,5,15,0,20,25,23]),([w23,w0,w71,w1,w5,w40],[1,6,8,5,17,11,3,9,10,15,12,14,0,20,22]),([w0,w160,w1,w2,w5,w40],[1,5,9,11,10,12,7,17,25,20])]
noncomputable def s13_G5x2:=[([w12,w7,w0,w5,w40],[1,6,7,12,10,8,2,13,0,23,20,25]),([w12,w0,w2,w5,w155],[5,12,1,6,8,13,10,0,25,23,20]),([w96,w23,w0,w2,w5,w40],[2,6,8,17,3,20,31,32])]
noncomputable def s13_G5x3:=[([w158,w0,w1,w2,w5,w40],[1,6,8,2,3,5,10,11,7,12,4,15,17,0]),([w0,w2,w8,w64,w40],[6,9,11,8,3,7,15,13,20,23]),([w0,w1,w66,w2,w5,w40],[1,3,2,5,7,6,8,10,11,23]),([w12,w161,w0,w2,w5],[5,12,8,2,1,10,7,20,23,30,29]),([w0,w71,w1,w2,w5,w40],[1,5,6,11,8,12,17,2,10,15,14,0,20,23]),([w158,w23,w0,w1,w5,w40],[1,6,8,3,2,10,11,5,9,17,15,12,19,0])]
noncomputable def s13_G5x4:=[([w0,w1,w2,w5,w3,w40],[2,3,6,8,4,12,11,0,23,20]),([w7,w161,w0,w1,w2,w5],[1,5,7,10,6,8,11,12,23,25]),([w96,w0,w2,w5,w40],[2,6,8,3,5,7,1,10,12,20,23])]
noncomputable def s13_G5x5:=[([w12,w0,w2,w5,w8,w40],[6,8,1,9,3,10,12,13,0,20,23,22]),([w23,w0,w1,w2,w8,w40],[1,6,8,3,5,12,10,13,0,20,22,23]),([w0,w1,w2,w5,w56],[3,5,6,11,7,8,4,13,20,23]),([w159,w0,w2,w5,w155],[5,12,11,4,1,10,26,23,25,20]),([w23,w0,w1,w5,w155],[1,5,9,6,8,13,11,10,15,0,20,26,25]),([w0,w2,w5,w154,w40],[2,3,6,1,12,8,10,0,20,23,31])]
noncomputable def s13_G5x6:=[([w7,w0,w1,w2,w5,w155],[1,5,7,6,8,10,11,12,2,23,25]),([w23,w12,w0,w5,w40],[1,3,17,6,8,5,9,10,0,20,31]),([w96,w23,w0,w5,w40],[3,17,6,8,1,5,9,10,0,20,32])]
noncomputable def s13_G5x7:=[([w23,w6,w0,w1,w5,w40],[1,6,2,5,9,10,8,13,11,4,14,15,0,20,22,26]),([w0,w1,w2,w5,w8,w155],[9,6,8,11,12,3,0,20,23]),([w0,w1,w122,w2,w5,w40],[1,3,2,6,12,5,10,18,9,4,11,15]),([w0,w2,w5,w64,w155],[9,6,8,13,7,4,15,3,5,20,23]),([w0,w1,w5,w151,w155],[1,7,9,8,11,12,10,4,5,20,25]),([w73,w23,w0,w1,w5,w40],[1,6,3,8,2,9,10,5,11,17,15,4,7,14,0,20,26]),([w23,w59,w0,w1,w5,w40],[1,6,5,8,17,9,3,10,11,15,4,7,19,0,20,22,26])]
noncomputable def s13_D5 : BTree StP := (BN (BN (BN (BN (BL s13_G5x0) (BL s13_G5x1)) (BL s13_G5x2)) (BL s13_G5x3)) (BN (BN (BL s13_G5x4) (BL s13_G5x5)) (BN (BL s13_G5x6) (BL s13_G5x7))))
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x1 : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x2 : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x3 : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x4 : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x5 : K true s13_T s13_t 4 s13_D4 s13_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x6 : K true s13_T s13_t 4 s13_D4 s13_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x7 : K true s13_T s13_t 4 s13_D4 s13_G5x7 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x0) (LL s13_B s13_W s13_I4 s13_C5x1)) (LL s13_B s13_W s13_I4 s13_C5x2)) (LL s13_B s13_W s13_I4 s13_C5x3)) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x4) (LL s13_B s13_W s13_I4 s13_C5x5)) (LN (LL s13_B s13_W s13_I4 s13_C5x6) (LL s13_B s13_W s13_I4 s13_C5x7))))
noncomputable def s13_G6x0:=[([w7,w0,w1,w2,w5,w40],[1,5,6,7,8,2,10,11,13,12,16,0,22,20,23,25,27]),([w0,w1,w2,w5,w8,w40],[1,6,9,8,11,3,12,10,13,0,20,23,22]),([w51,w0,w1,w2,w5,w40],[1,6,11,3,5,10,7,8,13,12,20,0,23,22]),([w0,w1,w2,w5,w40,w155],[1,5,9,7,11,10,12,4,20,6,25,0]),([w0,w2,w5,w64,w40],[2,3,8,9,11,7,1,15,10,20,5,0,32,23]),([w0,w1,w5,w151,w40],[1,3,6,7,9,11,12,10,20,5,0,22]),([w23,w0,w1,w5,w40],[1,3,17,6,8,5,9,11,10,0,20,15,22]),([w145,w0,w1,w2,w5,w40],[1,5,17,7,10,9,12,16,6,20,25,0,23])]
noncomputable def s13_G6x1:=[([w6,w0,w1,w2,w5,w40],[1,5,6,12,10,9,2,8,13,4,11,0,23,22,20,25,24]),([w0,w1,w2,w5,w155],[1,5,9,12,6,8,13,11,7,10,4,0,20,25,29,23,26]),([w150,w0,w1,w2,w5,w40],[1,5,9,11,10,12,7,20,25,29]),([w161,w0,w1,w2,w5],[1,5,9,11,7,2,8,10,12,20,0,30,29,23]),([w12,w0,w2,w5,w40],[2,5,6,8,12,3,1,9,10,0,20,25,23,22,31]),([w23,w0,w1,w2,w5,w40],[1,2,6,8,3,5,10,17,0,15,20,22,23])]
noncomputable def s13_D6 : BTree StP := (BN (BL s13_G6x0) (BL s13_G6x1))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LL s13_B s13_W s13_I5 s13_C6x1))
noncomputable def s13_G7x0:=[([w0,w1,w2,w5,w40],[1,2,3,5,6,9,7,8,11,10,0,12,20,21,22])]
noncomputable def s13_D7 : BTree StP := (BL s13_G7x0)
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LL s13_B s13_W s13_I6 s13_C7x0)
theorem s13_L : LowN true s13_R s13_T 8 := lowSearchT s13_B s13_I7 48 (rfl)
def stop_T : Nat := 0xffafffb033b0b0b0ffafffb033b0b0b0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,16,24),(4,8,24),(5,8,40)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[5,3,4,2,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[5,2,3,4,1]),(0x11111111111111111111111111111111,7,[3,2,4,5]),(0xcccccccccccccccccccccccccccccccc,7,[5,0,2,3,4]),(0x88888888888888888888888888888888,5,[5,2,3,4]),(0x1010101010101010101010101010101,4,[3,4,5]),(0x2020202020202020202020202020202,4,[3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,4,3,0,5]),(0xffff0000ffff0000ffff0000ffff0000,8,[5,0,2,3,1]),(0xf0f00000f0f00000f0f00000f0f00000,5,[1,3,0,5]),(0x50500000505000005050000050500000,3,[1,5,3]),(0xc0c00000c0c00000c0c00000c0c00000,3,[5,0,3]),(0x110000001100000011000000110000,3,[2,5]),(0xcc000000cc000000cc000000cc0000,3,[0,5,2]),(0xaa00aa0000000000aa00aa00,3,[2,4,1]),(0xaaaa000000000000aaaa0000,3,[2,3,1]),(0x110011000000000011001100000000,3,[2,4]),(0xcc00cc0000000000cc00cc00000000,3,[0,4,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=1) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=2) stop_B s10_B s10_L rfl,mkSlice (w:=3) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSliceN (w:=4) stop_B s12_B s12_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSliceN (w:=20) stop_B s11_B s11_L rfl,mkSliceN (w:=20) stop_B s1_B s1_L rfl,mkSlice (w:=22) stop_B s9_B s9_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=18) stop_B s9_B s9_L rfl,mkSlice (w:=9) stop_B s1_B s1_L rfl,mkSlice (w:=17) stop_B s1_B s1_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=34) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RL (2,[(3,1,3),(0,2,3)]))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(0,2,0),(1,3,5)]))) (RL (0,[(2,3,1),(0,2,0),(1,4,6)])))) (RN (RN (RN (RL (16,[])) (RL (8,[(1,3,0),(1,4,0)]))) (RL (0,[(2,3,1),(3,5,2),(0,6,0)]))) (RN (RL (8,[(3,1,2),(1,4,0)])) (RL (0,[(0,3,0),(3,5,2)]))))) (RN (RN (RN (RN (RL (8,[(3,1,2),(1,5,4)])) (RL (0,[(3,1,2),(0,5,0),(1,6,1)]))) (RL (8,[(3,4,0)]))) (RN (RL (7,[(0,2,4),(2,0,5)])) (RL (0,[(0,3,2),(1,1,0),(0,2,6)])))) (RN (RN (RN (RL (7,[(3,0,2),(3,5,1)])) (RL (0,[(0,2,0),(1,4,5)]))) (RL (8,[(2,2,3),(1,5,0)]))) (RN (RL (7,[(2,0,2)])) (RL (0,[(0,3,0),(0,2,0)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (8,[(2,2,3),(2,5,1)]))) (RL (8,[(1,4,0)]))) (RN (RN (RL (8,[(3,1,2),(1,3,0)])) (RL (0,[(0,2,0),(3,1,5)]))) (RL (8,[(0,2,0),(1,5,3)])))) (RN (RN (RN (RL (2,[(3,1,3)])) (RL (0,[(1,1,0),(0,2,5),(1,3,6)]))) (RL (8,[(2,2,3),(0,5,0)]))) (RN (RL (6,[])) (RL (0,[(0,3,0),(3,5,2),(0,2,0)]))))) (RN (RN (RN (RN (RL (8,[(3,1,2),(1,5,3)])) (RL (0,[(0,1,0),(2,3,5)]))) (RL (0,[(1,3,1),(0,5,2)]))) (RN (RL (8,[(3,1,2),(1,3,0),(2,2,6)])) (RL (0,[(0,3,0)])))) (RN (RN (RN (RL (8,[(3,1,2),(2,2,3)])) (RL (0,[(0,2,0),(1,4,5),(3,1,5)]))) (RL (0,[(2,3,1),(3,5,0),(0,2,0)]))) (RN (RL (7,[(2,0,4)])) (RL (0,[(2,3,0),(3,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,1,2),(1,3,5),(3,4,6)]))) (RL (8,[(0,2,0)]))) (RN (RN (RL (9,[(1,2,1)])) (RL (2,[(0,2,3),(3,1,4),(1,5,0)]))) (RL (8,[(2,2,3),(1,3,0)])))) (RN (RN (RN (RL (2,[(3,1,2),(3,4,3)])) (RL (0,[(1,1,0),(0,2,5)]))) (RL (0,[(2,3,1),(3,5,2),(0,6,0),(1,4,7)]))) (RN (RL (2,[(0,2,3),(1,1,4)])) (RL (0,[(0,3,0),(3,5,2),(3,1,2)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,1,0)]))) (RL (0,[(1,3,1)]))) (RN (RL (7,[(1,2,4)])) (RL (0,[(0,3,2),(3,1,0)])))) (RN (RN (RN (RL (7,[(3,0,1)])) (RL (0,[(0,2,0),(1,4,5),(2,3,5)]))) (RL (0,[(2,3,1),(3,5,0),(1,4,6)]))) (RN (RL (17,[])) (RL (0,[(1,3,0)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,2),(0,5,0)]))) (RL (3,[(2,2,3)]))) (RN (RN (RL (0,[(0,1,0),(1,3,5)])) (RL (0,[(2,2,0)]))) (RL (0,[(0,3,2),(1,1,0)])))) (RN (RN (RN (RL (7,[(1,0,2)])) (RL (0,[(3,1,0)]))) (RL (0,[(2,3,1),(3,5,2),(0,2,0),(1,4,7)]))) (RN (RL (3,[])) (RL (0,[(0,3,0),(3,1,2)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (0,[(0,1,0),(3,5,2)]))) (RL (0,[(2,3,1)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(0,3,0),(1,5,1),(0,6,2)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(0,2,0),(0,3,5)]))) (RL (0,[(2,3,1),(0,2,0)]))) (RN (RL (2,[(3,1,3),(3,4,2)])) (RL (0,[(3,3,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (8,[(1,1,3)]))) (RL (3,[(2,2,3),(3,5,4)]))) (RN (RN (RL (0,[(0,1,2),(1,3,5)])) (RL (0,[(0,2,0),(2,3,5)]))) (RL (0,[(2,3,1),(0,2,0),(1,1,6)])))) (RN (RN (RN (RL (2,[(3,1,2)])) (RL (8,[(1,3,0),(2,2,5)]))) (RL (8,[(2,2,3),(3,5,0)]))) (RN (RL (9,[(2,0,3)])) (RL (0,[(0,3,0),(3,5,2),(1,6,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,1,2),(3,1,0)]))) (RL (0,[(0,3,1)]))) (RN (RL (7,[(0,2,4),(3,5,1)])) (RL (8,[(3,3,0)])))) (RN (RN (RN (RL (7,[(3,0,2),(1,5,4)])) (RL (0,[(0,2,0),(1,4,5),(0,3,5)]))) (RL (0,[(2,3,1),(3,5,0)]))) (RN (RL (13,[])) (RL (0,[(0,3,0),(0,2,0),(1,4,6)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,1,2)]))) (RL (8,[(1,4,0),(3,1,5)]))) (RN (RN (RL (7,[(0,2,4)])) (RL (0,[(0,2,0),(3,1,5),(1,6,4)]))) (RL (8,[(1,3,0)])))) (RN (RN (RN (RL (8,[(3,1,2),(3,4,2)])) (RL (0,[(2,1,0)]))) (RL (0,[(2,3,1),(3,5,2),(0,2,0)]))) (RN (RL (3,[(0,0,4)])) (RL (0,[(0,3,0),(3,5,2),(0,2,0),(1,4,7)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,0),(1,5,2)]))) (RL (8,[(2,2,3)]))) (RN (RL (7,[(1,2,4),(0,1,5)])) (RL (0,[(0,3,0),(1,5,1)])))) (RN (RN (RN (RL (7,[(2,2,4)])) (RL (8,[(2,4,0)]))) (RL (0,[(2,3,1),(3,5,0),(0,2,0),(1,4,7)]))) (RN (RL (7,[(0,0,4)])) (RL (8,[(2,2,0),(1,4,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[(3,1,2)])) (RL (0,[(0,1,2),(2,3,5)]))) (RL (8,[(2,2,0)]))) (RN (RN (RL (1,[(0,2,3),(1,1,5)])) (RL (0,[(0,2,0),(1,1,5)]))) (RL (0,[(0,3,2)])))) (RN (RN (RN (RL (2,[(3,1,2),(0,2,3)])) (RL (0,[(1,1,0),(0,2,5),(0,3,6)]))) (RL (0,[(2,3,1),(3,5,2),(3,6,0)]))) (RN (RL (8,[(3,1,2),(2,2,0)])) (RL (3,[(0,2,0),(3,5,4)]))))) (RN (RN (RN (RN (RL (2,[(1,1,0)])) (RL (0,[(0,1,0),(1,4,5)]))) (RL (8,[(1,2,3)]))) (RN (RL (0,[(1,1,0),(0,2,5),(2,3,6)])) (RL (0,[(3,3,2)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(0,2,0),(1,4,5),(1,1,5)]))) (RL (0,[(2,3,1),(3,5,0),(3,6,2)]))) (RN (RL (7,[(2,0,2),(3,5,1)])) (RL (0,[(2,3,0)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,1,2),(0,5,0),(1,6,4)]))) (RL (3,[(2,2,3),(3,5,0)]))) (RN (RL (7,[(0,2,4),(1,3,5)])) (RL (8,[(1,3,0),(0,2,5)])))) (RN (RN (RN (RL (7,[(3,0,2)])) (RL (0,[(0,2,0)]))) (RL (8,[(2,2,3),(1,4,0)]))) (RN (RL (8,[(3,4,2)])) (RL (3,[(0,2,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,0),(3,0,3)])) (RL (0,[(1,1,0)]))) (RL (0,[(2,3,1),(3,5,2)]))) (RN (RL (2,[(0,2,3),(3,1,4)])) (RL (0,[(0,3,0),(1,5,1),(3,6,2)])))) (RN (RN (RN (RL (7,[(2,4,2)])) (RL (0,[(0,2,0),(0,3,5),(1,4,6)]))) (RL (0,[(2,3,1),(0,2,0),(1,5,6)]))) (RN (RL (7,[(0,0,4),(3,5,1)])) (RL (0,[(3,3,0),(1,5,1),(0,6,2)])))))))))
def stop_t : Tabs := (167,94,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (25,17))) (RL (60,52))) (RN (RN (RL (36,32)) (RL (36,0))) (RL (15,10)))) (RN (RN (RN (RL (15,14)) (RL (12,6))) (RL (50,26))) (RN (RN (RL (58,26)) (RL (53,33))) (RL (5,16))))) (RN (RN (RN (RN (RL (24,8)) (RL (4,2))) (RL (39,6))) (RN (RN (RL (40,8)) (RL (42,8))) (RL (62,54)))) (RN (RN (RN (RL (23,31)) (RL (50,34))) (RL (7,22))) (RN (RN (RL (48,16)) (RL (53,17))) (RL (56,16)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (41,9))) (RL (46,6))) (RN (RN (RL (36,52)) (RL (28,8))) (RL (12,14)))) (RN (RN (RN (RL (23,19)) (RL (20,16))) (RL (42,26))) (RN (RN (RL (50,54)) (RL (15,27))) (RL (37,0))))) (RN (RN (RN (RN (RL (43,11)) (RL (24,26))) (RL (50,18))) (RN (RN (RL (28,30)) (RL (43,33))) (RL (4,22)))) (RN (RN (RN (RL (12,8)) (RL (37,33))) (RL (7,38))) (RN (RL (7,6)) (RL (15,11))))))) (RN (RN (RN (RN (RN (RN (RL (53,52)) (RL (25,9))) (RL (23,22))) (RN (RN (RL (13,8)) (RL (23,3))) (RL (39,34)))) (RN (RN (RN (RL (46,38)) (RL (13,9))) (RL (7,31))) (RN (RN (RL (28,31)) (RL (4,16))) (RL (5,32))))) (RN (RN (RN (RN (RL (20,52)) (RL (49,17))) (RL (46,14))) (RN (RN (RL (55,54)) (RL (4,8))) (RL (21,16)))) (RN (RN (RN (RL (36,38)) (RL (4,32))) (RL (42,34))) (RN (RN (RL (28,52)) (RL (46,52))) (RL (4,52)))))) (RN (RN (RN (RN (RN (RL (24,16)) (RL (41,33))) (RL (15,6))) (RN (RN (RL (37,32)) (RL (4,38))) (RL (7,0)))) (RN (RN (RN (RL (51,35)) (RL (48,52))) (RL (20,22))) (RN (RN (RL (48,32)) (RL (59,31))) (RL (44,52))))) (RN (RN (RN (RN (RL (25,27)) (RL (7,1))) (RL (39,38))) (RN (RN (RL (40,32)) (RL (12,0))) (RL (13,0)))) (RN (RN (RN (RL (15,31)) (RL (63,31))) (RL (62,30))) (RN (RL (40,0)) (RL (29,31)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w162,w2,w163,w164,w165],[6,7,33,12,111])]
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w166,w167,w7,w1,w5,w168],[8,1,2,9,24,48,21,33,18,6,30,111]),([w167,w169,w7,w1,w168,w170],[8,14,31,2,4,12,16,30,111,109]),([w171,w172,w173,w5,w40,w170],[7,6,8,12,68,19,10,60,111]),([w174,w1,w2,w5,w168,w170],[10,12,48,16,2,68,21,27,5,76,30,105,153])]
noncomputable def stop_G5x1:=[([w175,w7,w1,w5,w176,w170],[2,7,8,14,10,31,24,12,5,11,16,41,111]),([w1,w2,w163,w164,w165],[6,7,8,9,12,14,24,111,0,105,104]),([w167,w7,w1,w5,w177,w170],[8,10,11,19,24,48,21,14,9,30,5,12]),([w167,w178,w1,w5,w168,w170],[2,9,8,14,10,48,33,21,11,30,20,140]),([w0,w1,w2,w179,w168,w170],[2,4,8,14,17,19,10,9,63,105]),([w167,w180,w1,w5,w168,w170],[2,9,8,14,67,33,10,48,11,16,30,111]),([w0,w1,w2,w181,w168,w170],[2,8,14,10,11,16,30,9,68,41,3,6,83,111]),([w167,w182,w1,w5,w168,w170],[2,8,48,68,1,31,21,33,30,111,105,140])]
noncomputable def stop_G5x2:=[([w167,w7,w1,w5,w168,w170],[8,14,9,2,10,25,11,12,5,19,24,30,111])]
noncomputable def stop_G5x3:=[([w162,w2,w5,w164,w165,w170],[18,24,33,7,12,19,8,9,6,0,111]),([w167,w7,w1,w163,w5,w168],[8,9,14,48,2,21,12,5,38,6,10,108,105]),([w1,w2,w5,w183,w40,w170],[4,8,9,14,19,17,46,12,108,105]),([w0,w1,w5,w184,w168,w185],[8,9,7,76,1,63,6,16,31,12,111]),([w167,w0,w1,w186,w168,w170],[2,9,14,8,7,10,33,25,16,17,63,30]),([w167,w0,w1,w187,w40,w170],[2,9,8,14,10,11,21,27,17,25,30]),([w167,w0,w1,w187,w168,w170],[2,9,8,14,10,38,27,25,30,140])]
noncomputable def stop_G5x4:=[([w7,w1,w163,w168,w185,w170],[8,2,10,14,16,24,31,11,19,4,7,33,3,111]),([w7,w188,w1,w5,w168,w170],[8,9,2,10,12,48,21,1,16,24,30]),([w167,w189,w1,w5,w168,w170],[2,10,25,31,1,8,33,21,17,68,11,30,140]),([w190,w0,w1,w5,w40,w170],[2,9,10,11,14,23,48,15,21,33,30,6]),([w190,w0,w1,w5,w168,w170],[2,9,10,11,14,23,48,33,21,30,17,140]),([w167,w191,w1,w5,w168,w170],[2,9,8,14,10,38,33,25,30,140])]
noncomputable def stop_G5x5:=[([w162,w2,w163,w164,w40,w170],[12,18,6,24,33,19,8,9,7,0,111]),([w192,w7,w2,w5,w168,w170],[8,14,10,19,48,21,24,12,30,27,16]),([w167,w7,w193,w1,w5,w170],[8,14,10,48,11,19,24,21,5,12,30,2,16]),([w194,w1,w2,w5,w168,w170],[9,10,12,14,8,48,16,24,21,30,111])]
noncomputable def stop_G5x6:=[([w172,w162,w7,w5,w40,w170],[6,7,8,10,19,9,12,111,104]),([w172,w162,w5,w164,w40,w170],[6,7,12,24,19,8,111,104]),([w148,w162,w2,w5,w164,w170],[6,7,8,12,19,24,111,104]),([w169,w162,w2,w164,w40,w170],[12,18,7,24,19,8,25,6,111,104]),([w7,w1,w163,w5,w168,w185],[8,6,9,48,21,14,11,2,16,10,12,3,105,108]),([w166,w7,w1,w5,w168,w185],[8,1,24,48,21,33,2,9,12,30,11,3,111]),([w195,w196,w1,w5,w40,w170],[2,9,4,10,11,20,12,5,1,14])]
noncomputable def stop_G5x7:=[([w7,w1,w5,w176,w185,w170],[7,8,10,14,2,11,16,19,24,12,31,41,3,111]),([w7,w197,w1,w5,w168,w170],[8,14,10,19,16,48,24,21,9,30,111,105]),([w198,w0,w1,w2,w5,w40],[2,8,1,17,9,80,19,43,105,111])]
noncomputable def stop_G5x8:=[([w7,w1,w5,w168,w185,w170],[8,10,25,14,19,24,16,11,48,12,30,3,111]),([w167,w7,w1,w163,w168,w170],[2,8,14,10,31,33,4,12,7,16,24,111,109]),([w169,w7,w1,w168,w185,w170],[8,14,16,19,11,31,2,4,30,3,111]),([w195,w196,w5,w40,w199,w170],[4,11,12,20,5,10,2,14,105]),([w167,w0,w1,w5,w200,w168],[7,8,9,1,76,63,29,66,31,111,140]),([w167,w0,w1,w5,w184,w168],[8,9,7,1,76,63,12,5,31,6,17,111]),([w171,w172,w162,w5,w40,w170],[6,7,8,10,12,19,68,60,111]),([w0,w2,w201,w163,w199,w202],[8,10,14,16,68,4,27,43,105,111])]
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BL stop_G5x5))) (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BL stop_G5x8)))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)) (LL stop_B stop_W stop_I4 stop_C5x5))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LL stop_B stop_W stop_I4 stop_C5x7)) (LL stop_B stop_W stop_I4 stop_C5x8)))
noncomputable def stop_G6x0:=[([w0,w2,w201,w163,w165,w199],[10,16,27,8,12,14,68,4,3,41,43,94,111,105,0]),([w203,w5,w204,w205,w40,w170],[4,10,6,8,14,12,39,19,16,108,111])]
noncomputable def stop_G6x1:=[([w0,w13,w2,w40,w199,w206,w170],[2,8,16,38,3,9,23,31,10,111,105,108]),([w207,w1,w2,w5,w40,w170],[4,10,6,8,14,9,12,16,39,108,109]),([w208,w209,w210,w1,w2,w5,w170],[4,6,7,8,14,12,16,13,9,108]),([w209,w0,w5,w40,w199,w170],[2,7,8,14,16,27,9,3,5,108,105,111]),([w210,w211,w1,w2,w5,w170],[2,4,10,8,14,12,29,9,108,105,136]),([w166,w0,w2,w5,w40,w199,w202],[2,8,14,16,68,33,7,5,39,27,9,4,43,105]),([w212,w0,w5,w40,w199,w170],[7,8,14,9,12,16,38,152,105,108])]
noncomputable def stop_G6x2:=[([w213,w0,w1,w2,w5,w40,w170],[2,7,6,10,16,63,9,33,27,8,5,72,101,100,111]),([w0,w2,w5,w129,w199,w170],[2,4,7,8,14,10,48,9,105,160,182,181,108]),([w210,w189,w1,w2,w5,w170],[4,10,6,8,14,9,12,16,39,108,109]),([w208,w209,w2,w5,w204,w40,w170],[4,6,7,8,14,12,16,13,9,108]),([w210,w0,w1,w214,w2,w5,w170],[2,4,8,14,10,9,16,12,27,105,111]),([w0,w1,w2,w163,w5,w168,w185],[8,9,7,30,48,14,6,27,2,10,11,12,21,41,13,91,0,108,105,152]),([w166,w0,w1,w2,w5,w168,w185],[8,9,1,48,68,33,21,2,27,6,11,12,30,91,0,111,105,152]),([w195,w215,w2,w5,w40,w199,w170],[4,10,16,21,2,8,5,9,26,27,1,122,105])]
noncomputable def stop_G6x3:=[([w210,w216,w1,w2,w5,w170],[6,8,14,9,12,21,108,105,125]),([w0,w1,w2,w217,w5,w168,w170],[2,10,21,5,23,27,9,63,25,1,33,125,108]),([w0,w1,w2,w218,w5,w168,w170],[2,14,21,63,68,27,23,31,33,25,30,3,140]),([w0,w1,w2,w5,w219,w40,w170],[2,4,15,25,9,10,6,5,63,19,12,108,160,100,147]),([w0,w1,w2,w5,w220,w40,w170],[2,4,15,9,16,39,19,63,6,5,38,122,111]),([w221,w0,w1,w2,w5,w168,w170],[2,7,8,10,12,17,9,1,48,33,11,14,63,30,125]),([w222,w0,w1,w2,w5,w223,w170],[7,8,9,1,3,19,29,28,31,78,105,101,195]),([w224,w0,w1,w2,w5,w40,w170],[7,8,14,9,10,15,25,34,17,5,27,109,108]),([w222,w0,w1,w2,w5,w168,w170],[7,8,14,9,10,15,19,25,34,17,89,109]),([w224,w0,w1,w2,w5,w168,w170],[7,8,14,10,3,19,68,38,41,27,89,105,111]),([w195,w0,w1,w2,w5,w168,w170],[2,7,8,14,10,12,16,9,27,41,105,111]),([w195,w0,w1,w2,w201,w206,w170],[2,7,8,14,10,16,12,5,9,27,43,4,105,111,125]),([w225,w2,w5,w165,w40,w199,w170],[4,2,27,8,10,16,21,5,33,26,12,105,122,101])]
noncomputable def stop_G6x4:=[([w7,w5,w204,w205,w40,w170],[4,10,6,8,14,12,9,16,39,108,105]),([w226,w7,w1,w227,w2,w5,w170],[4,10,8,14,12,48,19,29,16,111]),([w0,w1,w228,w2,w5,w168,w40],[9,63,1,27,7,8,25,31,111,105]),([w0,w1,w229,w2,w5,w168,w170],[2,10,16,48,68,21,5,9,15,30,18,153,111,105]),([w195,w230,w0,w1,w5,w40,w170],[2,9,4,10,8,14,16,38,5,125])]
noncomputable def stop_G6x5:=[([w208,w210,w1,w2,w5,w170],[6,7,8,14,12,9,16,108,105]),([w0,w1,w231,w2,w5,w168,w170],[2,7,10,14,9,23,48,63,33,3,12,30,27,91,125]),([w0,w1,w232,w2,w5,w40,w170],[2,8,14,10,11,9,29,17,12,32,27,105,111]),([w0,w1,w233,w2,w5,w168,w170],[2,8,14,10,11,9,12,7,15,48,109,122]),([w0,w1,w232,w2,w5,w168,w170],[2,8,14,11,68,80,33,31,7,12,30,3,27,140]),([w0,w1,w234,w2,w5,w168,w170],[2,11,12,48,68,1,31,21,33,15,23,30,137]),([w0,w1,w235,w2,w5,w168,w170],[2,8,16,48,33,14,7,12,9,3,23,30,105,111])]
noncomputable def stop_G6x6:=[([w7,w1,w2,w236,w40,w170],[4,10,6,7,19,16,18,11,3,104,105]),([w237,w7,w1,w2,w40,w170],[4,10,6,7,19,16,18,11,3,104,105]),([w7,w238,w2,w201,w5,w40,w170],[6,8,14,25,9,11,22,20,38,24,16,3,104,101]),([w7,w1,w239,w2,w5,w40,w170],[6,7,10,16,19,11,9,33,49,111,102]),([w23,w1,w2,w5,w164,w40,w170],[2,6,8,14,9,19,25,12,46,11,104,101,105]),([w172,w1,w2,w5,w164,w40,w170],[6,7,8,9,10,12,14,19,24,60,111]),([w0,w1,w2,w179,w40,w170,w240],[2,8,16,17,10,14,4,13,9,63,19,0,105,108])]
noncomputable def stop_G6x7:=[([w241,w242,w0,w1,w2,w5,w170],[2,4,16,29,63,75,9,33,8,122,108]),([w0,w243,w214,w2,w5,w40,w170],[2,7,8,14,10,16,4,48,5,9,27,105])]
noncomputable def stop_G6x8:=[([w7,w1,w2,w5,w244,w40,w170],[4,6,16,19,39,49,9,13,30,108,102]),([w0,w1,w2,w5,w245,w40,w246],[2,4,15,16,5,38,13,63,9,7,19,6,21,111,105]),([w178,w1,w2,w5,w168,w40,w170],[2,8,14,10,11,9,48,21,15,33,12,30,125,101]),([w0,w1,w5,w223,w247,w40,w170],[2,7,8,10,9,11,14,48,17,33,29,16,101,105]),([w180,w1,w2,w5,w168,w40,w170],[2,8,14,11,9,24,67,33,48,15,16,30,125,101]),([w210,w203,w1,w5,w205,w170],[8,14,12,39,38,9,108,105,125]),([w248,w0,w1,w2,w163,w168],[8,9,11,4,7,27,2,48,14,30,13,41,21,33,108,105]),([w182,w1,w2,w5,w168,w40,w170],[2,8,11,48,68,1,21,33,31,3,30,111,137,147]),([w249,w1,w2,w5,w168,w40,w170],[2,8,14,48,68,21,33,27,18,9,30,16])]
noncomputable def stop_G6x9:=[([w7,w1,w2,w5,w250,w40,w170],[7,8,10,19,1,12,2,9,11,25,14,20,3,58,109,100,105]),([w251,w210,w7,w2,w5,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w7,w1,w2,w5,w168,w177,w170],[8,10,48,21,14,24,11,19,9,30,27,0,105,111,140])]
noncomputable def stop_G6x10:=[([w7,w252,w1,w2,w5,w170],[7,8,14,10,4,12,2,9,16,111,104]),([w12,w7,w1,w2,w5,w168,w170],[7,10,16,19,9,33,49,21,1,30,5,111,105]),([w242,w7,w1,w2,w5,w168,w170],[7,10,12,2,9,18,33,11,16,20,8,108]),([w167,w7,w1,w5,w40,w170,w240],[8,9,5,14,2,10,21,1,31,30,4,29,139,111,138]),([w167,w7,w1,w5,w168,w170,w240],[8,9,14,2,11,10,48,12,1,31,5,16,30,0,111,105,139]),([w253,w7,w1,w2,w5,w168,w170],[10,48,9,11,2,21,12,24,16,8,30,0,111,105,140]),([w1,w2,w5,w179,w254,w40,w170],[4,8,14,16,63,39,6,19,9,12,30,108,105]),([w146,w0,w1,w2,w163,w168,w170],[2,4,8,14,10,16,17,63,68,9,7,33,0,108,105,111]),([w0,w1,w214,w2,w40,w206,w170],[2,7,8,14,10,16,4,48,5,9,27,105,147]),([w1,w2,w255,w40,w206,w170],[7,8,14,16,13,5,111,105,108,147]),([w209,w0,w1,w2,w40,w206,w170],[2,8,14,16,13,5,9,111,105,101]),([w167,w0,w1,w2,w163,w168,w170],[2,8,14,10,30,68,9,4,27,7,11,16,33,41,12,83,0,111,105]),([w256,w0,w1,w2,w163,w168,w170],[2,8,14,10,30,11,16,68,41,9,4,7,33,27,3,6,83,0,111,105]),([w225,w1,w2,w5,w165,w40,w170],[4,9,27,2,10,16,21,5,33,76,15,12,122,147]),([w1,w2,w257,w40,w206,w170],[4,7,8,14,16,10,5,38,108,105,102]),([w212,w0,w1,w2,w40,w206,w170],[4,7,8,14,16,10,5,38,13,108,105])]
noncomputable def stop_G6x11:=[([w7,w1,w2,w5,w258,w40,w170],[4,8,14,33,5,2,18,31,23,111,108,101,100]),([w7,w1,w2,w5,w40,w259,w170],[8,16,38,14,9,5,31,23,108,105,111]),([w7,w1,w2,w5,w223,w40,w170],[8,10,29,1,2,20,31,25,12,3,105,109,101,100]),([w1,w2,w5,w260,w40,w170],[4,10,6,8,14,12,19,29,108,105]),([w261,w0,w2,w5,w168,w170],[2,7,8,14,12,63,33,27,9,87,48,30,153,140,106]),([w0,w2,w5,w40,w262,w170],[2,13,63,27,19,9,33,105,144,148]),([w263,w264,w1,w2,w5,w40,w170],[7,8,14,10,4,12,63,19,29,9,111]),([w172,w0,w265,w5,w40,w170],[6,8,14,11,12,68,15,80,38,153,101,125]),([w1,w2,w5,w266,w267,w40,w170],[6,8,14,11,12,68,80,19,10,38,60,111]),([w268,w0,w2,w5,w168,w170],[2,8,14,11,16,48,68,9,33,27,19,7,30,153,140])]
noncomputable def stop_G6x12:=[([w269,w7,w1,w2,w5,w170],[4,10,8,14,12,38,29,40,16,108,105]),([w251,w2,w5,w270,w40,w170],[4,6,8,14,9,12,16,39,108,30,105]),([w210,w7,w1,w5,w205,w170],[8,14,12,39,38,9,108,105,132]),([w209,w7,w1,w5,w271,w170],[4,8,14,9,12,39,16,6,108,30,105]),([w167,w7,w1,w5,w168,w170],[8,14,9,2,10,48,11,12,33,21,5,38,24,0,30,111,140,105]),([w169,w0,w1,w147,w2,w168,w170],[2,12,14,9,13,23,17,63,7,10,48,33,108]),([w169,w0,w1,w231,w2,w168,w170],[2,14,9,23,11,4,48,68,21,33,3,16,30,27,91]),([w169,w0,w1,w2,w168,w185,w170],[2,8,14,10,48,21,68,9,16,27,4,11,30,19,91,0,111,105,153])]
noncomputable def stop_G6x13:=[([w210,w178,w1,w2,w5,w170],[7,6,8,14,9,12,16,108,105]),([w272,w1,w2,w5,w273,w40,w170],[4,8,14,17,46,2,9,19,25,11,12,0,105,108]),([w209,w0,w5,w274,w40,w170],[2,16,46,9,5,111,109,105]),([w23,w0,w1,w5,w168,w185,w170],[2,7,8,9,14,19,16,63,46,12,10,41,3,27,0,111]),([w275,w146,w0,w1,w2,w40,w170],[2,4,8,10,14,9,17,16,63,19,12,68,108,105,111]),([w210,w180,w1,w2,w5,w170],[2,4,8,14,12,10,9,16,111,109]),([w210,w203,w1,w2,w5,w170],[4,10,8,14,9,12,16,111,105,108]),([w0,w2,w163,w5,w40,w199,w202],[2,8,16,14,7,4,38,5,39,27,9,10,21,43,0,105])]
noncomputable def stop_G6x14:=[([w7,w1,w147,w2,w5,w168,w170],[7,8,10,12,44,48,2,9,33,18,14,3,11,20,30,125]),([w209,w7,w2,w5,w204,w40,w170],[6,7,8,14,12,16,9,108,105]),([w7,w1,w231,w2,w5,w168,w170],[8,24,48,21,33,14,9,2,23,12,30,3,140,138]),([w276,w1,w2,w5,w40,w170],[2,4,8,14,12,10,9,16,111,109]),([w277,w0,w2,w5,w40,w170],[2,4,12,14,9,16,13,111,30,109,152]),([w0,w235,w2,w5,w40,w199,w170],[2,4,8,16,38,14,39,5,33,9,23,94,3,105,141])]
noncomputable def stop_G6x15:=[([w209,w1,w2,w5,w270,w40,w170],[4,6,8,14,9,12,16,39,30,108,105]),([w0,w1,w2,w5,w200,w168],[7,8,9,63,29,1,31,111,105,0,140,108]),([w0,w1,w2,w5,w184,w168],[6,8,9,63,7,1,12,25,31,111,0,105]),([w0,w278,w2,w279,w5,w40,w170],[2,7,6,8,14,16,33,5,27,9,10,105,108])]
noncomputable def stop_G6x16:=[([w7,w1,w2,w5,w40,w280,w170],[4,7,16,8,10,19,11,2,9,33,50,18,21,27,52,105,102]),([w1,w2,w5,w164,w165,w170],[8,9,10,7,12,14,19,33,111,6,0,105]),([w281,w1,w2,w5,w40,w170],[6,7,8,9,12,24,14,19,111,104]),([w209,w210,w7,w1,w2,w5,w170],[4,7,6,8,14,12,16,9,13,108]),([w7,w1,w2,w163,w168,w170],[4,8,14,10,2,11,24,31,16,33,7,111,0,109]),([w195,w7,w2,w5,w40,w199,w170],[4,10,7,8,14,12,16,2,9,11,27,122]),([w0,w1,w2,w5,w282,w40,w170],[2,8,14,21,27,63,9,29,28,105,111]),([w0,w1,w2,w5,w223,w40,w170],[2,7,8,10,63,9,1,33,25,11,29,17,5,27,111]),([w0,w1,w2,w5,w283,w168,w170],[2,7,8,10,12,63,9,1,33,25,17,108,137]),([w0,w1,w2,w5,w223,w168,w170],[2,7,8,14,10,63,9,33,25,3,12,30,27,140]),([w0,w1,w147,w5,w168,w185,w170],[2,7,10,14,9,23,48,33,17,63,16,12,30,11,140]),([w0,w1,w231,w5,w40,w185,w170],[2,10,14,48,9,21,11,15,33,23,30,16,0]),([w0,w1,w2,w187,w168,w40,w170],[2,8,14,10,11,9,48,21,15,30,16,0,111,100]),([w0,w1,w231,w5,w168,w185,w170],[2,10,14,48,9,21,33,23,11,15,12,30,0,140]),([w0,w1,w235,w5,w40,w202,w170],[4,7,8,9,16,14,48,33,5,31,23,60,3,105]),([w284,w0,w1,w214,w2,w40,w170],[2,7,8,14,16,12,9,27,29,105,111])]
noncomputable def stop_G6x17:=[([w285,w286,w7,w2,w5,w40,w170],[8,14,10,13,18,9,11,22,7,16,15,104,101]),([w275,w7,w1,w2,w40,w170],[4,10,8,12,14,2,31,16,111,109]),([w0,w2,w5,w40,w199,w259,w170],[2,8,16,38,5,23,9,108,105,111]),([w167,w146,w0,w1,w5,w168,w170],[2,8,14,10,25,9,27,33,67,17,63,30,11,0,140,147]),([w167,w0,w1,w287,w5,w168,w170],[2,8,14,10,31,7,68,5,11,12,27,19,38,41,89,111]),([w167,w256,w0,w1,w5,w40,w170],[2,8,14,10,21,9,11,25,33,17,27,30,5,0,147]),([w191,w1,w2,w5,w168,w40,w170],[2,8,14,10,11,9,48,21,15,33,30,16,100,147]),([w167,w256,w0,w1,w5,w168,w170],[2,8,14,10,38,9,25,33,27,12,30,0,140])]
noncomputable def stop_G6x18:=[([w7,w2,w5,w204,w271,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w7,w1,w227,w2,w5,w168,w170],[8,14,12,24,48,7,19,10,16,30,111]),([w216,w1,w2,w5,w168,w40,w170],[2,8,21,27,63,1,48,24,33,31,12,30]),([w288,w1,w2,w5,w168,w40,w170],[9,10,15,27,48,21,33,30,111,153])]
noncomputable def stop_G6x19:=[([w1,w2,w5,w270,w40,w170],[2,6,10,4,12,20,9,11,5,38,104,105,101]),([w7,w1,w2,w5,w176,w40,w170],[7,8,14,10,2,11,31,18,24,41,111,105,100,101]),([w7,w1,w2,w5,w289,w40,w170],[6,8,14,24,7,9,11,34,20,3,104,105,111]),([w7,w1,w2,w5,w40,w290,w170],[13,21,1,16,2,9,11,18,7,53,111,105]),([w1,w2,w5,w291,w40,w170],[6,7,8,14,10,12,19,24,111,109]),([w210,w7,w1,w2,w5,w170],[6,7,8,14,10,12,19,24,111,109]),([w1,w2,w5,w270,w271,w170],[4,6,8,14,9,12,16,39,108,30,105]),([w292,w210,w7,w1,w2,w5,w170],[4,6,7,8,10,14,9,23,18,19,108,105]),([w0,w1,w2,w5,w40,w293,w170],[2,10,63,48,19,8,27,31,33,21,68,6,23,153,101]),([w0,w1,w2,w5,w168,w293,w170],[2,10,63,48,8,27,31,33,21,19,68,1,30,23,153]),([w294,w0,w1,w2,w5,w129,w170],[4,6,8,14,15,19,28,7,65,88,11,105,101]),([w295,w0,w2,w5,w40,w170],[2,4,8,14,16,9,5,111,41,152,105]),([w296,w0,w2,w5,w40,w170],[7,8,14,9,12,16,38,152,105,108]),([w1,w2,w5,w257,w40,w202,w170],[2,4,7,6,8,14,10,16,5,9,27,105,108])]
noncomputable def stop_G6x20:=[([w297,w7,w2,w5,w40,w199,w170],[8,16,13,1,2,9,7,5,4,11,33,38,59,111]),([w7,w1,w2,w5,w168,w298,w170],[10,48,21,24,9,11,12,18,2,16,14,30,0,111,105]),([w0,w1,w2,w5,w168,w299,w170],[2,7,8,15,9,27,46,14,19,51,41,105,111]),([w300,w0,w1,w301,w5,w40,w170],[2,9,4,78,1,8,10,15,92,19,13,7,109,100]),([w208,w209,w1,w5,w271,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w210,w0,w2,w5,w199,w170],[2,4,8,14,27,5,10,9,3,16,111,109]),([w0,w1,w227,w5,w168,w185,w170],[2,8,68,21,14,33,31,11,16,27,12,30,15,19,111,140]),([w0,w227,w2,w5,w40,w199,w170],[2,4,8,14,10,16,21,5,38,31,9,11,111]),([w285,w0,w2,w5,w199,w202,w170],[2,4,8,14,10,16,5,9,27,77,43,105])]
noncomputable def stop_G6x21:=[([w7,w1,w2,w201,w154,w40,w170],[6,8,9,11,12,10,7,33,19,23,29,22,15,1,4,105,102,101]),([w7,w1,w2,w5,w165,w40,w302],[4,14,10,2,9,11,16,6,7,49,1,25,30,111,102,101]),([w7,w1,w2,w5,w303,w40,w170],[6,7,10,19,12,24,9,11,33,108,100]),([w222,w0,w1,w304,w2,w5,w170],[2,11,13,24,21,15,5,9,1,44,34,122]),([w0,w1,w2,w5,w184,w305,w40],[2,4,15,7,11,9,5,13,111,166,108]),([w172,w261,w0,w5,w40,w170],[7,8,14,12,63,87,29,153,101,125,106]),([w172,w173,w0,w5,w40,w170],[7,6,8,12,68,11,9,19,111,0,125,152])]
noncomputable def stop_G6x22:=[([w12,w1,w2,w5,w164,w40,w170],[6,7,9,10,19,12,24,33,11,1,108])]
noncomputable def stop_G6x23:=[([w210,w7,w1,w4,w2,w5,w170],[4,10,6,12,7,18,11,9,1,29,8,22,2,26,27,101]),([w7,w306,w1,w2,w5,w168,w170],[7,8,14,10,19,18,9,25,20,40,2,3,109,101]),([w307,w1,w2,w5,w165,w40,w170],[2,4,11,9,1,18,33,16,14,111,122,101]),([w1,w2,w163,w164,w40,w170],[8,9,12,6,10,14,24,19,29,7,111,0,108,104]),([w7,w1,w2,w201,w163,w165],[6,8,10,16,12,14,24,4,111,30,109,0,98]),([w285,w148,w7,w1,w2,w163],[8,6,9,44,5,10,24,14,108,33,25,109,105]),([w7,w193,w1,w2,w5,w168,w170],[8,14,10,48,11,21,19,24,30,2,3,0,105,111,140]),([w0,w1,w2,w308,w5,w40,w170],[2,11,9,13,21,44,17,24,25,14,5,6,8,108,101]),([w171,w172,w1,w5,w247,w40,w170],[6,7,8,12,68,19,10,14,60,0,111])]
noncomputable def stop_G6x24:=[([w7,w1,w5,w168,w40,w185,w170],[8,10,48,21,14,9,2,11,18,33,30,3,16,101]),([w0,w1,w231,w2,w163,w5,w168],[9,14,7,30,48,2,41,23,11,12,3,4,6,10,21,27,91])]
noncomputable def stop_G6x25:=[([w7,w1,w309,w2,w5,w165,w170],[4,8,33,14,19,9,49,22,50,3,111,105,116,102,101]),([w7,w1,w13,w2,w40,w206,w170],[8,16,38,14,4,9,5,31,23,10,108,111,105,100]),([w0,w1,w2,w5,w129,w305,w170],[2,4,38,63,19,66,9,25,60,108,160,147]),([w0,w2,w5,w184,w40,w199],[8,16,46,63,7,14,13,12,109,188,166,111,101]),([w0,w265,w2,w5,w168,w170],[2,8,14,10,11,16,38,9,27,5,30,111,105]),([w173,w5,w310,w247,w40,w170],[6,7,10,12,8,11,14,16,68,111,152,129]),([w0,w243,w2,w5,w168,w170],[2,8,14,10,16,48,27,9,3,5,41,111,105])]
noncomputable def stop_G6x26:=[([w0,w2,w5,w129,w311,w40,w170],[4,7,8,14,9,17,46,25,152,105,177]),([w166,w0,w1,w231,w2,w5,w168],[9,1,2,23,11,12,48,68,21,33,3,6,30,27,91])]
noncomputable def stop_G6x27:=[([w7,w1,w2,w5,w312,w40,w170],[6,7,8,1,9,11,2,49,12,15,105,116,101,100]),([w7,w1,w2,w5,w313,w40,w170],[6,7,10,2,9,11,33,16,49,111,102,101,100]),([w7,w1,w2,w5,w314,w40,w170],[13,7,2,9,11,18,33,16,111,108,102,101,120]),([w7,w1,w2,w5,w315,w40,w170],[39,1,9,11,2,12,21,20,105,111,100,102,101]),([w1,w2,w5,w316,w164,w40,w170],[8,10,12,14,9,7,19,24,29,111,104]),([w0,w1,w147,w2,w5,w314,w170],[2,21,5,24,9,63,16,122,108]),([w0,w317,w2,w5,w318,w40,w170],[2,7,8,27,15,9,29,16,79,111,105])]
noncomputable def stop_G6x28:=[([w162,w2,w201,w5,w164,w40,w170],[6,7,8,12,24,19,25,0,111,104,102]),([w319,w0,w1,w2,w5,w168,w170],[2,8,14,21,63,27,68,31,33,10,25,30,111,108,140]),([w0,w1,w287,w5,w168,w185,w170],[2,8,10,14,7,19,68,16,11,31,38,41,17,111,101]),([w320,w1,w2,w5,w40,w170],[6,8,9,11,12,24,14,38,19,111,104]),([w172,w0,w5,w321,w322,w40,w170],[12,4,5,11,6,15,24,147,111]),([w209,w0,w1,w5,w40,w323,w170],[2,7,6,8,14,5,19,9,27,105,108]),([w167,w169,w0,w1,w2,w168,w170],[2,8,14,9,10,21,68,35,4,27,12,11,16,30,83,0]),([w212,w0,w1,w5,w40,w202,w170],[2,4,7,6,8,14,10,16,5,9,27,105,108])]
noncomputable def stop_G6x29:=[([w210,w12,w7,w1,w2,w5,w170],[4,6,7,16,10,19,9,49,1,108,105]),([w148,w1,w2,w5,w164,w170],[6,7,8,9,11,10,12,19,24,18,44,111,0,107]),([w209,w1,w5,w270,w40,w170],[4,6,8,14,9,12,16,39,108,30,105]),([w251,w7,w5,w205,w40,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w169,w146,w0,w1,w2,w168,w170],[2,8,14,19,4,17,63,31,111,105,108]),([w324,w300,w0,w1,w5,w40,w170],[2,10,14,78,13,23,9,92,15,16,7,109,111]),([w209,w0,w1,w40,w206,w170],[7,8,14,16,13,5,111,105,108,101]),([w169,w256,w0,w1,w2,w168,w170],[2,8,14,10,48,9,11,16,21,4,68,30,27,3,19,83,111,105]),([w212,w0,w1,w40,w206,w170],[4,7,8,14,16,10,5,38,13,108,105])]
noncomputable def stop_G6x30:=[([w7,w1,w2,w5,w325,w170],[6,7,10,12,18,19,24,11,15,105,104]),([w7,w1,w2,w5,w326,w40,w170],[6,8,14,12,9,11,20,48,34,3,47,105,104]),([w172,w7,w1,w5,w164,w40,w170],[6,7,8,10,11,19,12,24,0,111,104]),([w7,w1,w2,w5,w168,w170],[8,14,10,12,25,9,11,2,19,24,48,30,111,0,131]),([w208,w1,w5,w205,w40,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w209,w210,w7,w1,w5,w170],[7,6,8,14,9,12,16,108,105]),([w7,w5,w40,w199,w202,w170],[4,10,7,8,14,2,11,9,20,3,122,105]),([w248,w0,w1,w309,w2,w5,w170],[2,63,16,9,27,7,10,19,68,33,108,152]),([w0,w1,w327,w2,w5,w40,w170],[7,9,10,63,8,14,27,22,53,5,152]),([w0,w1,w309,w2,w5,w168,w170],[2,7,10,63,19,8,14,27,9,53,152]),([w0,w1,w309,w2,w5,w206,w170],[2,7,63,16,8,14,27,19,9,4,31,152,111,101]),([w0,w1,w327,w2,w5,w168,w170],[2,63,48,68,53,21,31,27,19,3,22,30,153,111]),([w0,w1,w328,w2,w5,w40,w170],[2,7,6,16,33,63,9,3,19,53,5,101,100]),([w210,w261,w0,w2,w5,w170],[2,7,6,12,9,5,16,108,105]),([w167,w0,w1,w5,w151,w168,w170],[2,7,8,9,14,10,27,12,5,63,24,30,3,76,0,111,140]),([w0,w1,w2,w5,w129,w168,w170],[7,8,9,19,17,1,25,31,105,108,101]),([w0,w1,w2,w5,w329,w168,w170],[2,7,8,14,46,17,9,19,41,27,89,105,111]),([w195,w330,w0,w5,w40,w199,w170],[2,4,12,38,5,3,10,9,14,27,21,8,16,11,26,105,148])]
noncomputable def stop_G6x31:=[([w7,w1,w5,w168,w185,w170,w240],[8,9,10,48,1,11,2,16,31,19,12,14,30,3,0,111,105,104]),([w331,w0,w1,w2,w5,w40,w170],[2,11,13,24,21,15,1,9,44,34,12,122]),([w0,w1,w2,w332,w5,w40,w333],[2,16,13,24,1,63,9,17,5,14,21,6,108]),([w0,w1,w2,w5,w200,w168,w40],[7,8,9,63,1,29,11,31,111,105,108,137]),([w0,w1,w2,w5,w184,w168,w40],[8,9,63,7,1,6,25,31,111,105,109,101]),([w0,w1,w2,w334,w5,w168,w170],[2,8,14,10,16,17,25,9,63,19,12,30,83,105,108]),([w167,w0,w1,w5,w223,w40,w170],[2,9,7,8,14,10,33,48,11,17,29,5,111]),([w0,w1,w2,w5,w335,w40,w170],[2,4,8,14,10,9,27,16,12,105,111]),([w0,w1,w2,w336,w5,w40,w170],[2,4,7,8,14,10,48,9,27,16,5,105])]
noncomputable def stop_G6x32:=[([w169,w1,w2,w164,w40,w170],[8,9,11,12,14,2,7,24,48,19,18,6,111,0,104]),([w337,w0,w1,w2,w5,w40,w170],[2,4,63,9,46,75,6,7,12,28,5,111,165]),([w172,w0,w1,w5,w329,w40,w170],[2,6,8,14,68,7,11,9,17,25,5,125,111,147]),([w208,w209,w1,w5,w205,w40,w170],[4,8,14,12,39,16,6,13,9,30,108]),([w195,w0,w243,w2,w5,w40,w170],[2,4,8,14,10,9,12,16,38,25,27,105])]
noncomputable def stop_G6x33:=[([w1,w2,w5,w338,w40,w170],[6,8,9,12,24,14,21,19,111,104])]
noncomputable def stop_G6x34:=[([w172,w1,w5,w164,w40,w170],[6,7,8,9,12,24,18,14,2,19,60,111,0,104]),([w209,w7,w1,w2,w5,w271,w170],[4,8,14,12,39,16,6,9,13,30,108]),([w167,w7,w1,w2,w5,w168,w170],[8,14,24,48,9,2,21,33,11,12,30,27,140,111,105]),([w178,w1,w2,w5,w168,w170],[2,8,14,10,11,12,48,9,15,21,33,30,105,0,140,106]),([w0,w1,w231,w2,w334,w5,w170],[8,9,10,25,14,17,16,19,4,67,31,63,83,198]),([w180,w1,w2,w5,w168,w170],[2,8,14,11,16,24,67,9,48,33,5,30,111,0,140]),([w251,w203,w5,w205,w40,w170],[4,6,8,14,12,33,16,39,19,108,111]),([w210,w0,w1,w2,w206,w170],[2,4,8,14,27,5,10,3,9,16,111,109]),([w182,w1,w2,w5,w168,w170],[2,8,11,48,68,5,1,21,33,31,30,111,0,140,105]),([w249,w1,w2,w5,w168,w170],[2,8,14,10,11,16,48,9,76,19,21,33,30,105,140]),([w195,w0,w339,w5,w40,w199,w170],[2,4,10,12,38,3,21,9,16,8,27,14,5,71,105,148]),([w340,w0,w1,w2,w40,w170],[4,7,8,14,16,10,5,38,13,108,105])]
noncomputable def stop_G6x35:=[([w341,w2,w5,w164,w40,w170],[6,12,24,7,8,14,19,111,9,104]),([w0,w1,w2,w163,w165,w168],[2,8,10,11,16,30,9,68,27,14,4,33,41,111,105]),([w0,w188,w1,w2,w5,w168,w170],[2,8,10,12,48,1,16,9,21,68,11,30,76,0]),([w0,w342,w2,w40,w199,w170],[2,4,7,8,14,11,10,15,9,122,105])]
noncomputable def stop_G6x36:=[([w146,w0,w1,w2,w5,w315,w170],[2,16,39,1,8,38,9,12,15,18,83,108,105]),([w0,w1,w2,w5,w343,w40,w344],[2,8,17,1,7,9,80,19,43,12,0,111,105,176]),([w0,w265,w2,w5,w168,w40,w170],[2,8,14,10,11,9,38,15,30,111,105,125,101]),([w0,w5,w205,w40,w199,w170],[2,4,14,8,15,5,27,9,33,16,111,105]),([w0,w243,w2,w5,w168,w40,w170],[2,15,48,27,9,111,105,108]),([w0,w5,w345,w40,w199,w170],[7,8,14,9,12,16,38,152,105,108])]
noncomputable def stop_G6x37:=[([w0,w1,w228,w2,w5,w168],[6,9,63,1,7,27,8,25,31,111,105,101]),([w209,w0,w265,w5,w40,w170],[2,4,12,14,9,16,13,111,30,109,152]),([w0,w346,w2,w5,w165,w199,w170],[2,4,15,16,33,9,14,64,7,12,63,5,46,28,122])]
noncomputable def stop_G6x38:=[([w7,w1,w4,w2,w5,w168,w170],[7,10,12,24,20,11,21,22,16,1,31,8,2,26,27,30,101]),([w148,w307,w1,w2,w5,w40,w170],[2,7,6,11,18,9,1,23,4,16,111,102]),([w7,w13,w2,w5,w40,w199,w170],[8,16,38,9,23,5,10,108,111,105]),([w209,w7,w5,w204,w40,w170],[6,7,8,14,9,12,16,108,105]),([w195,w7,w1,w5,w40,w199,w170],[2,4,10,7,11,12,20,9,5,21,0,105]),([w167,w0,w1,w2,w163,w5,w168],[8,9,14,7,30,48,2,27,12,38,4,6,10,11,21,41,83,0,108,105]),([w256,w0,w1,w2,w163,w5,w168],[8,9,14,7,30,48,41,6,11,2,25,10,12,21,27,3,13,83,108,105])]
noncomputable def stop_G6x39:=[([w286,w7,w2,w201,w5,w40,w170],[6,8,14,7,9,18,22,11,25,10,16,15,104,101]),([w148,w7,w1,w309,w2,w5,w170],[6,1,7,8,19,9,49,22,50,3,111,105,116,102,101]),([w162,w7,w2,w201,w5,w40,w170],[6,8,7,18,9,10,19,12,25,16,0,111,104,102]),([w195,w0,w2,w5,w204,w40,w170],[2,8,14,10,12,16,9,4,27,105,122]),([w195,w0,w2,w5,w347,w40,w170],[2,4,8,14,10,9,12,16,38,21,27,105])]
noncomputable def stop_G6x40:=[([w196,w2,w5,w165,w40,w199,w170],[4,11,2,9,10,20,14,7,16,33,12,0,122,105,142]),([w148,w169,w0,w1,w309,w2,w170],[2,63,19,16,13,27,9,7,10,108,152]),([w0,w1,w2,w186,w40,w170,w333],[2,16,13,24,1,63,9,17,5,14,21,108]),([w0,w1,w2,w348,w5,w40,w170],[2,16,13,24,1,17,11,9,19,14,108,100]),([w209,w261,w0,w5,w40,w170],[2,7,6,12,9,5,16,108,105])]
noncomputable def stop_G6x41:=[([w171,w1,w5,w247,w40,w170],[6,7,8,10,12,14,11,19,24,111,129]),([w167,w7,w1,w5,w168,w40,w170],[8,14,9,2,10,48,33,21,11,30,5,111,137]),([w242,w0,w1,w2,w5,w329,w170],[2,6,11,16,68,7,9,75,19,108,122,105,109]),([w0,w1,w147,w2,w163,w168,w170],[2,12,14,10,9,17,13,23,63,33,68,7,105,111,108]),([w171,w172,w1,w5,w164,w40,w170],[6,7,8,10,12,68,19,14,60,0,111]),([w0,w1,w231,w2,w163,w168,w170],[2,8,10,30,9,11,33,41,4,23,68,12,7,16,27,3,91]),([w0,w2,w349,w40,w199,w206,w170],[2,11,16,38,4,5,14,15,33,31,24,25,10,63,105])]
noncomputable def stop_G6x42:=[([w210,w0,w1,w2,w154,w170],[2,7,16,13,29,12,111,152,105]),([w222,w0,w1,w2,w5,w305,w170],[4,11,39,14,19,17,7,66,13,10,109,142])]
noncomputable def stop_G6x43:=[([w2,w5,w270,w204,w40,w170],[4,10,6,8,14,9,12,16,39,108,105]),([w0,w1,w2,w350,w5,w40,w170],[2,16,13,21,17,9,63,5,25,46,14,105]),([w0,w2,w5,w351,w40,w170],[2,4,7,12,63,16,39,9,15,122,105,106]),([w1,w2,w5,w273,w40,w170,w344],[2,4,14,19,63,9,17,46,1,12,7,105,108]),([w275,w0,w1,w147,w2,w40,w170],[2,10,14,9,13,17,23,63,12,5,4,16,108,105,111]),([w210,w0,w265,w2,w5,w170],[2,4,12,14,10,9,16,111,109,152]),([w210,w0,w243,w2,w5,w170],[2,4,8,14,15,16,10,27,9,5,111,105])]
noncomputable def stop_G6x44:=[([w12,w1,w2,w5,w270,w40,w170],[4,6,9,16,10,39,19,49,1,108,105]),([w7,w1,w5,w168,w185,w170],[8,10,48,21,14,9,2,19,16,11,24,33,0,30,3,140,111,138,105]),([w0,w1,w2,w5,w352,w40,w170],[2,6,63,1,27,8,7,9,19,105,111]),([w353,w0,w1,w2,w40,w206,w170],[8,14,9,11,16,7,5,31,108,105,111]),([w261,w0,w2,w5,w168,w40,w170],[2,7,8,14,63,27,9,33,48,87,12,30]),([w208,w209,w5,w204,w40,w170],[6,7,8,14,12,9,16,108,105]),([w0,w1,w2,w163,w168,w185,w170],[2,8,10,30,14,68,16,27,9,4,7,11,33,41,6,91,0,111,105,153]),([w268,w0,w2,w5,w168,w40,w170],[2,8,14,48,68,27,63,9,21,33,30,16])]
noncomputable def stop_G6x45:=[([w210,w7,w2,w5,w204,w170],[6,7,8,14,12,9,16,108,105]),([w251,w7,w2,w5,w271,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w7,w1,w2,w163,w5,w168],[6,8,14,48,21,9,11,2,12,10,108,0,105]),([w216,w1,w2,w5,w168,w170],[2,8,12,21,27,24,63,1,48,33,19,31,30,111]),([w288,w1,w2,w5,w168,w170],[2,10,11,12,48,21,68,16,27,30,111,0,153,105]),([w195,w0,w1,w187,w40,w170],[2,9,4,8,14,16,38,3,10,5,11,21,105,125])]
noncomputable def stop_G6x46:=[([w208,w1,w2,w5,w271,w170],[4,6,8,14,12,9,16,39,30,108,105]),([w354,w0,w1,w2,w5,w40,w170],[2,7,8,14,63,27,9,29,12,105,111]),([w354,w0,w1,w2,w5,w168,w170],[2,7,8,14,10,63,27,9,33,25,30,140]),([w0,w2,w5,w40,w199,w355],[2,4,6,16,27,8,15,9,33,5,111,105]),([w189,w1,w2,w5,w168,w170],[2,10,12,17,25,1,8,21,68,11,31,30,105,0,140,112,131]),([w356,w0,w2,w5,w40,w199,w170],[2,4,27,9,79,33,111,105]),([w0,w2,w5,w168,w199,w170],[2,7,8,14,10,12,27,9,16,3,41,111,105]),([w195,w210,w0,w1,w2,w5,w170],[2,4,8,14,10,9,16,12,27,109,111]),([w357,w0,w1,w2,w5,w168,w170],[2,8,14,10,11,16,21,17,68,31,30,83,111,198,105]),([w167,w0,w1,w227,w5,w168,w170],[2,8,14,68,31,21,27,10,12,11,5,30,140,111]),([w191,w1,w2,w5,w168,w170],[2,8,14,10,11,16,21,9,19,15,25,33,30,83,140,0,105]),([w0,w1,w214,w2,w5,w168,w170],[2,8,14,10,16,48,12,9,27,41,105,111]),([w0,w2,w187,w40,w199,w170],[2,4,7,8,14,11,10,15,9,122,105]),([w358,w0,w1,w2,w5,w40,w170],[2,4,7,6,8,14,10,16,5,27,9,105,145])]
noncomputable def stop_G6x47:=[([w162,w2,w5,w164,w40,w170],[6,7,12,18,24,33,19,8,9,0,104,111]),([w222,w0,w2,w5,w199,w170],[2,4,8,14,11,5,21,10,17,16,9,25,38,105,212]),([w172,w0,w5,w322,w40,w170],[6,7,8,14,11,12,4,15,5,24,147,111]),([w208,w209,w210,w1,w5,w170],[6,7,8,14,12,9,16,108,105]),([w166,w167,w0,w1,w2,w5,w168],[8,1,9,2,48,68,21,33,27,10,38,6,11,12,30,83,0]),([w166,w256,w0,w1,w2,w5,w168],[8,1,9,48,68,33,21,2,11,6,12,30,27,3,83,111,105])]
noncomputable def stop_G6x48:=[([w7,w1,w2,w5,w176,w170],[7,8,14,10,12,2,11,16,31,24,41,111,0,105]),([w162,w1,w2,w5,w164,w40,w170],[6,7,10,11,12,19,24,111,104,127]),([w210,w1,w2,w5,w270,w170],[4,10,6,8,14,9,12,16,39,108,105]),([w196,w1,w2,w5,w165,w40,w170],[2,4,11,9,10,20,7,16,33,12,0,142,122]),([w1,w2,w5,w329,w359,w40,w170],[6,8,14,11,25,19,9,17,129,105,111,147]),([w167,w360,w0,w1,w5,w168,w170],[2,8,68,14,12,38,10,80,31,27,33,7,30,17,76,0,140]),([w167,w361,w0,w1,w5,w40,w170],[2,8,48,68,1,5,10,31,21,11,30,33,15,140,111,101,147]),([w167,w361,w0,w1,w5,w168,w170],[2,8,48,68,1,12,10,31,21,27,11,30,33,15,0,140,111]),([w362,w0,w2,w5,w40,w170],[2,4,11,12,14,38,9,10,16,21,109,142,105])]
noncomputable def stop_G6x49:=[([w1,w287,w2,w5,w164,w40,w170],[2,8,10,14,9,19,11,7,12,20,3,6,58,109,105]),([w0,w363,w1,w2,w186,w40,w170],[2,16,1,63,9,19,6,7,108,105]),([w364,w0,w1,w2,w5,w40,w170],[2,4,8,14,10,15,38,25,9,63,5,19,108,147]),([w0,w2,w5,w129,w274,w40,w170],[4,6,8,14,15,19,46,88,11,147,105,111]),([w362,w0,w2,w5,w40,w199,w170],[2,4,11,12,38,15,10,9,21,142,105]),([w365,w0,w2,w187,w40,w170],[2,4,7,16,3,9,10,11,5,105,144])]
noncomputable def stop_G6x50:=[([w366,w7,w1,w2,w40,w170],[4,10,8,14,19,25,9,12,43,111,109]),([w169,w7,w1,w2,w168,w170],[4,8,14,31,11,2,16,111,30,0,109]),([w367,w0,w1,w2,w129,w40,w170],[2,4,8,14,17,46,9,19,27,82,105,111]),([w0,w1,w2,w5,w129,w165,w344],[2,8,17,1,19,25,9,7,27,6,105,111,172]),([w0,w1,w2,w186,w168,w170],[2,4,14,8,17,7,10,9,63,16,33,30,105,0,140,193,108]),([w292,w0,w1,w2,w5,w179,w170],[2,4,8,14,12,9,17,16,63,19,5,30,108]),([w195,w0,w1,w2,w201,w163,w165],[2,8,10,16,14,68,12,4,9,27,6,28,41,105,125]),([w0,w2,w201,w5,w199,w202,w170],[2,7,8,14,10,16,5,27,9,43,4,0,105,111]),([w208,w209,w1,w2,w5,w271,w170],[4,6,8,14,12,16,39,13,9,30,108]),([w209,w0,w2,w5,w40,w199,w170],[2,7,8,14,16,5,9,111,105,108]),([w0,w1,w2,w187,w168,w170],[2,8,14,10,11,16,21,9,19,15,25,30,83,105,0,140,111]),([w212,w0,w2,w5,w40,w199,w170],[7,8,14,9,12,16,38,152,105,108]),([w230,w0,w1,w5,w40,w170],[2,9,4,11,16,38,1,10,15,8,5,21,105,125])]
noncomputable def stop_G6x51:=[([w7,w1,w2,w368,w40,w170],[4,10,6,8,14,19,9,12,43,111,109]),([w210,w7,w1,w147,w2,w5,w170],[4,6,7,8,12,14,2,9,13,23,3,11,104]),([w275,w7,w1,w2,w5,w40],[6,8,12,14,21,9,16,39,108,105]),([w166,w7,w1,w2,w5,w168],[6,8,1,24,48,21,33,12,2,9,11,30,0,111]),([w365,w7,w5,w40,w202,w170],[4,10,7,16,2,9,11,20,5,3,105,144]),([w272,w369,w0,w1,w2,w5,w40],[2,4,8,14,17,46,9,19,25,82,11,0,105]),([w0,w2,w5,w40,w370,w199,w170],[2,8,11,5,13,7,9,17,33,27,38,88,111]),([w167,w0,w1,w147,w5,w168,w170],[2,9,7,10,14,23,33,27,48,17,12,63,30,140]),([w167,w0,w1,w231,w5,w168,w170],[2,9,10,14,23,48,33,21,11,30,17,140])]
noncomputable def stop_G6x52:=[([w371,w1,w2,w5,w165,w40,w170],[2,11,9,13,18,33,21,16,7,111,102,104,101]),([w195,w7,w5,w40,w199,w170],[2,4,10,8,14,12,20,21,9,16,5,105,0,122]),([w167,w23,w0,w1,w5,w168,w170],[2,9,7,8,14,12,15,46,27,5,19,10,41,89,0,111]),([w0,w1,w2,w201,w163,w165,w202],[2,8,10,16,14,68,6,4,27,9,12,30,43,60,0,105,111]),([w0,w214,w2,w5,w40,w199,w170],[2,4,8,14,10,9,16,38,25,5,27,105])]
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BN (BL stop_G6x8) (BL stop_G6x9))) (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BL stop_G6x12)))) (BN (BN (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BN (BL stop_G6x15) (BL stop_G6x16))) (BN (BN (BL stop_G6x17) (BL stop_G6x18)) (BN (BL stop_G6x19) (BL stop_G6x20)))) (BN (BN (BL stop_G6x21) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BN (BL stop_G6x26) (BL stop_G6x27)))))) (BN (BN (BN (BN (BL stop_G6x28) (BN (BL stop_G6x29) (BL stop_G6x30))) (BN (BN (BL stop_G6x31) (BL stop_G6x32)) (BN (BL stop_G6x33) (BL stop_G6x34)))) (BN (BN (BL stop_G6x35) (BL stop_G6x36)) (BN (BL stop_G6x37) (BL stop_G6x38)))) (BN (BN (BN (BL stop_G6x39) (BL stop_G6x40)) (BN (BN (BL stop_G6x41) (BL stop_G6x42)) (BN (BL stop_G6x43) (BL stop_G6x44)))) (BN (BN (BN (BL stop_G6x45) (BL stop_G6x46)) (BN (BL stop_G6x47) (BL stop_G6x48))) (BN (BN (BL stop_G6x49) (BL stop_G6x50)) (BN (BL stop_G6x51) (BL stop_G6x52)))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x42 : K true stop_T stop_t 5 stop_D5 stop_G6x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x43 : K true stop_T stop_t 5 stop_D5 stop_G6x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x44 : K true stop_T stop_t 5 stop_D5 stop_G6x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x45 : K true stop_T stop_t 5 stop_D5 stop_G6x45 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x46 : K true stop_T stop_t 5 stop_D5 stop_G6x46 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x47 : K true stop_T stop_t 5 stop_D5 stop_G6x47 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x48 : K true stop_T stop_t 5 stop_D5 stop_G6x48 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x49 : K true stop_T stop_t 5 stop_D5 stop_G6x49 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x50 : K true stop_T stop_t 5 stop_D5 stop_G6x50 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x51 : K true stop_T stop_t 5 stop_D5 stop_G6x51 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x52 : K true stop_T stop_t 5 stop_D5 stop_G6x52 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LL stop_B stop_W stop_I5 stop_C6x12)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14)) (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18)) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LN (LL stop_B stop_W stop_I5 stop_C6x26) (LL stop_B stop_W stop_I5 stop_C6x27)))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LL stop_B stop_W stop_I5 stop_C6x30))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32)) (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x35) (LL stop_B stop_W stop_I5 stop_C6x36)) (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x41) (LL stop_B stop_W stop_I5 stop_C6x42)) (LN (LL stop_B stop_W stop_I5 stop_C6x43) (LL stop_B stop_W stop_I5 stop_C6x44)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x45) (LL stop_B stop_W stop_I5 stop_C6x46)) (LN (LL stop_B stop_W stop_I5 stop_C6x47) (LL stop_B stop_W stop_I5 stop_C6x48))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x49) (LL stop_B stop_W stop_I5 stop_C6x50)) (LN (LL stop_B stop_W stop_I5 stop_C6x51) (LL stop_B stop_W stop_I5 stop_C6x52)))))))
noncomputable def stop_G7x0:=[([w7,w372,w1,w2,w201,w5,w40,w170],[8,14,11,6,9,12,24,20,48,34,2,3,7,47,0,104,105,108,101]),([w0,w1,w2,w217,w5,w40,w170,w240],[2,23,27,9,63,1,21,10,25,33,5,31,4,12,0,125,101,108]),([w0,w1,w2,w5,w200,w165,w40],[2,4,11,14,38,9,16,39,10,3,70,33,105,125,111]),([w0,w1,w2,w5,w184,w165,w40],[2,4,8,63,7,6,16,9,14,46,5,21,13,30,105,0,111,101,109,187,172,166]),([w221,w0,w1,w2,w5,w40,w170,w240],[2,8,12,17,1,11,9,7,10,48,33,31,14,13,63,30,6,0,101,125,108,137]),([w222,w0,w1,w2,w5,w40,w170,w240],[8,9,11,14,15,34,7,10,25,19,1,17,29,5,0,109,108]),([w251,w0,w2,w5,w205,w40,w170],[2,4,8,14,12,39,16,9,111,30,135,0,108,147]),([w195,w0,w1,w2,w5,w40,w170,w240],[2,8,16,14,27,9,12,10,21,1,31,4,29,41,0,105,125,111,101])]
noncomputable def stop_G7x1:=[([w373,w7,w1,w2,w5,w40,w170],[7,10,16,18,19,11,29,24,104,2,12,3,4,105,96,102]),([w374,w7,w1,w2,w5,w40,w170],[8,14,12,6,10,11,16,2,18,31,24,7,9,4,32,111,105]),([w375,w7,w1,w2,w5,w40,w170],[4,10,14,6,7,18,19,11,12,109,25,3,34,104,105]),([w7,w1,w2,w376,w5,w40,w170],[8,12,38,29,14,4,40,16,108,10,36,0,105,101,100,98,102]),([w7,w238,w2,w5,w40,w170],[6,8,14,10,12,9,11,16,22,38,20,24,102,109,0,105,101,104,115]),([w377,w7,w1,w2,w5,w40,w170],[8,14,12,38,29,9,16,108,10,105]),([w0,w1,w2,w5,w378,w40,w170],[2,8,21,27,28,1,63,9,29,31,14,111,105,0,101,97]),([w0,w1,w2,w201,w154,w40,w170],[2,7,63,12,10,33,29,19,48,111,16,4,152,0,102,101]),([w0,w1,w2,w5,w379,w40,w170],[2,6,7,63,12,1,8,9,27,19,111,4,105,0,150]),([w0,w1,w2,w5,w303,w40,w170],[2,6,7,10,63,19,12,33,68,111,152,0,100]),([w0,w287,w2,w5,w204,w40,w170],[2,4,8,14,19,10,9,5,111,6,109]),([w297,w0,w2,w5,w165,w40,w199,w170],[2,13,1,9,27,16,33,79,111,105,122])]
noncomputable def stop_G7x2:=[([w15,w0,w1,w2,w332,w5,w40,w170],[2,15,16,9,25,17,19,14,13,5,46,63,21,0,105,113,108]),([w0,w1,w231,w2,w5,w40,w170,w240],[2,14,12,63,9,23,3,7,10,48,33,1,31,30,4,16,27,29,0,198,125]),([w0,w1,w147,w2,w5,w168,w170,w240],[2,14,12,63,9,23,3,7,10,48,33,1,31,30,0,108,105,137]),([w146,w0,w2,w5,w204,w40,w170],[2,4,39,10,9,17,16,63,19,108,12,122,102,105,111]),([w0,w1,w233,w2,w5,w40,w170,w240],[2,8,11,14,15,9,12,7,10,48,6,16,0,109,157,122,108]),([w210,w1,w2,w5,w255,w170],[2,4,6,7,8,14,11,12,16,13,111,0,108]),([w209,w0,w2,w5,w204,w40,w170],[2,4,6,7,8,14,12,16,13,111,0,108,102]),([w0,w1,w234,w2,w5,w40,w170,w240],[2,11,1,15,31,23,48,68,21,33,12,6,30,13,0,125,111,137,101]),([w0,w1,w231,w2,w5,w168,w170,w240],[2,1,11,31,68,48,23,21,33,15,12,16,30,27,91,0,198])]
noncomputable def stop_G7x3:=[([w148,w7,w1,w4,w2,w5,w40,w170],[6,7,18,11,9,1,22,10,16,24,5,21,8,12,2,26,27,101,102,103]),([w166,w7,w1,w4,w2,w5,w40,w170],[12,18,5,11,6,9,10,22,1,24,29,4,7,8,2,14,26,27,32,101,102]),([w285,w7,w1,w4,w2,w5,w40,w170],[4,10,20,11,7,12,9,1,21,28,34,8,16,22,2,26,27,101,102,103]),([w148,w7,w306,w1,w2,w5,w170],[6,25,8,14,19,10,11,16,9,24,42,105,108,102,98,101,109]),([w380,w7,w372,w2,w5,w40,w170],[12,24,11,14,6,20,9,38,34,104,2,105,101,102,115]),([w381,w0,w1,w2,w5,w40,w170],[2,4,63,19,1,9,10,70,27,8,105,7,122,101,149,150]),([w0,w1,w2,w5,w165,w40,w302],[2,4,63,8,9,27,14,16,7,10,5,33,111,0,122,101,148]),([w382,w0,w1,w2,w5,w40,w170],[2,4,6,7,63,14,8,9,10,27,12,109,157,105,111,101,158]),([w383,w1,w2,w5,w40,w170],[6,16,13,1,7,2,9,8,111,11,147,108]),([w384,w0,w1,w2,w5,w40,w170],[2,11,13,24,21,5,16,9,111,122,102]),([w385,w0,w1,w2,w5,w40,w170],[2,4,12,76,1,9,16,38,8,24,108,105,101,149]),([w386,w1,w2,w5,w40,w170],[4,39,8,10,2,9,14,17,38,27,111,11,147]),([w387,w0,w1,w2,w5,w40,w170],[2,38,9,10,16,5,24,111,152,105,149,108,122]),([w148,w0,w1,w2,w5,w283,w170],[2,7,6,8,9,44,1,108,105,170]),([w241,w0,w1,w2,w5,w40,w170],[2,4,11,14,70,38,10,3,9,19,109,0,105,125,111,149,147]),([w23,w0,w2,w5,w40,w199,w170],[2,7,8,14,12,9,4,16,46,38,105,88,0,165,182,108,122,191]),([w166,w0,w1,w2,w186,w40,w170],[2,8,14,19,9,5,6,29,108,7,13,105]),([w0,w1,w2,w388,w5,w40,w170],[2,8,10,11,29,19,15,1,31,12,9,14,111,4,6,32,105,0,108]),([w389,w0,w1,w2,w5,w40,w170],[2,6,7,8,27,9,14,79,24,44,111,125]),([w148,w0,w1,w2,w390,w40,w170],[2,7,8,27,9,29,14,13,16,79,5,111,105,147]),([w391,w0,w1,w2,w5,w40,w170],[2,7,8,27,9,29,14,16,79,5,111,4,105,147,126,102]),([w392,w0,w1,w2,w5,w40,w170],[2,6,7,11,15,9,16,68,5,46,105,19,125,149,111]),([w360,w0,w1,w2,w5,w168,w170],[2,8,12,68,14,33,38,11,31,80,111,7,30,0,140,196]),([w210,w0,w1,w2,w5,w170],[2,6,7,8,14,10,11,12,16,68,111,0,108]),([w148,w393,w1,w2,w5,w40,w170],[6,7,8,9,44,16,10,5,108,13,19,42,105]),([w148,w0,w394,w2,w5,w40,w170],[2,6,7,9,10,16,5,108,13,19,42,105]),([w148,w0,w1,w2,w5,w168,w170],[7,8,9,11,16,44,27,34,5,38,108,33,105]),([w208,w209,w1,w2,w163,w5,w40,w170],[8,12,14,4,6,16,39,13,9,0,7,30,24,108,101,134]),([w292,w210,w0,w1,w2,w5,w170],[2,4,6,7,8,9,14,10,15,12,5,79,13,23,108,0,136,111,105]),([w395,w210,w0,w1,w2,w5,w170],[2,4,8,14,29,10,9,15,16,19,79,12,108,136,0,111,105]),([w0,w1,w2,w163,w165,w40,w206],[2,8,7,33,16,14,4,30,13,5,9,41,10,105,108,0,111]),([w0,w1,w227,w2,w5,w168,w170],[2,8,14,12,68,21,11,16,31,33,111,30,0,140,198,196]),([w361,w0,w1,w2,w5,w168,w170],[2,8,12,48,68,1,11,21,33,31,111,30,0,140,196]),([w248,w0,w1,w2,w5,w168,w170],[2,8,11,9,14,48,27,10,16,5,111,0,105,196,108,140]),([w0,w2,w5,w165,w40,w199,w202,w170],[2,4,8,14,10,9,27,16,38,5,33,43,48,0,105,220,141,144]),([w195,w0,w2,w5,w40,w199,w170],[2,4,8,14,12,38,10,9,16,27,39,5,21,0,105,111,249,220,148,141])]
noncomputable def stop_G7x4:=[([w12,w7,w1,w2,w201,w5,w40,w170],[6,7,9,10,19,12,24,11,25,16,1,0,108,101,102,116,100]),([w12,w7,w1,w2,w5,w165,w40,w170],[4,2,9,7,16,33,8,11,10,50,19,1,5,18,21,27,52,0,101,116,105,100,102]),([w208,w1,w2,w163,w5,w40,w170],[8,12,14,4,6,9,16,39,108,7,30,24,0,105,101,102,133,134]),([w148,w216,w1,w2,w5,w40,w170],[2,6,7,27,18,9,10,5,24,16,105,12,125,96,102]),([w166,w216,w1,w2,w5,w40,w170],[8,14,9,12,6,10,19,29,108,4,21,32,105]),([w285,w216,w1,w2,w5,w40,w170],[4,10,8,14,34,54,12,21,19,111,5,125,104,99]),([w396,w0,w1,w2,w5,w40,w170],[2,4,8,14,21,27,10,12,9,63,29,34,11,101,105,111]),([w397,w0,w1,w2,w5,w40,w170],[2,6,10,19,9,39,33,5,108,32,153,105,100]),([w398,w0,w1,w2,w5,w40,w170],[2,4,19,38,10,9,12,6,111,109,153,100]),([w360,w399,w1,w2,w5,w40,w170],[2,16,46,11,38,9,12,15,111,109,147,149]),([w360,w400,w1,w2,w5,w40,w170],[2,10,16,11,38,9,12,24,111,109,147,149]),([w148,w400,w1,w2,w5,w40,w170],[9,38,8,14,16,5,111,4,108,105,149]),([w401,w0,w1,w2,w5,w170],[2,4,8,14,11,16,9,15,46,111,101,108]),([w189,w1,w2,w163,w5,w40,w170],[8,9,12,14,4,6,16,39,13,108,10,25,30,0,109,147,100,102,98]),([w210,w146,w0,w1,w2,w5,w170],[2,4,8,14,16,39,10,17,9,63,108,12,136,0,97,105,111]),([w210,w0,w1,w287,w2,w5,w170],[2,4,8,14,19,10,9,7,29,111,6,109,101]),([w1,w402,w2,w5,w40,w170],[7,8,16,14,2,9,15,108,11,111,147]),([w0,w2,w5,w204,w271,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w195,w0,w2,w5,w165,w40,w199,w170],[2,4,8,14,9,10,27,7,16,5,33,12,43,105,122,101])]
noncomputable def stop_G7x5:=[([w1,w2,w5,w113,w40,w170,w403],[8,12,20,16,14,2,10,6,9,22,105,35,36,37,104,0,101,102]),([w251,w7,w2,w163,w5,w40,w170],[12,8,14,9,4,6,16,39,108,30,21,24,0,105,101,102,135]),([w216,w1,w2,w163,w5,w40,w170],[8,9,12,14,4,6,19,29,108,10,21,30,0,105,101,125,102]),([w169,w0,w1,w2,w217,w5,w40,w170],[2,14,27,9,63,23,5,28,4,21,25,13,10,12,108,125,101]),([w0,w1,w2,w5,w312,w40,w170],[2,7,6,33,63,14,8,9,68,12,108,16,0,153,154]),([w0,w1,w309,w2,w5,w165,w170],[2,4,63,16,27,7,19,9,33,114,0,148,152,111,101,122]),([w0,w1,w2,w5,w313,w40,w170],[2,4,6,7,63,1,9,27,16,8,10,5,33,111,0,144,101]),([w0,w1,w2,w5,w314,w40,w170],[2,11,21,24,9,16,15,33,27,38,111,0,148,108,100,101]),([w0,w1,w2,w5,w315,w40,w170],[2,11,24,39,1,9,8,12,76,33,38,15,111,0,108,100,101]),([w404,w0,w1,w2,w5,w40,w170],[2,4,8,9,14,16,46,5,111,33,105,108,101,125,102]),([w261,w0,w2,w201,w5,w40,w170],[7,8,14,63,27,10,12,25,19,87,29,153,16,125,0,106,102]),([w261,w0,w2,w5,w165,w40,w170],[2,8,10,63,9,27,14,7,33,13,12,105,125,0,148]),([w264,w0,w1,w2,w5,w40,w170],[2,7,8,14,10,12,63,29,19,9,111,125,0,99]),([w405,w0,w1,w2,w5,w40,w170],[2,7,12,13,15,9,27,5,33,21,105,125,106,148]),([w0,w1,w2,w5,w129,w165,w170],[2,4,8,63,16,14,19,7,9,17,46,60,105,0,111,101,172,125,180,108,160]),([w294,w23,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,9,12,15,4,88,13,3,0,105,111,176,101]),([w23,w0,w1,w2,w5,w168,w170],[2,7,8,14,12,9,15,46,19,0,111,10,41,105]),([w166,w189,w1,w2,w5,w40,w170],[8,14,9,12,16,6,10,39,108,4,25,32,105]),([w406,w0,w1,w2,w5,w40,w170],[2,4,8,14,17,19,39,9,10,108,105,124]),([w407,w222,w0,w1,w2,w5,w40,w170],[7,8,9,11,15,29,34,14,10,44,17,5,0,109,108]),([w148,w408,w1,w2,w5,w40,w170],[2,6,7,8,11,9,14,18,44,111,125]),([w297,w0,w2,w5,w40,w199,w170],[4,8,9,16,1,7,13,5,79,33,111,81,0,153,220,105,122]),([w360,w0,w2,w5,w40,w199,w170],[2,4,12,14,11,68,15,9,105,17,81,7,122,101,102,141]),([w173,w0,w2,w201,w5,w40,w170],[7,8,11,12,68,25,19,111,16,125,152,0,225,102]),([w171,w172,w1,w2,w201,w5,w40,w170],[6,8,14,7,10,12,68,19,25,5,60,0,111,129]),([w0,w1,w2,w201,w163,w165],[2,6,8,10,11,16,12,14,68,4,27,9,111,0,30,97,105]),([w2,w5,w255,w204,w40,w170],[2,4,6,7,12,9,13,16,111,108,102]),([w409,w0,w1,w2,w5,w40,w170],[8,14,10,7,63,4,19,25,17,108,147,105,111]),([w166,w0,w2,w5,w40,w199,w170],[2,8,14,16,27,9,10,3,5,111,32,4,7,105,108]),([w410,w0,w1,w2,w5,w40,w170],[2,8,14,17,13,48,9,24,27,21,4,25,111,20,101]),([w284,w0,w2,w5,w40,w199,w170],[2,7,8,14,11,12,15,5,9,38,16,108,4,105]),([w248,w0,w2,w5,w40,w199,w170],[2,15,27,4,8,14,9,16,38,10,5,25,21,33,39,105,0,111,251,122])]
noncomputable def stop_G7x6:=[([w285,w7,w1,w2,w163,w5,w40],[8,14,4,9,12,38,6,21,19,39,13,108,10,16,30,25,109,0,98]),([w411,w0,w1,w147,w2,w5,w40,w170],[2,7,9,4,63,5,12,16,108,122,101,149]),([w23,w412,w0,w1,w5,w40,w170],[2,9,6,14,16,19,23,7,29,111,108,100]),([w172,w360,w0,w1,w5,w40,w170],[2,8,12,68,14,6,11,19,9,38,111,125,0,147]),([w195,w360,w0,w1,w5,w40,w170],[2,4,12,14,9,11,68,15,27,105,17,147,125])]
noncomputable def stop_G7x7:=[([w0,w2,w5,w151,w40,w199,w170],[2,7,12,1,16,63,39,9,15,122,4,11,86,105,0,106,102,141]),([w169,w0,w1,w147,w2,w5,w40,w170],[2,14,9,23,17,63,12,5,7,10,16,108,105,111]),([w0,w1,w147,w2,w5,w168,w170],[2,7,8,10,12,9,14,17,48,63,5,33,23,68,0,30,108,125,105,153,111,140,199]),([w173,w0,w201,w5,w247,w40,w170],[7,8,12,68,25,11,19,111,16,0,152,125,225]),([w209,w210,w0,w1,w2,w5,w170],[2,4,6,7,8,14,12,16,13,111,0,108]),([w0,w1,w231,w2,w5,w168,w170],[2,8,10,48,9,14,21,11,12,33,15,5,68,23,17,0,30,91,111,105,140,242,153,138])]
noncomputable def stop_G7x8:=[([w285,w7,w1,w2,w5,w113,w40,w170],[8,14,18,7,12,10,19,16,111,109,0,104,99]),([w7,w1,w2,w5,w270,w40,w170],[4,10,6,8,12,11,19,39,104,105,108,100]),([w0,w1,w2,w5,w40,w290,w170],[2,11,16,21,46,9,15,33,5,38,111,0,148,108,101,118]),([w146,w0,w1,w2,w5,w305,w170],[2,4,16,39,5,79,9,10,19,38,63,122,82,114,102,111,163]),([w1,w2,w5,w310,w151,w40,w170],[7,8,9,12,14,29,16,63,111,24,129,102]),([w1,w2,w5,w310,w247,w40,w170],[6,7,8,10,12,14,68,16,111,129,0,102]),([w0,w1,w2,w5,w168,w298,w170],[2,10,11,48,21,9,15,12,68,16,27,33,111,14,30,0,153,140]),([w365,w0,w2,w5,w165,w40,w202,w170],[2,4,8,14,10,9,27,7,16,5,38,33,19,43,105,122,141,101])]
noncomputable def stop_G7x9:=[([w7,w1,w2,w163,w113,w40,w170],[8,12,6,11,19,39,10,14,4,9,13,7,24,105,108,101,109,104]),([w7,w413,w1,w2,w5,w40,w170],[6,7,10,14,2,9,11,18,16,24,104,105,111]),([w7,w414,w1,w2,w5,w40,w170],[4,10,8,14,19,5,9,20,25,11,40,16,105,113,109,104,101,102]),([w148,w169,w7,w1,w2,w40,w170],[8,14,4,16,2,9,11,7,10,48,24,13,5,12,61,105,108,109,98]),([w166,w169,w7,w1,w2,w40,w170],[8,14,12,2,9,11,16,18,111,6,7,105,0]),([w0,w1,w13,w2,w40,w206,w170],[8,9,16,38,14,4,11,5,7,31,23,111,10,0,108,105,125]),([w272,w0,w1,w2,w5,w129,w40,w170],[2,4,8,14,63,46,7,9,17,19,25,6,27,82,0,111,105,101,125,147]),([w166,w169,w146,w0,w1,w2,w40,w170],[2,8,14,9,17,16,63,19,12,7,0,105,111,108]),([w391,w0,w1,w2,w5,w318,w40,w170],[2,7,8,27,9,15,29,14,16,4,79,0,111,105]),([w360,w1,w2,w5,w255,w40,w170],[2,8,12,13,68,14,16,9,111,29,109,102]),([w275,w0,w1,w2,w40,w170],[2,4,8,11,12,30,10,14,15,9,32,16,13,111,0,108]),([w0,w1,w2,w163,w168,w170],[2,4,8,11,14,10,30,68,27,9,16,41,33,111,0,7]),([w195,w0,w1,w2,w163,w5,w165,w40],[2,8,4,7,9,14,16,38,13,39,5,27,6,10,21,12,29,41,0,105,125]),([w0,w1,w227,w2,w5,w165,w40,w170],[2,4,8,14,10,31,11,16,21,5,38,9,0,111,101,137,198]),([w169,w0,w1,w2,w168,w40,w170],[2,8,14,15,9,27,4,10,48,21,13,30,111,0,109,196]),([w169,w0,w1,w2,w40,w206,w170],[2,4,8,14,15,16,9,13,5,111,105,108])]
noncomputable def stop_G7x10:=[([w7,w415,w1,w2,w5,w40,w170],[4,10,7,14,9,11,20,1,111,122,102,96]),([w7,w1,w2,w5,w416,w40,w170],[8,19,29,38,1,2,18,10,12,31,20,3,105,101,0,109]),([w7,w1,w163,w5,w205,w40,w170],[8,12,14,2,4,39,9,108,10,30,38,0,105,132,101,125,133]),([w0,w1,w2,w5,w329,w417,w40,w170],[2,6,8,14,11,7,15,9,68,125,105,111]),([w285,w148,w0,w1,w2,w163],[2,8,11,16,4,10,14,68,13,5,108,33,0,111,200]),([w251,w209,w0,w5,w40,w170],[2,8,14,11,16,13,9,111,30,101,108]),([w166,w195,w0,w1,w2,w5,w165,w40],[2,8,9,14,16,68,27,33,7,5,39,6,4,12,25,29,43,105,108]),([w285,w195,w0,w1,w2,w5,w165,w170],[2,4,8,14,10,9,27,16,5,12,21,33,28,105,125])]
noncomputable def stop_G7x11:=[([w169,w12,w7,w1,w2,w5,w40,w170],[16,19,9,4,7,11,13,21,6,10,49,1,32,111,105,96,102]),([w169,w242,w7,w1,w2,w5,w40,w170],[2,9,20,4,7,11,12,13,16,1,10,5,8,55,108,102]),([w7,w1,w2,w5,w165,w40,w170,w246],[4,2,11,9,16,33,14,18,5,0,111,122,105,108,101]),([w222,w0,w1,w2,w5,w64,w40,w170],[2,7,11,29,17,9,13,19,8,51,14,4,73,105,108]),([w169,w0,w1,w147,w2,w40,w170,w240],[2,14,9,17,12,23,13,63,4,7,10,48,33,16,90,0,108]),([w169,w0,w1,w2,w416,w40,w170],[2,8,16,14,12,9,1,111,29,109]),([w169,w0,w1,w2,w417,w40,w170],[2,8,14,19,9,5,111,6,109]),([w0,w2,w5,w204,w165,w40,w170],[2,8,10,27,9,14,7,16,53,5,105,12,108,0,122,149]),([w203,w1,w163,w5,w205,w40,w170],[8,12,14,2,4,39,9,108,10,30,38,0,105,132,133,125,147]),([w0,w2,w5,w347,w165,w40,w170],[2,8,10,27,9,14,7,16,5,53,105,12,108,0,122,141])]
noncomputable def stop_G7x12:=[([w7,w1,w2,w5,w418,w40,w170],[10,19,1,6,22,12,13,111,102,108,105,101,117]),([w7,w1,w2,w419,w5,w40,w170],[7,16,4,9,18,5,108,102,111,101,122,100]),([w7,w1,w2,w5,w40,w170,w355],[4,8,14,2,9,46,111,105,101,124]),([w7,w1,w2,w201,w163,w40,w170],[8,14,10,6,9,12,4,24,19,13,111,7,16,30,0,109,98]),([w7,w1,w2,w5,w40,w170,w420],[8,14,10,12,6,9,16,29,108,7,4,61,105,98]),([w285,w148,w7,w1,w2,w5,w170],[8,14,12,10,2,11,7,16,20,24,34,19,5,42,62,105,0,108,109,125]),([w7,w1,w2,w5,w168,w40,w170],[8,14,10,48,21,9,11,2,18,24,0,30,131,111,105,104,101,102,108,109,137,140]),([w166,w285,w7,w1,w2,w5,w40],[8,14,6,12,7,24,33,19,39,38,111,4,16,61,108,98]),([w7,w1,w2,w5,w40,w206,w170],[7,8,14,16,9,11,33,31,38,5,53,105,4,30,60,0,131,108,100,101,102]),([w0,w1,w2,w5,w40,w280,w170],[2,4,7,6,63,5,9,27,10,19,33,145,148,0,105,111]),([w411,w0,w1,w2,w151,w40,w170],[2,8,16,39,14,4,63,38,9,12,111,122,102]),([w148,w0,w1,w421,w2,w5,w40,w170],[2,39,8,38,14,9,74,16,5,111,122,101,105]),([w0,w1,w2,w5,w165,w40,w259,w170],[2,4,14,27,9,23,33,16,5,108,0,105,111]),([w169,w261,w0,w2,w5,w40,w170],[2,8,14,16,63,27,9,7,13,5,111,10,29,35,105]),([w0,w1,w2,w5,w129,w40,w170,w355],[2,4,8,14,15,46,9,6,19,88,27,105,101,111,125]),([w0,w1,w2,w5,w318,w40,w422,w170],[2,7,8,14,27,9,79,29,16,15,10,111,147,162,105]),([w0,w1,w2,w163,w5,w165,w40,w202],[2,8,4,7,14,16,6,27,5,9,21,10,39,30,19,0,105,104,108]),([w166,w0,w1,w2,w5,w165,w40,w202],[2,8,14,16,68,33,7,5,6,27,9,39,4,19,43,48,0,105,108])]
noncomputable def stop_G7x13:=[([w12,w7,w1,w2,w5,w40,w170,w240],[16,9,7,10,19,11,33,49,31,21,4,6,1,30,0,111,102,96,116,105]),([w242,w7,w1,w2,w5,w40,w170,w240],[2,18,9,7,10,11,33,12,1,31,4,20,5,8,55,108,0,102]),([w7,w423,w1,w2,w5,w40,w170],[6,7,8,14,10,5,19,24,108,9,105]),([w7,w424,w1,w2,w5,w40,w170],[6,8,10,12,11,19,24,39,105,32,104,108,102,101]),([w7,w425,w1,w2,w5,w40,w170],[8,10,12,38,14,11,19,21,24,6,109,111,105,101,102,104]),([w222,w242,w0,w1,w2,w5,w170],[2,4,7,11,16,10,29,9,17,19,14,51,75,34,15,101,109,108,105]),([w285,w23,w0,w1,w2,w5,w184,w40],[2,8,14,12,6,19,7,9,13,25,111,105,101]),([w146,w0,w1,w2,w163,w40,w170,w240],[2,8,14,4,10,16,17,13,9,63,68,19,12,7,33,0,108,105,111]),([w0,w2,w349,w5,w165,w40,w199,w170],[2,15,9,27,4,7,16,5,63,24,10,12,108,0,105,141])]
noncomputable def stop_G7x14:=[([w209,w7,w1,w5,w40,w170],[2,4,6,7,8,14,11,9,18,24,101,111,105]),([w7,w1,w2,w5,w168,w40,w170,w240],[8,14,9,11,2,10,21,18,1,31,30,131,0,111,137,108,109]),([w0,w1,w147,w2,w5,w426,w40,w170],[9,39,1,24,22,8,48,33,12,15,5,16,4,18,108,101,104,149]),([w261,w0,w2,w5,w40,w170,w240],[2,8,12,63,14,27,9,5,7,33,87,48,1,11,13,29,30,153,0,137,106,102,125]),([w209,w1,w5,w255,w40,w170],[2,7,11,16,13,9,111,147,108]),([w285,w0,w1,w2,w5,w165,w202,w170],[2,4,8,14,33,27,9,5,19,0,125,105,162,111]),([w0,w1,w235,w2,w5,w165,w40,w170],[2,4,8,3,9,33,14,16,7,5,38,12,24,25,43,0,105,108,101,148])]
noncomputable def stop_G7x15:=[([w7,w1,w228,w2,w5,w40,w170],[10,16,1,6,9,12,8,22,109,3,101,105,100,102]),([w427,w7,w1,w2,w5,w40,w170],[10,14,19,5,2,9,11,13,18,111,105,102]),([w7,w1,w304,w2,w5,w40,w170],[6,13,21,24,9,18,5,108,102,111,101,119,105]),([w7,w1,w428,w2,w5,w40,w170],[4,10,12,6,9,18,5,22,20,29,16,108,102,101,121]),([w7,w429,w1,w2,w5,w40,w170],[7,14,19,5,2,9,11,39,20,105,111,102]),([w23,w7,w1,w2,w201,w5,w40,w170],[6,8,14,25,2,19,9,12,46,11,15,56,0,105,104,100,101]),([w172,w7,w1,w2,w201,w5,w40,w170],[6,8,14,7,9,12,24,19,25,5,0,111,125,101]),([w195,w7,w1,w2,w5,w165,w40,w170],[4,8,10,14,2,9,7,16,5,33,11,12,27,0,125,101]),([w360,w1,w2,w5,w310,w40,w170],[2,8,12,68,13,14,16,9,111,7,109,102])]
noncomputable def stop_G7x16:=[([w430,w7,w1,w2,w5,w40,w170],[8,14,10,12,2,9,18,16,29,11,6,4,32,111,105,99]),([w431,w7,w1,w2,w5,w40,w170],[6,7,10,14,9,11,12,20,34,24,28,109,3,104,105,108,102]),([w169,w7,w1,w147,w2,w5,w40,w170],[8,14,2,9,4,7,48,12,18,5,13,23,6,10,16,3,11,32,57,101,125]),([w432,w7,w1,w2,w5,w40,w170],[8,14,6,7,9,11,12,24,2,18,33,19,25,4,111,0,101,100,105,104]),([w248,w7,w1,w2,w5,w40,w170],[8,14,2,9,11,7,10,16,48,24,5,12,33,109,108,105,101,102,125]),([w166,w7,w1,w2,w5,w40,w170],[8,14,12,9,16,6,10,39,108,4,7,32,105]),([w284,w7,w1,w2,w5,w40,w170],[7,8,14,12,9,16,38,108,4,105]),([w23,w0,w2,w5,w274,w40,w170],[2,6,7,8,14,19,9,15,4,46,88,13,105,0,101,152,165]),([w166,w433,w1,w2,w5,w40,w170],[8,14,9,12,16,6,10,39,108,32,13,38,105]),([w0,w2,w5,w40,w199,w202,w170],[2,4,7,8,14,16,10,27,5,38,9,13,0,122,105,111,141,102]),([w285,w434,w1,w2,w5,w40,w170],[8,14,10,34,12,21,19,24,111,16,6,62,109])]
noncomputable def stop_G7x17:=[([w209,w7,w1,w2,w163,w5,w40,w170],[8,12,14,2,16,4,39,9,7,30,24,0,132,108,101]),([w399,w1,w2,w5,w151,w40,w170],[2,6,1,12,15,9,21,8,39,108,105,147,149]),([w400,w1,w2,w5,w151,w40,w170],[2,16,39,8,14,38,12,9,15,111,122,147,149]),([w209,w0,w1,w5,w40,w170],[2,4,8,14,11,16,9,15,46,111,101,108]),([w178,w1,w2,w163,w5,w40,w170],[8,9,12,14,13,29,16,6,108,7,10,30,105,0,147,125,106,102]),([w172,w0,w1,w5,w151,w40,w170],[2,7,12,29,63,10,19,9,111,125,0,147]),([w169,w0,w1,w2,w5,w200,w40],[2,7,8,14,12,63,9,16,11,111,10,105,108]),([w195,w0,w1,w5,w151,w40,w170],[2,7,12,9,29,63,10,27,147,11,105,125,106]),([w169,w0,w1,w2,w5,w184,w40],[2,8,12,7,14,16,9,111,46,109,105]),([w23,w0,w1,w5,w435,w40,w170],[2,9,6,12,14,38,23,4,15,19,46,3,111,125]),([w23,w436,w0,w1,w2,w5,w40,w170],[2,7,6,12,14,9,19,51,63,4,46,13,111]),([w300,w0,w1,w287,w5,w40,w170],[2,9,4,14,16,19,10,1,13,111,109,100]),([w180,w1,w2,w163,w5,w40,w170],[2,8,12,14,4,6,9,16,13,111,10,38,30,0,109,147,125,102]),([w172,w0,w1,w5,w247,w40,w170],[2,6,7,8,12,68,14,19,9,111,0,125,147]),([w212,w0,w1,w5,w40,w170],[7,8,14,10,11,16,68,111,108,101]),([w0,w1,w437,w5,w40,w170],[7,8,14,11,12,68,33,19,108,111,101]),([w0,w2,w201,w5,w165,w199,w170],[2,27,7,8,14,10,16,12,9,5,3,111,43,4,25,94,0,105]),([w251,w210,w0,w2,w5,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w203,w1,w2,w163,w5,w40,w170],[8,9,12,14,4,16,111,10,30,38,105,0,108,147,125,133,102]),([w209,w0,w1,w5,w271,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w195,w0,w1,w2,w5,w40,w199,w170],[2,4,10,16,21,5,9,27,76,122,0,141,105,101,125,147]),([w365,w0,w2,w5,w40,w206,w170],[7,8,14,9,11,16,5,31,111,4,105,108,101,144])]
noncomputable def stop_G7x18:=[([w7,w1,w2,w5,w438,w40,w170],[8,14,10,4,12,9,20,29,19,11,39,105,37,0,111,104,109,100,102]),([w7,w1,w2,w201,w5,w165,w170],[8,14,12,7,9,10,16,19,5,111,43,60,0,105,98]),([w0,w1,w2,w5,w165,w40,w280,w170],[2,4,63,9,27,7,16,33,10,6,19,43,145,148,150,111]),([w0,w1,w304,w287,w2,w5,w40,w170],[2,13,1,9,24,11,15,21,5,44,10,0,122,111,101]),([w222,w15,w0,w1,w2,w5,w40,w170],[2,11,21,15,25,9,13,1,10,44,19,8,17,0,101,109,149,147]),([w0,w1,w2,w5,w40,w439,w170],[2,11,39,5,8,14,9,15,38,31,111,4,122,100,163,101]),([w0,w1,w2,w5,w258,w40,w170],[2,4,8,11,7,9,14,5,17,33,23,27,108,0,111,140,101]),([w0,w1,w2,w5,w40,w259,w170],[4,8,9,11,16,38,14,5,27,33,7,31,23,108,0,111,101,125]),([w0,w1,w13,w2,w165,w40,w206,w170],[2,14,11,31,23,27,33,16,5,10,108,0,105,111]),([w169,w0,w1,w2,w5,w283,w40,w170],[2,8,14,17,9,12,7,10,105,108,111]),([w0,w1,w2,w5,w343,w40,w170],[4,8,63,14,7,6,19,66,17,13,16,109,25,12,108,175,125,149,99]),([w0,w1,w2,w5,w440,w40,w170],[2,4,7,8,14,63,27,9,29,46,111,101]),([w209,w0,w1,w5,w184,w40,w170],[12,14,46,6,63,16,111,109,0,147]),([w0,w1,w2,w5,w441,w40,w170],[7,9,12,14,17,63,29,31,105,101,195]),([w0,w1,w2,w5,w442,w40,w170],[2,6,12,17,9,11,10,80,5,24,105,19,125,96,149]),([w0,w1,w2,w5,w245,w40,w170],[2,4,14,16,17,6,9,63,19,13,109,7,12,30,132,0,108,105,149,99]),([w0,w1,w2,w5,w179,w40,w170],[2,4,8,14,16,17,39,9,63,19,108,12,30,0,132,105,99]),([w0,w1,w2,w5,w223,w40,w170],[2,7,8,14,10,11,9,12,48,17,68,29,28,0,105,111,195,101,149,109,140,205]),([w0,w1,w287,w2,w5,w250,w40,w170],[2,8,19,68,9,14,33,12,7,11,29,1,48,111,100]),([w0,w1,w2,w5,w40,w422,w170],[2,7,8,14,16,27,9,79,29,5,111,10,105,147,162]),([w0,w265,w2,w5,w40,w170,w240],[2,8,11,16,14,15,9,38,10,5,111,4,6,30,0,105,115,125,102,101]),([w210,w0,w1,w5,w205,w170],[2,4,6,8,14,11,12,9,10,16,39,108,0,111]),([w0,w1,w2,w5,w443,w40,w170],[6,8,14,24,63,16,25,19,17,4,108,147,111,105]),([w0,w1,w2,w5,w168,w206,w170],[2,8,14,11,48,27,9,33,16,5,31,111,10,30,105,0,196,140]),([w195,w444,w0,w1,w2,w5,w40,w170],[2,4,9,10,76,7,8,14,16,5,33,43,28,29,105,111,145,220])]
noncomputable def stop_G7x19:=[([w0,w1,w2,w5,w129,w40,w170,w246],[2,4,10,15,9,38,63,25,8,0,108,160,147]),([w0,w1,w2,w5,w186,w40,w170,w246],[2,15,16,4,9,19,39,63,5,38,0,122,108,105,111]),([w0,w1,w2,w5,w445,w40,w170],[2,16,39,63,9,38,12,111,122,101,149,99]),([w0,w1,w227,w5,w151,w40,w170],[2,7,8,12,14,16,63,33,9,11,3,86,25,31,24,111,137,170]),([w0,w1,w2,w5,w416,w40,w170],[2,7,8,12,63,1,10,31,11,9,14,111,13,30,105,0,137,170]),([w0,w1,w2,w5,w151,w168,w170],[2,7,8,12,14,10,63,9,33,0,111,24,30,140,108]),([w209,w146,w0,w1,w5,w40,w170],[4,8,14,39,16,63,19,24,108,147,132,105,111]),([w0,w1,w287,w2,w5,w223,w40,w170],[2,8,14,10,9,15,7,29,24,78,38,17,195,0,105,111,101]),([w0,w1,w2,w5,w250,w40,w170],[2,7,8,10,11,19,9,1,48,68,12,29,111,0,195]),([w0,w1,w287,w2,w5,w168,w40,w170],[2,8,14,10,31,11,7,15,68,38,41,0,105,111,108,101,100]),([w148,w446,w0,w1,w2,w40,w170],[2,6,7,8,27,24,9,14,79,44,111,125]),([w0,w1,w2,w5,w266,w40,w170],[2,6,8,14,11,12,68,80,19,9,38,111,125,0,99]),([w209,w0,w1,w5,w165,w40,w170],[2,8,13,27,9,14,7,16,5,111,0,105,108,101]),([w167,w0,w1,w2,w5,w168,w40,w170],[2,8,14,10,48,9,21,33,27,11,68,30,5,0,111,196,100,147]),([w256,w0,w1,w2,w5,w168,w40,w170],[2,8,14,10,48,9,11,21,15,33,25,30,27,16,0,111,100,147]),([w195,w169,w0,w1,w2,w5,w40,w170],[2,8,14,16,12,9,27,4,21,32,10,29,105,111]),([w0,w1,w2,w5,w40,w199,w206,w170],[2,7,11,15,16,33,31,53,4,9,111,105,108,148]),([w0,w2,w5,w40,w199,w206,w170],[2,8,14,11,16,38,15,33,31,5,21,9,4,105,39,41,94,0,239,122,250,141]),([w212,w0,w1,w5,w165,w40,w170],[2,4,8,27,9,14,10,7,16,5,38,105,12,0,108,101]),([w447,w0,w1,w2,w5,w40,w206,w170],[2,8,14,16,38,33,5,25,31,3,9,30,60,6,10,105,111,104,101,140]),([w0,w1,w2,w5,w448,w40,w170],[8,9,11,19,38,70,10,12,44,34,111,195,101])]
noncomputable def stop_G7x20:=[([w449,w7,w1,w2,w5,w40,w170],[4,8,14,38,9,18,16,46,108,101,111,105]),([w450,w7,w1,w2,w5,w40,w170],[7,8,14,19,2,9,20,105,108,101]),([w222,w7,w1,w2,w5,w40,w170],[7,8,14,10,2,20,19,29,9,109,3,101,105,108]),([w7,w1,w2,w451,w5,w40,w170],[7,8,14,16,9,11,13,5,111,101,108,106]),([w7,w1,w2,w452,w5,w40,w170],[8,14,6,7,10,12,19,24,111,25,33,0,109,101,100,102]),([w7,w2,w5,w204,w40,w170],[4,10,6,7,8,14,12,2,9,11,16,18,111,102,105,122]),([w7,w1,w2,w163,w5,w271,w170],[8,14,9,12,4,6,16,39,0,108,30,25,33,105,125]),([w7,w1,w2,w163,w5,w40,w170],[8,12,14,9,4,6,16,39,108,7,10,30,105,0,101,133,98,102]),([w7,w1,w2,w453,w5,w40,w170],[8,12,38,14,4,9,6,19,13,111,10,42,109,0,101,125,102]),([w0,w1,w2,w5,w244,w40,w170],[2,4,6,63,19,9,5,39,13,108,30,153,0,100,101]),([w148,w411,w0,w1,w2,w40,w170],[2,10,38,9,16,5,108,105,111,152,149]),([w148,w178,w1,w2,w5,w40,w170],[2,7,11,9,15,29,10,16,68,5,105,12,125,106,102]),([w166,w178,w1,w2,w5,w40,w170],[8,14,9,12,16,10,29,6,108,7,13,35,105]),([w285,w178,w1,w2,w5,w40,w170],[8,14,10,11,34,13,7,12,63,19,111,16,125,104,102]),([w1,w2,w5,w255,w151,w40,w170],[2,7,8,12,14,29,16,9,6,108,4,105,102]),([w0,w1,w2,w5,w343,w129,w40,w170],[2,4,8,17,14,7,46,9,25,0,105,176,108,125,111,147,175]),([w148,w180,w1,w2,w5,w40,w170],[2,6,11,9,15,38,10,16,24,5,20,105,12,125,115,102]),([w166,w180,w1,w2,w5,w40,w170],[2,8,14,11,12,9,15,16,6,10,4,38,35,111,105]),([w285,w180,w1,w2,w5,w40,w170],[4,8,14,11,10,12,38,67,19,13,111,16,125,115,102]),([w148,w0,w1,w214,w2,w5,w40,w170],[2,8,38,29,9,44,27,16,10,5,4,42,12,105,108]),([w248,w0,w1,w214,w2,w5,w40,w170],[2,8,9,14,7,10,4,48,16,5,27,12,29,0,105,100,147]),([w1,w2,w5,w255,w205,w40,w170],[2,4,8,14,12,39,16,9,111,30,134,0,108,147])]
noncomputable def stop_G7x21:=[([w7,w1,w2,w5,w454,w40,w170],[6,7,8,14,19,5,4,9,18,20,40,11,13,16,109,108,104,102]),([w7,w306,w1,w2,w5,w40,w170,w240],[8,14,18,7,10,19,9,25,20,40,6,2,3,5,45,109,0,104,101,102]),([w297,w7,w1,w2,w5,w165,w40,w170],[8,13,2,9,14,16,33,5,7,1,4,11,0,125,111,101]),([w1,w2,w5,w270,w40,w170],[4,10,8,14,9,11,12,39,38,19,18,108,105,0,111,104,133]),([w210,w7,w1,w2,w5,w170],[4,10,6,7,8,14,12,19,9,11,18,111,0,105,108,136,109]),([w0,w14,w1,w2,w5,w165,w40,w170],[2,13,1,15,9,16,21,8,5,53,18,111,122,101,105]),([w0,w1,w455,w147,w2,w5,w40,w170],[2,8,13,46,14,9,15,5,12,17,16,18,111,105,108,149]),([w0,w1,w2,w5,w165,w40,w290,w170],[2,11,9,46,1,15,21,53,27,108,148,111,105]),([w210,w0,w1,w2,w5,w165,w170],[2,4,8,27,5,9,14,10,16,111,6,0,109,136]),([w365,w0,w2,w5,w40,w202,w170],[2,4,7,6,8,14,5,10,27,19,9,144,145,0,105,147,108]),([w365,w248,w0,w2,w5,w40,w170],[2,27,9,7,8,14,16,5,105,33,108,0,111,101,144]),([w0,w456,w1,w2,w5,w165,w40,w170],[2,4,8,9,10,14,76,7,16,5,33,12,122,105,101])]
noncomputable def stop_G7x22:=[([w300,w0,w1,w5,w40,w170],[2,9,4,14,15,16,19,78,92,13,1,10,111,0,109,100]),([w1,w457,w2,w5,w40,w170],[6,8,10,7,2,9,14,15,27,13,111,11,147]),([w208,w209,w1,w5,w40,w170],[6,7,8,14,13,24,2,9,11,18,101,111,105]),([w0,w2,w163,w5,w40,w199,w170],[2,8,16,14,4,9,5,111,0,10,7,41,152,105,102,141,122,143]),([w0,w1,w2,w5,w168,w185,w170],[2,8,10,48,14,21,68,16,27,9,19,0,33,76,11,30,91,140,111,243,105,138,153]),([w248,w0,w1,w2,w5,w40,w199,w170],[2,15,27,9,4,10,7,16,33,108,111,105,148]),([w0,w2,w452,w5,w40,w199,w170],[9,7,8,14,12,16,38,108,0,33,25,105,152,141,102,122]),([w365,w195,w0,w2,w5,w165,w40,w170],[2,4,9,10,8,14,27,7,16,5,33,28,43,105,144,220])]
noncomputable def stop_G7x23:=[([w7,w458,w1,w2,w163,w40,w170],[8,12,14,10,6,11,4,2,16,31,18,111,7,9,41,105,101,104]),([w307,w1,w2,w5,w40,w170],[2,4,7,11,16,9,10,18,39,20,102,0,111,115,122,101]),([w7,w1,w227,w2,w5,w40,w170,w240],[8,12,14,9,16,24,48,31,11,1,4,19,30,29,0,111,137]),([w226,w0,w1,w227,w2,w5,w170],[2,4,8,14,12,21,10,11,16,31,38,68,111,0,198]),([w169,w0,w459,w2,w5,w40,w170],[2,16,9,4,48,13,5,111,32,6,10,109])]
noncomputable def stop_G7x24:=[([w7,w1,w2,w5,w154,w40,w170],[6,8,12,7,9,11,33,22,49,23,29,105,15,0,101,102,116]),([w242,w0,w1,w2,w5,w200,w40,w170],[2,4,63,9,29,75,16,33,8,122,0,111,108]),([w242,w0,w1,w2,w5,w184,w40,w170],[2,4,63,46,9,75,16,1,12,14,7,8,111,105,102,108]),([w248,w0,w278,w2,w5,w40,w170],[2,27,9,7,8,14,16,5,105,33,108,0,111,149,147])]
noncomputable def stop_G7x25:=[([w7,w1,w4,w2,w163,w5,w40,w170],[12,18,4,6,1,9,5,11,29,13,22,7,8,10,2,14,26,27,30,0,101,104,102]),([w7,w460,w1,w2,w5,w40,w170],[8,12,14,10,4,11,2,9,16,111,7,24,0,104,101,98,100,102]),([w0,w1,w2,w131,w5,w168,w170],[2,21,5,68,14,63,33,27,23,31,111,8,30,0,140,108]),([w0,w1,w147,w2,w5,w40,w170,w333],[2,13,24,9,21,63,5,12,16,122,0,108,101,149]),([w0,w5,w204,w205,w40,w170],[2,4,6,8,14,11,12,9,10,16,39,108,0,111]),([w0,w1,w2,w5,w168,w185,w170,w240],[2,8,48,68,1,21,33,31,27,11,12,30,91,0,111,140,196,104,105,153])]
noncomputable def stop_G7x26:=[([w461,w0,w1,w2,w5,w40,w170],[9,16,1,7,6,12,8,22,111,29,10,109,105,149]),([w0,w1,w239,w2,w5,w40,w170],[2,10,63,19,48,5,33,31,21,11,68,111,30,0,153,100,101,150]),([w12,w0,w1,w2,w5,w168,w170],[2,10,19,48,63,31,27,33,21,68,111,1,30,0,153,101]),([w0,w1,w462,w2,w5,w40,w170],[2,11,13,1,9,21,5,15,8,53,16,7,6,111,105,100,101,149]),([w0,w1,w2,w463,w5,w40,w170],[2,11,13,21,5,44,9,15,12,10,25,14,111,0,101,108]),([w242,w0,w1,w2,w5,w464,w170],[2,4,6,7,12,27,9,76,111,11,8,20,122]),([w242,w0,w1,w2,w5,w168,w170],[2,7,10,11,12,9,33,27,16,38,24,108,8,153,0]),([w0,w1,w2,w465,w5,w40,w170],[2,4,8,14,15,16,39,10,5,79,7,9,19,13,122,111,105,102]),([w0,w1,w2,w5,w200,w40,w240],[8,9,63,1,7,29,11,31,111,13,6,105,0,137,108]),([w0,w1,w2,w5,w184,w40,w240],[8,9,12,63,1,7,6,16,31,25,111,29,0,105,109,101]),([w253,w0,w1,w2,w5,w168,w170],[2,10,11,48,9,76,12,33,21,16,68,111,8,30,0,153,108,140])]
noncomputable def stop_G7x27:=[([w7,w1,w2,w163,w40,w170,w240],[8,12,2,14,4,10,31,24,16,13,33,111,6,7,0,109]),([w466,w0,w1,w2,w5,w40,w170],[2,4,39,75,10,63,9,16,38,19,101,122,149,111,105,99]),([w0,w1,w2,w5,w283,w40,w170,w240],[2,8,63,1,7,9,10,12,3,33,25,31,13,0,108,111,137,104]),([w169,w0,w265,w2,w5,w40,w170],[2,8,14,11,16,9,4,38,15,5,111,6,10,35,105]),([w169,w0,w243,w2,w5,w40,w170],[2,8,14,15,16,27,9,4,48,5,111,32,10,105,108])]
noncomputable def stop_G7x28:=[([w7,w1,w147,w2,w5,w40,w170,w240],[8,2,7,10,44,12,48,31,18,33,14,4,6,9,16,3,11,20,30,57,0,125,101]),([w467,w0,w1,w2,w5,w129,w40,w170],[2,4,17,9,24,19,1,39,8,14,105,108,111]),([w148,w222,w0,w1,w2,w5,w170],[2,7,8,11,16,29,17,10,14,19,9,5,24,44,105,101,109,209,125,108,210]),([w148,w0,w1,w233,w2,w5,w170],[2,6,7,8,11,16,15,9,14,12,10,24,44,17,125,109,108,157])]
noncomputable def stop_G7x29:=[([w7,w1,w2,w5,w468,w40,w170],[6,12,7,4,9,16,22,5,39,108,105,102,101,121]),([w469,w0,w1,w2,w5,w165,w40,w170],[2,4,27,9,63,10,21,5,33,28,69,148,125,141,101]),([w169,w0,w1,w2,w154,w40,w170],[2,16,63,13,27,7,33,9,12,21,111,29,105,153,149]),([w285,w0,w1,w228,w2,w5,w40],[2,4,1,10,8,7,12,19,34,111,16,25,109]),([w23,w0,w1,w2,w5,w305,w40,w170],[2,38,9,5,63,4,0,108,165,122,111,101,100]),([w0,w265,w2,w201,w5,w40,w170],[6,8,14,11,10,12,80,15,19,68,38,153,16,125,0,115,102]),([w0,w265,w2,w5,w165,w40,w170],[2,4,14,15,9,27,10,38,33,105,12,125,148,108]),([w0,w243,w2,w5,w165,w40,w170],[2,4,8,15,27,14,9,10,7,16,5,53,43,105,0,108,122,111,260,141])]
noncomputable def stop_G7x30:=[([w146,w0,w1,w455,w2,w5,w40,w170],[2,8,14,13,46,9,15,16,17,19,5,18,111,105,108]),([w0,w1,w2,w332,w5,w40,w170,w246],[2,4,10,15,16,9,19,63,5,39,113,122,105,111,142]),([w0,w1,w233,w2,w5,w165,w170],[2,10,11,14,16,9,12,7,15,33,21,109,125,105,157,108]),([w1,w5,w310,w247,w40,w170],[2,6,7,8,10,11,12,14,16,68,111,0,108])]
noncomputable def stop_G7x31:=[([w148,w7,w1,w2,w163,w40,w170],[8,6,9,16,10,14,4,24,29,5,44,108,7,12,30,33,105,0,98]),([w166,w7,w1,w2,w163,w40,w170],[8,12,14,9,10,6,16,24,39,33,108,30,32,105,96]),([w148,w0,w1,w2,w154,w40,w170],[2,7,10,6,16,33,9,5,108,12,105,152,149]),([w0,w1,w2,w163,w154,w40,w170],[2,16,29,13,33,9,12,111,7,10,152,0,105,101,102]),([w0,w1,w228,w2,w5,w165,w40],[2,4,63,1,7,27,6,16,9,10,8,5,30,105,159,150,111,101,149]),([w222,w0,w1,w2,w5,w40,w170,w246],[4,11,10,15,39,14,19,7,17,109,0,101,147,149,142]),([w0,w1,w2,w5,w151,w168,w40,w170],[2,7,8,14,9,63,0,24,108,105,111,137,101]),([w0,w1,w2,w5,w168,w40,w185,w170],[2,8,48,68,14,33,21,9,27,0,11,30,16,111,140,196,147])]
noncomputable def stop_G7x32:=[([w411,w7,w1,w2,w5,w40,w170],[7,8,14,16,2,9,11,18,39,5,111,10,105]),([w0,w1,w2,w186,w64,w40,w170],[2,16,17,13,9,19,8,46,23,108,14,105,122]),([w285,w0,w1,w2,w5,w200,w40],[2,4,8,14,10,19,12,9,39,70,111,16,6,109]),([w285,w0,w1,w2,w5,w184,w40],[2,8,46,13,14,7,12,19,34,111,16,25,109]),([w0,w1,w2,w5,w223,w416,w40,w170],[7,8,9,11,1,29,15,10,31,78,24,195,105,111,101]),([w172,w0,w1,w5,w321,w40,w170],[8,12,4,14,5,11,6,15,24,111,0,147,176]),([w1,w2,w5,w255,w165,w40,w170],[2,8,13,27,9,14,7,16,5,111,105,0,108,147,102,134]),([w0,w1,w2,w5,w40,w202,w206,w170],[7,8,14,9,16,27,33,48,5,31,4,6,30,60,0,105,125,108,140]),([w1,w2,w5,w257,w165,w40,w170],[2,4,8,27,9,14,10,7,16,5,38,105,12,0,108,102,147])]
noncomputable def stop_G7x33:=[([w470,w7,w1,w2,w5,w40,w170],[6,7,8,19,14,4,9,18,12,108,42,109,101,104,98,102]),([w471,w7,w1,w2,w5,w40,w170],[6,8,14,12,2,9,11,16,38,20,10,105,111]),([w7,w1,w2,w5,w472,w40,w170],[6,7,8,14,12,9,11,24,19,20,34,46,105,0,104,111,102]),([w7,w1,w2,w5,w164,w40,w170],[6,7,8,10,12,14,11,19,24,104,111,105,127,102,109,100,101]),([w1,w2,w201,w5,w164,w40,w170],[6,8,7,14,9,10,12,19,24,25,111,0,107,127,128]),([w172,w7,w1,w5,w40,w170],[6,7,8,14,9,10,4,18,5,101,111,123]),([w473,w7,w1,w2,w5,w40,w170],[8,14,10,4,12,9,11,2,16,18,111,6,105]),([w169,w7,w1,w2,w201,w40,w170],[8,14,7,9,12,10,4,19,25,13,111,6,16,33,109,0,98]),([w474,w7,w1,w2,w5,w40,w170],[8,14,7,9,11,10,16,34,24,38,5,105,4,30,0,108,131,101,102,125]),([w210,w7,w1,w2,w5,w40,w170],[4,10,6,7,8,14,9,18,108,12,109,0,136,101]),([w169,w7,w1,w2,w5,w40,w170],[8,14,12,2,9,11,16,4,7,18,6,10,111,32,105]),([w7,w1,w2,w5,w168,w170],[8,14,10,12,48,21,9,11,2,19,24,0,33,30,111,105,140]),([w195,w7,w1,w5,w40,w170],[2,9,4,10,7,8,14,12,20,29,101,105,146]),([w0,w1,w2,w5,w475,w40,w170],[2,4,8,14,21,27,12,63,9,24,25,108,147,105,111]),([w0,w1,w2,w5,w476,w40,w170],[2,10,21,27,9,4,63,111,125,148]),([w148,w0,w1,w309,w2,w5,w170],[2,7,63,16,27,9,10,19,68,108,0,152,122,149,101,111]),([w169,w0,w1,w309,w2,w5,w40,w170],[2,63,8,14,27,9,19,4,7,10,5,0,152,111,105]),([w360,w0,w1,w2,w5,w40,w333],[2,13,24,1,11,15,38,9,67,6,44,111,7,120,108,149]),([w0,w1,w2,w5,w129,w40,w170],[2,4,8,14,15,38,19,46,25,17,108,18,147,105,111]),([w209,w0,w1,w5,w151,w40,w170],[2,7,8,12,14,29,16,9,108,105,0,147,100]),([w0,w1,w2,w5,w477,w40,w170],[2,13,63,9,24,7,28,16,17,29,19,105,125,147,149,108]),([w0,w1,w2,w5,w478,w40,w170],[2,8,13,63,76,9,14,16,33,5,111,105,170,100,101,102]),([w0,w1,w479,w5,w151,w40,w170],[2,7,8,12,14,10,13,19,11,34,111,4,125]),([w0,w1,w2,w5,w480,w40,w170],[9,12,14,46,63,17,40,109,101,105]),([w169,w0,w1,w2,w5,w129,w40,w170],[2,8,14,17,9,19,7,46,105,108,111]),([w369,w0,w1,w2,w5,w129,w40,w170],[2,4,8,14,17,46,9,19,25,7,105,0,179,111,178]),([w0,w1,w2,w5,w481,w40,w170],[2,4,8,14,15,29,11,38,9,46,19,34,17,101,105,172]),([w0,w1,w2,w5,w165,w40,w355],[2,4,8,63,9,27,14,16,6,33,5,111,25,0,105,101]),([w0,w1,w2,w5,w482,w40,w170],[2,4,8,63,9,27,14,16,33,5,44,111,105,172,101,124]),([w0,w1,w2,w5,w483,w40,w170],[2,7,8,14,10,11,9,17,33,13,27,111,88,125]),([w0,w1,w2,w5,w484,w40,w170],[2,12,14,17,13,9,29,63,33,5,16,19,105,125,101,149,122]),([w0,w1,w2,w5,w485,w40,w170],[2,16,17,25,11,10,70,19,9,24,105,13,12,137,195,113,149,99]),([w0,w1,w2,w5,w486,w40,w170],[2,8,14,11,29,19,9,16,4,15,38,13,5,10,6,109,101,161,149,105,208]),([w222,w0,w1,w2,w5,w165,w170],[2,4,8,11,5,14,19,7,33,9,17,16,21,10,105,0,125,101,211,210]),([w148,w0,w265,w2,w5,w40,w170],[2,14,15,38,9,27,10,44,105,12,152,125]),([w166,w0,w265,w2,w5,w40,w170],[2,8,14,11,16,9,15,6,10,5,111,4,38,35,105]),([w285,w0,w265,w2,w5,w40,w170],[8,14,10,11,15,13,38,12,19,7,153,16,125,115,102]),([w0,w1,w2,w5,w329,w40,w170],[2,6,8,14,11,68,7,19,9,17,46,25,125,0,105,111,149,109,147,222]),([w0,w1,w2,w5,w165,w168,w170],[2,8,10,11,9,14,27,7,16,33,5,111,25,0,105,140]),([w0,w1,w2,w201,w165,w206,w170],[2,8,27,14,5,10,60,33,9,68,105,4,25,94,111,0,97]),([w148,w0,w243,w2,w5,w40,w170],[2,7,8,27,9,44,16,10,3,5,38,108,4,42,105,111]),([w248,w0,w243,w2,w5,w40,w170],[2,27,7,8,14,9,10,16,3,4,48,5,53,105,0,108,111,230,122]),([w251,w2,w5,w255,w40,w170],[2,8,11,16,13,9,111,7,30,147,108]),([w209,w0,w1,w5,w205,w40,w170],[2,4,8,14,12,39,16,9,111,30,0,132,108,147]),([w169,w487,w1,w2,w5,w40,w170],[2,8,14,12,9,16,4,48,13,111,32,6,10,109]),([w0,w1,w2,w187,w165,w40,w170],[2,4,11,14,9,10,7,15,16,33,105,19,0,125,257,122])]
noncomputable def stop_G7x34:=[([w12,w7,w1,w2,w163,w5,w40,w170],[16,9,4,6,19,39,49,13,7,10,1,30,0,108,101,102,100,116,105]),([w371,w1,w2,w5,w40,w170],[2,6,10,11,16,9,18,21,13,102,111,106,0,101,104,108]),([w0,w1,w488,w309,w2,w5,w40,w170],[9,10,63,1,27,22,8,53,7,6,152,153,101]),([w146,w0,w1,w2,w5,w426,w40,w170],[2,39,1,8,38,24,15,16,9,33,12,4,18,0,152,105,108]),([w0,w1,w2,w5,w184,w40,w170],[2,8,15,46,12,14,9,111,109,105,101,102]),([w0,w1,w2,w5,w489,w40,w170],[2,8,14,10,12,29,9,19,6,108,24,35,105]),([w0,w1,w2,w5,w490,w40,w170],[2,7,8,14,10,12,63,13,19,34,111,125]),([w491,w0,w2,w5,w184,w40,w170],[12,46,63,16,6,8,14,111,109,147,149]),([w492,w1,w2,w5,w165,w40,w170],[2,8,10,27,9,14,7,5,33,16,105,108,111,100,101,102]),([w0,w1,w2,w493,w5,w40,w170],[2,8,10,9,14,7,5,33,16,111,105,108,100,101,149]),([w0,w1,w2,w334,w5,w40,w170],[2,8,14,10,16,17,25,4,67,31,63,19,9,68,29,12,137,198,0,108,105,122]),([w408,w1,w2,w5,w165,w40,w170],[2,4,14,18,27,9,33,111,125,105,102]),([w0,w1,w2,w5,w321,w40,w170],[2,8,10,19,14,4,12,9,5,111,7,109,102,100]),([w209,w0,w1,w2,w5,w165,w40,w170],[2,8,13,14,7,16,9,5,0,111,105,108,101,104,132]),([w209,w0,w1,w5,w443,w40,w170],[6,8,14,24,15,16,25,19,79,4,108,147,111,105]),([w0,w1,w2,w5,w494,w40,w170],[2,8,27,38,9,29,63,14,10,13,105,101,100,111,102]),([w495,w1,w2,w5,w165,w40,w170],[2,4,11,14,9,10,7,15,16,33,105,19,125,142,147,102]),([w212,w0,w1,w2,w5,w165,w40,w170],[2,4,8,14,10,9,7,16,5,38,12,0,105,108,125,101]),([w0,w1,w214,w2,w5,w165,w40,w170],[2,4,8,9,10,14,27,7,16,5,43,12,25,0,105,125,101])]
noncomputable def stop_G7x35:=[([w7,w1,w2,w5,w40,w170,w496],[8,10,12,14,2,11,7,18,31,16,24,111,6,4,41,0,105,101,98,100,102]),([w7,w1,w2,w5,w40,w170,w497],[4,8,19,10,14,9,25,12,111,6,43,0,109,101,98,102]),([w7,w2,w5,w40,w199,w170],[4,10,7,8,14,12,2,11,9,16,20,39,102,0,105,122,141,143]),([w216,w1,w2,w201,w5,w40,w170],[6,8,14,9,21,12,24,19,25,111,5,125,0,101,104]),([w216,w1,w2,w5,w165,w40,w170],[2,4,27,18,9,10,21,5,38,16,33,105,12,125,96,102]),([w498,w0,w1,w2,w5,w40,w170],[2,7,6,16,33,9,5,10,108,12,4,105,152,149]),([w399,w1,w2,w5,w165,w40,w170],[15,27,13,1,16,21,8,53,38,5,111,105,147,122,149]),([w499,w0,w1,w2,w5,w40,w170],[2,16,13,1,46,6,12,8,9,38,111,21,109,149,99]),([w360,w0,w1,w455,w2,w5,w40],[2,8,16,38,11,67,9,15,1,5,111,105,101,108,149]),([w400,w1,w2,w5,w165,w40,w170],[2,4,15,27,8,9,14,33,16,5,111,105,122,149,147]),([w261,w0,w2,w163,w5,w40,w170],[2,12,13,29,9,5,6,16,108,7,10,30,0,105,106,102,125,101]),([w500,w0,w1,w2,w5,w129,w40,w170],[2,4,7,63,29,46,9,17,14,44,8,108,147,149]),([w166,w169,w0,w1,w147,w2,w40,w170],[2,14,9,23,17,63,12,5,7,16,0,105,111,108]),([w501,w0,w1,w2,w5,w186,w40,w170],[2,6,16,63,9,21,14,19,5,10,108,105]),([w502,w0,w1,w2,w5,w318,w40,w170],[2,4,7,10,9,27,29,79,16,8,15,147,149,125]),([w0,w1,w5,w205,w271,w170],[2,4,6,8,14,11,12,9,16,111,30,125]),([w215,w1,w2,w5,w165,w40,w170],[4,9,15,27,10,7,16,5,33,105,43,141,0,148,122,111,147]),([w0,w503,w2,w5,w165,w40,w170],[2,4,14,15,9,27,10,7,33,105,19,125,148,141])]
noncomputable def stop_G7x36:=[([w7,w1,w2,w5,w504,w40,w170],[6,7,8,14,10,9,20,12,24,11,40,28,104,105,108,107,109,100,102,111]),([w7,w1,w2,w5,w505,w40,w170],[4,6,14,10,2,9,11,16,38,20,104,105,111,100,101]),([w0,w1,w147,w2,w163,w40,w170,w240],[2,14,12,17,9,10,13,23,4,63,33,5,68,7,16,0,108,105,111])]
noncomputable def stop_G7x37:=[([w506,w7,w1,w2,w5,w40,w170],[4,8,14,16,2,9,18,46,111,101,105,108]),([w209,w7,w1,w163,w5,w40,w170],[2,8,12,14,4,39,9,16,108,7,30,24,0,105,132,101]),([w169,w178,w1,w2,w5,w40,w170],[2,8,14,11,12,9,16,7,13,63,111,10,29,35,105]),([w507,w0,w1,w2,w5,w165,w40],[2,8,13,63,76,9,14,16,33,39,5,6,111,105,100]),([w148,w0,w1,w2,w5,w129,w170],[2,7,8,17,44,9,25,108,105,125]),([w169,w180,w1,w2,w5,w40,w170],[2,8,14,11,12,9,16,4,38,15,6,10,35,111,105]),([w169,w0,w1,w2,w168,w170],[2,4,8,14,11,27,9,10,48,21,16,68,111,0,30,196]),([w0,w1,w508,w5,w40,w202,w170],[2,4,9,11,16,38,10,15,27,5,21,76,33,19,105,125,0]),([w195,w509,w0,w1,w5,w40,w170],[2,4,8,9,14,16,38,3,10,27,5,11,21,12,25,105,0,125,147])]
noncomputable def stop_G7x38:=[([w286,w7,w2,w5,w40,w170],[6,7,8,14,10,12,9,18,16,22,20,13,11,102,0,104,105,101,106]),([w7,w510,w1,w2,w5,w40,w170],[6,7,12,4,9,16,33,108,102,111,101,121]),([w166,w169,w7,w1,w2,w5,w40],[8,14,12,9,16,6,39,108,4,10,105,0]),([w210,w360,w0,w1,w2,w5,w170],[2,8,10,12,14,16,9,24,111,29,109,0]),([w171,w172,w1,w201,w5,w40,w170],[6,8,14,7,10,12,68,19,25,111,4,5,60,0,108]),([w275,w0,w1,w2,w5,w40],[6,7,8,9,11,12,30,14,16,31,41,111,0,108]),([w0,w1,w2,w163,w5,w168],[6,8,9,11,14,7,30,48,12,2,41,27,21,108,0,4,10]),([w195,w0,w1,w2,w163,w5,w40,w170],[2,8,16,14,27,9,12,4,29,10,7,41,0,105,101,111,125,147]),([w166,w0,w1,w2,w5,w168],[6,8,1,9,11,2,48,68,21,33,12,27,111,0,30]),([w215,w2,w5,w165,w40,w199,w170],[4,15,27,10,2,9,7,16,8,5,33,26,12,43,105,0,141,109,122]),([w195,w0,w1,w2,w452,w5,w40,w170],[2,8,14,4,10,9,27,12,16,38,21,33,25,0,101,105,125,147])]
noncomputable def stop_G7x39:=[([w166,w7,w1,w2,w5,w40,w240],[8,1,12,6,10,48,21,19,24,29,16,111,30,32,108,0,98]),([w226,w7,w1,w2,w5,w170,w240],[8,14,9,11,12,10,48,31,16,1,111,4,6,30,0,105,131,104]),([w7,w511,w1,w2,w5,w40,w170],[4,10,6,8,14,12,21,16,19,111,9,109]),([w0,w1,w2,w419,w151,w40,w170],[2,16,38,63,9,12,4,6,111,24,122,102,106]),([w512,w0,w2,w5,w165,w40,w199,w170],[2,8,7,5,17,13,9,27,33,38,4,25,111,0,105,141]),([w0,w147,w2,w5,w204,w40,w170],[2,7,10,14,9,17,23,13,63,12,5,16,122,108,105,111]),([w166,w222,w0,w1,w2,w5,w40,w170],[2,8,14,17,9,19,10,7,105,109,108]),([w166,w0,w1,w233,w2,w5,w40,w170],[2,8,14,17,9,12,10,7,105,109,108]),([w166,w195,w0,w1,w2,w5,w40,w170],[2,8,14,16,12,9,27,10,29,32,4,7,105,111])]
noncomputable def stop_G7x40:=[([w7,w372,w238,w2,w5,w40,w170],[12,24,11,14,6,9,20,38,34,104,22,105,102,115]),([w148,w12,w7,w1,w2,w5,w40,w170],[6,7,9,10,16,49,24,5,19,1,108,0,102,96,116,105]),([w166,w12,w7,w1,w2,w5,w40,w170],[16,19,9,6,10,39,49,33,4,7,1,32,108,102,96,105]),([w285,w12,w7,w1,w2,w5,w40,w170],[4,10,34,7,19,12,11,33,21,16,1,111,102,96,116,109]),([w12,w0,w1,w2,w5,w168,w40,w170],[2,10,48,31,33,63,21,68,1,0,108,153,111,101,100]),([w12,w0,w1,w2,w5,w40,w206,w170],[2,7,16,33,31,63,53,4,9,1,0,111,108,148,105,101,100]),([w146,w0,w1,w304,w2,w5,w170],[2,13,16,24,66,63,9,17,19,108,122,149,111]),([w513,w0,w1,w2,w5,w416,w40,w170],[2,7,11,15,12,5,9,29,10,31,101,105,111]),([w514,w0,w1,w2,w5,w417,w40,w170],[2,6,11,16,7,9,19,14,5,10,105,111]),([w253,w0,w1,w2,w5,w168,w40,w170],[2,10,11,9,21,33,76,14,15,44,8,108,111,149]),([w515,w0,w1,w2,w5,w40,w206,w170],[2,7,11,15,16,9,33,53,31,8,10,111,108,149])]
noncomputable def stop_G7x41:=[([w7,w1,w2,w5,w516,w40,w170],[6,13,7,24,9,11,18,19,22,25,28,111,102,101,117]),([w7,w1,w2,w5,w305,w40,w170],[4,7,14,10,2,9,11,18,5,39,51,122,8,102,111,105]),([w169,w7,w1,w2,w40,w170,w240],[8,12,14,31,4,16,13,19,111,30,32,109,0,98]),([w0,w1,w2,w186,w40,w170,w240],[2,14,16,17,10,4,7,9,63,19,1,65,30,105,137,0,193,108,122]),([w166,w0,w2,w5,w165,w40,w199],[2,27,8,14,9,16,68,33,7,3,39,5,4,25,43,105,0,108,111]),([w195,w284,w0,w1,w2,w5,w40,w170],[2,8,14,12,16,9,38,29,27,4,105,108]),([w195,w248,w0,w1,w2,w5,w40,w170],[2,8,9,14,27,4,10,16,38,25,5,12,33,29,0,105,101])]
noncomputable def stop_G7x42:=[([w169,w0,w1,w228,w2,w5,w40],[2,16,1,7,6,12,8,9,111,10,109,105,149]),([w189,w1,w2,w5,w40,w170,w240],[2,12,17,11,10,31,25,68,21,19,105,4,6,30,0,137,131,112,102]),([w146,w0,w1,w2,w5,w168,w170,w240],[2,8,14,16,63,10,25,3,31,19,1,9,12,30,83,0,111,108,105,140]),([w0,w2,w5,w40,w199,w170,w517],[2,4,8,5,33,27,9,79,111,11,78,7,122,141,102]),([w357,w0,w1,w2,w5,w40,w170,w240],[2,8,11,14,17,10,16,31,21,68,1,4,12,30,29,0,198,111,105,137]),([w0,w2,w5,w40,w199,w170,w240],[2,8,11,16,14,10,21,31,3,5,9,111,4,41,0,105,108,141,239,122]),([w167,w0,w1,w2,w5,w40,w170,w240],[2,8,5,1,48,10,31,27,68,21,11,30,4,29,83,0,240,111,101,138]),([w167,w0,w1,w2,w5,w168,w170,w240],[2,8,1,48,68,31,27,21,33,10,0,11,12,16,30,83,111,196,240]),([w256,w0,w1,w2,w5,w168,w170,w240],[2,8,1,48,68,11,31,21,33,15,12,16,30,27,83,0,111,105,104])]
noncomputable def stop_G7x43:=[([w286,w7,w2,w5,w113,w40,w170],[6,12,7,20,19,29,105,22,104,102,106]),([w7,w1,w11,w2,w5,w40,w170],[6,7,16,9,33,111,101,108,102,100]),([w7,w1,w2,w5,w40,w170,w302],[4,10,16,2,9,11,6,49,111,0,101,102,116]),([w7,w1,w2,w5,w40,w170,w333],[13,5,24,2,9,11,21,18,16,111,102,0,101,108,120]),([w7,w1,w2,w5,w40,w170,w518],[4,12,10,2,9,18,6,16,20,19,13,29,108,102,101,121]),([w7,w1,w2,w163,w5,w40,w240],[8,12,9,14,6,48,21,39,16,108,4,10,0,105]),([w216,w1,w2,w5,w40,w170,w240],[2,8,12,27,1,21,63,24,31,48,33,19,4,6,30,111,0,125,101,104]),([w210,w0,w1,w147,w2,w5,w170],[2,6,7,8,10,5,9,14,17,13,63,23,4,108,0,125,105,111]),([w248,w0,w1,w2,w279,w5,w40,w170],[2,8,14,7,10,16,4,48,5,9,27,6,19,33,0,105,108,147,122]),([w148,w0,w1,w519,w2,w5,w40,w170],[7,8,9,1,34,29,75,10,16,5,38,44,12,33,42,105,108]),([w148,w0,w1,w227,w2,w5,w40,w170],[2,7,44,11,9,29,14,16,5,33,105,111,108])]
noncomputable def stop_G7x44:=[([w169,w7,w1,w4,w2,w5,w40,w170],[12,20,5,11,4,7,9,22,1,13,21,6,8,10,2,26,27,32,101,102]),([w0,w1,w2,w131,w5,w168,w40,w170],[2,21,68,33,14,63,23,31,8,5,0,108,140,101]),([w0,w1,w2,w131,w5,w40,w206,w170],[2,5,7,63,1,9,23,16,31,4,8,111,105,108,125,101]),([w242,w0,w1,w2,w5,w416,w40,w170],[2,7,11,29,15,9,16,14,12,75,51,31,4,8,111,105,149,108]),([w242,w0,w1,w2,w5,w417,w40,w170],[2,6,11,9,68,80,12,75,16,122,0,111,108,105,109]),([w0,w1,w2,w5,w165,w40,w370,w170],[2,8,11,9,13,14,27,33,5,17,88,111,0,125]),([w195,w0,w1,w2,w201,w5,w165,w170],[2,8,14,7,10,16,9,5,12,27,19,43,4,25,28,0,105,111]),([w251,w0,w2,w5,w271,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111])]
noncomputable def stop_G7x45:=[([w7,w520,w1,w2,w5,w40,w170],[6,8,14,7,10,11,2,9,18,25,111,16,4,104,100,101,107]),([w7,w521,w1,w2,w5,w40,w170],[4,10,6,7,18,19,16,11,104,25,2,3,12,105,0,101,102,100]),([w0,w13,w2,w5,w165,w40,w199,w170],[2,8,9,27,4,16,38,23,5,10,0,108,105,111]),([w450,w222,w0,w1,w2,w5,w40,w170],[2,7,8,14,17,29,9,19,105,108,101]),([w522,w222,w0,w1,w2,w5,w40,w170],[7,8,14,9,15,25,10,34,17,109,105,101,125]),([w0,w1,w2,w5,w318,w40,w523,w170],[2,4,7,27,15,9,10,29,16,24,14,79,111,147,162,149]),([w210,w0,w2,w5,w204,w170],[2,4,6,7,8,14,11,12,9,10,16,108,0,111])]
noncomputable def stop_G7x46:=[([w372,w1,w2,w5,w40,w170,w403],[4,8,11,12,16,14,24,40,111,104,99]),([w7,w1,w455,w2,w5,w40,w170],[10,4,5,2,9,11,21,18,16,111,102,105,96]),([w210,w0,w1,w2,w131,w5,w170],[2,4,21,5,14,63,9,23,108,8,136,0,111]),([w524,w0,w1,w309,w2,w5,w40,w170],[4,9,10,63,1,8,27,34,7,6,12,122,148,101]),([w23,w0,w1,w5,w129,w40,w170,w517],[2,8,14,4,6,46,9,15,19,3,101,105,108,125,111]),([w23,w0,w2,w5,w204,w40,w170],[2,6,7,8,14,12,9,19,108,13,105]),([w248,w0,w1,w2,w40,w206,w170],[2,8,27,3,14,7,10,9,16,4,48,53,5,13,33,105,0,108,111,231]),([w0,w1,w2,w163,w168,w40,w170],[2,8,15,14,10,30,4,9,27,33,13,68,111,7,0,109]),([w0,w1,w2,w163,w40,w206,w170],[2,8,16,14,4,33,9,13,5,53,111,10,7,0,105,108]),([w0,w1,w2,w5,w168,w40,w298,w170],[2,10,11,48,21,9,15,33,68,27,14,30,111,0,153]),([w0,w1,w2,w452,w40,w206,w170],[2,8,14,4,7,16,10,33,5,38,13,53,0,105,25,108])]
noncomputable def stop_G7x47:=[([w7,w525,w2,w5,w113,w40,w170],[7,12,8,14,20,29,19,105,2,104,101,102,106]),([w526,w7,w1,w2,w5,w40,w170],[12,6,7,10,4,19,20,11,105,2,29,3,24,104,96,102]),([w7,w1,w13,w2,w5,w165,w40,w170],[8,2,9,4,14,16,38,5,23,10,0,108,105,111,100,101]),([w285,w23,w7,w1,w2,w5,w40,w170],[8,14,9,4,19,34,46,12,6,10,111,105,109,100,101]),([w7,w2,w5,w165,w40,w199,w170],[4,10,2,11,8,14,9,7,16,20,33,5,12,43,0,105,141,122,109]),([w148,w261,w0,w2,w5,w40,w170],[2,7,6,9,10,16,5,108,12,105,125]),([w166,w261,w0,w2,w5,w40,w170],[2,12,9,5,10,29,6,16,108,7,13,35,105]),([w285,w261,w0,w2,w5,w40,w170],[8,14,10,63,13,27,7,12,19,21,11,153,16,125,106,102]),([w0,w1,w2,w334,w5,w40,w170,w240],[2,8,16,17,14,31,10,25,63,19,1,9,12,30,4,29,0,137,198,105]),([w0,w265,w2,w163,w5,w40,w170],[2,12,14,4,9,16,13,111,10,38,30,0,109,152,125,102,115,101]),([w248,w0,w1,w243,w2,w5,w40,w170],[2,27,7,9,3,10,4,16,53,108,105,111]),([w209,w0,w5,w204,w40,w170],[2,4,6,7,8,14,11,12,16,13,111,0,108]),([w284,w248,w0,w1,w2,w40,w170],[2,8,27,9,14,7,16,53,5,111,0,105,108])]
noncomputable def stop_G7x48:=[([w169,w7,w458,w1,w2,w40,w170],[8,14,12,7,11,16,2,31,35,18,111,6,9,24,105]),([w248,w12,w0,w1,w2,w5,w40,w170],[2,9,7,10,16,63,68,1,33,0,108,111,149,105,101,100]),([w0,w1,w2,w5,w527,w40,w170],[2,4,16,38,63,29,5,9,111,122,102]),([w0,w1,w287,w2,w5,w305,w40,w170],[2,4,14,9,10,11,15,5,13,38,109,0,111,163,142]),([w178,w1,w2,w5,w40,w170,w240],[2,8,11,12,14,15,9,48,10,5,21,31,33,13,29,30,105,0,137,106,102,125]),([w180,w1,w2,w5,w40,w170,w240],[2,8,11,16,14,15,9,67,24,48,33,5,4,6,30,111,0,115,125,102,101]),([w182,w1,w2,w5,w40,w170,w240],[2,8,11,1,48,68,31,21,33,3,111,6,30,13,0,137,105,125])]
noncomputable def stop_G7x49:=[([w7,w306,w1,w2,w5,w165,w170],[4,8,33,14,19,7,20,16,9,11,40,10,43,109,114,105,101,98,102,104]),([w365,w7,w2,w5,w165,w40,w170],[4,10,2,9,11,8,7,16,20,5,33,19,43,105,0,141,144,101,109,102]),([w0,w1,w2,w5,w528,w40,w170],[2,8,27,24,28,14,63,9,105,101,109,102,100]),([w0,w1,w2,w5,w529,w40,w170],[2,33,12,9,29,19,13,111,7,152,105,149]),([w0,w1,w2,w5,w530,w40,w170],[2,4,5,38,63,9,75,12,46,6,111,0,165,101,108]),([w467,w0,w1,w2,w5,w184,w40],[2,4,12,15,39,19,1,9,11,24,8,7,111,14,105]),([w0,w2,w163,w5,w165,w40,w199],[2,27,4,7,8,16,14,39,9,3,38,5,21,10,41,105,0,108,143,111]),([w330,w0,w2,w5,w165,w40,w199,w170],[2,4,7,16,15,33,9,14,64,46,8,12,5,18,0,122,141,105,148,142])]
noncomputable def stop_G7x50:=[([w7,w1,w287,w2,w201,w5,w40,w170],[8,14,2,7,9,11,10,19,12,25,20,3,6,58,0,109,105,100,101,108]),([w148,w169,w0,w1,w2,w131,w40,w170],[2,10,21,5,9,63,14,44,16,8,108,111,105]),([w146,w0,w1,w2,w5,w40,w170,w333],[2,13,1,24,21,9,63,16,17,19,14,5,0,108,111,102,100]),([w242,w0,w1,w2,w5,w129,w170],[2,4,6,16,63,10,25,17,108,8,160,147,111]),([w169,w146,w0,w1,w2,w40,w170,w240],[2,8,14,16,17,31,63,4,19,12,1,82,0,111,105,108,126]),([w0,w1,w2,w163,w416,w40,w170],[2,8,16,14,10,12,9,1,111,7,24,109,147,105,195]),([w0,w1,w2,w163,w417,w40,w170],[2,8,19,14,9,68,5,46,111,7,10,109,125,105]),([w1,w5,w255,w205,w40,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w166,w531,w0,w2,w5,w40,w170],[2,12,9,5,6,10,39,16,108,32,13,38,105]),([w285,w532,w0,w2,w5,w40,w170],[2,10,4,12,21,19,34,111,16,6,62,109])]
noncomputable def stop_G7x51:=[([w7,w1,w2,w5,w40,w170,w533],[12,6,7,10,18,11,19,24,105,29,4,15,31,104,0,96,102,107]),([w7,w1,w309,w2,w5,w40,w170],[4,10,6,1,8,7,9,49,19,22,50,25,3,101,0,116,105,111,102]),([w7,w1,w2,w5,w40,w170,w534],[4,10,8,14,16,2,20,38,31,5,111,18,101,0,108]),([w7,w1,w2,w5,w40,w170,w535],[8,10,12,14,9,11,25,19,24,48,111,6,4,30,43,131,0,101,104,102]),([w7,w536,w1,w2,w5,w40,w170],[6,8,10,12,21,11,19,24,48,105,104,111]),([w7,w1,w2,w5,w168,w170,w240],[8,14,9,11,12,10,48,2,16,1,31,0,111,30,105,131,140]),([w7,w1,w2,w5,w40,w170,w240],[8,12,14,9,7,10,16,31,111,4,30,105,0,131,101,124,102]),([w7,w1,w2,w5,w40,w537,w170],[4,10,7,6,16,19,11,20,105,9,27,104,96,100]),([w0,w1,w309,w2,w5,w40,w170,w240],[2,63,8,14,27,19,7,10,31,53,4,9,5,0,152,101,111,122]),([w0,w1,w2,w5,w129,w40,w170,w240],[8,9,17,1,7,19,25,31,4,105,108,0,125,101,109]),([w0,w1,w2,w5,w129,w40,w170,w344],[2,4,8,63,14,9,19,17,46,25,1,7,27,82,0,111,105,101,172])]
noncomputable def stop_G7x52:=[([w7,w538,w1,w2,w5,w40,w170],[8,14,10,4,12,2,9,11,16,18,111,6,105]),([w284,w23,w0,w1,w2,w40,w170],[2,7,6,8,14,12,9,19,108,10,105])]
noncomputable def stop_G7x53:=[([w7,w1,w4,w2,w201,w5,w40,w170],[6,18,10,12,25,24,11,9,28,21,8,16,22,2,26,27,104,101,102]),([w7,w1,w4,w2,w5,w165,w40,w170],[4,10,18,7,16,9,11,22,21,5,33,8,12,2,26,27,104,101,102]),([w297,w148,w7,w1,w2,w5,w40,w170],[8,2,9,7,44,16,29,5,105,111,125,108,101]),([w0,w1,w2,w5,w539,w40,w170],[2,7,6,63,19,1,8,9,27,105,10,122,101,150]),([w210,w12,w0,w1,w2,w5,w170],[2,4,6,7,19,9,10,63,108,1,0,153,101]),([w0,w1,w2,w5,w540,w40,w170],[2,4,12,1,9,39,8,33,16,108,105,111,100,101,149]),([w23,w0,w1,w2,w40,w206,w170],[7,8,14,9,16,46,63,53,5,38,31,105,30,60,108,193,100,192]),([w541,w222,w0,w1,w2,w5,w40,w170],[4,7,9,10,11,29,17,34,14,101,109,125]),([w360,w0,w2,w5,w204,w40,w170],[2,8,10,12,14,16,9,46,111,29,109,102]),([w171,w172,w1,w5,w40,w170],[6,7,8,14,10,4,5,9,18,101,111,227])]
noncomputable def stop_G7x54:=[([w169,w7,w1,w2,w113,w40,w170],[8,12,14,4,7,10,11,19,9,13,35,105,2,6,32,110,109,101]),([w7,w1,w2,w5,w426,w40,w170],[19,39,9,11,24,20,21,12,22,105,111,0,102,101,98,100]),([w7,w1,w2,w5,w129,w40,w170],[4,10,6,8,14,7,2,20,19,9,25,101,105,108,111]),([w7,w1,w2,w5,w390,w40,w170],[7,8,14,2,9,29,111,105,101,126]),([w7,w1,w2,w5,w318,w40,w170],[7,8,14,10,4,2,9,16,29,101,125,111,105]),([w1,w2,w5,w164,w40,w170],[6,7,8,9,10,11,12,14,2,18,19,24,0,111,104,107,128,127]),([w171,w1,w2,w201,w5,w40,w170],[6,8,14,7,10,12,19,24,25,111,16,60,108,0,101,129,127,107]),([w172,w7,w1,w201,w5,w40,w170],[6,8,14,7,10,12,19,24,25,111,5,60,0,108,125,101]),([w7,w1,w2,w5,w542,w40,w170],[8,14,10,4,16,6,40,29,5,108,7,62,105,0,125,101]),([w210,w7,w1,w2,w163,w5,w170],[8,14,9,12,4,6,16,39,0,108,7,10,30,105,98,136]),([w169,w7,w1,w2,w163,w5,w40],[8,12,14,9,48,21,6,16,39,108,30,32,105,96]),([w7,w1,w2,w5,w543,w40,w170],[6,7,8,10,14,9,16,33,5,108,12,105,101,102]),([w7,w1,w2,w544,w5,w40,w170],[4,10,8,14,48,21,12,34,19,111,16,109]),([w195,w7,w1,w5,w165,w40,w170],[2,9,8,10,14,11,33,7,16,20,5,21,12,43,105,0,125,101,109]),([w7,w1,w2,w5,w545,w40,w170],[8,14,12,38,4,9,16,13,19,111,10,6,61,109,98]),([w169,w216,w1,w2,w5,w40,w170],[2,8,14,12,27,63,9,4,21,19,6,10,32,105,111]),([w15,w0,w1,w2,w186,w40,w170],[2,16,21,17,13,1,5,6,9,63,4,46,19,14,65,24,108,0,118,105]),([w411,w146,w0,w1,w2,w5,w40,w170],[2,38,4,9,79,16,19,63,5,108,122,102,111,105]),([w0,w1,w421,w2,w5,w165,w40,w170],[2,4,8,14,74,9,33,16,5,111,122,101,105]),([w172,w0,w1,w5,w40,w170],[2,4,11,12,38,9,15,46,111,101,108]),([w0,w1,w2,w5,w283,w165,w170],[2,14,13,63,16,9,24,12,7,17,28,33,105,125,108]),([w23,w0,w1,w2,w5,w168,w40,w170],[2,7,8,14,9,15,10,0,108,105,111,125,101]),([w0,w1,w2,w5,w40,w370,w170],[2,8,14,11,5,13,9,17,33,27,111,88,125]),([w0,w339,w2,w5,w165,w40,w199,w170],[2,4,10,15,9,8,16,21,5,33,12,14,18,71,0,122,141,105,148,101]),([w285,w0,w2,w5,w165,w199,w170],[2,4,15,33,8,14,27,9,16,5,12,111,105,0,163]),([w195,w0,w1,w2,w5,w40,w206,w170],[2,8,14,16,38,27,9,33,25,5,31,4,29,41,0,105,125,101,108])]
noncomputable def stop_G7x55:=[([w7,w1,w201,w5,w247,w40,w170],[6,8,7,14,9,10,19,11,18,25,111,16,125,0,130,128,101]),([w7,w2,w163,w5,w204,w40,w170],[12,8,14,9,4,6,16,39,108,0,7,10,30,105,96,102,122]),([w7,w1,w5,w165,w40,w202,w170],[4,14,10,2,9,7,16,11,20,33,3,19,105,0,125,145,101,122]),([w0,w1,w488,w2,w5,w40,w170],[2,4,27,1,7,19,53,8,5,22,109,12,142,105,122,149]),([w148,w169,w12,w0,w1,w2,w40,w170],[2,9,7,10,16,13,63,1,108,0,111,105]),([w546,w0,w1,w2,w5,w40,w170],[2,6,15,13,1,8,16,25,9,46,19,18,122,101,111,100,99,105]),([w547,w0,w1,w2,w5,w40,w170],[2,8,13,21,5,17,1,19,9,63,46,108,122,111,118,102,105]),([w548,w0,w1,w2,w5,w40,w170],[2,4,17,39,1,9,10,8,38,76,111,20,101]),([w0,w13,w2,w5,w40,w199,w170],[8,9,16,38,4,11,5,23,7,111,86,152,0,105,122]),([w549,w0,w1,w2,w5,w40,w170],[2,8,12,13,29,14,16,9,6,108,4,30,105,102]),([w210,w0,w1,w2,w5,w151,w170],[2,7,8,12,14,29,16,9,6,108,4,0,105]),([w0,w1,w2,w5,w129,w550,w40,w170],[2,4,7,63,6,9,24,25,14,108,160,101,102]),([w23,w210,w0,w1,w2,w5,w170],[2,6,7,8,14,12,9,19,108,13,105]),([w436,w0,w1,w2,w5,w40,w170],[2,4,7,6,8,12,9,19,46,51,13,111,109]),([w169,w189,w1,w2,w5,w40,w170],[2,12,17,9,63,4,25,21,19,13,105,6,10,32,109,126,112,102]),([w146,w0,w1,w2,w5,w168,w170],[2,8,14,10,16,25,17,67,63,9,68,0,30,140,108,111,196,105,147,153]),([w0,w1,w287,w2,w5,w168,w170],[2,8,14,10,19,7,11,68,31,111,38,41,0,105,101,196]),([w210,w0,w1,w2,w5,w205,w170],[2,4,8,12,39,10,16,9,111,0,136,108]),([w209,w0,w1,w2,w5,w271,w170],[2,4,6,8,14,12,16,13,9,39,108,30,0,111]),([w357,w0,w1,w2,w5,w40,w170],[2,4,8,14,11,21,10,17,70,9,16,19,34,15,101,111,105]),([w167,w0,w1,w2,w5,w168,w170],[2,8,14,10,48,9,27,12,68,5,21,38,0,33,76,30,83,138,111,140,105,153,242]),([w256,w0,w1,w2,w5,w168,w170],[2,8,14,10,21,11,16,9,19,15,25,68,17,33,7,0,30,27,83,140,111,105,242,153]),([w169,w0,w1,w214,w2,w5,w40,w170],[2,8,14,16,12,9,27,4,48,32,10,29,105,111]),([w169,w0,w2,w5,w40,w199,w170],[2,8,14,16,27,9,3,4,21,5,111,32,10,105,108]),([w0,w1,w508,w2,w5,w40,w199,w170],[2,4,10,9,11,15,21,16,5,33,27,122,105,142,101,210]),([w0,w508,w2,w5,w40,w199,w170],[2,4,8,14,11,9,12,33,38,15,5,21,16,48,0,105,109,220,248]),([w0,w1,w2,w452,w5,w40,w202,w170],[2,8,14,4,7,6,10,16,5,27,9,33,48,0,105,145,122,108,136]),([w284,w0,w1,w2,w5,w40,w202,w170],[2,7,6,8,14,5,19,9,27,4,105,108]),([w248,w0,w1,w2,w5,w40,w202,w170],[2,8,14,4,7,10,48,9,27,16,5,33,19,6,0,105,145,122,108])]
noncomputable def stop_G7x56:=[([w1,w2,w163,w5,w270,w40,w170],[8,12,14,9,4,6,16,39,108,0,10,30,38,105,133,99]),([w0,w1,w2,w5,w200,w551,w40,w170],[2,4,10,11,19,9,5,14,7,111,109]),([w1,w2,w5,w184,w552,w40,w170],[8,12,46,14,2,6,16,9,109,88,147,105,111,102]),([w0,w1,w2,w5,w184,w274,w40,w170],[2,4,12,63,5,46,9,8,16,111,101,166,102]),([w0,w2,w5,w184,w274,w40,w170],[2,4,12,3,5,6,8,14,46,9,13,16,81,105,0,101,109,111,166,185,102]),([w146,w1,w2,w5,w255,w40,w170],[4,8,14,39,68,17,16,63,19,6,108,147,105,111]),([w0,w1,w231,w2,w5,w168,w40,w170],[2,10,14,48,9,21,33,11,23,15,30,27,5,0,100,147]),([w0,w1,w235,w2,w5,w40,w206,w170],[7,8,9,16,14,33,5,38,31,3,23,30,60,4,29,0,105,198,100,111])]
noncomputable def stop_G7x57:=[([w7,w1,w147,w2,w163,w5,w40,w170],[8,2,4,6,9,12,18,14,13,29,5,23,7,10,16,3,11,30,57,0,101,104,122]),([w148,w7,w1,w2,w201,w5,w170],[6,25,8,14,9,12,16,19,5,111,105,0,98]),([w166,w7,w1,w2,w5,w165,w40],[8,14,9,10,16,6,7,39,33,5,108,4,12,25,105,98]),([w285,w7,w1,w2,w5,w165,w170],[4,8,33,14,34,12,16,19,5,111,105,98]),([w1,w2,w5,w129,w273,w40,w170],[4,7,8,14,63,46,2,19,17,9,25,147,0,108,105]),([w209,w360,w0,w1,w5,w40,w170],[8,12,24,14,6,16,111,10,109,0,147]),([w251,w0,w5,w205,w40,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w0,w1,w2,w163,w165,w40,w240],[2,8,7,33,16,4,30,14,13,5,9,41,105,12,32,108,0]),([w365,w509,w0,w2,w5,w40,w170],[2,4,7,8,16,10,9,5,105,27,28,29,144,0,142,108,147])]
noncomputable def stop_G7x58:=[([w15,w7,w1,w2,w5,w165,w40,w170],[2,11,9,18,21,5,13,1,7,16,53,6,4,0,111,105,102,101,118]),([w7,w1,w2,w5,w184,w40,w170],[8,19,46,14,2,11,6,12,9,105,101,109,111,102]),([w248,w0,w1,w2,w131,w5,w40,w170],[2,10,21,5,9,63,14,68,16,8,44,33,111,105,125,108,101,102]),([w146,w399,w1,w2,w5,w40,w170],[6,46,8,14,65,15,16,25,19,17,108,147,111,105]),([w146,w400,w1,w2,w5,w40,w170],[2,4,10,39,8,14,38,9,15,16,19,17,11,147,122,111,105]),([w0,w1,w2,w5,w129,w184,w40,w170],[4,8,15,14,6,19,46,88,11,0,147,105,111,101,125]),([w0,w1,w2,w5,w40,w553,w170],[2,7,6,8,14,16,46,63,76,9,33,5,105,101,111,100,148,190]),([w222,w0,w1,w2,w5,w416,w40,w170],[7,8,9,1,29,3,10,31,78,105,0,195,111,101]),([w0,w2,w5,w165,w40,w199,w170,w517],[2,4,8,33,5,9,27,79,7,48,111,0,105,141]),([w0,w1,w2,w201,w5,w165,w202,w170],[2,8,14,7,10,16,19,5,27,9,12,43,60,4,6,0,105,111,140]),([w1,w2,w5,w255,w271,w170],[2,4,6,8,14,11,12,9,16,13,39,108,30,0,111]),([w0,w1,w339,w2,w5,w165,w40,w170],[2,4,10,9,15,16,21,5,33,12,18,122,148,101,141,105])]
noncomputable def stop_G7x59:=[([w7,w1,w4,w2,w5,w40,w170,w240],[12,20,7,10,11,24,5,22,1,31,21,4,6,8,2,26,27,30,0,101,102,103]),([w7,w1,w2,w201,w5,w113,w40,w170],[7,8,14,18,12,9,29,19,10,25,16,0,108,104,101,109]),([w166,w7,w306,w1,w2,w5,w40,w170],[8,14,20,6,10,19,29,7,2,3,109,105,104]),([w7,w1,w2,w201,w5,w164,w40,w170],[6,8,7,14,11,10,19,18,25,0,127,111,104,105]),([w0,w1,w2,w5,w184,w40,w246],[2,4,15,5,12,11,38,46,6,147,8,111,0,166,108]),([w412,w0,w1,w5,w40,w170],[2,9,12,5,14,38,23,6,108,111,100]),([w178,w1,w2,w201,w5,w40,w170],[7,8,14,10,12,25,68,19,29,111,16,125,147,106]),([w178,w1,w2,w5,w165,w40,w170],[2,10,11,9,7,16,15,33,5,21,13,105,12,125,147,102]),([w0,w2,w5,w204,w151,w40,w170],[2,7,8,12,14,29,16,9,6,108,4,105,102]),([w369,w0,w1,w2,w5,w40,w170],[2,4,8,14,19,63,66,17,9,46,70,48,13,16,7,109,101,172,149,105,178]),([w0,w1,w2,w5,w440,w170],[2,4,7,8,14,63,27,9,29,46,111,101]),([w294,w0,w1,w2,w5,w40,w170],[2,4,6,7,8,14,63,9,12,46,3,28,109,136,105,101,149,111,186]),([w512,w0,w2,w5,w40,w199,w170],[2,7,8,5,11,13,17,9,33,111,88,4,122,105,141,102]),([w554,w0,w1,w2,w5,w40,w170],[2,16,17,9,63,19,4,7,29,13,109,6,10,126,105,149,108]),([w407,w0,w1,w2,w5,w40,w170],[2,8,11,29,15,38,14,9,10,16,5,24,34,12,4,105,101,195,149,100,206]),([w555,w0,w1,w2,w5,w40,w170],[2,7,8,14,10,11,19,15,9,5,111,41,0,105,100,161]),([w180,w1,w2,w201,w5,w40,w170],[6,8,14,9,11,12,80,24,19,38,111,16,125,0,147,104]),([w180,w1,w2,w5,w165,w40,w170],[2,4,11,9,10,15,38,16,67,5,33,105,12,125,147,102]),([w360,w0,w1,w2,w5,w168,w40,w170],[2,8,68,14,33,38,11,80,15,7,30,0,111,105,108,125,101]),([w172,w1,w5,w310,w40,w170],[7,8,14,10,11,19,108,60,147,111]),([w556,w1,w2,w201,w5,w40,w170],[6,8,14,7,12,68,19,10,25,111,16,125,147,128]),([w0,w1,w2,w5,w168,w170],[2,8,14,10,11,12,25,9,27,68,111,30,0,140,196,138]),([w557,w0,w1,w2,w5,w40,w170],[2,10,12,15,9,27,38,24,108,105,101,102]),([w0,w2,w5,w204,w205,w40,w170],[2,4,8,14,12,39,10,16,9,111,122,0,102]),([w208,w209,w1,w163,w5,w40,w170],[8,12,14,4,6,9,16,39,0,108,7,30,24,105,101]),([w0,w1,w227,w2,w5,w168,w40,w170],[2,8,14,10,21,11,31,68,3,38,30,0,198,111,137,101]),([w361,w0,w1,w2,w5,w168,w40,w170],[2,8,48,68,1,21,33,11,31,3,30,0,140,111,196,101]),([w248,w0,w1,w2,w5,w168,w40,w170],[2,8,15,9,27,14,48,111,0,105,108,196]),([w169,w0,w1,w2,w543,w40,w170],[2,8,9,14,13,16,5,111,105,108]),([w509,w0,w2,w5,w40,w199,w170],[2,4,7,8,14,11,10,15,9,105,12,27,25,0,122,141,101,102]),([w558,w1,w2,w5,w165,w40,w170],[2,4,8,27,9,10,14,7,16,5,33,105,19,125,145,102,147]),([w0,w1,w342,w2,w165,w40,w170],[2,10,14,15,9,27,7,33,108,19,125,0,105])]
noncomputable def stop_G7x60:=[([w166,w7,w1,w147,w2,w5,w40,w170],[8,14,2,9,6,10,12,18,5,20,29,23,33,4,7,16,3,11,32,57,101,125]),([w7,w1,w2,w5,w165,w40,w199,w170],[4,10,2,11,9,20,7,16,33,12,0,141,122,105]),([w0,w1,w228,w2,w5,w40,w240],[9,16,63,1,8,7,27,6,12,31,25,111,4,29,0,105,101]),([w0,w1,w2,w332,w559,w5,w40,w170],[2,10,16,17,4,9,63,19,14,5,3,7,105,113]),([w0,w1,w5,w205,w165,w40,w170],[2,4,14,15,9,27,33,111,125,0,105]),([w248,w210,w0,w1,w2,w5,w170],[2,8,15,9,27,14,4,10,16,5,111,6,0,105,136]),([w0,w1,w5,w345,w165,w40,w170],[2,10,27,9,7,16,33,5,108,12,105,0,125])]
noncomputable def stop_G7x61:=[([w458,w1,w2,w5,w113,w40,w170],[7,8,12,20,16,14,29,2,22,105,104,101,102]),([w148,w7,w1,w2,w5,w40,w170,w246],[9,11,18,7,14,16,5,4,108,0,105,111,102]),([w7,w1,w2,w163,w5,w165,w40],[8,4,38,6,16,9,14,39,21,5,108,10,12,30,105,0,98]),([w0,w287,w2,w5,w40,w199,w170],[2,4,8,14,16,10,9,7,5,25,105,78,0,214,109,111,122,216,143]),([w556,w1,w201,w5,w247,w40,w170],[7,8,14,25,10,12,11,68,19,111,16,125,0,128,108,130,147]),([w209,w210,w0,w1,w5,w170],[2,4,6,7,8,14,11,12,16,13,111,0,108]),([w0,w2,w560,w5,w165,w40,w170],[2,4,8,15,27,9,10,16,21,5,33,105,12,43,141,122,109,101,254])]
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))))) (BN (BN (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BL stop_G7x17) (BL stop_G7x18))) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BN (BL stop_G7x21) (BL stop_G7x22)))) (BN (BN (BN (BL stop_G7x23) (BL stop_G7x24)) (BL stop_G7x25)) (BN (BN (BL stop_G7x26) (BL stop_G7x27)) (BN (BL stop_G7x28) (BL stop_G7x29)))))) (BN (BN (BN (BN (BN (BL stop_G7x30) (BL stop_G7x31)) (BN (BL stop_G7x32) (BL stop_G7x33))) (BN (BN (BL stop_G7x34) (BL stop_G7x35)) (BN (BL stop_G7x36) (BL stop_G7x37)))) (BN (BN (BN (BL stop_G7x38) (BL stop_G7x39)) (BN (BL stop_G7x40) (BL stop_G7x41))) (BN (BN (BL stop_G7x42) (BL stop_G7x43)) (BN (BL stop_G7x44) (BL stop_G7x45))))) (BN (BN (BN (BN (BL stop_G7x46) (BL stop_G7x47)) (BN (BL stop_G7x48) (BL stop_G7x49))) (BN (BN (BL stop_G7x50) (BL stop_G7x51)) (BN (BL stop_G7x52) (BL stop_G7x53)))) (BN (BN (BN (BL stop_G7x54) (BL stop_G7x55)) (BN (BL stop_G7x56) (BL stop_G7x57))) (BN (BN (BL stop_G7x58) (BL stop_G7x59)) (BN (BL stop_G7x60) (BL stop_G7x61)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x38 : K true stop_T stop_t 6 stop_D6 stop_G7x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x39 : K true stop_T stop_t 6 stop_D6 stop_G7x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x40 : K true stop_T stop_t 6 stop_D6 stop_G7x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x41 : K true stop_T stop_t 6 stop_D6 stop_G7x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x42 : K true stop_T stop_t 6 stop_D6 stop_G7x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x43 : K true stop_T stop_t 6 stop_D6 stop_G7x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x44 : K true stop_T stop_t 6 stop_D6 stop_G7x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x45 : K true stop_T stop_t 6 stop_D6 stop_G7x45 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x46 : K true stop_T stop_t 6 stop_D6 stop_G7x46 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x47 : K true stop_T stop_t 6 stop_D6 stop_G7x47 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x48 : K true stop_T stop_t 6 stop_D6 stop_G7x48 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x49 : K true stop_T stop_t 6 stop_D6 stop_G7x49 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x50 : K true stop_T stop_t 6 stop_D6 stop_G7x50 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x51 : K true stop_T stop_t 6 stop_D6 stop_G7x51 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x52 : K true stop_T stop_t 6 stop_D6 stop_G7x52 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x53 : K true stop_T stop_t 6 stop_D6 stop_G7x53 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x54 : K true stop_T stop_t 6 stop_D6 stop_G7x54 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x55 : K true stop_T stop_t 6 stop_D6 stop_G7x55 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x56 : K true stop_T stop_t 6 stop_D6 stop_G7x56 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x57 : K true stop_T stop_t 6 stop_D6 stop_G7x57 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x58 : K true stop_T stop_t 6 stop_D6 stop_G7x58 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x59 : K true stop_T stop_t 6 stop_D6 stop_G7x59 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x60 : K true stop_T stop_t 6 stop_D6 stop_G7x60 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x61 : K true stop_T stop_t 6 stop_D6 stop_G7x61 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x23) (LL stop_B stop_W stop_I6 stop_C7x24)) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)) (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29)))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LL stop_B stop_W stop_I6 stop_C7x31)) (LN (LL stop_B stop_W stop_I6 stop_C7x32) (LL stop_B stop_W stop_I6 stop_C7x33))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x34) (LL stop_B stop_W stop_I6 stop_C7x35)) (LN (LL stop_B stop_W stop_I6 stop_C7x36) (LL stop_B stop_W stop_I6 stop_C7x37)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x38) (LL stop_B stop_W stop_I6 stop_C7x39)) (LN (LL stop_B stop_W stop_I6 stop_C7x40) (LL stop_B stop_W stop_I6 stop_C7x41))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x42) (LL stop_B stop_W stop_I6 stop_C7x43)) (LN (LL stop_B stop_W stop_I6 stop_C7x44) (LL stop_B stop_W stop_I6 stop_C7x45))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x46) (LL stop_B stop_W stop_I6 stop_C7x47)) (LN (LL stop_B stop_W stop_I6 stop_C7x48) (LL stop_B stop_W stop_I6 stop_C7x49))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x50) (LL stop_B stop_W stop_I6 stop_C7x51)) (LN (LL stop_B stop_W stop_I6 stop_C7x52) (LL stop_B stop_W stop_I6 stop_C7x53)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x54) (LL stop_B stop_W stop_I6 stop_C7x55)) (LN (LL stop_B stop_W stop_I6 stop_C7x56) (LL stop_B stop_W stop_I6 stop_C7x57))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x58) (LL stop_B stop_W stop_I6 stop_C7x59)) (LN (LL stop_B stop_W stop_I6 stop_C7x60) (LL stop_B stop_W stop_I6 stop_C7x61)))))))
noncomputable def stop_G8x0:=[([w0,w1,w2,w5,w154,w40,w170],[2,7,16,63,29,27,33,9,12,22,106,0,105,149,111,101,151,150,152]),([w15,w0,w1,w147,w2,w5,w40,w170],[2,21,13,5,63,9,12,46,108,8,16,122,0,101,149,125,147]),([w23,w0,w1,w2,w5,w40,w170,w240],[2,8,12,14,7,15,9,19,46,1,31,111,4,10,41,0,105,108,101,100,172])]
noncomputable def stop_G8x1:=[([w561,w0,w1,w2,w5,w40,w170],[2,10,14,27,16,9,63,23,13,21,111,100,0,125]),([w427,w0,w1,w2,w5,w40,w170],[2,11,12,14,8,13,46,9,16,6,108,29,7,0,111,100,101]),([w0,w1,w147,w2,w5,w40,w170,w240],[2,8,7,10,12,17,31,1,48,63,5,33,68,23,3,14,0,9,13,30,108,105,125,101,196,153,137,197,122]),([w297,w360,w0,w1,w5,w40,w170],[2,8,13,24,9,14,27,3,79,81,11,93,111,7,100,0])]
noncomputable def stop_G8x2:=[([w562,w0,w1,w2,w5,w40,w170],[2,14,16,9,11,4,23,46,111,15,38,86,13,101,108]),([w507,w0,w1,w2,w5,w40,w170],[2,8,14,10,16,63,76,9,13,29,111,0,100,170]),([w563,w0,w1,w2,w5,w40,w170],[2,6,7,14,9,63,4,12,17,46,101,19,11,172,0,105,125,96,149,111]),([w564,w0,w1,w2,w5,w40,w170],[2,8,10,7,12,63,13,23,34,111,6,11,16,101,162]),([w297,w0,w1,w2,w5,w40,w170],[2,4,8,16,9,14,10,17,7,13,111,11,20,100,162,96,149]),([w0,w1,w2,w451,w5,w40,w170],[2,7,6,8,14,16,79,13,5,9,111,88,0,108,147,100,96,99]),([w169,w360,w0,w1,w2,w5,w40,w170],[2,8,12,14,16,4,9,38,13,111,6,10,7,35,0,109,100,101]),([w0,w1,w2,w452,w5,w40,w170],[2,8,11,14,6,7,10,12,16,68,111,25,33,0,108,96,100,149,99,101]),([w432,w0,w1,w2,w5,w40,w170],[2,8,14,11,6,7,12,68,33,19,111,16,25,4,0,108,100,96,99,101]),([w565,w148,w0,w1,w2,w5,w40,w170],[2,6,8,7,9,44,16,10,5,29,108,13,19,42,0,105,172]),([w248,w0,w1,w2,w5,w40,w170],[2,8,11,9,14,7,10,16,4,27,5,48,0,108,105,111,229,200,149,100,147,196,96]),([w474,w148,w0,w1,w2,w5,w40,w170],[8,9,11,7,44,34,16,10,5,38,108,12,33,42,105,0,200,125]),([w166,w0,w1,w2,w5,w40,w170],[2,8,14,11,12,9,15,16,6,10,39,24,108,4,7,32,0,111,100,101]),([w0,w1,w2,w163,w5,w271,w170],[2,8,11,14,12,4,6,9,16,13,39,108,0,30,25,33,111,125,236]),([w210,w0,w1,w2,w5,w170],[2,4,6,7,8,14,11,12,15,9,10,16,0,111,108,237]),([w0,w1,w227,w2,w5,w40,w170],[2,4,8,14,16,48,10,70,11,31,3,9,21,101,0,111,198,100,204]),([w284,w0,w1,w2,w5,w40,w170],[2,7,8,14,11,12,9,15,16,33,38,108,4,0,111,100,101]),([w0,w1,w2,w453,w5,w40,w170],[2,8,11,12,21,9,15,14,4,19,13,38,108,10,16,42,111,0,96,100,149,101,237])]
noncomputable def stop_G8x3:=[([w297,w23,w0,w1,w5,w40,w170],[2,9,8,14,15,7,4,17,29,46,27,63,111,88,81,101,0,100,172]),([w0,w1,w2,w566,w5,w40,w170],[2,7,8,10,11,9,15,14,13,5,108,100,0,111,96,149]),([w0,w1,w2,w567,w5,w40,w170],[2,8,14,10,11,5,9,7,13,15,111,100,0,108]),([w0,w1,w2,w332,w5,w40,w170],[2,8,14,10,16,17,9,63,19,13,25,70,0,105,100,161,113,149,99,108]),([w146,w0,w1,w2,w163,w5,w40,w170],[2,8,14,4,39,16,17,9,63,19,108,0,10,12,30,132,112,126,97,105,111]),([w0,w1,w287,w2,w163,w5,w40,w170],[2,8,19,14,4,9,5,29,13,111,7,10,6,41,0,109,101,100,161,147]),([w0,w2,w5,w204,w40,w170],[2,4,6,7,8,14,11,12,15,9,10,16,0,111,108,234,149]),([w209,w0,w1,w2,w163,w5,w40,w170],[2,8,12,14,4,6,16,13,9,39,108,0,7,30,24,111,132,101,147])]
noncomputable def stop_G8x4:=[([w0,w1,w2,w217,w5,w40,w170],[2,4,14,21,27,9,63,23,5,10,28,3,101,12,0,125,108]),([w0,w1,w2,w5,w468,w40,w170],[2,6,11,12,5,4,9,39,33,22,108,16,0,149,111,96,105,100,101]),([w23,w0,w1,w2,w5,w40,w170],[2,6,8,14,19,9,15,38,4,46,101,18,0,111,105,100,97]),([w449,w0,w1,w2,w5,w40,w170],[2,4,8,14,11,38,9,15,46,16,17,108,0,101,125,111]),([w568,w0,w1,w2,w5,w40,w170],[2,8,14,19,9,15,4,29,11,38,46,101,6,10,0,105,111,172]),([w569,w0,w1,w2,w5,w40,w170],[2,8,14,10,12,17,63,5,13,6,9,80,11,125,101,105,0,122,99,96,149,108]),([w450,w0,w1,w2,w5,w40,w170],[2,7,6,8,14,11,16,15,9,10,111,0,108,101,100]),([w222,w0,w1,w2,w5,w40,w170],[2,4,7,8,14,11,10,17,29,9,19,34,0,15,101,109,161,125,207,149,108]),([w148,w0,w1,w2,w5,w40,w170,w517],[2,8,14,6,27,9,5,24,38,79,44,111,7,78,0,125,108,105]),([w360,w0,w1,w2,w5,w40,w170,w240],[2,8,12,11,68,14,15,31,33,38,80,1,111,0,4,6,7,30,137,125,108]),([w172,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,10,19,4,5,9,101,0,111,172,226,100,99]),([w0,w1,w2,w201,w5,w165,w170],[2,8,11,14,12,7,10,16,9,27,5,68,19,38,111,0,43,60,97,105]),([w148,w0,w1,w2,w5,w40,w170,w240],[2,8,11,7,9,16,44,5,31,111,33,108,0,105,200,125]),([w0,w1,w227,w2,w5,w40,w170,w240],[2,8,12,14,10,21,11,31,16,68,3,1,111,0,4,30,29,137,198]),([w361,w0,w1,w2,w5,w40,w170,w240],[2,8,12,1,48,68,11,21,33,31,3,111,6,30,13,0,137,125,196,101]),([w195,w0,w1,w2,w5,w40,w170],[2,4,8,14,12,38,10,9,29,16,27,101,0,11,162,100,108])]
noncomputable def stop_G8x5:=[([w0,w1,w228,w2,w5,w40,w170],[2,4,16,63,10,27,6,9,12,22,115,0,105,149,111,101,109,150,156]),([w0,w1,w304,w2,w5,w40,w170],[2,6,11,13,24,9,15,21,5,108,0,149,111,96,100,101,122]),([w0,w1,w428,w2,w5,w40,w170],[2,4,11,12,10,17,5,6,9,22,108,29,16,149,0,96,105,111,100,101]),([w0,w1,w570,w2,w5,w40,w170],[2,8,16,14,4,11,9,15,46,111,38,10,0,101,108,96,97,149,99]),([w169,w0,w1,w147,w2,w5,w40,w170],[2,8,9,14,17,12,63,5,7,13,4,48,23,32,0,108,105,126,101,153,200,125,201,122,196]),([w0,w1,w233,w2,w5,w40,w170],[2,6,7,8,14,10,11,15,9,12,125,0,16,17,157,109,122,147,97,149,108])]
noncomputable def stop_G8x6:=[([w7,w372,w1,w2,w5,w40,w170],[8,10,12,14,11,16,24,6,20,9,38,34,0,101,2,104,105,99,102,109,115,98,100,96]),([w242,w0,w1,w287,w2,w5,w40,w170],[2,4,10,9,11,7,16,14,29,15,51,75,101,78,0,111,125,105,108,149,161]),([w467,w0,w1,w287,w2,w5,w40,w170],[2,10,12,9,19,1,24,39,8,16,111,14,38,21,85,109,149]),([w0,w1,w2,w163,w40,w170,w240],[2,8,11,12,14,4,10,15,30,68,9,13,16,41,33,111,0,7,108]),([w0,w1,w2,w5,w165,w40,w202,w170],[2,4,8,14,7,16,10,9,27,5,33,0,125,19,255,105,145,162,122,108,148])]
noncomputable def stop_G8x7:=[([w0,w1,w2,w5,w64,w151,w40,w170],[2,6,12,7,19,8,9,13,23,29,108,14,46,33,73,105,102]),([w297,w0,w1,w2,w5,w318,w40,w170],[2,4,8,9,1,7,79,10,13,111,81,3,38,162,147]),([w297,w0,w1,w2,w5,w165,w40,w170],[2,4,8,9,27,16,14,79,7,13,5,33,1,111,81,0,125,162,105,147]),([w360,w0,w1,w2,w201,w5,w40,w170],[2,8,14,6,11,12,68,80,19,9,38,111,0,16,7,125,115]),([w360,w0,w1,w2,w5,w165,w40,w170],[2,4,14,11,9,16,68,15,38,33,105,0,12,17,81,7,125,159,97,141,122,115,101,148]),([w0,w1,w2,w163,w5,w165,w40,w170],[2,8,27,4,9,16,14,5,0,111,10,105,108,200,141,125,132]),([w166,w0,w1,w2,w5,w165,w40,w170],[2,8,27,9,14,10,16,33,5,111,32,4,105,0,108,196,124]),([w0,w1,w2,w452,w5,w165,w40,w170],[2,8,27,4,9,14,10,7,16,5,38,0,108,12,33,105,141,200,125]),([w284,w0,w1,w2,w5,w165,w40,w170],[2,8,27,9,14,7,16,33,5,111,4,0,105,108,196]),([w248,w0,w1,w2,w5,w165,w40,w170],[2,8,15,9,27,4,14,10,7,16,5,38,0,105,33,43,111,108,141,125,148,259])]
noncomputable def stop_G8x8:=[([w360,w0,w1,w2,w5,w64,w40,w170],[2,12,6,11,9,13,8,46,16,111,7,14,4,73,122,102]),([w0,w1,w2,w201,w5,w151,w40,w170],[2,7,8,14,12,63,29,19,10,9,48,111,0,16,24,125,106]),([w23,w0,w1,w2,w5,w184,w40,w170],[2,8,12,14,4,15,6,19,9,46,105,88,13,0,101,176,111,147]),([w0,w1,w2,w201,w5,w247,w40,w170],[2,6,8,7,14,12,68,19,25,111,0,16,125,128,101])]
noncomputable def stop_G8x9:=[([w12,w7,w1,w2,w5,w40,w170],[4,6,7,16,10,19,2,9,11,49,33,0,50,102,100,96,116]),([w242,w7,w1,w2,w5,w40,w170],[4,10,6,7,2,9,18,12,54,16,102,20,0,98,96,101,121,108]),([w467,w7,w1,w2,w5,w40,w170],[4,19,10,2,9,11,20,7,39,24,102,14,0,105,96,122,101,111,98,100]),([w23,w0,w1,w2,w5,w64,w40,w170],[2,6,7,16,9,19,15,8,46,23,108,14,13,18,101,111,149]),([w0,w429,w1,w2,w5,w40,w170],[2,11,12,39,9,15,24,38,16,33,111,108,0,149,96,100,101])]
noncomputable def stop_G8x10:=[([w146,w0,w1,w2,w5,w40,w170,w246],[2,4,10,15,16,39,9,38,79,19,63,122,0,8,5,112,102,163,111,100,108]),([w0,w1,w287,w2,w5,w40,w170,w246],[2,4,16,10,9,11,15,19,14,39,5,7,111,0,101,109,115,149,163,147]),([w261,w0,w2,w5,w40,w170],[2,7,8,14,10,12,63,27,9,16,13,29,0,149,100,106,102,125]),([w23,w0,w1,w2,w5,w129,w40,w170],[2,6,8,14,7,4,15,9,19,46,63,25,101,88,0,108,105,111,147,125]),([w23,w0,w1,w2,w201,w5,w40,w170],[2,6,8,14,7,12,63,9,19,46,25,111,16,172,0,125,101,100,147]),([w23,w0,w1,w2,w5,w165,w40,w170],[2,8,9,14,63,4,7,16,46,5,38,0,105,12,88,108,101,172,125,189,100,148,165]),([w172,w0,w1,w2,w201,w5,w40,w170],[2,6,8,14,7,10,12,68,19,25,111,0,5,60,108,125,101,147]),([w195,w0,w1,w2,w5,w165,w40,w170],[2,4,8,9,14,10,27,16,38,5,21,0,33,76,12,162,105,256,125,101,108,148]),([w0,w1,w2,w5,w165,w40,w206,w170],[2,8,11,14,7,16,9,33,27,5,38,31,0,53,105,4,196,108,111,125,148,258])]
noncomputable def stop_G8x11:=[([w0,w1,w147,w2,w5,w64,w40,w170],[2,9,15,12,13,8,46,5,23,28,108,14,16,18,122,101,149])]
noncomputable def stop_G8x12:=[([w450,w0,w1,w287,w2,w5,w40,w170],[2,8,14,19,9,11,7,15,29,10,105,6,111,0,101,108,204]),([w222,w0,w1,w287,w2,w5,w40,w170],[2,10,14,7,11,9,15,29,19,34,109,17,78,38,101,0,105,161,111])]
noncomputable def stop_G8x13:=[([w7,w1,w147,w2,w5,w40,w170],[4,6,7,8,10,14,2,9,12,18,5,101,16,3,0,125,98]),([w297,w7,w1,w2,w5,w40,w170],[8,10,16,14,2,9,13,7,29,1,101,0,11,111,100,125]),([w148,w7,w1,w2,w5,w40,w170],[6,7,8,14,2,9,11,20,10,16,24,44,5,0,108,12,105,98,101,125,102]),([w166,w7,w1,w2,w5,w40,w170],[8,14,12,2,9,11,16,18,6,10,39,24,0,19,33,111,4,7,32,105,101,108,124,98,102]),([w285,w7,w1,w2,w5,w40,w170],[4,10,8,14,9,11,12,38,18,34,21,19,0,111,16,98,109,101,125,102]),([w0,w14,w1,w2,w5,w40,w170],[2,6,16,13,46,15,9,21,101,18,0,111,149,108,96,100,99]),([w0,w1,w2,w5,w151,w165,w40,w170],[2,7,16,10,63,9,33,5,15,21,13,0,105,4,11,12,86,125,141,106,170,122,148]),([w148,w169,w0,w1,w2,w5,w40,w170],[2,8,9,14,7,16,5,44,111,10,105,108,200]),([w248,w169,w0,w1,w2,w5,w40,w170],[2,8,15,9,27,14,16,4,48,5,111,32,10,0,105,108,126])]
noncomputable def stop_G8x14:=[([w12,w0,w1,w2,w5,w40,w170,w240],[2,19,10,48,63,31,5,33,21,68,111,0,4,1,30,153,101,108,100,149,150]),([w15,w0,w1,w2,w5,w151,w40,w170],[2,21,5,12,15,39,9,63,13,108,8,118,0,111,106,101,102]),([w242,w0,w1,w2,w5,w40,w170,w517],[2,4,10,6,27,9,12,16,76,111,7,11,8,20,78,122,0,108,102]),([w242,w0,w1,w2,w5,w40,w170,w240],[2,11,7,10,31,12,1,33,16,38,9,24,108,4,5,8,55,153,0,149,101,121]),([w1,w2,w163,w5,w255,w40,w170],[8,11,12,14,2,4,6,9,16,13,39,108,0,7,30,68,111,96,147]),([w209,w0,w1,w5,w40,w170],[2,6,7,8,14,11,16,13,24,15,9,111,0,101,108,235])]
noncomputable def stop_G8x15:=[([w0,w1,w2,w5,w418,w40,w170],[2,11,12,13,46,6,9,16,27,4,22,108,29,149,0,111,96,100,101]),([w23,w15,w0,w1,w2,w5,w40,w170],[2,6,16,7,15,9,19,63,46,5,21,108,8,101,111,149,106,147]),([w0,w1,w2,w5,w283,w40,w170],[2,7,8,14,13,24,63,9,12,17,28,125,0,108,100,171,122,149,147,111]),([w0,w1,w2,w5,w40,w170,w355],[2,4,8,14,16,63,27,9,46,6,111,0,101,124,172]),([w0,w1,w2,w5,w40,w170,w571],[2,8,10,11,16,9,17,14,13,7,111,88,100,0,108,96,149]),([w0,w1,w2,w5,w143,w40,w170],[2,7,12,14,17,63,29,13,16,9,33,125,105,101,0,122,99,96,149,111]),([w0,w1,w2,w5,w40,w170,w572],[2,8,10,16,63,9,14,13,111,100,162,112,149]),([w0,w1,w287,w2,w5,w416,w40,w170],[2,8,19,14,7,15,9,10,12,29,1,31,105,78,38,0,101,195,111]),([w0,w1,w2,w5,w464,w40,w170],[2,4,6,7,8,27,9,15,14,66,13,10,79,125,111,0,97,149,99]),([w0,w1,w2,w201,w163,w40,w170],[2,8,11,14,10,6,12,4,68,9,13,19,29,111,7,16,30,0,108,97]),([w0,w1,w2,w5,w40,w170,w420],[2,8,14,10,11,12,9,15,6,16,68,29,108,7,4,61,0,111,97,100,101]),([w0,w1,w2,w5,w168,w40,w170],[2,8,14,10,11,48,9,21,15,68,27,0,111,30,196,241,100,149,147,108,200]),([w0,w1,w2,w5,w40,w206,w170],[2,7,8,14,11,16,15,33,31,5,38,9,0,53,111,30,60,196,105,108,258,100,149,101,200,241])]
noncomputable def stop_G8x16:=[([w7,w1,w2,w5,w40,w170,w246],[4,10,16,2,11,7,18,9,5,39,20,102,0,8,111,96,122,101,98,99,100]),([w0,w1,w2,w5,w165,w40,w170,w246],[2,4,11,9,10,15,16,5,7,27,33,111,8,0,148,108,141,122,101,125]),([w297,w0,w1,w5,w151,w40,w170],[2,8,9,7,29,10,13,27,14,63,79,111,4,11,100,170,106]),([w169,w0,w1,w2,w5,w151,w40,w170],[2,8,12,14,16,7,9,63,13,111,4,10,35,0,105,108,100,101]),([w23,w169,w0,w1,w2,w5,w40,w170],[2,8,14,12,9,15,7,4,19,111,46,13,32,105,0,108,101,100]),([w0,w1,w2,w5,w416,w40,w170],[2,7,8,11,16,15,29,1,10,12,31,9,14,0,111,78,105,101,195,137,204,149,100]),([w0,w1,w2,w5,w417,w40,w170],[2,6,7,8,14,11,16,15,9,19,68,46,0,111,100,105,125,147,149,184]),([w148,w169,w0,w1,w2,w40,w170],[2,8,11,9,14,4,16,7,10,13,48,68,5,44,111,61,0,108,105,200,232]),([w0,w1,w163,w5,w205,w40,w170],[2,8,12,14,11,4,6,9,16,13,39,108,0,10,30,38,111,133]),([w166,w169,w0,w1,w2,w40,w170],[2,8,14,11,12,9,16,15,10,32,4,68,13,35,111,0,7,108]),([w568,w169,w0,w1,w2,w5,w40,w170],[2,8,14,12,9,16,4,48,13,19,111,32,24,29,109,0,100]),([w573,w169,w0,w1,w2,w5,w40,w170],[2,8,12,14,16,9,4,48,13,111,32,6,10,0,109,101])]
noncomputable def stop_G8x17:=[([w23,w7,w1,w2,w5,w40,w170],[6,7,8,14,19,2,9,4,46,101,0,11,15,105,100,123]),([w7,w1,w2,w163,w5,w40,w170],[8,12,14,2,11,4,6,9,16,0,18,39,19,13,111,7,10,30,109,101,132,98,105,102,96,99,100,108]),([w148,w0,w1,w287,w2,w5,w40,w170],[2,8,9,14,11,7,10,16,29,68,5,44,105,78,0,161,111,101,125,213,108,152,214]),([w166,w0,w1,w287,w2,w5,w40,w170],[2,8,14,19,9,5,11,10,15,29,68,111,4,7,6,32,0,105,108]),([w285,w0,w1,w287,w2,w5,w40,w170],[2,4,8,14,10,19,34,12,7,111,16,109,125,161]),([w166,w0,w1,w574,w2,w5,w40,w170],[2,8,14,12,9,6,10,68,19,39,108,32,4,7,105,100]),([w285,w0,w1,w479,w2,w5,w40,w170],[2,4,8,14,10,12,21,19,34,38,111,5,25,62,109,100])]
noncomputable def stop_G8x18:=[([w0,w1,w2,w131,w5,w40,w170,w240],[2,5,14,63,21,68,31,33,23,1,111,4,8,30,0,137,108,101,125]),([w360,w15,w0,w1,w2,w5,w40,w170],[2,5,12,11,15,13,46,9,111,8,21,0,122,115,102,100]),([w0,w575,w1,w2,w5,w40,w170],[2,4,16,39,10,9,17,38,111,76,20,101,0,149,96,167]),([w0,w415,w1,w2,w5,w40,w170],[2,4,11,14,39,10,19,9,38,22,111,28,1,167,0,149,100,101]),([w166,w146,w0,w1,w2,w5,w40,w170],[2,8,14,10,39,16,17,9,63,19,108,4,12,32,0,124,137,105,111])]
noncomputable def stop_G8x19:=[([w0,w1,w2,w131,w201,w5,w40,w170],[2,6,12,24,14,27,21,23,9,63,28,25,111,8,5,125,0,147,96]),([w0,w1,w2,w131,w5,w165,w40,w170],[2,4,10,9,27,21,5,63,33,125,8,0,141,148,111,105,101,108]),([w146,w467,w0,w1,w2,w5,w40,w170],[2,4,16,17,9,63,19,39,24,38,122,12,14,112,0,102,111,167,105,108]),([w0,w1,w2,w5,w151,w40,w170,w240],[2,8,12,7,63,1,16,9,10,33,31,14,0,111,13,24,30,137,108,170]),([w285,w148,w0,w1,w2,w5,w170],[2,8,11,14,12,10,7,16,9,5,19,68,38,111,44,42,62,0,108,105,97]),([w285,w0,w1,w2,w163,w5,w40],[2,8,11,14,4,12,7,6,13,19,38,39,34,21,108,10,16,30,25,0,111,97]),([w166,w285,w0,w1,w2,w5,w40],[2,8,14,11,6,12,68,7,33,19,38,39,34,108,16,4,61,0,111,97])]
noncomputable def stop_G8x20:=[([w7,w306,w1,w2,w5,w40,w170],[4,10,6,8,14,7,18,19,9,20,25,40,0,98,101,109,102,104,112]),([w169,w0,w1,w2,w131,w5,w40,w170],[2,5,4,21,14,63,9,23,111,8,10,32,0,126,108,101]),([w0,w1,w2,w419,w5,w40,w170],[2,16,39,63,9,4,5,38,111,0,108,149,96,100,101]),([w251,w0,w2,w163,w5,w40,w170],[2,11,12,8,14,4,6,9,16,13,39,108,0,30,21,24,111,96,149,101])]
noncomputable def stop_G8x21:=[([w7,w1,w2,w5,w40,w170,w403],[4,10,8,14,12,11,16,20,6,2,38,40,0,111,9,101,104,99,105,102,98,100]),([w576,w0,w1,w2,w5,w40,w170],[2,6,8,14,12,27,63,9,21,4,24,101,0,105,111,100,97]),([w169,w12,w0,w1,w2,w5,w40,w170],[2,19,9,63,5,4,48,13,21,111,0,10,1,32,153,108,101,149,100]),([w169,w242,w0,w1,w2,w5,w40,w170],[2,11,9,4,7,12,1,16,13,38,108,10,5,8,55,153,0,149,101,121]),([w0,w1,w287,w5,w40,w170,w517],[2,4,14,16,10,9,19,11,15,17,78,92,27,111,7,0,109,100]),([w0,w265,w2,w5,w40,w170],[2,4,6,8,14,11,12,9,10,15,16,38,27,0,100,102,115,149,125]),([w0,w1,w2,w5,w168,w40,w170,w240],[2,8,11,1,48,10,31,15,21,68,27,0,111,30,196,137,108])]
noncomputable def stop_G8x22:=[([w12,w0,w1,w2,w201,w5,w40,w170],[2,6,7,10,19,63,12,68,25,111,16,1,0,152,101,102,100,150]),([w12,w0,w1,w2,w5,w165,w40,w170],[2,4,9,63,7,16,27,33,5,10,38,0,148,1,141,150,111,105,101,100,108]),([w467,w0,w1,w2,w5,w165,w40,w170],[2,4,15,9,27,16,1,33,38,8,5,111,14,21,84,105,149,122,101])]
noncomputable def stop_G8x23:=[([w23,w0,w1,w2,w5,w40,w170,w246],[2,5,4,15,9,19,38,46,63,111,8,10,0,101,165,108,147]),([w1,w2,w5,w310,w40,w170],[2,6,7,8,14,10,11,16,15,9,13,111,0,147,224,99])]
noncomputable def stop_G8x24:=[([w23,w0,w1,w13,w5,w40,w170],[2,9,6,14,16,38,23,17,111,108,100,101]),([w365,w0,w2,w5,w165,w40,w170],[2,4,11,9,8,14,10,27,16,7,5,33,38,0,108,105,111,141,252,101,163])]
noncomputable def stop_G8x25:=[([w7,w1,w2,w5,w113,w40,w170],[6,8,12,7,14,18,16,10,9,20,19,29,0,101,2,104,102,105,99,107,106,100,96]),([w169,w7,w1,w2,w5,w40,w170],[8,14,12,2,9,11,16,20,4,48,21,13,0,19,111,6,10,32,105,101,109,126,98,102]),([w0,w1,w309,w2,w5,w40,w170],[2,4,7,63,10,27,9,19,25,22,0,112,150,152,149,122,101,111]),([w0,w1,w147,w2,w5,w40,w170,w246],[2,4,10,9,15,5,38,12,63,122,8,16,101,0,108,149,96,163,125,147]),([w0,w1,w421,w2,w5,w40,w170],[2,4,16,39,10,74,9,38,75,101,0,111,149,96,122,100,163,99]),([w0,w1,w2,w5,w426,w40,w170],[2,11,12,39,15,24,21,9,16,33,22,111,38,0,149,108,96,100,101]),([w0,w1,w13,w2,w5,w165,w40,w170],[2,8,9,11,4,16,38,14,5,27,7,23,0,108,86,111,125,105,101]),([w0,w1,w2,w5,w129,w40,w170],[2,4,7,8,14,63,19,46,9,17,25,0,108,172,174,125,101,149,111,99]),([w0,w1,w2,w5,w186,w40,w170],[2,6,7,8,14,16,17,9,63,19,4,65,0,108,100,105,172,149,99,111]),([w297,w0,w1,w287,w5,w40,w170],[2,9,4,8,14,10,11,15,7,17,29,27,111,101,100]),([w0,w1,w2,w577,w5,w40,w170],[2,8,11,12,38,9,14,16,4,108,15,100,111,96,149]),([w0,w1,w2,w5,w390,w40,w170],[2,7,8,14,16,27,9,15,29,13,79,111,0,147,126,162]),([w0,w1,w2,w5,w318,w40,w170],[2,4,7,8,14,27,9,10,15,29,16,79,0,111,162,147,125,149,219]),([w0,w1,w201,w5,w247,w40,w170],[2,7,8,14,11,25,10,12,68,19,111,16,13,60,0,108,128,172]),([w0,w1,w2,w5,w542,w40,w170],[8,14,9,10,11,16,17,4,6,40,5,108,29,62,0,111,105,200,100,101]),([w0,w1,w2,w5,w543,w40,w170],[2,6,7,8,11,68,15,9,14,33,16,5,108,0,111,105,96,97,100,149,101]),([w0,w1,w2,w544,w5,w40,w170],[2,4,8,14,11,48,10,12,21,9,19,34,111,16,0,200,100,101]),([w169,w0,w1,w2,w5,w165,w40,w170],[2,8,27,9,14,4,16,21,5,111,32,10,0,105,200,108,126]),([w0,w1,w508,w2,w5,w165,w40,w170],[2,4,8,9,11,33,16,38,15,5,10,21,105,0,12,43,125,101,109,141,162,148,253]),([w0,w1,w2,w5,w545,w40,w170],[2,8,14,11,12,21,9,16,4,13,38,111,10,6,61,200,0,100,101])]
noncomputable def stop_G8x26:=[([w360,w0,w1,w2,w5,w40,w170,w246],[2,4,5,12,11,15,24,9,111,8,122,0,115,102,101]),([w148,w0,w1,w2,w5,w40,w170,w246],[2,11,15,9,39,10,16,38,5,24,111,0,8,108,149,122,152,101,125]),([w0,w1,w2,w5,w200,w40,w170],[2,4,8,14,11,16,9,10,19,39,3,70,0,111,100,109,147,105,149,170]),([w0,w1,w2,w5,w184,w40,w170],[2,4,8,12,63,14,6,16,9,46,0,111,88,81,109,101,184,132,149,172,105,96,100,99]),([w512,w0,w1,w2,w5,w165,w40,w170],[2,8,14,7,5,11,13,9,17,33,27,111,0,88,4,125,105,141]),([w0,w1,w287,w2,w201,w5,w40,w170],[2,8,14,7,11,9,10,19,68,12,29,25,111,16,0,161,101,125,100,147]),([w0,w1,w287,w2,w5,w165,w40,w170],[2,4,8,9,14,10,11,16,7,5,21,33,105,78,0,161,111,125,101,215,100,148,214]),([w509,w0,w1,w2,w5,w165,w40,w170],[2,4,14,11,9,10,7,15,16,33,0,105,27,19,125,142,141,161,122,148])]
noncomputable def stop_G8x27:=[([w0,w1,w2,w578,w5,w40,w170],[2,14,63,7,16,9,23,111,108,100]),([w146,w0,w1,w2,w5,w64,w40,w170],[2,25,15,16,9,13,8,19,17,46,23,108,12,14,4,18,73,122,0,102,111,105]),([w0,w1,w287,w2,w5,w64,w40,w170],[2,12,9,11,7,13,19,8,29,15,10,51,111,6,14,4,73,105,0,149,108]),([w15,w0,w1,w2,w5,w165,w40,w170],[2,11,9,15,21,16,46,5,38,53,27,108,0,111,148,141,101,118,105,125]),([w0,w1,w13,w5,w151,w40,w170],[2,12,14,38,9,16,23,11,108,4,111,0,100]),([w0,w1,w5,w247,w40,w170],[2,6,7,8,10,11,16,15,9,14,13,68,111,100,170]),([w172,w0,w1,w201,w5,w40,w170],[2,6,8,14,7,11,10,12,68,19,25,111,4,5,60,0,108,100,226]),([w0,w1,w5,w205,w40,w170],[2,4,8,14,11,16,38,70,15,9,10,13,111,100,0,108]),([w444,w0,w1,w2,w5,w165,w40,w170],[2,4,15,9,76,8,14,33,16,7,5,10,105,43,0,141,111,122,149,108,125,163])]
noncomputable def stop_G8x28:=[([w15,w7,w1,w2,w5,w40,w170],[6,5,21,2,11,18,9,10,13,102,0,8,111,96,101,118,108,98,99]),([w0,w1,w65,w2,w5,w40,w170],[2,16,13,38,9,108,20,101,111,149,96]),([w0,w1,w455,w2,w5,w40,w170],[2,8,11,16,13,9,46,21,15,1,5,111,0,108,149,96,100,101])]
noncomputable def stop_G8x29:=[([w178,w1,w2,w5,w40,w170],[2,7,8,14,10,11,12,9,16,13,20,29,63,0,100,99,106,102,125]),([w23,w512,w0,w1,w5,w40,w170],[2,6,7,8,14,16,9,19,15,63,111,4,0,108,100,172]),([w180,w1,w2,w5,w40,w170],[2,4,6,8,14,11,12,9,10,15,16,38,20,0,99,100,115,102,125]),([w148,w0,w1,w2,w201,w5,w170],[2,6,8,11,25,14,12,10,16,19,68,5,7,111,108,0,97]),([w0,w1,w2,w163,w5,w165,w40],[2,8,11,4,7,6,16,9,14,13,5,39,38,27,21,108,0,10,30,97,111,105]),([w166,w0,w1,w2,w5,w165,w40],[2,8,11,9,14,16,68,33,6,7,5,39,27,38,108,4,0,196,111,105]),([w285,w0,w1,w2,w5,w165,w170],[2,4,8,11,14,27,33,9,12,16,7,5,19,38,111,0,97,105])]
noncomputable def stop_G8x30:=[([w7,w1,w13,w2,w5,w40,w170],[6,8,16,14,2,9,38,4,46,23,101,18,0,111,100,108,98]),([w0,w579,w1,w2,w5,w40,w170],[2,4,12,38,10,9,75,16,108,76,54,101,0,149,96,111]),([w23,w0,w1,w2,w163,w5,w40,w170],[2,8,12,14,6,9,19,4,39,108,7,46,13,41,0,105,101,100,172,147]),([w166,w23,w0,w1,w2,w5,w40,w170],[2,8,14,12,9,6,19,46,39,108,4,7,10,32,105,0]),([w285,w23,w0,w1,w2,w5,w40,w170],[2,8,14,4,63,7,12,9,46,19,34,111,0,16,172,125,101,100]),([w166,w0,w1,w147,w2,w5,w40,w170],[2,8,9,14,17,12,63,5,6,33,68,39,23,108,13,32,0,124,101,125,105,111,196]),([w210,w0,w1,w2,w163,w5,w170],[2,8,11,14,12,4,6,9,16,13,39,108,0,7,10,30,111,97,237]),([w169,w0,w1,w2,w163,w5,w40],[2,8,11,12,14,9,7,16,4,6,48,13,39,21,108,30,32,0,111,96])]
noncomputable def stop_G8x31:=[([w0,w1,w2,w5,w40,w170,w534],[2,4,8,14,11,5,17,46,31,38,111,9,86,0,137,101,108]),([w23,w148,w0,w1,w2,w5,w40,w170],[2,6,7,8,9,44,16,46,5,108,12,10,105,0,172,100]),([w0,w1,w2,w5,w40,w170,w580],[2,8,14,10,63,5,9,4,19,111,7,125]),([w0,w1,w147,w2,w163,w5,w40,w170],[2,8,6,13,12,17,9,14,63,5,4,39,23,108,0,7,10,30,101,125,132,105,111,147]),([w0,w1,w2,w5,w40,w170,w535],[2,8,10,11,12,9,14,25,68,19,111,6,4,30,43,48,0,196,96,100,149,101]),([w0,w1,w2,w5,w168,w170,w240],[2,8,11,1,12,48,68,27,31,33,21,16,111,0,30,196])]
noncomputable def stop_G8x32:=[([w146,w0,w1,w2,w5,w40,w170,w240],[2,8,14,10,25,16,17,67,63,31,19,68,1,3,0,9,12,30,137,108,196,111,105,122,147,126,153]),([w0,w1,w287,w2,w5,w40,w170,w240],[2,8,19,14,10,11,31,15,5,68,7,1,111,4,29,38,41,0,105,161,101,100,108]),([w297,w148,w0,w1,w2,w5,w40,w170],[2,8,9,27,7,10,16,44,29,79,5,24,111,81,0,125,108,105,147,162]),([w148,w360,w0,w1,w2,w5,w40,w170],[2,44,6,11,9,15,16,68,38,5,105,12,17,81,7,0,125,108,122,115,152]),([w166,w360,w0,w1,w2,w5,w40,w170],[2,8,12,14,16,9,11,10,15,6,68,111,4,38,29,35,0,105,108]),([w285,w360,w0,w1,w2,w5,w40,w170],[2,4,8,14,68,11,12,19,38,34,111,16,125,0,161]),([w563,w148,w0,w1,w2,w5,w40,w170],[2,6,7,8,9,44,16,10,5,108,12,42,105,0,125]),([w248,w148,w0,w1,w2,w5,w40,w170],[2,8,27,9,7,10,16,44,5,38,108,4,42,105,0,111,125,196])]
noncomputable def stop_G8x33:=[([w7,w1,w287,w2,w5,w40,w170],[4,10,8,14,19,2,9,7,29,101,20,3,0,105,100,109,98]),([w23,w0,w1,w5,w40,w170,w517],[2,8,14,12,9,4,6,46,38,15,17,19,63,111,3,0,125,101,172]),([w360,w0,w1,w2,w163,w5,w40,w170],[2,8,12,4,14,16,9,6,13,111,0,10,38,29,30,109,125,115,101,184]),([w166,w0,w1,w2,w581,w5,w40,w170],[2,8,12,14,16,6,10,9,68,39,108,32,13,38,0,105,101]),([w285,w0,w1,w2,w582,w5,w40,w170],[2,8,10,14,12,21,19,38,24,34,111,16,6,62,109,0,101])]
noncomputable def stop_G8x34:=[([w7,w1,w4,w2,w5,w40,w170],[4,10,6,12,7,18,9,16,22,20,101,0,8,102,103,96]),([w7,w458,w1,w2,w5,w40,w170],[6,7,8,14,12,11,16,18,10,2,31,0,111,9,101,104,99,102,98,100,105]),([w242,w0,w1,w2,w5,w151,w40,w170],[2,29,12,1,33,63,9,16,13,108,4,8,55,122,0,102,111]),([w467,w0,w1,w2,w5,w151,w40,w170],[2,12,15,33,9,39,1,16,38,8,111,4,14,6,18,84,122,102]),([w0,w2,w163,w5,w204,w40,w170],[2,11,12,8,14,4,6,9,16,13,39,108,0,7,10,30,111,96,234]),([w0,w1,w2,w5,w165,w40,w199,w170],[2,4,11,7,16,9,10,15,5,27,33,0,141,43,148,108,111,122,105,125]),([w0,w2,w5,w165,w40,w199,w170],[2,4,11,8,14,9,10,7,15,16,27,5,0,33,38,12,105,163,141,247,148])]
noncomputable def stop_G8x35:=[([w12,w0,w1,w2,w163,w5,w40,w170],[2,19,4,6,63,9,5,39,13,108,7,10,1,30,0,153,101,102,100,150]),([w148,w0,w1,w2,w163,w40,w170],[2,8,11,6,16,9,10,14,4,68,13,5,29,108,30,33,0,111,200,105]),([w166,w0,w1,w2,w163,w40,w170],[2,8,11,12,14,9,10,16,4,6,68,13,39,33,108,30,32,0,111,96])]
noncomputable def stop_G8x36:=[([w148,w12,w0,w1,w2,w5,w40,w170],[2,6,7,9,63,10,16,68,5,108,0,1,152,111,101,149,150,100,105]),([w166,w12,w0,w1,w2,w5,w40,w170],[2,19,9,63,5,6,10,39,33,68,108,4,7,1,32,0,153,101,149,100]),([w285,w12,w0,w1,w2,w5,w40,w170],[2,4,10,9,63,19,21,12,38,33,34,111,16,1,0,150,101,153,100,149]),([w297,w242,w0,w1,w2,w5,w40,w170],[2,4,9,27,7,16,13,29,79,76,111,6,11,81,101,162,149,108]),([w360,w242,w0,w1,w2,w5,w40,w170],[2,4,6,11,9,12,14,68,15,16,80,51,75,122,55,81,0,111,102,108,109,101,105]),([w360,w467,w0,w1,w2,w5,w40,w170],[2,10,12,1,9,16,24,38,8,111,14,39,6,84,109,102]),([w148,w467,w0,w1,w2,w5,w40,w170],[2,9,10,16,38,1,8,24,5,111,4,14,108,105,149]),([w169,w0,w1,w2,w40,w170,w240],[2,8,11,12,14,9,4,15,10,48,16,13,68,21,111,0,30,32,196,109])]
noncomputable def stop_G8x37:=[([w0,w1,w2,w5,w40,w170,w302],[2,4,16,63,9,10,27,6,111,0,149,101,155,96,150]),([w0,w1,w2,w5,w40,w170,w333],[2,11,16,13,24,9,15,21,5,111,0,149,108,96,100,101]),([w0,w1,w2,w5,w40,w170,w518],[2,4,11,12,9,6,10,16,13,111,29,108,0,149,96,100,101])]
noncomputable def stop_G8x38:=[([w7,w1,w2,w5,w40,w170,w240],[8,12,14,9,11,10,48,18,21,16,24,31,0,19,1,111,4,6,30,105,131,101,137,102,98]),([w0,w1,w2,w131,w163,w5,w40,w170],[2,5,4,29,14,63,9,23,111,8,10,21,30,132,0,108,147,96,125,102]),([w23,w242,w0,w1,w2,w5,w40,w170],[2,6,7,9,63,4,16,1,46,108,10,8,14,0,101,111,149,105]),([w23,w467,w0,w1,w2,w5,w40,w170],[2,12,9,15,4,39,19,1,8,24,111,10,14,84,0,105,108,149]),([w467,w0,w1,w147,w2,w5,w40,w170],[2,4,9,17,12,63,38,5,24,28,122,14,16,101,0,108,111,149,167]),([w0,w1,w2,w5,w165,w40,w170,w517],[2,4,8,14,5,27,9,33,79,111,11,78,0,125,162,141]),([w0,w1,w2,w5,w165,w40,w170,w240],[2,8,11,9,10,16,14,27,21,5,1,31,111,0,4,105,196,108,125,137])]
noncomputable def stop_G8x39:=[([w0,w1,w2,w583,w5,w40,w170],[2,4,8,14,12,27,63,9,10,21,29,101,0,105,111,100,97]),([w0,w1,w2,w5,w516,w40,w170],[6,9,11,14,8,13,46,7,19,22,25,111,28,12,0,108,100,101]),([w0,w1,w2,w5,w305,w40,w170],[2,4,11,39,9,15,5,38,13,10,141,0,111,163,149,122,100,101,152])]
noncomputable def stop_G8x40:=[([w7,w1,w2,w201,w5,w40,w170],[6,8,14,7,9,11,10,12,18,19,24,0,25,111,16,98,125,101,127,102,99,100]),([w7,w1,w2,w5,w165,w40,w170],[4,8,10,14,2,9,11,7,16,20,0,33,38,5,105,12,98,141,125,101,102,96,100]),([w216,w1,w2,w5,w40,w170],[2,4,10,6,8,14,12,27,21,63,9,5,0,96,100,99,125]),([w399,w1,w2,w5,w40,w170],[2,6,11,16,13,9,21,15,46,3,111,0,96,149,147,108,99]),([w400,w1,w2,w5,w40,w170],[2,4,10,11,16,39,17,9,38,15,0,111,96,149,147,164,99]),([w0,w1,w2,w5,w151,w40,w170,w246],[2,16,15,39,9,38,5,63,12,111,4,8,0,122,106,102,100]),([w23,w0,w1,w2,w5,w40,w170,w355],[2,8,14,19,9,15,4,6,46,111,10,105,0,101,183]),([w172,w0,w1,w5,w40,w170],[2,6,7,8,14,10,11,12,15,9,4,5,19,111,0,172,101,226])]
noncomputable def stop_G8x41:=[([w7,w1,w2,w5,w64,w40,w170],[6,7,19,2,9,11,20,10,13,18,102,14,0,105,96,101,111,117,98]),([w0,w1,w11,w2,w5,w40,w170],[2,6,7,16,63,9,33,111,108,0,149,96,101,100]),([w0,w1,w2,w5,w64,w165,w40,w170],[2,27,9,7,16,13,8,53,5,23,108,14,4,73,105,111,149,101,117]),([w506,w0,w1,w2,w5,w40,w170],[2,4,8,14,11,16,9,46,38,15,111,0,101,126,108]),([w148,w0,w1,w2,w5,w151,w40,w170],[2,7,8,29,16,9,44,10,5,6,108,12,24,0,105,170,101]),([w0,w1,w2,w163,w5,w151,w40,w170],[2,8,12,29,14,16,9,13,6,108,0,4,7,10,30,105,100,106,170,101]),([w166,w0,w1,w2,w5,w151,w40,w170],[2,8,12,14,16,9,29,10,6,108,7,13,24,35,0,105]),([w285,w0,w1,w2,w5,w151,w40,w170],[2,8,14,7,12,10,63,13,19,34,111,0,4,16,125]),([w492,w1,w2,w5,w40,w170],[2,7,8,14,10,11,12,9,5,18,13,33,108,15,100,111,0]),([w584,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,63,5,9,11,111,10,125]),([w189,w1,w2,w5,w40,w170],[2,4,10,6,8,14,12,17,9,63,16,25,0,98,100,99,112,102]),([w169,w146,w0,w1,w2,w5,w40,w170],[2,8,14,4,25,16,17,9,63,19,13,67,0,12,32,126,108,200,105,111,122,147,137,153]),([w169,w0,w1,w287,w2,w5,w40,w170],[2,8,14,19,9,5,4,7,13,111,10,29,32,38,109,0,101,100]),([w408,w1,w2,w5,w40,w170],[2,4,10,6,7,8,14,11,5,9,18,111,0,100,102,125,96]),([w0,w1,w585,w2,w5,w40,w170],[2,8,14,10,12,38,4,9,11,16,27,108,15,0,101,111]),([w0,w1,w2,w163,w5,w205,w40,w170],[2,8,12,14,4,39,16,9,111,0,10,30,38,132,108,101,125,133]),([w209,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,16,13,24,9,101,0,111,108,184,100,99,235]),([w209,w0,w1,w163,w5,w40,w170],[2,8,12,14,11,4,6,9,16,13,39,108,0,7,30,24,111,100,235]),([w0,w1,w574,w2,w5,w40,w170],[2,6,7,8,14,10,19,4,9,15,63,101,108,0,105,111,100]),([w0,w2,w5,w40,w199,w170],[2,4,8,14,11,12,38,10,15,9,39,16,0,27,247,149,163]),([w0,w1,w479,w2,w5,w40,w170],[2,4,8,14,19,38,70,10,11,5,9,75,34,101,0,111,161,100])]
noncomputable def stop_G8x42:=[([w1,w2,w201,w5,w310,w40,w170],[6,8,14,11,7,2,10,12,68,19,25,111,16,13,60,0,108,96,147]),([w0,w1,w2,w163,w5,w40,w240],[8,9,11,12,14,6,7,30,48,16,39,31,41,21,111,4,10,0,108]),([w166,w0,w1,w2,w5,w40,w240],[8,1,9,11,12,31,16,6,10,48,68,21,29,111,30,32,0,108,96]),([w226,w0,w1,w2,w5,w170,w240],[2,8,11,12,10,48,1,16,31,68,21,111,4,6,30,0,196,125,241])]
noncomputable def stop_G8x43:=[([w148,w0,w1,w2,w131,w5,w40,w170],[2,21,10,5,14,63,9,68,16,44,108,8,0,125,111,101,105]),([w166,w0,w1,w2,w131,w5,w40,w170],[2,5,14,63,9,68,70,23,111,4,8,21,32,124,0,108,101]),([w285,w0,w1,w2,w131,w5,w40,w170],[2,4,10,12,21,14,27,9,23,63,28,34,111,8,5,125,0,101]),([w0,w510,w1,w2,w5,w40,w170],[2,6,7,11,12,15,9,4,16,33,111,0,149,108,96,100,101]),([w411,w0,w1,w2,w5,w40,w170],[2,8,14,11,16,39,9,15,38,4,5,111,0,10,108,100,101]),([w1,w2,w5,w255,w40,w170],[2,6,7,8,14,11,16,13,15,9,68,111,0,147,108,99])]
noncomputable def stop_G8x44:=[([w0,w1,w586,w2,w5,w40,w170],[2,8,38,4,11,12,9,15,46,23,48,111,16,13,101,0,108,96,99]),([w587,w0,w1,w2,w5,w40,w170],[2,8,14,4,7,63,27,31,29,46,9,111,6,3,13,0,101,172,96,149]),([w0,w1,w508,w2,w5,w40,w170],[2,10,14,9,17,7,12,63,29,33,13,101,19,27,105,0,161,125,96,149,108]),([w0,w1,w588,w2,w5,w40,w170],[2,8,16,63,7,9,14,111,108,100,112,149]),([w446,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,5,27,9,15,4,79,111,0,100,97]),([w0,w1,w589,w2,w5,w40,w170],[2,8,14,11,16,38,9,15,111,108,100]),([w473,w0,w1,w2,w5,w40,w170],[2,8,14,10,11,12,9,4,16,25,111,6,48,0,200,100,101]),([w169,w0,w1,w2,w201,w40,w170],[2,8,14,11,7,12,10,4,25,68,19,13,35,111,6,16,33,200,0]),([w474,w0,w1,w2,w5,w40,w170],[2,8,11,14,7,10,12,16,34,68,38,44,111,6,4,30,0,196,100,101]),([w210,w0,w1,w2,w5,w40,w170],[2,4,6,7,8,14,11,15,9,10,108,0,111,109,100,101,200]),([w169,w0,w1,w2,w5,w40,w170],[2,8,14,11,12,9,16,4,7,13,38,111,6,10,32,200,0,100,101]),([w0,w1,w2,w5,w168,w170],[2,8,14,10,11,12,48,9,16,15,21,68,0,27,33,111,30,241,196]),([w0,w1,w590,w2,w5,w40,w170],[2,8,16,13,24,48,9,14,17,21,27,111,11,20,0,101,96,200,149])]
noncomputable def stop_G8x45:=[([w146,w15,w0,w1,w2,w5,w40,w170],[2,21,15,16,13,1,25,9,46,63,19,17,14,0,108,8,5,118,112,102,97,111]),([w15,w0,w1,w287,w2,w5,w40,w170],[2,5,11,21,9,15,19,1,13,10,25,44,111,6,8,0,101,149,108,109,147]),([w166,w169,w0,w1,w2,w5,w40],[2,8,14,11,12,9,16,6,32,7,39,35,38,108,10,4,0,111])]
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5))) (BN (BN (BL stop_G8x6) (BN (BL stop_G8x7) (BL stop_G8x8))) (BN (BN (BL stop_G8x9) (BL stop_G8x10)) (BL stop_G8x11)))) (BN (BN (BN (BN (BL stop_G8x12) (BL stop_G8x13)) (BN (BL stop_G8x14) (BL stop_G8x15))) (BN (BN (BL stop_G8x16) (BL stop_G8x17)) (BL stop_G8x18))) (BN (BN (BL stop_G8x19) (BL stop_G8x20)) (BN (BL stop_G8x21) (BL stop_G8x22))))) (BN (BN (BN (BN (BL stop_G8x23) (BN (BL stop_G8x24) (BL stop_G8x25))) (BN (BN (BL stop_G8x26) (BL stop_G8x27)) (BN (BL stop_G8x28) (BL stop_G8x29)))) (BN (BN (BL stop_G8x30) (BL stop_G8x31)) (BN (BN (BL stop_G8x32) (BL stop_G8x33)) (BL stop_G8x34)))) (BN (BN (BN (BL stop_G8x35) (BN (BL stop_G8x36) (BL stop_G8x37))) (BN (BL stop_G8x38) (BL stop_G8x39))) (BN (BN (BN (BL stop_G8x40) (BL stop_G8x41)) (BL stop_G8x42)) (BN (BN (BL stop_G8x43) (BL stop_G8x44)) (BL stop_G8x45))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x29 : K true stop_T stop_t 7 stop_D7 stop_G8x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x30 : K true stop_T stop_t 7 stop_D7 stop_G8x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x31 : K true stop_T stop_t 7 stop_D7 stop_G8x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x32 : K true stop_T stop_t 7 stop_D7 stop_G8x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x33 : K true stop_T stop_t 7 stop_D7 stop_G8x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x34 : K true stop_T stop_t 7 stop_D7 stop_G8x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x35 : K true stop_T stop_t 7 stop_D7 stop_G8x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x36 : K true stop_T stop_t 7 stop_D7 stop_G8x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x37 : K true stop_T stop_t 7 stop_D7 stop_G8x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x38 : K true stop_T stop_t 7 stop_D7 stop_G8x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x39 : K true stop_T stop_t 7 stop_D7 stop_G8x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x40 : K true stop_T stop_t 7 stop_D7 stop_G8x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x41 : K true stop_T stop_t 7 stop_D7 stop_G8x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x42 : K true stop_T stop_t 7 stop_D7 stop_G8x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x43 : K true stop_T stop_t 7 stop_D7 stop_G8x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x44 : K true stop_T stop_t 7 stop_D7 stop_G8x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x45 : K true stop_T stop_t 7 stop_D7 stop_G8x45 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10)) (LL stop_B stop_W stop_I7 stop_C8x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13)) (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LL stop_B stop_W stop_I7 stop_C8x17)) (LL stop_B stop_W stop_I7 stop_C8x18))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)) (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x23) (LN (LL stop_B stop_W stop_I7 stop_C8x24) (LL stop_B stop_W stop_I7 stop_C8x25))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x26) (LL stop_B stop_W stop_I7 stop_C8x27)) (LN (LL stop_B stop_W stop_I7 stop_C8x28) (LL stop_B stop_W stop_I7 stop_C8x29)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x30) (LL stop_B stop_W stop_I7 stop_C8x31)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x32) (LL stop_B stop_W stop_I7 stop_C8x33)) (LL stop_B stop_W stop_I7 stop_C8x34)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x35) (LN (LL stop_B stop_W stop_I7 stop_C8x36) (LL stop_B stop_W stop_I7 stop_C8x37))) (LN (LL stop_B stop_W stop_I7 stop_C8x38) (LL stop_B stop_W stop_I7 stop_C8x39))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x40) (LL stop_B stop_W stop_I7 stop_C8x41)) (LL stop_B stop_W stop_I7 stop_C8x42)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x43) (LL stop_B stop_W stop_I7 stop_C8x44)) (LL stop_B stop_W stop_I7 stop_C8x45))))))
noncomputable def stop_G9x0:=[([w23,w0,w1,w2,w5,w40,w170],[2,6,7,8,14,12,9,15,4,19,46,0,63,16,101,88,173,100,172,96,149,168]),([w0,w1,w147,w2,w5,w40,w170],[2,6,7,8,10,9,14,17,13,12,63,5,0,23,101,97,194,125,100,96,149]),([w297,w0,w1,w2,w5,w40,w170],[2,4,8,12,9,14,16,10,27,7,29,79,13,1,0,111,81,147,100,162,218,96,149,203]),([w360,w0,w1,w2,w5,w40,w170],[2,4,8,12,14,16,68,11,6,9,15,38,0,10,100,17,81,221,115,125,203,96,97,149]),([w148,w0,w1,w2,w5,w40,w170],[2,6,7,8,11,15,9,14,10,16,0,68,5,44,17,108,12,97,228,96,100,149]),([w0,w1,w2,w163,w5,w40,w170],[2,8,11,12,14,4,6,9,15,0,16,13,39,111,7,10,30,233,108,96,97,100,149]),([w166,w0,w1,w2,w5,w40,w170],[2,8,14,11,12,9,15,16,6,10,68,0,39,33,111,32,108,244,96,97,100,149,233,238]),([w285,w0,w1,w2,w5,w40,w170],[2,4,8,14,11,10,15,9,21,12,19,38,0,34,111,16,97,261,96,100,149])]
noncomputable def stop_G9x1:=[([w0,w1,w2,w5,w40,w170,w246],[2,4,11,16,10,15,9,39,5,38,0,96,8,149,111,163,100])]
noncomputable def stop_G9x2:=[([w0,w1,w2,w131,w5,w40,w170],[2,4,6,12,10,5,27,9,14,21,63,23,0,96,8,100,125,97]),([w12,w0,w1,w2,w5,w40,w170],[2,4,6,7,16,9,19,63,10,27,33,0,96,149,101,100,150]),([w242,w0,w1,w2,w5,w40,w170],[2,4,6,7,11,9,10,15,12,16,75,0,17,96,149,97,108,100]),([w467,w0,w1,w2,w5,w40,w170],[2,4,11,12,9,17,10,19,39,38,16,24,0,15,96,14,149,111,167,100]),([w0,w1,w2,w5,w151,w40,w170],[2,7,8,12,14,29,16,63,9,10,13,0,100,4,11,86,106,169,170,96,149])]
noncomputable def stop_G9x3:=[([w7,w1,w2,w5,w40,w170],[4,10,6,7,8,14,12,19,2,9,11,0,18,16,20,96,98,99,100]),([w0,w1,w2,w5,w64,w40,w170],[2,6,7,11,12,9,17,13,19,46,16,0,15,96,14,149,108,111,97,100]),([w0,w1,w2,w5,w40,w170,w517],[2,4,8,14,12,10,5,27,6,9,79,38,0,100,7,11,78,111,217,125,96,97,149]),([w0,w1,w2,w201,w5,w40,w170],[2,6,8,14,11,7,15,9,10,12,0,68,19,25,111,16,97,223,96,100,149]),([w0,w1,w2,w5,w40,w170,w240],[2,8,11,12,14,15,9,48,10,16,0,21,68,1,31,111,4,6,30,196,238,96,100,149,97]),([w0,w1,w2,w5,w165,w40,w170],[2,4,8,11,9,14,10,7,15,0,16,27,5,33,38,12,246,97,141,100,149,96])]
noncomputable def stop_G9x4:=[([w15,w0,w1,w2,w5,w40,w170],[2,6,11,16,15,9,21,5,13,46,0,96,8,149,111,108,97,100]),([w0,w1,w13,w2,w5,w40,w170],[2,6,8,12,9,14,16,11,38,4,17,46,23,0,111,15,86,168,100,108,101,96,97,149]),([w512,w0,w1,w2,w5,w40,w170],[2,7,8,14,12,5,11,10,17,9,13,33,108,0,15,88,100,111,168,96,97,99,149]),([w146,w0,w1,w2,w5,w40,w170],[2,4,6,8,14,10,9,17,16,25,63,19,0,100,12,202,97,112,149]),([w0,w1,w287,w2,w5,w40,w170],[2,4,8,14,16,10,9,19,11,7,15,29,0,101,17,78,203,100,161,96,149]),([w169,w0,w1,w2,w5,w40,w170],[2,8,14,11,12,9,17,16,4,48,13,0,21,15,111,32,245,200,96,100,149,233,238])]
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BL stop_G9x2)) (BN (BL stop_G9x3) (BL stop_G9x4)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x4 : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1)) (LL stop_B stop_W stop_I8 stop_C9x2)) (LN (LL stop_B stop_W stop_I8 stop_C9x3) (LL stop_B stop_W stop_I8 stop_C9x4)))
noncomputable def stop_G10x0:=[([w0,w1,w2,w5,w40,w170],[2,4,6,7,8,14,11,12,15,9,10,0,16,17,95,96,97])]
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)


def target (x : Fin 6 → Bool) : Bool := (18424225732842533040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 339866976850000016958638101244907925680
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem hle01 : wiresLe ⟨4, by omega⟩ ⟨6, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨6, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨7, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨4, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨6, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨7, by omega⟩ graphF = true := by decide +kernel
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
  have b := baseOK_ok stop_B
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [17, 16]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129313__k13

theorem PEqualNP.Outside.V_meta_129313__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225732842533040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225732842533040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129313__k13.Main.upper, PEqualNP.Outside.V_meta_129313__k13.LB.lower⟩
