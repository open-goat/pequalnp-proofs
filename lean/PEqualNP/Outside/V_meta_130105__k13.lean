import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130105__k13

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
def w3:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w6:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w7:=0xf000f000f000f000f000f000f000f000
def w8:=0xbafabafabafabafabafabafabafabafa
def w9:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w10:=0x55005500550055005500550055005500
def w11:=0xfafafafafafafafafafafafafafafafa
def w12:=0x50505050505050505050505050505050
def w13:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w14:=0x73007300730073007300730073007300
def w15:=0x30f030f030f030f030f030f030f030f0
def w16:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w17:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w18:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w19:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w20:=0xf000f000f000f000f000f000f000f00
def w21:=0x5000500050005000500050005000500
def w22:=0x50005000500050005000500050005000
def w23:=0xaf00af00af00af00af00af00af00af00
def w24:=0x3f003f003f003f003f003f003f003f00
def w25:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w26:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w27:=0xf300f300f300f300f300f300f300f300
def w28:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w29:=0x33003300330033003300330033003300
def w30:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w31:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w32:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w33:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w34:=0xf000f000f000f000f000f000f000f0
def w35:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w36:=0x22222222222222222222222222222222
def w37:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w38:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w39:=0xecececececececececececececececec
def w40:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w41:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w42:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w43:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w44:=0x30303030303030303030303030303030
def w45:=0x88888888888888888888888888888888
def w46:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w47:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w48:=0x32323232323232323232323232323232
def w49:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w50:=0x54545454545454545454545454545454
def w51:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w52:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w53:=0x44444444444444444444444444444444
def w54:=0x76747674767476747674767476747674
def w55:=0xeecceecceecceecceecceecceecceecc
def w56:=0xff74ff74ff74ff74ff74ff74ff74ff74
def w57:=0xffff0000ffff0000ffff0000ffff0000
def w58:=0x89008900890089008900890089008900
def w59:=0x77776644777766447777664477776644
def w60:=0xfefcfefcfefcfefcfefcfefcfefcfefc
def w61:=0x98b898b898b898b898b898b898b898b8
def w62:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w63:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w64:=0x98b8000098b8000098b8000098b80000
def w65:=0x98b8000098b8000098b8000098b8
def w66:=0x66666666666666666666666666666666
def w67:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w68:=0xccccffccccccffccccccffccccccffcc
def w69:=0xff000f00ff000f00ff000f00ff000f00
def w70:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w71:=0xf4f444f4f4f444f4f4f444f4f4f444f4
def w72:=0xba300000ba300000ba300000ba30
def w73:=0x45004500450045004500450045004500
def w74:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w75:=0x3300bbaa3300bbaa3300bbaa3300bbaa
def w76:=0xddddccccddddccccddddccccddddcccc
def w77:=0x50f050f050f050f050f050f050f050f0
def w78:=0x99889988998899889988998899889988
def w79:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w80:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w81:=0xbabababababababababababababababa
def w82:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w83:=0x22002200220022002200220022002200
def w84:=0x70707070707070707070707070707070
def w85:=0x8f008f008f008f008f008f008f008f00
def w86:=0xdcfcdcfcdcfcdcfcdcfcdcfcdcfcdcfc
def w87:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w88:=0xfecceeccfecceeccfecceeccfecceecc
def w89:=0xff300000ff300000ff300000ff300000
def w90:=0x30ff303030ff303030ff303030ff3030
def w91:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w92:=0xcc33dd22cc33dd22cc33dd22cc33dd22
def w93:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w94:=0xff888888ff888888ff888888ff888888
def w95:=0xff222222ff222222ff222222ff222222
def w96:=0xffffccccffffccccffffccccffffcccc
def w97:=0x10301030103010301030103010301030
def w98:=0x11001100110011001100110011001100
def w99:=0xbb88bb88bb88bb88bb88bb88bb88bb88
def w100:=0x32303230323032303230323032303230
def w101:=0xba300000ba300000ba300000ba300000
def w102:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w103:=0x55305530553055305530553055305530
def w104:=0x99aa99aa99aa99aa99aa99aa99aa99aa
def w105:=0x74747474747474747474747474747474
def w106:=0x8b008b008b008b008b008b008b008b00
def w107:=0xcd00cd00cd00cd00cd00cd00cd00cd00
def w108:=0x74744474747444747474447474744474
def w109:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w110:=0x2233ddcc2233ddcc2233ddcc2233ddcc
def w111:=0x54745474547454745474547454745474
def w112:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w113:=0xab00ab00ab00ab00ab00ab00ab00ab00
def w114:=0xff70ff70ff70ff70ff70ff70ff70ff70
def w115:=0xffccffccffccffccffccffccffccffcc
def w116:=0xdcfc0000dcfc0000dcfc0000dcfc
def w117:=0xbbbb8888bbbb8888bbbb8888bbbb8888
def w118:=0x99bb888899bb888899bb888899bb8888
def w119:=0xff740000ff740000ff740000ff74
def w120:=0xbab80000bab80000bab80000bab8
def w121:=0xbab8bab8bab8bab8bab8bab8bab8bab8
def w122:=0xffffeeccffffeeccffffeeccffffeecc
def w123:=0xfefceeccfefceeccfefceeccfefceecc
def w124:=0x545454fc545454fc545454fc545454fc
def w125:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w126:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w127:=0x54547474545474745454747454547474
def w128:=0xee44ee44ee44ee44ee44ee44ee44ee44
def w129:=0x77007700770077007700770077007700
def w130:=0xdd88dd88dd88dd88dd88dd88dd88dd88
def w131:=0xff000000ff000000ff000000ff00
def w132:=0xddccddccddccddccddccddccddccddcc
def w133:=0xd0f0d0f0d0f0d0f0d0f0d0f0d0f0d0f0
def w134:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w135:=0xffff2200ffff2200ffff2200ffff2200
def w136:=0xff003300ff003300ff003300ff003300
def w137:=0xfaf0ba30faf0ba30faf0ba30faf0ba30
def w138:=0xccff88aaccff88aaccff88aaccff88aa
def w139:=0xaa88bb88aa88bb88aa88bb88aa88bb88
def w140:=0x88aabbaa88aabbaa88aabbaa88aabbaa
def w141:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w142:=0xf0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0
def w143:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w144:=0x66446644664466446644664466446644
def w145:=0x7474000074740000747400007474
def w146:=0xf2f0f2f0f2f0f2f0f2f0f2f0f2f0f2f0
def w147:=0x66cc66cc66cc66cc66cc66cc66cc66cc
def w148:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w149:=0x3333cccc3333cccc3333cccc3333cccc
def w150:=0xff005500ff005500ff005500ff005500
def w151:=0xaa00bb00aa00bb00aa00bb00aa00bb00
def w152:=0xf8fa88aaf8fa88aaf8fa88aaf8fa88aa
def w153:=0x55554444555544445555444455554444
def w154:=0xdcf0dcf0dcf0dcf0dcf0dcf0dcf0dcf0
def w155:=0x11cc11cc11cc11cc11cc11cc11cc11cc
def w156:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w157:=0x33330000333300003333000033330000
def w158:=0x5500ddcc5500ddcc5500ddcc5500ddcc
def w159:=0xfcf0ccf0fcf0ccf0fcf0ccf0fcf0ccf0
def w160:=0x74447444744474447444744474447444
def w161:=0x44447744444477444444774444447744
def w162:=0xf0f000b0f0f000b0f0f000b0f0f000b0
def w163:=0x77447744774477447744774477447744
def w164:=0xd8f0d8f0d8f0d8f0d8f0d8f0d8f0d8f0
def w165:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w166:=0x44cccccc44cccccc44cccccc44cccccc
def w167:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w168:=0xcc00dd00cc00dd00cc00dd00cc00dd00
def w169:=0xf2fa22aaf2fa22aaf2fa22aaf2fa22aa
def w170:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w171:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w172:=0xf0f00000f0f00000f0f00000f0f0
def w173:=0xffccccccffccccccffccccccffcccccc
def w174:=0x77aa77aa77aa77aa77aa77aa77aa77aa
def w175:=0xaa888888aa888888aa888888aa888888
def w176:=0x33ff22aa33ff22aa33ff22aa33ff22aa
def w177:=0xf0f03030f0f03030f0f03030f0f03030
def w178:=0x99009900990099009900990099009900
def w179:=0x44447474444474744444747444447474
def w180:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w181:=0x98989898989898989898989898989898
def w182:=0x77667766776677667766776677667766
def w183:=0x77776666777766667777666677776666
def w184:=0x73507350735073507350735073507350
def w185:=0x33332222333322223333222233332222
def w186:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w187:=0x55cc55cc55cc55cc55cc55cc55cc55cc
def w188:=0xcceecceecceecceecceecceecceeccee
def w189:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w190:=0xbbaa3300bbaa3300bbaa3300bbaa3300
def w191:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w192:=0x55445544554455445544554455445544
def w193:=0xff000000ff000000ff000000ff000000
def w194:=0xffff3300ffff3300ffff3300ffff3300
def w195:=0xbbaa88aabbaa88aabbaa88aabbaa88aa
def w196:=0xbbaaaaaabbaaaaaabbaaaaaabbaaaaaa
def w197:=0xcc003300cc003300cc003300cc003300
def w198:=0x22322232223222322232223222322232
def w199:=0xddddddccddddddccddddddccddddddcc
def w200:=0xb0f000f0b0f000f0b0f000f0b0f000f0
def w201:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w202:=0x8c008c008c008c008c008c008c008c00
def w203:=0x72f072f072f072f072f072f072f072f0
def w204:=0x33223322332233223322332233223322
def w205:=0x33bb22aa33bb22aa33bb22aa33bb22aa
def w206:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w207:=0xff002200ff002200ff002200ff002200
def w208:=0x55ccddcc55ccddcc55ccddcc55ccddcc
def w209:=0xff33aa22ff33aa22ff33aa22ff33aa22
def w210:=0x33002200330022003300220033002200
def w211:=0xff33ff22ff33ff22ff33ff22ff33ff22
def w212:=0x55550000555500005555000055550000
def w213:=0x33aa22aa33aa22aa33aa22aa33aa22aa
def w214:=0x55447744554477445544774455447744
def w215:=0x33aabbaa33aabbaa33aabbaa33aabbaa
def w216:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w217:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w218:=0xf0f02030f0f02030f0f02030f0f02030
def w219:=0xddaaddaaddaaddaaddaaddaaddaaddaa
def w220:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w221:=0xaa005500aa005500aa005500aa005500
def w222:=0xcccccc00cccccc00cccccc00cccccc
def w223:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w224:=0xffff55aaffff55aaffff55aaffff55aa
def w225:=0xcccc4444cccc4444cccc4444cccc4444
def w226:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w227:=0x32ba32ba32ba32ba32ba32ba32ba32ba
def w228:=0x33222222332222223322222233222222
def w229:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w230:=0x3030f0f03030f0f03030f0f03030f0f0
def w231:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w232:=0xf2f22222f2f22222f2f22222f2f22222
def w233:=0xf8f800f8f8f800f8f8f800f8f8f800f8
def w234:=0xd8f8d8f8d8f8d8f8d8f8d8f8d8f8d8f8
def w235:=0x77227722772277227722772277227722
def w236:=0xf8f888f8f8f888f8f8f888f8f8f888f8
def w237:=0x22ff222222ff222222ff222222ff2222
def w238:=0x54fc000054fc000054fc000054fc
def w239:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w240:=0x3322bbaa3322bbaa3322bbaa3322bbaa
def w241:=0x4444cccc4444cccc4444cccc4444cccc
def w242:=0x5544ddcc5544ddcc5544ddcc5544ddcc
def w243:=0x23002300230023002300230023002300
def w244:=0xba00ba00ba00ba00ba00ba00ba00ba00
def w245:=0x33aa33aa33aa33aa33aa33aa33aa33aa
def w246:=0x70307030703070307030703070307030
def w247:=0x88ba88ba88ba88ba88ba88ba88ba88ba
def w248:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w249:=0xff330000ff330000ff330000ff330000
def w250:=0xb800b800b800b800b800b800b800b800
def w251:=0x55105510551055105510551055105510
def w252:=0xbaba0000baba0000baba0000baba0000
def w253:=0xdd10dd10dd10dd10dd10dd10dd10dd10
def w254:=0x74007400740074007400740074007400
def w255:=0xcccc0000cccc0000cccc0000cccc
def w256:=0xddcc0000ddcc0000ddcc0000ddcc0000
def w257:=0xffffddccffffddccffffddccffffddcc
def w258:=0xddcc5500ddcc5500ddcc5500ddcc5500
def w259:=0xffaabbaaffaabbaaffaabbaaffaabbaa
def w260:=0x222222002222220022222200222222
def w261:=0x33cc000033cc000033cc000033cc
def w262:=0xffff6666ffff6666ffff6666ffff6666
def w263:=0x22002222220022222200222222002222
def w264:=0x30003030300030303000303030003030
def w265:=0x99990000999900009999000099990000
def w266:=0x90909090909090909090909090909090
def w267:=0xdddddd00dddddd00dddddd00dddddd00
def w268:=0xdcfc0000dcfc0000dcfc0000dcfc0000
def w269:=0xffcceeccffcceeccffcceeccffcceecc
def w270:=0xffccddccffccddccffccddccffccddcc
def w271:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w272:=0xfcfcccfcfcfcccfcfcfcccfcfcfcccfc
def w273:=0xfa00aa00fa00aa00fa00aa00fa00aa00
def w274:=0xdd22dd22dd22dd22dd22dd22dd22dd22
def w275:=0xbb22bb22bb22bb22bb22bb22bb22bb22
def w276:=0xffff4444ffff4444ffff4444ffff4444
def w277:=0xbb003300bb003300bb003300bb003300
def w278:=0x11441144114411441144114411441144
def w279:=0xff22ff00ff22ff00ff22ff00ff22ff00
def w280:=0xffff2222ffff2222ffff2222ffff2222
def w281:=0x11aa11aa11aa11aa11aa11aa11aa11aa
def w282:=0xddcc0000ddcc0000ddcc0000ddcc
def w283:=0x22330000223300002233000022330000
def w284:=0x330022003300220033002200330022
def w285:=0x55444444554444445544444455444444
def w286:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w287:=0xf4f400f4f4f400f4f4f400f4f4f400f4
def w288:=0x4400ff004400ff004400ff004400ff00
def w289:=0xff444444ff444444ff444444ff444444
def w290:=0xddeeddeeddeeddeeddeeddeeddeeddee
def w291:=0x11221122112211221122112211221122
def w292:=0xdd00ff00dd00ff00dd00ff00dd00ff00
def w293:=0xbbeebbeebbeebbeebbeebbeebbeebbee
def w294:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w295:=0xc8fa88aac8fa88aac8fa88aac8fa88aa
def w296:=0xccffccccccffccccccffccccccffcccc
def w297:=0xdddd0000dddd0000dddd0000dddd0000
def w298:=0xff227722ff227722ff227722ff227722
def w299:=0xff22ee22ff22ee22ff22ee22ff22ee22
def w300:=0xff223322ff223322ff223322ff223322
def w301:=0x4444ff444444ff444444ff444444ff44
def w302:=0xf0f040f0f0f040f0f0f040f0f0f040f0
def w303:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w304:=0x3300000033000000330000003300
def w305:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w306:=0xfdccddccfdccddccfdccddccfdccddcc
def w307:=0xff66ff66ff66ff66ff66ff66ff66ff66
def w308:=0xf5005500f5005500f5005500f5005500
def w309:=0xff55ee44ff55ee44ff55ee44ff55ee44
def w310:=0xaa33aa00aa33aa00aa33aa00aa33aa
def w311:=0xf00ff000f00ff000f00ff000f00ff00
def w312:=0xaabbaa00aabbaa00aabbaa00aabbaa
def w313:=0xff88dd88ff88dd88ff88dd88ff88dd88
def w314:=0x4400cccc4400cccc4400cccc4400cccc
def w315:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w316:=0xd0cddcc0d0cddcc0d0cddcc0d0cddcc
def w317:=0x5d0cddcc5d0cddcc5d0cddcc5d0cddcc
def w318:=0x22f222f222f222f222f222f222f222f2
def w319:=0x8800ff008800ff008800ff008800ff00
def w320:=0x1100ddcc1100ddcc1100ddcc1100ddcc
def w321:=0xbb00fbf0bb00fbf0bb00fbf0bb00fbf0
def w322:=0xffddeeccffddeeccffddeeccffddeecc
def w323:=0xbbffaaaabbffaaaabbffaaaabbffaaaa
def w324:=0x2f002f002f002f002f002f002f002f00
def w325:=0xcc33cc00cc33cc00cc33cc00cc33cc
def w326:=0xffff44ccffff44ccffff44ccffff44cc
def w327:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w328:=0x55ffaa0055ffaa0055ffaa0055ffaa00
def w329:=0xddff0000ddff0000ddff0000ddff0000
def w330:=0xccff3300ccff3300ccff3300ccff3300
def w331:=0xaaaabbaaaaaabbaaaaaabbaaaaaabbaa
def w332:=0xccff0000ccff0000ccff0000ccff0000
def w333:=0xaaaa0000aaaa0000aaaa0000aaaa
def w334:=0x32fa22aa32fa22aa32fa22aa32fa22aa
def w335:=0xbbbbeeeebbbbeeeebbbbeeeebbbbeeee
def w336:=0xeeffaaaaeeffaaaaeeffaaaaeeffaaaa
def w337:=0xd850d850d850d850d850d850d850d850
def w338:=0xdddddd88dddddd88dddddd88dddddd88
def w339:=0x54544454545444545454445454544454
def w340:=0x72507250725072507250725072507250
def w341:=0x22332222223322222233222222332222
def w342:=0x77ff22aa77ff22aa77ff22aa77ff22aa
def w343:=0x22722272227222722272227222722272
def w344:=0xddff88aaddff88aaddff88aaddff88aa
def w345:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w346:=0xffeeeeeeffeeeeeeffeeeeeeffeeeeee
def w347:=0x33303330333033303330333033303330
def w348:=0xdd005500dd005500dd005500dd005500
def w349:=0xdddd2222dddd2222dddd2222dddd2222
def w350:=0x5500aa005500aa005500aa005500aa00
def w351:=0xffffff00ffffff00ffffff00ffffff00
def w352:=0x77774444777744447777444477774444
def w353:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w354:=0x5050f0f05050f0f05050f0f05050f0f0
def w355:=0x77770000777700007777000077770000
def w356:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w357:=0x11112222111122221111222211112222
def w358:=0xbb00bbaabb00bbaabb00bbaabb00bbaa
def w359:=0xcccceeeecccceeeecccceeeecccceeee
def w360:=0xee22ee22ee22ee22ee22ee22ee22ee22
def w361:=0xaabb8888aabb8888aabb8888aabb8888
def w362:=0xbbbbbb88bbbbbb88bbbbbb88bbbbbb88
def w363:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w364:=0xddffccccddffccccddffccccddffcccc
def w365:=0xddddeeeeddddeeeeddddeeeeddddeeee
def w366:=0x55aa000055aa000055aa000055aa
def w367:=0xa8a88888a8a88888a8a88888a8a88888
def w368:=0x77777700777777007777770077777700
def w369:=0xff000000ff000000ff000000ff0000
def w370:=0x740074007400740074007400740074
def w371:=0xbb30bb30bb30bb30bb30bb30bb30bb30
def w372:=0xfcfffcfcfcfffcfcfcfffcfcfcfffcfc
def w373:=0xf5f05500f5f05500f5f05500f5f05500
def w374:=0x44ff444444ff444444ff444444ff4444
def w375:=0xffaadd88ffaadd88ffaadd88ffaadd88
def w376:=0xa8a888a8a8a888a8a8a888a8a8a888a8
def w377:=0x75307530753075307530753075307530
def w378:=0xd0c0f0f0d0c0f0f0d0c0f0f0d0c0f0f0
def w379:=0xfaf0aa00faf0aa00faf0aa00faf0aa00
def w380:=0xaa222222aa222222aa222222aa222222
def w381:=0x55ff000055ff000055ff000055ff0000
def w382:=0xf0f00000f0f00000f0f00000f0f00000
def w383:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w384:=0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w385:=0xcc30cc30cc30cc30cc30cc30cc30cc30
def w386:=0x77307730773077307730773077307730
def w387:=0x33333300333333003333330033333300
def w388:=0xffeeddccffeeddccffeeddccffeeddcc
def w389:=0x5454fcfc5454fcfc5454fcfc5454fcfc
def w390:=0x33ff330033ff330033ff330033ff3300
def w391:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w392:=0xeeffcccceeffcccceeffcccceeffcccc
def w393:=0xeeeecccceeeecccceeeecccceeeecccc
def w394:=0x33331100333311003333110033331100
def w395:=0xffff8888ffff8888ffff8888ffff8888
def w396:=0xfdfcddccfdfcddccfdfcddccfdfcddcc
def w397:=0xffffbb00ffffbb00ffffbb00ffffbb00
def w398:=0xeeceeeceeeceeeceeeceeeceeeceeece
def w399:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w400:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w401:=0x33332200333322003333220033332200
def w402:=0x11330000113300001133000011330000
def w403:=0x44744474447444744474447444744474
def w404:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w405:=0x55ff44cc55ff44cc55ff44cc55ff44cc
def w406:=0x55774444557744445577444455774444
def w407:=0x3000f0f03000f0f03000f0f03000f0f0
def w408:=0xffff5500ffff5500ffff5500ffff5500
def w409:=0x5000f0f05000f0f05000f0f05000f0f0
def w410:=0x2200aaaa2200aaaa2200aaaa2200aaaa
def w411:=0x2222eeee2222eeee2222eeee2222eeee
def w412:=0xffff33ccffff33ccffff33ccffff33cc
def w413:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w414:=0x3b0abbaa3b0abbaa3b0abbaa3b0abbaa
def w415:=0xffff7474ffff7474ffff7474ffff7474
def w416:=0xb000f0f0b000f0f0b000f0f0b000f0f0
def w417:=0xfcccfcfcfcccfcfcfcccfcfcfcccfcfc
def w418:=0xeeffeeeeeeffeeeeeeffeeeeeeffeeee
def w419:=0xbb8abb8abb8abb8abb8abb8abb8abb8a
def w420:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w421:=0x44ee44ee44ee44ee44ee44ee44ee44ee
def w422:=0x88008800880088008800880088008800
def w423:=0xaa000000aa000000aa000000aa000000
def w424:=0xf0f050f0f0f050f0f0f050f0f0f050f0
def w425:=0x2a002a002a002a002a002a002a002a00
def w426:=0x8a008a008a008a008a008a008a008a00
def w427:=0x2200aa002200aa002200aa002200aa00
def w428:=0xaa008800aa008800aa008800aa008800
def w429:=0xaa002200aa002200aa002200aa002200
def w430:=0xa00aa000a00aa000a00aa000a00aa00
def w431:=0x22003300220033002200330022003300
def w432:=0xea00ea00ea00ea00ea00ea00ea00ea00
def w433:=0xffff00ccffff00ccffff00ccffff00cc
def w434:=0xff00ffccff00ffccff00ffccff00ffcc
def w435:=0x30003000300030003000300030003000
def w436:=0xffaaff88ffaaff88ffaaff88ffaaff88
def w437:=0xaa22aa00aa22aa00aa22aa00aa22aa
def w438:=0xaa00ee00aa00ee00aa00ee00aa00ee00
def w439:=0xaa88aa00aa88aa00aa88aa00aa88aa
def w440:=0xeeeececeeeeececeeeeececeeeeecece
def w441:=0x8888a8a88888a8a88888a8a88888a8a8
def w442:=0xcceeeeeecceeeeeecceeeeeecceeeeee
def w443:=0x2200ff002200ff002200ff002200ff00
def w444:=0xaa000000aa000000aa000000aa00
def w445:=0xff55aa00ff55aa00ff55aa00ff55aa00
def w446:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w447:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w448:=0x33000000330000003300000033000000
def w449:=0xee00aa00ee00aa00ee00aa00ee00aa00
def w450:=0x22ee22ee22ee22ee22ee22ee22ee22ee
def w451:=0xfef0fef0fef0fef0fef0fef0fef0fef0
def w452:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w453:=0xdc00dc00dc00dc00dc00dc00dc00dc00
def w454:=0xcc00ee00cc00ee00cc00ee00cc00ee00
def w455:=0x8888ff888888ff888888ff888888ff88
def w456:=0x2222ff222222ff222222ff222222ff22
def w457:=0xeecccccceecccccceecccccceecccccc
def w458:=0x8800aa008800aa008800aa008800aa00
def w459:=0xfcfc3030fcfc3030fcfc3030fcfc3030
def w460:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w461:=0x32223222322232223222322232223222
def w462:=0xceeeceeeceeeceeeceeeceeeceeeceee
def w463:=0xa888a888a888a888a888a888a888a888
def w464:=0xa222a222a222a222a222a222a222a222
def w465:=0x32322222323222223232222232322222
def w466:=0x2222a2a22222a2a22222a2a22222a2a2
def w467:=0x22223322222233222222332222223322
def w468:=0xeeeecceeeeeecceeeeeecceeeeeeccee
def w469:=0x8888aa888888aa888888aa888888aa88
def w470:=0x2222aa222222aa222222aa222222aa22
def w471:=0x5500ff005500ff005500ff005500ff00
def w472:=0x8888f8f88888f8f88888f8f88888f8f8
def w473:=0xdf00df00df00df00df00df00df00df00
def w474:=0x2222000022220000222200002222
def w475:=0xffffcceeffffcceeffffcceeffffccee
def w476:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w477:=0x77003300770033007700330077003300
def w478:=0x77005500770055007700550077005500
def w479:=0x1100ff001100ff001100ff001100ff00
def w480:=0x3300ff003300ff003300ff003300ff00
def w481:=0xcccc0000cccc0000cccc0000cccc0000
def w482:=0x33007700330077003300770033007700
def w483:=0xffccffeeffccffeeffccffeeffccffee
def w484:=0x33001100330011003300110033001100
def w485:=0x3300bb003300bb003300bb003300bb00
def w486:=0x88aaaaaa88aaaaaa88aaaaaa88aaaaaa
def w487:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w488:=0x3003300030033000300330003003300
def w489:=0xb300b300b300b300b300b300b300b300
def w490:=0x11003300110033001100330011003300
def w491:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w492:=0xbaba3030baba3030baba3030baba3030
def w493:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w494:=0x8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa
def w495:=0xaaaa88aaaaaa88aaaaaa88aaaaaa88aa
def w496:=0xffaaeeaaffaaeeaaffaaeeaaffaaeeaa
def w497:=0xbb00aa00bb00aa00bb00aa00bb00aa00
def w498:=0x22223232222232322222323222223232
def w499:=0x2222f2f22222f2f22222f2f22222f2f2
def w500:=0xdd00cc00dd00cc00dd00cc00dd00cc00
def w501:=0xd500d500d500d500d500d500d500d500
def w502:=0x75007500750075007500750075007500
def w503:=0x55007700550077005500770055007700
def w504:=0x5500dd005500dd005500dd005500dd00
def w505:=0x55001100550011005500110055001100
def w506:=0xb030b030b030b030b030b030b030b030
def w507:=0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w508:=0x8888cccc8888cccc8888cccc8888cccc
def w509:=0x50705070507050705070507050705070
def w510:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w511:=0xaa880000aa880000aa880000aa88
def w512:=0xffcc3300ffcc3300ffcc3300ffcc3300
def w513:=0x22a222a222a222a222a222a222a222a2
def w514:=0xa2a22222a2a22222a2a22222a2a22222
def w515:=0x222222aa222222aa222222aa222222aa
def w516:=0x22aa222222aa222222aa222222aa2222
def w517:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w518:=0x22220000222200002222000022220000
def w519:=0xcc00cccccc00cccccc00cccccc00cccc
def w520:=0x2022222020222220202222202022222
def w521:=0xeeee2222eeee2222eeee2222eeee2222
def w522:=0xaa00eeccaa00eeccaa00eeccaa00eecc
def w523:=0xf888f888f888f888f888f888f888f888
def w524:=0xf222f222f222f222f222f222f222f222
def w525:=0xff440000ff440000ff440000ff44
def w526:=0xbb000000bb000000bb000000bb000000
def w527:=0xbb330000bb330000bb330000bb330000
def w528:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w529:=0xeeccaa00eeccaa00eeccaa00eeccaa00
def w530:=0xffaaff22ffaaff22ffaaff22ffaaff22
def w531:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w532:=0x77772222777722227777222277772222
def w533:=0xbb000000bb000000bb000000bb00
def w534:=0xb000b000b000b000b000b000b000b000
def w535:=0x77550000775500007755000077550000
def w536:=0x10f010f010f010f010f010f010f010f0
def w537:=0x70f070f070f070f070f070f070f070f0
def w538:=0x50f0f0f050f0f0f050f0f0f050f0f0f0
def w539:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w540:=0xffff88aaffff88aaffff88aaffff88aa
def w541:=0xff001100ff001100ff001100ff001100
def w542:=0x220022002200220022002200220022
def w543:=0xff00dd00ff00dd00ff00dd00ff00dd00
def w544:=0xff55cc44ff55cc44ff55cc44ff55cc44
def w545:=0xcc44cc00cc44cc00cc44cc00cc44cc
def w546:=0xcc88cc00cc88cc00cc88cc00cc88cc
def w547:=0xffff22aaffff22aaffff22aaffff22aa
def w548:=0x70507050705070507050705070507050
def w549:=0xf3003300f3003300f3003300f3003300
def w550:=0xaaccee00aaccee00aaccee00aaccee
def w551:=0xffcc5544ffcc5544ffcc5544ffcc5544
def w552:=0xf030f030f030f030f030f030f030f030
def w553:=0xffff3322ffff3322ffff3322ffff3322
def w554:=0x10103030101030301010303010103030
def w555:=0xffaa3322ffaa3322ffaa3322ffaa3322
def w556:=0x88a888a888a888a888a888a888a888a8
def w557:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w558:=0xd8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8
def w559:=0xdddd8888dddd8888dddd8888dddd8888
def w560:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w561:=0xdd55cc00dd55cc00dd55cc00dd55cc00
def w562:=0x30fc30fc30fc30fc30fc30fc30fc30fc
def w563:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w564:=0xd050d050d050d050d050d050d050d050
def w565:=0xdd550000dd550000dd550000dd550000
def w566:=0x888888aa888888aa888888aa888888aa
def w567:=0x77553300775533007755330077553300
def w568:=0x55555500555555005555550055555500
def w569:=0x72727272727272727272727272727272
def w570:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0
def w571:=0xffffaa22ffffaa22ffffaa22ffffaa22
def w572:=0x88f888f888f888f888f888f888f888f8
def w573:=0x3322000033220000332200003322
def w574:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w575:=0x20202020202020202020202020202020
def w576:=0xbbbbbbaabbbbbbaabbbbbbaabbbbbbaa
def w577:=0x88ff888888ff888888ff888888ff8888
def w578:=0xffaa5500ffaa5500ffaa5500ffaa5500
def w579:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w580:=0xbb33aa00bb33aa00bb33aa00bb33aa00
def w581:=0xf8f88888f8f88888f8f88888f8f88888
def w582:=0xd0d0f0f0d0d0f0f0d0d0f0f0d0d0f0f0
def w583:=0x20302030203020302030203020302030
def w584:=0xaaff0000aaff0000aaff0000aaff0000
def w585:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w586:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w587:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w588:=0xcc00eeaacc00eeaacc00eeaacc00eeaa
def w589:=0xffff5544ffff5544ffff5544ffff5544
def w590:=0xf3f03300f3f03300f3f03300f3f03300
def w591:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w592:=0xee00eeeeee00eeeeee00eeeeee00eeee
def w593:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w594:=0xeeeeee00eeeeee00eeeeee00eeeeee00
def w595:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w596:=0xaa20aa20aa20aa20aa20aa20aa20aa20
def w597:=0xff33cc00ff33cc00ff33cc00ff33cc00
def w598:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w599:=0xfefefcfcfefefcfcfefefcfcfefefcfc
def w600:=0x33ff000033ff000033ff000033ff0000
def w601:=0x88aa888888aa888888aa888888aa8888
def w602:=0x22022202220222022202220222022202
def w603:=0x22222200222222002222220022222200
def w604:=0xfefeeeeefefeeeeefefeeeeefefeeeee
def w605:=0xccaaee00ccaaee00ccaaee00ccaaee
def w606:=0x77335500773355007733550077335500
def w607:=0xffffaa88ffffaa88ffffaa88ffffaa88
def w608:=0x44544454445444544454445444544454
def w609:=0xceceeeeececeeeeececeeeeececeeeee
def w610:=0xeecceeeeeecceeeeeecceeeeeecceeee
def w611:=0x44f444f444f444f444f444f444f444f4
def w612:=0xeeee4444eeee4444eeee4444eeee4444
def w613:=0x40f040f040f040f040f040f040f040f0
def w614:=0xeeaacc00eeaacc00eeaacc00eeaacc00
def w615:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w616:=0xf4f44444f4f44444f4f44444f4f44444
def w617:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w618:=0xdcdcfcfcdcdcfcfcdcdcfcfcdcdcfcfc
def w619:=0xfafafaf0fafafaf0fafafaf0fafafaf0
def w620:=0x4444eeee4444eeee4444eeee4444eeee
def w621:=0x1010f0f01010f0f01010f0f01010f0f0
def w622:=0x44ff000044ff000044ff000044ff0000
def w623:=0xffbbff00ffbbff00ffbbff00ffbbff00
def w624:=0xee00ee00ee00ee00ee00ee00ee00ee
def w625:=0xa000a000a000a000a000a000a000a000
def w626:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w627:=0x44004400440044004400440044004400
def w628:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w629:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w630:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w631:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w632:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w633:=0xcccc00cccccc00cccccc00cccccc00cc
def w634:=0x5f005f005f005f005f005f005f005f00
def w635:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w636:=0xcccc8888cccc8888cccc8888cccc8888
def w637:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w638:=0xcccccc00cccccc00cccccc00cccccc00
def w639:=0xeeee0000eeee0000eeee0000eeee0000
def w640:=0xeeee0000eeee0000eeee0000eeee
def w641:=0xffffffff00000000ffffffff00000000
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
def s2_T : Nat := 0x24e024e024e024e024e024e024e024e
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s2_t : Tabs := (2,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,0)) (RL (6,7))) (RN (RL (1,5)) (RL (3,7)))) (RN (RN (RL (1,0)) (RL (3,11))) (RN (RL (9,11)) (RL (6,14))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w3,w0,w1,w4],[1,4,6,8,2]),([w5,w0,w1,w2],[2,5,3,7,1])]
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
noncomputable def s2_G4x0:=[([w0,w1,w2,w4],[1,2,3,6,4,8,5,7,0,10,9])]
noncomputable def s2_D4 : BTree StP := (BL s2_G4x0)
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0x66666666666666666666666666666666
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w0,w1],[1,2,3,4])]
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 (rfl)
def s4_T : Nat := 0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (2,6))) (RL (1,0))) (RN (RN (RL (7,5)) (RL (1,5))) (RL (7,6)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w0,w1,w2],[1,2,3,4,5,6])]
noncomputable def s4_D3 : BTree StP := (BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x8efa8efa8efa8efa8efa8efa8efa8efa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3]),(0x44444444444444444444444444444444,3,[2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,mkSlice (w:=2) s5_B s3_B s3_L rfl,mkSlice (w:=8) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s5_t : Tabs := (3,19,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (10,8)) (RL (6,14))) (RL (9,13))) (RN (RL (4,12)) (RL (9,8)))) (RN (RN (RN (RL (15,14)) (RL (6,2))) (RL (9,12))) (RN (RL (10,2)) (RL (4,2))))) (RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (5,13))) (RN (RL (10,14)) (RL (3,2)))) (RN (RN (RL (4,0)) (RL (4,14))) (RN (RL (15,13)) (RL (4,8)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w0,w6,w7],[3,2,8,9,20]),([w8,w9,w7],[2,3,10,6])]
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w10,w1,w7,w11],[1,8,2,9,6,20,21]),([w0,w9,w7,w11],[1,8,9,2,6,20]),([w12,w0,w9,w7],[1,9,8,4,3,0,20])]
noncomputable def s5_G3x1:=[([w0,w9,w2,w13],[1,8,2,3,10,21]),([w14,w0,w2,w4],[2,9,4,13,5]),([w15,w0,w9,w7],[2,10,6,3,8,4,0])]
noncomputable def s5_G3x2:=[([w16,w2,w11,w4],[7,5,20]),([w0,w6,w2,w4],[3,2,8,9,5,0,20]),([w0,w1,w7,w17],[2,3,6,7,9,21,22]),([w8,w1,w2,w4],[2,3,10,7,6,9]),([w0,w9,w7,w17],[2,3,10,6,1,9]),([w8,w9,w2,w4],[2,3,6,8,10,7,1,0])]
noncomputable def s5_D3 : BTree StP := (BN (BL s5_G3x0) (BN (BL s5_G3x1) (BL s5_G3x2)))
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x2 : K true s5_T s5_t 2 s5_D2 s5_G3x2 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LN (LL s5_B s5_W s5_I2 s5_C3x1) (LL s5_B s5_W s5_I2 s5_C3x2)))
noncomputable def s5_G4x0:=[([w12,w0,w1,w7,w4],[1,2,4,7,8,9,3,5,13,15,0,20,21])]
noncomputable def s5_G4x1:=[([w0,w1,w7,w11,w4],[1,8,7,3,2,9,10,4,6,0,20,21]),([w0,w1,w2,w18,w4],[1,2,3,10,8,4,6,12,16,20,21,22]),([w19,w0,w1,w2,w4],[1,2,10,7,8,4,6,11,20,21]),([w15,w0,w1,w2,w4],[2,10,7,3,6,0,22,20]),([w15,w0,w9,w2,w4],[2,3,10,6,8,7,0,22,20,21])]
noncomputable def s5_G4x2:=[([w20,w0,w1,w11,w4],[1,8,10,9,4,5,2,7,12,20,21]),([w20,w12,w0,w1,w4],[1,2,5,8,13,4,3,7,6,12,15,21]),([w0,w1,w2,w17,w4],[2,3,17,6,0,22,20,21]),([w0,w9,w2,w17,w4],[2,3,10,6,1,12,0,22,20,21])]
noncomputable def s5_G4x3:=[([w12,w16,w0,w2,w4],[7,5,2,8,9,13,0,20])]
noncomputable def s5_G4x4:=[([w10,w1,w2,w11,w4],[1,8,10,3,2,9,11,0,20,21]),([w0,w9,w2,w11,w4],[1,8,10,9,2,0,20,21]),([w21,w0,w1,w2,w4],[1,8,10,2,3,7,9,4,6,12,13]),([w22,w0,w1,w2,w4],[1,7,10,8,9,4,3,5,6,20,22]),([w0,w23,w1,w2,w4],[1,2,9,4,13,8,7,5,12,20,22]),([w24,w0,w1,w2,w4],[2,4,1,9,13,3,17,15,22,20]),([w0,w9,w25,w2,w4],[4,9,10,8,2,6,20]),([w0,w26,w1,w2,w4],[1,4,10,17,9,8,3,20,22])]
noncomputable def s5_G4x5:=[([w12,w0,w9,w2,w4],[1,5,8,10,9,3,0,20,22])]
noncomputable def s5_G4x6:=[([w12,w1,w2,w11,w4],[1,7,5,8,0,20]),([w10,w0,w1,w7,w2],[1,8,2,7,4,10,16,0,20,21]),([w0,w1,w2,w27,w4],[3,4,8,9,14,7,18,22,20]),([w20,w0,w1,w7,w2],[1,8,3,13,21])]
noncomputable def s5_G4x7:=[([w0,w1,w2,w13,w4],[1,2,3,9,4,8,7,10,0]),([w16,w0,w2,w4],[2,7,8,9,5,4,13,0,20,22]),([w0,w9,w1,w7,w2],[2,3,4,10,7,15,18,0,20,21]),([w0,w9,w7,w2],[1,8,2,3,4,10,0,20,21]),([w0,w1,w2,w28,w4],[1,4,7,10,8,9,2])]
noncomputable def s5_D4 : BTree StP := (BN (BN (BL []) (BN (BL s5_G4x0) (BN (BL s5_G4x1) (BL s5_G4x2)))) (BN (BN (BL s5_G4x3) (BL s5_G4x4)) (BN (BL s5_G4x5) (BN (BL s5_G4x6) (BL s5_G4x7)))))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x4 : K true s5_T s5_t 3 s5_D3 s5_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x5 : K true s5_T s5_t 3 s5_D3 s5_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x6 : K true s5_T s5_t 3 s5_D3 s5_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x7 : K true s5_T s5_t 3 s5_D3 s5_G4x7 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LN levelEmpty (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LN (LL s5_B s5_W s5_I3 s5_C4x1) (LL s5_B s5_W s5_I3 s5_C4x2)))) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x3) (LL s5_B s5_W s5_I3 s5_C4x4)) (LN (LL s5_B s5_W s5_I3 s5_C4x5) (LN (LL s5_B s5_W s5_I3 s5_C4x6) (LL s5_B s5_W s5_I3 s5_C4x7)))))
noncomputable def s5_G5x0:=[([w0,w1,w2,w11,w4],[1,7,10,8,3,9,0,2,20,21]),([w10,w0,w1,w2,w4],[1,4,8,6,2,10,9,0,20,21]),([w0,w9,w1,w2,w4],[2,3,4,6,10,0,20,22,21]),([w0,w9,w2,w4],[2,3,4,6,1,8,10,9,0,20,21,22]),([w29,w0,w2,w4],[2,3,1,8,7,12,10,20,21]),([w0,w1,w7,w2,w4],[1,2,3,8,7,4,0,19,10,21,20,22]),([w20,w0,w1,w2,w4],[1,3,8,13,10,4,17,19,0,7,21,20,22])]
noncomputable def s5_G5x1:=[([w12,w0,w1,w2,w4],[1,7,5,2,8,9,13,0,3,20,21]),([w0,w30,w1,w2,w4],[2,3,7,17,4,9,8,20,0,22,21]),([w31,w0,w1,w2,w4],[3,7,10,14,4,9,1,20,0,22,21])]
noncomputable def s5_D5 : BTree StP := (BN (BL []) (BN (BL s5_G5x0) (BL s5_G5x1)))
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x1 : K true s5_T s5_t 4 s5_D4 s5_G5x1 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LN levelEmpty (LN (LL s5_B s5_W s5_I4 s5_C5x0) (LL s5_B s5_W s5_I4 s5_C5x1)))
noncomputable def s5_G6x0:=[([w0,w1,w2,w4],[1,2,3,4,7,10,8,9,0,20,21])]
noncomputable def s5_D6 : BTree StP := (BL s5_G6x0)
set_option maxHeartbeats 0 in theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0xaff8aff8aff8aff8aff8aff8aff8aff8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x11111111111111111111111111111111,3,[2,3]),(0x44444444444444444444444444444444,3,[2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s3_B s3_L rfl,mkSlice (w:=2) s6_B s3_B s3_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s6_t : Tabs := (2,12,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (13,12)) (RL (4,2))) (RL (4,12))) (RN (RN (RL (3,1)) (RL (8,12))) (RL (10,2)))) (RN (RN (RN (RL (3,2)) (RL (13,1))) (RL (10,14))) (RN (RN (RL (4,0)) (RL (6,12))) (RL (9,1))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w0,w1,w7,w32],[1,2,4,5,6,7,10]),([w33,w1,w2,w4],[1,2,6,7,8,11,10]),([w26,w1,w2,w4],[1,2,4,5,3,9,10,12])]
noncomputable def s6_D3 : BTree StP := (BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w0,w1,w7,w2,w4],[1,2,3,4,7,5,6,8,9,0,13,14]),([w0,w1,w2,w4,w32],[1,2,3,5,6,4,7,11,12,0,13,14]),([w34,w0,w1,w2,w4],[1,2,6,7,8,11,4,5,10,0,13,14]),([w20,w0,w1,w2,w4],[1,3,2,4,5,6,7,9,10,12,0,13,14])]
noncomputable def s6_D4 : BTree StP := (BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w0,w1,w2,w4],[1,2,4,5,6,7,0,13,14])]
noncomputable def s6_D5 : BTree StP := (BL s6_G5x0)
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x99b899b899b899b899b899b899b899b8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x33333333333333333333333333333333,3,[2,3,0]),(0xf000f000f000f000f000f000f000f00,3,[0,1]),(0xf000f000f000f000f000f000f000f000,3,[0,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSliceN (w:=8) s7_B s3_B s3_L rfl,mkSliceN (w:=12) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s7_t : Tabs := (3,11,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (4,6)) (RL (11,13))) (RL (4,0))) (RN (RN (RL (8,9)) (RL (8,10))) (RL (5,13)))) (RN (RN (RN (RL (11,9)) (RL (3,1))) (RL (8,0))) (RN (RL (7,6)) (RL (5,1))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w1,w35,w2,w4],[6,5,7,8,2,1,4,9,10,14]),([w36,w0,w1,w2,w4],[6,5,7,8,1,11,2,4,14]),([w29,w0,w1,w2],[4,3,1,6,7,10,12,13])]
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w0,w1,w2,w4],[1,2,4,6,7,12,0,14,13])]
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0xacacacacacacacacacacacacacacacac
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,5,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (2,6))) (RN (RL (7,6)) (RL (5,1)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0:=[([w0,w1,w2],[1,2,3,4,5])]
noncomputable def s8_D2 : BTree StP := (BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearchT s8_B s8_I2 63 (rfl)
def s9_T : Nat := 0x18181818181818181818181818181818
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,9,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (4,6)) (RL (3,5))) (RL (4,0))) (RN (RL (4,5)) (RL (3,0)))) (RN (RN (RL (3,1)) (RL (3,7))) (RN (RL (3,2)) (RL (3,6))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w0,w1,w37],[1,3,4,2,6]),([w0,w1,w38],[1,2,3,4,5]),([w0,w39,w2],[1,2,5,6]),([w40,w1,w2],[1,4,5,6,2])]
noncomputable def s9_G2x1:=[([w0,w1,w41],[1,2,3,4,6]),([w0,w42,w2],[1,2,5,6]),([w1,w43,w2],[2,3,5,6,1]),([w31,w44,w0],[3,4,9])]
noncomputable def s9_G2x2:=[([w45,w35,w2],[5,6,7]),([w0,w46,w1],[2,3,4,1,5]),([w47,w0,w2],[1,2,3,4]),([w48,w0,w2],[1,2,3,4]),([w3,w12,w1],[1,2,8]),([w49,w1,w2],[1,2,3,4]),([w50,w1,w2],[1,2,3,4])]
noncomputable def s9_D2 : BTree StP := (BN (BL s9_G2x0) (BN (BL s9_G2x1) (BL s9_G2x2)))
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x1 : K true s9_T s9_t 1 s9_D1 s9_G2x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x2 : K true s9_T s9_t 1 s9_D1 s9_G2x2 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LN (LL s9_B s9_W s9_I1 s9_C2x0) (LN (LL s9_B s9_W s9_I1 s9_C2x1) (LL s9_B s9_W s9_I1 s9_C2x2)))
noncomputable def s9_G3x0:=[([w51,w0,w1,w2],[1,2,3,4,5,6,8,0]),([w3,w0,w1,w2],[1,2,3,4,5,6,0]),([w0,w1,w2,w52],[3,4,1,2,5,6,9,0]),([w44,w0,w1,w2],[3,4,1,2,5,6,0])]
noncomputable def s9_G3x1:=[([w45,w0,w1,w2],[5,6,1,2,3,4,0]),([w0,w1,w35,w2],[5,6,1,2,3,4,0]),([w36,w0,w1,w2],[5,6,1,2,3,4,7,0]),([w53,w0,w1,w2],[5,6,1,2,3,4,7,0]),([w0,w1,w2,w11],[1,2,3,4,5,6,8,0]),([w12,w0,w1,w2],[1,2,3,4,5,6,0]),([w0,w30,w1,w2],[3,4,1,2,5,6,9,0]),([w31,w0,w1,w2],[3,4,1,2,5,6,0])]
noncomputable def s9_D3 : BTree StP := (BN (BL s9_G3x0) (BL s9_G3x1))
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x1 : K true s9_T s9_t 2 s9_D2 s9_G3x1 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LL s9_B s9_W s9_I2 s9_C3x0) (LL s9_B s9_W s9_I2 s9_C3x1))
noncomputable def s9_G4x0:=[([w0,w1,w2],[1,2,3,4,5,6,0])]
noncomputable def s9_D4 : BTree StP := (BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 63 (rfl)
def s10_T : Nat := 0x18899b8018899b8018899b8018899b8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,5,[2,3,4,0]),(0x11111111111111111111111111111111,3,[3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[4,3,1,0]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[3,4,1]),(0xf000f000f000f000f000f000f000f0,3,[4,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[4,2,0,1]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3]),(0x3333000033330000333300003333,3,[2,3,0]),(0xff000000ff000000ff000000ff,3,[0,2,1]),(0xf0000000f0000000f0000000f00,3,[0,1]),(0xf0000000f0000000f0000000f000,3,[0,1]),(0xf0f00000f0f00000f0f00000f0f0000,5,[0,1,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s2_B s2_L rfl,mkSlice (w:=0) s10_B s1_B s1_L rfl,mkSliceN (w:=4) s10_B s5_B s5_L rfl,mkSliceN (w:=5) s10_B s4_B s4_L rfl,mkSliceN (w:=4) s10_B s1_B s1_L rfl,mkSliceN (w:=8) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSlice (w:=0) s10_B s1_B s1_L rfl,mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSliceN (w:=8) s10_B s3_B s3_L rfl,mkSliceN (w:=12) s10_B s3_B s3_L rfl,mkSlice (w:=16) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(2,3,2),(2,2,0)]))) (RL (2,[(0,3,2),(0,3,1),(3,5,2)]))) (RN (RN (RL (11,[(0,0,1),(1,0,1)])) (RL (2,[(1,2,0),(0,3,4)]))) (RL (11,[(1,1,2),(0,0,3)])))) (RN (RN (RN (RL (7,[])) (RL (6,[(3,1,3)]))) (RL (11,[(1,1,2)]))) (RN (RL (9,[(0,0,1)])) (RL (2,[(2,3,2),(1,4,0)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (2,[(0,3,1),(3,4,2)]))) (RL (11,[(3,0,2)]))) (RN (RL (5,[(3,3,1)])) (RL (11,[(2,0,1),(3,3,2)])))) (RN (RN (RN (RL (0,[(3,3,1)])) (RL (11,[(1,0,2),(3,1,3)]))) (RL (2,[(1,2,0)]))) (RN (RL (6,[(1,0,1)])) (RL (11,[(3,0,1),(3,3,2)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,3,2)])) (RL (2,[(2,3,1)]))) (RL (11,[(1,0,2)]))) (RN (RN (RL (8,[])) (RL (11,[(2,1,2),(3,1,2)]))) (RL (11,[(2,0,1)])))) (RN (RN (RN (RL (2,[(0,3,2),(3,4,3)])) (RL (2,[(2,2,0),(3,4,1)]))) (RL (11,[(3,1,2)]))) (RN (RL (11,[(1,0,1)])) (RL (5,[(3,2,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (2,[(3,2,1),(3,4,3)]))) (RL (2,[(2,3,0)]))) (RN (RL (2,[(0,3,2),(0,3,1)])) (RL (5,[(2,2,3),(1,4,0)])))) (RN (RN (RN (RL (5,[(0,2,3),(1,4,1)])) (RL (11,[(0,1,2),(2,0,3)]))) (RL (2,[(2,3,2)]))) (RN (RL (2,[(0,3,1)])) (RL (2,[(2,3,2),(1,2,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(0,2,1)]))) (RL (2,[(0,3,2),(0,3,1),(1,2,0)]))) (RN (RN (RL (5,[(0,2,3),(1,2,3)])) (RL (2,[(2,2,0),(3,4,3)]))) (RL (11,[(2,1,2)])))) (RN (RN (RN (RL (11,[(0,0,1)])) (RL (2,[(2,2,0)]))) (RL (11,[(1,1,2),(3,0,3)]))) (RN (RL (9,[])) (RL (11,[(3,0,1)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (2,[(0,2,1),(2,3,4)]))) (RL (0,[(2,0,2)]))) (RN (RL (10,[])) (RL (6,[(2,0,1)])))) (RN (RN (RN (RL (4,[])) (RL (11,[(0,1,2),(1,0,3)]))) (RL (2,[(0,3,2),(1,4,0)]))) (RN (RL (11,[(0,0,2)])) (RL (5,[(3,2,3),(1,4,0)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(0,3,1),(1,4,2)]))) (RL (11,[(2,0,2)]))) (RN (RL (5,[(1,3,1)])) (RL (5,[(2,2,3)])))) (RN (RN (RN (RL (5,[(0,2,3)])) (RL (2,[(0,3,1),(1,2,0)]))) (RL (2,[(3,2,1)]))) (RN (RL (5,[(1,2,3)])) (RL (11,[(3,0,1),(1,3,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (2,[(0,3,1),(2,2,4),(1,5,0)]))) (RL (2,[(0,3,2),(1,2,0)]))) (RN (RL (2,[(0,3,2),(0,3,1),(1,5,2)])) (RL (11,[(2,0,1),(1,3,2)])))) (RN (RN (RN (RL (5,[(0,2,3),(3,4,1)])) (RL (2,[(2,3,0),(1,4,2)]))) (RL (11,[(0,1,2)]))) (RN (RL (11,[(0,0,2),(1,3,1)])) (RL (11,[(0,0,2),(3,3,1)]))))))))
def s10_t : Tabs := (83,74,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (24,10))) (RL (19,21))) (RN (RL (5,13)) (RL (7,6)))) (RN (RN (RN (RL (11,9)) (RL (24,20))) (RL (3,18))) (RN (RL (15,14)) (RL (4,1))))) (RN (RN (RN (RN (RL (8,0)) (RL (8,26))) (RL (11,2))) (RN (RL (19,18)) (RL (5,9)))) (RN (RN (RL (24,26)) (RL (5,0))) (RN (RL (8,16)) (RL (19,1)))))) (RN (RN (RN (RN (RN (RL (23,22)) (RL (15,10))) (RL (7,2))) (RN (RL (3,2)) (RL (5,20)))) (RN (RN (RL (5,1)) (RL (24,27))) (RN (RL (8,10)) (RL (11,1))))) (RN (RN (RN (RN (RL (4,20)) (RL (8,25))) (RL (15,31))) (RN (RL (24,16)) (RL (4,14)))) (RN (RN (RL (24,25)) (RL (3,13))) (RN (RL (15,13)) (RL (7,13))))))) (RN (RN (RN (RN (RN (RN (RL (8,9)) (RL (4,22))) (RL (19,27))) (RN (RL (5,21)) (RL (4,13)))) (RN (RN (RN (RL (24,28)) (RL (7,21))) (RL (19,2))) (RN (RL (12,14)) (RL (24,18))))) (RN (RN (RN (RN (RL (23,31)) (RL (24,9))) (RL (23,21))) (RN (RL (12,28)) (RL (12,0)))) (RN (RN (RL (12,13)) (RL (8,1))) (RN (RL (3,27)) (RL (19,20)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (8,13))) (RL (19,26))) (RN (RL (11,10)) (RL (4,21)))) (RN (RN (RL (19,17)) (RL (8,2))) (RN (RL (4,16)) (RL (3,17))))) (RN (RN (RN (RN (RL (11,27)) (RL (3,21))) (RL (19,16))) (RN (RL (3,0)) (RL (3,9)))) (RN (RN (RL (5,6)) (RL (23,28))) (RN (RL (3,1)) (RL (23,20)))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w54,w55,w56,w57],[7,8,5,6,9,10,3]),([w54,w58,w55,w57],[7,8,14,12,5,6,9]),([w59,w60,w4,w57],[3,5,6,9,10,11]),([w61,w55,w62,w57],[6,5,7,9,10,8]),([w61,w55,w63,w57],[3,6,7,8,9,33,1,81]),([w64,w61,w55,w4],[5,6,2,33,3]),([w65,w61,w55,w4],[5,6,7,8,3,10,9])]
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w66,w0,w67,w4,w57],[1,8,10,11,16,43,13,18]),([w66,w68,w2,w4,w57],[3,6,10,16,43,11,2,83]),([w66,w1,w67,w4,w57],[3,2,6,5,10,16,43,11]),([w45,w55,w2,w69,w57],[5,6,8,7,1,3,9,13,12]),([w45,w55,w67,w4,w57],[5,6,10,1,3,9,13,11,12]),([w0,w70,w1,w71,w4],[1,6,5,12,10,11,15,2]),([w72,w73,w74,w0,w1],[9,13,7,8,100]),([w75,w0,w76,w2,w4],[7,9,8,52,2,18,4,10])]
noncomputable def s10_G4x1:=[([w77,w45,w23,w55,w57],[7,8,1,3,9,13,10,12]),([w78,w55,w2,w4,w57],[1,43,3,9,7,8,10,11])]
noncomputable def s10_G4x2:=[([w54,w55,w4,w57],[3,5,7,8,14,12,9,6,10,0]),([w61,w55,w4,w57],[3,5,6,7,2,33,9,8,10,0]),([w74,w79,w1,w80,w57],[3,5,7,8,13,15,14,9,10,19,31,47]),([w81,w1,w82,w62,w57],[10,12,9,20,11,23,17,6,101]),([w83,w81,w1,w62,w57],[8,3,6,11,10,7,2,9,20,17,127]),([w81,w1,w55,w62,w57],[3,6,7,11,10,8,12,20])]
noncomputable def s10_G4x3:=[([w84,w45,w85,w55,w57],[7,8,1,13,9,19,10,12,88]),([w36,w29,w81,w62,w57],[3,12,11,17,20,6,27,2,5,125,100]),([w81,w86,w55,w4,w57],[6,5,8,11,20,81,106])]
noncomputable def s10_G4x4:=[([w66,w2,w87,w4,w57],[3,5,8,18,15,6,16,43]),([w45,w2,w88,w4,w57],[5,6,8,7,1,2,19,3,12]),([w36,w44,w29,w0,w89],[10,11,17,18,27,7,2,125]),([w36,w90,w29,w0,w57],[10,11,27,3,12,20,43,2,100,125]),([w0,w1,w71,w91,w57],[11,31,2,6,5,24,134]),([w0,w92,w1,w2,w57],[1,3,5,6,8,15,18,27,41])]
noncomputable def s10_G4x5:=[([w45,w1,w93,w67,w57],[10,15,1,3,13,20,11,2,24]),([w45,w85,w55,w2,w57],[7,8,4,5,1,9,10,12,99,88]),([w45,w80,w55,w2,w57],[5,6,7,8,2,3,9,1,12]),([w45,w55,w63,w2,w57],[5,6,7,8,9,13,1,3,12]),([w55,w2,w4,w94,w57],[1,13,3,9,6,5,10,11]),([w53,w1,w93,w67,w57],[10,2,3,20,43,11,24,15,1,38]),([w0,w52,w4,w95,w96],[3,10,33,11,18,26,20,4,81])]
noncomputable def s10_G4x6:=[([w97,w98,w45,w4,w57],[7,8,10,11,3,9,5,13,2,33,43]),([w44,w29,w74,w99,w57],[8,10,11,15,22,3,19,14,81,87]),([w44,w29,w0,w95,w57],[3,10,27,1,13,20,11,43,81,100]),([w100,w81,w55,w4,w57],[6,7,8,3,11,9,25,81]),([w29,w0,w101,w102,w1],[3,14,8,22,11,5,9,17,6,96]),([w103,w74,w81,w1,w57],[9,13,3,6,100,104]),([w44,w104,w1,w4,w57],[3,6,7,8,10,4,1,81])]
noncomputable def s10_G4x7:=[([w44,w45,w80,w82,w57],[7,8,15,17,3,20,10,33]),([w105,w106,w74,w1,w57],[7,8,15,9,1,14,10]),([w29,w0,w2,w95,w96],[1,3,6,10,11,13,24,43,2,100,128]),([w100,w0,w107,w55,w57],[7,8,12,5,6,11,4,10,96])]
noncomputable def s10_G4x8:=[([w44,w45,w80,w55,w57],[7,8,2,5,6,10,11,12,1,47]),([w108,w0,w1,w4,w57],[1,2,6,7,8,10,11,23,16,26]),([w36,w81,w109,w4,w57],[8,11,13,17,18,3,20,2,81]),([w110,w0,w1,w2,w4],[3,7,8,10,13,11,17,34,37,26,43]),([w111,w112,w113,w1,w57],[7,8,31,26,96])]
noncomputable def s10_G4x9:=[([w97,w45,w55,w63,w57],[7,8,5,6,10,12,1,0]),([w44,w29,w78,w4,w57],[3,7,10,11,22,20,9,81]),([w105,w74,w1,w80,w57],[3,7,8,14,9,1,15,95]),([w111,w0,w113,w1,w57],[7,8,31,26,96]),([w100,w112,w1,w107,w57],[3,8,7,14,6,96,81])]
noncomputable def s10_G4x10:=[([w84,w45,w55,w114,w57],[7,8,5,6,1,13,11,12,25]),([w44,w79,w55,w4,w57],[6,7,8,3,31,9,47,81]),([w97,w61,w55,w4,w57],[6,7,8,3,9,33,0,81]),([w72,w0,w102,w1,w115],[5,9,13,17,12,100]),([w116,w112,w1,w86,w4],[2,19,6,5,7,100])]
noncomputable def s10_G4x11:=[([w44,w45,w82,w62,w57],[7,8,3,20,17,11,31,5,6,23,91]),([w44,w45,w55,w62,w57],[7,8,5,6,2,14,11,12,31]),([w117,w55,w2,w4,w57],[1,15,3,9,5,10,11,23]),([w61,w55,w2,w4,w57],[5,6,7,9,8,13,38,3]),([w97,w45,w55,w62,w57],[7,8,5,6,11,12,14,0]),([w59,w55,w2,w4,w57],[3,5,6,8,9,13,10,11,0,81]),([w105,w74,w1,w56,w57],[7,9,8,1,5,15,14,11,23,6,82]),([w105,w74,w1,w62,w57],[3,7,12,9,8,10,5,14,15,6,23])]
noncomputable def s10_G4x12:=[([w118,w55,w2,w4,w57],[1,3,5,8,10,11,2,23,81]),([w44,w29,w74,w79,w57],[5,7,15,14,3,8,10,13,19,82]),([w29,w0,w79,w62,w57],[14,10,17,6,15,27,5,83,84,100,81]),([w100,w0,w55,w62,w57],[7,12,8,5,6,10,9,11,96])]
noncomputable def s10_G4x13:=[([w119,w105,w0,w1,w4],[7,8,15,26,12,17,23,14]),([w120,w112,w121,w1,w4],[6,9,13,5,7,100])]
noncomputable def s10_G4x14:=[([w45,w60,w4,w57,w122],[5,6,10,11,3,9,7,12,0]),([w45,w2,w123,w4,w57],[5,6,8,1,3,9,13,39,12]),([w72,w100,w0,w1,w4],[3,14,5,7,8,17,12,13,9]),([w72,w29,w0,w102,w1],[3,14,5,17,7,8,10,6,100]),([w124,w0,w113,w1,w57],[1,8,7,31,96])]
noncomputable def s10_G4x15:=[([w66,w0,w125,w4,w57],[1,8,10,11,16,43,13,17,30]),([w74,w79,w1,w62,w57],[3,13,31,5,15,14,19,23,6,82]),([w112,w126,w2,w57,w96],[3,10,11,6,5,7,15,83]),([w0,w86,w55,w62,w57],[3,5,6,7,9,10,8,2,100]),([w103,w0,w102,w1,w57],[3,9,13,6,100,104]),([w127,w10,w1,w4,w57],[10,33,26,11,17,34,15,5,83])]
noncomputable def s10_D4 : BTree StP := (BN (BN (BN (BN (BL s10_G4x0) (BL s10_G4x1)) (BN (BL s10_G4x2) (BL s10_G4x3))) (BN (BN (BL s10_G4x4) (BL s10_G4x5)) (BN (BL s10_G4x6) (BN (BN (BL s10_G4x7) (BL s10_G4x8)) (BL s10_G4x9))))) (BN (BN (BN (BL s10_G4x10) (BN (BL s10_G4x11) (BL s10_G4x12))) (BL s10_G4x13)) (BN (BL s10_G4x14) (BL s10_G4x15))))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x2 : K true s10_T s10_t 3 s10_D3 s10_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x3 : K true s10_T s10_t 3 s10_D3 s10_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x4 : K true s10_T s10_t 3 s10_D3 s10_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x5 : K true s10_T s10_t 3 s10_D3 s10_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x6 : K true s10_T s10_t 3 s10_D3 s10_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x7 : K true s10_T s10_t 3 s10_D3 s10_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x8 : K true s10_T s10_t 3 s10_D3 s10_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x9 : K true s10_T s10_t 3 s10_D3 s10_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x10 : K true s10_T s10_t 3 s10_D3 s10_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x11 : K true s10_T s10_t 3 s10_D3 s10_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x12 : K true s10_T s10_t 3 s10_D3 s10_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x13 : K true s10_T s10_t 3 s10_D3 s10_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x14 : K true s10_T s10_t 3 s10_D3 s10_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x15 : K true s10_T s10_t 3 s10_D3 s10_G4x15 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LL s10_B s10_W s10_I3 s10_C4x1)) (LN (LL s10_B s10_W s10_I3 s10_C4x2) (LL s10_B s10_W s10_I3 s10_C4x3))) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x4) (LL s10_B s10_W s10_I3 s10_C4x5)) (LN (LL s10_B s10_W s10_I3 s10_C4x6) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x7) (LL s10_B s10_W s10_I3 s10_C4x8)) (LL s10_B s10_W s10_I3 s10_C4x9))))) (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x10) (LN (LL s10_B s10_W s10_I3 s10_C4x11) (LL s10_B s10_W s10_I3 s10_C4x12))) (LL s10_B s10_W s10_I3 s10_C4x13)) (LN (LL s10_B s10_W s10_I3 s10_C4x14) (LL s10_B s10_W s10_I3 s10_C4x15))))
noncomputable def s10_G5x0:=[([w45,w55,w2,w4,w57],[5,6,8,18,10,1,3,13,20,11,24,81]),([w45,w128,w2,w4,w57],[1,5,7,8,9,10,13,12,11,23,81,82]),([w129,w1,w130,w2,w4,w57],[1,13,3,7,10,11,22,86,81]),([w131,w45,w55,w2,w4,w57],[10,1,3,9,13,11,2,5,7,12,0,92,98]),([w29,w45,w132,w2,w4,w57],[7,10,8,11,34,13,3,20,26,12,43,87]),([w0,w1,w133,w93,w57],[1,3,10,11,13,20,24,81,88,125,100]),([w0,w1,w2,w134,w135],[1,3,6,5,8,11,13,10,19,18,24,81,129]),([w0,w55,w2,w4,w135],[1,5,6,8,11,12,81,88,93]),([w36,w0,w1,w67,w134,w57],[7,11,8,4,1,3,13,20,18,24,9,99,88]),([w0,w1,w93,w2,w87,w57],[5,6,8,22,17,26,63,127,88,81]),([w29,w53,w132,w2,w4,w57],[7,10,11,22,3,20,6,43,13,1,87]),([w0,w55,w2,w136,w57],[1,9,10,20,11,38,106,81,88]),([w0,w1,w55,w2,w69,w57],[5,6,8,7,25,31,1,2,0,106,96]),([w0,w1,w55,w67,w4,w57],[5,10,20,31,11,2,0,106,88,96]),([w0,w1,w137,w4,w57],[7,13,6,38,8,100,81,104]),([w0,w1,w138,w52,w4,w57],[3,2,5,6,8,10,18,4,12,78,96]),([w139,w0,w1,w2,w4,w57],[6,8,7,23,10,13,31,11,96,115]),([w140,w0,w1,w2,w4,w57],[1,7,8,10,11,12,34,15,55,5,93]),([w141,w0,w1,w142,w4,w57],[1,7,8,10,11,12,34,5,93]),([w141,w1,w2,w143,w4,w57],[1,5,6,12,8,2,3,18,19,81,78,80]),([w141,w0,w1,w2,w69,w57],[1,5,8,7,12,34,15,14,3,78,86,96]),([w141,w0,w1,w67,w4,w57],[5,10,12,11,34,1,2,15,3,78,96])]
noncomputable def s10_G5x1:=[([w144,w1,w2,w4,w57],[2,3,5,7,10,38,6,8,24,11,43,81]),([w144,w45,w2,w4,w57],[5,7,10,6,1,8,13,38,24,11,43,3,81]),([w45,w55,w7,w2,w4,w57],[7,8,1,3,9,13,22,14,25,6,11,12,92]),([w45,w74,w1,w2,w69,w57],[5,8,7,15,1,19,13,14,9,36,0,96,97]),([w45,w74,w1,w67,w4,w57],[7,8,11,1,3,5,15,13,6,9,0,96,82]),([w145,w105,w0,w1,w4,w57],[5,15,26,12,17,6,10,7,3,83,82,81]),([w0,w1,w146,w4,w135],[1,5,6,8,11,12,81,88,93]),([w0,w126,w1,w2,w87,w57],[3,2,7,8,5,6,31,135,82]),([w53,w74,w1,w2,w69,w57],[5,8,7,12,3,31,14,15,20,9,99,82]),([w53,w74,w1,w67,w4,w57],[7,11,8,12,3,31,1,20,6,33,82,96]),([w147,w0,w2,w4,w57],[8,9,10,11,13,36,88,81,93]),([w0,w1,w148,w4,w135],[6,8,10,12,11,13,81,88,93]),([w149,w10,w0,w1,w2,w4],[22,60,18,65,3,17,34,5,100,96]),([w112,w1,w2,w150,w57],[9,10,15,7,13,11,22,96,81]),([w112,w1,w2,w4,w135],[1,3,5,6,7,8,10,13,20,11,12,81]),([w112,w1,w2,w136,w57],[2,3,10,13,7,11,22,96,81]),([w151,w0,w1,w2,w115,w57],[2,8,18,3,6,13,31,23,5,1,82,115]),([w0,w1,w2,w152,w4,w57],[1,2,3,5,6,12,8,18,78,81,80])]
noncomputable def s10_G5x2:=[([w45,w55,w148,w4,w57],[5,6,7,10,8,1,3,13,11,19,9,12,81,98]),([w144,w55,w2,w4,w57],[5,7,10,6,3,8,9,38,24,11,43,1,81]),([w10,w99,w1,w2,w4,w57],[1,7,10,11,22,9,8,43,87,81]),([w141,w55,w2,w4,w57],[1,3,5,6,10,12,11,20,81,88]),([w81,w1,w93,w2,w4,w57],[7,13,20,8,11,12,17,14,5,33,88,127]),([w153,w1,w93,w2,w4,w57],[10,13,11,24,20,17,5,33,127,93,83]),([w53,w0,w1,w67,w91,w57],[10,6,5,11,31,2,24,13,20,33,0,134,96,88]),([w0,w1,w154,w4,w57],[3,2,8,10,11,100,81,88]),([w155,w0,w132,w2,w4,w57],[3,7,10,11,8,13,9,20,26,88,87]),([w156,w0,w1,w67,w4,w57],[3,2,10,34,5,11,13,26,78,88,96]),([w157,w158,w0,w1,w2,w4],[10,19,34,11,61,26,22,18,111,81]),([w0,w1,w25,w67,w4,w57],[1,6,5,12,7,10,11,18,2]),([w0,w1,w159,w4,w57],[1,6,5,10,20,12,11,2,96,122])]
noncomputable def s10_G5x3:=[([w36,w45,w1,w67,w4,w57],[6,10,5,11,3,13,15,20,1,2,16,24,0,78]),([w36,w0,w1,w67,w4,w57],[5,10,6,11,1,3,13,20,24,2,9,96,78,88]),([w53,w45,w0,w67,w4,w57],[6,10,5,1,11,13,12,15,2,31,16,24,33,78]),([w53,w0,w1,w67,w4,w57],[6,10,5,11,12,15,2,31,1,3,24,33,96,78,88]),([w131,w66,w0,w2,w4,w57],[1,10,16,11,43,13,9,6,8,17,18,30,0,82,81]),([w45,w0,w35,w67,w4,w57],[5,6,7,8,10,11,3,9,38,2,0]),([w66,w1,w7,w2,w4,w57],[3,8,16,43,18,15,14,22,5,10,0,82,76]),([w131,w66,w1,w2,w4,w57],[3,2,10,16,43,11,6,8,0,83,82]),([w45,w68,w35,w2,w4,w57],[6,10,23,16,11,3,20,1,12,0,91,83]),([w45,w1,w35,w67,w4,w57],[6,8,7,23,10,11,1,3,16,9,0,91]),([w98,w99,w1,w2,w4,w57],[7,10,8,11,1,9,3,22,6,43,81]),([w29,w78,w1,w2,w4,w57],[3,2,7,10,8,11,1,22,6,55,43,0,81]),([w160,w0,w1,w2,w4,w57],[5,7,14,26,8,9,6,2,17,96,84]),([w161,w0,w1,w2,w4,w57],[6,7,10,26,12,11,8,23,5,96,84]),([w36,w0,w35,w67,w4,w57],[8,10,11,18,1,3,20,13,12,31,16,24,78]),([w53,w1,w35,w67,w4,w57],[6,10,5,3,11,20,12,31,15,2,16,24,33,78]),([w36,w53,w0,w67,w4,w57],[8,10,11,1,13,18,24,43,9,38,3,2,0]),([w36,w53,w68,w2,w4,w57],[6,10,24,11,3,20,15,64,1,56,0,83,82]),([w36,w53,w1,w67,w4,w57],[6,10,11,3,20,24,64,15,5,2,1,9,0]),([w53,w0,w1,w162,w91,w57],[10,5,6,11,31,2,24,13,20,33,0,134,96,135]),([w78,w1,w132,w2,w4,w57],[6,7,8,10,17,11,43,82]),([w98,w163,w1,w2,w4,w57],[7,10,11,24,22,6,38,20,13,1,59,81]),([w0,w1,w164,w4,w57],[8,10,12,11,13,36,81,88,93]),([w165,w0,w2,w4,w135],[8,10,12,11,13,36,81,88,93]),([w165,w0,w1,w67,w4,w57],[3,2,8,10,9,11,88,96,138]),([w166,w0,w2,w4,w167],[1,8,3,5,10,11,23,96,81]),([w0,w168,w1,w2,w115,w57],[3,8,18,6,15,26,17,23,20,27,5,44,1,115]),([w0,w1,w2,w169,w4,w57],[1,8,17,20,23,3,18,38,44,153,81]),([w170,w1,w2,w143,w4,w57],[1,8,17,23,38,18,20,3,44,2,153,81]),([w170,w0,w1,w67,w4,w57],[7,10,12,11,26,18,20,8,88,96]),([w104,w171,w1,w2,w4,w57],[1,8,7,10,34,12,4,55,93,81])]
noncomputable def s10_G5x4:=[([w172,w66,w1,w2,w4,w57],[5,15,16,43,14,17,6,8,11,82]),([w10,w45,w55,w2,w4,w57],[7,10,1,13,11,3,9,22,5,12,20]),([w74,w1,w130,w2,w4,w57],[1,7,8,10,19,13,11,20,79,82,87]),([w74,w99,w1,w2,w4,w57],[1,7,8,9,10,11,2,6,14,20,81]),([w83,w163,w1,w2,w4,w57],[7,10,26,12,11,22,15,14,81,87,92]),([w83,w99,w1,w2,w4,w57],[7,10,8,1,43,11,3,15,14,6,9,5,87]),([w112,w99,w1,w2,w4,w57],[1,6,7,8,9,10,11,15,14,81,82]),([w36,w0,w126,w2,w115,w57],[8,10,11,18,6,81,82,76,133,88]),([w36,w90,w0,w1,w4,w57],[10,17,11,27,20,5,9,24,1,2,0,125,100]),([w0,w126,w2,w173,w57],[1,7,8,10,11,17,12,5,83,88,76]),([w53,w77,w74,w23,w1,w57],[7,8,31,38,3,1,20,82,100]),([w53,w10,w1,w67,w4,w57],[7,10,3,12,11,31,14,8,1,15,43,23,33,96]),([w153,w74,w1,w2,w115,w57],[10,13,31,11,5,23,34,17,12,6,15,81,83]),([w170,w174,w1,w2,w4,w57],[1,8,18,10,37,17,12,11,20,88]),([w10,w175,w1,w2,w4,w57],[7,10,13,1,3,11,22,5,15,100,82]),([w176,w0,w1,w52,w4,w57],[5,8,15,20,18,17,1,10,4,12,26,82,96]),([w0,w171,w1,w177,w4,w57],[7,8,11,12,34,4,2,17,1,3,46,43,76,96]),([w141,w104,w1,w2,w4,w57],[1,8,10,34,50,12,11,22,15,93,88])]
noncomputable def s10_G5x5:=[([w29,w66,w0,w2,w4,w57],[10,11,18,22,6,2,3,81,82,102,88]),([w66,w178,w0,w2,w4,w57],[8,10,11,16,43,18,13,17,81]),([w66,w178,w1,w2,w4,w57],[8,18,10,16,43,11,15,17,81]),([w78,w1,w2,w4,w57],[1,43,3,6,7,8,10,11,20,17,82,87]),([w98,w45,w55,w2,w4,w57],[7,10,8,6,11,1,3,9,22,13,12,0,81]),([w179,w0,w1,w2,w4,w57],[1,5,8,14,9,15,17,39,6,112,84]),([w36,w53,w180,w2,w4,w57],[5,8,17,24,3,20,15,14,64,39,6,13,16]),([w36,w181,w1,w2,w4,w57],[6,8,18,17,13,20,2,5,82]),([w36,w44,w0,w1,w4,w89],[8,17,18,5,3,10,11,27,9,24,2,26,0,81]),([w36,w182,w1,w2,w4,w57],[6,8,18,10,17,11,13,20,82]),([w36,w78,w1,w2,w4,w57],[6,8,18,10,17,11,43,82]),([w36,w183,w1,w2,w4,w57],[6,8,18,17,13,20,15,5,82]),([w184,w74,w0,w1,w2,w57],[1,8,22,12,6,59,88,100,82]),([w185,w0,w55,w2,w4,w57],[1,5,8,9,6,10,11,31,23,81,82,78]),([w81,w1,w55,w2,w4,w57],[5,6,7,19,8,9,3,14,31,12,81,78]),([w171,w1,w55,w2,w4,w57],[3,8,10,9,2,11,19,88,81]),([w153,w1,w55,w2,w4,w57],[3,5,6,8,10,9,2,20,11,12,14,31,81]),([w186,w1,w55,w2,w4,w57],[3,5,6,8,10,9,15,1,11,31,81,96,106]),([w77,w187,w0,w1,w57],[8,22,9,10,26,11,100,81]),([w185,w0,w188,w2,w4,w57],[3,5,10,12,6,11,8,15,81,96]),([w141,w1,w132,w2,w4,w57],[3,7,8,10,11,13,2,88,82]),([w189,w1,w132,w2,w4,w57],[10,19,22,11,13,15,26,88,82,87,80]),([w0,w190,w1,w2,w4,w191],[1,8,10,12,4,41,7,22,96,81]),([w185,w112,w1,w2,w4,w57],[3,5,10,8,15,6,4,26,23,123,81]),([w170,w81,w1,w2,w4,w57],[5,7,12,11,17,13,8,14,25,33,2,153]),([w170,w171,w1,w2,w4,w57],[1,10,18,12,11,22,4,2,7,43,81,93]),([w170,w186,w1,w2,w4,w57],[1,10,17,12,11,23,4,5,15,44,2,81,80]),([w153,w112,w1,w2,w4,w57],[5,10,13,31,6,11,14,23,3,81,106]),([w192,w1,w2,w136,w57],[10,13,22,11,38,7,100,87,81]),([w0,w171,w1,w133,w4,w57],[1,8,7,10,6,12,11,81,88,100]),([w0,w171,w1,w2,w4,w135],[1,8,7,10,34,12,11,81,88,115]),([w104,w0,w1,w2,w4,w57],[1,8,7,10,34,12,11,2,20,4,81]),([w0,w171,w1,w2,w193,w194],[1,10,12,11,22,7,17,34,4,23,8,93]),([w0,w171,w1,w2,w136,w57],[1,7,10,34,12,11,22,4,15,17,23,93]),([w0,w195,w1,w2,w4,w57],[1,7,8,10,34,12,14,4,11,55,93,82]),([w0,w171,w1,w142,w4,w57],[1,7,8,10,34,12,11,4,55,14,23,93]),([w0,w171,w1,w67,w4,w57],[1,10,8,9,11,2,12,15,88,96,78]),([w0,w196,w1,w2,w4,w194],[1,8,7,10,12,11,100,88]),([w149,w0,w197,w1,w2,w4],[3,10,60,15,11,18,2,6,96,78])]
noncomputable def s10_G5x6:=[([w0,w1,w93,w2,w115,w57],[8,7,10,20,11,13,88,81,87]),([w77,w45,w55,w4,w57],[5,7,8,10,1,3,9,13,11,23,12,81,0,98]),([w29,w45,w55,w2,w4,w57],[7,10,8,1,2,11,3,22,6,9,19,12,81]),([w198,w45,w1,w2,w4,w57],[7,8,34,17,2,13,19,82]),([w45,w1,w199,w2,w4,w57],[6,8,10,17,22,11,13,2,19,82,84]),([w29,w144,w1,w2,w4,w57],[7,10,2,3,11,22,38,32,6,43,81]),([w77,w0,w1,w93,w57],[8,10,13,11,12,2,81,88,93]),([w0,w1,w93,w177,w4,w57],[3,7,8,10,13,20,12,5,88]),([w29,w0,w1,w2,w95,w57],[3,6,10,18,1,11,5,17,20,24,13,29,0,100,81]),([w126,w1,w128,w2,w4,w57],[7,8,10,12,31,15,11,82]),([w77,w0,w126,w1,w57],[1,7,8,31,82,81,93]),([w53,w0,w200,w70,w1,w4],[6,10,5,11,12,15,31,2,24,19,33,0,99,93,78]),([w29,w53,w55,w2,w4,w57],[7,10,12,14,11,3,20,22,5,92]),([w0,w201,w55,w2,w4,w57],[1,5,6,8,11,18,81,82,88,100]),([w165,w0,w201,w2,w4,w57],[5,8,3,2,18,1,9,17,12,100,88,78]),([w184,w0,w9,w1,w2,w57],[2,8,22,20,6,100,88]),([w184,w202,w0,w1,w2,w57],[2,7,8,20,100,88,145]),([w203,w0,w1,w4,w57],[8,10,12,11,13,36,81,88,93]),([w0,w132,w55,w2,w4,w57],[7,8,9,10,13,11,6,81,82]),([w0,w76,w55,w2,w4,w57],[3,5,6,8,9,10,13,11,2,81,96]),([w165,w0,w132,w2,w4,w57],[7,10,43,8,11,13,93,87,82]),([w185,w165,w0,w2,w4,w57],[3,10,23,1,9,11,17,31,59,6,12,81,78,83]),([w204,w0,w1,w2,w136,w57],[3,10,15,4,1,100,151]),([w205,w0,w1,w2,w4,w57],[10,12,26,15,23,11,20,17,6,100,78,82]),([w185,w0,w206,w2,w4,w57],[10,15,23,20,11,12,1,17,9,96,78,82]),([w0,w1,w132,w2,w136,w57],[3,10,34,11,13,8,50,93,87,78,88]),([w0,w1,w132,w2,w4,w135],[3,7,8,10,34,11,13,26,43,1,81,116]),([w0,w1,w132,w2,w207,w57],[3,10,17,34,11,13,26,5,19,43,12,50,116]),([w0,w1,w132,w67,w4,w57],[3,10,8,11,13,20,26,43,2,88,96,78]),([w208,w0,w1,w2,w4,w57],[3,10,13,11,22,7,20,26,87,88]),([w170,w1,w52,w4,w57,w191],[5,8,10,33,26,17,18,4,7,15,2,12,82]),([w29,w0,w1,w2,w209,w57],[3,10,6,8,15,4,55,5,59,18,96,124]),([w210,w0,w1,w2,w211,w57],[3,8,15,1,5,6,18,17,23,27,41,9,0]),([w75,w212,w0,w1,w2,w4],[1,8,10,6,11,7,18,12,22,3,0,81]),([w213,w0,w1,w2,w4,w57],[12,26,17,15,8,5,25,18,96,100]),([w192,w0,w1,w2,w136,w57],[6,10,13,11,18,12,96,81,78]),([w214,w0,w1,w2,w4,w57],[6,8,10,26,12,11,7,81,96,115]),([w104,w1,w2,w4,w57],[1,8,7,10,34,20,12,4,55,88,0,81,93]),([w215,w0,w1,w2,w4,w57],[1,10,15,18,9,11,22,7,12,88,100])]
noncomputable def s10_G5x7:=[([w0,w1,w93,w2,w216,w57],[1,8,10,11,13,18,17,2,16,81,87]),([w129,w45,w55,w2,w4,w57],[7,10,1,13,11,22,3,19,6,12,20,81]),([w66,w129,w0,w2,w4,w57],[7,10,11,12,26,8,6,22,81,82]),([w172,w45,w55,w2,w4,w57],[5,6,1,3,13,9,25,8,11,12,0,98,92]),([w10,w45,w1,w67,w4,w57],[7,10,8,1,13,11,3,2,15,20,9,23,96]),([w98,w0,w1,w177,w4,w57],[7,10,8,11,38,3,9,6,13,2,81,101,96,87]),([w83,w81,w1,w2,w4,w57],[8,5,6,20,12,7,14,3,2,9,17,33,78,81]),([w83,w153,w1,w2,w4,w57],[8,10,3,5,6,12,20,14,11,17,33,15,106,81]),([w66,w0,w93,w2,w4,w57],[1,8,10,11,13,18,17,3,81,82,87]),([w66,w1,w93,w2,w4,w57],[3,8,18,10,24,11,20,43,1,62,81]),([w36,w29,w0,w177,w4,w57],[10,11,18,22,3,12,20,43,81,100,76]),([w165,w77,w0,w23,w1,w57],[3,2,7,8,9,10,88,100,104]),([w77,w217,w0,w1,w57],[1,12,8,11,18,4,100,81]),([w77,w192,w74,w1,w57],[8,22,9,26,10,11,6,100,81]),([w0,w1,w132,w177,w4,w57],[3,8,7,10,34,11,37,9,87,82]),([w0,w1,w132,w218,w4,w57],[3,7,8,10,17,34,11,13,37,43,12,15,82,116]),([w141,w1,w219,w2,w4,w57],[8,7,10,12,6,50,1,11,2,88]),([w220,w221,w0,w1,w2,w4],[1,41,4,9,10,7,26,5,96,78]),([w44,w29,w0,w1,w89],[3,8,22,14,10,11,17,12,5,100,0,94,83]),([w90,w29,w0,w1,w57],[3,6,8,22,10,14,12,5,17,100,0,83]),([w222,w0,w171,w2,w4,w57],[1,7,10,17,12,11,13,2,22,3,34,15,46,4,83])]
noncomputable def s10_G5x8:=[([w44,w204,w45,w0,w4,w57],[6,7,8,17,2,13,4,20,46,18,82]),([w223,w1,w93,w2,w57,w191],[1,10,13,11,8,18,20,12,6,19,88,81]),([w44,w29,w0,w1,w93,w57],[3,8,6,10,11,17,27,81,88,87,127]),([w105,w0,w1,w80,w4,w57],[7,8,12,14,4,9,17,24,0,100,132,82,81]),([w0,w86,w55,w4,w57],[5,8,10,20,11,2,81,88,100,106]),([w0,w102,w1,w4,w57],[9,17,13,12,100,81,104]),([w97,w98,w0,w1,w4,w57],[7,8,3,6,10,11,9,2,1,13,0,81,100,106]),([w217,w0,w1,w2,w57,w224],[1,12,10,36,4,34,8,96]),([w204,w0,w225,w2,w4,w57],[3,7,10,17,15,34,4,18,12,82,100]),([w226,w0,w1,w2,w57,w191],[5,11,44,34,4,56,8,18,96,81]),([w44,w227,w0,w1,w4,w57],[5,7,8,14,20,17,12,13,10,33]),([w44,w228,w0,w1,w4,w57],[5,8,7,17,10,27,18,6,82,83]),([w229,w171,w1,w2,w4,w57],[1,7,10,34,9,11,3,17,2,8,4,5,60,19,80]),([w230,w0,w171,w1,w4,w57],[1,7,8,11,34,12,4,17,2,3,46,5,76]),([w231,w171,w1,w2,w4,w57],[1,10,34,12,11,25,2,17,15,3,46,78,76])]
noncomputable def s10_G5x9:=[([w0,w1,w2,w232,w4,w57],[1,3,5,6,8,20,18,13,24,78,82]),([w45,w0,w1,w233,w4,w57],[6,5,10,26,2,3,16,31,84,82,96]),([w0,w1,w234,w4,w57],[3,2,8,11,13,88,81,84,82]),([w74,w79,w1,w4,w57],[3,7,33,8,31,5,15,10,14,11,23,82,81]),([w44,w29,w45,w74,w4,w57],[7,8,10,15,11,3,13,5,9,14,27,33,95,87]),([w44,w235,w0,w1,w4,w57],[2,6,8,17,3,18,10,82]),([w45,w0,w1,w236,w4,w57],[6,7,23,8,10,11,1,2,3,16,33,84]),([w0,w1,w236,w4,w57],[1,2,3,6,7,11,23,8,33,84,88]),([w44,w0,w35,w4,w173,w57],[5,10,11,6,12,3,13,9,83]),([w237,w0,w1,w52,w4,w57],[3,8,1,10,11,20,18,26,13,62,31,81,78]),([w44,w29,w0,w55,w4,w57],[3,7,10,8,9,6,11,2,1,81,100,106]),([w97,w29,w0,w55,w4,w57],[8,22,6,9,10,11,12,81,88,99]),([w100,w74,w81,w1,w4,w57],[7,8,12,3,11,13,14,10,20,0,96,100,82]),([w238,w239,w0,w1,w4,w57],[1,3,5,9,23,33,7,96,135,82]),([w0,w102,w1,w115,w57],[7,10,8,5,9,13,17,12,100,0,81]),([w240,w0,w1,w2,w4,w57],[3,7,10,17,15,34,31,18,11,9,60,82,109]),([w241,w0,w132,w2,w4,w57],[7,10,17,19,11,13,34,12,37,2,1,18,82,80,88]),([w242,w0,w1,w2,w4,w57],[7,10,17,19,26,12,11,34,37,5,18,82,78,76]),([w29,w176,w0,w1,w2,w57],[3,8,10,1,5,12,4,15,26,81,122,96])]
noncomputable def s10_G5x10:=[([w105,w106,w0,w1,w4,w57],[7,8,15,26,12,11,17,5,10,4,54,0,77,81]),([w44,w29,w45,w0,w80,w57],[7,8,17,27,14,2,6,3,9,10,33,76,84]),([w44,w81,w1,w82,w4,w57],[7,8,3,5,14,12,20,11,9,0,82,81,101]),([w44,w0,w1,w132,w4,w57],[6,7,8,10,11,13,81,82]),([w44,w0,w1,w93,w115,w57],[3,7,8,10,11,6,87,88,81]),([w36,w44,w0,w126,w57],[1,6,8,17,18,9,10,81,82,83,88,135]),([w44,w0,w1,w4,w95,w57],[20,17,7,10,27,4,13,3,11,24,1,29,0,81,100,125]),([w44,w106,w0,w1,w4,w57],[3,7,8,14,12,9,17,10,1,5,135,82,81]),([w44,w0,w126,w1,w80,w57],[3,7,8,17,14,12,9,10,1,135,82,81]),([w29,w0,w1,w6,w2,w57],[2,8,22,20,18,100,88,144]),([w243,w0,w1,w6,w2,w57],[2,7,25,1,6,8,17,23,100]),([w0,w244,w102,w1,w4,w57],[3,9,12,5,11,13,17,100,104]),([w74,w0,w81,w1,w62,w57],[9,13,11,12,6,100,104]),([w44,w29,w245,w0,w1,w57],[18,25,15,10,4,12,22,6,11,1,100]),([w246,w0,w1,w132,w4,w57],[3,7,8,10,34,11,37,87,82]),([w44,w10,w141,w1,w4,w57],[7,3,10,11,12,27,22,1,20,100,81]),([w44,w247,w0,w1,w4,w57],[5,7,14,6,8,10,11,12,13,33,3,100,117]),([w112,w121,w1,w4,w57],[6,5,8,9,13,10,100,0,81])]
noncomputable def s10_G5x11:=[([w44,w0,w1,w93,w4,w57],[8,20,10,11,13,12,88,81]),([w45,w55,w248,w4,w57],[5,7,8,10,1,13,11,3,25,23,19,33,81,98]),([w44,w129,w0,w1,w80,w57],[3,7,17,8,14,6,27,10,78,88,81]),([w44,w45,w80,w35,w4,w57],[7,8,15,3,20,11,17,10,24,4,33,0,91,77,81]),([w44,w0,w1,w130,w4,w57],[6,7,8,20,17,10,13,36,82,84]),([w44,w0,w1,w107,w4,w57],[7,8,20,17,12,27,11,10,4,5,88,127]),([w44,w106,w0,w126,w1,w57],[3,7,8,14,12,9,10,17,1,135,82,81]),([w44,w81,w1,w55,w4,w57],[6,7,8,3,11,20,12,31,0,81,82,100]),([w97,w81,w1,w55,w4,w57],[6,7,8,3,20,11,12,14,0,81]),([w29,w239,w0,w1,w57],[3,8,6,10,1,5,33,23,88,81,96,82]),([w74,w0,w102,w1,w80,w57],[7,9,8,12,3,17,13,100,104,82]),([w74,w81,w1,w62,w57],[9,13,11,3,14,10,6,0,100,104,82]),([w44,w29,w74,w81,w1,w57],[7,14,6,3,8,5,33,100,81,82,104]),([w44,w74,w171,w1,w4,w57],[7,8,3,10,12,9,4,6,1,2,14,20,81]),([w44,w29,w74,w171,w1,w57],[8,22,6,14,3,10,4,9,20,81,100,88]),([w29,w245,w0,w1,w52,w57],[18,25,15,10,6,11,33,22,100,96]),([w44,w0,w9,w132,w4,w57],[3,7,8,10,11,17,13,34,9,26,81,82,87]),([w230,w0,w1,w132,w4,w57],[3,8,10,17,34,11,19,37,1,87,82,78,80]),([w170,w29,w1,w2,w57,w191],[10,1,5,12,4,3,15,18,44,2,153,81]),([w0,w244,w81,w1,w62,w57],[12,7,11,13,23,8,9,73,6,100]),([w192,w242,w1,w2,w4,w57],[10,13,11,22,38,7,26,87,81]),([w29,w0,w171,w1,w2,w249],[8,10,22,1,32,11,7,3,17,9,81,96,100])]
noncomputable def s10_G5x12:=[([w10,w105,w1,w4,w57],[7,10,26,12,11,8,15,17,34,14,82,81,87]),([w44,w0,w250,w1,w4,w57],[7,8,14,5,27,2,4,12,53,82,76,84]),([w237,w44,w0,w1,w4,w57],[3,18,8,10,11,20,27,12,1,81,125]),([w0,w55,w2,w193,w4,w96],[3,10,38,11,13,9,7,20,6,8,22,81]),([w10,w0,w102,w1,w4,w57],[7,9,10,11,13,22,12,3,5,100]),([w73,w0,w102,w1,w4,w57],[7,9,13,3,8,11,12,100,104,111]),([w44,w29,w0,w132,w4,w57],[3,7,10,11,12,8,13,34,20,27,87,82]),([w158,w0,w1,w52,w4,w57],[3,17,10,11,33,26,20,34,12,78,88])]
noncomputable def s10_G5x13:=[([w84,w45,w55,w4,w57],[5,7,8,1,13,10,9,11,21,23,12,0,81,98]),([w98,w44,w45,w4,w57],[7,8,10,11,17,6,15,3,20,43,82,81,83,77,87]),([w44,w251,w45,w1,w4,w57],[7,8,17,6,14,27,20,82,81]),([w0,w1,w52,w4,w95,w57],[3,17,18,1,10,4,20,11,13,26,62,29,0,81,82,78,96]),([w36,w44,w0,w252,w1,w4],[6,8,17,4,27,5,82,81,84]),([w36,w81,w1,w4,w62,w57],[3,11,17,27,20,24,9,0,125,100,82,84]),([w44,w0,w1,w253,w4,w57],[3,8,18,10,11,20,27,12,26,81,125]),([w237,w29,w0,w1,w2,w57],[3,10,18,11,1,22,12,17,5,126]),([w0,w1,w2,w4,w95,w96],[3,10,17,13,7,5,18,4,11,40,29,0,128,81]),([w44,w254,w0,w1,w4,w57],[7,14,3,8,5,12,4,9,17,1,53,132,82,100]),([w255,w0,w132,w52,w4,w57],[3,17,10,11,20,34,8,26,1,27,83,78,88,87]),([w0,w1,w256,w2,w4,w257],[3,10,17,34,11,13,26,19,7,37,43,1,0,96]),([w0,w1,w258,w2,w4,w96],[3,10,8,22,18,5,100,93,87,96]),([w0,w1,w52,w136,w259,w57],[18,10,33,11,1,22,6,4,19,12,81,78,96]),([w260,w0,w52,w4,w173,w57],[5,8,10,11,6,18,3,17,33,83]),([w29,w0,w81,w1,w62,w57],[7,10,14,11,12,17,6,8,5,0,100,96,81,78]),([w44,w29,w0,w244,w1,w57],[7,14,3,8,5,12,1,22,82,100,81,96]),([w261,w226,w0,w1,w2,w57],[3,10,58,2,6,11,20,22,96,100]),([w192,w231,w1,w2,w4,w57],[6,10,13,11,18,19,17,26,2,81,96,78,82]),([w157,w0,w1,w2,w136,w259],[10,18,1,11,32,22,6,4,7,13,3,81])]
noncomputable def s10_G5x14:=[([w10,w84,w1,w130,w4,w57],[1,13,7,10,11,22,6,17,81]),([w66,w0,w2,w4,w57,w262],[6,10,16,11,43,17,5,4,1,18,81,82]),([w66,w1,w2,w4,w57,w262],[5,10,16,6,43,4,3,15,8,83,82]),([w44,w29,w10,w45,w4,w57],[7,10,11,22,8,34,20,9,33,87,81]),([w44,w29,w0,w99,w4,w57],[7,10,11,14,22,6,3,8,9,43,0,76,100]),([w44,w0,w1,w80,w82,w57],[3,7,8,17,12,20,9,11,10,4,33,0,101]),([w0,w35,w2,w193,w115,w96],[10,11,12,5,6,31,7,2,22,23,81]),([w44,w81,w1,w93,w4,w57],[7,8,3,20,12,27,17,14,33,127,81]),([w97,w0,w1,w55,w63,w57],[3,7,8,5,6,9,10,11,2,4,0,88,100]),([w29,w0,w102,w1,w4,w57],[3,14,7,10,11,8,12,5,1,100,104]),([w0,w225,w132,w2,w4,w57],[10,17,18,11,13,34,9,26,1,81,82,78]),([w44,w141,w0,w1,w80,w57],[8,22,12,13,11,4,6,10,81,88]),([w263,w264,w0,w1,w4,w57],[5,8,3,10,11,6,22,17,1,9,83,117])]
noncomputable def s10_G5x15:=[([w66,w265,w0,w2,w4,w57],[6,10,11,16,43,17,13,18,81]),([w66,w266,w1,w2,w4,w57],[5,8,43,6,18,15,7,10,17,82]),([w44,w45,w74,w1,w80,w57],[7,8,15,5,14,3,13,9,10,1,0,95,97]),([w44,w10,w1,w130,w4,w57],[7,8,3,10,11,34,20,1,22,36,87]),([w0,w35,w52,w4,w173,w57],[5,6,7,10,11,8,31,3,16,1,2,96]),([w81,w1,w35,w4,w62,w57],[3,10,11,17,12,9,14,20,13,57,0,101]),([w36,w0,w52,w4,w173,w57],[1,6,8,10,11,17,3,18,20,2,82]),([w0,w1,w267,w52,w4,w57],[3,6,8,1,10,11,17,18,20,26,13,62,78,81]),([w44,w53,w74,w1,w80,w57],[7,8,14,15,3,12,9,10,19,20,13,33,0,95]),([w44,w0,w1,w80,w55,w57],[3,7,8,5,6,11,17,9,10,12,4,47,0,100]),([w100,w74,w0,w1,w107,w57],[7,8,5,12,11,13,17,4,0,96,82,127]),([w0,w1,w268,w86,w4],[3,2,5,34,1,8,33,11,4,100,78,81]),([w44,w192,w1,w132,w4,w57],[7,34,8,3,10,11,19,87,82]),([w44,w81,w1,w132,w4,w57],[7,17,8,3,34,20,10,13,2,82]),([w0,w1,w52,w4,w269,w57],[3,8,7,10,15,4,31,9,88,96,82]),([w0,w1,w52,w4,w270,w57],[3,8,7,10,11,15,26,2,13,88,96]),([w0,w1,w271,w272,w4],[2,3,6,23,1,7,8,11,33,4,96,78])]
noncomputable def s10_G5x16:=[([w129,w174,w0,w1,w2,w57],[1,8,22,10,15,13,11,34,12,5,88]),([w45,w1,w2,w273,w4,w57],[8,7,1,19,2,5,13,0,82,96]),([w0,w1,w93,w274,w2,w57],[1,3,8,10,13,20,11,17,18,5,24,127]),([w0,w46,w1,w93,w4,w57],[7,8,10,12,11,17,1,24,56,81,82,87]),([w0,w1,w93,w219,w2,w57],[1,8,10,20,13,11,17,12,88,81,127]),([w0,w126,w275,w1,w2,w57],[1,8,10,9,11,17,18,81,82,135,83]),([w0,w126,w1,w180,w2,w57],[3,2,6,5,8,31,39,135,112]),([w112,w1,w2,w4,w276],[3,2,6,5,7,8,10,31,13,11,81,136]),([w77,w0,w1,w132,w4,w57],[8,13,88,82,81,100,104]),([w29,w74,w81,w1,w2,w57],[8,22,3,14,5,6,33,100,82,81]),([w15,w0,w1,w132,w4,w57],[7,8,11,34,20,87,82,88]),([w0,w277,w171,w1,w2,w57],[10,12,22,1,11,18,6,7,81,88,100]),([w170,w29,w171,w1,w2,w57],[10,22,1,12,17,6,7,20,25,34,43,93,81]),([w278,w226,w0,w1,w2,w57],[8,22,10,63,11,58,6,3,81]),([w0,w171,w2,w4,w173,w57],[1,7,8,10,34,12,11,4,55,15,5,93]),([w29,w215,w0,w1,w2,w57],[7,10,15,1,12,11,22,2,9,88,100,81]),([w0,w1,w2,w88,w4,w57],[5,6,8,7,19,9,0,88,100,82])]
noncomputable def s10_G5x17:=[([w131,w0,w117,w1,w2,w4],[1,10,15,6,8,14,12,23,39,83]),([w0,w1,w2,w279,w280],[1,3,7,8,10,17,13,20,5,4,24,81]),([w74,w1,w2,w91,w276],[10,12,31,3,5,11,81,82,136,134,83]),([w1,w128,w2,w4,w276],[5,7,8,10,12,31,14,11,23,81,82,132]),([w29,w163,w74,w1,w2,w57],[8,22,10,15,6,11,38,1,3,5,24,13]),([w53,w10,w2,w4,w173,w57],[7,10,11,3,12,13,31,14,15,8,1,5,19]),([w74,w0,w101,w102,w1,w4],[9,7,8,12,3,11,10,13,17,100]),([w98,w226,w0,w1,w2,w57],[8,22,10,11,55,6,59,2,44,81]),([w155,w29,w0,w1,w2,w57],[3,6,8,22,10,17,55,59,20,34,9,81,93])]
noncomputable def s10_G5x18:=[([w45,w35,w2,w87,w4,w57],[5,6,8,7,4,1,11,25,9,0,91,82]),([w77,w10,w45,w1,w4,w57],[7,10,8,1,13,3,2,20,82,96,81,84]),([w10,w1,w2,w4,w94,w57],[1,13,3,7,10,11,8,2,15,5,87]),([w36,w53,w2,w87,w4,w57],[5,8,18,24,3,20,15,14,6,1,63,0,76]),([w281,w29,w0,w1,w2,w57],[6,8,22,10,1,11,12,34,9,81,82]),([w282,w283,w0,w1,w2,w4],[3,10,17,8,13,7,22,11,34,37,26,43,12,5,23,0,116]),([w284,w0,w168,w1,w2,w57],[3,8,18,1,5,6,15,17,23,27,41,12,0]),([w285,w1,w2,w4,w269,w57],[5,7,10,8,11,15,6,19,13,31,12,79]),([w192,w1,w2,w4,w270,w57],[10,17,22,11,18,26,34,3,15,13,2,9]),([w15,w0,w171,w1,w4,w57],[1,7,8,9,10,11,2,88,100]),([w226,w0,w171,w1,w2,w57],[6,8,10,55,7,59,11,3,22,81,96,100])]
noncomputable def s10_G5x19:=[([w36,w45,w1,w2,w286,w57],[5,8,18,6,2,13,19,17,82]),([w237,w0,w1,w2,w4,w57],[1,3,5,8,10,11,20,18,13,17,24,80,82]),([w29,w74,w99,w1,w2,w57],[8,10,22,2,6,11,1,3,19,9,20,0,81]),([w53,w0,w1,w287,w4,w57],[6,11,5,31,2,1,3,24,132,96,88]),([w288,w0,w1,w2,w4,w276],[10,12,14,21,31,4,6,83,132,82]),([w10,w1,w2,w4,w289,w57],[3,7,10,12,11,31,14,15,1,5,43,136]),([w53,w0,w1,w71,w4,w57],[6,7,8,23,11,12,14,24,1,3,0,132,88]),([w0,w1,w71,w4,w57],[6,7,8,10,31,14,3,23,1,11,132]),([w217,w0,w1,w290,w2,w57],[8,11,7,4,12,34,26,1,18,81,82]),([w291,w217,w0,w1,w2,w57],[8,11,36,18,46,4,1,34,12,9,81]),([w0,w101,w102,w1,w4],[3,5,9,14,7,8,11,12,17,13,100,0,104,96]),([w29,w153,w74,w1,w2,w57],[8,10,3,6,2,11,12,5,23,13,33,15,81]),([w0,w1,w292,w132,w2,w57],[3,7,8,10,17,34,11,13,37,26,43,1,2,96]),([w226,w0,w293,w1,w2,w57],[8,10,63,22,11,58,6,7,20,81,96,100]),([w29,w0,w275,w1,w2,w57],[8,10,22,6,1,11,59,17,9,81,100]),([w29,w294,w171,w1,w2,w57],[8,10,22,1,59,11,3,17,9,20,81,100]),([w222,w29,w0,w171,w2,w57],[7,10,1,12,11,22,4,15,5,9,93]),([w0,w295,w1,w2,w4,w57],[1,3,2,5,6,12,8,18,117,118,93])]
noncomputable def s10_G5x20:=[([w45,w1,w267,w2,w4,w57],[6,10,15,17,1,3,11,13,19,24,81]),([w0,w1,w2,w4,w95,w57],[1,3,5,10,13,18,11,20,24,29,78,80,81,82]),([w77,w45,w74,w23,w1,w57],[7,8,1,3,13,2,9,0,100,97]),([w163,w74,w1,w2,w57],[2,6,3,8,22,10,13,5,26,11,81,86]),([w74,w1,w2,w4,w94,w57],[1,3,7,8,10,13,11,15,14,17,0,81]),([w0,w35,w2,w4,w95,w57],[10,12,11,17,18,1,3,31,13,20,16,24,29]),([w44,w0,w1,w35,w4,w89],[7,8,17,5,10,11,12,3,9,13,31,83]),([w1,w35,w2,w136,w259,w57],[10,22,3,6,11,38,18,13,61,7,12,81,101]),([w66,w1,w38,w2,w4,w57],[3,5,6,7,8,20,24,10,82]),([w0,w1,w2,w207,w134,w57],[1,3,10,13,4,20,17,5,24,6,81,125]),([w66,w0,w2,w4,w134,w57],[1,7,8,10,13,11,17,4,3,2,81,82]),([w66,w1,w2,w4,w134,w57],[3,7,8,10,20,24,4,43,1,62,81]),([w36,w0,w296,w2,w4,w280],[5,11,13,17,18,4,3,15,128]),([w66,w0,w297,w2,w4,w57],[1,6,10,11,40,13,83,81]),([w53,w0,w2,w4,w95,w57],[9,10,17,18,1,11,13,24,38,43,3,29]),([w53,w1,w267,w2,w4,w57],[6,10,15,3,24,11,20,64,17,1,19,81]),([w0,w1,w2,w4,w298,w57],[1,3,7,10,13,15,22,11,42,125,96]),([w0,w1,w2,w95,w115,w57],[3,6,10,18,11,13,26,5,17,1,20,43,29,126,115,81]),([w0,w1,w2,w4,w299,w57],[3,10,13,20,1,7,8,11,40,125,96]),([w0,w1,w2,w136,w300,w57],[1,2,3,13,10,22,7,11,81,125,88]),([w36,w1,w2,w136,w259,w57],[10,18,1,13,11,22,3,17,12,7,81,125,87]),([w126,w1,w128,w2,w57],[7,8,10,12,31,15,5,11,23,81,82,83]),([w301,w0,w126,w1,w2,w57],[10,31,6,11,23,24,135,83,82]),([w53,w0,w126,w1,w67,w57],[10,6,5,11,31,2,1,3,24,33,135,93,88,96]),([w53,w0,w126,w1,w302,w57],[10,6,5,11,31,2,1,3,24,33,135,93,88,134]),([w0,w126,w1,w67,w57],[1,3,2,8,6,31,23,135,88,93]),([w0,w126,w1,w302,w57],[1,3,14,5,6,8,31,135,88,93]),([w53,w74,w2,w4,w173,w57],[7,10,8,12,31,3,13,11,1,14,15,19,20,17]),([w53,w10,w303,w1,w2,w57],[10,14,17,3,12,31,15,19,34,11,1,48,96]),([w0,w1,w55,w63,w2,w57],[5,6,7,8,19,9,2,0,88,99]),([w0,w55,w2,w4,w173,w57],[3,6,5,9,10,13,11,19,2,81,80,88]),([w29,w165,w0,w148,w57],[3,10,14,11,12,5,23,13,81,88,93]),([w304,w245,w0,w1,w2,w57],[10,25,15,1,12,6,11,17,22,100,81]),([w0,w1,w133,w132,w4,w57],[3,7,8,10,34,11,13,26,43,1,81,99]),([w175,w1,w2,w150,w4,w57],[3,10,22,15,13,1,11,18,6,96]),([w141,w0,w1,w80,w2,w57],[7,8,12,6,5,1,14,17,2,3,78]),([w170,w1,w2,w4,w305,w57],[1,7,11,17,12,5,18,4,8,2,13]),([w141,w85,w0,w1,w2,w57],[1,5,7,8,12,34,4,11,10,19]),([w0,w1,w2,w306,w4,w57],[3,8,11,6,10,13,43,81,88,100,78])]
noncomputable def s10_G5x21:=[([w36,w45,w23,w1,w2,w57],[5,8,18,6,2,13,19,17,82]),([w131,w45,w1,w93,w2,w57],[10,15,1,3,20,13,11,17,8,24,26,0,83]),([w45,w85,w74,w1,w2,w57],[7,8,17,4,5,1,9,10,0,99,88]),([w66,w0,w2,w4,w307,w57],[8,10,16,11,43,18,7,4,1,17,81,82]),([w66,w1,w2,w4,w307,w57],[8,10,16,43,11,18,4,7,3,17,81,82]),([w45,w55,w2,w4,w57,w191],[5,6,10,1,13,4,3,9,7,12,19]),([w45,w55,w2,w193,w4,w57],[10,1,3,13,11,9,6,7,12,0,92,81]),([w45,w74,w1,w80,w2,w57],[2,5,7,8,13,19,14,1,3,9,0,97,95]),([w45,w1,w2,w308,w4,w57],[10,1,3,13,4,2,17,34,19,9,20,84,81]),([w0,w1,w93,w2,w135],[1,3,6,5,11,12,10,19,81,88]),([w36,w0,w1,w93,w67,w57],[10,18,11,1,3,13,20,7,24,12,5,0,125,96]),([w131,w53,w1,w93,w2,w57],[10,2,3,20,43,15,11,24,17,1,8,38,56,0]),([w0,w1,w68,w93,w2,w57],[8,10,20,17,26,56,88,127,81,93]),([w0,w1,w93,w67,w57],[8,20,12,6,23,26,88,0,127,93]),([w53,w74,w1,w80,w2,w57],[5,7,8,14,3,9,38,15,19,20,1,82,95]),([w74,w1,w2,w4,w289,w57],[7,10,12,19,31,11,14,15,5,17,29,81]),([w53,w1,w2,w308,w4,w57],[8,3,31,14,17,7,19,34,9,1,43,132,96,81]),([w170,w0,w23,w1,w2,w57],[7,5,12,8,17,13,20,18,88,100]),([w281,w29,w171,w1,w2,w57],[10,22,4,1,12,7,6,2,9,81]),([w74,w1,w2,w4,w309,w57],[8,18,38,9,5,15,82,104]),([w310,w29,w0,w1,w2,w57],[8,10,25,2,11,12,18,23,15,96]),([w0,w303,w1,w132,w2,w57],[3,7,8,10,17,34,11,26,37,1,27,2,48,96]),([w112,w1,w2,w4,w269,w57],[5,6,7,8,10,3,15,11,13,31,1,82]),([w175,w1,w2,w4,w270,w57],[10,17,34,18,8,3,15,11,26,1,13,79]),([w311,w170,w0,w1,w2,w57],[1,8,17,23,4,38,11,7,44,2,153,80]),([w0,w171,w303,w1,w2,w57],[1,7,8,11,34,12,4,55,5,2,6,93]),([w312,w29,w0,w1,w2,w57],[10,34,15,11,1,12,17,23,9,93])]
noncomputable def s10_G5x22:=[([w66,w0,w2,w4,w216,w57],[7,9,8,1,10,11,6,13,81,82]),([w66,w0,w2,w193,w4,w57],[1,10,11,16,43,13,6,8,17,18,29]),([w0,w35,w2,w4,w94,w57],[5,6,7,8,9,10,11,2,81]),([w10,w45,w303,w1,w2,w57],[8,10,17,34,2,7,1,15,27,3,11,19,20,9]),([w0,w1,w2,w4,w313,w57],[1,10,11,13,15,17,6,52,16,81,86,84]),([w90,w0,w1,w35,w4,w57],[5,10,11,12,3,9,17,13,83,101]),([w0,w1,w93,w2,w4,w276],[3,7,8,10,12,11,17,33,56,81,82,87]),([w36,w0,w297,w52,w4,w96],[6,10,11,17,81,125,83]),([w36,w29,w0,w46,w4,w57],[11,10,18,22,6,12,81,82,99]),([w36,w44,w252,w81,w1,w4],[6,17,8,18,27,5,3,4,82,84]),([w0,w126,w1,w68,w2,w57],[3,8,10,2,31,93,135,81,88]),([w314,w0,w132,w2,w4,w57],[3,10,17,11,13,34,12,37,2,93,82]),([w315,w0,w132,w2,w4,w57],[3,10,17,34,19,4,13,38,37,2,1,82,80]),([w316,w0,w1,w2,w4,w57],[3,8,7,13,38,17,19,34,37,82,78]),([w317,w0,w1,w2,w4,w57],[3,10,17,38,27,20,4,34,82,111]),([w170,w1,w17,w4,w57,w191],[1,5,4,3,18,15,44,2,153,81]),([w170,w1,w2,w115,w57,w191],[11,3,5,13,26,17,8,18,4,1,83,81]),([w0,w25,w2,w4,w173,w57],[1,6,5,12,7,10,11,18,2])]
noncomputable def s10_G5x23:=[([w45,w1,w93,w7,w2,w57],[8,15,22,1,3,13,20,25,26,10,18,24,85]),([w318,w45,w1,w2,w4,w57],[8,18,11,15,1,3,13,20,10,24,81]),([w170,w1,w2,w4,w57,w191],[1,10,17,12,11,23,20,13,2,81,88,78,80]),([w10,w319,w45,w1,w2,w57],[8,17,7,15,34,14,1,13,19,9,20,96]),([w66,w0,w2,w4,w115,w57],[8,10,11,18,6,2,3,81,82,102,88]),([w66,w35,w2,w4,w115,w57],[7,10,11,8,3,6,16,20,15,81]),([w74,w99,w1,w2,w57],[1,8,7,10,9,2,3,5,6,11,48,81,87]),([w311,w45,w74,w1,w2,w57],[2,6,5,8,7,1,13,19,9,96,97]),([w0,w35,w2,w4,w270,w57],[10,11,12,17,22,18,15,81]),([w0,w35,w2,w136,w115,w57],[7,10,11,3,13,22,6,12,20,81,76,96]),([w320,w0,w1,w2,w4,w57],[3,6,7,10,38,11,20,22,13,61,12,81,87]),([w0,w1,w274,w2,w57],[1,3,5,6,8,7,10,13,20,4,24,81]),([w112,w1,w93,w2,w57],[1,3,5,6,8,18,10,13,20,11,24,81]),([w53,w1,w93,w7,w2,w57],[7,2,3,43,8,20,17,38,1,10,22,25,63,82]),([w36,w29,w0,w2,w4,w276],[18,11,10,22,6,12,81,82,76,136]),([w318,w53,w1,w2,w4,w57],[8,11,15,18,3,20,64,43,10,1,81]),([w36,w0,w52,w193,w4,w96],[10,11,1,3,33,17,8,18,20,2,22,0,125,81,96]),([w112,w126,w1,w2,w57],[1,3,7,8,10,6,5,15,9,11,0,81,83]),([w0,w126,w321,w1,w2,w57],[3,8,31,12,14,17,135,88]),([w311,w53,w74,w1,w2,w57],[5,8,7,12,31,3,14,19,15,1,20,82,96]),([w53,w0,w2,w4,w270,w57],[10,17,22,11,18,12,13,26,1,3,81,88]),([w141,w0,w23,w1,w2,w57],[1,7,8,6,5,12,2,88,78]),([w77,w0,w23,w1,w55,w57],[8,20,9,10,2,88,0,100,106]),([w0,w1,w2,w4,w322,w57],[5,6,8,10,11,31,13,1,81,78]),([w0,w1,w80,w55,w2,w57],[5,6,7,8,19,4,9,17,12,3,47,0,78,95]),([w1,w55,w2,w4,w305,w57],[7,8,10,19,9,15,11,88,81]),([w170,w323,w1,w2,w4,w57],[1,10,17,12,11,23,4,3,5,44,81,93]),([w170,w324,w0,w1,w2,w57],[1,7,17,12,23,4,18,11,8,44,2]),([w304,w226,w0,w1,w2,w57],[2,6,8,20,7,22,96,100]),([w325,w29,w0,w1,w2,w57],[3,6,8,15,7,23,96,100])]
noncomputable def s10_G5x24:=[([w36,w44,w29,w0,w4,w57],[8,10,11,3,12,13,20,18,27,95,76,82]),([w45,w55,w60,w4,w57],[5,6,7,8,10,11,1,3,9,14,13,33,0,81,98]),([w36,w44,w0,w126,w4,w57],[1,8,18,9,10,81,82,88,76]),([w36,w44,w29,w0,w80,w57],[8,17,27,18,3,12,20,11,4,10,2,100,125]),([w36,w44,w29,w0,w193,w57],[10,11,27,3,12,6,20,8,43,2,0,125,100,81]),([w0,w1,w148,w4,w326],[3,7,11,31,6,8,12,14,104,81,100]),([w0,w102,w81,w1,w4,w57],[9,17,13,12,104,100]),([w44,w48,w0,w252,w1,w4],[5,7,8,14,17,6,82,125]),([w98,w44,w141,w1,w4,w57],[7,8,3,6,10,11,22,1,13,0,81,82])]
noncomputable def s10_G5x25:=[([w84,w45,w85,w74,w1,w57],[7,8,17,1,13,19,9,10,0,84,100,88]),([w45,w0,w1,w327,w4,w57],[6,5,10,11,26,2,3,16,31,84,96]),([w0,w79,w1,w80,w4,w57],[7,14,27,33,4,8,2,17,0,100,84]),([w45,w0,w1,w272,w4,w57],[6,7,23,8,2,10,11,1,3,16,26,33,0]),([w0,w1,w35,w327,w4,w57],[5,6,10,11,31,3,33,20,16,1,2,78,96]),([w0,w1,w35,w272,w4,w57],[6,7,23,8,10,11,1,2,3,12,16,33]),([w83,w44,w81,w1,w4,w57],[8,6,7,3,11,20,14,2,9,17,33,0,81,78]),([w36,w0,w1,w327,w4,w57],[10,18,11,1,3,20,26,62,2,30,31,96,125,88]),([w36,w0,w1,w272,w4,w57],[6,7,10,11,8,23,1,3,26,62,96,84,88,101]),([w36,w264,w0,w296,w4,w57],[5,8,3,12,22,17,6,10,11,83,82]),([w53,w0,w1,w327,w4,w57],[6,10,5,11,31,15,33,2,3,62,84,96,88]),([w53,w0,w1,w272,w4,w57],[6,7,23,8,10,11,12,14,33,62,84,96,88,101]),([w165,w0,w86,w4,w57],[3,2,5,8,10,11,12,81,88,100,104,138]),([w328,w0,w1,w2,w4],[1,9,5,10,11,23,96,81,93]),([w29,w0,w102,w1,w57],[3,14,8,10,22,11,12,5,17,0,81,100,104,88]),([w83,w44,w171,w1,w4,w57],[7,8,3,6,10,14,15,4,1,9,17,0,81]),([w0,w171,w1,w329,w2,w4],[1,8,7,10,6,12,11,81,88,100]),([w0,w1,w330,w2,w4],[1,3,15,7,8,10,12,100,88,93]),([w0,w331,w1,w332,w2,w4],[1,8,7,10,11,12,34,2,55,5,88])]
noncomputable def s10_G5x26:=[([w36,w44,w81,w1,w4,w57],[6,8,17,18,3,20,10,13,2,82]),([w36,w44,w204,w0,w4,w57],[1,8,17,11,18,3,10,9,43,81,99]),([w36,w44,w181,w1,w4,w57],[6,17,8,18,3,11,82,81]),([w36,w44,w192,w1,w4,w57],[6,8,18,3,17,10,11,9,26,2,19,81]),([w36,w44,w171,w1,w4,w57],[6,8,18,3,17,11,4,1,12,7,81,87]),([w36,w44,w186,w1,w4,w57],[6,8,17,3,10,11,9,1,2,4,5,15,81,100]),([w36,w44,w1,w4,w305,w57],[17,6,20,10,11,27,13,15,9,1,2,4,125,100]),([w53,w0,w70,w1,w67,w4],[6,10,5,11,12,15,31,2,1,24,19,33,0,96,78,93]),([w73,w74,w0,w102,w1,w57],[7,9,13,8,11,3,5,0,100,104]),([w333,w29,w0,w76,w2,w4],[7,4,8,42,10,18,13,52,5,0,96,82]),([w170,w44,w81,w1,w4,w57],[5,7,12,17,13,8,14,10,33,2,20,153]),([w334,w0,w1,w2,w4,w57],[1,3,8,17,23,12,20,18,44,140,122]),([w112,w1,w86,w4,w57],[2,6,5,8,19,10,100,81,0]),([w149,w0,w335,w1,w2,w4],[6,11,60,5,18,8,65,3,72,81,78,96])]
noncomputable def s10_G5x27:=[([w45,w55,w52,w4,w57],[5,6,7,8,10,1,15,11,3,20,9,33,81,98]),([w83,w44,w29,w45,w4,w57],[7,10,8,11,6,14,15,22,33,43,81,87,100]),([w36,w44,w29,w0,w134,w57],[1,7,3,11,13,17,18,20,8,12,81,99]),([w36,w44,w29,w0,w93,w57],[8,10,11,13,17,18,3,20,87,95]),([w36,w44,w81,w9,w4,w57],[8,18,17,5,3,20,11,6,2,9,0,81]),([w36,w44,w29,w141,w4,w57],[10,11,18,22,12,2,6,43,81]),([w74,w102,w81,w1,w4,w57],[7,9,12,3,8,13,17,100,104,82]),([w0,w1,w132,w329,w2,w4],[3,7,8,10,34,11,13,26,43,1,81,96]),([w170,w44,w10,w1,w4,w57],[7,3,8,10,11,12,13,22,5,1,2,100]),([w141,w1,w336,w2,w4,w57],[1,10,11,12,34,5,15,3,93])]
noncomputable def s10_G5x28:=[([w84,w129,w85,w0,w1,w57],[1,7,17,8,14,13,19,2,10,84]),([w0,w1,w337,w2,w4,w57],[1,2,8,13,17,18,23,12,7,88,78]),([w12,w45,w55,w2,w4,w57],[5,7,8,6,1,2,19,10,3,12,98,92]),([w212,w45,w55,w2,w4,w57],[5,10,1,13,11,9,23,3,8,31,12,81,93]),([w44,w29,w45,w74,w57],[8,22,15,5,10,3,11,14,13,19,9,33,0,81,97,87,95]),([w254,w105,w0,w1,w4,w57],[8,26,12,22,5,6,11,4,10,17,53,82,81]),([w45,w1,w338,w2,w4,w57],[6,8,10,17,22,2,11,13,20,82,84]),([w0,w1,w93,w52,w115,w57],[8,20,7,10,11,26,13,88,87,81]),([w100,w0,w55,w4,w57],[3,5,7,8,10,12,6,11,25,0,81,96]),([w50,w0,w1,w86,w4,w57],[5,8,34,1,33,11,81,132,100,88]),([w239,w0,w1,w115,w57],[3,7,8,6,2,5,9,96,81,82,88]),([w339,w0,w1,w272,w4,w57],[6,8,1,23,33,2,11,10,88,132,96])]
noncomputable def s10_G5x29:=[([w84,w235,w0,w1,w4,w57],[1,6,8,10,18,11,81,82]),([w44,w66,w0,w4,w57],[6,7,10,11,9,8,17,2,3,81,82,101,88]),([w44,w66,w35,w4,w57],[6,7,10,11,8,3,17,20,15,81,82]),([w131,w105,w0,w1,w4,w57],[10,15,26,12,11,6,8,23,83,96,82,81]),([w340,w0,w1,w2,w4,w57],[1,5,8,7,20,12,6,88,78]),([w29,w220,w0,w1,w2,w4],[7,41,8,1,6,12,22,34,96,78,81,82]),([w111,w0,w1,w4,w57],[6,7,8,11,31,26,96,81,0]),([w341,w44,w0,w1,w4,w57],[3,5,8,18,17,10,6,82,83]),([w100,w112,w1,w4,w57],[3,14,6,8,7,11,96,0,81])]
noncomputable def s10_G5x30:=[([w84,w0,w1,w93,w4,w57],[1,8,10,11,13,18,17,12,81,82]),([w84,w0,w1,w130,w4,w57],[6,7,8,10,13,11,81,82]),([w342,w0,w1,w2,w4,w57],[1,8,10,17,12,11,23,13,81,78,88]),([w44,w45,w82,w4,w57],[7,8,3,10,20,5,15,11,14,23,0,81,82]),([w105,w74,w1,w4,w57],[7,8,10,9,12,5,15,11,14,23,0,81,82]),([w98,w44,w29,w45,w4,w57],[7,10,11,22,3,20,9,33,0,81]),([w343,w45,w1,w2,w4,w57],[7,8,34,17,2,13,19,82]),([w0,w1,w344,w2,w4,w57],[1,5,6,12,8,10,11,4,81,78]),([w36,w225,w2,w4,w345,w57],[7,10,1,13,4,18,6,17,11,5,12,87]),([w100,w165,w0,w4,w57],[3,14,7,23,8,12,17,9,10,81,96,88]),([w44,w217,w0,w1,w57],[8,36,34,18,17,10,12,46,4,9,82,81]),([w44,w204,w74,w0,w57],[1,8,18,3,17,6,11,46,100,81]),([w44,w192,w74,w1,w57],[8,22,9,10,13,17,11,26,100,81]),([w176,w0,w1,w17,w4,w57],[1,3,5,4,8,15,26,122,81,82]),([w176,w0,w1,w2,w115,w57],[3,8,10,18,5,17,20,26,56,4,12]),([w111,w112,w1,w4,w57],[6,7,8,31,11,26,96,81,0]),([w0,w52,w4,w173,w346,w57],[5,6,7,10,8,11,4,1,3,83]),([w29,w347,w0,w1,w80,w57],[3,8,22,14,11,12,17,100]),([w0,w1,w348,w2,w4,w96],[3,10,11,60,18,22,8,5,33,100,87])]
noncomputable def s10_G5x31:=[([w66,w84,w0,w4,w57],[6,7,9,10,11,8,17,12,81,82,76]),([w84,w0,w1,w132,w4,w57],[6,7,8,10,19,11,20,87,82]),([w44,w45,w55,w4,w57],[5,7,8,6,10,2,11,3,9,15,12,31,0,81,82]),([w97,w45,w55,w4,w57],[5,7,8,6,10,11,3,9,13,2,0,12,81,98]),([w83,w44,w0,w1,w80,w57],[8,7,5,6,11,17,12,27,4,2,9,10,78,88]),([w0,w1,w349,w2,w4],[1,3,7,8,10,5,6,13,20,4,24,81]),([w66,w0,w2,w4,w57,w280],[1,5,6,10,13,24,4,40,3,11,81]),([w66,w1,w2,w4,w57,w280],[3,5,6,10,20,24,4,40,1,62,81]),([w36,w44,w29,w81,w4,w57],[8,6,27,11,18,3,12,14,20,2,0,81,82,125]),([w36,w44,w29,w171,w4,w57],[10,18,11,22,3,12,2,20,1,0,81]),([w36,w29,w0,w2,w193,w96],[10,11,13,1,6,3,12,24,43,2,22,0,100,128,81]),([w189,w10,w1,w2,w4,w96],[10,11,13,38,18,22,19,5,96]),([w350,w220,w0,w1,w2,w4],[1,9,41,4,10,7,17,96]),([w0,w81,w1,w109,w4,w57],[5,12,14,17,57,100,0,122,82,76,96])]
noncomputable def s10_G5x32:=[([w45,w1,w93,w2,w57,w351],[10,1,3,13,11,20,15,19,18,24,5,83]),([w0,w79,w1,w4,w62,w57],[14,27,17,31,53,0,84,100,83,82,81]),([w53,w1,w93,w2,w57,w351],[10,3,43,11,24,20,2,15,19,1,7,38,5]),([w0,w126,w2,w115,w57,w96],[3,10,11,6,12,7,15,83,0]),([w75,w0,w1,w52,w4,w57],[3,2,7,10,33,31,22,11,12,78,76,96])]
noncomputable def s10_G5x33:=[([w98,w45,w2,w4,w57,w96],[10,11,6,17,15,3,20,5,7,9,43,83]),([w0,w99,w2,w4,w57,w96],[6,10,11,15,13,7,3,48,83]),([w36,w44,w29,w0,w62,w57],[8,3,12,10,17,20,27,18,6,11,2,5,0,96,125]),([w187,w0,w1,w2,w57,w167],[3,9,10,11,13,7,96,93,104]),([w72,w74,w0,w102,w1,w4],[9,12,3,5,7,8,36,13,17,0,100,104]),([w72,w0,w102,w1,w4],[3,14,5,9,12,17,7,8,10,13,0,100,104,111,146]),([w245,w0,w1,w2,w57,w194],[1,12,6,10,11,25,15,8,100])]
noncomputable def s10_G5x34:=[([w10,w352,w1,w2,w4,w57],[3,10,13,11,31,17,2,15,34,19,5,37]),([w10,w117,w1,w2,w4,w57],[1,3,8,10,11,27,2,15,17,34,5,87]),([w172,w36,w241,w0,w2,w4],[6,1,7,20,13,49,12,5,2,9,11,24,22,96]),([w353,w55,w2,w4,w57],[3,8,7,10,38,13,9,11,81,106]),([w217,w0,w1,w2,w57,w167],[1,12,10,36,4,7,96,104]),([w354,w0,w1,w132,w4,w57],[7,10,17,19,34,11,13,26,37,2,82,78,80]),([w226,w0,w1,w2,w57,w194],[3,6,10,58,11,20,8,2,96])]
noncomputable def s10_G5x35:=[([w84,w45,w55,w2,w4,w57],[5,7,8,6,19,4,12,0,98,99,92]),([w355,w45,w55,w2,w4,w57],[6,10,23,1,13,11,8,9,5,3,24,25,81]),([w354,w10,w45,w1,w4,w57],[7,10,1,13,11,22,6,20,3,81,111,82,93]),([w98,w44,w356,w1,w4,w57],[7,8,6,10,4,13,2,14,82,81,101]),([w36,w44,w105,w0,w4,w57],[6,8,17,18,81,82,76]),([w192,w74,w1,w2,w57,w167],[9,10,3,11,13,34,24,7,96]),([w357,w220,w0,w1,w2,w4],[5,41,17,51,1,8,39,12,6,9,81,96,78])]
noncomputable def s10_G5x36:=[([w66,w0,w2,w4,w57,w96],[6,10,11,17,8,2,3,81,82,101,103]),([w66,w35,w2,w4,w57,w96],[5,10,11,6,3,8,16,20,15,81]),([w74,w117,w1,w2,w4,w57],[1,8,10,5,15,11,14,23,27,6,13,0,81]),([w0,w126,w358,w1,w2,w57],[7,10,12,14,31,3,4,22,6,11]),([w0,w359,w132,w2,w4,w57],[10,11,17,19,26,9,34,3,81,82,78])]
noncomputable def s10_G5x37:=[([w0,w360,w2,w4,w57,w96],[3,10,11,17,23,20,31,8,81]),([w98,w353,w1,w2,w4,w57],[8,10,7,6,20,11,38,13,2,15,12,81,82,101]),([w83,w44,w0,w1,w62,w57],[8,3,7,5,6,10,17,2,9,12,27,0,127,88]),([w0,w55,w148,w4,w57,w96],[5,6,10,12,11,8,9,81,96]),([w112,w55,w2,w4,w57,w96],[5,6,10,3,8,9,11,19,2,81,96,100]),([w192,w353,w1,w2,w4,w57],[10,17,12,26,11,6,5,3,116,96,83]),([w192,w361,w1,w2,w4,w57],[10,13,34,22,38,8,17,2,11,5,116,82])]
noncomputable def s10_G5x38:=[([w45,w55,w2,w4,w57,w96],[5,6,10,15,14,11,3,19,7,9,12]),([w45,w55,w2,w4,w57,w122],[5,6,10,8,11,3,9,13,1,12,0,81]),([w0,w362,w1,w2,w4,w57],[1,2,6,8,10,11,12,23,3,29,15,81,84,96]),([w0,w1,w35,w363,w4,w57],[5,8,10,11,22,17,12,31,3,16,1,2,30]),([w36,w0,w1,w363,w4,w57],[8,10,17,11,1,5,22,3,13,26,62,2,30,31,96,122]),([w53,w55,w2,w4,w57,w96],[5,10,6,12,14,3,11,20,7,13,0]),([w53,w112,w2,w4,w57,w96],[6,10,5,12,14,11,13,7,1,3,0,96]),([w0,w364,w55,w2,w4,w57],[3,5,8,9,10,12,11,23,36,81,96]),([w220,w0,w1,w365,w2,w4],[5,41,6,8,51,9,39,31,1,17,81,78,96])]
noncomputable def s10_G5x39:=[([w45,w82,w2,w4,w57,w96],[10,3,20,11,15,14,5,23,6,7,9]),([w112,w35,w2,w4,w57,w96],[6,5,10,11,3,8,31,20,2,81]),([w165,w0,w148,w4,w57,w96],[3,5,10,14,11,23,7,93,104,96]),([w366,w217,w0,w1,w2,w57],[1,10,36,12,11,34,26,18,96]),([w10,w367,w1,w2,w4,w57],[38,27,4,10,17,6,15,5,20,82,111,83]),([w29,w0,w358,w1,w2,w57],[7,10,14,8,1,4,12,22,11,5,93,133])]
noncomputable def s10_G5x40:=[([w368,w0,w1,w248,w4,w57],[1,6,8,10,11,13,22,23,16,82,81,83]),([w369,w66,w0,w2,w4,w57],[1,10,16,11,43,13,12,6,8,17,18,30,0,82,81]),([w370,w105,w0,w1,w4,w57],[7,8,15,12,1,5,6,10,11,17,14,54,82,81]),([w44,w356,w1,w93,w4,w57],[7,8,3,12,27,10,20,4,11,1,81]),([w369,w36,w44,w29,w0,w57],[10,11,3,12,20,27,6,18,43,2,23,0,100,125]),([w44,w0,w126,w371,w1,w57],[3,14,7,8,12,9,11,17,31,135,83]),([w29,w0,w359,w52,w4,w57],[3,7,10,11,15,8,31,6,81,78]),([w263,w0,w1,w372,w4,w57],[5,8,6,3,10,11,22,17,13,31,83,117])]
noncomputable def s10_G5x41:=[([w100,w0,w1,w4,w57,w167],[3,5,6,10,12,27,7,96,93,104]),([w97,w239,w0,w1,w4,w57],[3,5,7,8,2,9,6,88,96,81,82,135]),([w44,w356,w1,w132,w4,w57],[7,8,34,3,10,4,13,82,81])]
noncomputable def s10_G5x42:=[([w44,w29,w45,w74,w2,w57],[2,7,8,5,14,19,3,10,13,9,38,82,95]),([w45,w1,w2,w373,w4,w57],[2,8,17,34,1,3,13,19,5,82]),([w36,w374,w0,w2,w4,w57],[1,8,10,11,17,3,9,13,38,24,43,2,30]),([w97,w100,w0,w1,w4,w57],[3,5,7,8,12,13,36,81,127,82,88,96]),([w10,w1,w2,w4,w375,w57],[7,10,13,11,22,38,19,8,34,81,82]),([w376,w0,w1,w272,w4,w57],[6,7,23,8,1,33,10,2,11,4,13,88])]
noncomputable def s10_G5x43:=[([w105,w0,w1,w4,w57,w351],[10,15,12,11,1,6,23,7,83,82,81]),([w44,w29,w0,w79,w4,w57],[7,14,6,27,8,2,12,33,0,82,76,100,84]),([w0,w126,w371,w1,w2,w57],[3,8,9,14,17,135,88,83]),([w44,w105,w74,w1,w4,w57],[7,8,5,14,15,12,3,9,0,82,81,95]),([w44,w377,w74,w0,w1,w57],[7,8,5,17,34,13,10,37,82]),([w239,w0,w1,w4,w57,w167],[1,3,5,11,33,23,7,96,104]),([w44,w103,w74,w0,w1,w57],[7,8,9,10,13,11,0,100,94]),([w0,w1,w378,w132,w4,w57],[3,8,11,17,34,13,19,26,7,37,43,1,2,96,78])]
noncomputable def s10_G5x44:=[([w77,w45,w55,w2,w4,w57],[5,7,8,1,2,3,9,10,12,98]),([w45,w1,w2,w379,w4,w57],[2,5,6,8,1,3,19,13,39,9,0,81]),([w353,w35,w2,w4,w115,w57],[8,7,10,11,3,13,20,12,6,58,5,15,16,106]),([w172,w222,w0,w35,w2,w4],[5,17,12,31,25,13,19,2,11,16,1,96]),([w53,w1,w2,w379,w4,w57],[5,8,14,4,6,3,12,31,19,15,1,28,96]),([w29,w0,w102,w1,w2,w57],[3,8,6,14,12,17,5,100,88,104]),([w44,w29,w0,w102,w1,w57],[3,14,7,17,8,6,5,81,100,104,88]),([w172,w380,w0,w1,w2,w4],[5,13,17,8,1,19,25,11,96,112])]
noncomputable def s10_G5x45:=[([w34,w66,w1,w2,w4,w57],[3,8,18,15,16,43,5,11,82]),([w381,w45,w55,w2,w4,w57],[5,10,1,3,9,13,11,23,7,12]),([w45,w55,w382,w2,w4,w57],[5,6,1,3,9,13,8,10,12,0,98,81]),([w172,w383,w0,w1,w2,w4],[5,8,12,17,25,15,31,11,96]),([w36,w0,w296,w52,w4,w57],[1,6,8,10,11,17,3,20,33,13,18,2,96,82]),([w36,w0,w296,w372,w4,w57],[5,8,6,12,3,10,11,22,13,17,83]),([w74,w1,w2,w91,w57,w276],[10,12,31,11,15,3,5,83,82]),([w354,w0,w126,w1,w57],[1,6,12,17,81,82,93]),([w1,w128,w2,w4,w57,w276],[5,10,12,31,14,4,23,132,82]),([w10,w353,w1,w384,w4,w57],[7,13,38,8,10,11,34,22,19,81,109]),([w44,w29,w0,w385,w1,w57],[3,8,22,14,6,94,100,81])]
noncomputable def s10_G5x46:=[([w44,w386,w0,w1,w4,w57],[3,14,6,17,7,8,12,88,76]),([w387,w0,w35,w52,w4,w57],[6,8,10,11,31,3,1,20,33,2,29,78,96,81]),([w172,w189,w1,w35,w2,w4],[5,17,12,8,31,25,15,2,11,16,1,96]),([w172,w189,w36,w1,w2,w4],[5,8,17,1,13,15,25,11,24,9,96]),([w387,w53,w0,w52,w4,w57],[6,10,11,15,33,1,23,3,62,83,84,96]),([w0,w1,w2,w4,w388,w57],[10,17,15,34,11,12,26,93,109,82]),([w389,w0,w1,w4,w96],[2,49,5,10,6,11,96,81,78]),([w29,w0,w1,w363,w57],[2,6,8,3,10,22,1,33,5,17,7,96]),([w44,w29,w390,w0,w1,w57],[3,8,22,14,6,10,11,1,100,81])]
noncomputable def s10_G5x47:=[([w10,w45,w52,w4,w57,w96],[10,11,17,34,2,15,3,19,20,12,31,81]),([w10,w45,w2,w391,w4,w57],[8,4,1,13,3,17,34,15,19,14,5,20,9,28]),([w157,w53,w132,w2,w4,w57],[6,10,11,14,3,15,20,17,7,43,13,1,48]),([w0,w132,w392,w2,w4,w57],[3,10,13,11,17,34,12,37,2,93,82]),([w0,w132,w393,w2,w4,w57],[3,10,13,11,17,34,12,19,37,2,82,80]),([w29,w390,w0,w1,w52,w57],[2,8,3,6,22,10,11,12,96,81]),([w394,w192,w1,w2,w4,w57],[10,34,15,19,11,17,31,116,100,81])]
noncomputable def s10_G5x48:=[([w1,w130,w2,w4,w57,w395],[1,13,2,3,6,10,11,17,7]),([w239,w0,w1,w4,w57,w96],[3,2,5,4,23,33,7,78,96]),([w204,w0,w359,w2,w4,w57],[1,3,7,10,15,4,34,8,22,11,81,82]),([w0,w132,w2,w391,w4,w57],[3,8,13,17,34,38,19,39,37,2,82,78,80]),([w0,w1,w2,w396,w4,w57],[3,10,17,34,13,4,19,26,37,2,1,38,82,78]),([w192,w1,w359,w2,w4,w57],[3,6,7,8,10,11,32,31,13,19,81])]
noncomputable def s10_G5x49:=[([w10,w45,w393,w2,w4,w57],[7,10,1,13,11,22,3,6,20,9,12,81,93]),([w10,w45,w392,w2,w4,w57],[10,22,8,17,34,1,13,11,3,5,19,20,9]),([w0,w132,w52,w4,w57,w96],[3,10,11,17,34,33,20,26,7,83,82])]
noncomputable def s10_G5x50:=[([w66,w355,w0,w2,w4,w57],[6,10,11,1,13,23,8,83,81,82]),([w44,w45,w55,w2,w4,w57],[5,7,8,6,2,3,9,10,12,31,0,77,92]),([w157,w45,w55,w2,w4,w57],[5,10,1,15,11,3,9,23,7,24,0]),([w97,w45,w55,w2,w4,w57],[5,7,8,6,9,10,13,12,0,98,92]),([w45,w74,w2,w391,w4,w57],[8,1,3,2,5,13,19,6,9,15,23,0,108,96]),([w356,w1,w93,w2,w4,w57],[1,3,8,18,13,20,4,10,12,81]),([w353,w1,w93,w2,w4,w57],[1,3,8,7,10,13,20,11,24,81]),([w0,w126,w1,w52,w57,w351],[15,19,1,10,11,31,33,7,12,83,78]),([w0,w126,w1,w52,w57,w397],[19,1,10,11,6,8,23,5,7,29,135]),([w0,w55,w60,w4,w57,w96],[5,6,8,9,10,11,38,13,81,96]),([w0,w55,w2,w391,w4,w57],[3,5,6,8,9,19,39,2,81,96,106]),([w0,w1,w2,w123,w4,w57],[3,5,6,8,4,31,19,1,2,28,0,106,81,142])]
noncomputable def s10_G5x51:=[([w36,w0,w52,w4,w57,w96],[6,10,11,17,3,20,83,78,76]),([w66,w0,w2,w4,w57,w395],[1,5,6,10,11,16,13,40,76]),([w44,w45,w82,w2,w4,w57],[7,8,3,20,5,15,14,16,4,82,92]),([w352,w74,w1,w2,w4,w57],[10,13,31,5,11,15,14,23,6,24,81]),([w45,w398,w2,w4,w57],[7,8,4,6,5,1,3,9,2,10,24,81,84]),([w45,w399,w2,w4,w57],[6,5,7,8,4,1,3,9,10,24,81,84,86]),([w0,w1,w93,w52,w57,w351],[3,8,10,11,33,26,20,17,13,1,5,88,81]),([w356,w1,w132,w2,w4,w57],[7,8,17,34,19,13,82,78]),([w353,w1,w132,w2,w4,w57],[7,8,10,17,34,19,11,13,26,12,82]),([w400,w1,w132,w2,w4,w57],[3,7,8,10,17,34,11,13,37,26,1,82]),([w401,w112,w1,w2,w4,w57],[3,5,10,8,15,11,1,23,123,81])]
noncomputable def s10_G5x52:=[([w36,w0,w2,w391,w4,w57],[5,8,13,4,6,11,3,17,20,2,28,82,78,80]),([w36,w0,w296,w2,w4,w57],[1,6,10,11,17,3,13,20,12,24,2,80]),([w112,w1,w2,w4,w57,w395],[1,6,5,10,15,13,11,3,7,83]),([w402,w45,w55,w2,w4,w57],[5,10,8,11,1,3,9,23,2,13,24,0,81]),([w0,w1,w60,w4,w57,w122],[3,5,6,8,10,11,9,1,12,0,81,82]),([w0,w190,w1,w2,w4,w96],[2,49,10,96,93,76,100]),([w124,w0,w1,w4,w57],[1,6,11,8,7,31,96,0,81])]
noncomputable def s10_G5x53:=[([w45,w55,w2,w4,w57,w395],[5,6,10,1,13,11,3,8,12,7,19,21,41]),([w157,w66,w0,w2,w4,w57],[10,11,17,23,8,2,3,81,82,101,103]),([w45,w74,w52,w4,w57,w96],[5,15,10,11,14,3,23,7,6,12,31,96]),([w403,w0,w1,w2,w4,w57],[1,5,8,7,9,14,6,2,17,82,84]),([w0,w404,w1,w52,w4,w57],[6,15,10,11,31,33,3,12,62,23,83,84]),([w0,w55,w52,w4,w57,w96],[3,5,6,10,11,8,31,2,81,96,78]),([w405,w0,w1,w148,w4,w57],[3,5,11,12,9,14,104,96]),([w406,w112,w1,w2,w4,w57],[5,10,13,31,6,11,14,23,123,96])]
noncomputable def s10_G5x54:=[([w29,w45,w74,w2,w57,w96],[2,6,10,11,5,23,3,19,24,48,81]),([w44,w10,w105,w1,w4,w57],[7,8,14,6,17,15,43,82,81]),([w100,w74,w0,w1,w62,w57],[7,8,3,12,5,10,13,17,11,23,6,0,96,100]),([w75,w157,w0,w1,w2,w4],[3,15,10,4,1,9,7,22,117,81]),([w407,w0,w171,w1,w4,w57],[1,10,34,12,11,15,17,4,5,93,117]),([w390,w0,w171,w1,w2,w57],[1,12,8,10,11,22,23,14,4,93])]
noncomputable def s10_G5x55:=[([w333,w1,w130,w2,w4,w57],[1,6,10,11,17,13,20,8,93,84,87]),([w1,w130,w2,w4,w57,w408],[1,13,3,10,11,17,34,19,7]),([w409,w10,w45,w1,w4,w57],[10,22,1,13,3,17,34,49,5,20,82]),([w36,w0,w126,w2,w57,w96],[6,10,11,17,8,81,82,83,135]),([w44,w0,w1,w55,w62,w57],[3,7,8,5,6,10,17,9,11,12,31,0,100]),([w97,w0,w1,w55,w62,w57],[3,7,8,5,6,9,10,11,2,12,17,0,100]),([w204,w74,w0,w2,w57,w96],[10,12,8,11,17,34,81,96,82]),([w192,w74,w1,w2,w57,w96],[10,3,5,34,17,11,13,96,81]),([w44,w141,w0,w1,w62,w57],[8,22,6,5,12,13,14,17,2,3,11,26,100]),([w29,w294,w0,w2,w57,w96],[10,11,17,23,8,59,81,100]),([w410,w171,w1,w2,w4,w57],[1,10,34,17,12,11,3,15,4,5,9,93])]
noncomputable def s10_G5x56:=[([w34,w45,w1,w93,w2,w57],[8,18,1,3,13,20,15,11,24,6,85]),([w84,w45,w74,w1,w114,w57],[7,8,1,17,5,13,19,9,11,6,23,0,84,100,89,97]),([w44,w45,w74,w1,w62,w57],[7,8,15,5,3,13,14,9,11,23,6,26,0,95,97]),([w368,w0,w1,w52,w4,w57],[6,8,23,22,10,11,1,13,16,78,81,83]),([w44,w0,w1,w82,w62,w57],[3,7,8,12,20,9,10,11,17,31,5,6,23,0,101]),([w172,w411,w0,w1,w2,w4],[3,31,5,17,32,20,7,18,1,11,16,78,96]),([w34,w53,w1,w93,w2,w57],[7,8,3,20,43,38,2,1,11,6,82]),([w36,w44,w0,w296,w4,w57],[10,17,27,11,6,3,20,12,24,1,2,100,81]),([w44,w0,w371,w1,w4,w57],[3,14,7,17,8,12,9,11,31,135,83]),([w44,w53,w74,w1,w62,w57],[7,8,5,14,3,12,15,9,11,19,23,20,13,6,31,0,95]),([w217,w0,w1,w2,w57,w96],[10,36,34,5,46,11,12,96,81]),([w409,w0,w1,w132,w4,w57],[3,10,17,34,11,13,26,37,2,93,82,111]),([w226,w0,w1,w2,w57,w412],[3,10,63,11,20,58,6,8,96]),([w29,w413,w171,w1,w2,w57],[7,10,1,34,4,14,12,22,5,93,133]),([w414,w0,w1,w2,w4,w57],[1,3,2,10,6,12,17,93,117,118])]
noncomputable def s10_G5x57:=[([w36,w0,w1,w125,w4,w57],[5,8,10,11,1,17,13,3,20,24,2,9,30,78,80]),([w45,w0,w35,w125,w4,w57],[5,8,10,22,11,17,38,31,3,2,30,0]),([w105,w0,w1,w4,w56,w57],[7,15,26,12,8,10,17,5,11,14,53,0,77,81,83]),([w105,w0,w1,w4,w57,w415],[5,15,26,6,12,10,8,17,3,83,77,81]),([w36,w0,w35,w125,w4,w57],[8,10,11,17,1,3,12,20,31,13,16,24,30,78]),([w36,w53,w0,w125,w4,w57],[8,10,17,11,1,13,9,24,38,43,3,2,30,0]),([w0,w416,w126,w1,w57],[1,5,10,11,31,17,135,83,93]),([w74,w70,w1,w2,w4,w276],[10,12,31,4,14,5,23,132,82]),([w97,w0,w86,w55,w4,w57],[3,5,7,6,8,9,2,0,81,88,100,106]),([w407,w141,w0,w1,w4,w57],[1,10,11,12,34,5,15,93,117])]
noncomputable def s10_G5x58:=[([w84,w129,w0,w1,w114,w57],[1,7,14,19,13,8,17,6,11,5,84,83]),([w66,w0,w2,w4,w57,w351],[1,10,11,16,43,13,6,8,17,18,29]),([w66,w1,w2,w4,w57,w351],[10,15,16,43,11,19,6,18,83]),([w44,w45,w35,w4,w62,w57],[7,8,14,3,20,17,11,24,31,0,91,82,81,83]),([w44,w74,w79,w1,w4,w57],[7,8,3,5,15,13,14,9,10,19,31,0,95,87]),([w0,w1,w35,w417,w4,w57],[5,34,10,11,3,31,1,83,101]),([w36,w44,w0,w109,w4,w57],[8,17,23,3,18,27,20,0,81,100,96,125,76]),([w36,w0,w1,w417,w4,w57],[5,34,10,11,1,3,17,31,83,125]),([w0,w126,w1,w41,w57,w351],[1,10,11,12,15,35,8,31,88,83]),([w0,w126,w1,w41,w57,w397],[10,12,11,15,35,1,6,7,83]),([w0,w404,w1,w41,w4,w57],[1,6,11,23,32,3,132,83]),([w105,w0,w1,w4,w62,w57],[7,12,14,10,8,9,17,24,4,53,0,132,82,81,83]),([w172,w0,w1,w2,w4,w289],[5,12,14,15,31,17,11,24,96,132,112]),([w127,w0,w1,w4,w57],[2,6,8,7,10,33,26,11,17,15,0,81,155]),([w29,w226,w0,w2,w57,w96],[3,10,11,2,6,58,20,96,76]),([w172,w189,w29,w0,w1,w2],[1,5,12,17,8,15,11,96])]
noncomputable def s10_G5x59:=[([w45,w1,w148,w4,w57,w167],[5,10,1,3,13,11,19,23,7,9,96]),([w44,w29,w45,w0,w62,w57],[7,14,8,17,6,27,2,3,9,11,5,0,81,84,83]),([w172,w0,w1,w2,w4,w95],[1,5,8,17,13,25,15,11,96]),([w44,w0,w126,w1,w62,w57],[3,14,7,8,12,9,17,11,5,31,135,83]),([w0,w126,w1,w125,w57],[1,10,17,11,12,93,135,83,79]),([w53,w1,w148,w4,w57,w167],[5,10,3,12,11,19,31,23,24,1,7,96]),([w100,w0,w102,w1,w4,w57],[3,14,5,7,8,17,12,13,9,0,96,81]),([w172,w0,w277,w1,w2],[5,12,15,1,6,3,11,96,100]),([w264,w0,w1,w418,w4,w57],[5,8,22,6,10,11,3,13,31,83])]
noncomputable def s10_G5x60:=[([w44,w129,w0,w1,w62,w57],[3,14,7,12,27,17,8,6,5,78,88,83]),([w45,w55,w2,w4,w57,w167],[5,6,10,1,3,13,19,11,7,12]),([w36,w44,w29,w356,w4,w57],[8,14,12,18,27,3,10,1,20,11,17,43,125]),([w1,w128,w2,w4,w57,w167],[3,5,10,12,11,31,23,20,15,8,81]),([w74,w0,w102,w1,w62,w57],[9,12,3,5,13,100,0,104,82]),([w10,w353,w1,w52,w4,w57],[3,10,33,26,11,17,34,5,12,15,0,82,78,83]),([w44,w0,w419,w1,w4,w57],[6,7,8,14,10,12,4,1,2,3,43,81,100]),([w172,w222,w29,w0,w2],[3,15,1,5,8,17,11,96,100])]
noncomputable def s10_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s10_G5x0) (BL s10_G5x1)) (BN (BL s10_G5x2) (BL s10_G5x3))) (BN (BN (BL s10_G5x4) (BL s10_G5x5)) (BN (BL s10_G5x6) (BL s10_G5x7)))) (BN (BN (BN (BL s10_G5x8) (BL s10_G5x9)) (BN (BL s10_G5x10) (BL s10_G5x11))) (BN (BN (BL s10_G5x12) (BL s10_G5x13)) (BN (BL s10_G5x14) (BL s10_G5x15))))) (BN (BN (BN (BN (BL s10_G5x16) (BL s10_G5x17)) (BN (BL s10_G5x18) (BL s10_G5x19))) (BN (BN (BL s10_G5x20) (BL s10_G5x21)) (BN (BL s10_G5x22) (BL s10_G5x23)))) (BN (BN (BN (BL s10_G5x24) (BL s10_G5x25)) (BN (BL s10_G5x26) (BL s10_G5x27))) (BN (BN (BL s10_G5x28) (BL s10_G5x29)) (BN (BL s10_G5x30) (BL s10_G5x31)))))) (BN (BN (BN (BN (BN (BL s10_G5x32) (BL s10_G5x33)) (BN (BL s10_G5x34) (BL s10_G5x35))) (BN (BN (BL s10_G5x36) (BL s10_G5x37)) (BN (BL s10_G5x38) (BL s10_G5x39)))) (BN (BN (BN (BL s10_G5x40) (BL s10_G5x41)) (BN (BL s10_G5x42) (BL s10_G5x43))) (BN (BL s10_G5x44) (BN (BL s10_G5x45) (BL s10_G5x46))))) (BN (BN (BN (BL s10_G5x47) (BN (BL s10_G5x48) (BL s10_G5x49))) (BN (BN (BL s10_G5x50) (BL s10_G5x51)) (BN (BL s10_G5x52) (BL s10_G5x53)))) (BN (BN (BL s10_G5x54) (BN (BL s10_G5x55) (BL s10_G5x56))) (BN (BN (BL s10_G5x57) (BL s10_G5x58)) (BN (BL s10_G5x59) (BL s10_G5x60)))))))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x3 : K true s10_T s10_t 4 s10_D4 s10_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x4 : K true s10_T s10_t 4 s10_D4 s10_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x5 : K true s10_T s10_t 4 s10_D4 s10_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x6 : K true s10_T s10_t 4 s10_D4 s10_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x7 : K true s10_T s10_t 4 s10_D4 s10_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x8 : K true s10_T s10_t 4 s10_D4 s10_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x9 : K true s10_T s10_t 4 s10_D4 s10_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x10 : K true s10_T s10_t 4 s10_D4 s10_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x11 : K true s10_T s10_t 4 s10_D4 s10_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x12 : K true s10_T s10_t 4 s10_D4 s10_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x13 : K true s10_T s10_t 4 s10_D4 s10_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x14 : K true s10_T s10_t 4 s10_D4 s10_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x15 : K true s10_T s10_t 4 s10_D4 s10_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x16 : K true s10_T s10_t 4 s10_D4 s10_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x17 : K true s10_T s10_t 4 s10_D4 s10_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x18 : K true s10_T s10_t 4 s10_D4 s10_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x19 : K true s10_T s10_t 4 s10_D4 s10_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x20 : K true s10_T s10_t 4 s10_D4 s10_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x21 : K true s10_T s10_t 4 s10_D4 s10_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x22 : K true s10_T s10_t 4 s10_D4 s10_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x23 : K true s10_T s10_t 4 s10_D4 s10_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x24 : K true s10_T s10_t 4 s10_D4 s10_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x25 : K true s10_T s10_t 4 s10_D4 s10_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x26 : K true s10_T s10_t 4 s10_D4 s10_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x27 : K true s10_T s10_t 4 s10_D4 s10_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x28 : K true s10_T s10_t 4 s10_D4 s10_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x29 : K true s10_T s10_t 4 s10_D4 s10_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x30 : K true s10_T s10_t 4 s10_D4 s10_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x31 : K true s10_T s10_t 4 s10_D4 s10_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x32 : K true s10_T s10_t 4 s10_D4 s10_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x33 : K true s10_T s10_t 4 s10_D4 s10_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x34 : K true s10_T s10_t 4 s10_D4 s10_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x35 : K true s10_T s10_t 4 s10_D4 s10_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x36 : K true s10_T s10_t 4 s10_D4 s10_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x37 : K true s10_T s10_t 4 s10_D4 s10_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x38 : K true s10_T s10_t 4 s10_D4 s10_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x39 : K true s10_T s10_t 4 s10_D4 s10_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x40 : K true s10_T s10_t 4 s10_D4 s10_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x41 : K true s10_T s10_t 4 s10_D4 s10_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x42 : K true s10_T s10_t 4 s10_D4 s10_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x43 : K true s10_T s10_t 4 s10_D4 s10_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x44 : K true s10_T s10_t 4 s10_D4 s10_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x45 : K true s10_T s10_t 4 s10_D4 s10_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x46 : K true s10_T s10_t 4 s10_D4 s10_G5x46 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x47 : K true s10_T s10_t 4 s10_D4 s10_G5x47 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x48 : K true s10_T s10_t 4 s10_D4 s10_G5x48 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x49 : K true s10_T s10_t 4 s10_D4 s10_G5x49 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x50 : K true s10_T s10_t 4 s10_D4 s10_G5x50 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x51 : K true s10_T s10_t 4 s10_D4 s10_G5x51 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x52 : K true s10_T s10_t 4 s10_D4 s10_G5x52 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x53 : K true s10_T s10_t 4 s10_D4 s10_G5x53 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x54 : K true s10_T s10_t 4 s10_D4 s10_G5x54 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x55 : K true s10_T s10_t 4 s10_D4 s10_G5x55 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x56 : K true s10_T s10_t 4 s10_D4 s10_G5x56 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x57 : K true s10_T s10_t 4 s10_D4 s10_G5x57 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x58 : K true s10_T s10_t 4 s10_D4 s10_G5x58 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x59 : K true s10_T s10_t 4 s10_D4 s10_G5x59 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x60 : K true s10_T s10_t 4 s10_D4 s10_G5x60 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LL s10_B s10_W s10_I4 s10_C5x1)) (LN (LL s10_B s10_W s10_I4 s10_C5x2) (LL s10_B s10_W s10_I4 s10_C5x3))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x4) (LL s10_B s10_W s10_I4 s10_C5x5)) (LN (LL s10_B s10_W s10_I4 s10_C5x6) (LL s10_B s10_W s10_I4 s10_C5x7)))) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x8) (LL s10_B s10_W s10_I4 s10_C5x9)) (LN (LL s10_B s10_W s10_I4 s10_C5x10) (LL s10_B s10_W s10_I4 s10_C5x11))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x12) (LL s10_B s10_W s10_I4 s10_C5x13)) (LN (LL s10_B s10_W s10_I4 s10_C5x14) (LL s10_B s10_W s10_I4 s10_C5x15))))) (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x16) (LL s10_B s10_W s10_I4 s10_C5x17)) (LN (LL s10_B s10_W s10_I4 s10_C5x18) (LL s10_B s10_W s10_I4 s10_C5x19))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x20) (LL s10_B s10_W s10_I4 s10_C5x21)) (LN (LL s10_B s10_W s10_I4 s10_C5x22) (LL s10_B s10_W s10_I4 s10_C5x23)))) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x24) (LL s10_B s10_W s10_I4 s10_C5x25)) (LN (LL s10_B s10_W s10_I4 s10_C5x26) (LL s10_B s10_W s10_I4 s10_C5x27))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x28) (LL s10_B s10_W s10_I4 s10_C5x29)) (LN (LL s10_B s10_W s10_I4 s10_C5x30) (LL s10_B s10_W s10_I4 s10_C5x31)))))) (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x32) (LL s10_B s10_W s10_I4 s10_C5x33)) (LN (LL s10_B s10_W s10_I4 s10_C5x34) (LL s10_B s10_W s10_I4 s10_C5x35))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x36) (LL s10_B s10_W s10_I4 s10_C5x37)) (LN (LL s10_B s10_W s10_I4 s10_C5x38) (LL s10_B s10_W s10_I4 s10_C5x39)))) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x40) (LL s10_B s10_W s10_I4 s10_C5x41)) (LN (LL s10_B s10_W s10_I4 s10_C5x42) (LL s10_B s10_W s10_I4 s10_C5x43))) (LN (LL s10_B s10_W s10_I4 s10_C5x44) (LN (LL s10_B s10_W s10_I4 s10_C5x45) (LL s10_B s10_W s10_I4 s10_C5x46))))) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x47) (LN (LL s10_B s10_W s10_I4 s10_C5x48) (LL s10_B s10_W s10_I4 s10_C5x49))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x50) (LL s10_B s10_W s10_I4 s10_C5x51)) (LN (LL s10_B s10_W s10_I4 s10_C5x52) (LL s10_B s10_W s10_I4 s10_C5x53)))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x54) (LN (LL s10_B s10_W s10_I4 s10_C5x55) (LL s10_B s10_W s10_I4 s10_C5x56))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x57) (LL s10_B s10_W s10_I4 s10_C5x58)) (LN (LL s10_B s10_W s10_I4 s10_C5x59) (LL s10_B s10_W s10_I4 s10_C5x60)))))))
noncomputable def s10_G6x0:=[([w83,w45,w1,w2,w4,w57],[8,10,18,5,6,1,3,13,20,15,11,24,81,0,83,85,87,79]),([w83,w0,w1,w2,w4,w57],[10,1,3,5,6,11,13,20,17,24,2,9,81,88,78,80,82]),([w53,w45,w74,w2,w4,w57],[7,10,8,5,9,1,13,12,15,11,23,3,81,0,82,83]),([w141,w0,w1,w2,w4,w57],[1,6,5,8,10,12,11,2,15,13,81,88,78,79,80]),([w172,w129,w0,w1,w2,w4,w57],[1,2,13,3,6,8,34,14,11,5,88,78,96,86]),([w223,w45,w35,w2,w4,w57],[8,10,11,9,38,18,5,16,23,43,81,82,0,91]),([w45,w0,w55,w2,w4,w57],[5,6,7,8,10,1,11,13,9,31,3,12,0,81,76,93,92,98,106]),([w45,w1,w55,w2,w4,w57],[5,6,7,8,10,2,3,19,11,15,0,1,9,81,77,92,82,98]),([w45,w55,w2,w4,w57],[5,6,7,8,10,1,3,9,13,0,11,12,81,92,98]),([w165,w45,w74,w2,w4,w57],[3,9,7,10,8,1,5,13,15,11,14,23,81,0,87,107]),([w45,w74,w1,w2,w115,w57],[7,8,10,2,6,3,13,11,19,26,5,23,1,9,17,81,0,86,97]),([w45,w74,w1,w7,w2,w4,w57],[7,8,1,19,2,13,5,22,26,9,10,34,0,97,96]),([w45,w0,w188,w2,w4,w57],[5,6,8,10,11,1,15,18,13,12,14,20,9,81,96,76,86]),([w10,w45,w1,w130,w2,w4,w57],[7,10,8,13,11,17,34,22,0,82,81]),([w45,w420,w0,w1,w2,w4,w57],[7,8,10,23,1,11,19,99,82,93,86,84]),([w421,w0,w1,w2,w4,w57],[3,5,7,10,12,11,31,8,23,20,16,81,82,101,103]),([w0,w1,w128,w2,w4,w57],[5,8,10,12,20,31,18,11,23,3,81,82,0,101,103]),([w112,w1,w35,w2,w4,w57],[6,5,7,8,10,3,31,11,20,9,13,2,81,0,102,96,123,82]),([w0,w1,w82,w2,w115,w57],[3,7,8,10,31,58,34,11,20,5,23,12,17,81,102,96,82]),([w0,w1,w55,w2,w4,w57],[3,6,5,7,8,10,31,11,20,9,12,81,0,96,115,82,102,106]),([w141,w1,w35,w2,w4,w57],[6,5,7,8,10,11,38,3,20,2,32,15,1,16,81,0,88,92]),([w189,w1,w35,w2,w4,w57],[5,7,10,11,12,3,31,17,15,22,1,16,81,0,103,88,82,83,101]),([w36,w0,w55,w2,w4,w57],[1,5,8,10,11,6,18,3,9,13,20,24,56,81,0,88,121,106]),([w83,w0,w1,w133,w4,w57],[1,3,5,6,10,12,11,20,2,9,81,88,0,78,100,121]),([w83,w0,w1,w2,w4,w135],[11,1,5,6,8,12,15,81,0,88,93,78,80]),([w83,w53,w1,w2,w4,w57],[8,10,5,6,3,20,7,38,14,15,24,11,43,1,9,81,0,87]),([w36,w0,w1,w7,w2,w134,w57],[7,11,1,3,8,17,4,13,20,18,10,24,6,22,26,81,99,102,88]),([w131,w36,w0,w1,w2,w134,w57],[10,7,1,3,20,13,17,18,11,4,8,24,5,26,0,81,99,102,88]),([w36,w0,w188,w2,w4,w57],[1,5,8,10,11,6,12,3,13,20,18,2,24,81,96]),([w36,w420,w0,w1,w2,w4,w57],[8,10,18,20,1,11,49,26,13,42,82,93,96,83,125]),([w260,w0,w1,w2,w4,w57],[5,7,10,11,1,8,3,17,13,15,81,128,125,83,88,103,126]),([w189,w36,w1,w2,w4,w57],[3,5,7,10,11,1,15,13,17,22,24,81,0,128,88,125,82,103]),([w29,w0,w46,w1,w4,w57],[7,10,19,8,11,2,12,6,22,1,100,0,81,82,76]),([w53,w74,w1,w2,w91,w57],[10,12,31,15,5,11,23,13,20,3,81,0,82,133,96,83,100]),([w53,w1,w128,w2,w4,w57],[5,7,10,8,12,31,14,20,11,15,25,23,0,3,81,82]),([w53,w1,w55,w2,w4,w57],[5,7,10,8,6,3,20,31,14,15,11,9,12,0,81,82,79]),([w53,w74,w1,w2,w115,w57],[7,10,8,14,9,48,3,11,19,15,5,23,12,20,13,17,81,0,133,82]),([w53,w74,w1,w7,w2,w4,w57],[7,12,31,3,8,15,19,5,22,1,10,20,82,96]),([w29,w53,w10,w1,w2,w4,w57],[7,10,11,3,22,12,6,19,8,31,33,0,87,86,81]),([w29,w163,w0,w1,w2,w4,w57],[7,10,14,11,22,38,6,8,3,24,32,13,0,76,79]),([w422,w0,w55,w2,w4,w57],[8,10,12,11,13,9,31,36,81,6,20,88,0,93]),([w131,w0,w1,w55,w2,w4,w57],[10,20,31,6,7,23,11,1,5,2,0,106,96,102,142]),([w74,w0,w1,w133,w4,w57],[8,9,13,88,6,36,20,81,93,105]),([w74,w0,w1,w2,w4,w135],[8,10,12,11,13,81,6,36,20,0,88,93,78]),([w83,w165,w0,w2,w4,w57],[8,10,12,11,13,9,31,36,2,17,81,88,0,93]),([w423,w0,w1,w2,w4,w167],[1,10,9,5,11,8,23,39,96,6,15,0,81,93]),([w74,w0,w1,w424,w4,w57],[1,8,10,9,11,3,5,12,23,6,36,81,88,96,78]),([w74,w0,w1,w2,w150,w57],[5,9,10,13,3,17,11,23,81,88,78,96,93]),([w425,w0,w1,w2,w4,w57],[7,8,9,1,3,5,6,17,100,81,105]),([w426,w0,w1,w2,w4,w57],[7,8,9,1,3,5,17,100,6,81,105]),([w427,w0,w1,w2,w4,w57],[1,10,9,3,5,6,11,12,17,96,81,78]),([w428,w0,w1,w2,w4,w57],[8,10,13,11,38,36,81,15,104,88,96,76,111]),([w429,w0,w1,w2,w4,w57],[10,13,22,19,11,38,36,61,2,9,81,104,88,80,105,111]),([w74,w0,w1,w2,w136,w57],[10,13,19,11,38,8,81,36,61,104,0,88,76,96,111,147,149]),([w430,w0,w1,w2,w4,w57],[1,10,9,3,5,100,17,81,104,93,105]),([w74,w0,w1,w2,w69,w57],[1,8,9,3,17,100,0,88,104,79]),([w74,w0,w1,w67,w4,w57],[1,10,9,11,3,5,96,6,0,104,88,82]),([w223,w0,w1,w2,w150,w57],[1,10,18,11,12,22,13,100,3,81,109]),([w223,w0,w1,w2,w136,w57],[10,12,18,11,25,15,22,100,3,33,81,109]),([w29,w0,w132,w2,w4,w57],[3,7,10,11,1,8,13,12,26,19,17,88,126,0,82]),([w29,w0,w76,w2,w4,w57],[2,8,10,11,12,49,13,18,1,42,5,100,0,93,82]),([w431,w0,w1,w2,w4,w57],[2,8,10,49,7,13,38,11,5,22,100,88,82,81]),([w0,w1,w432,w2,w4,w57],[3,7,8,12,5,9,13,100,81,82]),([w0,w1,w52,w4,w433],[5,6,7,8,10,11,31,26,96,9,76]),([w0,w1,w52,w434,w57],[2,3,6,8,10,11,33,26,18,96,81,78]),([w435,w141,w0,w1,w2,w4,w57],[8,22,34,1,12,5,15,14,10,26,0,145,117,93,82]),([w304,w141,w0,w1,w2,w4,w57],[10,1,7,8,11,12,34,23,2,22,5,26,0,93,145]),([w131,w141,w0,w1,w2,w4,w57],[10,12,26,11,2,7,34,15,23,3,5,0,78,96,86,145]),([w353,w0,w1,w2,w4,w436,w57],[7,8,10,38,11,1,6,15,81,99,111,96]),([w151,w0,w1,w2,w4,w57],[2,3,8,13,18,23,88,104,82,0,76,96]),([w437,w0,w1,w2,w4,w57],[8,10,13,17,11,38,23,15,1,81,88,78,79,83]),([w438,w0,w1,w2,w4,w57],[8,10,13,18,5,38,11,9,23,81,82,78,79,80]),([w439,w0,w1,w2,w4,w57],[10,13,18,11,38,22,2,61,50,81,110,79,88]),([w429,w0,w1,w2,w136,w57],[10,13,5,19,11,1,3,23,38,2,6,36,81,88,0,78,147,149]),([w439,w0,w1,w2,w136,w57],[10,13,18,11,38,22,2,61,50,81,110,88,109]),([w0,w1,w440,w2,w4,w57],[5,6,8,7,14,19,9,96,81,78]),([w441,w0,w1,w2,w4,w57],[5,6,8,31,13,2,39,96,81,78]),([w0,w1,w442,w2,w4,w57],[5,6,10,15,49,18,11,9,38,8,1,81,96,78,88]),([w175,w0,w1,w2,w4,w57],[5,6,7,8,10,13,2,11,1,14,3,16,83,0,96,81,78,82,88])]
noncomputable def s10_G6x1:=[([w53,w74,w1,w2,w4,w57],[7,10,8,5,9,3,12,15,19,11,23,1,20,81,82,79,83]),([w45,w74,w1,w2,w216,w57],[7,8,10,1,6,15,13,5,36,11,14,23,9,3,17,81,86,96,82]),([w45,w112,w1,w2,w4,w57],[6,5,7,8,10,1,15,13,14,11,9,20,81,0,96,86,100]),([w45,w1,w82,w2,w4,w57],[7,8,10,1,3,20,5,15,11,23,44,0,81,82,77,83,92]),([w131,w45,w74,w1,w2,w4,w57],[10,1,3,15,7,13,14,11,19,26,5,6,9,0,86,96,97]),([w45,w74,w1,w2,w4,w57],[8,18,10,1,3,5,15,13,11,14,23,81,0,100,82]),([w10,w45,w1,w132,w2,w4,w57],[7,10,8,17,34,11,13,22,19,20,82,81]),([w53,w1,w82,w2,w4,w57],[7,10,8,3,20,12,31,5,15,11,23,16,81,82,83]),([w255,w0,w35,w2,w4,w115,w57],[10,11,3,6,7,12,20,13,31,22,8,9,26,32,0,81,76,96]),([w0,w1,w82,w2,w4,w57],[3,8,10,12,31,18,5,11,23,2,16,81,82,101,103]),([w383,w0,w1,w2,w4,w57],[3,5,7,10,12,11,15,31,17,22,1,81,0,103,82,101]),([w36,w141,w1,w2,w4,w57],[3,5,8,10,18,6,11,1,15,13,20,24,12,50,81,88,121,93]),([w36,w112,w1,w2,w4,w57],[3,5,8,18,10,6,1,11,13,20,2,9,24,81,0,96,123,126]),([w0,w1,w93,w132,w2,w4,w57],[3,7,8,10,11,13,6,43,126,88,87]),([w443,w36,w0,w1,w2,w4,w57],[10,18,6,1,3,11,20,13,7,26,24,125,128,96,93,121,83,103]),([w131,w53,w74,w1,w2,w4,w57],[10,12,31,3,7,14,15,11,19,1,5,20,6,0,133,82,96]),([w53,w112,w1,w2,w4,w57],[6,7,10,8,5,31,14,15,11,9,12,13,0,81,96,133,100,102,123]),([w170,w74,w1,w2,w4,w57],[8,10,12,3,20,11,13,25,36,17,81,88,93,76]),([w422,w0,w1,w148,w4,w57],[8,10,12,11,13,36,81,9,6,25,88,0,93]),([w0,w9,w55,w2,w4,w57],[3,7,8,20,1,12,9,31,6,13,93,81,102]),([w0,w1,w55,w7,w2,w4,w57],[8,19,22,5,9,11,34,31,25,1,6,2,0,96,78,102]),([w165,w0,w1,w148,w4,w57],[3,5,7,10,14,9,11,8,23,0,81,143,93,96,104,82]),([w444,w0,w1,w148,w4,w57],[1,3,5,10,9,11,12,23,8,17,96,81,100]),([w29,w77,w0,w1,w4,w57],[3,2,8,10,11,1,12,100,88,81,78,82]),([w166,w74,w0,w2,w4,w57],[1,10,9,11,3,5,23,96,8,17,81,0,100]),([w0,w1,w2,w4,w445,w57],[5,8,10,19,13,11,15,23,100,93,0,82,81]),([w74,w1,w25,w2,w4,w57],[1,8,11,9,10,20,25,81,17,2,88,93,79]),([w74,w0,w1,w177,w4,w57],[7,8,10,13,38,11,19,9,36,81,104,0,96,111]),([w0,w1,w446,w2,w4,w57],[2,7,8,10,12,49,11,96,6,15,81,78,82]),([w0,w1,w2,w4,w447,w57],[3,5,6,7,8,9,26,15,96,115,117]),([w29,w0,w1,w332,w2,w4,w191],[10,3,15,22,1,4,18,7,5,117,96,88]),([w0,w1,w52,w4,w249],[5,7,8,10,11,1,31,17,96,9,76]),([w0,w244,w1,w2,w4,w57],[7,8,14,3,5,100,88,82,76,96]),([w29,w0,w81,w1,w2,w4,w57],[7,11,14,6,12,8,5,33,64,0,100,88,82,117,86]),([w29,w0,w171,w1,w2,w4,w57],[7,10,8,1,6,11,12,2,22,9,55,93,81,118,117]),([w189,w0,w1,w2,w115,w57],[10,11,9,17,23,13,6,15,96,81,147]),([w448,w0,w171,w1,w2,w4,w57],[10,1,7,8,11,12,34,15,4,22,55,5,0,93]),([w29,w0,w171,w1,w2,w193,w57],[10,1,7,34,11,12,15,17,4,5,0,93,133,117]),([w141,w0,w1,w7,w2,w4,w57],[8,12,26,22,2,5,34,14,3,10,145,78,82]),([w29,w0,w196,w1,w2,w4,w57],[8,10,15,1,11,12,5,88,0,100,81,82]),([w29,w0,w186,w1,w2,w4,w57],[8,10,15,1,34,32,61,5,93,96,117,132,147,86]),([w0,w1,w449,w2,w4,w57],[1,3,8,10,9,18,11,96,6,81,78])]
noncomputable def s10_G6x2:=[([w45,w74,w55,w2,w4,w57],[7,8,10,3,9,5,1,13,11,23,0,2,6,12,81,98]),([w29,w10,w45,w1,w2,w4,w57],[7,10,8,11,1,22,3,34,13,19,20,12,0,87,81]),([w45,w0,w303,w1,w2,w4,w57],[8,7,10,23,1,15,11,3,6,9,16,99,0,93,96,82,84]),([w450,w0,w1,w2,w4,w57],[3,7,10,17,38,11,13,20,23,8,32,81,100,88,101]),([w0,w1,w360,w2,w4,w57],[3,7,8,10,31,17,11,20,23,9,59,81,0,102,82,101,96,76]),([w0,w1,w35,w177,w4,w57],[6,7,8,10,11,38,3,9,20,13,81,0,101,76,96]),([w0,w303,w1,w35,w2,w4,w57],[8,7,10,3,31,11,32,20,1,6,16,2,96,93,82,101]),([w0,w1,w82,w451,w4,w57],[1,8,20,5,10,31,11,12,23,81,82,93,78]),([w222,w0,w35,w2,w4,w57],[5,7,10,11,12,3,31,17,13,20,22,1,16,81,0,103,88,83]),([w83,w141,w1,w2,w4,w57],[10,1,3,5,6,12,11,20,14,15,50,81,88,0,121]),([w83,w0,w1,w146,w4,w57],[8,1,5,6,11,12,17,14,31,81,88,0,93,78,96]),([w36,w0,w1,w2,w91,w57],[6,10,18,11,17,13,26,81,82,126,83,134]),([w36,w0,w1,w177,w4,w57],[6,8,10,11,18,3,13,17,20,1,2,12,40,81,0,125,96]),([w36,w0,w303,w1,w2,w4,w57],[8,10,18,3,1,20,27,11,6,24,2,96,93,125,82,103]),([w0,w1,w41,w4,w276],[3,7,8,10,12,15,31,11,82,76,83,132]),([w131,w53,w0,w1,w2,w91,w57],[10,31,2,11,6,23,24,13,20,134,0,96,83,82,133,88]),([w172,w0,w126,w1,w2,w4,w57],[1,15,8,10,12,31,14,93,88,133,82,78,96]),([w288,w53,w0,w1,w2,w4,w57],[10,7,6,12,15,31,11,1,24,19,23,0,83,132,96,82,93,100]),([w53,w0,w303,w1,w2,w4,w57],[8,10,7,23,31,14,32,15,1,6,11,24,0,96,93,122,82,103,132]),([w0,w1,w452,w2,w4,w57],[2,7,8,38,3,5,100,14,82,81]),([w0,w1,w453,w2,w4,w57],[1,2,7,8,5,12,21,17,100,6,88,82,76]),([w0,w1,w55,w148,w4,w57],[3,5,6,7,10,8,9,11,25,0,81,142,93,104,96,82]),([w141,w74,w1,w2,w4,w57],[8,10,12,2,11,13,14,36,81,6,88,0,93,105]),([w83,w0,w1,w148,w4,w57],[8,6,10,12,11,13,9,14,17,81,0,88,93,96]),([w189,w74,w1,w2,w4,w57],[1,3,10,9,5,15,11,12,23,96,17,81]),([w172,w0,w1,w132,w2,w4,w57],[3,17,34,13,26,25,8,19,11,2,82,78,96]),([w156,w0,w1,w7,w2,w4,w57],[3,8,22,5,13,34,26,19,82,78,81,86,96]),([w131,w156,w0,w1,w2,w4,w57],[3,10,13,34,26,11,1,83,0,78,96,82,86,81]),([w0,w168,w1,w2,w4,w57],[3,8,7,26,12,17,15,23,5,88,122,0,82,76]),([w0,w454,w1,w2,w4,w57],[10,15,31,12,5,20,11,23,6,81,88,78,80,82]),([w131,w0,w1,w25,w2,w4,w57],[1,10,9,11,7,6,23,18,12,17,2,0,82,81,102]),([w170,w0,w1,w17,w4,w57],[8,10,12,26,17,11,23,20,18,81,0,144,93,122,82]),([w170,w0,w1,w2,w115,w57],[8,10,18,20,6,17,23,26,13,25,34,1,81,0,126,83,76]),([w0,w9,w1,w2,w143,w4,w57],[8,3,18,1,17,23,38,6,44,9,0,122,83,82,140]),([w0,w9,w1,w67,w4,w57],[10,20,1,5,11,12,2,96,6,0,88,122]),([w83,w112,w1,w2,w4,w57],[7,10,8,5,6,1,3,13,20,11,2,9,12,81,0,96,100,123,126])]
noncomputable def s10_G6x3:=[([w36,w45,w35,w2,w4,w57],[6,8,10,11,18,17,1,13,3,20,16,24,82,76,91,92]),([w36,w0,w1,w2,w4,w57],[5,8,10,6,11,18,1,3,13,20,17,9,81,76,78,88,83,79]),([w36,w45,w1,w7,w2,w4,w57],[8,18,5,1,3,15,14,13,20,22,25,26,10,16,24,0,85]),([w131,w36,w45,w1,w2,w4,w57],[10,6,3,13,15,20,26,11,2,8,16,24,0,83,85,78]),([w36,w0,w1,w7,w2,w4,w57],[8,1,3,18,5,20,13,22,26,10,2,82,78,96,81,88]),([w131,w36,w0,w1,w2,w4,w57],[10,1,3,11,20,13,6,18,26,5,8,24,2,9,30,0,96,78,82,88]),([w131,w53,w45,w0,w2,w4,w57],[10,6,1,15,12,31,11,13,2,26,8,16,24,23,0,83,82,78]),([w131,w53,w0,w1,w2,w4,w57],[10,6,15,12,31,11,2,1,3,8,24,23,0,96,78,83,82,88]),([w170,w0,w1,w2,w4,w57],[1,8,10,17,11,23,20,13,9,81,0,88,78,76,80,86]),([w10,w129,w45,w1,w2,w4,w57],[7,10,1,13,11,22,3,19,12,0,81,86]),([w319,w45,w0,w1,w2,w4,w57],[8,7,10,23,1,15,14,13,6,9,11,16,19,0,84,76,96,77,93,100]),([w66,w0,w1,w2,w4,w57],[6,7,10,8,11,17,2,3,16,24,81,0,82,101,103,102,88]),([w66,w45,w0,w2,w4,w57],[5,7,10,6,8,11,1,13,0,24,81,82]),([w66,w0,w2,w4,w57],[1,6,8,10,11,16,43,13,18,17,0,82,81]),([w131,w45,w0,w35,w2,w4,w57],[10,6,7,23,11,9,38,18,3,5,8,2,30,0,82,81]),([w66,w1,w35,w2,w4,w57],[5,7,10,6,8,11,3,16,20,15,24,0,81,82]),([w66,w1,w2,w4,w57],[3,5,8,18,10,16,43,11,15,6,0,17,76,83,82,81]),([w45,w1,w35,w7,w2,w4,w57],[8,22,5,34,25,1,10,0,91,82,77,81]),([w131,w45,w1,w35,w2,w4,w57],[10,6,23,3,16,20,11,1,8,9,0,91,83,82,81]),([w45,w74,w1,w148,w4,w57],[7,8,10,1,3,5,13,14,11,19,23,2,81,0,97,96,82]),([w10,w1,w130,w2,w4,w57],[1,13,7,10,11,8,3,17,34,20,19,22,36,0,82,87,86]),([w172,w10,w45,w1,w2,w4,w57],[1,13,3,17,34,15,14,19,49,5,8,11,20,82]),([w29,w0,w99,w1,w2,w4,w57],[7,10,15,8,11,1,6,22,3,16,9,0,76,86]),([w98,w29,w45,w1,w2,w4,w57],[7,10,8,11,22,3,20,1,6,12,55,0,81,92]),([w45,w1,w2,w143,w4,w57],[5,8,1,2,3,13,19,83,82,0,84,96,77]),([w45,w455,w0,w1,w2,w4,w57],[6,7,10,23,1,2,11,9,16,30,20,84,96,81,77]),([w45,w0,w1,w68,w2,w4,w57],[6,7,10,23,2,26,11,3,9,30,0,84,96,82,81]),([w45,w0,w1,w67,w4,w57],[6,7,8,10,23,1,2,11,26,0,3,9,16,84,88,96]),([w131,w36,w0,w35,w2,w4,w57],[10,11,6,18,1,3,12,20,31,13,8,16,17,24,30,0,82,81,78]),([w131,w53,w1,w35,w2,w4,w57],[10,6,3,12,20,31,15,11,2,8,16,24,23,0,83,82,78]),([w29,w171,w1,w35,w2,w4,w57],[7,10,8,3,11,2,6,38,20,22,1,16,32,59,9,88,81]),([w0,w1,w35,w2,w136,w57],[6,10,22,11,38,18,3,13,61,81,0,101,76,96,88]),([w0,w1,w68,w35,w2,w4,w57],[6,7,10,23,3,11,31,18,2,30,26,0,101,81,82]),([w0,w1,w35,w67,w4,w57],[6,7,8,10,23,11,12,3,20,31,0,1,2,16,33,101,88,96]),([w36,w0,w1,w133,w4,w57],[8,10,11,18,1,3,13,20,24,12,2,81,125,0,100,88]),([w36,w0,w1,w2,w4,w135],[6,8,11,18,3,1,24,12,81,15,0,125,129,88]),([w83,w0,w1,w2,w134,w57],[8,10,1,3,5,6,13,20,17,11,18,24,2,9,0,81,126,100,130]),([w83,w0,w55,w2,w4,w57],[8,11,1,5,6,12,9,31,56,81,0,88,93,121]),([w0,w1,w2,w4,w134,w57,w280],[1,3,10,13,20,4,17,18,24,0,129,81,125,128]),([w172,w0,w1,w93,w2,w4,w57],[1,3,13,20,8,10,25,5,12,88,93,126,78,96]),([w36,w66,w0,w2,w4,w57],[6,8,10,11,18,17,1,13,0,81,82,76]),([w131,w36,w53,w0,w2,w4,w57],[10,6,18,11,1,9,24,38,13,43,26,3,8,17,2,30,0,82,81]),([w36,w66,w1,w2,w4,w57],[5,8,18,10,11,17,24,3,20,6,64,43,1,0,81,82,83]),([w36,w53,w1,w7,w2,w4,w57],[8,5,18,3,24,15,20,14,22,25,1,10,43,0,82,76]),([w131,w36,w53,w1,w2,w4,w57],[10,6,3,20,24,15,11,2,64,1,8,9,0,83,82]),([w36,w165,w0,w2,w4,w57],[8,10,23,11,1,17,3,13,18,43,31,19,12,81,138,93,76]),([w36,w0,w206,w2,w4,w57],[8,10,23,11,1,17,18,25,40,13,38,2,9,81,99]),([w36,w29,w171,w1,w2,w4,w57],[8,10,6,11,1,3,18,20,2,22,24,12,55,43,0,88,81]),([w36,w0,w1,w2,w136,w57],[10,17,18,11,1,22,3,13,2,12,40,81,0,125,88]),([w36,w456,w0,w1,w2,w4,w57],[6,7,10,11,17,18,26,3,20,24,2,9,125]),([w36,w0,w1,w68,w2,w4,w57],[6,7,10,23,11,20,26,30,0,125,96,81,82,84,101]),([w36,w0,w1,w67,w4,w57],[6,7,10,11,8,1,3,23,20,26,18,0,24,125,96,88,84,101]),([w0,w126,w1,w41,w57],[3,6,7,8,10,12,15,31,11,82,83,0,76,88]),([w0,w70,w1,w41,w4],[1,5,6,7,8,10,12,11,96,76]),([w74,w1,w128,w2,w4,w57],[7,8,10,12,31,3,5,20,11,19,25,23,81,0,82,79]),([w53,w74,w1,w148,w4,w57],[7,5,10,12,31,3,8,11,19,14,23,1,15,25,81,0,82,96]),([w98,w29,w53,w1,w2,w4,w57],[7,10,11,22,3,20,24,38,1,6,9,59,0,81,79]),([w53,w301,w0,w1,w2,w4,w57],[6,10,31,11,23,24,20,26,132,0,83,96,82]),([w53,w0,w1,w68,w2,w4,w57],[6,7,10,23,14,31,11,30,0,132,96,81,84,82,101]),([w53,w0,w1,w67,w4,w57],[6,7,10,8,23,12,14,11,31,0,24,33,132,96,88,84,101]),([w29,w0,w1,w201,w2,w4,w57],[2,3,8,18,6,1,34,5,100,88,82,78]),([w243,w0,w1,w201,w2,w4,w57],[2,3,8,18,6,1,34,5,100,88,82,78]),([w112,w1,w55,w2,w4,w57],[5,6,7,8,10,3,9,19,11,31,1,2,81,0,102,96,100,123]),([w165,w0,w1,w7,w2,w4,w57],[7,19,14,8,9,11,23,31,22,1,17,59,96,78,133,82]),([w131,w165,w0,w1,w2,w4,w57],[3,2,10,9,11,8,88,0,96,138,83,143]),([w74,w0,w1,w148,w115,w57],[7,8,10,9,13,11,1,17,34,96,81,82]),([w74,w0,w457,w2,w4,w57],[1,8,10,9,11,3,5,23,17,96,81,100]),([w458,w0,w1,w2,w4,w57],[1,8,10,9,5,23,96,6,81,93,100]),([w192,w1,w132,w2,w4,w57],[7,10,17,8,11,34,3,13,19,26,82,0,126,87,96,116]),([w29,w0,w1,w132,w2,w4,w57],[3,7,10,8,11,22,17,0,126,88,82,76]),([w29,w0,w1,w52,w4,w57,w191],[10,3,8,15,4,1,18,33,5,7,12,0,96,88,78]),([w29,w185,w0,w1,w2,w4,w57],[3,8,10,15,18,6,11,1,41,55,26,117,79,88,122,128]),([w210,w185,w0,w1,w2,w4,w57],[3,8,10,15,18,4,1,27,5,41,17,12,0,115,88,128]),([w29,w0,w1,w76,w2,w4,w57],[2,8,10,49,11,18,6,42,100,83,96,125]),([w0,w1,w459,w4,w57],[2,6,10,33,27,18,11,22,19,100,81,78]),([w170,w0,w1,w7,w2,w4,w57],[8,12,26,20,18,11,22,25,17,88,126,82,78]),([w131,w170,w0,w1,w2,w4,w57],[10,12,26,11,20,7,18,17,0,88,126,96,144]),([w0,w460,w1,w2,w4,w115,w57],[8,10,11,13,6,31,18,12,81,82,76]),([w29,w153,w0,w1,w2,w4,w57],[8,10,11,2,38,34,60,9,24,0,83,117,96,86,88,82]),([w461,w0,w1,w2,w4,w57],[5,8,14,17,34,96,125,82]),([w0,w1,w462,w2,w4,w57],[5,8,14,10,34,11,9,25,96,81]),([w463,w0,w1,w2,w4,w57],[5,6,7,8,31,13,2,96,81,78]),([w464,w0,w1,w2,w4,w57],[5,8,4,31,13,7,17,11,34,18,96,76]),([w465,w0,w1,w2,w4,w57],[3,6,8,18,1,20,13,17,82,125,83,96,88]),([w466,w0,w1,w2,w4,w57],[1,5,8,4,7,31,17,11,13,18,96,76]),([w380,w0,w1,w2,w4,w57],[5,10,13,18,11,3,22,17,1,20,81,0,128,96,76,78,82,88]),([w467,w0,w1,w2,w4,w57],[2,6,7,10,11,8,17,20,23,18,100,82]),([w0,w1,w468,w2,w4,w57],[2,6,10,18,11,12,20,96,30,81]),([w469,w0,w1,w2,w4,w57],[6,7,8,9,10,26,11,96,81,78]),([w470,w0,w1,w2,w4,w57],[6,7,9,10,11,13,17,18,23,96,76]),([w341,w0,w1,w2,w4,w57],[3,8,10,6,18,11,1,17,20,13,82,0,83,79,78,88])]
noncomputable def s10_G6x4:=[([w36,w129,w0,w1,w2,w4,w57],[10,18,11,22,1,13,3,6,12,81,86,76,82,88]),([w45,w85,w0,w1,w2,w4,w57],[7,8,17,1,14,16,19,9,99,0,84,88,77]),([w129,w0,w1,w2,w4,w57],[1,2,3,8,10,11,12,88,86,81,78,80,76]),([w129,w45,w74,w1,w2,w4,w57],[7,10,1,13,15,11,3,22,14,19,6,12,0,86,81]),([w129,w141,w0,w1,w2,w4,w57],[1,8,10,11,22,12,5,86,88]),([w129,w0,w1,w2,w193,w57],[1,10,5,15,11,13,6,7,12,18,8,88,83,78,79,81]),([w172,w45,w74,w1,w2,w4,w57],[1,3,5,15,13,14,19,8,6,9,11,23,0,97,96,86]),([w235,w45,w0,w1,w2,w4,w57],[6,7,10,8,17,2,13,11,46,3,0,82,83,84]),([w10,w45,w1,w7,w2,w4,w57],[7,1,8,2,19,13,22,34,26,5,10,20,82,77,96]),([w471,w45,w0,w1,w2,w4,w57],[7,10,6,1,11,13,14,22,9,16,19,51,81,96,111,86]),([w45,w0,w1,w80,w2,w4,w57],[7,8,17,13,14,1,2,3,9,16,0,84,88,95,77]),([w45,w472,w0,w1,w2,w4,w57],[5,6,8,1,14,39,16,25,31,84,112,96]),([w0,w1,w93,w35,w2,w4,w57],[8,10,11,17,12,3,18,1,16,33,56,81,82,87]),([w36,w0,w93,w35,w2,w4,w57],[8,10,11,17,18,31,16,24,81,82,88]),([w471,w0,w1,w35,w2,w4,w57],[10,22,11,18,12,31,3,6,1,2,16,81,82]),([w36,w0,w1,w473,w2,w4,w57],[8,11,18,3,1,13,17,2,24,9,81,126,125]),([w36,w324,w0,w1,w2,w4,w57],[7,8,6,1,3,13,20,24,9,125,99,88,121]),([w172,w83,w0,w1,w2,w4,w57],[1,3,5,12,6,8,20,25,2,9,11,17,88,78,96,126]),([w474,w0,w1,w297,w2,w4],[10,11,1,3,7,8,13,20,18,24,2,9,81,0,125,128,96]),([w36,w0,w46,w1,w4,w57],[6,8,11,18,17,13,81,0,82,125,76,99]),([w36,w24,w0,w1,w2,w4,w57],[8,18,3,6,13,20,1,2,24,9,125,96,88,121]),([w36,w0,w1,w80,w2,w4,w57],[8,18,3,13,20,1,17,24,9,125,88,99,121]),([w53,w74,w126,w1,w2,w4,w57],[7,10,8,12,31,11,3,19,1,15,0,82,133]),([w172,w53,w74,w1,w2,w4,w57],[5,12,31,3,14,15,19,8,1,11,23,20,0,82,96,133]),([w131,w53,w10,w1,w2,w4,w57],[10,3,12,31,14,11,15,19,1,7,17,43,23,0,133,82,96]),([w53,w0,w1,w80,w2,w4,w57],[7,4,8,17,12,14,9,2,3,24,1,33,0,132,100,88,82]),([w74,w0,w1,w201,w2,w4,w57],[8,18,1,3,5,0,100,82,81,96,88]),([w172,w0,w1,w55,w2,w4,w57],[5,25,6,31,8,1,11,2,0,106,96,142,102]),([w74,w0,w1,w132,w2,w4,w57],[7,8,10,13,11,20,0,82,81,79,93]),([w74,w0,w1,w76,w2,w4,w57],[8,13,3,5,23,0,82,81,100,83,93]),([w0,w1,w188,w2,w4,w57,w475],[3,2,5,6,10,11,12,7,96,100,78]),([w223,w185,w0,w1,w2,w4,w57],[8,11,18,1,5,27,23,3,0,82,81,100,93]),([w83,w0,w1,w132,w2,w4,w57],[7,10,8,3,11,13,34,0,17,26,43,1,81,126,82]),([w29,w156,w0,w2,w4,w57],[3,7,10,8,11,1,13,12,26,19,9,88,86,76,82]),([w170,w10,w1,w2,w4,w57],[1,8,10,11,18,3,37,12,17,20,22,5,2,0,88,93,79,76]),([w10,w141,w1,w2,w4,w57],[8,10,12,11,22,13,6,3,50,2,5,20,0,88,93,82]),([w185,w0,w9,w1,w2,w4,w57],[3,8,10,18,15,5,4,20,1,17,44,122,124,82,117]),([w284,w185,w0,w1,w2,w4,w57],[3,8,10,18,15,5,4,1,27,41,17,9,0,117,82,79]),([w185,w0,w168,w1,w2,w4,w57],[3,8,10,18,15,1,27,4,20,5,17,12,0,78,82,79,88]),([w0,w1,w2,w476,w4,w269,w57],[3,7,8,10,11,15,9,6,88,96,82,76]),([w0,w1,w2,w150,w4,w270,w57],[3,10,22,11,18,15,13,26,6,0,88,96,76]),([w431,w0,w1,w76,w2,w4,w57],[2,8,10,49,18,6,11,13,42,96,83,125]),([w477,w0,w1,w2,w4,w57],[7,10,49,13,11,38,8,2,6,22,100,81,82,76]),([w90,w0,w1,w4,w57],[3,5,7,8,10,12,13,11,17,100,0,83,94]),([w172,w141,w0,w1,w2,w4,w57],[1,5,12,34,15,14,8,3,11,0,145,78,96,86]),([w29,w0,w1,w177,w4,w57],[2,8,10,11,22,19,34,38,18,0,117,76,81,96]),([w478,w0,w1,w2,w4,w57],[1,7,10,15,11,3,8,9,23,100,88,115,76])]
noncomputable def s10_G6x5:=[([w36,w29,w0,w1,w2,w4,w57],[8,10,11,3,18,6,1,22,13,12,0,81,82,76,79,88]),([w29,w45,w74,w1,w2,w4,w57],[7,10,8,2,3,11,1,22,6,19,12,14,0,86,81,82]),([w204,w45,w0,w1,w2,w4,w57],[6,7,10,8,17,2,1,11,20,46,0,82,83,84,100]),([w185,w45,w0,w1,w2,w4,w57],[5,8,11,6,18,4,1,17,3,51,82,84,76]),([w163,w0,w1,w2,w4,w57],[6,7,10,15,26,12,11,8,14,22,34,3,0,86,76,96,84,81,83]),([w45,w0,w1,w180,w2,w4,w57],[5,6,8,14,1,39,3,16,31,84,0,112,82,96]),([w36,w29,w0,w35,w2,w4,w57],[10,11,18,22,6,12,81,82,76,102]),([w29,w141,w1,w35,w2,w4,w57],[7,10,8,11,6,38,22,1,16,32,0,81,92,82,88]),([w172,w0,w1,w82,w2,w4,w57],[1,3,5,12,20,31,23,82,78,93,96,81,102]),([w479,w0,w1,w35,w2,w4,w57],[10,22,11,18,12,31,3,6,1,2,16,81,82]),([w36,w29,w53,w0,w2,w4,w57],[10,18,11,22,6,1,12,3,13,0,81,82,76,126,133]),([w36,w77,w0,w1,w4,w57],[8,11,18,3,1,20,13,24,2,81,125,0,82,100,93]),([w36,w81,w1,w2,w4,w57],[6,8,18,3,13,20,64,14,17,2,0,125,82,76]),([w36,w15,w0,w1,w4,w57],[8,10,17,11,18,1,3,20,13,2,24,12,81,125,88,100]),([w36,w192,w1,w2,w4,w57],[6,8,10,11,13,18,3,17,20,26,2,0,82,126,96,116,76]),([w36,w171,w1,w2,w4,w57],[6,8,10,18,3,1,43,11,20,17,2,15,0,82,88,81]),([w36,w29,w0,w1,w2,w193,w57],[10,11,6,18,5,1,3,17,20,24,12,2,0,81,100,126,125,117]),([w36,w480,w0,w1,w2,w4,w57],[10,18,11,22,1,3,27,20,2,9,17,24,65,96,93]),([w36,w153,w1,w2,w4,w57],[6,8,18,3,13,20,17,2,24,15,82,0,125,76]),([w36,w186,w1,w2,w4,w57],[6,8,10,18,3,1,11,20,17,27,82,0,128,83,96,93]),([w36,w0,w1,w180,w2,w4,w57],[5,8,6,25,1,17,39,2,31,125,0,82,96,81]),([w0,w46,w1,w91,w57],[5,7,8,10,12,11,100,24,82,76]),([w0,w126,w1,w2,w276],[3,7,8,10,12,15,31,11,82,76,83,135]),([w53,w77,w0,w1,w4,w57],[7,8,12,2,31,82,1,3,24,33,132,81,0,100,93,105]),([w29,w53,w74,w1,w2,w4,w57],[7,10,8,14,3,11,12,19,22,15,20,6,33,0,133,81,86,82]),([w53,w0,w1,w180,w2,w4,w57],[5,8,6,14,31,2,39,3,0,132,96,112,84]),([w243,w0,w1,w2,w4,w57],[2,7,8,21,1,6,12,34,5,100,88,82,78,81]),([w14,w0,w1,w2,w4,w57],[1,2,7,10,21,11,8,6,12,22,100,81,82,76]),([w29,w12,w0,w9,w1,w2,w57],[8,22,2,20,1,6,17,10,0,100,88]),([w29,w0,w1,w55,w2,w4,w57],[3,8,10,22,6,11,9,2,0,81,88,100]),([w165,w77,w0,w1,w4,w57],[3,2,5,7,10,8,9,11,59,0,81,100,88,138,105,143,104]),([w29,w165,w0,w2,w4,w57],[3,2,7,11,1,8,9,12,31,22,13,93,133,76,81]),([w29,w77,w74,w0,w1,w57],[8,1,5,3,10,11,34,12,6,46,59,81,88,0,100,104]),([w153,w74,w1,w2,w4,w57],[8,13,18,38,2,9,0,82,15,104,96,81]),([w0,w1,w132,w7,w2,w4,w57],[8,19,13,34,22,25,26,10,2,82,78,96,88]),([w10,w0,w481,w1,w2,w4,w96],[3,17,34,22,60,39,18,65,5,0,100,96,111]),([w189,w10,w0,w1,w2,w4,w57],[9,10,11,18,22,13,5,88,100]),([w210,w0,w1,w2,w4,w57],[3,7,10,15,8,11,1,6,5,12,88,117,80,115,122,81]),([w29,w0,w1,w2,w476,w57],[3,6,7,15,8,5,1,12,88,117,82,96,76]),([w482,w0,w1,w2,w4,w57],[3,7,10,26,12,11,15,8,6,22,34,83,78,82,76,81]),([w0,w1,w359,w2,w4,w483,w57],[3,7,8,10,15,6,11,32,31,4,13,0,81,117]),([w484,w0,w1,w2,w4,w57],[3,7,15,8,6,31,1,117,88,81,82,115,80]),([w485,w0,w1,w2,w4,w57],[3,10,22,31,11,15,18,1,6,117,81,76,82]),([w29,w0,w1,w2,w150,w57],[3,10,22,6,15,1,17,12,93,117,88,81,96,76]),([w44,w0,w1,w4,w89],[3,7,8,17,10,11,12,13,5,100,0,83,94]),([w44,w0,w1,w4,w249],[5,7,8,9,10,11,13,17,100,26,59,76]),([w170,w15,w0,w1,w4,w57],[1,8,10,17,11,12,18,20,13,81,153,88,93,95]),([w170,w29,w0,w1,w2,w4,w57],[10,18,11,22,1,12,126,0,93,81]),([w29,w141,w0,w1,w2,w4,w57],[7,10,8,11,1,6,12,2,22,5,13,55,93,79,82]),([w29,w0,w1,w133,w4,w57],[2,8,10,11,22,1,12,20,100,88,0,81]),([w29,w0,w1,w2,w4,w135],[8,10,20,11,22,1,34,15,12,55,88,0,81,117,115]),([w435,w0,w171,w1,w2,w4,w57],[7,8,1,11,34,12,4,14,22,10,55,6,17,5,31,93,145]),([w304,w0,w171,w1,w2,w4,w57],[10,1,7,8,34,12,14,4,11,22,55,17,9,23,0,93,82]),([w131,w0,w171,w1,w2,w4,w57],[1,10,9,2,11,15,12,17,0,88,96,78,133,82]),([w98,w141,w1,w2,w4,w57],[8,10,11,1,22,34,50,12,20,5,13,0,88,93,82]),([w448,w141,w0,w1,w2,w4,w57],[10,11,1,7,8,12,34,5,15,22,13,23,0,93]),([w29,w141,w0,w1,w2,w193,w57],[10,11,1,7,34,12,15,5,17,29,93,81,86,117]),([w29,w486,w0,w1,w2,w4,w57],[8,10,11,22,1,12,15,88,100,81,82]),([w448,w0,w1,w2,w4,w194],[3,10,15,7,8,1,12,22,23,93,0,100,88,115]),([w29,w0,w1,w2,w193,w194],[2,10,1,22,34,3,12,29,8,93,0,117,96,88]),([w29,w0,w1,w2,w136,w57],[2,7,10,11,1,34,12,22,93,117,0,76,81,96]),([w29,w0,w1,w142,w4,w57],[2,3,8,10,11,1,12,23,100,0,88,117]),([w29,w0,w1,w2,w487,w57],[3,7,10,34,15,8,11,1,5,12,17,88,96,117,81]),([w488,w0,w1,w2,w4,w57],[2,3,8,1,6,38,100,5,88,117,82,81]),([w29,w0,w1,w2,w69,w57],[2,3,8,34,1,17,12,59,96,117,0,88,79,81]),([w29,w0,w1,w67,w4,w57],[2,3,10,8,11,1,12,23,100,0,88,117])]
noncomputable def s10_G6x6:=[([w0,w126,w1,w2,w4,w57],[3,7,8,9,10,15,93,82,76]),([w83,w129,w45,w1,w2,w4,w57],[7,10,1,13,11,22,3,15,14,19,6,12,20,0,81,86,87]),([w29,w45,w0,w35,w2,w4,w57],[7,10,8,11,6,22,12,2,3,9,33,81,0,82]),([w98,w45,w1,w2,w4,w57],[7,10,8,6,17,11,1,3,20,15,13,0,82,87,81,83,92]),([w45,w0,w1,w201,w2,w4,w57],[5,6,8,11,18,2,1,19,45,82,84,76]),([w45,w0,w1,w132,w2,w4,w57],[6,7,8,10,11,13,3,0,82,81]),([w45,w1,w132,w2,w4,w57],[7,8,10,17,34,11,3,13,20,2,26,15,82,0,87,81]),([w192,w45,w1,w2,w4,w57],[6,8,10,13,15,17,11,26,14,3,87,82,86,100,81,116]),([w0,w99,w1,w2,w4,w57],[1,6,7,8,10,15,9,11,14,34,0,76,82,81,83,84,86]),([w29,w0,w1,w35,w2,w4,w57],[7,11,8,3,6,38,1,2,16,32,81,82,101,102,103]),([w29,w0,w1,w35,w2,w193,w57],[10,11,6,5,3,38,32,17,20,1,16,2,81,100,101,102,117]),([w480,w0,w1,w35,w2,w4,w57],[10,22,11,18,31,3,32,6,1,2,16,60,81,82]),([w0,w1,w132,w2,w4,w57],[3,6,7,8,10,11,13,17,20,82,0,93,87,78,102]),([w0,w1,w180,w35,w2,w4,w57],[5,6,8,25,31,39,2,16,1,101,81,96,82]),([w36,w29,w0,w1,w2,w134,w57],[7,10,3,8,11,1,17,18,4,24,22,0,126,81,86,102,88]),([w36,w204,w0,w1,w2,w4,w57],[8,11,17,18,4,1,0,81,82,126,86]),([w36,w0,w1,w132,w2,w4,w57],[8,10,17,11,18,6,3,13,20,82,87]),([w36,w0,w1,w93,w2,w115,w57],[8,10,11,18,3,13,17,6,1,26,43,56,81,126,87]),([w0,w1,w93,w2,w115,w57],[3,7,8,10,11,13,63,6,20,17,34,0,126,81,88,83,87,127]),([w36,w185,w0,w1,w2,w4,w57],[6,10,17,11,3,1,4,24,81,125,128,84,101]),([w36,w0,w1,w76,w2,w4,w57],[6,10,17,3,20,125,128,83,82]),([w36,w0,w126,w1,w2,w4,w57],[8,10,11,18,1,0,81,82,133,88,76,126]),([w36,w29,w141,w1,w2,w4,w57],[8,10,11,3,18,2,1,6,22,24,12,13,0,81,88,82]),([w74,w0,w46,w1,w4,w57],[7,8,11,12,5,9,13,100,81,82]),([w0,w1,w2,w4,w91,w276],[7,10,12,11,31,3,82,24,136,76,0,83,134]),([w0,w126,w1,w2,w193,w57],[1,10,15,17,11,7,12,18,8,88,83,0,78,79,82,76,81]),([w0,w1,w2,w4,w115,w276],[3,7,8,10,11,2,31,6,13,34,12,136,0,76,82,78,81,83]),([w53,w1,w132,w2,w4,w57],[6,7,10,8,17,3,11,20,43,14,15,13,0,82,87,81]),([w0,w489,w1,w2,w4,w57],[2,7,11,21,8,34,22,4,100,82,76]),([w29,w12,w74,w0,w1,w2,w57],[8,22,1,12,6,59,0,100,88,82,81,96]),([w29,w0,w55,w2,w4,w57],[8,10,12,11,22,9,88,0,102,93,81]),([w98,w0,w1,w55,w2,w4,w57],[7,10,8,3,6,11,9,22,1,31,0,81,102,82]),([w185,w74,w0,w1,w2,w4,w57],[8,1,3,5,15,26,0,82,104,81,96,88]),([w131,w0,w1,w132,w2,w4,w57],[3,10,13,11,20,26,17,43,2,0,88,96,126,78,82]),([w172,w156,w0,w1,w2,w4,w57],[3,5,13,34,26,19,17,83,82,78,96,81]),([w255,w10,w0,w1,w52,w4,w57],[3,17,10,11,33,19,34,8,5,0,96,78,88,87,100]),([w10,w0,w1,w177,w4,w57],[8,10,13,11,38,22,34,19,18,37,0,111,81,96,87]),([w189,w10,w1,w2,w4,w57],[9,10,18,11,3,22,13,5,100,0,88,87,83]),([w222,w10,w0,w1,w2,w4,w57],[10,22,13,11,3,5,8,88,0,100,87]),([w490,w0,w1,w2,w4,w57],[2,7,10,49,8,11,12,6,1,22,96,81,82,100]),([w0,w277,w1,w2,w4,w57],[10,12,22,2,11,18,1,96,88,76,81,82]),([w185,w491,w0,w1,w2,w4],[5,1,7,8,18,51,17,26,81,78,82,96]),([w0,w492,w1,w4,w57],[2,5,6,11,12,27,49,100,78,81,96]),([w83,w0,w171,w1,w2,w4,w57],[8,10,7,1,34,12,11,4,2,20,9,17,0,81,82]),([w141,w0,w171,w1,w2,w4,w57],[1,7,8,10,34,12,11,4,81,93]),([w98,w141,w0,w1,w2,w4,w57],[8,10,11,1,22,34,12,2,55,5,13,50,0,88,82]),([w29,w0,w493,w1,w2,w4,w57],[7,8,14,1,34,12,22,6,5,100,93,118,82,81]),([w29,w494,w0,w1,w2,w4,w57],[7,10,8,14,1,12,22,93,100,81,118,82]),([w29,w0,w331,w1,w2,w4,w57],[8,10,11,1,2,12,34,55,23,9,0,88,117,81,82]),([w29,w495,w0,w1,w2,w4,w57],[8,10,11,22,1,34,12,2,13,88,81,82]),([w29,w0,w1,w2,w143,w4,w57],[8,3,1,6,38,18,5,0,100,93,117,82,118]),([w0,w1,w2,w487,w4,w496,w57],[7,8,10,13,38,11,5,17,1,15,6,88,78,81]),([w0,w1,w2,w136,w4,w259,w57],[10,13,18,11,38,22,2,61,88,96,78,81,76]),([w0,w497,w1,w2,w4,w57],[8,10,15,18,3,11,100,88,82,76,115]),([w198,w0,w1,w2,w4,w57],[3,8,7,34,17,13,20,82,0,125,88,79,76]),([w498,w0,w1,w2,w4,w57],[5,8,14,6,17,96,125,82]),([w228,w0,w1,w2,w4,w57],[10,15,8,6,19,18,1,17,4,27,11,82,0,128,96,88]),([w0,w1,w2,w4,w173,w346,w57],[5,6,7,8,10,3,11,13,9,0,83,128,96,115]),([w0,w1,w199,w2,w4,w57],[6,8,10,20,18,11,13,17,23,82,0,93,125,79,76])]
noncomputable def s10_G6x7:=[([w45,w0,w1,w93,w2,w4,w57],[8,10,18,17,1,11,13,3,12,16,0,81,82,88,87]),([w36,w10,w45,w1,w2,w4,w57],[8,10,18,6,17,11,13,22,5,19,20,82,86]),([w36,w45,w1,w93,w2,w4,w57],[8,18,10,11,1,3,13,20,15,16,17,24,81,88]),([w45,w1,w93,w2,w4,w57],[8,18,10,1,3,13,20,11,15,17,24,0,87,81,83,85]),([w172,w36,w45,w1,w2,w4,w57],[5,6,10,15,1,3,13,14,25,17,16,20,18,24,83,75]),([w36,w0,w1,w93,w2,w4,w57],[8,10,11,18,1,3,13,20,17,24,12,81,79,87]),([w0,w1,w93,w2,w4,w57],[3,8,10,13,11,20,12,17,88,0,81,93,82,87]),([w172,w36,w0,w1,w2,w4,w57],[5,1,3,13,17,8,20,6,11,2,82,78,96,81]),([w172,w422,w0,w1,w2,w4,w57],[1,2,13,3,17,23,8,14,6,9,11,20,88,78,96]),([w10,w45,w1,w2,w4,w57],[7,10,8,1,13,6,11,3,15,17,14,20,82,87,100,81]),([w129,w45,w0,w35,w2,w4,w57],[7,10,8,11,6,22,12,3,15,9,33,81,0,82]),([w129,w0,w1,w35,w2,w4,w57],[7,10,8,11,6,12,3,22,1,9,20,33,81,76,79,88]),([w172,w45,w1,w35,w2,w4,w57],[5,6,16,25,17,1,91,0,82,83,77,81]),([w45,w0,w23,w1,w2,w4,w57],[7,8,1,2,13,19,82,84,96,88,97]),([w10,w45,w74,w1,w2,w4,w57],[7,10,8,1,13,19,11,22,0,79,82,87]),([w235,w0,w1,w2,w4,w57],[1,2,3,6,8,10,13,18,4,17,82,0,86,100,84]),([w45,w0,w1,w130,w2,w4,w57],[6,7,8,10,11,13,20,82,0,81]),([w0,w1,w130,w2,w4,w57],[1,6,7,8,10,20,11,13,17,36,0,82,93,87,84,86]),([w45,w1,w130,w2,w4,w57],[7,8,10,17,34,1,13,2,11,20,25,15,0,87,82,81]),([w131,w10,w45,w1,w2,w4,w57],[10,1,3,13,11,2,15,19,26,7,17,20,9,23,0,86,96,82]),([w172,w45,w491,w0,w1,w2,w4],[6,5,1,7,8,14,9,11,16,22,19,18,84,96,77,112]),([w83,w29,w45,w1,w2,w4,w57],[7,10,8,6,11,1,3,15,22,14,12,13,19,0,81,87,86]),([w311,w45,w0,w1,w2,w4,w57],[8,7,6,1,14,13,3,16,9,0,84,96,82,93,81]),([w24,w0,w1,w35,w2,w4,w57],[7,8,11,6,3,12,9,1,33,81,82,101,76]),([w0,w1,w80,w35,w2,w4,w57],[7,8,4,17,3,12,20,9,1,2,16,33,101,88,82,95,81]),([w311,w0,w1,w35,w2,w4,w57],[8,7,6,3,31,20,38,16,1,101,96,82,93,83]),([w36,w53,w0,w93,w2,w4,w57],[8,10,11,1,13,18,17,3,9,0,81,82,87]),([w36,w53,w1,w93,w2,w4,w57],[8,10,18,3,11,20,24,43,1,17,12,2,62,0,81]),([w53,w0,w1,w93,w2,w4,w57],[7,10,8,17,11,12,1,3,24,33,56,0,81,88,82,126,93,87]),([w53,w1,w93,w2,w4,w57],[7,10,8,3,20,43,38,11,17,2,15,24,1,0,87,81,82]),([w170,w0,w1,w93,w2,w4,w57],[1,7,10,11,8,12,18,5,126,88]),([w36,w0,w1,w292,w2,w4,w57],[8,10,11,18,1,3,13,20,2,9,17,24,96,93]),([w172,w36,w53,w1,w2,w4,w57],[5,8,3,17,24,15,14,20,64,6,25,1,11,0,82,76]),([w36,w0,w23,w1,w2,w4,w57],[7,8,1,20,13,3,2,82,125,96,88]),([w36,w0,w1,w130,w2,w4,w57],[6,7,10,8,11,17,13,20,18,36,82,87]),([w36,w235,w0,w1,w2,w4,w57],[8,10,17,18,1,11,13,2,81,82,125]),([w36,w471,w0,w1,w2,w4,w57],[10,22,11,18,1,13,20,49,2,9,17,24,96,93]),([w172,w36,w491,w0,w1,w2,w4],[6,1,17,20,8,49,2,9,11,24,18,125,0,96,121]),([w311,w36,w0,w1,w2,w4,w57],[8,7,6,1,3,13,20,24,9,125,96,93,121,83]),([w36,w499,w0,w1,w2,w4,w57],[6,11,10,17,1,3,25,24,14,31,125,96,81]),([w0,w46,w126,w1,w57],[7,8,10,12,14,19,31,11,82,76,135,83]),([w53,w74,w46,w1,w4,w57],[7,8,5,10,12,31,14,21,11,23,13,3,20,81,82,100,132]),([w0,w126,w1,w2,w91,w57],[7,8,10,12,15,11,31,24,3,82,76,133,83,134,135]),([w0,w126,w1,w2,w115,w57],[3,7,8,10,11,31,15,6,9,34,1,0,133,76,83,82,135,81]),([w53,w77,w74,w1,w4,w57],[7,8,5,10,31,38,3,11,15,23,2,1,20,81,0,100,82]),([w53,w471,w0,w1,w2,w4,w57],[10,22,6,11,12,31,14,18,1,24,19,81,96,93,111,82]),([w83,w29,w53,w1,w2,w4,w57],[7,10,6,11,3,24,22,20,14,15,38,1,43,0,81,87]),([w311,w53,w0,w1,w2,w4,w57],[8,7,6,31,14,38,1,3,24,132,0,96,82,93,81]),([w0,w9,w1,w201,w2,w4,w57],[2,7,8,25,5,1,17,18,6,100,88,82]),([w0,w1,w453,w201,w2,w4,w57],[2,7,8,25,1,5,17,18,6,100,88,82]),([w10,w0,w1,w55,w2,w4,w57],[7,10,8,9,11,3,22,31,0,102,93,81,82,100]),([w83,w77,w0,w1,w4,w57],[8,10,12,11,13,36,9,81,2,88,0,93,78,100]),([w165,w10,w0,w1,w2,w4,w57],[7,10,9,11,3,8,22,5,31,133,0,93,111,87,82]),([w172,w165,w0,w1,w2,w4,w57],[3,23,14,9,10,8,17,31,1,7,19,59,96,78,83,82,112]),([w74,w81,w1,w2,w4,w57],[7,9,8,3,5,12,14,13,100,0,82,81]),([w74,w171,w1,w2,w4,w57],[1,8,10,9,3,4,2,12,20,88,0,82,93,81,133]),([w74,w186,w1,w2,w4,w57],[1,8,10,9,3,5,15,23,6,61,96,0,93,81,100]),([w156,w0,w1,w132,w2,w4,w57],[3,7,8,10,34,11,13,37,87,0,82]),([w0,w9,w1,w132,w2,w4,w57],[3,7,8,10,11,34,0,126,88,87,82,102]),([w0,w9,w132,w2,w4,w57],[3,7,8,10,11,1,13,12,26,19,34,9,88,126,0,82,87]),([w170,w10,w0,w1,w2,w4,w57],[1,10,11,22,18,12,13,17,5,20,37,88,86]),([w10,w141,w0,w1,w2,w4,w57],[8,10,12,11,13,22,6,2,5,50,88,126]),([w10,w0,w1,w2,w136,w57],[10,13,22,34,38,19,93,50,111,0,88,81,96,87]),([w10,w0,w1,w67,w4,w57],[9,10,8,11,13,3,100,23,0,88,111]),([w0,w9,w1,w52,w4,w57,w191],[5,8,15,1,10,18,4,17,33,6,7,0,96,82,100,76]),([w5,w185,w0,w1,w2,w4,w57],[3,10,15,5,4,26,17,19,6,55,124,96,122,128,82]),([w0,w9,w76,w2,w4,w57],[8,10,49,18,11,12,17,13,6,42,100,83,82,81]),([w0,w1,w500,w2,w4,w57],[8,7,10,13,38,11,5,17,6,83,100,82,76]),([w0,w1,w501,w2,w4,w57],[3,7,12,11,10,8,13,100,5,88,87,78,82]),([w0,w81,w9,w1,w2,w4,w57],[7,11,8,14,5,12,17,6,33,64,0,100,82,96,76,122]),([w502,w0,w1,w2,w4,w57],[8,12,14,11,3,10,13,100,88,81,78,96]),([w29,w0,w1,w25,w2,w4,w57],[7,10,8,11,1,6,12,22,81,82,76,102]),([w172,w170,w0,w1,w2,w4,w57],[1,17,12,23,25,8,11,44,2,153,144,96]),([w0,w171,w9,w1,w2,w4,w57],[8,7,10,2,1,12,4,11,6,9,56,0,81,82,93,79]),([w0,w186,w9,w1,w2,w4,w57],[8,10,15,1,17,12,5,11,6,23,0,96,81,82,100]),([w83,w171,w1,w2,w4,w57],[8,10,7,1,34,20,12,4,2,15,55,9,17,0,88,81,93,82]),([w189,w29,w0,w1,w2,w4,w57],[10,18,11,22,1,12,15,0,88,100,81]),([w222,w29,w0,w2,w4,w57],[10,15,18,11,1,22,12,13,100,88,0,76]),([w0,w1,w348,w2,w4,w57],[1,3,10,18,11,22,9,100,5,60,88,0,87,82,76]),([w503,w0,w1,w2,w4,w57],[2,3,7,13,38,8,6,111,88,96,81]),([w504,w0,w1,w2,w4,w57],[10,13,22,20,38,6,93,111,88,81,82,87]),([w505,w0,w1,w2,w136,w57],[10,13,22,38,6,19,50,93,88,0,111,87,81,109])]
noncomputable def s10_G6x8:=[([w10,w84,w45,w1,w4,w57],[7,8,1,13,6,17,10,11,14,21,22,20,87,0,84,81,82,100]),([w10,w84,w0,w1,w4,w57],[1,7,10,11,13,8,19,6,5,100,82,0,87,78]),([w131,w355,w45,w0,w1,w2,w4],[10,6,23,8,1,14,9,16,39,19,22,84,83,96]),([w44,w81,w1,w35,w4,w57],[5,7,6,8,3,14,11,12,20,9,17,10,13,0,82,101,76]),([w36,w241,w0,w2,w4,w57],[6,7,10,11,1,20,13,5,12,49,22,2,9,24,41,81,0,96,128]),([w255,w36,w0,w52,w4,w57],[3,10,11,18,20,22,33,1,26,8,27,31,81,139,125,96,76]),([w36,w44,w48,w0,w1,w4,w57],[6,8,17,18,3,11,24,27,14,81,82,125]),([w36,w44,w0,w1,w80,w4,w57],[8,18,3,17,11,20,27,4,9,10,24,1,2,0,121,125,100,81]),([w36,w44,w0,w1,w193,w4,w57],[10,11,20,27,17,13,5,8,9,24,1,2,0,125,100,81]),([w0,w1,w52,w4,w276],[3,7,8,10,11,14,31,33,82,78,76]),([w44,w53,w10,w1,w4,w57],[7,6,14,8,17,3,10,11,12,15,9,19,43,13,82,0,95,87,81]),([w74,w0,w506,w1,w4,w57],[7,8,9,10,3,12,11,13,17,100,81,0,105]),([w0,w102,w1,w4,w57],[3,14,5,7,9,10,12,11,8,17,0,13,100,81,104,105,143]),([w44,w204,w0,w1,w4,w57],[3,8,17,34,18,11,15,4,100,0,82,81]),([w10,w246,w156,w0,w1,w4,w57],[7,8,10,3,34,11,13,22,2,0,82,81,87]),([w230,w10,w0,w1,w4,w57],[8,9,10,22,17,26,3,34,5,96,0,93,87,82]),([w5,w29,w0,w1,w2,w57,w191],[10,3,8,15,4,6,55,5,59,7,1,18,34,0,96,124,147]),([w44,w192,w0,w1,w4,w57],[6,7,8,10,11,12,13,22,5,100,0,82,87]),([w112,w0,w1,w507,w4,w57],[5,6,8,9,13,10,11,96,81,100])]
noncomputable def s10_G6x9:=[([w36,w0,w1,w248,w4,w57],[6,8,10,11,1,17,18,13,81,82,83,84,88,89]),([w131,w45,w0,w1,w248,w4,w57],[10,6,23,26,3,8,16,31,84,0,83,96,82,81]),([w44,w10,w45,w1,w4,w57],[7,8,17,34,15,10,11,13,14,3,19,22,27,20,0,82,87,81,95]),([w36,w44,w10,w0,w1,w4,w57],[8,10,6,22,17,13,18,20,82,0,81,87]),([w36,w44,w0,w81,w1,w4,w57],[6,8,17,18,5,27,82,0,81,125,84]),([w36,w44,w0,w1,w4,w115,w57],[8,18,3,10,11,6,9,26,0,81,76,100]),([w36,w0,w1,w2,w232,w4,w57],[5,8,4,6,18,11,1,20,17,24,38,125,83,82]),([w0,w1,w2,w232,w4,w57],[3,5,6,8,13,20,38,125,131,128,83,93,96,82]),([w44,w0,w70,w1,w4],[5,7,8,6,10,11,12,27,100,1,76]),([w44,w10,w0,w1,w4,w57],[8,22,10,13,6,3,17,5,82,111,0,95,87]),([w29,w74,w0,w1,w2,w57,w191],[10,1,5,12,8,4,6,11,34,59,82,96,81,104]),([w44,w73,w0,w1,w4,w57],[7,8,3,14,17,34,5,10,100,82,76,75,111]),([w10,w0,w1,w2,w193,w4,w96],[10,11,13,38,7,8,19,34,18,22,0,96,104,83]),([w44,w502,w0,w1,w4,w57],[7,14,3,8,6,10,11,12,13,22,100,81,88,96,118]),([w83,w44,w29,w0,w1,w4,w57],[7,10,3,8,11,6,12,22,14,1,13,0,81,100,117,118,82]),([w44,w0,w171,w1,w4,w57],[6,7,8,10,12,14,11,17,9,15,3,43,46,82,0,100,76,77,117]),([w44,w0,w186,w1,w4,w57],[5,8,6,10,27,15,4,18,100,82,0,78,76]),([w44,w0,w1,w4,w173,w57],[3,5,8,7,6,10,11,13,100,83,0,96,81,82]),([w112,w1,w507,w4,w57],[5,6,8,9,13,3,10,14,11,96,0,81,100]),([w29,w231,w0,w1,w2,w4,w57],[10,22,11,18,38,34,1,19,13,0,81,117,96,88])]
noncomputable def s10_G6x10:=[([w45,w74,w1,w248,w4,w57],[7,8,10,1,5,15,3,13,11,23,19,81,0,97,96,82,83]),([w44,w29,w45,w0,w4,w57],[7,8,6,10,11,14,27,12,15,22,0,3,9,33,76,82,84,81,83,100,77]),([w36,w44,w0,w1,w4,w134,w57],[7,8,10,3,11,13,20,17,18,4,1,24,9,0,81,99]),([w36,w44,w0,w1,w4,w345,w57],[7,8,4,6,17,13,20,18,2,3,5,36,0,82,76]),([w36,w44,w29,w0,w1,w4,w57],[8,10,11,3,18,6,22,27,1,12,0,81,76,100,82]),([w44,w0,w126,w1,w4,w57],[3,14,7,8,10,11,12,9,0,76,135,82,81,83]),([w223,w29,w0,w1,w2,w57,w191],[11,1,12,5,4,8,18,23,17,100,82,81,93]),([w44,w0,w1,w132,w4,w57],[3,7,8,17,34,10,11,13,20,27,0,43,82,81,100,87,78,121]),([w10,w231,w0,w1,w2,w4,w57],[10,13,11,22,38,18,34,61,81,109,111]),([w29,w0,w9,w1,w2,w57,w191],[10,3,8,1,5,12,6,4,15,0,122,81,96,117]),([w44,w0,w1,w76,w4,w57],[2,6,8,5,10,11,49,13,42,100,82,81]),([w508,w0,w52,w4,w57],[6,5,7,49,15,8,10,11,1,82,100,76,78]),([w44,w29,w0,w1,w4,w57],[3,7,8,2,4,6,12,22,11,1,100,0,81,79,76,82]),([w44,w29,w0,w1,w80,w57],[3,8,22,14,6,17,11,12,4,0,10,100,81,88]),([w44,w29,w0,w1,w193,w57],[3,6,10,11,5,12,15,17,8,1,100,117,0,83,76,81]),([w44,w0,w1,w4,w305,w57],[5,8,7,6,10,27,4,100,0,82,83]),([w29,w0,w1,w2,w193,w4,w96],[2,10,3,11,8,60,34,5,15,22,96,76,88]),([w504,w231,w0,w1,w2,w4,w57],[10,13,11,38,18,22,19,20,6,61,3,81,79])]
noncomputable def s10_G6x11:=[([w29,w84,w0,w1,w4,w57],[7,10,19,8,11,2,1,6,12,22,100,81,82,76]),([w44,w129,w0,w1,w4,w57],[3,14,7,8,6,10,11,12,27,22,0,81,78,83,76,82,88]),([w0,w79,w1,w4,w57],[5,7,10,14,27,33,11,8,82,76,0,84,83]),([w36,w44,w0,w1,w93,w4,w57],[8,18,3,10,11,13,20,17,1,24,12,0,81,82,87,95]),([w44,w0,w1,w93,w4,w57],[3,7,8,10,11,12,27,20,17,0,81,127,96,88,82,87]),([w74,w0,w102,w1,w4,w57],[7,9,8,10,12,11,3,5,13,0,36,17,81,100,104]),([w44,w74,w81,w1,w4,w57],[7,8,9,3,11,12,14,13,0,100,81,82,104]),([w230,w29,w0,w1,w4,w57],[2,8,10,3,11,22,1,12,18,96,0,93,81,118])]
noncomputable def s10_G6x12:=[([w84,w45,w0,w1,w4,w345,w57],[7,8,10,1,6,11,20,0,81,82,77,84,87]),([w44,w45,w0,w35,w4,w57],[6,7,8,10,11,17,9,12,2,3,81,82,0]),([w44,w0,w1,w35,w4,w57],[7,8,4,3,12,9,81,101,82,76,102,121]),([w100,w74,w0,w1,w4,w57],[7,8,10,12,3,5,11,13,0,23,36,81,96,82,78]),([w29,w74,w0,w1,w52,w57],[8,3,6,5,10,1,11,33,23,12,81,88,0,96,82,76]),([w74,w0,w1,w2,w193,w4,w96],[10,13,11,38,7,8,19,18,22,0,96,104,83,81,111]),([w44,w10,w81,w1,w4,w57],[8,3,13,17,14,22,34,5,10,100,82,0,87]),([w49,w29,w0,w1,w2,w4,w57],[7,11,8,6,12,1,34,81,82,100,78]),([w44,w0,w252,w81,w1,w4],[5,6,7,8,13,14,17,4,100,0,82,78,83]),([w44,w294,w0,w1,w4,w57],[5,7,8,9,10,11,13,17,26,59,100,76]),([w509,w112,w1,w4,w57],[1,6,7,8,9,2,10,11,19,100,0,81,96]),([w229,w29,w0,w1,w2,w4,w57],[10,22,11,18,1,32,60,0,81,96,93])]
noncomputable def s10_G6x13:=[([w10,w45,w1,w248,w4,w57],[7,1,13,6,10,11,8,17,15,3,19,25,82,87,81,83,96]),([w84,w45,w85,w0,w1,w4,w57],[7,8,1,14,13,17,9,10,16,19,0,84,77,81,100,88]),([w230,w0,w1,w35,w4,w57],[6,7,8,10,11,31,3,32,20,1,2,16,81,101,96,93]),([w36,w0,w1,w52,w4,w134,w57],[7,10,8,11,1,3,20,26,18,4,13,17,2,31,62,81,88]),([w36,w0,w1,w297,w2,w4,w96],[6,10,11,17,3,0,83,125,128,81,103]),([w131,w36,w157,w0,w1,w2,w4],[6,3,8,23,7,1,20,27,18,39,17,24,2,22,125,96,93,103]),([w0,w70,w1,w52,w4],[5,6,7,19,15,8,10,11,33,82,100,76]),([w44,w74,w0,w1,w345,w57],[8,9,10,5,36,17,11,12,46,23,4,1,3,100,0,81]),([w44,w29,w74,w0,w1,w57],[8,22,3,6,10,11,12,0,46,81,100,76,105,104,88]),([w0,w81,w1,w4,w62,w57],[12,13,10,14,11,17,0,100,57,73,78,96,82,81]),([w44,w0,w252,w1,w4],[5,7,8,19,6,11,12,13,17,4,100,0,82,83]),([w44,w251,w0,w1,w4,w57],[7,8,17,3,10,13,6,5,100,82,0,76,121]),([w44,w0,w1,w25,w4,w57],[6,7,8,10,11,12,20,17,9,13,81,82,76]),([w44,w0,w510,w1,w4,w57],[5,7,8,6,10,11,9,13,26,100,76]),([w511,w112,w1,w2,w4,w57],[5,9,10,6,13,3,11,96,8,81,0,100]),([w0,w1,w2,w4,w512,w57],[6,10,13,19,18,11,32,22,2,96,76,81,82]),([w157,w0,w1,w2,w136],[2,5,10,6,11,18,61,22,1,69,78,147,0,76,93,81])]
noncomputable def s10_G6x14:=[([w0,w1,w35,w52,w193,w4,w57],[10,11,3,31,5,7,17,33,6,8,12,20,16,1,2,29,0,81,82,78,96]),([w36,w0,w1,w52,w4,w57,w280],[5,6,11,3,1,4,18,17,62,125,81,83,101]),([w36,w0,w225,w2,w4,w57],[7,10,17,11,1,3,13,9,22,32,15,40,42,12,81,125,0]),([w36,w0,w1,w52,w193,w4,w57],[10,11,1,3,17,18,5,6,8,13,20,26,62,2,29,31,0,81,96,78,82]),([w97,w74,w0,w1,w4,w57],[7,8,9,3,12,10,11,13,6,1,100,81,0]),([w44,w0,w1,w55,w4,w57],[3,5,7,8,6,10,11,9,20,0,2,12,81,100,142,106,82]),([w97,w0,w1,w55,w4,w57],[3,5,7,8,6,10,11,9,20,0,2,12,81,100,142,106]),([w44,w74,w0,w1,w4,w57],[7,8,9,11,3,12,13,6,100,81,0,79,105]),([w239,w74,w0,w1,w4,w57],[1,7,8,9,10,3,5,23,33,36,81,0,105,96,82]),([w44,w426,w0,w1,w4,w57],[7,8,3,9,12,10,11,13,6,1,100,81,0]),([w44,w74,w0,w1,w80,w57],[7,8,3,17,5,9,11,13,4,0,10,100,82,88]),([w44,w0,w1,w188,w4,w57],[3,5,8,6,10,11,15,100,38,81]),([w223,w29,w0,w1,w52,w57],[18,10,11,25,15,22,33,3,17,96,81,0,100]),([w241,w10,w0,w1,w2,w4,w57],[10,22,12,11,18,19,8,33,0,100,87,88,81]),([w10,w0,w225,w1,w2,w4,w57],[10,22,31,11,18,3,34,2,0,87,111,96,81,82]),([w229,w10,w0,w1,w2,w4,w57],[9,10,22,18,26,3,5,60,93,100,82]),([w0,w1,w52,w476,w4,w57],[3,15,5,10,31,4,96,78,0,88,82,76]),([w0,w1,w52,w150,w4,w57],[3,15,10,11,31,17,26,96,78,0,88,76]),([w49,w0,w1,w501,w2,w4,w57],[7,12,11,10,13,8,3,1,100,81,78]),([w0,w1,w52,w487,w4,w57],[15,5,10,11,33,1,17,96,83,78,82,81]),([w0,w1,w52,w136,w4,w57],[2,22,19,10,11,33,1,96,88,78,81,82]),([w356,w0,w81,w1,w4,w57],[5,6,7,12,13,8,4,11,78,81,82,100]),([w44,w112,w0,w1,w4,w57],[6,7,8,9,11,13,100,81,94,82]),([w98,w44,w29,w0,w1,w4,w57],[7,10,11,3,22,8,6,12,14,59,1,9,20,0,81,82]),([w44,w141,w0,w1,w4,w57],[6,7,8,5,10,11,12,27,14,15,3,0,81,100,145,76,117,82]),([w0,w1,w2,w193,w115,w96],[3,10,15,5,6,13,17,22,23,96,83,0,115,117,81]),([w29,w0,w1,w2,w249],[3,15,8,22,10,11,1,17,32,100,81,0,147,96,76,93]),([w229,w0,w1,w348,w2,w4,w57],[1,10,11,18,22,9,3,13,96,81])]
noncomputable def s10_G6x15:=[([w36,w84,w0,w1,w4,w57],[6,8,10,11,17,18,20,1,13,21,81,0,84,76,82,83,85,77,90]),([w129,w0,w1,w248,w4,w57],[1,8,10,15,11,13,6,22,33,88,76,83,81,82,84]),([w44,w45,w74,w1,w4,w57],[7,8,5,15,3,10,13,11,14,19,23,27,0,9,81,95,97,87]),([w0,w1,w35,w52,w4,w115,w57],[7,8,10,11,3,6,33,9,26,81,82,76]),([w44,w0,w1,w82,w4,w57],[3,7,8,5,10,12,20,9,11,23,0,81,82,101,96]),([w0,w1,w35,w2,w193,w4,w96],[10,11,5,3,8,38,17,13,22,0,83,101,81,103]),([w36,w0,w1,w297,w52,w4,w57],[6,10,11,17,3,1,18,31,0,81,83,125,82]),([w36,w0,w1,w52,w4,w115,w57],[8,10,11,18,3,6,1,13,31,0,81,82,76,96]),([w36,w0,w1,w2,w193,w4,w96],[10,11,17,3,8,13,7,5,18,40,2,22,0,128,125,81,101]),([w0,w126,w1,w52,w57],[3,5,6,8,14,10,11,31,33,12,82,76,0,88,83]),([w44,w53,w74,w1,w4,w57],[7,8,5,14,10,12,9,3,11,15,19,23,20,13,0,81,82,95]),([w44,w10,w74,w0,w1,w57],[7,8,9,10,13,11,5,17,34,23,36,37,82,81,0,75]),([w44,w74,w0,w1,w115,w57],[7,8,10,9,11,13,12,100,17,26,0,81]),([w230,w74,w0,w1,w4,w57],[1,8,10,9,11,3,5,23,6,96,81,78]),([w255,w157,w10,w0,w1,w2,w4],[10,19,8,22,61,18,69,0,96,111,93,81]),([w157,w0,w1,w2,w150,w4],[3,15,10,1,22,8,9,18,93,96,78,76]),([w0,w1,w52,w4,w173,w57],[3,5,6,7,8,10,11,13,96,0,83,82,81]),([w0,w52,w4,w173,w57],[1,3,5,6,7,10,11,8,33,96,0,83]),([w44,w0,w244,w1,w4,w57],[7,8,14,3,5,12,4,9,13,73,0,100,82,76,96,118]),([w157,w0,w1,w2,w136,w4],[2,10,18,61,8,19,22,1,96,93,78,81]),([w513,w0,w1,w2,w4,w57],[1,5,7,11,10,8,38,17,25,13,21,34,18,76,78,93,75,79]),([w514,w0,w1,w2,w4,w57],[10,38,27,34,8,11,17,7,25,21,2,81,96,78,88]),([w515,w0,w1,w2,w4,w57],[1,5,7,10,11,6,8,32,3,20,17,18,13,76,78,93,79,75]),([w516,w0,w1,w2,w4,w57],[5,7,10,12,26,11,8,17,19,25,18,76,128,88,79,78])]
noncomputable def s10_G6x16:=[([w10,w45,w1,w2,w193,w4,w57],[10,1,13,11,3,2,15,19,5,7,34,20,9,0,86,87]),([w45,w517,w1,w2,w4,w57],[5,8,10,22,1,11,13,21,30,19,82,83,86]),([w12,w0,w1,w93,w2,w4,w57],[1,7,8,13,20,17,5,10,12,88,127,126,82]),([w0,w1,w93,w2,w4,w57,w191],[1,10,13,11,3,8,17,18,4,5,7,12,0,93,126,82]),([w518,w0,w1,w2,w4,w280],[10,1,3,7,8,13,20,18,11,24,12,15,81,0,125,129]),([w36,w0,w519,w2,w4,w57],[5,7,8,1,3,17,13,12,19,81,128,126,96,83,102]),([w0,w46,w126,w1,w4,w57],[7,8,10,12,14,19,31,11,82,76,135,83]),([w0,w126,w70,w1,w2],[1,5,6,7,8,10,15,12,11,31,82,76,93]),([w29,w0,w126,w1,w2,w57],[8,10,15,11,22,1,6,12,31,88,76,93,81,82]),([w53,w74,w1,w2,w4,w276],[10,5,7,12,31,14,3,11,23,21,13,19,0,81,82,132,136]),([w255,w0,w55,w2,w4,w57],[3,10,20,38,7,13,9,11,22,31,1,8,81,106,0,80,88]),([w29,w74,w171,w1,w2,w57],[8,10,22,1,6,2,4,12,3,7,20,88,0,81,93,133]),([w172,w29,w74,w0,w1,w2,w57],[1,23,3,34,12,8,19,11,59,96,88,82]),([w29,w245,w0,w1,w2,w57],[8,22,10,25,15,1,12,4,6,17,11,0,100,81]),([w185,w0,w1,w2,w4,w115,w57],[3,8,18,15,6,26,5,44,19,0,115,82,96,117]),([w153,w0,w1,w2,w4,w115,w57],[8,10,11,2,13,6,31,18,58,5,0,96,115,82,117]),([w29,w0,w2,w4,w173,w57],[1,3,2,7,10,11,8,13,12,5,100,0,88]),([w29,w0,w1,w2,w4,w305,w57],[10,8,15,1,11,12,5,88,100,109,81]),([w0,w1,w2,w273,w4,w57],[1,3,8,7,9,5,100,0,82,88,76]),([w520,w0,w1,w2,w391,w4,w57],[5,8,6,3,38,17,28,125,83,96,101,128,81])]
noncomputable def s10_G6x17:=[([w0,w1,w521,w2,w4,w57],[3,6,7,10,38,11,26,20,22,81,101,96,88]),([w36,w29,w0,w1,w93,w2,w57],[8,10,11,17,18,3,1,6,22,24,12,0,81,126,87]),([w29,w0,w1,w93,w2,w57],[8,10,20,6,22,11,1,17,12,50,88,0,126,93,87,81]),([w36,w44,w0,w1,w297,w4,w57],[6,17,3,10,11,27,1,9,125,83,81]),([w53,w74,w1,w41,w4,w57],[7,8,5,10,12,31,15,3,11,23,1,19,25,81,82,96,83]),([w0,w46,w70,w1,w4],[5,7,8,10,12,11,100,24,82,76]),([w172,w0,w126,w1,w2,w57],[3,6,31,14,17,8,135,11,0,82,88,112]),([w74,w0,w1,w2,w4,w276],[7,8,10,12,31,11,5,13,23,14,81,82,78,83]),([w223,w0,w1,w2,w4,w276],[8,10,12,11,31,18,5,13,23,3,81,82,78,83]),([w29,w0,w23,w1,w2,w57],[2,7,6,8,21,1,12,34,100,88,0,82,78,76]),([w243,w0,w23,w1,w2,w57],[2,7,8,21,1,6,12,34,5,100,88,0,82,78]),([w522,w0,w1,w2,w4,w57],[7,8,10,19,13,38,11,9,20,104,81,111,105]),([w223,w29,w0,w171,w1,w2,w57],[10,18,1,12,11,22,7,17,9,81,88,100,96,82]),([w0,w1,w132,w2,w193,w4,w57],[3,10,11,13,26,19,34,43,2,0,126,88,115,80,82,124]),([w10,w158,w0,w1,w2,w4,w57],[10,13,11,22,38,18,19,34,37,61,20,111,81]),([w10,w0,w1,w2,w4,w173,w57],[7,10,11,13,8,3,5,0,88,100,115,82,83]),([w15,w29,w0,w1,w4,w57],[7,10,20,8,11,1,12,2,100,88,0,122,81]),([w255,w112,w1,w2,w4,w57],[2,5,10,3,6,13,11,19,8,96,81,0,100]),([w5,w98,w29,w0,w1,w2,w57],[8,10,22,3,6,17,55,59,20,2,34,9,0,93,81,126])]
noncomputable def s10_G6x18:=[([w45,w0,w1,w2,w523,w4,w57],[5,6,7,8,14,26,16,25,31,84,77,96]),([w45,w0,w1,w2,w87,w4,w57],[5,6,7,8,14,26,3,31,0,84,82,96]),([w411,w0,w1,w2,w4,w57],[3,7,10,31,5,11,20,17,32,22,1,16,60,81,0,103,78,96,93]),([w0,w1,w35,w2,w87,w4,w57],[5,6,7,8,3,31,2,26,101,0,81,96,82]),([w36,w0,w1,w2,w4,w276],[6,8,18,3,13,17,81,125,0,82,76,136]),([w36,w0,w1,w2,w524,w4,w57],[5,8,18,17,1,25,26,24,14,31,125,121,96]),([w36,w0,w1,w2,w87,w4,w57],[5,8,18,6,3,26,22,2,31,0,125,82,96,81]),([w0,w1,w41,w91,w57],[5,6,7,10,12,11,96,24,76,82]),([w53,w10,w1,w2,w193,w4,w57],[10,3,12,11,14,31,15,19,1,5,6,7,43,0,133,87]),([w53,w0,w1,w2,w87,w4,w57],[5,7,8,6,14,2,31,3,0,132,96,82,84]),([w77,w10,w0,w1,w4,w57],[8,10,13,3,100,88,0,82,81,104]),([w15,w10,w0,w1,w4,w57],[8,10,12,11,22,13,3,5,88,95,0,93,87]),([w29,w491,w0,w1,w2,w4,w191],[10,1,12,4,8,41,7,22,18,3,0,96,81,82]),([w185,w0,w1,w2,w4,w211,w57],[3,8,10,15,18,4,1,27,5,41,17,9,0,78,79,88,128]),([w229,w44,w0,w1,w4,w57],[5,7,9,10,11,13,6,18,17,1,100,76]),([w5,w29,w0,w171,w1,w2,w57],[8,10,2,22,6,55,59,11,7,1,3,17,34,9,0,81,96,100]),([w29,w0,w1,w2,w4,w173,w57],[3,2,7,10,8,11,5,100,88,115])]
noncomputable def s10_G6x19:=[([w12,w129,w0,w1,w2,w4,w57],[1,8,13,22,6,2,34,10,12,5,88,78,75,86]),([w129,w0,w1,w2,w4,w57,w191],[1,10,13,4,3,15,8,18,7,5,93,86,78,80]),([w45,w0,w1,w2,w286,w57],[5,6,7,10,8,1,11,19,82,0,84,86]),([w36,w0,w1,w2,w286,w57],[6,7,10,11,1,18,17,21,8,2,82,0,125,126]),([w315,w36,w0,w2,w4,w57],[10,17,1,3,20,13,4,81,9,125,128,96,83,93]),([w36,w237,w0,w1,w2,w4,w57],[5,10,22,11,18,1,17,3,13,24,12,126,83,82]),([w237,w0,w1,w2,w4,w57],[1,3,5,8,10,11,12,18,17,19,22,0,126,83,78,82,128]),([w131,w53,w0,w1,w41,w4,w57],[11,6,31,2,23,1,3,8,24,132,0,96,83,82,88]),([w0,w1,w2,w91,w276],[5,6,7,10,12,15,11,31,82,24,76,0,83,96,134]),([w525,w53,w0,w1,w2,w91,w57],[10,7,31,2,6,11,23,5,24,13,20,134,0,96,133,82,135]),([w0,w526,w126,w1,w2,w57],[1,10,15,11,5,7,12,17,31,18,6,8,29,83,0,88,82,76,81]),([w74,w0,w527,w1,w2,w4],[7,8,9,10,1,11,3,17,96,81,100]),([w0,w1,w528,w2,w4,w57],[3,5,6,7,8,13,31,100,81,105]),([w29,w74,w0,w171,w1,w2,w57],[8,10,22,1,12,6,11,4,7,3,34,59,2,9,0,81,82]),([w0,w1,w529,w2,w4,w57],[1,5,6,8,10,9,11,96,81,78]),([w223,w98,w29,w0,w1,w2,w57],[10,18,11,22,1,12,3,15,17,9,0,81,82,126]),([w29,w0,w1,w80,w2,w57],[3,7,6,8,17,12,1,14,34,100,88,0,78]),([w29,w0,w171,w9,w1,w2,w57],[8,10,22,2,1,6,12,4,7,23,34,55,56,0,88,79,82]),([w172,w29,w0,w9,w1,w2,w57],[3,8,1,12,17,23,34,20,11,96,88]),([w29,w226,w0,w1,w2,w57],[3,8,22,10,11,2,6,55,59,20,0,100,76,81,96]),([w0,w171,w1,w2,w193,w4,w57],[1,10,2,4,12,17,7,15,3,11,34,46,0,133,83,110,82]),([w231,w0,w1,w2,w4,w530,w57],[10,13,18,11,38,22,19,20,1,4,7,6,2,81,88]),([w0,w1,w2,w531,w4,w57],[8,7,1,4,20,5,12,17,11,6,96,83,78,82,81])]
noncomputable def s10_G6x20:=[([w36,w45,w1,w2,w4,w345,w57],[8,10,18,6,17,1,11,13,4,7,5,3,20,82,87]),([w36,w45,w1,w38,w2,w4,w57],[5,8,6,18,11,1,3,13,20,17,7,82,81]),([w36,w45,w1,w2,w4,w134,w57],[8,10,18,17,1,3,13,20,11,4,7,24,81,92,87]),([w36,w0,w1,w38,w2,w4,w57],[5,8,6,7,3,13,20,17,18,10,2,82,78]),([w36,w0,w1,w2,w4,w134,w57],[8,10,7,1,3,11,13,20,18,4,17,24,2,9,81,88]),([w36,w0,w1,w297,w2,w4,w57],[6,10,11,17,1,3,13,20,18,24,2,9,81,78]),([w0,w126,w1,w2,w57],[3,5,6,7,8,9,10,15,12,82,93,76]),([w12,w422,w0,w1,w2,w4,w57],[8,7,1,17,12,23,2,6,9,10,13,20,0,88,75,78,86]),([w223,w129,w0,w1,w2,w57],[1,8,10,11,12,22,5,15,34,13,18,23,17,81,0,88,82,93]),([w45,w74,w1,w2,w4,w57,w191],[10,1,5,3,13,4,23,7,2,19,0,96,82,84,83,104]),([w77,w45,w74,w1,w4,w57],[7,8,1,3,5,10,2,13,11,15,23,9,34,0,81,100,97]),([w45,w74,w1,w2,w193,w4,w57],[10,1,3,13,15,11,14,19,7,9,23,17,0,86,81]),([w532,w45,w0,w1,w2,w4,w57],[5,8,11,6,18,1,4,17,51,19,82,84,76]),([w36,w0,w35,w2,w4,w134,w57],[8,10,11,7,17,18,4,12,24,81,82,92]),([w36,w53,w1,w38,w2,w4,w57],[5,7,6,3,8,20,24,2,1,10,17,18,0,82]),([w36,w53,w0,w2,w4,w134,w57],[7,10,8,1,11,13,17,18,4,3,2,12,0,81,82]),([w36,w53,w1,w2,w4,w134,w57],[7,10,8,3,20,24,11,43,18,4,1,17,9,62,0,81,87]),([w36,w53,w0,w297,w2,w4,w57],[6,10,11,1,13,17,40,18,3,12,0,81,83]),([w36,w0,w1,w297,w2,w4,w351],[10,11,1,3,13,6,20,18,24,7,128,81,125,83,96,93,103]),([w36,w0,w126,w1,w2,w57],[6,8,10,11,18,1,17,0,81,82,83,88,135]),([w36,w0,w1,w2,w4,w95,w57],[5,7,10,17,1,18,11,13,3,24,29,0,83,82,125]),([w0,w1,w2,w4,w95,w57],[1,3,5,7,10,13,15,4,17,18,11,0,29,128,125,82,129,83]),([w36,w1,w2,w4,w305,w57],[7,10,17,8,1,13,3,11,6,15,18,82,0,83,88,81,125]),([w36,w0,w1,w267,w2,w4,w57],[6,8,10,11,17,18,19,1,24,23,32,0,125]),([w0,w1,w267,w2,w4,w57],[1,6,8,10,19,11,18,17,32,23,22,0,125,126,81,82]),([w131,w53,w0,w126,w1,w2,w57],[10,6,31,2,11,23,1,3,24,0,135,83,133,93,82,88]),([w533,w53,w0,w126,w1,w2,w57],[10,31,2,11,6,23,1,3,8,24,0,135,83,93,82,88,134]),([w131,w0,w126,w1,w2,w57],[1,3,2,10,6,31,23,8,135,0,93,80,82,88,81]),([w0,w534,w126,w1,w2,w57],[1,3,7,8,14,31,5,34,22,10,135,82,0,76]),([w533,w0,w126,w1,w2,w57],[1,3,10,14,6,31,23,5,8,30,135,0,93,88,82,81]),([w29,w0,w1,w2,w4,w276],[3,2,7,10,8,11,38,6,32,22,34,76,0,82,78,81,83,136]),([w53,w74,w1,w2,w193,w4,w57],[10,12,3,31,11,14,15,19,1,7,23,20,17,0,133,81]),([w202,w0,w23,w1,w2,w57],[2,7,8,1,5,12,17,20,6,100,88,0,82]),([w77,w0,w1,w55,w4,w57],[5,8,10,20,34,9,11,2,81,0,88,100,106,142]),([w29,w74,w0,w55,w2,w57],[7,23,31,8,3,12,1,6,19,34,93,81,76,102]),([w29,w74,w0,w1,w148,w57],[8,1,5,3,10,11,12,6,23,34,81,88,0,96,82]),([w77,w10,w74,w0,w1,w57],[8,9,13,10,11,3,5,34,6,81,88,100,104]),([w77,w74,w0,w1,w115,w57],[7,8,9,10,26,11,1,6,100,0,81]),([w204,w74,w0,w1,w2,w57],[8,10,18,1,23,17,34,11,4,81,0,82,96]),([w74,w0,w1,w2,w115,w57,w191],[4,9,5,26,8,18,11,1,17,34,96,82,81]),([w74,w0,w1,w80,w2,w57],[5,7,8,9,3,17,13,100,0,88,79]),([w187,w74,w0,w1,w2,w57],[8,22,9,10,26,3,23,11,17,13,81,0,96,79,100]),([w29,w141,w74,w1,w2,w57],[6,2,10,1,3,11,12,5,19,23,46,13,81,88]),([w74,w0,w1,w2,w4,w173,w57],[10,8,13,11,3,17,0,88,96,81,83,115,82]),([w255,w204,w0,w2,w4,w57],[3,10,17,12,11,1,34,15,4,8,100,151,81,82]),([w0,w1,w2,w136,w345,w57],[10,12,7,1,17,25,15,4,18,96,0,109,81,111]),([w0,w1,w258,w2,w4,w57],[3,9,10,17,22,26,18,100,5,60,93,0,87,96,82]),([w0,w277,w1,w2,w57],[5,6,10,12,22,15,1,11,18,147,0,76,88,100,81]),([w176,w0,w9,w1,w2,w4,w57],[3,8,10,18,20,1,5,4,15,44,26,0,122]),([w112,w1,w2,w4,w57,w191],[5,6,9,10,3,4,26,15,96,123,0,81]),([w0,w1,w2,w4,w209,w57],[3,5,9,10,15,4,26,17,96,55,124,0,76]),([w229,w0,w1,w52,w4,w57],[5,7,6,1,10,11,31,18,17,72,9,96,76]),([w231,w0,w1,w52,w4,w57],[6,18,10,11,33,26,22,19,20,81,78,156,96,88]),([w311,w0,w9,w1,w2,w57],[8,7,17,20,4,1,6,23,38,11,44,9,83,0,122,93]),([w255,w192,w1,w2,w4,w57],[10,19,13,22,11,38,7,100,8,0,87,82,81]),([w29,w294,w0,w1,w2,w57],[8,22,10,11,1,17,23,59,3,6,0,81,100]),([w535,w141,w0,w1,w2,w4,w57],[1,5,10,11,12,34,2,15,13,23,8,19,81,78]),([w29,w0,w460,w1,w2,w4,w57],[8,10,11,22,34,38,19,18,1,9,81,76,82,117]),([w0,w1,w2,w136,w259,w57],[10,13,18,1,2,4,6,7,11,38,22,0,36,109,81,88,96]),([w260,w0,w1,w2,w4,w173,w57],[5,7,10,11,6,8,3,13,1,0,83,115,103,96])]
noncomputable def s10_G6x21:=[([w45,w0,w23,w1,w2,w57],[5,6,7,8,1,19,82,84,0,99,97,88]),([w10,w45,w74,w1,w2,w57],[10,1,34,17,13,3,5,11,19,23,36,81,82,76]),([w536,w0,w1,w82,w4,w57],[1,8,20,31,5,88,81,93,82]),([w83,w0,w1,w2,w4,w57,w191],[10,1,5,6,12,8,11,4,9,20,17,15,0,81,78,80,82]),([w131,w36,w0,w1,w93,w2,w57],[10,17,18,11,1,3,13,20,7,24,12,26,0,81,126,125,128]),([w131,w0,w1,w93,w2,w57],[10,20,12,26,6,17,23,8,0,127,93,88,80,81]),([w36,w0,w1,w292,w2,w57],[8,10,17,11,18,1,3,13,20,2,9,24,81,125,96,93,128,99]),([w36,w157,w0,w1,w2,w4,w280],[5,11,3,6,18,4,1,17,24,23,125,81,128,84,101]),([w36,w0,w23,w1,w2,w57],[6,8,18,20,1,3,13,17,2,82,0,125,88,99]),([w223,w36,w1,w2,w4,w57,w191],[11,1,5,8,18,3,13,20,25,19,40,0,82,99,81]),([w537,w74,w0,w1,w4,w57],[8,9,13,88,36,2,17,81,93,105]),([w0,w1,w55,w2,w4,w57,w191],[5,6,10,9,3,8,4,1,11,19,31,0,81,82,96,78]),([w0,w1,w55,w2,w193,w4,w57],[3,10,9,11,7,6,19,2,0,88,102,81,115,80]),([w77,w74,w0,w1,w4,w57],[1,7,8,9,36,93,81,105,82,96]),([w77,w74,w0,w23,w1,w57],[1,7,8,9,3,0,100,88,105]),([w538,w74,w0,w1,w4,w57],[1,8,11,9,3,5,23,96,17,81,105]),([w471,w74,w0,w1,w2,w57],[1,5,10,9,3,6,11,12,23,100,81]),([w15,w74,w0,w1,w4,w57],[1,8,11,9,81,17,2,36,88,93,79,78,82]),([w0,w1,w188,w2,w4,w57,w191],[5,6,10,12,11,3,15,96,0,81,78,100,93]),([w304,w223,w29,w0,w1,w2,w57],[10,25,8,2,11,12,18,3,15,23,22,0,96,100]),([w0,w1,w539,w2,w4,w57],[3,10,13,17,39,11,7,6,100,82,87]),([w112,w0,w1,w2,w4,w57,w191],[5,6,9,10,26,8,4,11,96,81,115]),([w141,w0,w1,w2,w4,w57,w191],[1,6,5,12,10,11,8,4,7,15,70,93,80,117]),([w189,w0,w1,w2,w150,w4,w57],[9,10,11,22,13,15,5,88,96,78]),([w0,w9,w1,w2,w4,w305,w57],[7,8,15,1,17,12,5,0,96,100,82,76,147]),([w141,w0,w1,w2,w4,w57,w540],[1,5,10,12,34,11,2,15,4,3,8,81,80]),([w141,w0,w1,w2,w193,w4,w57],[1,10,11,2,13,5,7,12,15,3,34,50,83,86,109,81]),([w29,w0,w303,w1,w2,w57],[3,7,10,6,8,23,1,15,11,12,34,100,0,88]),([w189,w29,w0,w1,w2,w57],[7,10,11,1,12,17,15,22,8,81,0,147,100,88]),([w222,w29,w0,w2,w57],[3,10,18,15,11,1,12,17,22,100,0,76,147,88,81]),([w437,w0,w1,w2,w487,w4,w57],[7,10,13,11,38,8,5,17,15,23,83,78,82]),([w439,w0,w1,w2,w136,w4,w57],[10,13,11,38,18,22,2,61,5,88,96,82]),([w0,w1,w2,w308,w4,w57],[3,8,9,11,10,13,100,0,88,81,78])]
noncomputable def s10_G6x22:=[([w36,w0,w1,w2,w4,w216,w57],[8,10,11,18,1,20,13,6,9,0,81,82,76,86]),([w36,w0,w1,w2,w193,w4,w57],[10,11,1,3,13,5,18,17,6,8,20,24,2,9,29,0,80,81,78,82]),([w45,w0,w35,w2,w4,w216,w57],[7,8,10,11,6,9,15,20,12,31,81,0,82]),([w45,w0,w35,w2,w193,w4,w57],[10,11,5,7,9,17,18,38,3,6,8,2,29,0,81,82]),([w12,w45,w74,w1,w2,w4,w57],[7,8,1,5,2,13,19,10,3,14,0,82,96,86,97]),([w212,w45,w74,w1,w2,w4,w57],[10,1,5,13,11,23,3,7,15,0,96,83,82,84,104,93]),([w29,w45,w74,w1,w2,w57],[2,6,8,22,10,1,3,5,11,19,23,0,12,81,97,86]),([w45,w0,w1,w2,w476,w4,w57],[7,8,11,5,1,13,4,3,82,86,84,96,88]),([w45,w0,w1,w2,w150,w4,w57],[10,17,1,11,13,15,3,9,52,16,0,81,84,96,86,88]),([w45,w33,w1,w2,w4,w57],[5,7,8,2,34,13,82,19,0,84,86,77]),([w45,w0,w1,w2,w69,w4,w57],[8,7,17,1,14,3,16,9,99,0,84,88,77]),([w0,w1,w2,w4,w94,w57],[1,5,7,8,10,15,11,13,14,17,16,0,83,78,76,82,81]),([w36,w0,w35,w2,w193,w4,w57],[10,11,17,18,1,3,12,13,20,31,6,8,16,24,29,0,81,82,78]),([w0,w1,w35,w2,w150,w4,w57],[10,22,11,18,12,3,31,17,1,15,16,0,81,82]),([w0,w1,w35,w2,w487,w4,w57],[8,10,11,5,38,3,20,17,13,60,2,16,56,101,103,81,96]),([w0,w1,w35,w2,w136,w4,w57],[7,10,11,38,3,22,20,31,13,61,0,81,82,101,76,96,88]),([w0,w1,w35,w2,w541,w4,w57],[10,22,11,18,12,3,31,17,16,13,15,0,81,82]),([w0,w1,w35,w2,w69,w4,w57],[8,7,17,3,12,31,9,2,16,25,1,101,82,96,81,88]),([w83,w0,w1,w93,w2,w57],[8,11,3,5,6,13,17,24,50,56,81,0,88,93,121]),([w542,w0,w1,w93,w2,w57],[8,10,11,1,18,3,5,6,13,20,17,24,12,0,81,127]),([w74,w0,w1,w93,w2,w57],[8,10,13,17,11,12,81,56,88,0,93,126]),([w223,w0,w1,w93,w2,w57],[1,8,10,11,12,5,18,20,17,13,23,6,81,0,88,82,127]),([w0,w30,w1,w93,w2,w4,w57],[3,7,20,39,10,13,11,12,5,0,88,126]),([w36,w0,w1,w2,w207,w4,w57],[10,18,11,1,3,13,5,7,20,24,0,81,128,125,84,101,88]),([w36,w0,w1,w2,w543,w4,w57],[8,10,11,18,1,3,13,17,24,12,15,81,126]),([w36,w53,w0,w2,w193,w4,w57],[10,11,1,13,9,24,43,38,3,6,8,17,18,2,29,0,81]),([w36,w0,w1,w2,w476,w4,w57],[7,8,5,1,3,13,20,15,82,125,96,88]),([w36,w0,w1,w2,w150,w4,w57],[7,10,11,1,3,13,17,8,9,20,15,40,42,0,81,125,96]),([w36,w29,w0,w30,w2,w4,w57],[18,3,6,11,10,22,20,12,39,2,26,38,0,81,82,96]),([w36,w0,w1,w2,w487,w4,w57],[10,11,13,3,1,20,17,5,40,2,0,125,96,126,81,101]),([w36,w0,w1,w2,w136,w4,w57],[10,18,11,22,1,13,3,20,2,12,40,81,96,88,82]),([w36,w0,w1,w2,w69,w4,w57],[8,7,17,1,3,13,24,25,9,125,88,99,82,81]),([w0,w126,w1,w41,w4,w57],[1,7,8,10,15,11,31,12,88,0,76,82,83,132]),([w74,w0,w126,w1,w2,w57],[1,7,8,10,31,11,12,15,81,82,0,93]),([w223,w0,w126,w1,w2,w57],[1,8,10,11,12,18,5,31,23,81,82,93,135]),([w0,w126,w1,w7,w2,w57],[1,3,7,5,8,14,31,22,10,135,82,0,79,76]),([w29,w53,w74,w1,w2,w57],[8,10,22,14,6,5,38,3,19,11,24,15,23,1,20,0,81,82,133]),([w53,w0,w1,w2,w150,w4,w57],[10,22,17,11,12,15,18,31,1,3,40,0,81,96,78,88,82]),([w53,w0,w1,w2,w69,w4,w57],[8,7,17,12,14,2,31,9,3,24,0,132,88,99,82]),([w0,w23,w9,w1,w2,w57],[2,7,8,5,1,12,17,20,100,6,88,0,82]),([w12,w0,w1,w55,w2,w4,w57],[5,7,8,6,9,21,1,0,81,142,100,82,96,102]),([w212,w0,w1,w55,w2,w4,w57],[5,10,6,9,11,8,19,23,1,3,31,2,0,81,96,78]),([w29,w165,w74,w0,w2,w57],[8,10,3,9,23,11,12,59,6,13,81,88,0,93,133]),([w77,w0,w9,w1,w4,w57],[3,7,8,10,2,1,11,20,34,100,81,0]),([w29,w74,w0,w1,w2,w57],[8,22,11,1,5,6,12,34,46,81,93,88,79,76,105]),([w192,w74,w1,w2,w57],[8,9,10,13,3,5,34,17,11,0,82,81,96]),([w480,w74,w0,w1,w2,w57],[1,5,10,9,3,34,11,12,23,96,81]),([w74,w1,w2,w4,w305,w57],[7,8,9,10,1,3,11,17,100,88,0,81,96,83]),([w158,w0,w1,w2,w4,w57],[10,13,19,22,34,11,38,18,20,61,111,0,81,82,87]),([w10,w0,w303,w1,w2,w57],[7,9,17,8,23,3,26,34,96,0,100,93]),([w471,w0,w9,w1,w2,w57],[10,49,22,1,6,11,12,20,18,100,81]),([w170,w9,w1,w2,w4,w57,w191],[10,8,18,20,1,5,3,15,4,44,2,13,0,153,81,82]),([w29,w508,w0,w2,w4,w57],[7,10,49,2,8,11,1,6,12,22,100,81,82,76]),([w29,w420,w0,w1,w2,w57],[2,7,6,49,8,23,1,12,34,100,88,82]),([w15,w0,w1,w25,w4,w57],[1,7,8,10,17,9,11,23,20,76,88,152,93,95]),([w170,w29,w0,w1,w2,w57],[8,10,22,6,20,1,12,17,23,18,25,34,0,81,93,126,79]),([w170,w0,w1,w2,w193,w4,w57],[1,10,11,12,17,7,20,18,5,13,23,2,0,81,126,80,109]),([w0,w9,w2,w4,w173,w57],[7,8,10,20,11,1,17,13,12,5,96,0,83,147]),([w29,w0,w126,w171,w1,w2,w57],[7,10,8,1,11,12,22,4,14,59,93,133,81]),([w229,w0,w1,w2,w4,w96],[5,10,6,11,60,18,8,3,17,72,81,100,0,96,76,83])]
noncomputable def s10_G6x23:=[([w36,w45,w1,w2,w4,w57,w191],[5,11,6,8,18,4,1,13,17,19,21,82,81,83]),([w36,w0,w1,w2,w4,w115,w57],[8,10,11,18,3,6,13,1,9,26,0,81,82,76,79]),([w422,w0,w1,w2,w4,w57,w191],[10,1,17,12,8,11,23,4,2,6,9,13,0,81,78,88,86,82]),([w129,w45,w74,w1,w2,w57],[6,8,22,10,15,1,5,13,3,11,19,14,23,12,81,86,82]),([w129,w74,w0,w1,w2,w57],[1,8,22,10,6,11,12,34,2,81,93,88,79,76]),([w45,w0,w35,w2,w4,w115,w57],[7,8,10,11,6,9,2,3,12,31,81,0,82]),([w45,w35,w2,w4,w115,w57],[7,8,10,11,6,15,3,20,16,14,34,12,43,44,0,92,76,81,91,83]),([w77,w45,w0,w1,w4,w57],[7,8,11,34,1,2,13,3,16,81,0,84,82,93,96]),([w131,w157,w45,w0,w1,w2,w4],[10,6,23,8,15,14,1,3,9,16,39,22,0,83,84,96]),([w36,w0,w35,w2,w4,w115,w57],[8,10,11,6,18,56,81,82,76,102]),([w77,w0,w1,w35,w4,w57],[7,8,3,12,31,82,1,16,2,33,81,101]),([w15,w0,w1,w35,w4,w57],[7,8,10,17,11,38,3,9,20,1,2,16,81,101,88,100]),([w0,w1,w35,w2,w193,w115,w57],[10,11,7,3,6,31,5,17,12,9,13,23,0,83,81,102,115]),([w29,w0,w1,w82,w2,w57],[3,6,8,10,1,5,11,20,38,32,34,23,81,88,100,82,102]),([w131,w157,w0,w1,w35,w2,w4],[10,6,23,8,11,3,31,7,18,1,16,39,2,22,81,101,103]),([w536,w0,w1,w35,w4,w57],[7,8,3,12,31,82,1,16,2,33,81,101]),([w0,w1,w35,w2,w4,w173,w57],[5,6,7,8,10,11,3,12,13,0,83,82,81]),([w0,w35,w2,w4,w173,w57],[5,6,7,8,10,11,12,3,13,31,20,16,83,88,81,103]),([w83,w0,w1,w38,w2,w4,w57],[7,8,1,3,5,6,13,20,10,17,24,9,99,121,125,96]),([w36,w0,w1,w93,w7,w2,w57],[8,11,17,18,3,1,20,13,4,24,12,22,26,0,81,126,125,82]),([w0,w1,w93,w7,w2,w57],[5,8,12,26,25,22,17,10,88,0,127,82,81]),([w36,w53,w0,w2,w4,w115,w57],[8,10,11,6,18,13,26,1,3,56,0,81,82,76,133]),([w36,w0,w1,w2,w193,w115,w57],[10,11,18,3,6,13,5,26,17,1,20,43,2,23,0,126,96,115,81,102]),([w36,w318,w0,w1,w2,w4,w57],[5,7,11,8,10,17,1,3,18,24,34,38,0,125]),([w318,w0,w1,w2,w4,w57],[1,3,5,7,8,17,34,38,125,0,88,121]),([w36,w0,w1,w2,w4,w173,w57],[5,7,10,11,6,3,13,18,17,0,128,83,103,81]),([w0,w126,w1,w2,w4,w276],[3,7,8,10,12,15,31,11,82,76,83,135]),([w53,w74,w126,w1,w2,w57],[7,10,8,12,31,15,5,3,19,11,23,1,81,0,82,133,83]),([w131,w157,w53,w0,w1,w2,w4],[10,6,8,23,14,15,31,24,39,22,132,96,83,84,93,103]),([w0,w1,w2,w4,w289,w57],[5,7,10,12,14,11,13,15,31,17,18,29,83,0,82,78,136,81]),([w53,w0,w2,w4,w173,w57],[5,7,10,11,8,12,14,13,31,15,17,1,0,83,96,103,88,81]),([w12,w141,w0,w1,w2,w4,w57],[1,5,7,8,12,6,11,2,10,68,0,88,82,100,86]),([w77,w422,w0,w1,w4,w57],[8,10,12,11,13,36,81,9,20,34,88,0,93]),([w165,w0,w1,w2,w4,w57,w191],[10,23,9,3,8,4,5,1,11,17,31,59,0,83,96,78,81,82]),([w77,w74,w0,w1,w345,w57],[1,7,8,9,11,5,3,6,100,81,0,105]),([w74,w0,w1,w132,w2,w57],[7,8,10,23,13,17,34,11,20,82,81,93]),([w217,w74,w0,w1,w2,w57],[1,8,10,12,18,23,11,9,4,81,0,82,96]),([w217,w0,w1,w2,w57],[1,12,8,10,36,34,18,11,46,4,0,82,96,81]),([w24,w74,w0,w1,w2,w57],[5,7,8,9,1,3,6,100,81,79]),([w311,w74,w0,w1,w2,w57],[1,8,9,3,6,100,0,88,104,79,83]),([w0,w206,w1,w2,w4,w57,w191],[10,23,12,15,11,5,6,7,17,40,0,96,78,76,100,82]),([w223,w0,w1,w132,w2,w57],[7,10,8,6,11,13,5,17,26,23,3,82,81]),([w0,w1,w2,w4,w544,w57],[5,10,12,13,17,96,110,83]),([w0,w30,w1,w132,w2,w4,w57],[3,7,17,39,10,6,11,13,19,37,0,82,76]),([w0,w481,w1,w132,w2,w4,w57],[3,10,17,34,11,19,26,8,13,37,1,27,65,0,87,78,80,82]),([w9,w1,w25,w2,w4,w57,w191],[10,3,8,20,1,5,15,4,44,6,9,0,81,152,82]),([w170,w0,w1,w2,w4,w57,w191],[1,5,11,12,17,4,8,18,44,81,83]),([w170,w1,w2,w4,w57,w191],[1,5,10,12,3,8,18,17,4,15,20,13,11,0,153,83,81,88]),([w0,w9,w1,w17,w4,w57,w191],[4,1,5,3,15,6,0,122,96,81,82]),([w0,w9,w1,w2,w115,w57,w191],[11,3,8,18,5,17,44,34,4,56,1,0,96,81]),([w0,w1,w2,w476,w115,w57],[3,7,8,6,9,15,5,26,96,115,82,76,117,124]),([w294,w0,w1,w2,w4,w57,w191],[5,9,4,26,17,8,11,18,3,7,55,96,124]),([w0,w1,w2,w4,w269,w57],[3,5,6,7,8,10,11,13,31,15,0,115,88,79,82]),([w545,w0,w1,w2,w476,w4,w57],[3,7,10,15,8,9,11,17,88,115,96]),([w0,w1,w2,w4,w270,w57],[3,10,17,22,34,11,26,18,15,8,0,2,115,88,81,79]),([w546,w0,w1,w2,w150,w4,w57],[3,10,22,15,11,13,18,26,5,88,115,96]),([w0,w1,w2,w150,w115,w57],[3,10,11,9,6,13,17,15,96,0,115,81,88]),([w212,w141,w0,w1,w2,w4,w57],[1,6,10,11,23,12,8,13,2,7,18,49,15,71,0,100,78]),([w0,w1,w52,w193,w4,w96],[3,15,5,10,11,33,8,17,22,83,78,0,96,76,81]),([w0,w1,w25,w2,w193,w4,w57],[1,10,11,12,17,7,5,18,6,2,0,81,82,102]),([w170,w0,w1,w2,w4,w57,w547],[1,10,17,12,11,5,20,18,4,44,3,81,153,80]),([w226,w0,w1,w2,w57],[3,6,8,22,10,63,11,58,20,0,100,76,81,96,79]),([w0,w1,w2,w487,w115,w57],[10,15,6,13,5,56,17,96,23,83,115,117,81]),([w0,w1,w2,w136,w115,w57],[10,19,18,11,13,22,6,2,12,0,96,76,81]),([w304,w5,w29,w0,w1,w2,w57],[3,2,8,7,6,23,34,1,22,0,96,100,147]),([w548,w141,w0,w1,w2,w4,w57],[1,5,7,8,12,2,34,10,19,0,145,78,86]),([w0,w1,w2,w549,w4,w57],[2,10,8,1,11,7,19,34,12,22,96,81,82,76])]
noncomputable def s10_G6x24:=[([w84,w45,w0,w35,w4,w57],[6,7,8,10,11,17,9,12,19,81,82,0,76]),([w84,w0,w1,w35,w4,w57],[6,7,8,10,11,9,19,17,12,1,81,82,76]),([w0,w1,w93,w2,w4,w57,w280],[1,3,10,13,20,4,17,24,127,128,81,126,88]),([w36,w44,w29,w0,w4,w57],[8,10,11,3,12,6,27,18,20,22,0,43,100,76,82,81,125,118,121]),([w0,w1,w52,w91,w57],[5,6,15,20,10,11,31,33,13,82,76,94]),([w53,w74,w70,w1,w2,w4],[10,5,7,8,12,31,15,19,11,23,1,3,20,81,0,82,96,83]),([w184,w0,w1,w2,w4,w57],[1,2,7,8,34,12,21,100,5,0,145,88]),([w0,w1,w55,w60,w4,w57],[3,5,6,8,9,10,11,20,0,81,142,88,96,78,82]),([w0,w225,w1,w2,w4,w345,w57],[7,10,31,17,15,34,4,18,3,11,0,82,109,81,100]),([w550,w0,w1,w2,w4,w57],[5,10,12,25,11,15,23,100,37,33,81,78]),([w44,w10,w0,w1,w132,w4,w57],[7,8,10,3,17,34,13,22,37,20,82,81,87]),([w0,w1,w256,w132,w2,w4,w57],[3,10,17,34,11,13,26,19,7,8,37,43,1,2,0,96,78]),([w0,w1,w2,w4,w551,w57],[3,6,7,9,10,11,13,15,22,96,44,115,81,117]),([w0,w1,w109,w4,w57],[5,7,10,31,8,11,17,26,96,9,55,76]),([w222,w0,w52,w4,w57],[5,7,1,10,11,33,17,18,96,29,9,76]),([w44,w48,w0,w81,w1,w4,w57],[5,7,8,17,14,6,0,82,125,77]),([w157,w231,w0,w1,w2,w4],[5,10,6,11,18,61,26,22,19,8,20,78,128,76,93])]
noncomputable def s10_G6x25:=[([w36,w0,w1,w52,w4,w57],[6,8,10,11,17,3,18,1,20,26,13,82,0,76,78,83,88,94]),([w131,w45,w0,w1,w52,w4,w57],[6,23,10,26,11,3,8,16,31,0,84,83,96,82,81]),([w131,w0,w1,w35,w52,w4,w57],[10,3,6,7,23,11,31,20,33,5,8,12,16,1,2,30,0,82,78,96]),([w0,w1,w35,w552,w4,w57],[7,8,11,17,3,12,31,13,81,101,102,76]),([w0,w1,w38,w93,w2,w4,w57],[1,3,7,8,13,20,17,5,10,24,127,121,126,88]),([w131,w36,w0,w1,w52,w4,w57],[10,3,1,11,20,18,26,8,17,62,2,30,31,0,125,96,88,121]),([w36,w0,w1,w552,w4,w57],[8,11,17,18,3,13,81,1,2,9,43,55,125,126]),([w74,w0,w70,w1,w2,w4],[1,7,8,11,9,5,100,81,82]),([w131,w53,w0,w1,w52,w4,w57],[6,15,10,31,33,11,2,3,8,12,62,23,0,84,96,83,82,88]),([w74,w0,w1,w2,w4,w326],[7,8,10,31,12,3,11,13,36,81,104,0,111,136]),([w0,w1,w86,w4,w57],[3,2,5,34,8,1,11,33,78,0,81,100,88]),([w444,w381,w0,w1,w2,w4],[1,10,9,3,5,11,8,12,23,17,96,81,0]),([w204,w0,w1,w2,w4,w57,w553],[3,10,17,1,4,15,34,19,7,0,100,151]),([w44,w29,w10,w0,w1,w4,w57],[7,10,11,3,22,12,1,0,100,81,82,76]),([w554,w0,w1,w393,w4,w57],[2,5,8,6,49,10,11,100,81,96]),([w170,w0,w1,w52,w4,w57],[8,17,23,33,26,10,11,20,12,81,0,88,144,96,78]),([w294,w0,w1,w52,w4,w57],[5,7,8,10,11,1,31,17,9,96,76]),([w0,w1,w52,w136,w57],[2,6,18,19,10,11,33,22,1,78,81,0,149,76,96,88]),([w0,w1,w327,w4,w57],[1,2,3,5,6,10,11,31,96,0,78]),([w29,w0,w1,w329,w2,w4],[2,8,10,11,22,1,12,20,100,88,0,81]),([w304,w0,w1,w332,w2,w4],[2,3,10,1,7,8,12,11,22,5,100,0,88]),([w189,w0,w1,w2,w4,w96],[10,17,11,13,38,23,18,15,81,0,100,78,83,96]),([w0,w1,w272,w4,w57],[2,3,6,7,23,8,10,11,1,33,0,78,88,96])]
noncomputable def s10_G6x26:=[([w84,w45,w74,w1,w4,w57],[7,8,1,5,14,10,13,21,11,23,9,0,81,100,84,87,97]),([w45,w74,w1,w52,w4,w57],[7,8,2,5,10,1,3,11,26,15,19,23,13,0,81,97,94,82]),([w0,w1,w82,w52,w4,w57],[3,7,8,10,31,5,11,33,23,12,16,82,81,100,78]),([w98,w44,w0,w1,w4,w57],[7,8,3,6,10,11,12,17,20,9,13,2,0,82,101,81,100,75,87]),([w0,w1,w35,w2,w4,w433],[6,7,8,11,3,31,13,81,101,102,76]),([w0,w1,w35,w2,w434,w57],[6,7,8,11,3,31,13,81,101,102,76]),([w36,w0,w70,w1,w2,w4],[8,10,17,11,18,1,27,81,82,128,76,93,96]),([w36,w44,w81,w1,w4,w57],[6,8,17,18,3,11,27,20,5,0,24,125,82,81,100,84]),([w36,w0,w1,w2,w4,w433],[6,8,10,11,18,3,13,17,20,26,23,2,9,43,81,126,96,124]),([w36,w0,w1,w2,w434,w57],[8,11,17,18,3,26,81,1,2,12,40,125,126]),([w131,w53,w0,w70,w1,w2,w4],[10,6,12,15,31,11,2,1,24,19,8,23,0,83,96,93,82,78,100]),([w53,w74,w1,w52,w4,w57],[7,5,8,10,31,33,14,3,11,15,19,23,1,12,20,82,0,81,94]),([w74,w0,w1,w52,w115,w57],[7,8,10,11,31,26,96,1,9,17,81,0,82]),([w44,w204,w0,w4,w57],[3,7,11,17,13,8,34,4,15,18,100,0,82]),([w0,w1,w2,w4,w555,w57],[10,12,17,25,15,4,34,13,96,36,109,82,81]),([w333,w29,w212,w0,w1,w2,w4],[4,1,7,8,42,10,22,18,12,3,0,96,81,82]),([w112,w1,w52,w4,w57],[3,2,6,7,8,10,31,11,26,96,47,0,81,95]),([w29,w0,w171,w1,w52,w4,w57],[7,10,8,4,2,1,6,33,22,12,55,31,88,81]),([w44,w192,w1,w4,w57],[3,6,7,8,10,11,12,13,22,100,0,87,82]),([w556,w0,w1,w557,w2,w4,w57],[5,6,8,22,1,2,38,88,84,81,82]),([w264,w0,w1,w296,w4,w57],[3,5,8,22,6,10,11,12,0,100,83,96])]
noncomputable def s10_G6x27:=[([w84,w74,w0,w1,w4,w57],[1,7,8,10,9,11,19,6,100,81,96]),([w0,w1,w35,w2,w4,w249],[7,8,11,17,23,31,3,20,9,13,59,81,103,102,76,96,124]),([w83,w0,w1,w52,w4,w57],[3,5,6,10,1,11,33,20,2,17,12,31,88,81,78,96]),([w36,w44,w212,w0,w1,w4,w57],[6,10,8,17,18,23,13,82,81,84,125]),([w36,w0,w1,w2,w4,w249],[8,11,17,18,23,1,3,13,20,2,9,43,81,128,126,96,124]),([w0,w70,w1,w2,w91],[5,6,7,10,12,11,96,24,76,82]),([w288,w53,w0,w70,w1,w2,w4],[10,6,12,15,31,11,2,8,24,19,23,0,83,99,93,82,96]),([w0,w1,w55,w52,w4,w57],[3,5,6,8,10,11,31,20,9,2,81,0,142,88,96,78]),([w74,w0,w1,w86,w4,w57],[8,10,26,5,11,33,36,34,81,0,88,100,104,105]),([w0,w1,w188,w52,w4,w57],[3,5,6,8,15,10,11,12,96,81]),([w10,w246,w0,w1,w4,w57],[7,10,13,11,8,12,3,34,22,37,111,82,0,81,90,87]),([w220,w0,w1,w2,w4],[1,9,5,7,8,41,6,51,17,0,82,78,96,81]),([w0,w1,w138,w2,w4,w57],[3,6,5,8,10,12,26,11,22,15,18,117,0,81,82,79]),([w112,w0,w1,w52,w4,w57],[6,7,8,10,31,11,26,96,81,0,95]),([w141,w0,w1,w52,w4,w57],[6,5,8,2,10,11,33,26,15,12,81,88,145,96,78]),([w189,w0,w1,w52,w4,w57],[7,17,1,10,11,33,15,96,8,29,9,81]),([w44,w29,w0,w81,w1,w4,w57],[7,6,8,14,11,12,0,5,10,33,100,82,118,117,76]),([w44,w29,w0,w171,w1,w4,w57],[7,8,10,6,11,12,14,22,4,3,59,1,9,0,81,76,100,82]),([w44,w0,w517,w1,w4,w57],[5,8,22,6,10,11,13,3,100,82,0,83]),([w509,w112,w0,w1,w4,w57],[1,5,8,9,6,10,11,100,81,75]),([w149,w0,w1,w2,w4],[3,15,6,23,10,18,60,11,65,72,78,0,81,96,76,83])]
noncomputable def s10_G6x28:=[([w45,w0,w1,w558,w2,w4,w57],[5,6,8,11,18,1,2,3,45,82,84,76]),([w0,w1,w558,w2,w4,w57],[1,2,3,5,6,8,13,18,82,84,96,88]),([w0,w1,w559,w2,w4,w57],[1,2,3,6,8,10,13,11,18,83,82,86,93]),([w44,w45,w0,w81,w1,w4,w57],[5,7,6,8,14,17,27,0,82,84,77,83]),([w29,w0,w1,w35,w52,w4,w57],[7,10,11,8,3,6,22,12,31,1,81,82,76]),([w44,w29,w0,w1,w35,w4,w57],[7,8,10,11,3,6,22,9,33,0,81,82,76]),([w83,w12,w0,w1,w2,w4,w57],[8,7,1,5,12,6,2,9,10,20,17,0,88,78,96,126]),([w255,w0,w1,w93,w2,w4,w57],[3,10,20,13,7,12,22,5,8,33,93,0,126,88]),([w369,w36,w0,w1,w2,w4,w280],[11,5,1,3,17,18,4,13,24,7,0,128,125,81,84,101]),([w36,w0,w1,w559,w2,w4,w57],[5,8,6,18,1,3,17,41,2,125,82,76]),([w36,w44,w0,w9,w4,w57],[8,18,3,10,11,20,17,23,12,27,6,9,26,0,81,100,125,76,140]),([w255,w36,w29,w0,w2,w4,w57],[10,11,3,18,22,1,12,20,8,26,32,43,0,81,100,76,126]),([w36,w230,w0,w1,w4,w57],[8,10,17,11,18,1,3,20,27,2,9,24,81,125,96,93]),([w44,w0,w1,w91,w57],[5,7,8,20,6,10,11,13,100,76,82]),([w0,w126,w1,w52,w4,w57],[7,15,8,10,11,1,31,33,12,88,0,76,82,83,78]),([w29,w0,w70,w1,w2,w4],[7,10,14,19,8,11,1,6,12,22,100,81,82,76]),([w0,w9,w1,w6,w2,w4,w57],[2,7,8,5,20,18,100,144,0,88]),([w44,w10,w74,w0,w1,w4,w57],[7,8,9,10,11,13,22,12,0,100,82]),([w204,w0,w1,w52,w4,w57],[3,8,17,15,10,34,4,18,96,82,100]),([w44,w0,w560,w4,w57],[5,7,8,25,34,11,13,17,4,100,76,82]),([w223,w44,w29,w0,w1,w57],[18,10,11,25,15,22,12,3,1,17,100,81,0]),([w0,w1,w132,w52,w4,w57],[3,7,17,8,10,11,34,26,20,13,0,82,88,83,78,87,76]),([w185,w0,w1,w52,w4,w57],[3,6,8,15,10,18,4,17,1,26,41,82,78,96,88]),([w0,w1,w76,w52,w4,w57],[2,6,5,8,49,10,11,18,42,96,82,100]),([w0,w76,w52,w4,w57],[2,6,5,8,10,11,49,18,96,42,82]),([w0,w1,w561,w2,w4,w57],[1,8,10,23,20,11,17,12,42,100,83,81,82]),([w29,w0,w1,w43,w2,w4,w57],[7,10,8,11,3,12,6,1,33,81,76,82,100,78]),([w562,w0,w1,w4,w57],[1,3,8,10,17,11,23,33,100,76,81]),([w44,w0,w1,w563,w4,w57],[5,8,7,6,10,11,9,27,1,100,76]),([w170,w0,w1,w564,w2,w4,w57],[1,7,17,12,8,23,20,18,10,44,2,0,144,78,126]),([w170,w0,w1,w565,w2,w4,w57],[1,10,11,17,23,12,20,13,18,2,81,153]),([w29,w0,w1,w336,w2,w4,w57],[10,22,8,3,34,1,12,5,0,100,93,82,118,147,117]),([w29,w0,w1,w563,w2,w4,w57],[10,22,11,18,1,12,34,81,82,96]),([w29,w0,w1,w2,w193,w96],[3,10,11,15,8,5,38,17,22,83,117,0,96,76,81]),([w480,w0,w1,w2,w4,w96],[3,10,11,60,18,6,8,22,65,96,83,81,76]),([w387,w566,w0,w1,w2,w4,w57],[6,8,10,22,23,11,1,32,2,29,13,93,82])]
noncomputable def s10_G6x29:=[([w36,w44,w0,w1,w4,w57],[6,8,17,18,3,10,11,13,20,27,0,81,82,76,78,75,83,95]),([w44,w45,w35,w4,w57],[5,7,8,10,11,15,3,20,17,0,24,91,76,82,83,81,77]),([w44,w45,w0,w1,w4,w345,w57],[7,8,6,17,2,13,4,5,20,46,0,82,87]),([w10,w45,w1,w52,w4,w57],[7,17,2,8,34,10,11,1,26,3,15,19,13,20,0,82,87,81,94]),([w105,w0,w1,w4,w57],[5,7,8,10,15,26,12,11,6,0,17,76,83,77,81,82]),([w36,w44,w0,w35,w4,w57],[6,8,10,11,17,18,9,12,81,82,76]),([w36,w0,w297,w35,w2,w4,w57],[6,10,11,17,18,12,16,24,81,82,80]),([w255,w98,w0,w1,w2,w4,w57],[10,3,6,7,11,20,38,22,8,31,13,61,2,12,0,81,88,102,87]),([w36,w0,w1,w329,w2,w4],[5,8,10,11,18,1,3,17,13,20,24,12,2,81,128,88,99]),([w83,w0,w1,w2,w4,w57,w280],[10,1,3,5,6,13,20,4,8,17,24,15,106,128,96,131]),([w542,w0,w1,w2,w4,w57,w280],[10,1,3,5,6,11,13,18,17,24,12,81,96,99,93,123]),([w36,w0,w1,w93,w52,w4,w57],[8,10,11,18,3,1,20,26,13,17,33,62,81,87,94]),([w0,w1,w93,w52,w4,w57],[3,8,10,11,33,26,20,17,13,0,88,81,82,87,78,83]),([w36,w44,w53,w0,w4,w57],[6,8,10,11,17,18,27,9,12,1,3,0,81,82,125,76]),([w0,w1,w6,w2,w4,w57],[1,2,5,7,12,8,17,20,18,100,6,0,144,76]),([w29,w184,w0,w1,w2,w4,w57],[2,7,10,21,11,8,1,22,0,100,76]),([w239,w0,w1,w4,w57],[1,3,2,5,7,8,9,23,33,0,96,81,82,105,78,88]),([w255,w204,w0,w1,w2,w4,w57],[10,17,15,19,34,11,8,100,0,96,151]),([w255,w0,w1,w132,w2,w4,w57],[3,10,17,34,11,19,13,8,37,69,0,87,93,78,80,82,126]),([w282,w0,w1,w132,w2,w4,w57],[3,10,17,13,11,34,26,19,7,8,37,43,12,15,0,116,82,80,126]),([w314,w10,w0,w1,w2,w4,w57],[10,22,12,11,3,7,5,33,100,0,87,82,111,88]),([w315,w10,w0,w1,w2,w4,w57],[10,38,3,17,34,19,4,5,0,100,87,111,82]),([w567,w0,w1,w2,w4,w57],[1,2,6,8,49,22,23,12,18,100,96,82,81]),([w170,w44,w0,w1,w4,w57],[7,17,8,10,11,12,27,20,3,0,81,153,100,144,122]),([w255,w192,w0,w1,w2,w4,w57],[6,10,11,13,18,12,8,17,0,96,81,82,78,87,100]),([w231,w0,w1,w2,w4,w115,w57],[10,18,11,22,13,6,19,26,12,9,0,81,76,96])]
noncomputable def s10_G6x30:=[([w36,w12,w45,w1,w2,w4,w57],[5,8,18,11,6,13,17,7,19,0,85,81,82]),([w84,w129,w0,w1,w4,w57],[1,7,10,14,11,13,19,8,6,22,15,12,0,76,100,81,77,84,83]),([w10,w84,w45,w0,w1,w4,w57],[7,8,10,6,11,13,14,19,0,81,82,84,83]),([w532,w0,w1,w2,w4,w57],[1,6,8,11,15,13,19,18,17,4,82,84,96,88]),([w44,w45,w0,w1,w80,w4,w57],[7,8,14,17,27,2,0,3,9,10,1,76,84,100,82]),([w568,w45,w1,w2,w4,w57],[6,8,10,23,22,13,11,3,29,82,0,84,86]),([w44,w0,w1,w80,w35,w4,w57],[7,8,3,17,11,12,20,9,4,10,13,2,33,0,100,101,75,81]),([w44,w0,w1,w35,w193,w4,w57],[10,11,3,12,5,9,17,8,13,31,0,83,101,81,82]),([w83,w0,w1,w329,w2,w4],[11,1,5,6,8,12,2,9,17,81,88,93,78,96,100]),([w36,w569,w0,w1,w2,w4,w57],[6,8,11,18,17,20,1,21,35,125,82,76,77]),([w36,w532,w0,w1,w2,w4,w57],[6,8,10,18,23,11,13,20,17,42,82,83,125]),([w36,w29,w0,w1,w52,w4,w57],[8,10,11,3,18,6,22,26,33,0,81,82,76,96,88]),([w44,w53,w0,w1,w80,w4,w57],[7,8,14,17,12,9,3,10,24,13,33,0,132,100,82,81]),([w165,w12,w0,w1,w2,w4,w57],[5,7,8,9,21,2,1,59,143,0,81,96,78,82,133]),([w170,w12,w0,w1,w2,w4,w57],[1,5,7,12,8,17,11,18,10,20,13,67,0,88,82,100,126]),([w74,w0,w1,w329,w2,w4],[8,9,10,11,13,96,6,81,88,100]),([w0,w1,w570,w132,w2,w4,w57],[3,7,17,8,13,34,19,22,6,10,37,2,82,78]),([w44,w10,w156,w0,w1,w4,w57],[7,8,3,34,10,11,13,22,2,0,82,81,87]),([w44,w10,w0,w9,w1,w4,w57],[7,8,3,10,11,12,22,5,34,0,100,87,82,94]),([w471,w0,w1,w2,w4,w96],[2,49,10,11,12,18,6,8,13,96,81,83,100]),([w29,w0,w1,w138,w2,w4,w57],[3,10,18,15,11,22,1,12,6,55,5,26,82,79,88]),([w170,w212,w0,w1,w2,w4,w57],[1,10,11,23,17,13,18,20,0,83,81,82,153]),([w192,w1,w52,w4,w57],[3,6,7,10,11,8,17,96,82,76,95]),([w29,w141,w0,w1,w52,w4,w57],[8,10,11,22,6,1,33,2,12,55,5,26,88,96,82]),([w29,w0,w1,w52,w193,w57],[15,6,7,10,11,5,1,33,17,18,8,12,96,83,88,76,78,81]),([w44,w0,w244,w81,w1,w4,w57],[7,8,12,13,11,14,9,4,0,100,82,104]),([w44,w0,w81,w9,w1,w4,w57],[7,8,5,14,17,12,6,10,33,0,100,82,76,122,140]),([w44,w112,w1,w4,w57],[3,14,6,7,8,9,11,13,100,44,0,81,94]),([w0,w323,w9,w1,w2,w4,w57],[8,10,3,1,23,12,11,5,0,96,81,122,100,147,82]),([w0,w171,w481,w1,w2,w4,w57],[10,34,2,17,1,7,9,4,3,8,11,12,15,46,5,60,0,82,80,78,76])]
noncomputable def s10_G6x31:=[([w36,w45,w1,w2,w4,w57,w280],[5,10,6,1,3,13,20,11,17,4,8,24,83,91]),([w36,w0,w1,w2,w4,w57,w280],[5,10,6,1,3,11,13,20,17,4,18,24,12,15,81,80]),([w129,w0,w1,w52,w4,w57],[2,3,8,6,10,11,33,26,22,13,88,76,81,83,78,82]),([w44,w10,w45,w0,w1,w4,w57],[7,8,6,10,11,13,22,3,2,0,82,81]),([w36,w0,w35,w2,w4,w57,w280],[6,10,11,5,18,17,4,31,24,81,82,91]),([w44,w0,w1,w35,w4,w115,w57],[7,8,10,11,3,6,12,13,31,81,82,76]),([w83,w44,w0,w1,w4,w57],[8,7,3,5,10,6,11,12,27,20,2,9,17,0,81,78,121,88,100]),([w36,w53,w0,w2,w4,w57,w280],[5,10,6,1,11,13,24,40,17,4,3,18,9,15,0,81]),([w36,w53,w1,w2,w4,w57,w280],[5,10,6,3,20,24,11,40,17,4,1,18,2,12,62,0,81]),([w0,w126,w70,w1,w2,w4],[1,7,8,10,15,11,31,12,93,82,76]),([w44,w0,w126,w1,w57],[3,14,7,8,17,10,11,12,9,0,135,76,82,81,83]),([w44,w74,w0,w81,w1,w4,w57],[7,8,9,13,11,12,0,100,82,104,81]),([w44,w29,w74,w0,w1,w4,w57],[7,8,10,3,11,12,6,1,0,100,81,76,104,82]),([w231,w0,w1,w2,w4,w345,w57],[10,12,7,1,17,18,4,25,34,81,109,111,82]),([w223,w44,w10,w0,w1,w57],[7,10,13,8,6,23,17,3,100,82,0,81]),([w176,w0,w1,w2,w4,w57],[3,5,8,10,12,26,20,18,4,17,11,15,0,122,81,82,88]),([w333,w0,w1,w76,w2,w4],[5,4,6,8,18,42,52,7,13,10,81,0,82,96]),([w44,w29,w141,w0,w1,w4,w57],[7,8,10,11,6,12,14,22,3,1,13,0,81,100,76,82]),([w189,w44,w0,w1,w4,w57],[17,7,10,11,12,13,15,22,8,100,81,96]),([w294,w0,w1,w2,w4,w57,w571],[1,10,17,9,11,23,3,13,5,7,96,100,78]),([w255,w0,w171,w1,w2,w4,w57],[10,34,2,7,12,11,17,1,3,8,15,46,33,43,61,0,96,78,82,76,133]),([w263,w0,w1,w296,w2,w4,w57],[5,8,10,6,22,3,11,12,17,33,1,0,83,102,117])]
noncomputable def s10_G6x32:=[([w36,w84,w0,w1,w2,w4,w57],[5,8,18,17,1,19,13,85,81,82,84]),([w36,w355,w0,w1,w2,w4,w57],[10,17,11,23,1,13,19,8,9,81,83,82,84]),([w129,w0,w1,w2,w4,w57,w96],[2,3,10,11,6,13,8,12,1,33,83,78,76]),([w44,w45,w74,w1,w2,w4,w57],[7,8,2,5,19,14,13,10,0,97,82,95,86]),([w157,w45,w74,w1,w2,w4,w57],[10,5,15,8,1,11,19,14,23,27,6,9,13,0,81,96]),([w45,w572,w0,w1,w2,w4,w57],[5,6,8,22,1,14,3,16,38,84,81,88]),([w572,w0,w1,w2,w4,w57],[1,2,3,5,6,8,22,38,84,88,76]),([w368,w0,w1,w2,w4,w57],[1,2,6,8,10,11,23,22,19,32,29,84,0,86,81]),([w44,w0,w1,w82,w2,w4,w57],[7,8,20,5,9,88,0,82,101,81,102,96]),([w34,w36,w0,w1,w93,w2,w57],[8,18,3,1,20,11,24,12,6,127,0,88,126,82]),([w36,w0,w1,w93,w2,w57,w351],[10,11,1,3,20,17,18,24,12,5,0,127,126,93,128,81]),([w0,w1,w93,w2,w57,w351],[1,3,10,11,12,93,5,7,0,127,126,80]),([w44,w53,w74,w1,w2,w4,w57],[7,8,5,14,3,15,12,19,9,10,20,0,82,97,133,95]),([w157,w53,w74,w1,w2,w4,w57],[10,5,8,14,11,31,15,3,23,24,19,1,12,20,6,0,81,96]),([w53,w10,w1,w2,w4,w57,w96],[10,6,14,8,11,17,3,12,15,19,5,31,43,13,33,0,87,96]),([w573,w204,w0,w1,w2,w4,w57],[3,2,11,17,34,7,4,8,1,18,100,78]),([w223,w29,w0,w1,w2,w57,w194],[10,11,1,12,25,15,6,3,8,23,0,100,147]),([w0,w574,w1,w2,w4,w57],[8,10,13,17,19,38,11,2,5,60,111,83,82])]
noncomputable def s10_G6x33:=[([w29,w45,w0,w2,w4,w57,w96],[10,11,6,8,15,13,12,3,32,33,0,83,76]),([w44,w157,w0,w1,w35,w4,w57],[5,10,11,6,3,8,23,12,27,31,81,82,76]),([w36,w356,w1,w2,w4,w57],[3,8,18,17,4,1,14,13,20,10,81,0,125,82]),([w36,w400,w1,w2,w4,w57],[3,7,10,17,8,11,1,15,13,5,20,9,24,81,128,96,93]),([w36,w353,w1,w2,w4,w57],[3,7,10,17,8,2,1,11,13,20,24,12,81,0,125]),([w53,w0,w126,w1,w2,w57,w351],[10,11,31,6,32,1,3,7,24,135,0,83,133,93,82,81]),([w53,w0,w126,w1,w2,w57,w397],[10,11,31,32,6,23,1,3,7,24,135,0,83,93,82,81,134]),([w0,w126,w1,w2,w57,w351],[1,3,10,11,12,15,7,93,5,135,0,133,80]),([w0,w126,w1,w2,w57,w397],[1,3,10,11,12,6,8,14,23,5,7,29,93,135,0]),([w44,w0,w1,w55,w2,w4,w57],[5,7,8,19,6,9,2,12,0,142,81,78,102,95]),([w157,w0,w1,w55,w2,w4,w57],[3,5,10,6,8,11,9,23,1,31,2,0,81,96,78,106]),([w97,w0,w1,w55,w2,w4,w57],[5,7,8,19,6,9,10,2,0,142,102,88,99]),([w204,w0,w2,w4,w57,w96],[3,10,17,12,11,34,1,15,13,4,7,100,0,151,82]),([w29,w491,w0,w1,w2,w4,w96],[2,49,39,6,7,12,18,96,0,117,81,100]),([w44,w141,w0,w1,w2,w4,w57],[7,8,34,14,12,2,5,13,3,4,0,145,100,82,86]),([w192,w1,w2,w4,w57,w96],[2,3,10,34,17,11,13,38,22,96,0,116,82]),([w0,w171,w1,w2,w4,w57,w96],[10,34,2,17,8,12,11,15,1,3,7,46,33,43,60,96,83,78]),([w157,w141,w0,w1,w2,w4,w57],[5,10,11,34,1,2,8,32,15,23,3,12,81,80,132])]
noncomputable def s10_G6x34:=[([w84,w45,w0,w1,w4,w114,w57],[7,8,1,14,17,13,9,11,16,19,0,84,77,81,83,100,89]),([w157,w45,w0,w35,w2,w4,w57],[5,10,6,11,8,23,31,2,3,12,81,0,82,101]),([w387,w45,w0,w1,w2,w4,w57],[6,8,10,23,2,11,1,3,16,29,32,0,84,81,96,82]),([w98,w0,w1,w2,w4,w57,w96],[10,11,3,6,17,8,38,20,13,60,1,2,12,0,82,80,101,81]),([w387,w0,w1,w35,w2,w4,w57],[6,8,10,23,22,11,19,32,1,2,31,16,29,0,82,81]),([w575,w0,w1,w93,w2,w4,w57],[8,18,3,1,20,13,17,4,10,11,24,38,0,81,96]),([w474,w0,w1,w93,w2,w4,w57],[10,11,1,3,13,20,8,7,17,18,24,32,0,81,96]),([w369,w36,w44,w0,w1,w4,w57],[10,3,11,27,20,17,5,9,18,24,1,2,0,125,100,81]),([w36,w29,w0,w2,w4,w57,w96],[10,11,1,8,3,12,6,13,20,24,55,43,0,100,76,128]),([w0,w126,w1,w2,w4,w57,w96],[3,10,11,12,8,15,1,13,33,83,0,135,76]),([w387,w53,w0,w1,w2,w4,w57],[6,8,10,23,22,11,14,32,31,24,29,0,84,96,82,81,101,93]),([w402,w0,w1,w55,w2,w4,w57],[3,5,10,6,8,11,9,23,1,31,2,0,81,96,78,99]),([w405,w74,w0,w1,w2,w4,w57],[8,10,13,11,9,5,19,38,36,2,17,0,104,81]),([w74,w353,w1,w2,w4,w57],[8,7,10,19,13,14,38,11,81,104,0,96,111]),([w204,w0,w1,w2,w4,w57,w96],[3,2,10,17,34,11,7,96,151]),([w0,w1,w132,w2,w4,w57,w96],[3,10,17,34,11,8,13,7,19,37,26,43,12,65,0,96,78,82,76]),([w0,w1,w132,w2,w4,w57,w257],[3,10,17,34,11,8,13,26,7,19,37,43,15,0,93,116,82]),([w192,w0,w1,w2,w4,w57,w96],[10,17,11,13,12,5,7,0,96,116,82,83]),([w5,w29,w0,w1,w2,w57,w194],[10,2,19,11,6,1,8,96,0,157,147])]
noncomputable def s10_G6x35:=[([w10,w45,w1,w2,w4,w57,w96],[10,17,34,2,8,11,13,15,3,19,1,5,20,12,0,87]),([w0,w1,w296,w35,w2,w4,w57],[5,8,10,22,3,11,12,17,30,33,0,102,83,81,82,101]),([w0,w1,w93,w2,w4,w57,w96],[10,20,11,13,17,12,5,7,33,0,127,93,83]),([w283,w0,w1,w132,w2,w4,w57],[3,10,17,34,8,11,13,26,0,7,19,37,43,1,2,82,96,78,126]),([w354,w10,w0,w1,w4,w57],[13,22,8,17,19,34,96,0,82,100,81]),([w10,w491,w0,w1,w2,w4,w96],[10,13,11,12,22,17,34,3,8,18,33,39,82,100,81,109]),([w157,w0,w1,w25,w2,w4,w57],[10,17,11,23,1,9,8,12,81,82,76]),([w369,w29,w0,w171,w1,w2,w57],[10,1,12,8,11,34,22,4,14,7,6,5,0,93,117,133]),([w0,w1,w296,w418,w2,w4,w57],[5,6,8,22,10,3,11,12,33,9,0,83,126,82])]
noncomputable def s10_G6x36:=[([w36,w0,w1,w2,w4,w57,w96],[6,10,11,17,3,8,13,1,12,0,81,82,76,78,80]),([w45,w0,w35,w2,w4,w57,w96],[5,6,10,11,8,2,3,9,33,81,0,82,101]),([w45,w35,w2,w4,w57,w96],[5,6,10,11,15,3,20,7,9,40,83,0,91]),([w44,w10,w45,w1,w2,w4,w57],[7,8,17,34,15,14,13,19,5,10,20,82]),([w157,w10,w45,w1,w2,w4,w57],[10,17,2,34,8,11,1,15,3,19,27,5,13,20,9,0,87,86]),([w44,w45,w0,w1,w4,w62,w57],[7,8,14,17,27,0,3,9,11,26,84,81,100,77,83]),([w36,w0,w35,w2,w4,w57,w96],[6,10,11,8,17,81,82,76,101,103]),([w44,w0,w1,w35,w4,w62,w57],[7,8,3,17,10,12,20,9,11,13,2,31,0,101,96,82,81]),([w36,w53,w0,w2,w4,w57,w96],[6,10,11,8,17,13,1,3,0,81,82,83,128,132,137]),([w36,w44,w356,w1,w4,w57],[6,17,8,18,3,14,10,27,20,4,9,11,24,1,0,81,125]),([w44,w53,w0,w1,w4,w62,w57],[7,8,14,17,12,9,3,11,24,13,31,0,132,100,82,81,83]),([w74,w0,w55,w2,w4,w57,w96],[10,8,9,13,11,38,3,5,6,36,20,0,81,106,76]),([w165,w0,w2,w4,w57,w96],[3,2,10,23,11,17,38,13,1,7,83,138,80]),([w74,w0,w1,w2,w345,w57,w96],[10,12,5,36,17,34,46,4,23,3,0,96,81]),([w10,w356,w1,w2,w4,w57],[8,13,22,17,34,14,100,5,82,0]),([w10,w353,w1,w2,w4,w57],[7,10,13,38,8,19,11,34,22,0,111,81,96,82,109]),([w10,w400,w1,w2,w4,w57],[7,9,10,8,3,26,15,96,5,93,0,100,82]),([w170,w0,w1,w2,w4,w57,w96],[10,17,11,23,12,8,13,20,1,33,81,83,78]),([w294,w0,w1,w2,w4,w57,w96],[10,17,11,23,13,3,7,12,83,0,96,78]),([w157,w0,w171,w1,w2,w4,w57],[10,34,2,4,1,8,9,15,3,7,11,12,17,46,5,61,0,80,133,84,76]),([w29,w390,w0,w1,w2,w57],[2,8,22,10,3,11,1,12,34,23,0,96,93,81]),([w387,w0,w576,w1,w2,w4,w57],[6,8,10,1,11,22,23,32,4,2,29,9,93,78,79,81])]
noncomputable def s10_G6x37:=[([w10,w84,w45,w1,w2,w4,w57],[7,8,17,34,13,5,4,20,82,99,77,84]),([w10,w355,w45,w1,w2,w4,w57],[10,1,13,11,6,8,15,14,19,17,9,3,20,42,0,81,96,86]),([w577,w0,w1,w2,w4,w57],[1,3,2,5,8,10,22,12,11,17,30,83,86,77,78,76,81]),([w369,w0,w1,w35,w52,w4,w57],[10,3,5,8,11,31,20,33,17,6,7,12,16,1,2,30,0,82,96,78,81]),([w5,w0,w35,w2,w4,w57,w96],[10,11,3,8,17,23,12,31,6,32,33,0,81,76,103]),([w369,w36,w0,w1,w52,w4,w57],[10,3,1,11,20,8,17,5,6,13,18,26,62,2,22,30,31,0,81,96,121,78]),([w36,w0,w9,w2,w4,w57,w96],[10,11,3,8,17,23,20,12,2,6,24,26,0,81,100,125,137]),([w53,w0,w1,w41,w4,w57,w351],[11,6,32,23,1,3,7,24,132,0,83,96,82,81]),([w0,w1,w2,w91,w57,w96],[5,6,10,14,11,15,13,8,38,100,76,81,82]),([w491,w0,w126,w1,w2,w57],[1,5,6,10,12,11,3,81,82,0,93]),([w333,w0,w126,w1,w2,w57],[1,6,10,11,12,17,7,31,22,14,81,82,0,88]),([w157,w53,w10,w1,w2,w4,w57],[10,6,14,8,11,3,31,15,17,19,1,5,12,9,0,87,96,133]),([w74,w0,w1,w148,w4,w57,w96],[11,3,5,12,13,6,0,104,96,81,82]),([w354,w74,w0,w1,w4,w57],[1,8,10,9,11,5,19,23,6,96,81,78]),([w0,w102,w1,w2,w4,w57],[3,8,12,17,14,13,100,143,0,104,76]),([w44,w74,w0,w102,w1,w4,w57],[7,8,9,3,12,13,17,31,0,100,104,81,82]),([w0,w1,w2,w4,w578,w57],[10,17,15,12,11,19,34,93,82,0,109,81]),([w0,w560,w2,w4,w57,w96],[5,10,15,34,11,38,8,13,2,100,76,81,82]),([w333,w223,w10,w1,w2,w57],[10,13,11,3,17,23,37,50,36,100,82,81]),([w172,w241,w0,w1,w2,w4],[5,49,12,22,6,18,96,11,0,112,100,78,82]),([w333,w157,w0,w1,w52,w4],[17,10,11,15,1,31,7,22,18,96,81,78]),([w333,w29,w157,w0,w1,w2,w4],[15,6,8,7,1,32,22,18,96,0,117,93,81]),([w579,w0,w1,w52,w4,w57],[5,6,1,11,31,96,81,0,78]),([w0,w1,w25,w2,w4,w57,w96],[6,10,11,12,8,20,17,1,13,33,81,76,82]),([w0,w510,w1,w2,w4,w57,w96],[6,10,11,13,8,12,17,81,82,96]),([w369,w29,w141,w0,w1,w2,w57],[10,1,12,11,8,22,34,15,7,17,23,93,81,86,145]),([w172,w229,w0,w1,w2,w4],[1,9,5,17,3,6,96,11,100,112,82])]
noncomputable def s10_G6x38:=[([w44,w129,w0,w1,w2,w4,w57],[2,8,3,22,6,13,34,14,88,78,75,76,86]),([w354,w45,w0,w1,w4,w57],[6,7,8,10,1,14,11,13,9,16,19,81,84,0,96,93]),([w0,w117,w1,w2,w4,w57],[1,6,8,10,15,11,12,14,23,27,39,83,0,96,78,81,93]),([w354,w0,w1,w35,w4,w57],[6,7,10,11,12,20,31,17,22,1,2,16,81,82]),([w369,w29,w0,w1,w35,w2,w57],[10,8,22,6,11,3,38,5,17,32,1,7,16,34,2,23,81,102]),([w0,w1,w557,w35,w2,w4,w57],[5,6,8,22,3,38,2,16,1,101,81,88,82]),([w83,w0,w1,w2,w4,w57,w96],[10,3,5,6,8,11,12,1,2,17,13,33,0,81,106,96]),([w44,w0,w1,w93,w2,w4,w57],[7,8,20,17,13,12,5,10,0,88,127,96]),([w369,w36,w29,w0,w1,w2,w57],[10,8,3,6,11,22,1,17,5,18,24,34,12,2,23,0,126,81,100,117]),([w0,w126,w1,w382,w2,w57],[3,5,6,12,15,8,38,10,93,82,83]),([w0,w1,w55,w2,w4,w57,w96],[3,5,6,10,8,11,9,2,12,0,81,96,106]),([w0,w55,w2,w4,w57,w96],[3,5,6,10,38,11,8,9,13,20,0,106,81,80,88]),([w0,w1,w55,w2,w4,w57,w122],[3,5,6,10,8,11,9,31,15,0,81,93,123]),([w74,w0,w102,w1,w2,w4,w57],[8,9,3,5,12,13,17,100,143,104,82]),([w0,w580,w1,w2,w4,w57],[1,3,5,8,10,9,15,23,96,61,93,81,100,78]),([w0,w1,w188,w2,w4,w57,w96],[3,2,5,6,10,11,38,7,100,78]),([w10,w0,w574,w1,w2,w4,w57],[8,10,13,38,22,11,17,19,37,2,5,111,82]),([w413,w0,w1,w52,w4,w57],[7,17,8,10,11,1,31,96,9,81]),([w0,w1,w363,w4,w57],[1,3,5,8,10,11,33,17,22,96,30,0,83,78]),([w112,w0,w1,w2,w4,w57,w96],[5,6,10,11,13,0,96,123,81,83,106]),([w141,w0,w1,w2,w4,w57,w96],[5,10,34,11,2,12,8,15,13,1,3,33,81,78,83])]
noncomputable def s10_G6x39:=[([w45,w74,w1,w2,w4,w57,w96],[10,5,15,8,11,13,19,14,23,1,6,12,0,81,96]),([w44,w29,w45,w0,w2,w4,w57],[7,8,6,13,14,2,12,34,1,3,9,22,38,0,76,82,86,88]),([w0,w1,w2,w581,w4,w57],[1,2,3,5,6,8,13,38,83,84,120,81,86,93]),([w0,w1,w82,w2,w4,w57,w96],[3,10,5,8,38,11,20,23,6,1,12,58,0,81,96,106,82]),([w36,w0,w1,w582,w4,w57],[7,10,17,8,11,1,3,13,20,2,9,24,81,125,96,93]),([w0,w126,w70,w1,w2,w57],[1,5,6,10,15,12,11,93,82,76]),([w44,w0,w126,w1,w2,w4,w57],[3,7,8,14,12,9,10,135,82,93,133]),([w53,w74,w1,w2,w4,w57,w96],[10,5,8,14,11,12,15,3,23,19,31,20,6,13,33,48,0,81,96]),([w165,w74,w0,w2,w4,w57,w96],[10,8,5,9,11,13,38,36,17,2,0,81,93,138,106]),([w74,w0,w1,w2,w115,w57,w96],[10,3,11,34,5,23,13,17,12,48,0,96,81,83]),([w44,w0,w1,w132,w2,w4,w57],[3,7,8,17,34,13,19,10,37,82,0,78,76]),([w157,w0,w1,w132,w2,w4,w57],[3,10,17,11,34,8,26,7,13,19,37,1,27,69,0,96,78,82,126,76]),([w583,w0,w1,w132,w2,w4,w57],[3,7,8,17,34,13,19,11,37,2,82,0,78]),([w10,w0,w584,w1,w2,w4,w96],[10,13,11,12,22,8,3,17,34,5,7,33,39,100,82,78]),([w354,w0,w9,w1,w4,w57],[7,8,10,49,20,1,11,12,6,96,81,78]),([w44,w413,w0,w1,w4,w57],[7,8,17,11,12,9,13,100,81,94]),([w112,w1,w2,w4,w57,w96],[2,3,5,6,10,11,13,96,0,123,81])]
noncomputable def s10_G6x40:=[([w333,w129,w0,w1,w2,w4,w57],[1,10,11,13,15,7,22,32,8,5,93,86,78,96]),([w10,w45,w1,w382,w2,w4,w57],[1,17,2,3,13,19,34,8,6,5,10,15,20,0,82,77,87]),([w45,w585,w1,w2,w4,w57],[2,7,8,4,1,3,11,81,84,0,86,82]),([w45,w579,w1,w2,w4,w57],[6,7,8,14,1,81,3,9,84,0,86,96]),([w586,w0,w1,w2,w4,w57],[3,8,31,17,38,81,16,101,82,103,93,96]),([w44,w0,w126,w1,w2,w57],[3,6,7,8,14,17,9,10,135,82,0,88]),([w157,w0,w126,w1,w2,w57],[3,5,10,6,11,15,1,8,9,23,39,93,76,82,81,135]),([w53,w585,w1,w2,w4,w57],[7,8,38,9,3,82,1,19,132,81,96]),([w53,w579,w1,w2,w4,w57],[7,10,8,31,14,24,19,11,81,132,96,82,84,101]),([w29,w0,w587,w1,w2,w4,w57],[2,8,21,22,6,34,100,88,82,81]),([w491,w0,w1,w132,w2,w4,w57],[10,17,34,13,11,19,7,26,0,3,37,2,82,80,78]),([w333,w0,w1,w132,w2,w4,w57],[10,17,11,13,34,26,19,0,82,81,96,78]),([w29,w354,w0,w1,w4,w57],[2,7,10,49,8,11,1,6,12,22,96,81,82,100])]
noncomputable def s10_G6x41:=[([w51,w0,w1,w93,w2,w4,w57],[7,13,38,8,10,20,4,18,5,11,88,126,78,82]),([w333,w0,w1,w93,w2,w4,w57],[1,10,11,13,3,7,17,32,22,8,81,93,96]),([w36,w44,w157,w0,w1,w4,w57],[6,10,11,3,17,8,23,9,1,0,81,125,76,100]),([w44,w105,w0,w1,w4,w57],[5,7,8,14,17,12,9,0,24,132,76,82,100,81]),([w0,w1,w132,w382,w2,w4,w57],[3,17,13,34,19,8,26,6,10,37,2,0,82,78,80]),([w0,w588,w1,w2,w4,w57],[1,3,7,8,10,17,9,11,15,81,122,80,76,88]),([w29,w0,w1,w52,w4,w57,w194],[2,3,10,11,33,22,19,12,23,96,88]),([w44,w0,w1,w296,w4,w57],[3,14,5,8,22,6,10,11,12,17,83,0,95,96,82,81]),([w192,w1,w2,w4,w57,w589],[10,34,9,11,17,3,15,100,116,0,82,87]),([w0,w1,w2,w590,w4,w57],[1,2,10,3,38,96,93,117,147,81,82])]
noncomputable def s10_G6x42:=[([w333,w10,w45,w1,w2,w4,w57],[10,1,6,11,17,13,22,2,16,0,82,111,93,81,87]),([w45,w413,w1,w2,w4,w57],[5,7,8,1,3,13,17,21,9,16,81,83,86,77,84]),([w0,w126,w1,w2,w4,w57,w276],[3,10,12,11,31,15,7,83,135]),([w53,w413,w1,w2,w4,w57],[5,7,10,8,12,31,11,21,17,1,83,96,82,132,102]),([w0,w1,w2,w373,w4,w57],[3,8,13,17,100,5,82,0,93,111,83]),([w353,w0,w1,w52,w4,w57],[6,8,7,10,33,26,2,11,81,0,78,155,96,88]),([w400,w0,w1,w52,w4,w57],[5,6,8,1,10,11,31,9,96,81]),([w410,w29,w0,w1,w2,w4,w57],[7,10,3,1,22,32,12,100,0,93,81,117,118]),([w591,w29,w0,w1,w2,w4,w57],[10,3,1,12,100,0,93,117,81,147,118,82])]
noncomputable def s10_G6x43:=[([w0,w1,w2,w4,w216,w57,w395],[1,10,11,13,15,6,7,16,3,36,83,0,84]),([w333,w0,w126,w1,w2,w4,w57],[1,10,11,31,7,15,22,12,93,133,82]),([w333,w204,w0,w1,w2,w4,w57],[10,17,34,3,15,11,0,100,151,82,93]),([w44,w0,w1,w393,w4,w57],[2,5,8,6,10,49,11,100,81,96]),([w0,w171,w1,w332,w2,w4,w57],[1,10,34,12,15,17,4,7,11,5,0,93,117,82]),([w172,w29,w0,w1,w2,w193],[3,15,1,5,8,12,17,11,22,96,0,117,118,112])]
noncomputable def s10_G6x44:=[([w45,w0,w1,w52,w4,w57,w351],[6,8,23,22,10,11,1,26,3,7,13,16,31,0,83,82,81,78]),([w0,w1,w35,w52,w4,w57,w351],[10,11,3,31,6,8,23,5,7,12,20,16,33,1,2,29,0,81,82,78,96]),([w36,w354,w0,w1,w4,w57],[6,7,10,8,11,17,1,20,13,49,2,9,24,81,128,78,96,93]),([w36,w0,w1,w52,w4,w57,w351],[10,11,1,3,6,8,26,20,13,17,18,62,2,22,29,31,0,96,81,78,82]),([w53,w354,w0,w1,w4,w57],[6,7,10,12,14,11,31,17,22,1,24,19,81,0,82,96,78,93]),([w53,w0,w1,w52,w4,w57,w351],[6,15,10,11,31,33,3,7,12,62,23,0,83,84,96,82,81]),([w44,w377,w0,w1,w4,w57],[3,14,7,8,17,34,13,12,10,100,0,82,76,75]),([w172,w222,w0,w1,w2,w4],[3,5,8,13,17,96,11,0,112,100,78])]
noncomputable def s10_G6x45:=[([w36,w0,w1,w382,w2,w4,w57],[5,6,1,3,20,8,13,17,10,2,0,82,78,81,80]),([w44,w356,w1,w35,w4,w57],[6,7,8,3,10,12,14,20,9,4,13,2,81,0,101,82,76]),([w0,w1,w592,w2,w4,w57],[3,5,7,8,12,31,17,19,16,81,102,103,82,101]),([w0,w1,w2,w91,w57,w276],[5,10,12,15,11,31,83,24,134,0,82]),([w53,w74,w70,w1,w2,w4,w57],[10,5,12,31,11,15,23,19,1,3,20,0,82,83,96]),([w53,w77,w74,w1,w2,w4,w57],[7,8,5,12,3,31,19,38,1,10,15,20,82,96]),([w0,w1,w2,w379,w4,w57],[1,3,5,6,8,9,96,28,0,104,93,81]),([w0,w584,w1,w132,w2,w4,w57],[3,10,17,34,13,11,37,2,0,93,82,111]),([w0,w1,w393,w52,w4,w57],[2,5,6,8,49,10,11,12,96,81,78]),([w0,w1,w359,w52,w4,w57],[3,6,7,15,8,10,11,31,81,78,0,154,88,94]),([w369,w29,w0,w1,w52,w57],[2,3,8,10,22,6,11,1,33,5,17,7,12,23,0,96,81,83]),([w44,w400,w0,w1,w4,w57],[5,8,6,10,11,9,27,100,81,96]),([w170,w0,w1,w382,w2,w4,w57],[1,17,20,23,38,8,10,44,2,0,153,144,81,80,126])]
noncomputable def s10_G6x46:=[([w10,w45,w491,w1,w2,w4,w57],[10,1,6,7,13,11,22,15,20,0,81,82,111,93,87]),([w0,w1,w593,w2,w4,w57],[3,7,8,31,38,82,16,101,81]),([w0,w1,w594,w2,w4,w57],[1,6,7,8,11,31,81,101,102,82]),([w0,w1,w55,w382,w2,w4,w57],[3,5,6,9,19,8,1,10,2,0,142,106,81,96]),([w165,w77,w0,w1,w2,w4,w57],[3,2,5,7,8,9,10,143,88,104,96]),([w74,w0,w1,w52,w4,w57,w167],[1,10,11,31,3,5,6,7,96,0,104]),([w44,w356,w74,w1,w4,w57],[7,8,3,9,14,10,12,4,13,6,11,1,100,81]),([w0,w1,w2,w4,w595,w57],[5,10,12,25,34,4,2,13,96,109,82]),([w0,w1,w296,w52,w4,w57],[3,5,8,10,22,11,33,17,30,12,96,83,0,76,78,82,81]),([w44,w596,w0,w1,w4,w57],[7,8,17,23,12,9,13,57,100,81,0,94]),([w44,w0,w1,w109,w4,w57],[3,14,7,17,8,12,100,26,0,81,122,76,82]),([w170,w15,w0,w1,w2,w4,w57],[1,8,17,12,23,18,20,44,88,81,122]),([w0,w1,w2,w4,w597,w57],[1,8,10,17,15,11,23,2,32,96,76,81,82]),([w0,w1,w2,w598,w4,w57],[1,3,6,8,4,23,38,11,83,28,122,93,82,81]),([w141,w0,w1,w382,w2,w4,w57],[1,5,6,12,2,8,38,3,10,15,0,145,78,81,80]),([w0,w1,w296,w372,w4,w57],[3,5,6,8,22,10,11,12,96,0,83,100,82])]
noncomputable def s10_G6x47:=[([w45,w74,w1,w382,w2,w4,w57],[1,3,2,5,19,13,8,6,9,10,15,23,0,97,81,96,86]),([w36,w157,w0,w1,w52,w4,w57],[6,10,11,3,17,8,23,31,81,82,76,125,78,96]),([w53,w74,w1,w2,w4,w57,w276],[10,5,12,31,14,4,23,3,13,19,21,0,132,82]),([w53,w0,w70,w1,w2,w4,w351],[10,6,11,12,15,31,32,1,24,19,7,23,83,96,93,82,78,100,81]),([w53,w381,w74,w1,w2,w4,w57],[10,5,12,31,3,11,19,23,14,1,8,15,20,2,17,81,96]),([w53,w74,w1,w382,w2,w4,w57],[5,12,3,31,14,19,15,8,38,1,10,23,20,0,82,81,133,96]),([w53,w0,w404,w1,w2,w4,w57],[6,10,11,31,14,32,24,23,29,1,19,132,0,82,133,93]),([w0,w404,w1,w2,w4,w57],[6,8,10,31,14,11,19,1,23,5,29,132,93,0,82]),([w0,w1,w393,w599,w4,w57],[2,5,6,8,49,10,11,96,81,100]),([w0,w190,w1,w2,w4,w57],[1,2,7,10,49,12,22,96,41,0,93,76,100,81,82]),([w387,w0,w1,w52,w4,w57],[2,6,8,23,19,10,11,1,29,96,0,78,82,81]),([w170,w600,w0,w1,w2,w4,w57],[1,10,11,12,17,23,8,44,0,81,93,122]),([w141,w0,w1,w332,w2,w4,w57],[1,10,34,12,5,11,15,7,0,93,117,81,145]),([w172,w189,w0,w1,w2,w4],[1,9,5,17,8,15,96,11,0,100,112])]
noncomputable def s10_G6x48:=[([w84,w45,w74,w1,w2,w4,w57],[7,8,1,5,14,19,4,0,99,97,82,86]),([w355,w45,w74,w1,w2,w4,w57],[10,1,15,23,13,11,14,19,5,6,8,9,3,0,96,81]),([w520,w0,w1,w2,w4,w57],[10,17,1,3,13,20,4,81,24,9,125,128,96,83,93]),([w263,w0,w1,w2,w4,w57],[5,7,8,1,3,17,13,19,24,81,128,126,78,121,83,102]),([w0,w126,w1,w2,w57,w276],[3,10,12,31,15,83,135,82]),([w490,w0,w1,w393,w2,w4,w57],[2,7,10,49,8,6,11,22,96,81,100]),([w29,w0,w1,w52,w4,w57,w96],[2,3,10,11,6,33,7,12,96,83,78]),([w29,w0,w1,w2,w391,w4,w57],[2,3,8,6,5,28,96,117,93,147]),([w367,w0,w1,w2,w4,w57],[5,6,8,7,38,4,13,2,10,14,3,83,0,81,96,78,88]),([w488,w0,w1,w2,w391,w4,w57],[2,3,8,6,38,34,7,28,100,83,96,78]),([w601,w0,w1,w2,w4,w57],[5,6,8,12,26,22,2,14,3,83,86,81,75,78])]
noncomputable def s10_G6x49:=[([w129,w0,w1,w2,w4,w57,w395],[1,3,10,11,13,6,15,7,83,84]),([w369,w44,w0,w1,w35,w4,w57],[10,3,5,11,12,9,17,7,13,31,83,0,101,82,81]),([w356,w74,w1,w2,w4,w57],[3,7,8,9,4,1,14,10,100,81,82]),([w400,w74,w1,w2,w4,w57],[1,8,10,9,5,23,96,6,81,93,100]),([w10,w0,w1,w392,w2,w4,w57],[10,22,8,17,3,34,12,11,5,33,0,82,100,111,83]),([w10,w0,w1,w393,w2,w4,w57],[10,22,8,17,3,34,12,11,33,0,81,82,100,111]),([w10,w0,w1,w359,w2,w4,w57],[7,10,11,9,8,3,34,22,1,15,16,31,0,81,82,96]),([w333,w29,w0,w1,w52,w4,w57],[10,11,3,7,15,22,33,17,8,12,0,96,88,78,76]),([w353,w0,w1,w2,w4,w115,w57],[8,7,10,2,6,26,11,0,81,96,115,76,117])]
noncomputable def s10_G6x50:=[([w45,w0,w1,w248,w4,w57,w351],[10,1,11,13,6,8,22,23,3,7,16,31,0,83,82,81,78,96]),([w10,w45,w1,w2,w4,w57,w395],[10,1,13,11,6,17,2,3,8,5,12,7,19,21,41,0,84]),([w45,w0,w1,w557,w2,w4,w57],[5,6,8,22,14,1,3,16,38,0,84,82,88,81]),([w356,w1,w35,w2,w4,w57],[7,8,3,12,20,14,9,1,2,81,101,82]),([w353,w1,w35,w2,w4,w57],[6,8,7,10,3,38,11,20,2,13,15,81,0,101,82]),([w400,w1,w35,w2,w4,w57],[6,8,7,10,23,11,31,3,20,15,32,1,16,2,81,103,96,93]),([w602,w0,w1,w2,w4,w57],[7,4,8,1,3,17,81,11,24,2,9,125,126,80]),([w36,w0,w1,w557,w2,w4,w57],[8,6,22,3,1,18,2,38,64,125,82,126,88,81]),([w603,w0,w1,w2,w4,w57],[7,11,8,1,19,17,81,24,125,126,80,82,84,101]),([w53,w0,w1,w557,w2,w4,w57],[5,8,6,22,14,38,3,64,132,96,82,84,81,88]),([w29,w0,w1,w39,w2,w4,w57],[2,3,7,8,6,38,34,100,81,82,78,76]),([w10,w0,w1,w52,w4,w57,w96],[10,11,3,17,34,33,22,5,12,0,96,78,83,82]),([w29,w0,w1,w393,w2,w4,w57],[2,7,10,49,8,6,11,22,96,81,100]),([w29,w0,w1,w359,w2,w4,w57],[3,7,10,15,8,11,6,32,22,31,1,0,81,79,88]),([w484,w0,w1,w359,w2,w4,w57],[3,7,10,15,8,11,6,32,31,22,1,81,115]),([w29,w0,w1,w332,w2,w4,w96],[2,3,10,8,5,7,39,96,93,76,100,78]),([w556,w0,w1,w2,w4,w57],[1,5,6,8,4,38,15,14,10,13,81,88,78,79,118,80]),([w0,w1,w2,w391,w604,w4,w57],[5,6,8,3,38,28,74,101,83,96,82,125]),([w566,w0,w1,w2,w4,w57],[1,6,5,8,7,10,32,14,15,13,81,93,78,82,79])]
noncomputable def s10_G6x51:=[([w355,w45,w0,w35,w2,w4,w57],[6,10,11,23,8,9,19,12,31,81,0,83,82]),([w368,w45,w0,w1,w2,w4,w57],[6,8,10,23,22,1,2,11,16,29,19,32,0,84,81]),([w474,w0,w1,w2,w4,w134,w57],[10,1,3,7,8,11,13,20,17,4,18,24,9,81,99,93]),([w36,w0,w1,w2,w279,w57],[7,10,17,8,11,1,3,13,20,2,9,24,81,0,128,125,96,93,99]),([w36,w44,w29,w0,w2,w4,w57],[8,3,12,6,13,18,20,1,34,22,64,82,76,88,95,126]),([w0,w1,w2,w4,w91,w57,w276],[10,12,11,31,15,24,3,83,0,134,82]),([w74,w0,w1,w364,w2,w4,w57],[8,10,12,5,23,13,17,96,0,81,93,100,82,83,78]),([w353,w0,w1,w2,w4,w345,w57],[7,8,12,4,1,17,34,11,5,2,46,109,111,82]),([w377,w0,w1,w2,w4,w57],[3,8,17,22,34,14,100,82]),([w10,w0,w1,w2,w391,w4,w57],[8,4,38,3,17,6,5,28,0,96,111,82,83]),([w605,w0,w1,w2,w4,w57],[3,7,9,10,17,11,13,22,96,8,55,81])]
noncomputable def s10_G6x52:=[([w83,w44,w0,w1,w2,w4,w57],[8,7,5,20,6,12,2,9,17,13,0,88,78,96,81,126]),([w0,w1,w41,w4,w57,w276],[3,10,12,11,31,15,83,82,132]),([w74,w0,w1,w2,w391,w4,w57],[8,38,3,5,6,0,100,150,81,104,83,93,82]),([w0,w1,w359,w2,w4,w345,w57],[7,8,10,9,11,15,34,20,4,1,3,31,0,81,82,93]),([w10,w353,w0,w1,w2,w4,w57],[7,10,13,38,8,11,34,22,81,111,109,82]),([w10,w400,w0,w1,w2,w4,w57],[7,9,10,8,26,22,5,93,96,100]),([w502,w356,w0,w1,w2,w4,w57],[7,12,8,13,14,6,34,1,11,100,81,77,78]),([w503,w353,w0,w1,w2,w4,w57],[7,10,13,38,8,11,2,6,22,81,111,79,88])]
noncomputable def s10_G6x53:=[([w36,w0,w1,w2,w4,w57,w395],[5,10,6,11,1,13,3,17,12,83,84,76]),([w84,w129,w0,w1,w2,w4,w57],[1,7,19,14,8,6,34,99,77,76,84,86,88]),([w45,w0,w35,w2,w4,w57,w395],[5,6,10,11,8,1,16,3,9,33,0,91,76]),([w45,w0,w393,w2,w4,w57],[6,5,7,8,10,1,14,11,13,12,2,9,16,19,81,0,96,83]),([w45,w0,w359,w2,w4,w57],[7,8,10,11,1,15,16,31,13,32,3,12,81,84]),([w45,w0,w52,w4,w57,w96],[5,6,10,11,15,33,3,7,12,31,83,0,84,96,114]),([w0,w1,w35,w52,w4,w57,w96],[5,6,10,11,3,8,12,31,0,81,82,76]),([w36,w0,w393,w2,w4,w57],[1,7,10,17,11,8,12,3,13,5,20,2,24,81,96,128]),([w36,w0,w359,w2,w4,w57],[1,7,10,11,8,9,3,13,20,32,24,15,81,125]),([w36,w0,w1,w52,w4,w57,w96],[6,10,11,17,3,8,1,13,33,81,82,76,78,96]),([w36,w0,w52,w4,w57,w96],[10,11,17,1,8,3,33,20,26,125,0,81,137,96,82,76]),([w405,w0,w1,w2,w4,w57],[5,8,10,19,13,11,2,38,17,60,104,83,80,76]),([w369,w44,w29,w0,w1,w57],[3,14,8,22,10,6,11,12,5,17,7,1,23,0,100,83,81]),([w0,w1,w398,w2,w4,w57],[3,7,8,4,5,6,12,20,31,10,1,81,0,78,105,93,79,76]),([w0,w1,w399,w2,w4,w57],[5,6,7,8,10,3,9,11,38,20,1,81,0,82,78,79])]
noncomputable def s10_G6x54:=[([w45,w74,w1,w2,w4,w57,w395],[10,1,5,14,13,11,3,23,8,6,12,7,19,21,36,41,0,84]),([w45,w0,w2,w391,w4,w57],[5,6,8,1,2,13,3,9,83,0,84,114,82,96,93]),([w45,w0,w296,w2,w4,w57],[5,8,10,22,1,14,11,13,12,17,2,3,9,30,83,0,86,96,82]),([w0,w1,w35,w2,w391,w4,w57],[5,6,8,3,38,28,101,0,83,103,96,81]),([w36,w44,w0,w9,w2,w4,w57],[8,18,3,20,17,5,12,13,6,9,26,64,81,88,121,76]),([w36,w0,w1,w2,w391,w4,w57],[5,8,6,3,17,38,125,83,137,82,128]),([w36,w0,w2,w391,w4,w57],[1,5,8,6,38,3,13,20,17,125,137,83,82,128,96]),([w36,w0,w1,w296,w2,w4,w57],[8,10,17,22,6,3,11,0,83,126,102,121,125,117]),([w36,w0,w296,w2,w4,w57],[5,8,10,13,11,6,12,3,22,19,17,0,126,83,82,128,96]),([w606,w0,w1,w2,w4,w57],[3,8,9,17,15,22,34,26,96,5,100,93,82,78]),([w389,w0,w1,w4,w57],[1,2,5,7,10,6,11,33,49,96,41,0,81,78,82]),([w0,w1,w359,w2,w4,w115,w57],[3,7,8,10,11,15,6,31,32,9,13,0,81,79,88]),([w112,w1,w2,w4,w57,w607],[1,5,6,10,9,11,3,15,96,123,0,81]),([w478,w400,w0,w1,w2,w4,w57],[7,9,10,11,8,13,6,96,81,84]),([w608,w0,w1,w557,w2,w4,w57],[5,8,6,22,1,2,38,7,88,132,82,79,81]),([w0,w1,w609,w2,w4,w57],[3,5,6,8,7,11,10,12,31,20,1,16,81,96,78,76,88]),([w0,w1,w610,w2,w4,w57],[3,5,7,8,10,11,31,17,20,32,1,16,81,103,82,100])]
noncomputable def s10_G6x55:=[([w36,w44,w0,w1,w2,w4,w57],[5,8,18,17,3,20,6,82,76,78,81]),([w36,w157,w0,w1,w2,w4,w57],[10,17,11,23,3,1,8,27,13,9,81,82,76,78,80]),([w44,w45,w35,w2,w4,w57],[5,7,8,15,17,3,20,16,24,91,82,0,76,77,92]),([w352,w0,w1,w2,w4,w57],[2,6,10,13,11,31,23,32,84,0,83,96,88]),([w36,w157,w0,w35,w2,w4,w57],[10,11,17,23,8,81,82,76,101,103]),([w36,w157,w53,w0,w2,w4,w57],[10,17,11,23,8,1,3,13,26,0,81,82,83,125,132]),([w172,w36,w0,w481,w1,w2,w4],[6,3,17,1,20,18,22,2,11,24,39,125,121,96,101]),([w36,w387,w0,w1,w2,w4,w57],[10,11,19,1,29,24,125,126,81,93,82,84,101]),([w74,w0,w1,w52,w4,w57,w96],[10,3,5,11,33,23,6,12,0,96,81,78,83,82]),([w44,w29,w74,w0,w1,w2,w57],[8,22,3,6,12,0,100,82,81,88,76]),([w333,w157,w10,w0,w1,w2,w4],[10,11,1,9,7,17,22,26,13,18,96,81,82]),([w29,w356,w0,w1,w2,w4,w57],[7,8,14,6,12,1,34,100,81,82,88,78,133]),([w170,w44,w0,w1,w2,w4,w57],[5,8,18,17,20,12,13,14,0,81,144,100,96]),([w170,w157,w0,w1,w2,w4,w57],[10,17,11,23,1,8,32,20,12,44,0,81,80,76,78]),([w112,w0,w1,w2,w4,w57,w607],[1,5,6,10,9,11,8,96,81,100]),([w29,w353,w0,w1,w2,w4,w57],[10,7,2,11,38,34,1,22,13,0,81,117,96,133]),([w29,w400,w0,w1,w2,w4,w57],[8,10,22,34,1,32,15,93,96,81,100,147,133])]
noncomputable def s10_G6x56:=[([w157,w0,w1,w35,w52,w4,w57],[5,6,10,11,3,8,23,33,1,9,81,82,76]),([w172,w0,w481,w1,w35,w2,w4],[6,5,3,22,20,31,18,1,2,11,16,39,0,101,82,96]),([w0,w126,w1,w2,w57,w96],[3,5,6,10,14,11,38,8,1,135,0,83,76]),([w611,w0,w1,w2,w4,w57],[3,5,7,8,38,14,34,132,82,133,76]),([w15,w0,w1,w25,w2,w4,w57],[1,7,8,17,12,23,20,25,44,81,82,76,140,122]),([w0,w171,w1,w2,w4,w57,w194],[1,10,34,12,11,22,15,4,7,55,17,23,0,93,117]),([w407,w29,w0,w1,w4,w57],[2,10,22,3,8,34,1,12,5,96,0,93,100,147])]
noncomputable def s10_G6x57:=[([w34,w36,w45,w1,w2,w4,w57],[8,18,5,1,3,13,15,20,11,16,24,0,85,81]),([w34,w36,w0,w1,w2,w4,w57],[8,18,3,1,20,13,5,11,2,82,78,88,79]),([w129,w51,w0,w1,w2,w4,w57],[8,13,38,6,22,2,34,18,11,5,88,78,82]),([w34,w45,w1,w35,w2,w4,w57],[7,8,5,34,3,16,1,11,91,0,82,77,81]),([w381,w45,w74,w1,w2,w4,w57],[10,1,3,5,13,11,19,2,23,8,9,15,14,17,0,81,96]),([w34,w36,w53,w1,w2,w4,w57],[8,18,3,20,64,15,43,5,1,11,0,82,81]),([w333,w36,w1,w2,w4,w345,w57],[10,1,6,7,17,13,20,4,5,19,0,82,109,96]),([w381,w0,w1,w55,w2,w4,w57],[3,5,10,8,9,11,23,36,31,2,0,81,93,96,104]),([w10,w74,w0,w1,w2,w57,w96],[10,8,13,11,17,34,38,5,23,9,36,37,81,82,76]),([w223,w29,w0,w1,w2,w57,w96],[10,11,25,6,15,23,12,2,3,18,17,96,83]),([w333,w192,w1,w2,w4,w57],[6,9,10,11,3,13,17,96,8,0,116,81,87]),([w600,w0,w1,w25,w2,w4,w57],[1,10,11,12,17,23,8,44,81,82,76]),([w5,w29,w0,w2,w57,w96],[3,2,10,11,17,23,6,55,59,1,58,96,0,157,76,147])]
noncomputable def s10_G6x58:=[([w0,w1,w248,w4,w57,w395],[1,3,5,6,10,11,13,15,33,7,83,84]),([w10,w45,w1,w2,w4,w57,w408],[10,1,13,11,3,17,19,34,2,22,23,0,82]),([w0,w1,w612,w2,w4,w57],[3,2,6,7,10,12,31,17,11,22,82,81,102,78,88]),([w44,w74,w0,w1,w62,w57],[7,8,3,9,5,10,13,17,0,6,11,100,105,94,104,82]),([w29,w74,w0,w1,w2,w57,w96],[10,3,6,5,11,8,12,23,1,34,46,2,13,33,0,81,83]),([w223,w10,w0,w1,w2,w57,w96],[10,11,13,8,38,5,6,23,37,17,50,3,0,100,81]),([w409,w10,w0,w1,w4,w57],[13,22,8,17,3,34,96,5,0,82,100,83]),([w591,w0,w1,w2,w308,w4,w57],[1,8,11,10,9,7,3,13,96,81,78])]
noncomputable def s10_G6x59:=[([w77,w45,w74,w1,w2,w4,w57],[7,8,1,3,5,13,19,2,9,10,34,0,97,96]),([w0,w35,w2,w4,w115,w57,w96],[10,11,3,13,6,12,8,31,20,56,58,0,76,96,103,106]),([w34,w0,w1,w93,w2,w57],[1,3,7,8,12,5,11,6,127,0,88,82]),([w34,w0,w126,w1,w2,w57],[3,7,8,15,135,11,88,82,133]),([w613,w0,w126,w1,w2,w57],[3,7,8,14,5,34,135,11,88,82]),([w53,w0,w2,w4,w115,w57,w96],[10,11,6,15,12,13,7,3,26,48,0,83,96]),([w77,w0,w1,w55,w2,w4,w57],[5,7,8,19,9,10,36,142,0,88,104,96,82]),([w0,w1,w132,w2,w4,w57,w408],[3,10,17,34,11,13,37,15,93,82,111]),([w0,w1,w614,w2,w4,w57],[1,6,7,8,10,49,12,20,11,96,81,78]),([w75,w0,w1,w2,w4,w57],[1,3,6,7,10,15,9,4,22,11,42,117,0,81,82,79]),([w0,w171,w615,w1,w2,w4,w57],[1,7,8,34,12,15,6,11,55,5,88,117]),([w353,w0,w1,w384,w4,w57],[5,6,8,13,38,2,10,11,81,78,0,83,88,96])]
noncomputable def s10_G6x60:=[([w591,w45,w1,w2,w4,w57],[2,10,17,1,3,13,4,81,16,84,0,96,83,77,82]),([w45,w0,w1,w125,w4,w57],[5,10,34,1,11,83,3,9,16,84,0,86,96]),([w0,w1,w35,w125,w4,w57],[5,8,10,22,34,11,31,3,0,1,16,101,102,83]),([w172,w36,w0,w1,w297,w2,w4],[6,1,3,17,20,18,24,7,125,96,121,83,81,103]),([w36,w0,w1,w125,w4,w57],[5,10,11,1,3,34,17,24,0,125,128,126,83,102]),([w0,w1,w2,w616,w4,w57],[3,6,8,31,14,38,132,83,82,96,93]),([w591,w53,w1,w2,w4,w57],[8,17,31,14,3,38,132,1,19,81,0,82,96,83]),([w374,w0,w1,w2,w4,w57],[5,8,10,12,14,31,11,22,17,2,7,24,30,83,0,133,82,78]),([w53,w0,w1,w125,w4,w57],[5,10,12,11,31,17,83,1,24,0,132,133,96,102]),([w44,w0,w102,w1,w4,w57],[3,14,7,17,8,9,12,13,100,0,104,81,143,105]),([w156,w0,w1,w2,w4,w57,w408],[3,10,17,34,13,15,93,111,82]),([w44,w10,w356,w0,w1,w4,w57],[8,22,13,17,34,10,82,100,81]),([w491,w0,w1,w52,w4,w96],[5,6,2,49,11,8,33,18,96,81,0,78]),([w29,w75,w0,w1,w2,w4,w57],[3,7,10,15,22,1,11,6,42,55,9,117,81,96]),([w44,w502,w356,w0,w1,w4,w57],[7,8,12,13,6,10,14,4,11,1,100,81,78]),([w44,w29,w347,w0,w1,w4,w57],[3,14,7,8,10,22,12,17,0,100,118,76]),([w0,w1,w25,w2,w4,w57,w617],[1,6,10,11,12,8,17,81,82,76]),([w0,w1,w17,w4,w57,w617],[1,3,2,10,17,11,12,23,8,96,81,76,82])]
noncomputable def s10_G6x61:=[([w36,w45,w1,w2,w4,w57,w351],[10,6,11,1,3,13,15,19,16,18,24,0,83,81,78]),([w36,w0,w1,w2,w4,w57,w351],[10,11,1,3,13,6,8,20,5,18,24,2,9,29,93,78,79,82,81]),([w53,w45,w0,w2,w4,w57,w351],[10,6,11,1,13,12,15,31,32,7,16,24,23,83,82,78,81]),([w53,w0,w1,w2,w4,w57,w351],[10,6,11,12,15,31,32,1,3,7,24,23,83,96,78,93,82,81]),([w45,w0,w35,w2,w4,w57,w351],[10,11,6,8,22,23,38,32,3,5,7,2,29,0,82,81]),([w45,w1,w35,w2,w4,w57,w351],[10,6,11,3,16,19,23,1,7,9,0,91,83,82,81]),([w36,w0,w35,w2,w4,w57,w351],[10,11,6,8,1,3,12,13,32,20,31,16,17,18,24,29,82,81,78]),([w53,w1,w35,w2,w4,w57,w351],[10,6,11,3,12,15,19,31,32,7,20,16,24,23,83,82,78,81]),([w36,w53,w0,w2,w4,w57,w351],[10,11,1,13,9,24,43,38,32,3,6,8,17,18,2,29,0]),([w36,w53,w1,w2,w4,w57,w351],[10,6,11,3,24,64,15,19,1,20,18,9,0,83,81]),([w36,w44,w0,w1,w4,w62,w57],[8,3,18,17,10,20,27,0,9,11,24,2,26,125,96,121,81]),([w165,w0,w1,w2,w4,w57,w167],[3,5,10,8,9,15,23,31,93,104,81,96]),([w74,w0,w1,w2,w345,w57,w167],[1,10,9,4,36,5,12,34,3,7,96,0,104]),([w44,w10,w377,w0,w1,w4,w57],[8,22,13,17,3,34,10,82,0,100]),([w0,w1,w618,w4,w57],[2,5,6,49,1,11,31,96,78,81]),([w333,w112,w1,w2,w4,w57],[6,9,10,15,7,11,13,22,96,8,81,0]),([w170,w0,w1,w2,w4,w57,w617],[1,10,11,12,17,23,8,20,44,93,81,122]),([w141,w0,w615,w1,w2,w4,w57],[1,7,8,34,12,15,5,11,145,117,88]),([w579,w0,w1,w619,w4,w57],[5,6,8,9,13,81,93,78]),([w0,w1,w417,w4,w57],[3,5,34,1,10,11,31,96,0,78,83])]
noncomputable def s10_G6x62:=[([w369,w36,w0,w1,w2,w4,w57],[10,1,3,11,20,13,5,8,17,6,18,24,2,9,30,0,80,81,78,82]),([w333,w45,w35,w2,w4,w57],[6,10,11,3,9,7,17,16,22,2,40,82,81,92]),([w369,w45,w0,w35,w2,w4,w57],[10,5,8,22,11,9,38,17,3,6,7,2,30,0,82,81]),([w45,w74,w1,w2,w4,w57,w167],[10,1,19,5,13,11,15,23,8,2,6,9,0,96,81]),([w10,w45,w584,w1,w2,w4,w57],[10,1,17,34,3,13,19,11,5,15,22,20,0,82,87]),([w369,w36,w0,w35,w2,w4,w57],[10,11,8,17,1,3,12,20,31,13,6,16,18,24,30,0,82,81,78]),([w620,w0,w1,w2,w4,w57],[6,7,10,12,20,11,31,17,22,3,16,82,81,102,88]),([w369,w36,w53,w0,w2,w4,w57],[10,8,17,11,1,9,24,38,13,43,3,6,18,2,30,0,82,81]),([w369,w0,w126,w1,w2,w57],[1,3,10,12,17,8,11,22,7,6,93,0,83,135,82,79,78,81]),([w0,w70,w1,w2,w4,w276],[5,6,10,12,14,31,24,83,0,132,82,136]),([w53,w74,w1,w2,w4,w57,w167],[10,5,31,3,24,8,11,19,23,15,1,14,6,0,81,96]),([w0,w1,w148,w4,w57,w167],[1,3,5,10,12,96,7,0,104,93]),([w74,w0,w1,w2,w115,w57,w167],[10,3,9,11,5,13,34,7,0,96,93,104]),([w333,w170,w1,w2,w4,w57],[1,3,10,17,11,7,20,32,13,22,8,81,153,96,88]),([w44,w29,w0,w1,w62,w57],[3,14,8,22,6,10,12,17,0,11,5,100,94,81]),([w29,w413,w0,w1,w2,w57],[8,22,10,11,1,17,23,3,34,12,0,81,100,118,76])]
noncomputable def s10_G6x63:=[([w369,w129,w0,w1,w2,w57],[1,2,3,10,12,17,8,22,6,11,34,7,23,93,83,86,78,81]),([w44,w0,w79,w1,w4,w57],[5,7,14,6,8,27,17,0,84,82,76,100]),([w172,w45,w0,w1,w2,w193,w4],[5,1,14,13,15,17,8,3,11,16,9,22,96,84,77,112,88]),([w621,w0,w1,w35,w4,w57],[6,7,10,11,12,3,31,17,22,1,2,16,81,82]),([w172,w0,w1,w35,w2,w193,w4],[5,8,17,12,25,31,2,11,16,1,22,0,101,96,82]),([w172,w36,w0,w1,w2,w193,w4],[5,1,17,8,13,25,11,24,2,9,22,0,125,96,121]),([w333,w0,w1,w2,w91,w57],[6,10,31,11,13,17,15,8,100,81]),([w622,w0,w126,w1,w2,w57],[1,3,10,12,5,8,11,22,17,31,7,30,83,0,135,82,93,81]),([w53,w0,w70,w1,w2,w4,w623],[10,6,11,12,15,31,32,7,24,19,23,83,99,93,82,96,81,136]),([w172,w53,w0,w1,w2,w193,w4],[5,8,12,14,31,17,15,3,11,24,1,22,0,96,132,82,112,88]),([w0,w1,w55,w2,w4,w57,w167],[3,5,6,10,8,9,11,31,15,0,81,93,104,96]),([w44,w10,w356,w1,w4,w57],[8,22,17,34,13,12,10,14,3,100,0,82,81,87]),([w333,w1,w25,w2,w4,w57],[1,10,17,11,23,9,7,20,12,22,2,81,82,88]),([w44,w29,w356,w0,w1,w4,w57],[7,8,6,14,10,12,4,11,1,0,81,100,118,78,76]),([w141,w0,w1,w2,w4,w57,w194],[1,10,11,12,34,22,23,15,7,29,93,117,81,86])]
noncomputable def s10_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s10_G6x0) (BL s10_G6x1)) (BN (BL s10_G6x2) (BL s10_G6x3))) (BN (BN (BL s10_G6x4) (BL s10_G6x5)) (BN (BL s10_G6x6) (BL s10_G6x7)))) (BN (BN (BN (BL s10_G6x8) (BL s10_G6x9)) (BN (BL s10_G6x10) (BL s10_G6x11))) (BN (BN (BL s10_G6x12) (BL s10_G6x13)) (BN (BL s10_G6x14) (BL s10_G6x15))))) (BN (BN (BN (BN (BL s10_G6x16) (BL s10_G6x17)) (BN (BL s10_G6x18) (BL s10_G6x19))) (BN (BN (BL s10_G6x20) (BL s10_G6x21)) (BN (BL s10_G6x22) (BL s10_G6x23)))) (BN (BN (BN (BL s10_G6x24) (BL s10_G6x25)) (BN (BL s10_G6x26) (BL s10_G6x27))) (BN (BN (BL s10_G6x28) (BL s10_G6x29)) (BN (BL s10_G6x30) (BL s10_G6x31)))))) (BN (BN (BN (BN (BN (BL s10_G6x32) (BL s10_G6x33)) (BN (BL s10_G6x34) (BL s10_G6x35))) (BN (BN (BL s10_G6x36) (BL s10_G6x37)) (BN (BL s10_G6x38) (BL s10_G6x39)))) (BN (BN (BN (BL s10_G6x40) (BL s10_G6x41)) (BN (BL s10_G6x42) (BL s10_G6x43))) (BN (BN (BL s10_G6x44) (BL s10_G6x45)) (BN (BL s10_G6x46) (BL s10_G6x47))))) (BN (BN (BN (BN (BL s10_G6x48) (BL s10_G6x49)) (BN (BL s10_G6x50) (BL s10_G6x51))) (BN (BN (BL s10_G6x52) (BL s10_G6x53)) (BN (BL s10_G6x54) (BL s10_G6x55)))) (BN (BN (BN (BL s10_G6x56) (BL s10_G6x57)) (BN (BL s10_G6x58) (BL s10_G6x59))) (BN (BN (BL s10_G6x60) (BL s10_G6x61)) (BN (BL s10_G6x62) (BL s10_G6x63)))))))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x6 : K true s10_T s10_t 5 s10_D5 s10_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x7 : K true s10_T s10_t 5 s10_D5 s10_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x8 : K true s10_T s10_t 5 s10_D5 s10_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x9 : K true s10_T s10_t 5 s10_D5 s10_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x10 : K true s10_T s10_t 5 s10_D5 s10_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x11 : K true s10_T s10_t 5 s10_D5 s10_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x12 : K true s10_T s10_t 5 s10_D5 s10_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x13 : K true s10_T s10_t 5 s10_D5 s10_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x14 : K true s10_T s10_t 5 s10_D5 s10_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x15 : K true s10_T s10_t 5 s10_D5 s10_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x16 : K true s10_T s10_t 5 s10_D5 s10_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x17 : K true s10_T s10_t 5 s10_D5 s10_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x18 : K true s10_T s10_t 5 s10_D5 s10_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x19 : K true s10_T s10_t 5 s10_D5 s10_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x20 : K true s10_T s10_t 5 s10_D5 s10_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x21 : K true s10_T s10_t 5 s10_D5 s10_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x22 : K true s10_T s10_t 5 s10_D5 s10_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x23 : K true s10_T s10_t 5 s10_D5 s10_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x24 : K true s10_T s10_t 5 s10_D5 s10_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x25 : K true s10_T s10_t 5 s10_D5 s10_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x26 : K true s10_T s10_t 5 s10_D5 s10_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x27 : K true s10_T s10_t 5 s10_D5 s10_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x28 : K true s10_T s10_t 5 s10_D5 s10_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x29 : K true s10_T s10_t 5 s10_D5 s10_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x30 : K true s10_T s10_t 5 s10_D5 s10_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x31 : K true s10_T s10_t 5 s10_D5 s10_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x32 : K true s10_T s10_t 5 s10_D5 s10_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x33 : K true s10_T s10_t 5 s10_D5 s10_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x34 : K true s10_T s10_t 5 s10_D5 s10_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x35 : K true s10_T s10_t 5 s10_D5 s10_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x36 : K true s10_T s10_t 5 s10_D5 s10_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x37 : K true s10_T s10_t 5 s10_D5 s10_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x38 : K true s10_T s10_t 5 s10_D5 s10_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x39 : K true s10_T s10_t 5 s10_D5 s10_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x40 : K true s10_T s10_t 5 s10_D5 s10_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x41 : K true s10_T s10_t 5 s10_D5 s10_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x42 : K true s10_T s10_t 5 s10_D5 s10_G6x42 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x43 : K true s10_T s10_t 5 s10_D5 s10_G6x43 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x44 : K true s10_T s10_t 5 s10_D5 s10_G6x44 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x45 : K true s10_T s10_t 5 s10_D5 s10_G6x45 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x46 : K true s10_T s10_t 5 s10_D5 s10_G6x46 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x47 : K true s10_T s10_t 5 s10_D5 s10_G6x47 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x48 : K true s10_T s10_t 5 s10_D5 s10_G6x48 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x49 : K true s10_T s10_t 5 s10_D5 s10_G6x49 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x50 : K true s10_T s10_t 5 s10_D5 s10_G6x50 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x51 : K true s10_T s10_t 5 s10_D5 s10_G6x51 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x52 : K true s10_T s10_t 5 s10_D5 s10_G6x52 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x53 : K true s10_T s10_t 5 s10_D5 s10_G6x53 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x54 : K true s10_T s10_t 5 s10_D5 s10_G6x54 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x55 : K true s10_T s10_t 5 s10_D5 s10_G6x55 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x56 : K true s10_T s10_t 5 s10_D5 s10_G6x56 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x57 : K true s10_T s10_t 5 s10_D5 s10_G6x57 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x58 : K true s10_T s10_t 5 s10_D5 s10_G6x58 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x59 : K true s10_T s10_t 5 s10_D5 s10_G6x59 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x60 : K true s10_T s10_t 5 s10_D5 s10_G6x60 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x61 : K true s10_T s10_t 5 s10_D5 s10_G6x61 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x62 : K true s10_T s10_t 5 s10_D5 s10_G6x62 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x63 : K true s10_T s10_t 5 s10_D5 s10_G6x63 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LL s10_B s10_W s10_I5 s10_C6x1)) (LN (LL s10_B s10_W s10_I5 s10_C6x2) (LL s10_B s10_W s10_I5 s10_C6x3))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x4) (LL s10_B s10_W s10_I5 s10_C6x5)) (LN (LL s10_B s10_W s10_I5 s10_C6x6) (LL s10_B s10_W s10_I5 s10_C6x7)))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x8) (LL s10_B s10_W s10_I5 s10_C6x9)) (LN (LL s10_B s10_W s10_I5 s10_C6x10) (LL s10_B s10_W s10_I5 s10_C6x11))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x12) (LL s10_B s10_W s10_I5 s10_C6x13)) (LN (LL s10_B s10_W s10_I5 s10_C6x14) (LL s10_B s10_W s10_I5 s10_C6x15))))) (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x16) (LL s10_B s10_W s10_I5 s10_C6x17)) (LN (LL s10_B s10_W s10_I5 s10_C6x18) (LL s10_B s10_W s10_I5 s10_C6x19))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x20) (LL s10_B s10_W s10_I5 s10_C6x21)) (LN (LL s10_B s10_W s10_I5 s10_C6x22) (LL s10_B s10_W s10_I5 s10_C6x23)))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x24) (LL s10_B s10_W s10_I5 s10_C6x25)) (LN (LL s10_B s10_W s10_I5 s10_C6x26) (LL s10_B s10_W s10_I5 s10_C6x27))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x28) (LL s10_B s10_W s10_I5 s10_C6x29)) (LN (LL s10_B s10_W s10_I5 s10_C6x30) (LL s10_B s10_W s10_I5 s10_C6x31)))))) (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x32) (LL s10_B s10_W s10_I5 s10_C6x33)) (LN (LL s10_B s10_W s10_I5 s10_C6x34) (LL s10_B s10_W s10_I5 s10_C6x35))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x36) (LL s10_B s10_W s10_I5 s10_C6x37)) (LN (LL s10_B s10_W s10_I5 s10_C6x38) (LL s10_B s10_W s10_I5 s10_C6x39)))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x40) (LL s10_B s10_W s10_I5 s10_C6x41)) (LN (LL s10_B s10_W s10_I5 s10_C6x42) (LL s10_B s10_W s10_I5 s10_C6x43))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x44) (LL s10_B s10_W s10_I5 s10_C6x45)) (LN (LL s10_B s10_W s10_I5 s10_C6x46) (LL s10_B s10_W s10_I5 s10_C6x47))))) (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x48) (LL s10_B s10_W s10_I5 s10_C6x49)) (LN (LL s10_B s10_W s10_I5 s10_C6x50) (LL s10_B s10_W s10_I5 s10_C6x51))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x52) (LL s10_B s10_W s10_I5 s10_C6x53)) (LN (LL s10_B s10_W s10_I5 s10_C6x54) (LL s10_B s10_W s10_I5 s10_C6x55)))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x56) (LL s10_B s10_W s10_I5 s10_C6x57)) (LN (LL s10_B s10_W s10_I5 s10_C6x58) (LL s10_B s10_W s10_I5 s10_C6x59))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x60) (LL s10_B s10_W s10_I5 s10_C6x61)) (LN (LL s10_B s10_W s10_I5 s10_C6x62) (LL s10_B s10_W s10_I5 s10_C6x63)))))))
noncomputable def s10_G7x0:=[([w45,w74,w0,w1,w2,w4,w57],[7,8,10,1,5,11,13,0,23,81,3,16,46,82,79,76,84,93,86,104,77,83,97,105]),([w0,w1,w82,w35,w2,w4,w57],[7,8,10,3,12,5,11,31,20,23,1,16,81,0,82,79,101,103]),([w624,w0,w1,w35,w2,w4,w57],[8,10,11,12,3,31,20,18,5,23,81,2,16,13,82,0,101,103]),([w83,w0,w1,w2,w4,w57],[8,10,1,3,5,6,12,11,20,0,2,9,17,88,81,93,78,126,121,80]),([w36,w74,w0,w1,w2,w4,w57],[8,10,18,1,5,11,3,13,19,23,0,81,24,36,82,79,93,104,125,126,121,76,128]),([w53,w74,w0,w1,w2,w4,w57],[7,10,8,5,12,31,11,23,0,81,1,3,14,24,82,79,93,83,104,105,132]),([w422,w74,w0,w1,w2,w4,w57],[8,10,12,11,13,0,81,9,36,2,17,88,93,105,76]),([w0,w1,w55,w2,w4,w57],[3,5,6,7,8,10,9,0,11,19,31,1,2,81,102,142,78,82,79,80,75]),([w165,w74,w0,w1,w2,w4,w57],[7,10,8,3,5,9,11,19,0,31,23,81,36,17,93,143,133,104,79,105,76,83]),([w625,w74,w0,w1,w2,w4,w57],[1,7,8,9,11,5,31,39,81,36,93,0,105,82,96,78]),([w444,w74,w0,w1,w2,w4,w57],[1,10,9,11,3,5,12,23,81,6,8,36,0,88,93,96,78,105]),([w74,w0,w9,w1,w2,w4,w57],[8,11,1,12,88,0,17,81,93,79,76,105,140]),([w131,w74,w0,w1,w2,w4,w57],[1,10,9,3,11,96,0,5,6,104,88,79,105]),([w74,w0,w1,w2,w4,w57],[1,7,8,10,9,11,3,5,0,100,82,104,81,79,105,76,78]),([w0,w1,w188,w2,w4,w57],[3,5,6,7,8,10,15,11,12,38,0,100,81,79,96,78,82]),([w420,w0,w1,w2,w4,w57],[1,2,7,8,10,49,23,11,100,0,82,75,78,79,76,96]),([w0,w481,w1,w52,w4,w57],[3,5,6,7,10,11,1,31,18,96,8,72,0,76,78,82]),([w112,w0,w1,w2,w4,w57],[1,5,6,7,8,10,9,11,0,13,96,81,79,100,78,76,75]),([w141,w0,w1,w2,w4,w57],[1,5,7,8,10,11,12,34,2,0,15,3,81,145,86,78,76,80,79]),([w448,w29,w0,w1,w2,w4,w57],[3,10,11,15,7,8,1,12,0,100,5,22,88,78]),([w626,w0,w1,w2,w4,w57],[1,5,6,8,7,9,14,96,25,78,0,81,75,76]),([w189,w0,w1,w2,w4,w57],[1,5,10,18,9,11,22,17,15,0,13,96,81,80,100,78,76])]
noncomputable def s10_G7x1:=[([w45,w74,w1,w2,w4,w57],[7,8,10,1,3,2,5,0,13,11,19,15,23,6,9,81,97,86,79,77]),([w223,w45,w0,w1,w2,w4,w57],[8,10,18,1,5,11,15,13,14,23,0,81,20,50,86,82,100,76,84,83,96,110]),([w74,w0,w1,w35,w2,w4,w57],[7,8,10,5,12,11,31,3,23,1,20,16,81,0,82,101,103]),([w223,w0,w1,w35,w2,w4,w57],[8,10,11,12,5,31,18,20,23,81,1,2,3,0,82,101,103]),([w0,w1,w82,w2,w4,w57],[1,3,8,10,20,5,31,11,12,0,23,82,81,93,78,79,88,80,75,102]),([w83,w36,w0,w1,w2,w4,w57],[8,10,5,6,11,18,1,3,13,20,0,17,24,12,81,121,88,125,126,93,128]),([w542,w36,w0,w1,w2,w4,w57],[8,10,11,18,5,6,1,3,13,20,0,2,9,17,24,81,96,125,126,121,99,128]),([w223,w36,w0,w1,w2,w4,w57],[8,10,11,18,1,5,20,13,23,25,0,81,2,3,37,43,126,82,99,125,110,128]),([w53,w74,w1,w2,w4,w57],[7,10,8,5,12,31,3,0,14,19,11,15,23,1,20,82,81,133,79]),([w223,w53,w0,w1,w2,w4,w57],[10,18,5,12,11,31,14,23,81,1,20,43,0,82,96,133,83,100,110,132]),([w74,w0,w1,w2,w115,w57],[7,8,10,3,9,26,11,5,6,34,0,23,13,1,17,100,81,79,96,76,82]),([w74,w0,w1,w7,w2,w4,w57],[1,7,8,9,3,5,22,96,10,34,0,100,93,105]),([w10,w0,w1,w132,w2,w4,w57],[7,10,8,11,13,3,17,34,22,0,82,37,93,126,111,76]),([w333,w212,w0,w1,w2,w4],[1,5,6,7,8,18,42,13,52,22,82,0,78,96,81]),([w112,w1,w2,w4,w57],[1,2,3,5,6,7,8,10,9,11,0,13,96,79,100]),([w255,w0,w1,w2,w4,w115,w57],[10,19,6,18,11,13,22,0,96,8,12,76,81,100]),([w29,w0,w171,w1,w2,w4,w57],[7,10,8,1,34,11,12,14,0,22,4,15,6,55,17,93,133,82,117,79,118,76]),([w172,w29,w0,w1,w2,w4,w57],[2,3,1,34,8,12,96,0,5,11,117,118,82,79])]
noncomputable def s10_G7x2:=[([w0,w9,w1,w35,w2,w4,w57],[7,8,10,3,17,11,20,23,38,32,1,2,6,16,56,81,0,100,82,88,101,102,103,122]),([w5,w0,w1,w35,w2,w4,w57],[7,10,8,3,17,11,20,23,31,9,0,6,12,13,59,81,102,82,96,101,76,124,103]),([w36,w0,w9,w1,w2,w4,w57],[8,10,18,3,20,17,11,23,1,0,2,6,24,12,44,81,100,121,88,125,126,122,128]),([w5,w36,w0,w1,w2,w4,w57],[8,10,3,17,18,20,11,23,13,26,1,2,6,9,43,55,0,81,126,121,96,124,125,128]),([w627,w0,w1,w2,w4,w57],[7,10,8,3,5,6,12,11,31,14,82,13,20,0,76,93,78,80,75]),([w53,w0,w1,w2,w91,w57],[7,10,5,6,12,15,11,31,0,82,24,13,20,76,133,83,96]),([w0,w1,w2,w91,w57],[5,6,7,8,10,31,14,13,11,15,20,0,100,82,79,76]),([w74,w0,w1,w55,w2,w4,w57],[7,8,10,3,5,9,11,19,0,31,23,81,6,36,93,142,79,104,102,105,76,82]),([w83,w74,w0,w1,w2,w4,w57],[8,10,12,11,13,0,81,6,9,36,20,88,93,105,76]),([w74,w0,w1,w148,w4,w57],[1,7,8,10,9,11,3,5,12,0,23,36,96,81,105,82,93,78]),([w423,w74,w0,w1,w2,w4,w57],[1,10,9,11,3,5,12,23,0,96,8,17,81,105,78,100]),([w0,w560,w1,w2,w4,w57],[5,8,10,25,15,34,1,11,76,100,0,82,79,81,78,121]),([w156,w0,w1,w2,w4,w57],[3,5,7,8,10,34,13,11,26,19,76,0,82,86,78,81,83,121,80]),([w29,w10,w0,w1,w2,w4,w57],[8,10,11,22,1,3,12,0,88,17,79,93,82,76]),([w0,w1,w25,w2,w4,w57],[1,6,7,8,10,23,12,11,20,0,17,82,76,102,78,80,121]),([w170,w0,w9,w1,w2,w4,w57],[8,10,18,20,1,17,11,12,23,0,81,44,93,126,144,76,122,82]),([w0,w9,w1,w7,w2,w4,w57],[7,20,8,14,1,12,22,96,17,34,93,0,100,79,82]),([w131,w0,w9,w1,w2,w4,w57],[10,20,1,11,12,2,96,6,17,0,122,88,79,140]),([w0,w510,w1,w2,w4,w57],[6,7,8,10,13,23,11,3,17,82,0,96,79,76,78,121]),([w0,w9,w1,w2,w4,w57],[7,8,10,20,1,17,11,12,23,76,6,96,0,122,79,75,78,82]),([w0,w481,w1,w2,w4,w96],[3,5,6,10,11,60,39,18,22,65,78,72,0,76,96,81]),([w0,w1,w177,w4,w57],[5,6,8,10,13,19,22,38,11,18,0,78,76,100,75]),([w0,w303,w1,w2,w4,w57],[1,3,7,8,10,9,23,11,15,96,0,6,78,75,79,82,100]),([w0,w628,w1,w2,w4,w57],[3,5,6,8,7,1,31,96,78,0,76,75,82]),([w222,w0,w1,w2,w4,w57],[3,5,10,18,13,11,22,17,0,76,100,80,96,78,75,79,81,82])]
noncomputable def s10_G7x3:=[([w36,w45,w0,w1,w2,w4,w57],[5,8,10,6,18,11,1,13,17,0,81,82,83,84,76,85,86]),([w36,w45,w1,w2,w4,w57],[5,8,18,10,6,11,1,3,13,15,20,0,17,16,24,76,83,85,81,75]),([w36,w0,w1,w2,w4,w57],[5,8,10,6,11,18,1,3,13,20,0,17,24,82,81,76,78,79,80]),([w53,w45,w0,w2,w4,w57],[5,7,10,6,8,1,13,11,9,15,12,82,16,24,0,76,83,75]),([w53,w0,w1,w2,w4,w57],[5,7,10,6,8,9,15,11,12,82,0,1,3,24,76,78,83,79,80,75]),([w422,w0,w1,w2,w4,w57],[8,10,1,2,3,17,13,11,23,12,0,76,6,9,20,88,81,93,78,75,80,86]),([w45,w0,w1,w35,w2,w4,w57],[5,6,7,8,10,11,0,81,1,2,3,82,101,102,103]),([w45,w0,w35,w2,w4,w57],[5,6,7,8,10,11,9,38,1,13,16,0,82,3,76]),([w45,w1,w35,w2,w4,w57],[5,6,7,8,10,11,3,16,20,15,0,1,76,82,83,81,77]),([w45,w0,w1,w7,w2,w4,w57],[7,8,1,14,5,34,26,22,0,84,3,10,16,77,82,96,81,88]),([w131,w45,w0,w1,w2,w4,w57],[10,1,2,6,7,23,11,26,0,18,84,3,9,16,30,96,83,88,86,77,81,82]),([w36,w0,w1,w35,w2,w4,w57],[6,8,10,11,18,17,0,81,82,76,101,102,103]),([w36,w0,w35,w2,w4,w57],[6,8,10,11,18,1,3,20,13,12,31,17,0,82,16,24,81,121]),([w53,w1,w35,w2,w4,w57],[5,7,10,6,8,3,20,11,12,31,15,82,16,24,0,76,83,75]),([w0,w1,w35,w7,w2,w4,w57],[7,8,3,12,5,31,34,25,22,82,2,10,16,101,0,96,121,76,88]),([w131,w0,w1,w35,w2,w4,w57],[10,3,12,6,7,11,31,20,23,18,0,1,2,16,30,101,82,102,81,88,103,96]),([w45,w0,w1,w2,w4,w57],[5,6,7,8,10,1,14,11,13,76,16,0,84,82,121,81,83,78,79,80]),([w0,w1,w35,w2,w4,w57],[5,6,7,8,10,11,9,3,38,82,16,0,76,103,101,102,121]),([w36,w53,w0,w1,w2,w4,w57],[6,8,10,11,18,17,0,81,1,3,82,76,121,83,125,126,128,132,133]),([w36,w53,w0,w2,w4,w57],[6,8,10,11,1,13,18,24,9,38,43,17,0,82,3,81,76]),([w36,w53,w1,w2,w4,w57],[5,8,10,18,3,6,20,11,24,15,64,0,17,43,1,76,82,83,81]),([w36,w0,w1,w7,w2,w4,w57],[8,1,3,5,18,25,34,22,26,0,125,10,24,121,82,96,81,88,77]),([w131,w36,w0,w1,w2,w4,w57],[10,1,3,6,7,11,20,23,18,26,0,125,24,30,96,81,88,84,101,126,128,121,82]),([w53,w0,w1,w7,w2,w4,w57],[7,5,12,14,31,8,34,22,82,3,10,24,0,132,96,77,76,88]),([w131,w53,w0,w1,w2,w4,w57],[10,6,7,12,14,31,11,23,0,18,132,24,30,96,83,82,88,84,101,133,81]),([w165,w0,w1,w2,w4,w57],[3,7,10,23,8,9,11,17,19,31,0,76,1,59,133,143,78,81,83,79,80,75,82]),([w74,w0,w1,w2,w345,w57],[1,8,10,9,5,36,17,34,11,46,12,23,0,82,3,81,96,105]),([w255,w0,w1,w2,w4,w345,w57],[10,12,17,25,15,4,34,13,96,0,8,36,109,81,80,111,82,100,76]),([w0,w206,w1,w2,w4,w57],[7,8,10,25,23,15,12,17,11,38,76,6,0,100,79,96,78,141,81,82]),([w172,w10,w0,w1,w2,w4,w57],[13,3,17,8,34,96,5,11,0,82,111]),([w0,w9,w1,w25,w2,w4,w57],[7,8,10,1,17,11,12,23,20,25,0,6,44,81,93,82,102,122,76,140]),([w170,w0,w1,w2,w4,w57],[1,7,10,17,11,12,23,8,20,0,18,44,81,126,144,76,78,80,82,121]),([w0,w9,w1,w17,w4,w57],[3,8,10,1,17,20,11,12,23,76,44,0,96,140,81,88,118,78,82]),([w0,w9,w1,w2,w115,w57],[3,7,8,10,11,6,63,58,17,20,23,34,1,76,0,96,79,81,100]),([w294,w0,w1,w2,w4,w57],[1,7,8,10,17,9,11,23,3,13,0,100,81,79,96,76,78,82,121]),([w98,w29,w0,w1,w2,w4,w57],[8,10,11,22,20,1,34,12,0,2,55,17,88,93,82,102]),([w0,w1,w2,w136,w57],[2,5,6,10,13,18,11,38,22,19,0,61,78,76]),([w629,w0,w1,w2,w4,w57],[1,5,7,8,4,9,34,14,10,96,25,0,78,81,75,76]),([w630,w0,w1,w2,w4,w57],[3,5,8,4,34,26,10,31,96,76,0,78,75,82]),([w0,w1,w2,w143,w4,w57],[1,5,6,8,3,82,0,78,96,80,75,76]),([w0,w631,w1,w2,w4,w57],[1,6,7,10,11,23,2,20,96,30,82,0,78,76]),([w632,w0,w1,w2,w4,w57],[1,6,7,10,11,12,23,2,18,96,20,30,0,78,81,76]),([w0,w1,w68,w2,w4,w57],[3,6,7,10,23,15,9,11,26,96,0,30,78,75,80,82]),([w0,w633,w1,w2,w4,w57],[3,6,7,10,23,9,11,26,96,30,0,76,78,75,80,82]),([w0,w1,w67,w4,w57],[1,2,3,6,7,8,10,9,11,23,0,78,96])]
noncomputable def s10_G7x4:=[([w129,w0,w1,w2,w4,w57],[1,2,3,7,10,13,11,8,6,0,22,12,34,88,76,86,93,78,75,79,80]),([w10,w45,w0,w1,w2,w4,w57],[7,10,8,1,6,11,13,17,22,0,3,50,82,93,86,81,111,83,84]),([w53,w0,w46,w1,w4,w57],[5,7,8,10,12,14,11,31,82,0,24,13,19,76,132,83,100,75,78]),([w0,w46,w1,w4,w57],[5,6,7,8,10,12,19,11,13,78,0,76,100,75,82]),([w53,w10,w1,w2,w4,w57],[7,10,3,12,6,14,8,11,31,19,15,17,0,82,1,5,43,133,87,79]),([w634,w0,w1,w2,w4,w57],[2,3,8,6,17,100,82,78,75]),([w172,w74,w0,w1,w2,w4,w57],[1,9,8,3,5,0,96,11,104,105,82,79]),([w10,w0,w1,w7,w2,w4,w57],[7,13,3,8,34,22,96,5,10,0,82,100,93]),([w172,w491,w0,w1,w2,w4],[1,5,12,6,2,49,8,7,22,96,11,0,78,82,75]),([w24,w0,w1,w2,w4,w57],[3,7,8,12,6,13,100,0,118,76,78,82]),([w0,w1,w80,w2,w4,w57],[3,7,8,12,17,13,14,100,0,140,78,82]),([w311,w0,w1,w2,w4,w57],[1,2,3,8,7,6,38,96,0,78,75,76,82]),([w0,w635,w1,w2,w4,w57],[5,6,8,13,14,25,96,7,78,0,82,75,76])]
noncomputable def s10_G7x5:=[([w36,w29,w0,w1,w2,w4,w57],[8,10,11,3,6,18,1,20,22,0,34,24,12,55,81,126,88,82,76,100,125,79,117,128]),([w77,w0,w1,w4,w57],[1,3,2,5,7,8,10,9,11,34,0,78,100]),([w29,w74,w0,w1,w2,w4,w57],[8,10,22,1,3,11,12,0,88,6,79,93,76,82,81,118]),([w10,w156,w0,w1,w2,w4,w57],[7,10,8,3,17,13,11,34,22,0,82,37,93,86,87,111,81,83]),([w10,w0,w9,w1,w2,w4,w57],[8,10,22,1,3,11,12,0,88,5,34,79,93,82,76,87]),([w212,w0,w1,w52,w4,w57],[6,23,10,11,8,2,49,18,96,7,42,0,82,78,76]),([w0,w81,w1,w2,w4,w57],[5,6,7,12,8,14,13,82,0,78,75,100,76,80]),([w15,w0,w1,w4,w57],[1,3,7,8,10,23,11,12,34,0,78,95,76,75]),([w29,w0,w1,w2,w4,w57],[3,2,7,10,8,11,1,6,12,22,0,79,118,93,76,117,147,82]),([w192,w1,w2,w4,w57],[2,3,8,10,26,34,17,22,11,13,0,100,82,79]),([w0,w171,w1,w2,w4,w57],[1,7,8,10,34,12,2,11,17,0,15,82,3,46,133,79,78,118,80,76]),([w29,w141,w0,w1,w2,w4,w57],[7,10,8,11,1,34,12,15,0,22,55,93,81,86,145,117,76,79,82]),([w435,w29,w0,w1,w2,w4,w57],[3,7,14,8,1,34,12,22,100,0,5,10,118,93,96]),([w304,w29,w0,w1,w2,w4,w57],[2,3,10,7,8,11,1,34,12,0,22,55,23,88,96,117,118]),([w29,w0,w1,w2,w193,w57],[3,10,11,1,5,15,7,34,12,17,18,0,147,8,88,100,78,83,118,76]),([w131,w29,w0,w1,w2,w4,w57],[2,3,10,1,11,12,100,23,0,88,117,79,118,147]),([w480,w0,w1,w2,w4,w57],[1,3,10,18,9,11,22,6,96,0,60,76,79,82,100]),([w0,w186,w1,w2,w4,w57],[1,6,5,8,10,9,15,11,18,82,0,80,96,78,75,76]),([w0,w1,w180,w2,w4,w57],[3,2,5,6,8,1,31,39,96,0,7,78,75,82])]
noncomputable def s10_G7x6:=[([w29,w45,w0,w1,w2,w4,w57],[7,10,8,6,15,11,1,22,14,0,34,3,16,12,76,81,83,84,82,86,88,100,117,118]),([w29,w0,w1,w35,w2,w4,w57],[7,10,8,11,3,6,38,20,32,22,0,34,1,16,59,81,102,82,88,76,100,101,79,103,117]),([w98,w0,w1,w2,w4,w57],[7,10,8,11,1,3,6,12,20,17,0,82,2,5,13,93,102,78,80]),([w53,w0,w126,w1,w2,w4,w57],[7,10,8,12,15,11,31,0,82,1,3,24,76,83,133,132,93]),([w0,w126,w1,w2,w4,w57],[1,3,7,8,10,15,11,31,12,0,82,93,76,133,78,79,80,88]),([w29,w53,w0,w1,w2,w4,w57],[7,10,6,14,8,11,38,32,15,22,0,34,1,3,24,76,82,81,83,132,133,88,100,79,117,118]),([w0,w1,w201,w2,w4,w57],[2,5,6,7,8,21,1,18,0,78,121,100,82,76]),([w204,w0,w1,w2,w4,w57],[3,7,10,17,15,34,8,1,4,18,0,11,100,82,79,78,76,121]),([w0,w1,w132,w2,w4,w57],[3,7,8,10,17,34,11,13,0,26,19,37,43,82,126,78,80,76,79,121]),([w0,w1,w52,w4,w57,w191],[5,6,1,10,3,8,4,15,18,82,7,41,0,78,96,76]),([w185,w0,w1,w2,w4,w57],[3,5,8,10,15,18,6,1,4,0,17,11,26,78,41,82,79,76,121]),([w0,w1,w76,w2,w4,w57],[2,6,5,8,10,18,49,11,13,0,100,42,82,80,83,76,121]),([w172,w0,w9,w1,w2,w4,w57],[20,1,17,8,14,23,12,96,6,11,0,122,140,82]),([w192,w0,w1,w2,w4,w57],[6,7,10,13,11,8,17,82,0,5,79,96,78,80,76]),([w29,w0,w1,w7,w2,w4,w57],[2,7,3,1,8,12,22,34,96,5,10,100,0,93,118,82]),([w153,w0,w1,w2,w4,w57],[6,8,10,13,11,38,23,2,18,82,0,78,80,83,79,76])]
noncomputable def s10_G7x7:=[([w129,w45,w0,w1,w2,w4,w57],[7,10,8,1,15,6,11,13,22,14,0,34,3,16,12,76,81,83,84,86,82,88,93]),([w10,w45,w1,w2,w4,w57],[7,10,8,1,13,17,34,2,3,11,0,19,15,22,5,20,82,87,86,77]),([w172,w45,w0,w1,w2,w4,w57],[5,6,1,14,8,13,17,0,84,3,11,16,77,82,96,112,81,86]),([w172,w0,w1,w35,w2,w4,w57],[5,6,3,12,8,31,25,17,0,82,2,11,16,101,96,121,76,102]),([w36,w0,w1,w93,w2,w4,w57],[8,10,11,18,1,3,13,20,17,0,24,12,81,126,125,82,88,93,128]),([w0,w1,w93,w2,w4,w57],[1,3,7,8,10,11,13,20,17,0,12,5,88,126,93,78,82,80,76]),([w36,w10,w0,w1,w2,w4,w57],[8,10,11,1,6,13,22,17,3,18,19,0,37,82,93,126,81,111,125,128]),([w172,w36,w0,w1,w2,w4,w57],[5,1,3,8,17,13,25,6,0,125,11,24,121,82,96,81,77,126]),([w172,w53,w0,w1,w2,w4,w57],[5,8,12,14,31,6,17,0,82,3,11,24,132,96,77,112,133]),([w0,w23,w1,w2,w4,w57],[1,2,7,8,21,100,0,105,82,78,76]),([w10,w74,w0,w1,w2,w4,w57],[7,9,10,8,11,13,3,22,0,93,82,79,81]),([w10,w0,w1,w2,w4,w57],[7,10,13,11,8,3,6,17,82,5,0,79,93,111,80,78,76]),([w131,w10,w0,w1,w2,w4,w57],[9,10,3,11,13,100,0,17,23,88,111,79,82]),([w471,w0,w1,w2,w4,w57],[1,2,10,22,11,49,18,6,12,96,0,5,78,79,76,100]),([w29,w0,w9,w1,w2,w4,w57],[8,10,20,22,11,2,1,12,88,0,79,93,76,81,118]),([w83,w29,w0,w1,w2,w4,w57],[8,10,20,11,22,1,34,12,0,88,2,55,93,81,126,118,82])]
noncomputable def s10_G7x8:=[([w0,w1,w2,w4,w115,w57,w191],[10,3,8,6,9,4,18,26,15,0,96,5,7,44,115,82,117,76]),([w0,w225,w1,w2,w4,w57],[3,6,10,22,15,32,11,18,31,78,0,76,81,80,79,75,82]),([w255,w0,w1,w52,w4,w57],[2,6,19,18,10,11,33,22,0,78,8,66,96,76,148,81,82]),([w44,w0,w1,w80,w4,w57],[3,7,8,14,12,13,17,11,4,0,100,10,140,78,76]),([w44,w0,w1,w193,w4,w57],[3,10,11,12,13,15,5,17,100,0,8,78,83,96,76])]
noncomputable def s10_G7x9:=[([w45,w0,w1,w248,w4,w57],[5,6,7,8,10,1,11,15,13,0,3,16,76,77,82,83,81,96,78]),([w44,w10,w0,w1,w4,w57],[7,8,10,11,13,12,3,17,34,0,22,5,37,100,82,111,76]),([w44,w0,w81,w1,w4,w57],[5,7,6,8,12,13,14,11,0,17,78,10,82,100,75,76]),([w44,w0,w1,w4,w115,w57],[3,7,8,10,11,6,9,13,0,100,12,44,76,94])]
noncomputable def s10_G7x10:=[([w44,w0,w1,w4,w345,w57],[7,8,11,13,17,25,34,4,15,100,0,3,5,36,82,76]),([w44,w29,w0,w1,w4,w57],[3,14,7,8,10,11,6,12,0,22,59,100,76,117,118,75])]
noncomputable def s10_G7x11:=[([w44,w45,w0,w1,w4,w57],[5,7,8,6,14,10,11,27,0,17,3,9,76,84,81,83,77,100]),([w44,w0,w1,w35,w4,w57],[5,7,8,6,10,11,3,12,20,9,0,17,13,101,81,82,76,100,75]),([w44,w53,w0,w1,w4,w57],[5,7,8,14,10,11,12,9,17,0,76,3,24,13,132,82,81,83,100,78]),([w0,w1,w52,w4,w345,w57],[7,8,10,1,4,25,17,15,34,96,3,5,36,0,82,100,76]),([w44,w0,w9,w1,w4,w57],[3,7,8,14,17,10,11,12,20,0,6,44,76,100,122,81,140]),([w131,w157,w0,w1,w2,w4],[3,15,1,9,6,23,8,7,39,18,96,22,0,78,80])]
noncomputable def s10_G7x12:=[([w44,w74,w0,w1,w4,w57],[7,8,9,10,3,5,12,11,0,13,6,36,100,81,104,105,76,78]),([w0,w1,w52,w193,w4,w57],[3,15,1,10,11,7,5,33,17,18,0,96,8,29,78,83,76,82])]
noncomputable def s10_G7x13:=[([w84,w0,w1,w4,w57],[1,5,7,8,10,19,9,11,6,0,78,76,100,75]),([w47,w0,w1,w2,w4,w57],[2,7,8,11,34,21,38,4,82,78,0,76,100,75]),([w241,w0,w1,w2,w4,w57],[5,10,49,22,6,12,11,18,76,0,33,100,80,96,78,75,79,81,82]),([w49,w0,w1,w2,w4,w57],[5,7,8,12,6,3,13,17,78,0,121,100,81,76,82]),([w0,w1,w52,w4,w115,w57],[3,7,8,10,11,6,31,26,96,0,47,76,95,118,82]),([w229,w0,w1,w2,w4,w57],[1,5,10,18,9,11,6,22,3,17,0,100,60,81,80,96,76,82,121]),([w0,w1,w2,w193,w4,w96],[3,10,11,13,38,15,5,7,8,17,18,0,78,22,80,96,83,76]),([w231,w0,w1,w2,w4,w57],[5,6,10,13,18,11,38,22,19,0,20,78,61,81,76,79,82,121])]
noncomputable def s10_G7x14:=[([w10,w0,w1,w2,w193,w4,w57],[9,10,11,13,3,7,18,0,100,5,34,88,82,79,78,83]),([w0,w636,w1,w2,w4,w57],[3,6,7,8,10,15,1,11,26,78,76,0,82,81,121,79]),([w0,w460,w1,w2,w4,w57],[5,6,8,10,13,22,38,11,19,18,20,82,0,78,76,79,121]),([w0,w517,w1,w2,w4,w57],[1,5,6,8,10,12,11,22,3,82,0,79,80,76])]
noncomputable def s10_G7x15:=[([w0,w30,w1,w35,w2,w4,w57],[6,7,8,3,12,9,39,81,101,0,82,121,76,102]),([w0,w481,w1,w35,w2,w4,w57],[6,10,3,7,11,20,31,32,22,81,1,2,8,16,60,0,103,101,82,96,78,93,102]),([w53,w0,w1,w2,w4,w276],[5,10,7,8,12,14,11,31,0,82,3,24,13,76,132,83,78,80]),([w0,w1,w2,w4,w276],[3,5,6,7,8,10,12,11,31,14,13,0,78,82,76]),([w29,w0,w1,w2,w4,w57,w191],[10,1,6,3,8,4,15,12,18,0,11,7,41,55,117,96,82,88,122,79,80,76]),([w0,w1,w2,w28,w4,w57],[1,5,7,8,34,14,25,96,78,0,82,75,76]),([w0,w1,w2,w87,w4,w57],[3,2,5,6,7,8,26,96,31,0,78,75,82])]
noncomputable def s10_G7x16:=[([w53,w0,w1,w41,w4,w57],[5,7,6,8,10,12,15,11,31,0,82,1,3,24,76,83,96,78]),([w0,w1,w2,w286,w57],[1,2,5,6,7,8,21,78,0,79,141,82]),([w29,w0,w1,w2,w193,w4,w57],[3,10,11,15,1,7,12,18,0,100,5,34,88,79,78,76]),([w315,w0,w1,w2,w4,w57],[2,10,34,38,19,11,78,0,76,80,96,81,75,82])]
noncomputable def s10_G7x17:=[([w12,w45,w0,w1,w2,w4,w57],[5,7,8,6,1,13,2,0,82,10,19,84,77,96,86]),([w45,w0,w1,w2,w4,w345,w57],[7,8,10,1,6,13,2,4,17,11,15,0,5,20,46,82,86,100,83,109,84]),([w212,w45,w0,w1,w2,w4,w57],[6,10,23,8,1,11,13,18,2,7,15,19,52,83,0,82,78,86,93,96]),([w36,w0,w1,w38,w2,w4,w57],[5,7,6,8,1,3,13,20,17,18,0,10,24,125,121,82,99,84,126]),([w36,w0,w1,w2,w4,w134,w57],[7,10,8,1,3,11,13,20,17,0,18,4,24,126,81,96,99,125,82,86,102,128]),([w36,w0,w1,w297,w2,w4,w57],[6,10,11,1,3,17,13,20,18,0,24,128,125,81,83,96,93,103,121,126]),([w36,w0,w1,w2,w4,w345,w57],[7,10,8,1,6,11,13,20,17,18,4,0,2,3,5,36,82,126,96,109,76,125,128]),([w53,w0,w126,w1,w2,w57],[7,10,8,5,6,12,15,11,31,0,82,1,3,24,76,83,79]),([w0,w126,w1,w2,w57],[1,3,5,6,7,8,10,12,11,14,0,31,15,82,76]),([w491,w0,w1,w2,w4,w191],[1,5,6,10,7,8,41,18,51,4,82,0,80,96,78,81]),([w0,w1,w2,w4,w305,w57],[1,5,6,7,8,10,9,15,11,82,0,80,96,78,75,76])]
noncomputable def s10_G7x18:=[([w0,w23,w1,w2,w57],[1,2,5,6,7,8,21,78,0,105,100,82]),([w12,w0,w9,w1,w2,w4,w57],[7,8,1,5,2,12,17,20,0,100,6,10,140,76,82,79]),([w77,w74,w0,w1,w4,w57],[1,7,8,9,10,11,3,5,0,36,34,100,81,104,105,88]),([w10,w74,w0,w1,w2,w57],[7,9,10,13,8,11,5,17,34,3,23,82,0,93,79,81]),([w74,w0,w1,w2,w4,w57,w191],[1,10,9,8,5,18,3,4,0,82,41,104,96,81,88]),([w74,w0,w1,w2,w193,w4,w57],[9,10,3,7,11,13,18,0,96,23,17,88,78,79,81,82,83,100]),([w223,w0,w1,w2,w4,w57,w191],[1,10,12,5,11,8,18,15,0,100,3,82,81,141]),([w223,w29,w0,w1,w2,w57],[8,10,11,1,12,22,25,15,6,23,18,0,34,3,17,96,81,79,100,82,76,147]),([w212,w0,w9,w1,w2,w4,w57],[10,1,23,8,20,11,18,17,12,100,6,42,0,83,82,76,81,122]),([w44,w0,w481,w1,w4,w57],[3,5,6,10,11,9,27,100,8,1,0,76,78]),([w29,w0,w9,w1,w2,w57],[3,8,22,10,2,6,11,1,12,17,23,20,34,0,76,88,79,93,81,147])]
noncomputable def s10_G7x19:=[([w45,w0,w1,w2,w4,w216,w57],[7,8,10,1,15,6,11,13,14,34,0,9,16,20,76,86,96,81,83,84,100,82]),([w45,w0,w1,w2,w193,w4,w57],[10,1,15,5,7,11,13,14,17,18,0,83,3,9,16,29,96,84,78,82,86,76,88,81]),([w0,w1,w35,w2,w193,w4,w57],[10,11,12,3,5,7,31,17,18,0,1,16,29,103,101,102,82,83,88,81]),([w36,w0,w1,w2,w193,w4,w57],[10,11,1,3,13,5,7,17,18,0,24,29,128,125,126,83,88,81,82,103]),([w53,w0,w1,w2,w193,w4,w57],[10,5,7,12,14,11,31,15,17,18,0,83,1,24,29,96,132,82,78,103,133,76,88,81]),([w29,w74,w0,w1,w2,w57],[8,22,10,1,5,3,6,11,12,0,19,34,23,46,59,88,81,79,93,82,76,147]),([w223,w10,w0,w1,w2,w57],[7,10,13,11,8,5,6,37,17,50,23,82,0,3,79,100,81]),([w0,w9,w1,w2,w4,w57,w191],[10,1,5,3,8,18,12,17,4,15,0,11,41,44,122,96,82,81,117,76,88]),([w5,w0,w1,w2,w4,w57,w191],[10,3,5,9,15,4,26,17,96,6,7,55,0,124,82,80,122,76]),([w0,w1,w2,w476,w4,w57],[1,3,7,8,10,9,11,15,5,0,78,82,88,96,76,79]),([w0,w1,w2,w150,w4,w57],[1,3,10,22,11,13,15,18,17,0,9,78,88,96,76,79,80]),([w15,w0,w9,w1,w4,w57],[7,8,20,10,1,17,11,12,23,76,44,34,0,100,88,122,140]),([w0,w1,w2,w487,w4,w57],[3,7,8,10,13,38,11,15,5,17,0,78,83,96,88,82,79,80]),([w0,w1,w2,w136,w4,w57],[2,10,13,18,11,38,22,19,0,78,61,76,88,96,82,79]),([w255,w157,w0,w1,w2,w4],[2,6,10,19,11,8,18,61,22,66,39,0,78,80,76,81,96]),([w0,w33,w1,w2,w4,w57],[5,8,13,22,34,3,82,78,0,79,75,76]),([w0,w1,w2,w69,w4,w57],[1,3,8,7,9,17,14,100,0,96,78,75])]
noncomputable def s10_G7x20:=[([w45,w0,w1,w2,w4,w57,w191],[5,6,11,1,8,13,18,15,4,0,2,3,7,51,82,84,96,76,86]),([w45,w0,w1,w2,w4,w115,w57],[7,8,10,6,15,11,13,26,14,34,0,1,3,9,76,86,96,81,83,84,100,82,115]),([w0,w1,w35,w2,w4,w115,w57],[7,8,10,11,3,6,31,20,0,9,34,12,13,56,102,76,82,81,96,115,101,103]),([w36,w0,w1,w2,w4,w57,w191],[5,10,6,1,8,13,18,3,4,17,0,7,20,15,41,82,125,96,76,126]),([w36,w0,w1,w2,w4,w115,w57],[8,10,11,18,3,6,13,20,26,0,34,1,43,44,126,76,81,96,115,125,82,102,128]),([w53,w0,w1,w2,w4,w91,w57],[7,10,12,15,11,31,0,82,24,13,20,133,76,96,83,100,132]),([w53,w0,w1,w2,w4,w115,w57],[7,10,8,6,14,11,31,15,9,34,0,12,13,43,76,133,96,82,81,83,100,132,102,115]),([w12,w74,w0,w1,w2,w4,w57],[1,7,8,9,5,21,0,100,82,105,96,81,79]),([w212,w74,w0,w1,w2,w4,w57],[9,10,5,13,11,8,19,23,100,3,42,0,82,93,81,78,83]),([w0,w9,w1,w2,w193,w4,w57],[10,20,1,7,11,15,17,12,5,18,96,23,0,83,78,79,76,81,147]),([w0,w1,w2,w193,w115,w57],[3,10,11,9,7,13,5,15,6,17,18,96,23,0,79,83,147,100,76]),([w5,w29,w0,w1,w2,w57],[3,2,8,10,22,6,11,55,17,23,59,34,0,1,76,96,100,81,147]),([w0,w1,w2,w4,w173,w57],[3,2,5,6,7,8,10,11,13,0,96,115,83,82,78])]
noncomputable def s10_G7x21:=[([w84,w45,w0,w1,w4,w57],[5,7,8,6,10,1,11,14,13,0,17,9,16,19,76,84,81,77,83,100]),([w255,w0,w1,w35,w2,w4,w57],[6,10,3,7,11,20,38,22,0,81,8,31,13,61,101,76,82,80,96,102]),([w255,w36,w0,w1,w2,w4,w57],[6,10,3,18,11,20,17,13,22,0,1,2,8,12,40,66,81,125,121,96,126]),([w0,w9,w1,w52,w4,w57],[3,8,17,20,10,11,1,23,33,76,12,47,0,96,140,81,88,118,78,82]),([w5,w0,w1,w52,w4,w57],[3,7,5,8,10,11,31,17,26,96,1,6,9,55,0,76,82])]
noncomputable def s10_G7x22:=[([w45,w0,w1,w52,w4,w57],[5,6,7,8,15,10,11,1,26,0,3,13,16,76,77,82,83,81,96,78]),([w0,w1,w35,w52,w4,w57],[5,6,7,8,10,11,3,31,20,33,0,82,12,16,76,96,121,78]),([w36,w0,w1,w52,w4,w57],[6,8,10,11,17,3,18,1,20,0,26,13,62,121,81,82,76,96,78]),([w53,w0,w1,w52,w4,w57],[5,7,6,15,8,10,11,31,33,0,82,1,3,12,62,76,83,96,78]),([w74,w0,w30,w1,w2,w4,w57],[7,8,3,5,9,12,39,13,100,6,0,81,105,79]),([w74,w0,w481,w1,w2,w4,w57],[10,1,3,5,9,11,23,96,6,8,12,60,0,81,78,79,105]),([w0,w1,w43,w2,w4,w57],[5,6,7,8,12,3,13,82,78,0,76,100,121]),([w131,w0,w1,w52,w4,w57],[2,3,1,10,6,7,31,11,23,96,0,5,8,30,78,75]),([w0,w1,w552,w4,w57],[3,7,8,9,10,23,11,26,34,78,0,79,76,75]),([w0,w1,w563,w2,w4,w57],[1,5,6,8,10,22,9,11,3,18,82,0,80,96,76,121])]
noncomputable def s10_G7x23:=[([w53,w0,w70,w1,w2,w4],[5,10,6,7,8,12,15,11,31,0,82,1,24,19,76,83,78,96]),([w0,w70,w1,w2,w4],[1,5,6,7,8,10,14,12,11,19,0,100,82,80,76]),([w0,w1,w2,w4,w433],[3,6,7,8,9,10,23,11,26,78,0,79,76]),([w0,w1,w2,w434,w57],[5,6,8,10,13,19,22,38,11,78,0,79,76]),([w0,w519,w1,w2,w4,w57],[5,7,8,10,19,12,11,17,76,6,33,96,0,80,79,100,75,78,82])]
noncomputable def s10_G7x24:=[([w36,w0,w30,w1,w2,w4,w57],[6,8,3,17,20,18,13,39,81,2,24,0,125,121,82,96,126]),([w36,w0,w481,w1,w2,w4,w57],[6,10,3,17,11,20,18,1,22,27,2,8,9,24,65,0,81,125,128,121,96,93,126]),([w16,w0,w1,w2,w4,w57],[2,6,7,8,10,21,1,11,78,76,0,82,81,100,121]),([w29,w12,w0,w1,w2,w4,w57],[7,8,1,34,2,12,21,22,0,100,5,10,118,82,79,76,88]),([w74,w0,w1,w52,w4,w57],[7,8,10,1,31,11,3,5,0,23,33,9,36,96,105,81,82,78,76,88]),([w255,w74,w0,w1,w2,w4,w57],[10,7,13,19,11,38,22,81,0,8,36,61,104,96,111,79,105,80,76,88,148]),([w223,w0,w1,w52,w4,w57],[8,1,10,11,18,25,5,33,15,96,37,0,81,100,82,105,76]),([w255,w223,w0,w1,w2,w4,w57],[10,5,25,12,18,11,15,23,100,3,6,8,37,33,81,0,78,141]),([w508,w0,w1,w2,w4,w57],[6,7,8,10,49,23,13,11,76,0,100,82,80,121,78,81]),([w44,w212,w0,w1,w4,w57],[6,10,11,13,23,8,2,18,49,100,7,0,82,78,76,83]),([w29,w212,w0,w1,w2,w4,w57],[10,1,6,2,8,49,18,12,0,100,7,23,42,93,96,117,82,78,79,76]),([w0,w1,w2,w4,w249],[1,3,7,8,10,17,9,11,23,0,100,80,76,79,96]),([w0,w637,w1,w2,w4,w57],[5,7,8,11,19,34,1,38,4,78,76,79,0,75,82]),([w0,w638,w1,w2,w4,w57],[5,6,7,8,10,3,1,11,32,78,76,0,79,75,82])]
noncomputable def s10_G7x25:=[([w36,w44,w0,w1,w4,w57],[6,8,17,18,3,10,11,0,20,27,9,24,81,125,121,76,100,75]),([w10,w0,w30,w1,w2,w4,w57],[22,3,17,10,13,39,11,6,100,5,0,82,87]),([w10,w0,w1,w52,w4,w57],[8,10,11,26,33,22,17,3,34,82,0,9,37,96,88,105,78,76]),([w10,w0,w481,w1,w2,w4,w57],[10,3,17,9,22,34,26,18,100,0,5,8,60,93,82,87,96,111]),([w255,w10,w0,w1,w2,w4,w57],[10,13,22,11,38,19,34,18,0,111,8,37,61,81,96,82,87,79,88]),([w44,w0,w1,w4,w57],[3,5,7,8,6,4,12,13,11,0,78,76,100,75,79]),([w5,w44,w0,w1,w4,w57],[3,7,8,5,10,11,9,13,17,100,6,12,26,59,0,76,78]),([w230,w0,w1,w4,w57],[1,3,5,8,10,6,11,9,22,18,0,78,96,76,75])]
noncomputable def s10_G7x26:=[([w36,w12,w0,w1,w2,w4,w57],[6,7,8,1,13,20,17,21,18,0,82,10,125,121,96,77,76,126]),([w36,w212,w0,w1,w2,w4,w57],[6,10,11,1,8,13,23,18,20,17,49,0,42,82,83,125,81,93,96,126]),([w29,w0,w30,w1,w2,w4,w57],[3,2,7,6,10,39,11,12,22,100,33,0,76,81,96,82]),([w29,w0,w1,w52,w4,w57],[2,3,7,10,11,8,6,1,33,22,0,12,55,96,118,76,88,78,82]),([w29,w0,w481,w1,w2,w4,w57],[2,3,10,22,34,11,1,18,32,0,96,8,12,60,76,93,118,81]),([w255,w29,w0,w1,w2,w4,w57],[2,10,22,19,11,34,18,38,0,117,8,61,76,96,81,79,118,88]),([w568,w0,w1,w2,w4,w57],[6,8,10,13,11,22,23,19,82,29,0,78,79,76])]
noncomputable def s10_G7x27:=[([w36,w0,w1,w2,w4,w57,w280],[5,10,6,1,3,11,13,20,18,17,4,0,24,125,81,128,84,101,126]),([w223,w44,w0,w1,w4,w57],[8,18,10,11,12,13,25,5,15,100,3,6,37,0,81,141,76])]
noncomputable def s10_G7x28:=[([w44,w74,w0,w1,w2,w4,w57],[7,8,3,5,9,12,13,0,100,105,82,81,76,79]),([w157,w74,w0,w1,w2,w4,w57],[10,1,8,3,5,9,23,0,100,6,61,93,81,96,104,78,76,82]),([w29,w0,w1,w2,w4,w57,w96],[2,3,10,11,8,34,38,0,117,60,96,76,79,80,88])]
noncomputable def s10_G7x29:=[([w44,w45,w0,w1,w2,w4,w57],[5,7,8,6,14,13,17,0,84,3,76,77,82,86,95]),([w157,w45,w0,w1,w2,w4,w57],[6,10,23,8,15,11,1,14,27,39,0,83,3,9,16,76,96,84,81,82,78,86,93]),([w44,w0,w1,w35,w2,w4,w57],[5,7,8,6,3,12,20,9,17,82,0,101,121,76,95,102]),([w157,w0,w1,w35,w2,w4,w57],[6,10,11,23,8,3,31,20,32,0,39,1,16,61,103,76,101,81,96,82,78,93,102]),([w44,w53,w0,w1,w2,w4,w57],[5,7,8,14,17,12,9,82,3,24,0,132,76,100,77,133]),([w157,w53,w0,w1,w2,w4,w57],[6,10,8,14,23,11,31,15,32,39,0,83,1,24,96,78,81,82,103,132,76,93,133])]
noncomputable def s10_G7x30:=[([w10,w0,w1,w2,w4,w57,w96],[10,11,13,8,38,17,19,34,0,111,7,37,60,96,82,76,104,80,88]),([w44,w0,w9,w1,w2,w4,w57],[7,8,14,20,5,17,12,100,6,0,76,140,81,82,96]),([w157,w0,w9,w1,w2,w4,w57],[10,20,8,17,15,11,23,1,32,96,6,12,0,76,81,78])]
noncomputable def s10_G7x31:=[([w45,w0,w1,w2,w4,w57,w96],[5,6,10,2,8,11,13,0,83,1,3,12,84,76,96,119]),([w0,w1,w35,w2,w4,w57,w96],[5,6,10,11,3,8,38,20,0,101,13,60,76,82,81,80,96,103,102]),([w36,w0,w1,w2,w4,w57,w96],[6,10,11,17,3,8,13,20,0,125,40,65,76,81,80,96,101,128,82,126]),([w53,w0,w1,w2,w4,w57,w96],[5,10,6,8,14,11,38,0,83,31,13,40,132,76,101,80,96,119]),([w44,w10,w0,w1,w2,w4,w57],[8,22,17,3,34,13,100,5,10,0,82,75,76]),([w157,w10,w0,w1,w2,w4,w57],[10,3,17,8,9,26,34,0,100,5,7,61,93,82,96,111,79,78,76]),([w44,w491,w0,w1,w4,w57],[5,6,10,12,27,11,2,49,100,8,0,78,81,96,76])]
noncomputable def s10_G7x32:=[([w491,w0,w1,w52,w4,w57],[5,6,1,10,33,11,2,7,49,96,41,0,78,81,82,75,76]),([w333,w0,w1,w52,w4,w57],[6,1,10,11,17,3,7,31,15,22,78,42,0,96,81,113,82,76]),([w0,w9,w1,w2,w4,w57,w96],[3,10,8,17,11,20,23,38,83,58,0,122,96,76,117,119]),([w5,w0,w1,w2,w4,w57,w96],[3,10,17,23,13,96,0,6,7,12,83,124,80,119])]
noncomputable def s10_G7x33:=[([w575,w36,w0,w1,w2,w4,w57],[8,17,18,3,1,20,13,81,2,11,24,0,125,121,82,99,126]),([w518,w36,w0,w1,w2,w4,w57],[10,17,7,8,11,1,3,13,20,0,2,9,18,24,81,125,96,121,93,126,128]),([w474,w36,w0,w1,w2,w4,w57],[10,17,11,7,8,1,3,13,20,0,18,24,12,15,81,125,80,126]),([w74,w0,w1,w2,w4,w57,w96],[10,5,19,8,13,11,38,0,104,36,60,96,81,76,111,80,82,88,119]),([w223,w0,w1,w2,w4,w57,w96],[10,11,12,5,25,13,2,96,6,37,0,110,80,81,104,76,82]),([w491,w0,w1,w2,w4,w96],[5,6,10,2,49,12,11,13,39,7,78,18,33,0,80,81,96,76,82]),([w44,w29,w0,w1,w2,w4,w57],[3,7,8,14,34,12,22,0,100,118,76,82,79])]
noncomputable def s10_G7x34:=[([w333,w10,w0,w1,w2,w4,w57],[1,10,11,7,9,17,34,3,13,22,0,82,111,96,81,88]),([w10,w0,w1,w382,w2,w4,w57],[13,38,8,3,17,6,100,0,5,10,82,111,75,83]),([w333,w29,w0,w1,w2,w4,w57],[10,11,1,6,3,7,15,32,22,0,117,8,42,55,81,96,82,88,79,76]),([w44,w157,w0,w1,w4,w57],[3,5,10,11,6,15,9,23,100,27,0,78,76,96]),([w29,w0,w1,w332,w2,w4,w57],[2,3,10,1,34,12,22,0,96,5,7,93,147,100,79,118,78,76]),([w29,w0,w1,w382,w2,w4,w57],[2,3,1,6,8,38,100,0,5,10,93,118,117,76,82,147])]
noncomputable def s10_G7x35:=[([w53,w0,w1,w2,w4,w57,w276],[5,10,12,14,31,0,82,3,24,13,83,132,80]),([w51,w74,w0,w1,w2,w4,w57],[1,7,8,31,5,100,11,3,57,82,81]),([w333,w74,w0,w1,w2,w4,w57],[1,10,9,7,11,3,22,81,36,42,104,0,96,82,79,80,88,113]),([w333,w223,w0,w1,w2,w4,w57],[1,10,11,5,12,15,9,23,100,3,6,8,81,0,78,80]),([w354,w0,w1,w4,w57],[1,2,5,7,8,10,49,6,11,12,0,78,96]),([w0,w1,w52,w4,w57,w351],[2,19,1,10,11,8,31,6,23,96,0,5,7,29,78,76,82]),([w0,w9,w1,w382,w2,w4,w57],[3,20,1,17,8,38,23,83,6,10,44,9,0,122,140,93,76,79,80,81,82])]
noncomputable def s10_G7x36:=[([w45,w0,w1,w382,w2,w4,w57],[5,6,1,2,8,13,0,83,3,10,16,84,77,82,76,96,81,86,93]),([w0,w1,w35,w382,w2,w4,w57],[5,6,3,31,8,20,38,82,10,16,0,101,96,103,83,121,76,93,102]),([w36,w0,w1,w382,w2,w4,w57],[5,6,1,3,8,20,13,17,0,125,10,24,121,82,83,128,81,93,96,126]),([w53,w0,w1,w382,w2,w4,w57],[5,6,8,31,14,38,82,0,1,3,10,24,132,83,96,93,133]),([w44,w356,w0,w1,w4,w57],[5,7,8,6,12,13,14,10,4,0,78,11,81,100,77,76,75])]
noncomputable def s10_G7x37:=[([w333,w45,w0,w1,w2,w4,w57],[6,10,1,7,11,17,15,13,22,81,0,2,3,8,9,52,84,80,76,86,96,113]),([w491,w0,w1,w35,w2,w4,w57],[5,6,10,7,12,11,31,20,22,1,2,3,16,81,0,82,102]),([w333,w0,w1,w35,w2,w4,w57],[6,10,11,12,7,31,3,17,22,81,1,20,15,0,82,102]),([w333,w36,w0,w1,w2,w4,w57],[10,17,11,1,7,3,13,22,81,0,8,9,20,15,40,42,125,80,96,126]),([w333,w53,w0,w1,w2,w4,w57],[6,10,7,12,11,31,15,17,22,0,81,1,3,14,40,82,78,80,96,113,133]),([w74,w0,w1,w382,w2,w4,w57],[1,3,5,8,9,38,100,0,10,105,93,104,81,82,79,83])]
noncomputable def s10_G7x38:=[([w53,w0,w70,w1,w2,w4,w57],[5,10,6,12,15,11,31,0,83,1,24,19,82,96,78,93,100,133]),([w51,w0,w9,w1,w2,w4,w57],[8,18,2,5,38,17,20,100,6,11,3,57,81,82]),([w491,w0,w9,w1,w2,w4,w57],[10,1,7,49,12,20,11,22,96,6,8,41,3,0,81,78,79,76,140]),([w333,w0,w9,w1,w2,w4,w57],[10,1,17,3,7,11,32,22,81,8,42,44,0,122,96,117,80,76,88,113]),([w333,w5,w0,w1,w2,w4,w57],[10,3,7,9,17,11,13,22,96,1,6,8,55,81,0,78,80,113]),([w157,w0,w1,w52,w4,w57],[3,5,6,15,10,11,8,1,31,23,96,66,0,76,78,82])]
noncomputable def s10_G7x39:=[([w84,w45,w0,w1,w2,w4,w57],[5,7,8,6,1,17,84,0,16,19,76,77,99,82,86]),([w355,w45,w0,w1,w2,w4,w57],[6,10,23,8,1,15,11,13,14,39,0,9,16,19,83,84,96,81,76,77,86,93,100]),([w369,w0,w1,w52,w4,w57],[3,1,10,5,8,33,11,17,22,96,0,7,30,83,78,75,76,82]),([w356,w0,w1,w2,w4,w57],[5,6,7,8,12,14,13,0,78,77,81,100,82]),([w29,w157,w0,w1,w2,w4,w57],[3,10,15,8,34,1,32,96,0,61,93,78,76,100,117,79,147]),([w353,w0,w1,w2,w4,w57],[5,6,7,8,10,13,38,2,11,0,78,81,79,80,76,75]),([w400,w0,w1,w2,w4,w57],[1,6,7,8,10,9,11,23,15,0,96,84,81,80,76,78]),([w0,w1,w557,w2,w4,w57],[2,3,5,8,22,34,1,38,0,78,79,118,82,88])]
noncomputable def s10_G7x40:=[([w45,w0,w1,w2,w4,w57,w395],[5,6,10,1,2,8,11,13,0,83,3,16,12,84,76,80]),([w0,w1,w39,w2,w4,w57],[2,3,5,6,7,8,38,82,78,0,100,75,81]),([w0,w1,w393,w2,w4,w57],[2,5,6,7,8,10,49,12,11,0,96,33,81,80,78,100,82,75]),([w0,w1,w359,w2,w4,w57],[3,5,6,7,8,10,15,11,32,31,0,78,81,79,80,82]),([w0,w1,w52,w4,w57,w96],[2,3,5,6,10,11,8,33,0,78,72,96,76,119,82]),([w369,w44,w0,w1,w4,w57],[3,10,12,5,8,13,11,22,17,0,78,7,95,83,94,76]),([w172,w0,w481,w1,w2,w4],[3,5,6,1,9,8,18,22,96,11,39,0,78,112,75])]
noncomputable def s10_G7x41:=[([w36,w44,w0,w1,w2,w4,w57],[6,8,18,3,17,20,13,0,125,24,121,82,76,81,95,126]),([w36,w157,w0,w1,w2,w4,w57],[6,10,11,3,8,23,1,20,17,27,0,39,24,66,128,76,125,96,78,81,93,82,103,126]),([w0,w1,w2,w391,w4,w57],[2,3,5,6,8,38,0,78,119,96,83,80,82]),([w387,w0,w1,w2,w4,w57],[2,6,8,10,22,23,11,1,19,32,0,78,29,79,82,93]),([w0,w1,w296,w2,w4,w57],[2,3,5,6,8,10,22,12,11,0,96,33,83,79,100,80,82,75,78])]
noncomputable def s10_G7x42:=[([w29,w51,w0,w1,w2,w4,w57],[8,1,6,2,18,21,38,34,22,100,11,0,118,81,82,76,88]),([w381,w74,w0,w1,w2,w4,w57],[1,10,3,5,8,9,12,23,100,0,17,93,81,96,78,82,83]),([w0,w1,w2,w4,w345,w57,w96],[10,12,17,25,4,34,2,13,96,0,5,7,36,109,80,111,82,76]),([w29,w491,w0,w1,w2,w4,w57],[10,1,6,2,7,12,49,22,96,0,8,41,93,81,100,117,147,76,82,118]),([w15,w0,w9,w1,w2,w4,w57],[7,8,20,1,23,12,88,34,100,0,140,76]),([w29,w0,w1,w2,w4,w57,w194],[2,10,3,11,1,34,12,22,0,93,7,55,23,117,96,79])]
noncomputable def s10_G7x43:=[([w34,w45,w0,w1,w2,w4,w57],[7,8,1,2,5,34,0,84,3,11,16,77,86,82,76,81]),([w0,w1,w639,w35,w2,w4,w57],[5,6,10,3,12,7,11,31,20,22,1,2,16,81,0,82,78,102]),([w34,w0,w1,w35,w2,w4,w57],[7,8,3,31,5,20,34,38,82,2,11,16,0,101,121,79,76,88]),([w34,w36,w0,w1,w2,w4,w57],[7,8,1,3,5,34,18,0,125,11,24,121,126,82,81,77]),([w34,w53,w0,w1,w2,w4,w57],[7,8,5,14,38,34,132,0,3,11,24,82,133,77,76,96]),([w333,w0,w1,w2,w4,w345,w57],[1,10,9,7,11,17,34,15,4,0,100,3,36,82,109,81]),([w600,w0,w9,w1,w2,w4,w57],[3,10,20,1,17,12,11,23,8,96,0,76,81,78,100,147])]
noncomputable def s10_G7x44:=[([w77,w74,w0,w1,w2,w4,w57],[1,7,8,9,3,5,100,10,34,0,105,88]),([w10,w0,w1,w2,w4,w57,w408],[10,13,3,17,22,34,93,37,15,23,0,82,111,80]),([w10,w491,w0,w1,w2,w4,w57],[10,13,11,12,22,17,34,19,0,100,3,82,81]),([w333,w0,w1,w2,w4,w115,w57],[10,11,9,6,3,7,13,15,22,96,0,8,44,115,81,117,76,82]),([w0,w1,w2,w4,w115,w57,w96],[2,10,3,11,6,8,13,0,96,58,115,76,80,117]),([w29,w0,w615,w1,w2,w4,w57],[2,3,8,1,34,12,22,100,5,11,0,88,118])]
noncomputable def s10_G7x45:=[([w333,w157,w0,w1,w2,w4],[6,10,11,1,9,3,15,7,8,17,22,78,18,0,80,81,96,76,82]),([w0,w9,w1,w2,w4,w57,w617],[10,20,1,17,8,11,12,23,93,6,44,13,0,122,76,80]),([w591,w0,w1,w2,w4,w57],[1,5,8,9,6,3,17,0,78,81,113,96,80,76,82]),([w172,w0,w1,w2,w193,w4],[1,3,13,15,5,17,8,96,9,0,11,22,78,75]),([w413,w0,w1,w2,w4,w57],[1,5,7,8,10,9,11,17,3,0,100,81,80,79,96,76]),([w0,w1,w125,w4,w57],[1,2,5,8,10,3,11,12,34,22,0,78,79])]
noncomputable def s10_G7x46:=[([w45,w0,w1,w2,w4,w57,w351],[10,1,2,6,8,11,23,22,0,84,3,5,7,9,16,29,86,76,81,82,96]),([w640,w0,w1,w35,w2,w4,w57],[6,10,11,12,3,31,20,7,17,22,81,16,13,15,82,0,80,102]),([w0,w1,w35,w2,w4,w57,w351],[10,11,31,19,6,8,23,22,32,0,101,1,2,5,7,16,29,102,82,81]),([w36,w0,w1,w2,w4,w57,w351],[10,11,1,19,6,8,22,23,0,125,5,7,24,29,126,81,84,101,80,82]),([w53,w0,w1,w2,w4,w57,w351],[10,6,8,31,14,11,32,22,23,0,132,5,7,24,29,133,82,81,84,96,101]),([w74,w491,w0,w1,w2,w4,w57],[1,10,5,12,11,19,9,23,96,3,6,8,41,81,0,78,79,105]),([w44,w0,w1,w4,w62,w57],[3,14,7,8,12,13,17,10,0,78,11,95,94,75,76])]
noncomputable def s10_G7x47:=[([w45,w51,w0,w1,w2,w4,w57],[5,6,7,8,1,10,2,13,4,82,11,19,81,0,78,77,96]),([w45,w491,w0,w1,w2,w4,w57],[6,10,1,7,11,13,14,22,81,0,8,9,16,19,51,84,96,83,78,77,76,86,93]),([w369,w45,w0,w1,w2,w4,w57],[10,1,14,5,8,22,11,13,17,0,83,3,7,9,16,30,86,84,76,77,96,78,81,82]),([w369,w0,w1,w35,w2,w4,w57],[10,3,12,5,8,11,31,22,17,0,1,7,16,30,102,83,101,82,81,96,103]),([w36,w51,w0,w1,w2,w4,w57],[6,8,18,1,10,20,17,13,4,81,2,11,82,0,78,121,96]),([w36,w491,w0,w1,w2,w4,w57],[6,10,1,7,11,17,20,13,49,22,0,81,2,8,9,24,41,128,125,121,78,96,93,126]),([w369,w36,w0,w1,w2,w4,w57],[10,1,3,5,8,11,13,17,22,0,7,24,30,128,126,125,83,81,121,96,102,78,82]),([w53,w491,w0,w1,w2,w4,w57],[5,10,6,7,12,31,11,14,22,81,1,15,24,19,0,82,96,78,93,133]),([w369,w53,w0,w1,w2,w4,w57],[10,5,8,12,14,31,11,22,17,83,0,1,7,24,30,133,82,132,96,78,102,81]),([w10,w0,w584,w1,w2,w4,w57],[10,13,3,17,11,12,22,34,0,100,5,82,78,83]),([w369,w29,w0,w1,w2,w57],[2,3,10,1,12,8,22,11,34,5,17,0,7,23,147,96,100,118,83,93,76]),([w585,w0,w1,w2,w4,w57],[1,7,8,34,9,3,78,0,79,81,105,76]),([w579,w0,w1,w2,w4,w57],[1,5,6,7,8,10,9,19,11,0,78,79,81,76,75])]
noncomputable def s10_G7x48:=[([w74,w0,w1,w2,w4,w57,w167],[1,10,9,8,11,3,5,0,93,6,7,36,104,96])]
noncomputable def s10_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s10_G7x0) (BL s10_G7x1)) (BN (BL s10_G7x2) (BL s10_G7x3))) (BN (BN (BL s10_G7x4) (BL s10_G7x5)) (BN (BL s10_G7x6) (BL s10_G7x7)))) (BN (BN (BN (BL s10_G7x8) (BL s10_G7x9)) (BL s10_G7x10)) (BN (BL s10_G7x11) (BN (BL s10_G7x12) (BL s10_G7x13))))) (BN (BN (BN (BL s10_G7x14) (BN (BL s10_G7x15) (BL s10_G7x16))) (BN (BN (BL s10_G7x17) (BL s10_G7x18)) (BN (BL s10_G7x19) (BL s10_G7x20)))) (BN (BN (BN (BL s10_G7x21) (BL s10_G7x22)) (BN (BL s10_G7x23) (BL s10_G7x24))) (BN (BL s10_G7x25) (BN (BL s10_G7x26) (BL s10_G7x27)))))) (BN (BN (BN (BN (BL s10_G7x28) (BN (BL s10_G7x29) (BL s10_G7x30))) (BN (BN (BL s10_G7x31) (BL s10_G7x32)) (BL s10_G7x33))) (BN (BL s10_G7x34) (BN (BN (BL s10_G7x35) (BL s10_G7x36)) (BN (BL s10_G7x37) (BL s10_G7x38))))) (BN (BN (BL s10_G7x39) (BN (BL s10_G7x40) (BL s10_G7x41))) (BN (BN (BN (BL s10_G7x42) (BL s10_G7x43)) (BL s10_G7x44)) (BN (BN (BL s10_G7x45) (BL s10_G7x46)) (BN (BL s10_G7x47) (BL s10_G7x48)))))))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x2 : K true s10_T s10_t 6 s10_D6 s10_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x3 : K true s10_T s10_t 6 s10_D6 s10_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x4 : K true s10_T s10_t 6 s10_D6 s10_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x5 : K true s10_T s10_t 6 s10_D6 s10_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x6 : K true s10_T s10_t 6 s10_D6 s10_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x7 : K true s10_T s10_t 6 s10_D6 s10_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x8 : K true s10_T s10_t 6 s10_D6 s10_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x9 : K true s10_T s10_t 6 s10_D6 s10_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x10 : K true s10_T s10_t 6 s10_D6 s10_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x11 : K true s10_T s10_t 6 s10_D6 s10_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x12 : K true s10_T s10_t 6 s10_D6 s10_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x13 : K true s10_T s10_t 6 s10_D6 s10_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x14 : K true s10_T s10_t 6 s10_D6 s10_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x15 : K true s10_T s10_t 6 s10_D6 s10_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x16 : K true s10_T s10_t 6 s10_D6 s10_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x17 : K true s10_T s10_t 6 s10_D6 s10_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x18 : K true s10_T s10_t 6 s10_D6 s10_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x19 : K true s10_T s10_t 6 s10_D6 s10_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x20 : K true s10_T s10_t 6 s10_D6 s10_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x21 : K true s10_T s10_t 6 s10_D6 s10_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x22 : K true s10_T s10_t 6 s10_D6 s10_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x23 : K true s10_T s10_t 6 s10_D6 s10_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x24 : K true s10_T s10_t 6 s10_D6 s10_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x25 : K true s10_T s10_t 6 s10_D6 s10_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x26 : K true s10_T s10_t 6 s10_D6 s10_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x27 : K true s10_T s10_t 6 s10_D6 s10_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x28 : K true s10_T s10_t 6 s10_D6 s10_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x29 : K true s10_T s10_t 6 s10_D6 s10_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x30 : K true s10_T s10_t 6 s10_D6 s10_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x31 : K true s10_T s10_t 6 s10_D6 s10_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x32 : K true s10_T s10_t 6 s10_D6 s10_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x33 : K true s10_T s10_t 6 s10_D6 s10_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x34 : K true s10_T s10_t 6 s10_D6 s10_G7x34 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x35 : K true s10_T s10_t 6 s10_D6 s10_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x36 : K true s10_T s10_t 6 s10_D6 s10_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x37 : K true s10_T s10_t 6 s10_D6 s10_G7x37 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x38 : K true s10_T s10_t 6 s10_D6 s10_G7x38 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x39 : K true s10_T s10_t 6 s10_D6 s10_G7x39 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x40 : K true s10_T s10_t 6 s10_D6 s10_G7x40 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x41 : K true s10_T s10_t 6 s10_D6 s10_G7x41 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x42 : K true s10_T s10_t 6 s10_D6 s10_G7x42 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x43 : K true s10_T s10_t 6 s10_D6 s10_G7x43 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x44 : K true s10_T s10_t 6 s10_D6 s10_G7x44 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x45 : K true s10_T s10_t 6 s10_D6 s10_G7x45 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x46 : K true s10_T s10_t 6 s10_D6 s10_G7x46 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x47 : K true s10_T s10_t 6 s10_D6 s10_G7x47 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x48 : K true s10_T s10_t 6 s10_D6 s10_G7x48 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LL s10_B s10_W s10_I6 s10_C7x1)) (LN (LL s10_B s10_W s10_I6 s10_C7x2) (LL s10_B s10_W s10_I6 s10_C7x3))) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x4) (LL s10_B s10_W s10_I6 s10_C7x5)) (LN (LL s10_B s10_W s10_I6 s10_C7x6) (LL s10_B s10_W s10_I6 s10_C7x7)))) (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x8) (LL s10_B s10_W s10_I6 s10_C7x9)) (LL s10_B s10_W s10_I6 s10_C7x10)) (LN (LL s10_B s10_W s10_I6 s10_C7x11) (LN (LL s10_B s10_W s10_I6 s10_C7x12) (LL s10_B s10_W s10_I6 s10_C7x13))))) (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x14) (LN (LL s10_B s10_W s10_I6 s10_C7x15) (LL s10_B s10_W s10_I6 s10_C7x16))) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x17) (LL s10_B s10_W s10_I6 s10_C7x18)) (LN (LL s10_B s10_W s10_I6 s10_C7x19) (LL s10_B s10_W s10_I6 s10_C7x20)))) (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x21) (LL s10_B s10_W s10_I6 s10_C7x22)) (LN (LL s10_B s10_W s10_I6 s10_C7x23) (LL s10_B s10_W s10_I6 s10_C7x24))) (LN (LL s10_B s10_W s10_I6 s10_C7x25) (LN (LL s10_B s10_W s10_I6 s10_C7x26) (LL s10_B s10_W s10_I6 s10_C7x27)))))) (LN (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x28) (LN (LL s10_B s10_W s10_I6 s10_C7x29) (LL s10_B s10_W s10_I6 s10_C7x30))) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x31) (LL s10_B s10_W s10_I6 s10_C7x32)) (LL s10_B s10_W s10_I6 s10_C7x33))) (LN (LL s10_B s10_W s10_I6 s10_C7x34) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x35) (LL s10_B s10_W s10_I6 s10_C7x36)) (LN (LL s10_B s10_W s10_I6 s10_C7x37) (LL s10_B s10_W s10_I6 s10_C7x38))))) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x39) (LN (LL s10_B s10_W s10_I6 s10_C7x40) (LL s10_B s10_W s10_I6 s10_C7x41))) (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x42) (LL s10_B s10_W s10_I6 s10_C7x43)) (LL s10_B s10_W s10_I6 s10_C7x44)) (LN (LN (LL s10_B s10_W s10_I6 s10_C7x45) (LL s10_B s10_W s10_I6 s10_C7x46)) (LN (LL s10_B s10_W s10_I6 s10_C7x47) (LL s10_B s10_W s10_I6 s10_C7x48)))))))
noncomputable def s10_G8x0:=[([w74,w0,w1,w2,w4,w57],[1,7,8,10,9,0,11,3,5,19,12,23,6,36,79,105,78,80,75]),([w223,w0,w1,w2,w4,w57],[1,7,10,11,12,8,5,25,15,18,0,23,79,3,6,37,100,141,78,80])]
noncomputable def s10_G8x1:=[([w45,w0,w1,w2,w4,w57],[5,6,7,8,10,0,1,2,11,13,15,3,9,16,76,77,78,79,80,75]),([w0,w1,w35,w2,w4,w57],[5,6,7,8,10,11,0,12,3,31,20,1,2,16,82,78,75,79,80]),([w36,w0,w1,w2,w4,w57],[5,7,10,6,0,8,11,1,3,13,20,17,18,2,9,24,121,78,79,80]),([w53,w0,w1,w2,w4,w57],[5,7,10,6,8,0,12,14,11,31,15,1,3,24,82,76,78,75,79,80]),([w0,w9,w1,w2,w4,w57],[3,7,8,10,20,1,0,17,12,11,23,6,44,76,79,140,78,80,75]),([w5,w0,w1,w2,w4,w57],[3,7,10,8,9,17,11,23,26,0,13,79,1,6,55,100,76,96,75,78,80]),([w0,w1,w7,w2,w4,w57],[1,3,7,8,14,9,5,34,22,26,0,78,75,79]),([w131,w0,w1,w2,w4,w57],[1,2,3,10,9,7,6,11,23,0,18,78,30,79,80,75])]
noncomputable def s10_G8x2:=[([w10,w0,w1,w2,w4,w57],[1,7,10,11,13,8,3,0,17,34,19,22,9,5,37,82,79,78,75,80]),([w29,w0,w1,w2,w4,w57],[2,3,7,10,8,0,11,1,34,12,22,5,55,79,118,78,80]),([w172,w0,w1,w2,w4,w57],[1,3,5,6,9,14,8,17,0,78,11,75,96,79])]
noncomputable def s10_G8x3:=[([w0,w1,w2,w4,w345,w57],[1,7,8,10,12,11,17,25,34,15,4,0,79,3,5,36,82,100,78,75,80]),([w0,w1,w2,w4,w57,w191],[1,5,6,10,9,8,3,4,15,18,0,11,78,7,41,82,80,79]),([w0,w1,w2,w4,w115,w57],[2,7,8,10,3,11,9,6,26,0,13,34,79,1,5,44,96,100,78,75,80]),([w255,w0,w1,w2,w4,w57],[2,5,10,6,13,18,19,11,38,22,0,78,8,61,76,80,75,79]),([w0,w1,w2,w193,w4,w57],[1,3,10,11,13,15,7,5,0,17,18,9,80,29,96,78,79,75])]
noncomputable def s10_G8x4:=[([w12,w0,w1,w2,w4,w57],[1,5,7,8,6,2,21,0,78,10,75,82,100,79]),([w212,w0,w1,w2,w4,w57],[1,6,10,11,13,23,2,8,18,49,0,80,7,42,82,100,78,75,79]),([w0,w30,w1,w2,w4,w57],[3,5,6,7,8,12,13,39,0,78,75,76,100,79]),([w0,w1,w52,w4,w57],[2,3,5,6,7,8,10,11,0,1,31,33,9,75]),([w44,w0,w1,w4,w57],[3,14,5,7,8,6,10,11,9,0,12,13,17,78,75]),([w0,w481,w1,w2,w4,w57],[3,5,6,10,1,18,9,11,22,0,80,8,60,96,78,76,75,79])]
noncomputable def s10_G8x5:=[([w0,w1,w2,w4,w57,w96],[2,3,5,6,10,11,13,8,38,0,78,7,60,80,79]),([w34,w0,w1,w2,w4,w57],[1,2,3,7,8,9,5,34,0,78,11,79,75]),([w0,w1,w382,w2,w4,w57],[1,2,3,5,6,38,8,0,78,10,75,96,80,79]),([w369,w0,w1,w2,w4,w57],[1,2,3,10,12,5,8,11,22,17,0,79,7,30,78,96,75,80])]
noncomputable def s10_G8x6:=[([w51,w0,w1,w2,w4,w57],[1,5,6,7,8,31,2,21,18,0,78,11,75,82,100,79]),([w491,w0,w1,w2,w4,w57],[1,5,6,10,12,11,2,7,49,0,22,80,8,41,96,78,75,79]),([w333,w0,w1,w2,w4,w57],[1,5,10,11,9,6,7,3,15,0,17,22,78,8,42,80,79]),([w44,w0,w1,w2,w4,w57],[3,5,7,8,6,14,12,17,13,0,78,10,75,100,79]),([w157,w0,w1,w2,w4,w57],[3,6,10,11,15,23,8,1,9,0,39,80,7,61,96,78,75,79]),([w0,w1,w2,w4,w57,w351],[1,2,10,11,9,8,19,6,22,23,0,78,5,7,29,79])]
noncomputable def s10_D8 : BTree StP := (BN (BN (BN (BN (BN (BL s10_G8x0) (BL s10_G8x1)) (BL s10_G8x2)) (BL [])) (BN (BL s10_G8x3) (BL s10_G8x4))) (BN (BL s10_G8x5) (BL s10_G8x6)))
set_option maxHeartbeats 0 in theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x1 : K true s10_T s10_t 7 s10_D7 s10_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x2 : K true s10_T s10_t 7 s10_D7 s10_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x3 : K true s10_T s10_t 7 s10_D7 s10_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x4 : K true s10_T s10_t 7 s10_D7 s10_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x5 : K true s10_T s10_t 7 s10_D7 s10_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C8x6 : K true s10_T s10_t 7 s10_D7 s10_G8x6 = true := rfl
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I7 s10_C8x0) (LL s10_B s10_W s10_I7 s10_C8x1)) (LL s10_B s10_W s10_I7 s10_C8x2)) levelEmpty) (LN (LL s10_B s10_W s10_I7 s10_C8x3) (LL s10_B s10_W s10_I7 s10_C8x4))) (LN (LL s10_B s10_W s10_I7 s10_C8x5) (LL s10_B s10_W s10_I7 s10_C8x6)))
noncomputable def s10_G9x0:=[([w0,w1,w2,w4,w57],[1,2,3,5,6,7,8,10,0,9,11,12,75])]
noncomputable def s10_D9 : BTree StP := (BL s10_G9x0)
set_option maxHeartbeats 0 in theorem s10_C9x0 : K true s10_T s10_t 8 s10_D8 s10_G9x0 = true := rfl
theorem s10_I9 : LevelNT true s10_T 9 s10_D9 := (LL s10_B s10_W s10_I8 s10_C9x0)
theorem s10_L : LowN true s10_R s10_T 10 := lowSearchT s10_B s10_I9 48 (rfl)
def stop_T : Nat := 0xcce1302000a5f0a0cce1302000a5f0a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,33,35),(2,1,5),(3,0,8),(4,8,24),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,10,[4,5,0,3,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) stop_B s10_B s10_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w0,w1,w2,w4,w57,w641],[1])]
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)


def target (x : Fin 6 → Bool) : Bool := (17524048200740479221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 323261632294409966018382754761615450357
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨55, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨55, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_130105__k13

theorem PEqualNP.Outside.V_meta_130105__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524048200740479221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524048200740479221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130105__k13.Main.upper, PEqualNP.Outside.V_meta_130105__k13.LB.lower⟩
