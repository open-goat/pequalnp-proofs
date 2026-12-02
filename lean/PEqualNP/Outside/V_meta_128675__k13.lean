import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128675__k13_aux

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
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
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
abbrev EntM := List Nat × Nat × Nat
def decSt (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else get16D WS (c % B - 1) :: decSt WS B f (c / B)
def decD (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List EntM :=
  cs.map (fun c => (decSt WS B 16 (c / 4), t - c % 4, c % 4))
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply LiveM.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xffffffff00000000
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xaaaa0000aaaa0000
def w9 : Nat := 0x5555ffff5555ffff
def w10 : Nat := 0xff00ff33ff33ff
def w11 : Nat := 0xffccffcccccccccc
def w12 : Nat := 0xffffffffff00ff00
def w13 : Nat := 0xff00ff00cc00cc00
def w14 : Nat := 0xffffff00ffffff00
def w15 : Nat := 0xff00ff0000000000
def w16 : Nat := 0xffffffffffff0000
def w17 : Nat := 0xf000f000f000f000
def w18 : Nat := 0xfffcfffcfcfcfcfc
def w19 : Nat := 0xf0f0f000f0f0f000
def w20 : Nat := 0xffccffccffccffcc
def w21 : Nat := 0xaaaaaaaa88888888
def w22 : Nat := 0xfcfcfcfccccccccc
def w23 : Nat := 0xfffffffff000f000
def w24 : Nat := 0xaaaaaa00aaaaaa00
def w25 : Nat := 0x555555ff555555ff
def w26 : Nat := 0xf0f0f0f000000000
def w27 : Nat := 0xfc00fc00fc00fc00
def w28 : Nat := 0xff000000ff000000
def w29 : Nat := 0xfcfcfc00fcfcfc00
def w30 : Nat := 0xfffffffff0f0f0f0
def w31 : Nat := 0xffff0000cccc0000
def w32 : Nat := 0xf0f00000f0f00000
def w33 : Nat := 0x5555ffff4444cccc
def w34 : Nat := 0xffff000000000000
def w35 : Nat := 0x5555ffff5500ff00
def w36 : Nat := 0xaaaaaaaaaa00aa00
def w37 : Nat := 0xffffffffffccffcc
def w38 : Nat := 0xfcfcfcfc00000000
def w39 : Nat := 0xfff0fff0f0f0f0f0
def w40 : Nat := 0xffffff00cccccc00
def w41 : Nat := 0xffffff00ffffff
def w42 : Nat := 0xffffff00ffff0000
def w43 : Nat := 0xffffff0000000000
def w44 : Nat := 0xfcfcfcccfcfcfccc
def w45 : Nat := 0xff00ff00ff000000
def w46 : Nat := 0xfffffffff0f00000
def w47 : Nat := 0xffffccccffffcccc
def w48 : Nat := 0xffffffffaaaa0000
def w49 : Nat := 0xfff0fff0fcf0fcf0
def w50 : Nat := 0xaaaaaaaaaaaa0000
def w51 : Nat := 0x55ff000055ff0000
def w52 : Nat := 0xffffff00ff00ff00
def w53 : Nat := 0xff00ff00ffffff
def w54 : Nat := 0xfff0fff0fff0fff0
def w55 : Nat := 0xaa00aa00aa00aa00
def w56 : Nat := 0xfffffffffc00fc00
def w57 : Nat := 0xfcfc0000fcfc0000
def w58 : Nat := 0xffffffffffffcccc
def w59 : Nat := 0xff00ff33003300
def w60 : Nat := 0xffffffffff000000
def w61 : Nat := 0xffffffcccccccccc
def w62 : Nat := 0xddddffffcccccccc
def w63 : Nat := 0xff00ff00000000
def w64 : Nat := 0x55ff55ff55ff55ff
def w65 : Nat := 0xfc00fc00cc00cc00
def w66 : Nat := 0xffff0000ffff3300
def w67 : Nat := 0xaaaa8888aaaa8888
def w68 : Nat := 0xff00ff00f000f000
def w69 : Nat := 0x5555ffff00000000
def w70 : Nat := 0xfffcfffcff00ff00
def w71 : Nat := 0xffaaff00ffaaff00
def w72 : Nat := 0xffffff00ffffcc00
def w73 : Nat := 0xfffffffffcfc0000
def w74 : Nat := 0xffccffcc00000000
def w75 : Nat := 0xffffaa00ffffaa00
def w76 : Nat := 0xfffff000fffff000
def w77 : Nat := 0x5555777755557777
def w78 : Nat := 0xff00ff00fc00fc00
def w79 : Nat := 0xfffc0000fcfc0000
def w80 : Nat := 0xa0a0a0a0a0a0a0a0
def w81 : Nat := 0xf0f0f0f0c0c0c0c0
def w82 : Nat := 0xfffffffff0f0f000
def w83 : Nat := 0xfcfcfcfcfc00fc00
def w84 : Nat := 0xf000f030f030f0
def w85 : Nat := 0xff000000ff0000
def w86 : Nat := 0xaaaaaaaa00000000
def w87 : Nat := 0xfffff0f0fffff0f0
def w88 : Nat := 0xf0f0f0f0f000f000
def w89 : Nat := 0xfcccfcccfcccfccc
def w90 : Nat := 0xfff0ff00fff0ff00
def w91 : Nat := 0xfff0fff0ff00ff00
def w92 : Nat := 0xffffffffffffff00
def w93 : Nat := 0xffffff00ffccff00
def w94 : Nat := 0xffff0000f0f00000
def w95 : Nat := 0xffff0000ff000000
def w96 : Nat := 0x5500ff005500ff00
def w97 : Nat := 0xfffffc00fffffc00
def w98 : Nat := 0xfffffcfcffff0000
def w99 : Nat := 0x33003300
def w100 : Nat := 0x5555ffff55550000
def w101 : Nat := 0xfc00fc30fc30fc
def w102 : Nat := 0xff00ff33cc33cc
def w103 : Nat := 0xccfcccfcfcfcfcfc
def w104 : Nat := 0xfdfdfffffcfcfcfc
def w105 : Nat := 0xf0f0c0c0f0f0c0c
def w106 : Nat := 0xff000000ff00
def w107 : Nat := 0xcccccc00cccccc00
def w108 : Nat := 0xff00f000ff00f000
def w109 : Nat := 0xffcc0000ffcc0000
def w110 : Nat := 0xffffcccccccccccc
def w111 : Nat := 0xfffff0f0ffff0000
def w112 : Nat := 0xffffffffaa00aa00
def w113 : Nat := 0xff00ff00aa000000
def w114 : Nat := 0xff00ff00ff00cc00
def w115 : Nat := 0xfff0ff00f0f00000
def w116 : Nat := 0xfffcff00fffcff00
def w117 : Nat := 0xff00ff00ff33ff
def w118 : Nat := 0xf000f000f000f0
def w119 : Nat := 0xf0c0f0c0f0c0f0c0
def w120 : Nat := 0xff00ff00
def w121 : Nat := 0xfafaf0f0fafaf0f0
def w122 : Nat := 0xaaaaa0a0aaaaa0a0
def w123 : Nat := 0xfff0fff000000000
def w124 : Nat := 0xfffff0f000000000
def w125 : Nat := 0x55555f5f55555f5f
def w126 : Nat := 0xff00ff00f0000000
def w127 : Nat := 0xfffcfffccccccccc
def w128 : Nat := 0xf5f5fffff0f0f0f0
def w129 : Nat := 0x5555ffff5400fc00
def w130 : Nat := 0xf000f000f000f00
def w131 : Nat := 0xffff0000ffff00
def w132 : Nat := 0x3333330033333300
def w133 : Nat := 0xccccffffcccccccc
def w134 : Nat := 0xfcfcccccfcfccccc
def w135 : Nat := 0xffaaffaaff00ff00
def w136 : Nat := 0xffffffccffffffcc
def w137 : Nat := 0xfff00000fff00000
def w138 : Nat := 0x33ffff0033ffff
def w139 : Nat := 0xf0a0f000f0a0f000
def w140 : Nat := 0xfaaaf000faaaf000
def w141 : Nat := 0xfafaf0f0aaaa0000
def w142 : Nat := 0xffaaff00aaaa0000
def w143 : Nat := 0xffffffffffaaff00
def w144 : Nat := 0xaaaaaa00aaaa0000
def w145 : Nat := 0xfcfcfcfcfcfc0000
def w146 : Nat := 0xffffff00f0f0f000
def w147 : Nat := 0xfffffffffcccfccc
def w148 : Nat := 0xfc00fc0000000000
def w149 : Nat := 0xf0c0f0c0c0c0c0c0
def w150 : Nat := 0xffcc0000cccc0000
def w151 : Nat := 0xf00ff0f0fffff
def w152 : Nat := 0xff00ff00cc00cc
def w153 : Nat := 0xff00ff0fffffff
def w154 : Nat := 0xff00ff55ffffff
def w155 : Nat := 0xffffff00cccccc
def w156 : Nat := 0x555555ff5555ffff
def w157 : Nat := 0xfffcf0f0fcfcf0f0
def w158 : Nat := 0x5555ffff5544ffcc
def w159 : Nat := 0xfffcff00fcfcfc00
def w160 : Nat := 0xafaaafaaafaaafaa
def w161 : Nat := 0xaa88aa88aa88aa88
def w162 : Nat := 0xaaaa0000aaaa
def w163 : Nat := 0xaa00aa00aa00aa
def w164 : Nat := 0xffcc0000ffcc
def w165 : Nat := 0xa0a08080a0a0808
def w166 : Nat := 0xcccc0000cccc
def w167 : Nat := 0xaaa0aaa0aaa0aaa
def w168 : Nat := 0x30003030303030
def w169 : Nat := 0xf0f0f0f0f0f00000
def w170 : Nat := 0xffccccccffcccccc
def w171 : Nat := 0xfffffffffff0fff0
def w172 : Nat := 0x5050f0f05050f0f0
def w173 : Nat := 0xfa00f000fa00f000
def w174 : Nat := 0xfafaf0f000000000
def w175 : Nat := 0xffaaff0000000000
def w176 : Nat := 0xaaaaaaaaaa88aa88
def w177 : Nat := 0xf0f0f0f0f0f0f000
def w178 : Nat := 0xfffcfffcffccffcc
def w179 : Nat := 0x33ffff3333ffff
def w180 : Nat := 0x5500ff5555ffff
def w181 : Nat := 0xff000033ff0000
def w182 : Nat := 0x55ff55ff55ff0000
def w183 : Nat := 0xfffffffffa00f000
def w184 : Nat := 0xaaaaaa0088888800
def w185 : Nat := 0xfffcff00fcfc0000
def w186 : Nat := 0x300ff0303ffff
def w187 : Nat := 0x3ffff0303ffff
def w188 : Nat := 0xff000033ff3300
def w189 : Nat := 0x555555ff777777ff
def w190 : Nat := 0xf5f5fffff4f4fcfc
def w191 : Nat := 0x5555ffff5555cccc
def w192 : Nat := 0xdd00ff00cc00cc00
def w193 : Nat := 0xddccffcccccccccc
def w194 : Nat := 0xaaaa0000aaaa2200
def w195 : Nat := 0xaaaa0000bbaa3300
def w196 : Nat := 0x5555ffff5555ddff

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13744632839234567870
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,128]
def s1_QM : List Nat := [1,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (170,3,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_2 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12463902152801692920
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(1,[(2,0,1)]),(2,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,64,128,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,4,256,512,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 5 5 127 9 7 128 72624976668147841 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[2,1,0,3,6,5,4,7]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[0xccc0ccc0ccc0ccc,w5,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
def s4_d_4 : List (List Nat) := [[0xc0c0c0c0c0c0c0c,w5,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 8 [0x51043322]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
theorem s4_n_4 : 3 = s4_d_4.length := rfl
set_option maxRecDepth 16384 in
def s4_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 11 [0x46672e151e1be0]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12298480628364278520
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(16711935,6,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,2,8,10,16,17,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s5_QM : List Nat := [1,2,4,256,1024,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [126944]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (85,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s6_s_0
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s6_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3457128415553531898
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (4369,3,[2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,13],[0,2,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192]
def s7_QM : List Nat := [1,4,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[2,0,1,3,4,5,6]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w5,w4,w17,w54],[0xaafaaafaaafaaafa,w4,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 3 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := [[w118,w5,w4,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1],[w5,w4,w3,w1,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 14 [0x32132112051204]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
theorem s7_n_4 : 4 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 11 [0x436521e12201fe0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 264567709162532590
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,6,[0,3,1,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(252645135,6,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,19,21,23,24,25],[0,4,8,12,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,524288,2097152,8388608,16777216,33554432]
def s8_QM : List Nat := [1,16,256,4096,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [126944]) s8_cfg (LevelN_nil true s8_T 5) rfl rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 772379121664133816
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (255,3,[0,2,1],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,512,2048]
def s9_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[1,0,4,2,3,5,6]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w118,w5,w3,w20],[w161,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w118,w5,w4,w3,w1],[w5,w4,w3,w1,w54],[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 9 [0x112435332]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 3 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 11 [0x42540e163e19e0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 182961526633267850
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,128,512]
def s10_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s10_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 787579002338282222
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s11_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s11_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 47526355761944824
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,4,[2,0,4,3],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (2863311530,4,[1,2,4,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (808464432,3,[3,4,0],true) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (65280,3,[1,2,0],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(858993459,4,[2,0,4,3],false),(3435973836,4,[0,2,3,4],false),(2863311530,4,[1,2,4,3],false),(808464432,3,[3,4,0],true),(16711935,4,[0,2,1,4],false),(65280,3,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
  · exact s13_s_5
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,11,12,14,15,19,21,23],[0,1,2,8,9,10,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,64,128,2048,4096,16384,32768,524288,2097152,8388608]
def s13_QM : List Nat := [1,2,4,256,512,1024,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[5,2,3,1,4,0,10,9,11,12,8,6,7]]
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[0xf0f00000f0f0,w5,w4,w3,w1,w0],[w163,w5,w4,w3,w0],[0x2222222222222222,w5,w3,w1,w0],[0x8888888888888888,w5,w3,w1,w0],[w80,w5,w4,w3,w1,w0],[w55,w5,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 27 [0x311335500e100440,0x1144142111e23]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
theorem s13_n_5 : 7 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 38 [0x1a00941228573365,0x435353002e210b10,0x2e01b20400]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
theorem s13_n_6 : 1 = s13_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 201539158568338124
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,512]
def s14_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 3093457196460944110
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s15_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 211109453807616750
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512]
def s16_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 211386599457357566
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(858993459,4,[0,2,3,4],false),(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,8,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s17_QM : List Nat := [1,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[0,1]]
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 4 [70112]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 3327647950551526958
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32]
def s18_QM : List Nat := [1,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_2 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
set_option maxRecDepth 16384 in
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 776882790012029640
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def s19_d_3 : List (List Nat) := [[0xcc00cc00cc00cc,w5,w3,w1],[0xa0a0a0a0a0a0a0a,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
theorem s19_n_3 : 2 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
def s19_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 4 [12816]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 768647447918069960
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(4278255360,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,11,14,15,17,19,21,23,25,27],[0,1,2,4,5,8,9,10,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s20_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s20_d_5 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 215613122155512574
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512]
def s21_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 283168147373949934
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512]
def s22_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 1880844493789993498
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (51,3,[0,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s23_s_0
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16]
def s23_QM : List Nat := [1,4,32,64,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 3 5 32 1057 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s23_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [480]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 17213583384201326306
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (255,3,[2,0,1],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(255,3,[2,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s24_QM : List Nat := [1,4,8,16,256,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s24_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 16384 in
theorem s24_n_3 : 1 = s24_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 3091586179857352
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (2863311530,5,[1,3,2,4],false) := mkSlice (w := 1) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (65535,4,[3,1,0,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s25_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(858993459,5,[0,3,2,4],false),(2863311530,5,[1,3,2,4],false),(50529027,4,[0,3,4],false),(252645135,6,[0,1,3,4],false),(572662306,4,[3,2,4],false),(16711935,5,[0,1,2,4],false),(65535,4,[3,1,0,2],false),(21845,3,[2,3,1],false),(3855,3,[0,3,1],false),(3435973836,4,[0,2,3,4],false),(13369548,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
  · exact s25_s_4
  · exact s25_s_5
  · exact s25_s_6
  · exact s25_s_7
  · exact s25_s_8
  · exact s25_s_9
  · exact s25_s_10
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(3,[(1,1,3)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(4,[]),(3,[]),(5,[]),(3,[(2,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(2,0,3)]),(1,[(3,2,3)]),(2,[(0,0,2)]),(4,[(3,1,2)]),(10,[]),(3,[(1,1,3),(0,0,4)]),(3,[(1,1,3),(3,0,4)]),(5,[(2,1,3)])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,19],[0,1,2,4,5,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,131072,524288]
def s25_QM : List Nat := [1,2,4,16,32,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 23 23 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[12,7,3,13,19,14,4,1,9,8,2,5,15,23,25,24],[10,20,21,26,17,32,6,30,27,0,31,29,28,18,16,34],[22,35,36,33,11]]
set_option maxRecDepth 16384 in
def s25_d_4 : List (List Nat) := [[w164,w85,w5,w4,w3],[0x505040405050404,w105,w1,w0,w47],[w165,w105,w4,w1,w0],[w165,w105,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [31595]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
theorem s25_n_4 : 4 = s25_d_4.length := rfl
set_option maxRecDepth 16384 in
def s25_d_5 : List (List Nat) := [[w166,w5,w3,w1,w0,w14],[w85,w5,w4,w3,w20,w0],[w5,w3,w1,w0,w47,w14],[w164,w5,w4,w3,w1,w0],[w105,w5,w4,w1,w0],[w105,w5,w1,w0,w47],[0x5555444455554444,w3,w1,w0,w47],[w67,w4,w3,w1,w0],[w67,w3,w1,w0,w47],[w5,w4,w3,w1,0xff00ffaaff00ffaa,w0],[w5,w4,w3,w1,w71,w0],[w5,w4,0xf0f0fafaf0f0fafa,w1,w0],[w5,0xccffccccccffcccc,w3,w1,w0],[w5,0xeeeecccceeeecccc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 63 [0x25662c3b2b5112b1,0xb7b221e4224b8b25,0x9b9b00112e40e17,0x3c01b1155116b6b0,0xe3551550e3552e0,1877]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
theorem s25_n_5 : 14 = s25_d_5.length := rfl
set_option maxRecDepth 16384 in
def s25_d_6 : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[w166,w5,w3,w1,w0],[w163,w5,w4,w3,w1,w0],[w85,w5,w4,w3,w1,w0],[0x3333000033330000,w5,w4,w3,w1,w0],[w8,w5,w4,w3,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w0,w47],[w5,w4,w3,w1,w0,w14],[w5,w3,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 14) (nx := s25_x_5) (decHints s25_P 184 [0x1e1b4c1b000e10e0,0xde74e0100ea80ab0,0x5c2b05e25e13e26,0xaa2e0aa1e5b0e11e,0x6c57e0110aa1e0,0x84bbbbb0e81e30e2,0xe41e30e62e0881e0,0x31e17c11e0112e31,0xe14e02e189c8c2e,0x4b86e21e52e23e12,0x3e1cb5122e108b50,0x52e21e31e71e41e2,0xe00b0bebeb1e4db,0x83e0b51512b3b101,0xe010103e6880e00e,0x3b01cae60c155fb2,0xe11e404]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
theorem s25_n_6 : 10 = s25_d_6.length := rfl
set_option maxRecDepth 16384 in
def s25_d_7 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (decHints s25_P 30 [0x2ba1ca3ba83e91e1,0xb7abcb7870c1e211,0x8b8fb85e9db4]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 16384 in
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 10000958525046164170
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,6,7,9,11,15],[0,2,4,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,64,128,512,2048,32768]
def s26_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12460524401540771052
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s27_QM : List Nat := [1,2,16,256,512,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s27_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 777445748555516618
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (255,3,[1,0,2],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s28_s_0
set_option maxRecDepth 16384 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,64,128,512,2048]
def s28_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s28_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 772590502774622968
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1431655765,4,[2,1,3,4],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (4042322160,4,[3,4,1,0],true) := mkSlice (w := 4) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (8738,3,[2,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (2863311530,6,[1,4,2,3],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (1347440720,3,[4,3,1],true) := mkSlice (w := 4) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (65535,6,[1,0,2,3],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (65280,3,[1,0,2],false) := mkSlice (w := 8) s29_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(13107,4,[0,2,3],false),(1431655765,4,[2,1,3,4],false),(4042322160,4,[3,4,1,0],true),(43690,4,[1,2,3],false),(16711935,4,[0,2,1,4],false),(4278255360,4,[0,1,2,4],false),(858980352,4,[0,2,3],false),(8738,3,[2,3],false),(2863311530,6,[1,4,2,3],false),(3435973836,4,[0,2,3,4],false),(1347440720,3,[4,3,1],true),(4294901760,6,[0,1,2,3],false),(16711680,3,[0,2,1],false),(3422604288,3,[0,2,4],false),(65535,6,[1,0,2,3],false),(65280,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
  · exact s29_s_3
  · exact s29_s_4
  · exact s29_s_5
  · exact s29_s_6
  · exact s29_s_7
  · exact s29_s_8
  · exact s29_s_9
  · exact s29_s_10
  · exact s29_s_11
  · exact s29_s_12
  · exact s29_s_13
  · exact s29_s_14
  · exact s29_s_15
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,0,1)]),(10,[]),(11,[(1,1,3)]),(12,[]),(13,[]),(14,[]),(11,[]),(14,[(0,2,3),(2,1,4)]),(14,[(0,2,3)]),(15,[]),(11,[(2,2,3)]),(14,[(3,2,3)])]
set_option maxRecDepth 16384 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,6,7,9,11,14,15,19,20,21,23,25,27],[0,1,2,8,10,12,13,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,16,32,64,128,512,2048,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s29_QM : List Nat := [1,2,4,256,1024,4096,8192,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 22 22 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_P : List (List Nat) := [[7,6,0,2,9,14,11,5,13,4,8,19,15,16,22,1],[21,3,28,24,26,23,18,25,12,27,17,10,20,29]]
set_option maxRecDepth 16384 in
def s29_d_4 : List (List Nat) := [[w167,w4,w3,w20,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [8]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
set_option maxRecDepth 16384 in
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxRecDepth 16384 in
def s29_d_5 : List (List Nat) := [[w5,w4,w17,w3,w20,w0],[w167,w4,w3,w1,w0],[0x8a8a8a8a8a8a8a8a,w4,w3,w1,w0],[w161,w4,w3,w1,w0],[w5,0xc0f0c0f0c0f0c0f0,w4,w3,w1,w0],[w5,w4,w119,w3,w1,w0],[w5,0xcfcccfcccfcccfcc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 28 [0x668fb93b4b4b863b,0x12121e600660c0e0,0x1e31e4]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
theorem s29_n_5 : 7 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
def s29_d_6 : List (List Nat) := [[w118,w5,w4,w3,w1,w0],[w130,w5,w4,w3,w1,w0],[0x3030303030303030,w5,w4,w3,w1,w0],[0x3300330033003300,w5,w4,w3,w1,w0],[w5,w4,w17,w3,w1,w0],[w5,w4,w3,w6,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w54,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 7) (nx := s29_x_5) (decHints s29_P 169 [0x63e0b92e54b6b6b7,0xb43e61c0b0b33e56,0xe5b111e80e322337,0x48b042e033730e81,0x2443e02e1977920e,0x19b330e41e011e24,0x90e12592e53e04e,0x3b9242699ab94b09,0x8bb0e933e8788bb9,0x23377912e23234e0,0x443e0cb70e01e10e,0x7eb73bdbdb2e40e7,0x51e61e11e22e1237,0x33220e71e30e733e,529]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
theorem s29_n_6 : 8 = s29_d_6.length := rfl
set_option maxRecDepth 16384 in
def s29_d_7 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 8) (nx := s29_x_6) (decHints s29_P 22 [0xbcb27b28b2eb2dea,0xbab3b2c9b2b2b1e1,0x3e2b1e1]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 16384 in
theorem s29_n_7 : 1 = s29_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 17213583418561064682
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s30_s_0
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)])]
set_option maxRecDepth 16384 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,2,4,8,12,16,18,19,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s30_QM : List Nat := [1,4,16,256,4096,65536,262144,524288,1048576,16777216,268435456]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s30_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
theorem s30_n_4 : 1 = s30_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 3381691970726276846
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s31_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s31_QM : List Nat := [1,16,256,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s31_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 16384 in
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 9838901514780462284
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (16711935,4,[1,0,4,2],false) := mkSlice (w := 0) s32_B s26_B s26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(16711935,4,[1,0,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,10,11,14,15,17,19,23,27,31],[0,1,4,5,8,9,12,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,131072,524288,8388608,134217728,2147483648]
def s32_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s32_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def stop_T : Nat := 6196109759511015424
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,26,27),(1,12,14),(2,8,12),(3,4,12),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,2,5,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,1,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,4,5,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[4,2,3,0,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,1,5,0],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,5,[5,4,1,2,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,5,[2,5,1,3],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,5,3,0],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,4,[2,4,1,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,4,5,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[2,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,3,1,2,4],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,7,[4,2,5,1,3],false),(1229782938247303441,6,[4,2,5,3],false),(17361641481138401520,7,[4,5,1,0,3],false),(2459565876494606882,6,[2,4,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(93823560602965,5,[2,5,1,3],false),(18446462603027742720,6,[2,1,5,3,0],false),(4294967295,6,[4,2,3,0,1],false),(18374686483949813760,4,[2,1,5,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(3689348814741910323,8,[2,4,5,3,0],false),(71777214294589695,5,[5,4,1,2,0],false),(187647121205930,5,[2,5,1,3],false),(3689292520605548544,4,[2,5,3,0],false),(868082074056920076,4,[4,5,0,3],false),(4294901760,4,[2,1,0,3],false),(4278255360,4,[2,4,1,0],false),(1085086035472220160,4,[1,5,3,0],false),(3674993371882992384,4,[2,4,5,0],false),(14355442858917939,4,[2,5,4,0],false),(4222189076152335,4,[1,5,4,0],false),(18446744069414584320,5,[0,3,1,2,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(2,[(0,0,3)]),(5,[]),(6,[]),(0,[(0,2,4)]),(3,[(0,2,3)]),(1,[(0,2,3)]),(7,[(0,0,3)]),(8,[(1,1,2)]),(0,[(3,2,4)]),(0,[(2,2,4)]),(8,[]),(0,[(1,2,4)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(3,[(3,2,3)]),(1,[(2,2,3)]),(9,[]),(10,[]),(4,[]),(2,[(0,0,4)]),(10,[(0,1,3)]),(4,[(0,0,4)]),(10,[(0,1,3),(1,2,5)]),(7,[]),(10,[(0,1,3),(1,1,3)]),(10,[(0,1,3),(1,1,3),(3,5,6)]),(11,[]),(12,[]),(2,[(1,0,4)]),(3,[(1,1,3)]),(9,[(1,1,4)]),(10,[(1,1,3)]),(0,[(1,0,4),(3,3,5)]),(4,[(1,0,4),(3,1,5)]),(2,[(1,0,4),(3,2,5)]),(6,[(2,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(10,[(1,1,3),(3,2,5)]),(10,[(3,1,3)]),(10,[(3,1,3),(1,2,5)]),(2,[(3,0,4)]),(18,[]),(10,[(2,1,3)]),(10,[(2,1,3),(1,2,5)]),(2,[(2,0,4),(1,1,5)]),(9,[(2,1,4)]),(2,[(2,0,4)]),(4,[(2,0,4)]),(9,[(0,3,4)]),(2,[(0,1,4)]),(10,[(0,2,3)]),(4,[(0,2,4)]),(9,[(0,3,4),(1,2,5)]),(9,[(0,3,4),(1,2,5),(1,0,6)]),(19,[]),(2,[(3,1,2)]),(9,[(0,3,4),(1,2,5),(2,0,6)]),(2,[(0,1,4),(1,2,5)]),(20,[]),(10,[(3,2,3)]),(2,[(1,1,4)]),(3,[(1,2,3)]),(9,[(1,3,4)]),(4,[(1,2,4),(0,3,5)]),(2,[(1,1,4),(0,3,5)]),(10,[(1,2,3)]),(4,[(1,2,4)]),(21,[]),(9,[(3,3,4)]),(2,[(3,1,4)]),(10,[(2,2,3)]),(2,[(2,1,4)]),(9,[(2,3,4)]),(4,[(2,2,4)]),(2,[(0,0,1)]),(10,[(0,1,2)]),(4,[(0,0,2)]),(2,[(1,0,1)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(2,[(2,0,1)]),(4,[(2,0,2)]),(10,[(3,1,2)]),(2,[(3,0,1),(1,2,5)]),(0,[(3,0,2),(1,3,5)]),(12,[(1,1,2)]),(2,[(3,0,1)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[12,13,18,19,20,21,22,23,26,28,29,30,32,33,34,35,36,37,38,39,48,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,24,25,27,31,40,41,42,43,44,45,46,47,49,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4096,8192,262144,524288,1048576,2097152,4194304,8388608,67108864,268435456,536870912,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,281474976710656,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,16384,32768,65536,131072,16777216,33554432,134217728,2147483648,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 96 96 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[6,15,7,28,44,63,43,42,50,67,45,71,35,87,47,91],[1,77,81,57,41,68,79,59,36,74,25,84,5,4,88,51],[61,21,17,76,0,22,32,11,31,10,18,20,2,3,23,96],[39,9,34,48,52,27,97,16,12,37,78,49,75,69,8,98],[99,46,89,55,54,80,26,40,104,103,101,102,100,90,56,82],[29,70,92,105,106,95,24,85,33,86,30,19,13,53,94,60],[108,107,65,62,64,14,38,72,73,93,66,113,111,116,119,114],[110,117,118,120,58,83,115,109,112]]
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w168,w8,w1,w11,w0,w2],[w8,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
theorem stop_n_5 : 2 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[0xff00ffff00ff00,w5,w4,w3,w1,w0],[w131,w5,w4,w3,w1,w2],[w8,w3,w1,w11,w0,w2],[w5,w3,w1,w11,w0,w12],[w168,w5,w1,w11,w0,w2],[0x303030003030300,w132,w5,w1,w0,w2],[0x3030000030303030,w5,w133,w1,w0,w2],[0x3030300030303000,w132,w5,w1,w0,w2],[w35,w4,w3,w1,w0,w2],[w5,w133,0xfcfcfffffcfcfcfc,w1,w0,w2],[w5,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 63 [0xec6d6df1ff1f8811,0xe740e53edd4dbdec,0x9b9b3e70e572f4d1,0xf5d5d1e9b779b9b7,0x9b111e7c2d2d1ec0,0x2fbd1e79b779b70e,0x92f770e570e58]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
theorem stop_n_6 : 11 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w12],[w120,w63,w5,w4,w3,w1,w0],[w120,w8,w4,w3,w1,w0,w2],[w106,w85,w5,w4,w3,w1,w2],[w63,w8,w4,w3,w1,w0,w2],[w8,w4,w3,w15,w1,w0,w2],[w8,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w28,w1,w14,w2],[w5,w4,w3,w15,w1,w0,w12],[0xffffff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff0000,w5,w4,w3,w1,w0,w2],[w132,w5,w3,w1,w0,w2],[w36,w4,w3,w1,w0,w2,w12],[w5,w4,w3,0xff000000ff00ff00,w1,w0,w2],[w5,w4,w3,0xff00ff000000ff00,w1,w0,w2],[w5,w4,w3,w45,w1,w0,w2],[w5,w4,w3,w1,0xff00ff00ffffff00,w0,w2],[w5,w4,w3,w1,0xff00ffffff00ff00,w0,w2],[w5,w4,w3,w1,w0,w52,w2],[w5,w4,w3,w1,w0,w2,0xffffffff0000ff00],[w5,w4,w3,w1,w0,w2,0xffffffff00ff0000],[w5,w4,w3,w1,w0,w2,w60],[w5,w133,w3,w1,w0,w2],[w5,w3,w1,w11,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 11) (nx := stop_x_6) (decHints stop_P 471 [0x54d441e81e1332e5,0xc2c5efc10e51e11e,0xf110220cccc2c1c1,0x1cc11cc1efc02f02,0x5e0d882e11ebcbd1,0xc011222e12c1c1c1,0xcc0e11e0d1a2fccc,0x40fcc3eec6d2e30f,0xcc2c1ccc1c2c1eec,0xe1022012fcccc2c,0xcd0f13ecd1cd0ecc,0xf5e1cc11c112c5e7,0xd4e10e51f10e0112,0xd5e450f1e51e100b,0xe60f5b5b2d2d0114,0x60f5e22e41d1d2c0,0x3e92e51e01e160f,0xd00e40e51e01e40e,0xea1c1c1e85b5b6d6,0x41ea3e8110e42e10,0xde0fb2fed7d7ded4,0xb72e9b1177f0f5d5,0x11ed7d5d5ded9b79,0x1177ded7ded3e27d,0xe41e25d75d71e25d,0xf5e7c0e61f110e22,0x441e13e4d2f11c2,0x40e13e94e511dc11,0xe63e96e55e00e62e,0xe15e96e5116d1108,0xc5e85e0dc1e10040,0x6d1106e62e11c112,0x1e13e61c1175e811,0x12c3e8bcbc7e01e4,0xe61e41e0441e01c1,0xc1c0ea5e8d7d07d0,0xd5e06e601dcdc662,0xe42c1c422f22f5e9,0xc112c5ead2d1ce05,0x71f79b779b009e11,0x232f32f11e2f771f,0xb01f7781f771e32e,0x1f1170e32e9b7119,0xe5c5e31e10e32ea7,0xf75544dc5e5c40fa,0x1e3f2f667711f791,0x650e350f0e4662e5,385910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
theorem stop_n_7 : 25 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w2],[0xffff0000,w5,w4,w3,w1,w0,w2],[w106,w5,w4,w3,w1,w0,w2],[0xffff00000000,w5,w4,w3,w1,w0,w2],[w85,w5,w4,w3,w1,w0,w2],[w63,w5,w4,w3,w1,w0,w2],[w8,w4,w3,w1,w0,w2],[w5,w4,w3,w28,w1,w0,w2],[w5,w4,w3,w15,w1,w0,w2],[w5,w4,w3,w1,w34,w0,w2],[w5,w4,w3,w1,w0,w14,w2],[w5,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w1,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 25) (nx := stop_x_7) (decHints stop_P 618 [0x1efd2cdc5eab5e6b,0x42dc240dc0e32c4,0x5e6b40fae6b0b4d4,0xc4fd9fd2e900feab,0x44d4344dc4dc48c8,0x2e3c8e048c8c33bd,0xe021f21f0e70f0e0,0xe022e013f0e003f0,0xf70f21f00fe3c04f,0xe038c8c31e070f21,0x1e231e00e38c8c31,0x25e3b9c9c1e22d2d,0x3e20e02c20e00f0e,0xf00f01e3b30e223f,0x2e2bcbc01100bc00,0xc11a00fe3bbc0bc0,0x50f2e26a00f2ead,0x22d2d1e22e6dc1dc,0x4b33f4b1e29c9c1e,0x3d3d1e21d1d1e23e,0x2e253f0e243f0e2,0x10bca1fa1f00e4b0,0x2fe4b1e32e2bcbc1,0x1e20e32eaa1f11a0,0xf0e02e4c8e0326e3,0x3e00e231f31f0e80,0xe90f02fe030e063f,0x80f1131f00fe4c2,0x50f2e0431f80f41e,0x35ebb5e7b0e02e40,0xb3341f41f0ea0f0e,0xae7b0e300e320e30,0x41f02febb5e7b11f,0x1e3a0f1141fa0f11,0xdbe9c2e3bd2e31e1,0xc1c2c1c2c04fe5b2,0x2201c2c1c2c1c222,0x2011f40f01ff0f0,0xc0e008fefb0cfe02,0x1f11b0f00b0fb0f1,0xb1fb0fb1fb0f1e0b,0xf030e073f3e00e2,0xe8b1e01dc1dc2e0e,0xf37ecb5e8bf0f03f,0x1d31c0e300fecb83,0x662e9333d342f42f,0xe320e3ab3e393f,0x6e3d0f4466dc0e3,0xf44c1f08fe0c0cfe,0x3e0c1fc1f1c0e0a3,0x3e33e091f0b3f4e3,0x2e2ce1b2e30e20e0,0x6fedb9e1b5b22e1b,0x2d1f11a1edb52f20,0x61d21c2e23d22c2e,0x3e2e0f0d1fad1f,0xb2281f0e235e21e4,0xb5bc3f7e0b01fae0,0xf1110f0afeeb5e0,0xf48c8c420f1110f2,0xf10f20f20f10f10,0x43d0f41e120f20f1,0x1210118c8c3e34d,0xfe1f01e2b4dab421,0xc02e2bcbc110bce1,0xd26d2e25b20038c8,0x2eae1f11a0afe2b2,0x1e11c2e22c238c8c,0x62f2e2d3f118c8c3,0x5e2300]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
theorem stop_n_8 : 13 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w4,w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 31 [0xfeac5e6c01fae6c,0xd3d1d3d1d3d1d3d0,0xf91fe0f1d3d1d3d1,0xf0f4d62fd0f11f40,0x50fbd52f81f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s33_T : Nat := 12298392341016521388
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (255,3,[0,1,2],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s33_s_0
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s33_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 3039917723274442
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (65535,4,[1,0,2,3],false) := mkSlice (w := 0) s34_B s33_B s33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(65535,4,[1,0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s34_s_0
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,6,7,10,11,14,15,17,19],[0,2,4,5,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,64,128,1024,2048,16384,32768,131072,524288]
def s34_QM : List Nat := [1,4,16,32,256,512,4096,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s34_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
theorem s34_n_4 : 1 = s34_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 12389028666517924846
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ p ∈ s35_Z, SliceProp true s35_R s35_T p := by
  intro p hp
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s35_s_0
set_option maxRecDepth 16384 in
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,32768]
def s35_QM : List Nat := [1,16,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s35_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s35_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2016]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 16384 in
theorem s35_n_4 : 1 = s35_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def cap_T : Nat := 6196109759511015424
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,5,1,3],false) := mkSlice (w := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (18374966859414961920,5,[2,4,1,5,0],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (4278255360,4,[2,4,1,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (4294967295,6,[4,2,3,0,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,1,5,0],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (176609055252640,4,[5,1,3],false) := mkSlice (w := 5) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (2863311530,5,[2,4,1,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,3,1,2,4],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (71777214294589695,5,[5,4,1,2,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,0,3,5],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,0,4,1],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_20 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_21 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,5,1,3],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_22 : SliceProp true stop_R stop_T (14355442858917939,4,[2,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_23 : SliceProp true stop_R stop_T (1426085120,3,[4,2,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_24 : SliceProp true stop_R stop_T (88304527626320,4,[5,1,3],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_25 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,1,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_26 : SliceProp true stop_R stop_T (12297641735351828480,4,[2,1,5,3],false) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_27 : SliceProp true stop_R stop_T (2863267840,3,[2,1,3],false) := mkSlice (w := 17) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_28 : SliceProp true stop_R stop_T (361700864190383365,4,[4,5,1,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_29 : SliceProp true stop_R stop_T (3674937296789962752,3,[2,5,0],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_30 : SliceProp true stop_R stop_T (18764712120593,4,[2,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_31 : SliceProp true stop_R stop_T (4278190080,3,[2,1,0],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_32 : SliceProp true stop_R stop_T (217020518463700992,3,[0,3,4],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_33 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,0,3],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_34 : SliceProp true stop_R stop_T (4042322160,4,[4,3,0,1],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_35 : SliceProp true stop_R stop_T (1224997790627664128,3,[4,2,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_36 : SliceProp true stop_R stop_T (47851476196393130,4,[5,4,1,2],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_37 : SliceProp true stop_R stop_T (17660905525264,3,[3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_38 : SliceProp true stop_R stop_T (2694881440,3,[4,3,1],false) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(3689348814741910323,8,[2,4,5,3,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(1229782938247303441,6,[4,2,5,3],false),(11574427654092267680,5,[4,5,1,3],false),(93823560602965,5,[2,5,1,3],false),(18374966859414961920,5,[2,4,1,5,0],false),(4278255360,4,[2,4,1,0],false),(4294967295,6,[4,2,3,0,1],false),(18374686483949813760,4,[2,1,5,0],false),(18446462603027742720,6,[2,1,5,3,0],false),(4294901760,4,[2,1,0,3],false),(176609055252640,4,[5,1,3],false),(2863311530,5,[2,4,1,3],false),(18446744069414584320,5,[0,3,1,2,4],true),(71777214294589695,5,[5,4,1,2,0],false),(3472328296227680304,6,[4,0,3,5],false),(1085102592318504960,4,[3,0,4,1],true),(868082074056920076,4,[4,5,0,3],false),(4222189076152335,4,[1,5,4,0],false),(1085086035472220160,4,[1,5,3,0],false),(5787213827046133840,5,[4,5,1,3],false),(14355442858917939,4,[2,5,4,0],false),(1426085120,3,[4,2,1],false),(88304527626320,4,[5,1,3],false),(17361641481138401520,7,[4,5,1,0,3],false),(12297641735351828480,4,[2,1,5,3],false),(2863267840,3,[2,1,3],false),(361700864190383365,4,[4,5,1,3],false),(3674937296789962752,3,[2,5,0],false),(18764712120593,4,[2,5,3],false),(4278190080,3,[2,1,0],false),(217020518463700992,3,[0,3,4],true),(13889313184910721216,4,[4,5,0,3],false),(4042322160,4,[4,3,0,1],false),(1224997790627664128,3,[4,2,5],false),(47851476196393130,4,[5,4,1,2],false),(17660905525264,3,[3,5],false),(2694881440,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
  · exact cap_s_20
  · exact cap_s_21
  · exact cap_s_22
  · exact cap_s_23
  · exact cap_s_24
  · exact cap_s_25
  · exact cap_s_26
  · exact cap_s_27
  · exact cap_s_28
  · exact cap_s_29
  · exact cap_s_30
  · exact cap_s_31
  · exact cap_s_32
  · exact cap_s_33
  · exact cap_s_34
  · exact cap_s_35
  · exact cap_s_36
  · exact cap_s_37
  · exact cap_s_38
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,4)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(0,2,3)]),(15,[]),(0,[(0,0,4),(1,0,2)]),(16,[]),(17,[]),(3,[(1,0,3)]),(2,[(1,0,4)]),(18,[]),(19,[]),(20,[]),(3,[(1,2,3)]),(3,[(0,1,3)]),(21,[]),(3,[(0,1,2)]),(22,[]),(23,[]),(0,[(1,2,3)]),(24,[]),(25,[(1,1,4)]),(24,[(1,0,1)]),(1,[(2,1,4),(0,0,3),(1,2,6)]),(1,[(1,1,4),(0,0,5)]),(3,[(1,0,3),(0,1,4)]),(1,[(1,3,4)]),(1,[(2,1,4),(1,3,4)]),(3,[(1,0,2)]),(1,[(2,1,4)]),(2,[(0,0,3)]),(26,[]),(25,[(0,1,4)]),(25,[(0,1,4),(1,2,5)]),(27,[]),(28,[]),(29,[]),(0,[(0,1,4),(0,2,3),(1,0,6)]),(13,[(1,0,2)]),(30,[]),(16,[(0,0,1)]),(16,[(0,0,1),(2,3,4)]),(31,[]),(1,[(1,1,4)]),(1,[(1,1,3)]),(3,[(1,1,2)]),(1,[(1,0,2),(1,2,3)]),(0,[(1,1,3),(0,0,5)]),(0,[(0,2,3),(1,1,3),(0,0,6)]),(32,[]),(33,[]),(34,[]),(1,[(1,0,2),(1,2,3),(1,3,4)]),(25,[(1,1,2),(0,4,5)]),(0,[(0,0,3),(1,1,3)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(35,[]),(0,[(0,2,4),(0,2,3),(1,0,6)]),(25,[(1,1,2),(1,1,4)]),(1,[(1,0,2),(1,1,4),(1,2,3)]),(1,[(1,0,2),(1,1,4),(1,2,3),(0,4,7)]),(0,[(0,2,3),(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(1,[(1,0,2),(1,2,3),(0,4,6)]),(0,[(0,2,3)]),(36,[(1,2,3)]),(1,[(1,0,2),(1,1,4)]),(0,[(1,1,2)]),(1,[(1,2,4)]),(2,[(0,0,2)]),(1,[(1,1,2)]),(37,[]),(1,[(1,2,3)]),(16,[(1,2,3)]),(1,[(1,1,4),(1,2,3)]),(1,[(1,1,4),(1,2,3),(0,4,6)]),(1,[(1,2,3),(0,4,5)]),(16,[(0,2,3)]),(2,[(2,2,4)]),(1,[(0,0,4)]),(1,[(0,0,4),(1,2,5)]),(1,[(0,0,4),(1,3,5)]),(38,[]),(1,[(1,1,3),(0,4,5)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_WS : List (List Nat) := [[w0,w2,w1,w4,w3,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15],[w16,w17,w19,w21,w18,w22,w20,w23,w25,w24,w26,w27,w29,w30,w28,w31],[w33,w32,w37,w34,w35,w40,w38,w39,w36,w43,w42,w41,w44,w46,w49,w48],[w45,w50,w51,w53,w52,w56,w59,w57,w58,w55,w62,w61,w66,w65,w60,w64],[w47,w70,w69,w68,w54,w73,w72,w78,w79,w63,w76,w77,w71,w74,w67,w75],[w84,w82,w81,w83,w93,w88,w89,w90,w91,w92,w87,w80,w86,w99,w103,w101],[w102,w97,w96,w104,w100,w94,w98,w95,w117,w116,w113,w115,w114,w108,w112,w110],[w111,w107,w109,w129,w128,w125,w126,w127,w121,w123,w124,w122,w159,w156,w158,w157],[w151,w152,w153,w154,w155,w147,w148,w149,w150,w144,w106,w138,w139,w119,w140,w141],[w142,w143,w146,w145,w135,w137,w134,w136,w196,w194,w195,w188,w189,w191,w192,w193],[w186,w187,w179,w181,w131,w190,w183,w184,w85,w180,w172,w173,w174,w175,w182,w177],[w185,w176,w169,w171,w178,w170,0x300ff333333ff,0xfdfcfffcfcfcfcfc,0x5555557755557777,0x5555575755557777,0x5555777755007700,0xff55ffffff44ffcc,0xf555fffff000f000,0xd0d0f0f0c0c0c0c0,0x5577000077770000,0xffffff0055ff0000],[0xfffcff00cccccc00,0xfffffc00cccccc00,0xff00ff5fff5fff,0xff0fff00ffffff,0xffffff0000ff00,0x5500ff0000000000,0x555555ff55ff55ff,0x5555ff005555ff00,0xff55ffffff00ff00,0xffffffff5500ff00,0x5555ffff55ffffff,0x5577557777777777,0xffffffff55ff0000,0xaaaaa8a8aaaa8888,0xaaaaaa88aaaa8888,0xfffcffccf0f00000],[0xfffff000ccccc000,0xffffff00f0f00000,0xfcfcfcfcfcfcfc00,0xfff0ff00f0f0f000,0xfcfcfc00cccccc00,0xffccf0c0ccccc0c0,0xfaf8faf8f8f8f8f8,0xfffff000fffff,0xff33ff00ff33ff,0xffffff00000000,0xa8a8a8a888888888,0xaa88aa8888888888,0xaaaa0000aa000000,0xaaaaaa00aa00aa00,0xaaaaaaaaa000a000,0xaaaaaaaaaa000000],[0xfafafafafaf0faf0,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaaaaa00,0xf0a0f0a0f000f000,0xf0f0f000f000f000,0xf0f0f0c0f0f0f0c0,0xfaaafaaaf000f000,0xfaf0faf0aa00aa00,0xff00f000ff000000,0xff00ff00a000a000,0xffffff00fffff000,0xffccffccffcc0000,0xffccffccffcccccc,0xfff0f0f0ff000000,0xfff0fff0fff00000,0xfffcffccfffcffcc],[0xffff0000f0000000,0xfffff000f000f000,0xfffff0f0ff00f000,0xffffff00fff0ff00,0xffffffccff00ff00,0xffffffccffccffcc,0xfffffff0ff00ff00,0xfffffffffcfccccc,0xffffffffff00cc00,0xffffffffff00f000,0xffffffffffcc0000,0xffffffffffcccccc,0xfffffffffff00000,0xfffffffffff0ff00,0xfcfc0000cccc0000,0xfffffcfcffffcccc],[0xffcccccccccccccc,0xffffffccffffcccc,0xff00000000000000,0xff00cc00ff00cc00,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0xffffaaaaffff0000,0xffffcccc00000000,0xffffffffa0a0a0a0]]
def decD16 (WS : List (List Nat)) (B t : Nat) (bs : List (List Nat)) : List (List EntM) := bs.map (decD WS B t)

abbrev PairV := Nat × Nat
abbrev ChainV := Nat × Nat × Nat × Nat

def PairP (T : Nat) (x : PairV) : Prop :=
  ∃ p q, p < 64 ∧ q < 64 ∧ p ≠ q ∧ T.testBit p = true ∧ T.testBit q = false ∧
    x.1 = Nat.pow 2 p ∧ x.2 = Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)

def ChainP (T : Nat) (x : ChainV) : Prop :=
  ∃ r1 r2 r3 r4, r1 < 64 ∧ r2 < 64 ∧ r3 < 64 ∧ r4 < 64 ∧
    r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4 ∧ r2 ≠ r3 ∧ r2 ≠ r4 ∧ r3 ≠ r4 ∧
    T.testBit r1 = true ∧ T.testBit r2 = false ∧ T.testBit r3 = true ∧ T.testBit r4 = false ∧
    x = (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))),
         Nat.pow 2 r4,
         Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4),
         Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4)))

def pairRawOK (T : Nat) (p : Nat × Nat) : Bool :=
  Nat.blt p.1 64 && Nat.blt p.2 64 && !(Nat.beq p.1 p.2) && T.testBit p.1 && !(T.testBit p.2)

def mkPairV (p : Nat × Nat) : PairV :=
  (Nat.pow 2 p.1, Nat.lor (Nat.pow 2 p.1) (Nat.pow 2 p.2))

theorem mkPairV_ok {T : Nat} {p : Nat × Nat} (h : pairRawOK T p = true) : PairP T (mkPairV p) := by
  simp only [pairRawOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, hne⟩, htp⟩, htq⟩ := h
  refine ⟨p.1, p.2, hp, hq, ?_, htp, htq, rfl, rfl⟩
  intro he; rw [he, Nat.beq_refl] at hne; exact Bool.noConfusion hne

def chainRawOK (T : Nat) (c : Nat × Nat × Nat × Nat) : Bool :=
  let r1 := c.1; let r2 := c.2.1; let r3 := c.2.2.1; let r4 := c.2.2.2
  Nat.blt r1 64 && Nat.blt r2 64 && Nat.blt r3 64 && Nat.blt r4 64 &&
  !(Nat.beq r1 r2) && !(Nat.beq r1 r3) && !(Nat.beq r1 r4) &&
  !(Nat.beq r2 r3) && !(Nat.beq r2 r4) && !(Nat.beq r3 r4) &&
  T.testBit r1 && !(T.testBit r2) && T.testBit r3 && !(T.testBit r4)

def mkChainV (c : Nat × Nat × Nat × Nat) : ChainV :=
  let m4 := Nat.pow 2 c.2.2.2
  let m34 := Nat.lor (Nat.pow 2 c.2.2.1) m4
  let m234 := Nat.lor (Nat.pow 2 c.2.1) m34
  let m1234 := Nat.lor (Nat.pow 2 c.1) m234
  (m1234, m4, m34, m234)

theorem mkChainV_ok {T : Nat} {c : Nat × Nat × Nat × Nat} (h : chainRawOK T c = true) : ChainP T (mkChainV c) := by
  simp only [chainRawOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, n12⟩, n13⟩, n14⟩, n23⟩, n24⟩, n34⟩, t1⟩, t2⟩, t3⟩, t4⟩ := h
  have ne_of : ∀ {a b : Nat}, Nat.beq a b = false → a ≠ b := fun hf he => by rw [he, Nat.beq_refl] at hf; exact Bool.noConfusion hf
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, h1, h2, h3, h4, ne_of n12, ne_of n13, ne_of n14, ne_of n23, ne_of n24, ne_of n34, t1, t2, t3, t4, rfl⟩

def pair1 (m mp mpq e : Nat) : Bool :=
  bif Nat.beq m 0 then !(Nat.beq (Nat.land e mpq) mp)
  else let v := Nat.land e mpq; Nat.beq v 0 || Nat.beq v mpq

def pairF (m mp mpq : Nat) (l : List Nat) : Bool :=
  bif Nat.beq m 0 then l.all (fun e => !(Nat.beq (Nat.land e mpq) mp))
  else l.all (fun e => let v := Nat.land e mpq; Nat.beq v 0 || Nat.beq v mpq)

theorem pairF_cons {m mp mpq e : Nat} {l : List Nat}
    (he : pair1 m mp mpq e = true) (hl : pairF m mp mpq l = true) :
    pairF m mp mpq (e :: l) = true := by
  unfold pair1 at he; unfold pairF at hl ⊢
  cases hm : Nat.beq m 0
  · rw [hm] at he hl; simp only [Bool.cond_false, List.all_cons, Bool.and_eq_true] at he hl ⊢; exact ⟨he, hl⟩
  · rw [hm] at he hl; simp only [Bool.cond_true, List.all_cons, Bool.and_eq_true] at he hl ⊢; exact ⟨he, hl⟩

theorem pow2_tb (k i : Nat) : (Nat.pow 2 k).testBit i = decide (k = i) := by
  change (2 ^ k).testBit i = decide (k = i)
  exact Nat.testBit_two_pow

theorem pairF_ok {T k m : Nat} {x : PairV} {l : List Nat}
    (hP : PairP T x) (h : pairF m x.1 x.2 l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  obtain ⟨p, q, hp, hq, hne, htp, htq, hx1, hx2⟩ := hP
  rw [hx1, hx2] at h
  intro n run
  let r : Row := ⟨p, hp⟩; let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans htp
  have ts : bit s (W T) = false := (bit_W s T).trans htq
  unfold pairF at h
  cases hm : Nat.beq m 0
  · rw [hm] at h; simp only [Bool.cond_false, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨v, hv, hne'⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hc := h e he
    have hp_tb : (Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))).testBit p = e.testBit p := by
      rw [tb_land, tb_lor, pow2_tb, pow2_tb]; simp
    have hq_tb : (Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))).testBit q = e.testBit q := by
      rw [tb_land, tb_lor, pow2_tb, pow2_tb]; simp
    rcases hc with hc | hc
    · have eq0 := Nat.eq_of_beq_eq_true hc
      apply hne'; rw [bit_W, bit_W, ← hp_tb, ← hq_tb, eq0]; simp only [Nat.zero_testBit]
    · have eq1 := Nat.eq_of_beq_eq_true hc
      apply hne'; rw [bit_W, bit_W, ← hp_tb, ← hq_tb, eq1, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb]; simp
  · rw [hm] at h; simp only [Bool.cond_true, List.all_eq_true, Bool.not_eq_true'] at h
    have lr : LeS (l.map W).toFinset r s := by
      intro v hv hre
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      rw [bit_W] at hre ⊢
      cases hqe : e.testBit q
      · exfalso
        have eqp : Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [tb_land, tb_lor, pow2_tb, pow2_tb]
          by_cases hip : p = i
          · subst hip; simp only [decide_true, Bool.true_or, Bool.and_true]; exact hre
          · by_cases hiq : q = i
            · subst hiq; simp only [hqe, Bool.false_and, decide_eq_false hne]
            · simp only [decide_eq_false hip, decide_eq_false hiq, Bool.or_false, Bool.and_false]
        have hc := h e he; rw [eqp, Nat.beq_refl] at hc; exact Bool.noConfusion hc
      · rfl
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this

def chain1 (m1234 m4 m34 m234 e : Nat) : Bool :=
  let v := Nat.land e m1234
  Nat.beq v 0 || Nat.beq v m4 || Nat.beq v m34 || Nat.beq v m234 || Nat.beq v m1234

def chainF (m m1234 m4 m34 m234 : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (chain1 m1234 m4 m34 m234)

theorem chainF_ok {T k m : Nat} {x : ChainV} {l : List Nat}
    (hC : ChainP T x) (h : chainF m x.1 x.2.1 x.2.2.1 x.2.2.2 l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, t1, t2, t3, t4, rfl⟩ := hC
  simp only [chainF, chain1, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hm, hl⟩ := h
  intro n run
  let p1 : Row := ⟨r1, h1⟩; let p2 : Row := ⟨r2, h2⟩; let p3 : Row := ⟨r3, h3⟩; let p4 : Row := ⟨r4, h4⟩
  have tb_v : ∀ e i, (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit i =
      (e.testBit i && (decide (r1 = i) || decide (r2 = i) || decide (r3 = i) || decide (r4 = i))) := by
    intro e i; rw [tb_land, tb_lor, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb]; simp [Bool.or_assoc]
  have mono_e : ∀ e ∈ l, (e.testBit r1 = true → e.testBit r2 = true) ∧
      (e.testBit r2 = true → e.testBit r3 = true) ∧ (e.testBit r3 = true → e.testBit r4 = true) := by
    intro e he
    have hc := hl e he
    have e1 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r1 = e.testBit r1 := by rw [tb_v]; simp
    have e2 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r2 = e.testBit r2 := by rw [tb_v]; simp
    have e3 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r3 = e.testBit r3 := by rw [tb_v]; simp
    have e4 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r4 = e.testBit r4 := by rw [tb_v]; simp
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq] at e1 e2 e3 e4; simp only [Nat.zero_testBit] at e1 e2 e3 e4
      exact ⟨(fun h => by rw [← e1] at h; cases h), (fun h => by rw [← e2] at h; cases h), (fun h => by rw [← e3] at h; cases h)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n14.symm]
      have b2 : e.testBit r2 = false := by rw [← e2]; simp [n24.symm]
      have b3 : e.testBit r3 = false := by rw [← e3]; simp [n34.symm]
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun h => by rw [b2] at h; cases h), (fun h => by rw [b3] at h; cases h)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, pow2_tb, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n13.symm, n14.symm]
      have b2 : e.testBit r2 = false := by rw [← e2]; simp [n23.symm, n24.symm]
      have b4 : e.testBit r4 = true := by rw [← e4]; simp
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun h => by rw [b2] at h; cases h), (fun _ => b4)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n12.symm, n13.symm, n14.symm]
      have b3 : e.testBit r3 = true := by rw [← e3]; simp
      have b4 : e.testBit r4 = true := by rw [← e4]; simp
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun _ => b3), (fun _ => b4)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb] at e2 e3 e4
      exact ⟨(fun _ => by rw [← e2]; simp), (fun _ => by rw [← e3]; simp), (fun _ => by rw [← e4]; simp)⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  exact (run.markov).2 hm p1 p2 p3 p4
    (le p1 p2 fun x hx => (mono_e x hx).1)
    (le p2 p3 fun x hx => (mono_e x hx).2.1)
    (le p3 p4 fun x hx => (mono_e x hx).2.2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

theorem pairF_sub {m mp mpq : Nat} {l sub : List Nat} (hsub : ∀ x ∈ sub, x ∈ l)
    (h : pairF m mp mpq l = true) : pairF m mp mpq sub = true := by
  unfold pairF at h ⊢
  cases hm : Nat.beq m 0
  · rw [hm] at h; simp only [Bool.cond_false, List.all_eq_true] at h ⊢; exact fun x hx => h x (hsub x hx)
  · rw [hm] at h; simp only [Bool.cond_true, List.all_eq_true] at h ⊢; exact fun x hx => h x (hsub x hx)

theorem chainF_sub {m m1 m2 m3 m4 : Nat} {l sub : List Nat} (hsub : ∀ x ∈ sub, x ∈ l)
    (h : chainF m m1 m2 m3 m4 l = true) : chainF m m1 m2 m3 m4 sub = true := by
  simp only [chainF, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => h.2 x (hsub x hx)⟩

def autoK2 (m : Nat) (ps : List PairV) (cs : List ChainV) (z x : Nat) : Bool :=
  ps.any (fun p => pair1 m p.1 p.2 z && pair1 m p.1 p.2 x) ||
  cs.any (fun c => chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 z && chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 x)

def autoK1 (m : Nat) (ps : List PairV) (cs : List ChainV) (z : Nat) : Bool :=
  ps.any (fun p => pair1 m p.1 p.2 z) ||
  cs.any (fun c => chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 z)

theorem autoK2_ok {T k m z x : Nat} {AP : List PairV} {AC : List ChainV} {rest : List Nat}
    (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (h : autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                  (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x = true) :
    (∀ n, ¬LiveM (W T) n k m ((z :: x :: rest).map W).toFinset) ∧
    (∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset) := by
  simp only [autoK2, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨p, hp, hz, hx⟩ | ⟨c, hc, hz, hx⟩
  · rw [List.mem_filter] at hp
    have hpr := pairF_cons hz (pairF_cons hx hp.2)
    have hps := pairF_cons hz hp.2
    exact ⟨pairF_ok (hAP p hp.1) hpr, pairF_ok (hAP p hp.1) hps⟩
  · cases hm : Nat.ble m 1
    · rw [hm] at hc; simp only [Bool.false_eq_true, ite_false, List.not_mem_nil] at hc
    · rw [hm] at hc; simp only [ite_true, List.mem_filter] at hc
      have hcr : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: x :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hx, hc.2, Bool.and_self]
      have hcs : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hc.2, Bool.and_self]
      exact ⟨chainF_ok (hAC c hc.1) hcr, chainF_ok (hAC c hc.1) hcs⟩

theorem autoK1_ok {T k m z : Nat} {AP : List PairV} {AC : List ChainV} {rest : List Nat}
    (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (h : autoK1 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                  (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z = true) :
    ∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset := by
  simp only [autoK1, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨p, hp, hz⟩ | ⟨c, hc, hz⟩
  · rw [List.mem_filter] at hp
    exact pairF_ok (hAP p hp.1) (pairF_cons hz hp.2)
  · cases hm : Nat.ble m 1
    · rw [hm] at hc; simp only [Bool.false_eq_true, ite_false, List.not_mem_nil] at hc
    · rw [hm] at hc; simp only [ite_true, List.mem_filter] at hc
      have hcs : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hc.2, Bool.and_self]
      exact chainF_ok (hAC c hc.1) hcs

theorem get16_mem_of {α : Type} {cs : List (List α)} {i : Nat} {x : α}
    (h : get16 cs i = some x) : ∃ b ∈ cs, x ∈ b := by
  unfold get16 at h
  cases hb : nth cs (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ⟨blk, nth_mem hb, nth_mem h⟩

def LevelM16 (T : Nat) (X : List (List EntM)) : Prop := ∀ b ∈ X, ∀ e ∈ b, DeadN T e
theorem LevelM16_nil (T : Nat) : LevelM16 T [] := fun _ h => by cases h
theorem LevelM16_append {T X1 X2} (h1 : LevelM16 T X1) (h2 : LevelM16 T X2) : LevelM16 T (X1 ++ X2) := by
  intro b hb e he; rcases List.mem_append.mp hb with h | h
  · exact h1 b h e he
  · exact h2 b h e he

abbrev HSt := List Nat × Nat × Nat

def popH (st : HSt) : Option (Nat × HSt) :=
  match st.2.2 with
  | n + 1 => some (Nat.mod st.2.1 1024, (st.1, Nat.div st.2.1 1024, n))
  | 0 =>
    match st.1 with
    | [] => none
    | w :: ws => some (Nat.mod w 1024, (ws, Nat.div w 1024, 23))

def hintOKF (cuts : List (List CutV)) (cLen : Nat)
    (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat)
    (D : List (List EntM)) (kid : List Nat) (k m h : Nat) : Nat :=
  bif Nat.blt h cLen then
    match get16 cuts h with
    | some c => bif cutState k kid c then 1 else 0
    | none => 0
  else
  let h1 := Nat.sub h cLen
  bif Nat.blt h1 pLen then
    match get16 PM h1 with
    | some p => bif pairF m p.1 p.2 kid then 2 else 0
    | none => 0
  else
  let h2 := Nat.sub h1 pLen
  bif Nat.blt h2 chLen then
    match get16 CM h2 with
    | some c => bif chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 kid then 2 else 0
    | none => 0
  else
  match get16 D (Nat.sub h2 chLen) with
  | some e =>
    bif Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    then 1 else 0
  | none => 0

theorem hintOKF_ok {R : List Nat} {Tp T : Nat}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x)
    (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x)
    (hD : LevelM16 T D)
    {kid : List Nat} {k m h : Nat}
    (hr : Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h) 0 = false) :
    ((kid.map W).Nodup → ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset) ∧
    (Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h) 2 = true →
      ∀ sub : List Nat, (∀ x ∈ sub, x ∈ kid) → ∀ n, ¬LiveM (W T) n k m (sub.map W).toFinset) := by
  unfold hintOKF at hr ⊢
  cases hc : Nat.blt h cLen
  · rw [hc] at hr; simp only [Bool.cond_false] at hr ⊢
    cases hp : Nat.blt (Nat.sub h cLen) pLen
    · rw [hp] at hr; simp only [Bool.cond_false] at hr ⊢
      cases hch : Nat.blt (Nat.sub (Nat.sub h cLen) pLen) chLen
      · rw [hch] at hr; simp only [Bool.cond_false] at hr ⊢
        cases hd : get16 D (Nat.sub (Nat.sub (Nat.sub h cLen) pLen) chLen) with
        | none => rw [hd] at hr; exact Bool.noConfusion hr
        | some e =>
          rw [hd] at hr; dsimp only at hr ⊢
          cases hev : (Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1))
          · rw [hev] at hr; exact Bool.noConfusion hr
          · rw [hev] at hr; simp only [Bool.cond_true] at hr ⊢
            refine ⟨fun nd n run => ?_, fun h2 => Bool.noConfusion h2⟩
            obtain ⟨blk, hblk, heblk⟩ := get16_mem_of hd
            have de := hD blk hblk e heblk
            simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hev
            obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := hev
            have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
              intro v hv
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
              obtain ⟨y', hy', e'⟩ := List.any_eq_true.mp (hsub x hx)
              rw [← Nat.eq_of_beq_eq_true e']
              exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
            have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
              apply Finset.eq_of_subset_of_card_le sub
              rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
              exact (List.toFinset_card_le _).trans (by rw [List.length_map])
            exact de n (eq ▸ run.mono hk hm)
      · rw [hch] at hr; simp only [Bool.cond_true] at hr ⊢
        cases hgc : get16 CM (Nat.sub (Nat.sub h cLen) pLen) with
        | none => rw [hgc] at hr; exact Bool.noConfusion hr
        | some c =>
          rw [hgc] at hr; dsimp only at hr ⊢
          cases hcf : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 kid
          · rw [hcf] at hr; exact Bool.noConfusion hr
          · rw [hcf] at hr; simp only [Bool.cond_true] at hr ⊢
            obtain ⟨blk, hblk, hcblk⟩ := get16_mem_of hgc
            have hC := hCM blk hblk c hcblk
            exact ⟨fun _ => chainF_ok hC hcf, fun _ sub hsub => chainF_ok hC (chainF_sub hsub hcf)⟩
    · rw [hp] at hr; simp only [Bool.cond_true] at hr ⊢
      cases hgp : get16 PM (Nat.sub h cLen) with
      | none => rw [hgp] at hr; exact Bool.noConfusion hr
      | some p =>
        rw [hgp] at hr; dsimp only at hr ⊢
        cases hpf : pairF m p.1 p.2 kid
        · rw [hpf] at hr; exact Bool.noConfusion hr
        · rw [hpf] at hr; simp only [Bool.cond_true] at hr ⊢
          obtain ⟨blk, hblk, hpblk⟩ := get16_mem_of hgp
          have hP := hPM blk hblk p hpblk
          exact ⟨fun _ => pairF_ok hP hpf, fun _ sub hsub => pairF_ok hP (pairF_sub hsub hpf)⟩
  · rw [hc] at hr; simp only [Bool.cond_true] at hr ⊢
    cases hgu : get16 cuts h with
    | none => rw [hgu] at hr; exact Bool.noConfusion hr
    | some c =>
      rw [hgu] at hr; dsimp only at hr ⊢
      cases hcs : cutState k kid c
      · rw [hcs] at hr; exact Bool.noConfusion hr
      · rw [hcs] at hr; simp only [Bool.cond_true] at hr ⊢
        obtain ⟨blk, hblk, hcblk⟩ := get16_mem_of hgu
        exact ⟨fun nd n => stateCut (hcuts blk hblk c hcblk) hraw nd hcs n m, fun h2 => Bool.noConfusion h2⟩

def chkOneF (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (kid : List Nat) (k m : Nat) (st : HSt) : Option (Bool × HSt) :=
  match popH st with
  | none => none
  | some (h, st') =>
    let r := hintOKF cuts cLen PM pLen CM chLen D kid k m h
    bif Nat.beq r 0 then none else some (Nat.beq r 2, st')

theorem chkOneF_ok {R : List Nat} {Tp T : Nat}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x)
    (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x)
    (hD : LevelM16 T D)
    {kid : List Nat} {k m : Nat} {st st' : HSt} {subFlag : Bool}
    (hc : chkOneF cuts cLen PM pLen CM chLen D kid k m st = some (subFlag, st')) :
    ((kid.map W).Nodup → ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset) ∧
    (subFlag = true → ∀ sub : List Nat, (∀ x ∈ sub, x ∈ kid) → ∀ n, ¬LiveM (W T) n k m (sub.map W).toFinset) := by
  unfold chkOneF at hc
  cases hp : popH st with
  | none => rw [hp] at hc; cases hc
  | some pair =>
    rcases pair with ⟨h0, st0⟩; rw [hp] at hc; dsimp only at hc
    cases hr : Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h0) 0
    · rw [hr] at hc; simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at hc
      have hok := hintOKF_ok hraw hcuts hPM hCM hD hr
      exact ⟨hok.1, fun hf => hok.2 (hc.1.trans hf)⟩
    · rw [hr] at hc; simp only [Bool.cond_true] at hc; cases hc

def chkOpF (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (ps : List PairV) (cs : List ChainV)
    (s rest : List Nat) (a b o k1 m : Nat) (needTT needTF needFF : Bool) (st : HSt) : Option HSt :=
  let z := nb o a b
  bif Nat.beq z 0 || Nat.beq z full || mem1 z s then some st else
  let st1 := if needTT then
    match chkOneF cuts cLen PM pLen CM chLen D (z :: a :: b :: rest) k1 m st with
    | none => none
    | some (_, st') => some st'
    else some st
  match st1 with
  | none => none
  | some st1 =>
  let st2 := if needTF then
    let rA := if autoK2 m ps cs z a then some (true, st1)
      else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1
    match rA with
    | none => none
    | some (sub1, st1') =>
      let rB := if autoK2 m ps cs z b then some (true, st1')
        else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1'
      match rB with
      | none => none
      | some (sub2, st2') => some (sub1 || sub2, st2')
    else some (false, st1)
  match st2 with
  | none => none
  | some (ffDead, st2) =>
  if needFF && !ffDead then
    if autoK1 m ps cs z then some st2
    else match chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k1 m st2 with
      | none => none
      | some (_, st3) => some st3
  else some st2

def chkPairF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (a b k1 m : Nat) (needTT needTF needFF : Bool) (st : HSt) : Option HSt :=
  let rest := delN b (delN a s)
  let ps := AP.filter (fun p => pairF m p.1 p.2 rest)
  let cs := if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
  match chkOpF cuts cLen PM pLen CM chLen D ps cs s rest a b 0 k1 m needTT needTF needFF st with
  | none => none
  | some st1 => chkOpF cuts cLen PM pLen CM chLen D ps cs s rest a b 1 k1 m needTT needTF needFF st1

def goBsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (a k1 m : Nat) (needTT needTF needFF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | b :: bs, st =>
    match chkPairF AP AC cuts cLen PM pLen CM chLen D s a b k1 m needTT needTF needFF st with
    | none => none
    | some st1 => goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st1

def goPairsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (k1 m : Nat) (needTT needTF needFF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | a :: bs, st =>
    match goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st with
    | none => none
    | some st1 => goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF bs st1

def goNotsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (k m1 : Nat) (needT needF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | a :: as, st =>
    let z := Nat.xor a full
    let stNext :=
      bif mem1 z s then some st else
      let rest := delN a s
      let ps := AP.filter (fun p => pairF m1 p.1 p.2 rest)
      let cs := if Nat.ble m1 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
      let st1 := if needT then
        if autoK2 m1 ps cs z a then some (true, st)
        else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k m1 st
        else some (false, st)
      match st1 with
      | none => none
      | some (fDead, st1') =>
        if needF && !fDead then
          if autoK1 m1 ps cs z then some st1'
          else match chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k m1 st1' with
            | none => none
            | some (_, st2) => some st2
        else some st1'
    match stNext with
    | none => none
    | some st' => goNotsF AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF as st'

def stOKF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (T : Nat) (e : EntM) (st : HSt) : Option HSt :=
  let s := e.1; let k := e.2.1; let m := e.2.2
  bif asc s && !(mem1 T s) then
    let len := s.length
    let st1 := if Nat.blt 0 k then
      let k1 := k - 1
      goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m
        (Nat.ble (len + 1) (k1 + 1)) (Nat.ble len (k1 + 1)) (Nat.ble (len - 1) (k1 + 1)) s st
    else some st
    match st1 with
    | none => none
    | some st1 =>
      if Nat.blt 0 m then
        goNotsF AP AC cuts cLen PM pLen CM chLen D s k (m - 1)
          (Nat.ble (len + 1) (k + 1)) (Nat.ble len (k + 1)) s st1
      else some st1
  else none

def loopBlkF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM)) (T : Nat) : List EntM → HSt → Option HSt
  | [], st => some st
  | e :: es, st =>
    match stOKF AP AC cuts cLen PM pLen CM chLen D T e st with
    | none => none
    | some st' => loopBlkF AP AC cuts cLen PM pLen CM chLen D T es st'

def loopF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM)) (T : Nat) : List (List EntM) → HSt → Bool
  | [], _ => true
  | b :: bs, st =>
    match loopBlkF AP AC cuts cLen PM pLen CM chLen D T b st with
    | none => false
    | some st' => loopF AP AC cuts cLen PM pLen CM chLen D T bs st'

theorem delN_len {w : Nat} : ∀ (l : List Nat), w ∈ l → (delN w l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold delN
    by_cases e : x = w
    · subst e; simp only [Nat.beq_refl, Bool.cond_true, List.length_cons]
    · simp only [nbeq e, Bool.cond_false, List.length_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl e
      · have ih := delN_len xs h; omega

theorem delN_mem_of_ne {w x : Nat} (hne : x ≠ w) : ∀ (l : List Nat), x ∈ l → x ∈ delN w l
  | [], h => by cases h
  | y :: ys, h => by
    unfold delN
    by_cases e : y = w
    · subst e; simp only [Nat.beq_refl, Bool.cond_true]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hne
      · exact h
    · simp only [nbeq e, Bool.cond_false]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_mem_of_ne hne ys h)

theorem mem_suffix_pair {a b : Nat} : ∀ (l : List Nat), asc l = true → a ∈ l → b ∈ l → a < b →
    ∃ bs, (a :: bs) <:+ l ∧ b ∈ bs := by
  intro l; induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    intro hasc ha hb hab
    have hasc' : asc xs = true := by
      cases xs with | nil => rfl | cons y ys => unfold asc at hasc; simp only [Bool.and_eq_true] at hasc; exact hasc.2
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact ⟨xs, List.suffix_refl _, hb'⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exfalso
        have hlt : ∀ y ∈ xs, b < y := by
          have : ∀ (u : Nat) (us : List Nat), asc (u :: us) = true → ∀ y ∈ us, u < y := by
            intro u us; induction us generalizing u with
            | nil => intro _ _ hy; cases hy
            | cons v vs ih2 =>
              intro h y hy; unfold asc at h; simp only [Bool.and_eq_true, Nat.blt_eq] at h
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact h.1
              · exact Nat.lt_trans h.1 (ih2 v h.2 y hy')
          exact this b xs hasc
        have := hlt a ha'; omega
      · obtain ⟨bs, hsuf, hbs⟩ := ih hasc' ha' hb' hab
        exact ⟨bs, hsuf.trans (List.suffix_cons x xs), hbs⟩

theorem goBsF_mem {AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF} :
    ∀ {bs : List Nat} {st st' : HSt},
      goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st = some st' →
      ∀ b ∈ bs, ∃ st0 st1, chkPairF AP AC cuts cLen PM pLen CM chLen D s a b k1 m needTT needTF needFF st0 = some st1
  | [], _, _, _, _, hb => by cases hb
  | b0 :: bs, st, st', h, b, hb => by
    unfold goBsF at h
    cases hc : chkPairF AP AC cuts cLen PM pLen CM chLen D s a b0 k1 m needTT needTF needFF st with
    | none => rw [hc] at h; cases h
    | some st1 =>
      rw [hc] at h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨st, st1, hc⟩
      · exact goBsF_mem h b hb'

theorem goPairsF_mem {AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF} :
    ∀ {l : List Nat} {st st' : HSt},
      goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF l st = some st' →
      ∀ {a bs}, (a :: bs) <:+ l →
      ∃ st0 st1, goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st0 = some st1
  | [], _, _, _, a, bs, hsuf => by obtain ⟨p, hp⟩ := hsuf; cases p <;> simp at hp
  | x :: xs, st, st', h, a, bs, hsuf => by
    unfold goPairsF at h
    cases hg : goBsF AP AC cuts cLen PM pLen CM chLen D s x k1 m needTT needTF needFF xs st with
    | none => rw [hg] at h; cases h
    | some st1 =>
      rw [hg] at h; obtain ⟨p, hp⟩ := hsuf
      cases p with
      | nil => simp only [List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp; exact ⟨st, st1, hg⟩
      | cons p0 ps => simp only [List.cons_append, List.cons.injEq] at hp; exact goPairsF_mem h ⟨ps, hp.2⟩

theorem goNotsF_mem {AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF} :
    ∀ {l : List Nat} {st st' : HSt},
      goNotsF AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF l st = some st' →
      ∀ a ∈ l, ∃ st0 st1,
        (bif mem1 (Nat.xor a full) s then some st0 else
          let rest := delN a s
          let ps := AP.filter (fun p => pairF m1 p.1 p.2 rest)
          let cs := if Nat.ble m1 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
          let st1 := if needT then
            if autoK2 m1 ps cs (Nat.xor a full) a then some (true, st0)
            else chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: a :: rest) k m1 st0
            else some (false, st0)
          match st1 with
          | none => none
          | some (fDead, st1') =>
            if needF && !fDead then
              if autoK1 m1 ps cs (Nat.xor a full) then some st1'
              else match chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: rest) k m1 st1' with
                | none => none
                | some (_, st2) => some st2
            else some st1') = some st1
  | [], _, _, _, _, ha => by cases ha
  | x :: xs, st, st', h, a, ha => by
    unfold goNotsF at h; dsimp only at h
    generalize hstep : (bif mem1 (Nat.xor x full) s then some st else _) = res at h
    cases res with
    | none => cases h
    | some st1 =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨st, st1, hstep⟩
      · exact goNotsF_mem h a ha'

theorem chkAutoOrOne_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {z x k m : Nat} {rest : List Nat} {st st' : HSt} {subFlag : Bool}
    (hc : (if autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
               (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x
           then some (true, st)
           else chkOneF cuts cLen PM pLen CM chLen D (z :: x :: rest) k m st) = some (subFlag, st')) :
    (((z :: x :: rest).map W).Nodup → ∀ n, ¬LiveM (W T) n k m ((z :: x :: rest).map W).toFinset) ∧
    (subFlag = true → ∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset) := by
  cases ha : autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
      (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x
  · rw [ha] at hc; simp only [Bool.false_eq_true, ite_false] at hc
    have hok := chkOneF_ok hraw hcuts hPM hCM hD hc
    exact ⟨hok.1, fun hf => hok.2 hf (z :: rest) (fun u hu => by rcases List.mem_cons.mp hu with rfl | hu; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))⟩
  · have hok := autoK2_ok (k := k) hAP hAC ha
    exact ⟨fun _ => hok.1, fun _ => hok.2⟩

theorem chkOpF_dead {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {s rest : List Nat} {a b o k1 m : Nat} {st st' : HSt}
    (hlen : rest.length + 2 = s.length)
    (hz : (Nat.beq (nb o a b) 0 || Nat.beq (nb o a b) full || mem1 (nb o a b) s) = false)
    (hchk : chkOpF cuts cLen PM pLen CM chLen D
      (AP.filter (fun p => pairF m p.1 p.2 rest))
      (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else [])
      s rest a b o k1 m
      (Nat.ble (s.length + 1) (k1 + 1)) (Nat.ble s.length (k1 + 1)) (Nat.ble (s.length - 1) (k1 + 1)) st = some st')
    (ka kb : Bool) (nd : ((nb o a b :: kept ka a (kept kb b rest)).map W).Nodup) :
    ∀ n, ¬LiveM (W T) n k1 m ((nb o a b :: kept ka a (kept kb b rest)).map W).toFinset := by
  unfold chkOpF at hchk; dsimp only at hchk
  rw [hz] at hchk; simp only [Bool.cond_false] at hchk
  set z := nb o a b
  generalize h1 : (if Nat.ble (s.length + 1) (k1 + 1) = true then _ else some st) = r1 at hchk
  cases r1 with
  | none => cases hchk
  | some st1 =>
    dsimp only at hchk
    generalize h2 : (if Nat.ble s.length (k1 + 1) = true then _ else some (false, st1)) = r2 at hchk
    cases r2 with
    | none => cases hchk
    | some p2 =>
      rcases p2 with ⟨ffDead, st2⟩; dsimp only at hchk
      intro n run
      have hsize := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at hsize
      have ble_false : ∀ {u v : Nat}, Nat.ble u v = false → ¬(u ≤ v) := fun hf hle => by
        rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
      cases ka <;> cases kb
      · simp only [kept, Bool.false_eq_true, ite_false] at hsize nd run
        have hl : (z :: rest).length = s.length - 1 := by simp only [List.length_cons]; omega
        cases hnf : Nat.ble (s.length - 1) (k1 + 1)
        · have := ble_false hnf; omega
        · cases hff : ffDead
          · rw [hnf, hff] at hchk; simp only [Bool.not_false, Bool.and_self, ite_true] at hchk
            cases ha1 : autoK1 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z
            · rw [ha1] at hchk; simp only [Bool.false_eq_true, ite_false] at hchk
              cases ho3 : chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k1 m st2 with
              | none => rw [ho3] at hchk; cases hchk
              | some p3 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho3).1 nd n run
            · exact autoK1_ok hAP hAC ha1 n run
          · cases hntf : Nat.ble s.length (k1 + 1)
            · rw [hntf] at h2; simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h2
              rw [hff] at h2; exact Bool.noConfusion h2.1
            · rw [hntf] at h2; simp only [ite_true] at h2
              generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
              cases qA with
              | none => cases h2
              | some pA =>
                rcases pA with ⟨sub1, st1'⟩; dsimp only at h2
                generalize hrB : (if autoK2 m _ _ z b = true then some (true, st1') else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1') = qB at h2
                cases qB with
                | none => cases h2
                | some pB =>
                  rcases pB with ⟨sub2, st2'⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rw [hff] at h2
                  rcases Bool.or_eq_true_iff.mp h2.1 with hs1 | hs2
                  · exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrA).2 hs1 n run
                  · exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrB).2 hs2 n run
      · simp only [kept, Bool.false_eq_true, ite_false, ite_true] at hsize nd run
        have hl : (z :: b :: rest).length = s.length := by simp only [List.length_cons]; omega
        cases hntf : Nat.ble s.length (k1 + 1)
        · have := ble_false hntf; omega
        · rw [hntf] at h2; simp only [ite_true] at h2
          generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
          cases qA with
          | none => cases h2
          | some pA =>
            rcases pA with ⟨sub1, st1'⟩; dsimp only at h2
            generalize hrB : (if autoK2 m _ _ z b = true then some (true, st1') else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1') = qB at h2
            cases qB with
            | none => cases h2
            | some pB => exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrB).1 nd n run
      · simp only [kept, Bool.false_eq_true, ite_false, ite_true] at hsize nd run
        have hl : (z :: a :: rest).length = s.length := by simp only [List.length_cons]; omega
        cases hntf : Nat.ble s.length (k1 + 1)
        · have := ble_false hntf; omega
        · rw [hntf] at h2; simp only [ite_true] at h2
          generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
          cases qA with
          | none => cases h2
          | some pA => exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrA).1 nd n run
      · simp only [kept, ite_true] at hsize nd run
        have hl : (z :: a :: b :: rest).length = s.length + 1 := by simp only [List.length_cons]; omega
        cases hntt : Nat.ble (s.length + 1) (k1 + 1)
        · have := ble_false hntt; omega
        · rw [hntt] at h1; simp only [ite_true] at h1
          cases ho0 : chkOneF cuts cLen PM pLen CM chLen D (z :: a :: b :: rest) k1 m st with
          | none => rw [ho0] at h1; cases h1
          | some q0 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho0).1 nd n run

theorem state_deadF {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {e : EntM} {st st' : HSt}
    (h : stOKF AP AC cuts cLen PM pLen CM chLen D T e st = some st') : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKF at h; dsimp only at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  generalize hp1 : (if Nat.blt 0 k = true then _ else some st) = r1 at h
  cases r1 with
  | none => cases h
  | some st1 =>
    dsimp only at h
    have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := fun hA => List.mem_map.mp (List.mem_toFinset.mp hA)
    intro n run
    cases n with
    | zero =>
      obtain ⟨eq, _⟩ := run
      have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
      obtain ⟨a, ha, ea⟩ := memS this
      rw [W_inj (s64 a ha) hT ea] at ha; rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
    | succ n =>
    rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
    · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
      obtain ⟨a, ha, ea⟩ := memS this
      rw [W_inj (s64 a ha) hT ea] at ha; rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
    · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
      obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hab : a ≠ b := fun e => hAB (by rw [e])
      have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
      have hgp : goPairsF AP AC cuts cLen PM pLen CM chLen D s (k - 1) m
          (Nat.ble (s.length + 1) (k - 1 + 1)) (Nat.ble s.length (k - 1 + 1)) (Nat.ble (s.length - 1) (k - 1 + 1)) s st = some st1 := by
        rw [Nat.blt_eq.mpr hk] at hp1; simpa only [ite_true] using hp1
      have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
        intro x y hx hy hxy hcase
        have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
          rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
          · rw [ex, ey]; exact hS
          · rw [ex, ey, hS, Finset.insert_comm]
        have Zeq : bin d (W a) (W b) = W (nb d x y) := by
          rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
          · rw [ex, ey]
          · rw [ex, ey, bin_comm2 hd]
        have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
        let rest := delN y (delN x s)
        let ka := decide (W x ∈ U); let kb := decide (W y ∈ U)
        have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
          have h1 := delN_map (s64 x hx) s s64'
          have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
          rw [h1] at h2; exact h2
        have hlen : rest.length + 2 = s.length := by
          have h1 := delN_len s hx
          have h2 := delN_len (delN x s) (delN_mem_of_ne (Nat.ne_of_gt hxy) s hy)
          dsimp only [rest]; omega
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        have kmap : (nb d x y :: kept ka x (kept kb y rest)).map W =
            W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
          simp only [List.map_cons, map_kept, ← rest_map]
        have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
          rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
          ext j; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
                 fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
        have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
        have kfin : ((nb d x y :: kept ka x (kept kb y rest)).map W).toFinset = insert (bin d (W a) (W b)) U := by
          rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]; congr 1; exact kept_insert_erase (W x) (W y) U
        have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
        have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
        have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
        have nd : ((nb d x y :: kept ka x (kept kb y rest)).map W).Nodup := by
          rw [kmap]
          refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
          · intro hz; apply hf'; apply List.mem_toFinset.mpr
            rcases mem_kept hz with e | hz
            · rw [e]; exact List.mem_map_of_mem hx
            rcases mem_kept hz with e | hz
            · rw [e]; exact List.mem_map_of_mem hy
            · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
          · intro hz
            rcases mem_kept hz with e | hz
            · exact hxy' e
            · exact xr hz
        obtain ⟨bs, hsuf, hbs⟩ := mem_suffix_pair s hasc hx hy hxy
        obtain ⟨st0, st0', hgb⟩ := goPairsF_mem hgp hsuf
        obtain ⟨sp0, sp1, hcp⟩ := goBsF_mem hgb y hbs
        unfold chkPairF at hcp; dsimp only at hcp
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · cases ho0 : chkOpF cuts cLen PM pLen CM chLen D _ _ s rest x y 0 (k - 1) m _ _ _ sp0 with
          | none => rw [ho0] at hcp; cases hcp
          | some spm => exact chkOpF_dead hraw hAP hAC hcuts hPM hCM hD hlen c1 ho0 ka kb nd n (kfin ▸ tail)
        · cases ho0 : chkOpF cuts cLen PM pLen CM chLen D _ _ s rest x y 0 (k - 1) m _ _ _ sp0 with
          | none => rw [ho0] at hcp; cases hcp
          | some spm =>
            rw [ho0] at hcp
            exact chkOpF_dead hraw hAP hAC hcuts hPM hCM hD hlen c1 hcp ka kb nd n (kfin ▸ tail)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
      · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
      have hgn : goNotsF AP AC cuts cLen PM pLen CM chLen D s k (m - 1)
          (Nat.ble (s.length + 1) (k + 1)) (Nat.ble s.length (k + 1)) s st1 = some st' := by
        rw [Nat.blt_eq.mpr hm] at h; simpa only [ite_true] using h
      have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
      have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN a s; let ka := decide (W a ∈ U)
      have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
      have hlen : rest.length + 1 = s.length := delN_len s ha
      have kmap : (Nat.xor a full :: kept ka a rest).map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
        simp only [List.map_cons, map_kept, ← rest_map]
      have kfin : ((Nat.xor a full :: kept ka a rest).map W).toFinset = insert (neg (W a)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]; congr 1; rw [Finset.erase_insert_eq_erase]; exact kept_ins (W a) U
      have nd : ((Nat.xor a full :: kept ka a rest).map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
        intro hz; apply hf'; apply List.mem_toFinset.mpr
        rcases mem_kept hz with e | hz
        · rw [e]; exact List.mem_map_of_mem ha
        · exact List.mem_of_mem_erase hz
      obtain ⟨sn0, sn1, hstep⟩ := goNotsF_mem hgn a ha
      rw [not_mem1 hf'] at hstep; simp only [Bool.cond_false] at hstep
      have run' : LiveM (W T) n k (m - 1) ((Nat.xor a full :: kept ka a rest).map W).toFinset := kfin ▸ tail
      have hsize := run'.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at hsize
      have ble_false : ∀ {u v : Nat}, Nat.ble u v = false → ¬(u ≤ v) := fun hf hle => by
        rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
      generalize hnt : (if Nat.ble (s.length + 1) (k + 1) = true then _ else some (false, sn0)) = rn at hstep
      cases rn with
      | none => cases hstep
      | some pn =>
        rcases pn with ⟨fDead, sn1'⟩; dsimp only at hstep
        cases hka : ka
        · simp only [hka, kept, Bool.false_eq_true, ite_false] at hsize nd run'
          have hl : (Nat.xor a full :: rest).length = s.length := by simp only [List.length_cons]; dsimp only [rest] at hlen ⊢; omega
          cases hnf : Nat.ble s.length (k + 1)
          · have := ble_false hnf; omega
          · cases hfd : fDead
            · rw [hnf, hfd] at hstep; simp only [Bool.not_false, Bool.and_self, ite_true] at hstep
              cases ha1 : autoK1 (m - 1) (AP.filter (fun p => pairF (m - 1) p.1 p.2 rest))
                  (if Nat.ble (m - 1) 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) (Nat.xor a full)
              · rw [ha1] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep
                cases ho2 : chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: rest) k (m - 1) sn1' with
                | none => rw [ho2] at hstep; cases hstep
                | some q2 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho2).1 nd n run'
              · exact autoK1_ok hAP hAC ha1 n run'
            · cases hntb : Nat.ble (s.length + 1) (k + 1)
              · rw [hntb] at hnt; simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hnt
                rw [hfd] at hnt; exact Bool.noConfusion hnt.1
              · rw [hntb] at hnt; simp only [ite_true] at hnt
                exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hnt).2 hfd n run'
        · simp only [hka, kept, ite_true] at hsize nd run'
          have hl : (Nat.xor a full :: a :: rest).length = s.length + 1 := by simp only [List.length_cons]; dsimp only [rest] at hlen ⊢; omega
          cases hntb : Nat.ble (s.length + 1) (k + 1)
          · have := ble_false hntb; omega
          · rw [hntb] at hnt; simp only [ite_true] at hnt
            exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hnt).1 nd n run'

theorem loopBlkF_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D) :
    ∀ (es : List EntM) (st st' : HSt),
      loopBlkF AP AC cuts cLen PM pLen CM chLen D T es st = some st' → ∀ e ∈ es, DeadN T e
  | [], _, _, _, _, he => by cases he
  | e :: es, st, st', h, x, hx => by
    unfold loopBlkF at h
    cases hst : stOKF AP AC cuts cLen PM pLen CM chLen D T e st with
    | none => rw [hst] at h; cases h
    | some st1 =>
      rw [hst] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact state_deadF hT hraw hAP hAC hcuts hPM hCM hD hst
      · exact loopBlkF_ok hT hraw hAP hAC hcuts hPM hCM hD es st1 st' h x hx'

theorem loopF_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D) :
    ∀ (X : List (List EntM)) (st : HSt),
      loopF AP AC cuts cLen PM pLen CM chLen D T X st = true → LevelM16 T X
  | [], _, _ => LevelM16_nil T
  | b :: bs, st, h => by
    unfold loopF at h
    cases hb : loopBlkF AP AC cuts cLen PM pLen CM chLen D T b st with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some st1 =>
      rw [hb] at h
      intro blk hblk e he
      rcases List.mem_cons.mp hblk with rfl | hblk'
      · exact loopBlkF_ok hT hraw hAP hAC hcuts hPM hCM hD blk st st1 hb e he
      · exact loopF_ok hT hraw hAP hAC hcuts hPM hCM hD bs st1 h blk hblk' e he

def cap_cuts16 : List (List CutV) := toC16 cap_cuts
theorem cap_cuts16_ok : ∀ b ∈ cap_cuts16, ∀ c ∈ b, CutP true stop_R stop_T c :=
  fun _ hb c hc => cap_cuts_ok c (toC16_mem hb hc)
def cap_AP_raw : List (Nat × Nat) := [(48,49),(29,31),(21,17),(56,40),(38,6),(55,63),(30,31),(12,4),(20,4),(51,49),(12,8),(29,61),(12,14),(48,16),(32,40),(62,46),(33,49),(53,49),(19,27),(35,3),(32,8),(18,2),(62,63),(18,16),(56,24),(29,25),(12,44),(35,43),(32,2),(18,10),(26,27),(12,6)]
theorem cap_AP_raw_ok : cap_AP_raw.all (pairRawOK cap_T) = true := by decide +kernel
def cap_AP : List PairV := [(0x1000000000000,0x3000000000000),(0x20000000,0xa0000000),(0x200000,0x220000),(0x100000000000000,0x100010000000000),(0x4000000000,0x4000000040),(0x80000000000000,0x8080000000000000),(0x40000000,0xc0000000),(0x1000,0x1010),(0x100000,0x100010),(0x8000000000000,0xa000000000000),(0x1000,0x1100),(0x20000000,0x2000000020000000),(0x1000,0x5000),(0x1000000000000,0x1000000010000),(0x100000000,0x10100000000),(0x4000000000000000,0x4000400000000000),(0x200000000,0x2000200000000),(0x20000000000000,0x22000000000000),(0x80000,0x8080000),(0x800000000,0x800000008),(0x100000000,0x100000100),(0x40000,0x40004),(0x4000000000000000,0xc000000000000000),(0x40000,0x50000),(0x100000000000000,0x100000001000000),(0x20000000,0x22000000),(0x1000,0x100000001000),(0x800000000,0x80800000000),(0x100000000,0x100000004),(0x40000,0x40400),(0x4000000,0xc000000),(0x1000,0x1040)]
theorem cap_AP_eq : cap_AP = cap_AP_raw.map mkPairV := by decide +kernel
theorem cap_AP_ok : ∀ x ∈ cap_AP, PairP cap_T x := by
  intro x hx; rw [cap_AP_eq] at hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact mkPairV_ok (List.all_eq_true.mp cap_AP_raw_ok p hp)
def cap_AC_raw : List (Nat × Nat × Nat × Nat) := [(12,14,30,31),(48,49,51,59),(33,49,51,59),(34,42,58,59),(32,40,56,57),(19,2,34,42),(32,8,12,14),(12,14,38,46),(32,40,48,49),(48,49,51,43),(21,49,51,59),(21,25,29,31),(12,14,30,46),(56,16,48,49),(32,40,56,41),(32,2,34,42),(12,14,30,63),(32,4,12,14),(18,2,34,42),(12,6,38,46),(18,16,48,49),(12,14,26,27),(12,14,62,63),(20,4,12,14)]
theorem cap_AC_raw_ok : cap_AC_raw.all (chainRawOK cap_T) = true := by decide +kernel
def cap_AC : List ChainV := [(0xc0005000,0x80000000,0xc0000000,0xc0004000),(0x80b000000000000,0x800000000000000,0x808000000000000,0x80a000000000000),(0x80a000200000000,0x800000000000000,0x808000000000000,0x80a000000000000),(0xc00040400000000,0x800000000000000,0xc00000000000000,0xc00040000000000),(0x300010100000000,0x200000000000000,0x300000000000000,0x300010000000000),(0x40400080004,0x40000000000,0x40400000000,0x40400000004),(0x100005100,0x4000,0x5000,0x5100),(0x404000005000,0x400000000000,0x404000000000,0x404000004000),(0x3010100000000,0x2000000000000,0x3000000000000,0x3010000000000),(0xb080000000000,0x80000000000,0x8080000000000,0xa080000000000),(0x80a000000200000,0x800000000000000,0x808000000000000,0x80a000000000000),(0xa2200000,0x80000000,0xa0000000,0xa2000000),(0x400040005000,0x400000000000,0x400040000000,0x400040004000),(0x103000000010000,0x2000000000000,0x3000000000000,0x3000000010000),(0x100030100000000,0x20000000000,0x100020000000000,0x100030000000000),(0x40500000004,0x40000000000,0x40400000000,0x40400000004),(0x8000000040005000,0x8000000000000000,0x8000000040000000,0x8000000040004000),(0x100005010,0x4000,0x5000,0x5010),(0x40400040004,0x40000000000,0x40400000000,0x40400000004),(0x404000001040,0x400000000000,0x404000000000,0x404000000040),(0x3000000050000,0x2000000000000,0x3000000000000,0x3000000010000),(0xc005000,0x8000000,0xc000000,0xc004000),(0xc000000000005000,0x8000000000000000,0xc000000000000000,0xc000000000004000),(0x105010,0x4000,0x5000,0x5010)]
theorem cap_AC_eq : cap_AC = cap_AC_raw.map mkChainV := by decide +kernel
theorem cap_AC_ok : ∀ x ∈ cap_AC, ChainP cap_T x := by
  intro x hx; rw [cap_AC_eq] at hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact mkChainV_ok (List.all_eq_true.mp cap_AC_raw_ok c hc)
def cap_PM_raw : List (Nat × Nat) := [(20,16),(26,10),(53,61),(26,42),(20,24),(26,24),(19,3),(12,10),(32,0),(13,5),(12,24),(12,40),(48,24),(34,10),(34,42),(28,44),(32,16),(48,40),(13,9),(21,5),(34,40),(38,14),(36,44),(21,49),(33,9),(36,40),(20,6),(18,24),(12,5),(23,31),(13,3),(51,59),(22,14),(56,57),(18,3),(23,27),(60,44),(19,49),(33,41),(37,5),(34,2),(33,40),(26,2),(53,57),(19,11),(13,45),(12,9),(56,49),(34,6),(60,61),(36,4),(13,44),(33,1),(12,16),(20,2),(51,61),(29,45),(30,14),(34,8),(21,25),(13,14),(13,7),(28,10),(26,40),(48,17),(51,27),(48,61),(21,4),(21,31),(56,61),(28,27),(13,15),(32,4),(13,11),(19,2),(28,4),(21,16),(48,57),(18,27),(20,17),(28,14),(13,41),(26,11),(56,41),(37,49),(18,6),(26,16),(13,27),(21,27),(21,61),(19,16),(18,49),(29,5),(33,57),(22,10),(28,42),(21,3),(37,41),(34,14),(55,61),(38,10),(50,42),(55,31),(35,11),(35,49),(51,57),(34,44),(26,14),(28,40),(29,27),(36,6),(58,42),(13,25),(38,46),(20,5),(23,7),(39,7)]
theorem cap_PM_raw_ok : cap_PM_raw.all (pairRawOK cap_T) = true := by decide +kernel
def cap_PM : List (List PairV) := [[(0x100000,0x110000),(0x4000000,0x4000400),(0x20000000000000,0x2020000000000000),(0x4000000,0x40004000000),(0x100000,0x1100000),(0x4000000,0x5000000),(0x80000,0x80008),(0x1000,0x1400),(0x100000000,0x100000001),(0x2000,0x2020),(0x1000,0x1001000),(0x1000,0x10000001000),(0x1000000000000,0x1000001000000),(0x400000000,0x400000400),(0x400000000,0x40400000000),(0x10000000,0x100010000000)],[(0x100000000,0x100010000),(0x1000000000000,0x1010000000000),(0x2000,0x2200),(0x200000,0x200020),(0x400000000,0x10400000000),(0x4000000000,0x4000004000),(0x1000000000,0x101000000000),(0x200000,0x2000000200000),(0x200000000,0x200000200),(0x1000000000,0x11000000000),(0x100000,0x100040),(0x40000,0x1040000),(0x1000,0x1020),(0x800000,0x80800000),(0x2000,0x2008),(0x8000000000000,0x808000000000000)],[(0x400000,0x404000),(0x100000000000000,0x300000000000000),(0x40000,0x40008),(0x800000,0x8800000),(0x1000000000000000,0x1000100000000000),(0x80000,0x2000000080000),(0x200000000,0x20200000000),(0x2000000000,0x2000000020),(0x400000000,0x400000004),(0x200000000,0x10200000000),(0x4000000,0x4000004),(0x20000000000000,0x220000000000000),(0x80000,0x80800),(0x2000,0x200000002000),(0x1000,0x1200),(0x100000000000000,0x102000000000000)],[(0x400000000,0x400000040),(0x1000000000000000,0x3000000000000000),(0x1000000000,0x1000000010),(0x2000,0x100000002000),(0x200000000,0x200000002),(0x1000,0x11000),(0x100000,0x100004),(0x8000000000000,0x2008000000000000),(0x20000000,0x200020000000),(0x40000000,0x40004000),(0x400000000,0x400000100),(0x200000,0x2200000),(0x2000,0x6000),(0x2000,0x2080),(0x10000000,0x10000400),(0x4000000,0x10004000000)],[(0x1000000000000,0x1000000020000),(0x8000000000000,0x8000008000000),(0x1000000000000,0x2001000000000000),(0x200000,0x200010),(0x200000,0x80200000),(0x100000000000000,0x2100000000000000),(0x10000000,0x18000000),(0x2000,0xa000),(0x100000000,0x100000010),(0x2000,0x2800),(0x80000,0x80004),(0x10000000,0x10000010),(0x200000,0x210000),(0x1000000000000,0x201000000000000),(0x40000,0x8040000),(0x100000,0x120000)],[(0x10000000,0x10004000),(0x2000,0x20000002000),(0x4000000,0x4000800),(0x100000000000000,0x100020000000000),(0x2000000000,0x2002000000000),(0x40000,0x40040),(0x4000000,0x4010000),(0x2000,0x8002000),(0x200000,0x8200000),(0x200000,0x2000000000200000),(0x80000,0x90000),(0x40000,0x2000000040000),(0x20000000,0x20000020),(0x200000000,0x200000200000000),(0x400000,0x400400),(0x10000000,0x40010000000)],[(0x200000,0x200008),(0x2000000000,0x22000000000),(0x400000000,0x400004000),(0x80000000000000,0x2080000000000000),(0x4000000000,0x4000000400),(0x4000000000000,0x4040000000000),(0x80000000000000,0x80000080000000),(0x800000000,0x800000800),(0x800000000,0x2000800000000),(0x8000000000000,0x208000000000000),(0x400000000,0x100400000000),(0x4000000,0x4004000),(0x10000000,0x10010000000),(0x20000000,0x28000000),(0x1000000000,0x1000000040),(0x400000000000000,0x400040000000000)],[(0x2000,0x2002000),(0x4000000000,0x404000000000),(0x100000,0x100020),(0x800000,0x800080),(0x8000000000,0x8000000080)]]
theorem cap_PM_eq : cap_PM = toC16 (cap_PM_raw.map mkPairV) := by decide +kernel
theorem cap_PM_ok : ∀ b ∈ cap_PM, ∀ x ∈ b, PairP cap_T x := by
  intro b hb x hx; rw [cap_PM_eq] at hb; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (toC16_mem hb hx); exact mkPairV_ok (List.all_eq_true.mp cap_PM_raw_ok p hp)
def cap_CM_raw : List (Nat × Nat × Nat × Nat) := [(26,16,48,49),(56,24,48,49),(19,27,23,31),(19,3,35,43),(32,40,33,49),(32,40,34,42),(32,49,53,45),(19,49,51,59),(32,40,36,44),(32,49,51,47),(36,44,60,61),(26,24,48,49),(32,49,53,61),(19,27,29,31),(19,27,51,59),(20,6,38,46),(32,16,48,49),(32,49,51,25),(19,25,29,31),(32,49,37,45),(13,15,23,31),(26,8,48,49),(20,16,48,49),(26,27,19,25),(20,16,18,27),(19,27,58,59),(29,31,62,63),(13,15,55,63),(19,49,51,57),(32,40,56,49),(26,2,34,42),(18,6,38,46),(21,4,12,14),(18,49,53,45),(20,5,13,15),(12,44,60,61),(28,24,26,27),(13,15,62,63),(13,11,19,27),(19,3,35,41),(19,27,55,63),(32,40,12,14),(19,49,51,27),(38,44,60,61),(32,49,51,63),(18,24,26,27),(26,42,58,59),(19,27,26,31),(35,49,51,59)]
theorem cap_CM_raw_ok : cap_CM_raw.all (chainRawOK cap_T) = true := by decide +kernel
def cap_CM : List (List ChainV) := [[(0x3000004010000,0x2000000000000,0x3000000000000,0x3000000010000),(0x103000001000000,0x2000000000000,0x3000000000000,0x3000001000000),(0x88880000,0x80000000,0x80800000,0x88800000),(0x80800080008,0x80000000000,0x80800000000,0x80800000008),(0x2010300000000,0x2000000000000,0x2000200000000,0x2010200000000),(0x50500000000,0x40000000000,0x40400000000,0x50400000000),(0x22200100000000,0x200000000000,0x20200000000000,0x22200000000000),(0x80a000000080000,0x800000000000000,0x808000000000000,0x80a000000000000),(0x111100000000,0x100000000000,0x101000000000,0x111000000000),(0xa800100000000,0x800000000000,0x8800000000000,0xa800000000000),(0x3000101000000000,0x2000000000000000,0x3000000000000000,0x3000100000000000),(0x3000005000000,0x2000000000000,0x3000000000000,0x3000001000000),(0x2022000100000000,0x2000000000000000,0x2020000000000000,0x2022000000000000),(0xa8080000,0x80000000,0xa0000000,0xa8000000),(0x808000008080000,0x800000000000000,0x808000000000000,0x808000008000000),(0x404000100040,0x400000000000,0x404000000000,0x404000000040)],[(0x3000100010000,0x2000000000000,0x3000000000000,0x3000000010000),(0xa000102000000,0x2000000,0x8000002000000,0xa000002000000),(0xa2080000,0x80000000,0xa0000000,0xa2000000),(0x2202100000000,0x200000000000,0x202000000000,0x2202000000000),(0x8080a000,0x80000000,0x80800000,0x80808000),(0x3000004000100,0x2000000000000,0x3000000000000,0x3000000000100),(0x3000000110000,0x2000000000000,0x3000000000000,0x3000000010000),(0xe080000,0x2000000,0x2080000,0xa080000),(0x8150000,0x8000000,0x8040000,0x8050000),(0xc00000008080000,0x800000000000000,0xc00000000000000,0xc00000008000000),(0xc0000000a0000000,0x8000000000000000,0xc000000000000000,0xc000000080000000),(0x808000000000a000,0x8000000000000000,0x8080000000000000,0x8080000000008000),(0x20a000000080000,0x200000000000000,0x208000000000000,0x20a000000000000),(0x102010100000000,0x2000000000000,0x102000000000000,0x102010000000000),(0x40404000004,0x40000000000,0x40400000000,0x40400000004),(0x404000040040,0x400000000000,0x404000000000,0x404000000040)],[(0x205010,0x4000,0x5000,0x5010),(0x22200000040000,0x200000000000,0x20200000000000,0x22200000000000),(0x10a020,0x8000,0xa000,0xa020),(0x3000100000001000,0x2000000000000000,0x3000000000000000,0x3000100000000000),(0x1d000000,0x8000000,0xc000000,0xd000000),(0xc00000000000a000,0x8000000000000000,0xc000000000000000,0xc000000000008000),(0x8082800,0x8000000,0x8080000,0x8080800),(0x20800080008,0x20000000000,0x20800000000,0x20800000008),(0x8080000008080000,0x8000000000000000,0x8080000000000000,0x8080000008000000),(0x10100005000,0x4000,0x5000,0x10000005000),(0xa000008080000,0x8000000,0x8000008000000,0xa000008000000),(0x3000104000000000,0x2000000000000000,0x3000000000000000,0x3000100000000000),(0x800a000100000000,0x8000000000000000,0x8008000000000000,0x800a000000000000),(0xd040000,0x8000000,0xc000000,0xd000000),(0xc00040004000000,0x800000000000000,0xc00000000000000,0xc00040000000000),(0x8c080000,0x80000000,0x84000000,0x8c000000)],[(0x80a000800000000,0x800000000000000,0x808000000000000,0x80a000000000000)]]
theorem cap_CM_eq : cap_CM = toC16 (cap_CM_raw.map mkChainV) := by decide +kernel
theorem cap_CM_ok : ∀ b ∈ cap_CM, ∀ x ∈ b, ChainP cap_T x := by
  intro b hb x hx; rw [cap_CM_eq] at hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (toC16_mem hb hx); exact mkChainV_ok (List.all_eq_true.mp cap_CM_raw_ok c hc)
theorem capStepF {D X : List (List EntM)} (hD : LevelM16 cap_T D) (ws : List Nat)
    (h : loopF cap_AP cap_AC cap_cuts16 98 cap_PM 117 cap_CM 49 D cap_T X (ws, 0, 0) = true) : LevelM16 cap_T X :=
  loopF_ok cap_T64 cap_raw cap_AP_ok cap_AC_ok cap_cuts16_ok cap_PM_ok cap_CM_ok hD X (ws, 0, 0) h
def cap_x_3 : List (List EntM) := decD16 cap_WS 512 3 [[0x2073a02c]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_3 : LevelM16 cap_T cap_x_3 := capStepF (LevelM16_nil cap_T) [] (by decide +kernel)
def cap_x_4 : List (List EntM) := decD16 cap_WS 512 4 [[0x8021d0c82c,0x3402071082c,0x802071282c,0x2002071282c,0x87a074c82c,0x8021d0502c,0x6002070502c,0xd802070502c,0x87a070502c,0x20e039d1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_4 : LevelM16 cap_T cap_x_4 := capStepF cap_l_3 [0x42108] (by decide +kernel)
def cap_x_5 : List (List EntM) := decD16 cap_WS 512 5 [[0x10040e0a05978,0x100426040c82c,0x103c02070c82c,0x68040a041082c,0x100406071082c,0x10040a041282c,0x40040a041282c,0x10f40a044c82c,0x100426040502c,0xc0040a040502c,0x10f40a040502c,0x1004065f0502c,0x10040e120502c,0x10040e1c0502c,0x103c02070502c,0x680802070502c],[0x682002070502c,0x10042a030502c,0x8021d0482d,0x6002070482d,0xd802070482d,0x87a070482d,0x87a074d02d,0x802074d82d,0x8021d0d02d,0x8027d0302d,0x8020e0e865,0x34020e03885,0x200203039d1,0x8020e03895,0x20020e03895,0x8020e0e829],[0x60020e03829,0xd8020e03829,0x8920c24029]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_5 : LevelM16 cap_T cap_x_5 := capStepF cap_l_4 [0x44509421084311043d0e4350b4250a4350f439104390c42d0a4250942110,0x43d114390d42d0a] (by decide +kernel)
def cap_x_6_0 : List (List EntM) := decD16 cap_WS 512 6 [[0x200814080a05978,0x10040e0905979,0x10040607032dd,0x20080c080a05944,0x4004060625181,0x1004060905981,0x1004061405981,0x10040e0605a71,0x100406070a1a5,0x10040e06058dd,0x40040e06058dd,0x10041c07030dd,0x40041c07030dd,0x40607030dd,0x10040607030dd,0x40040607030dd],[0x10040a0404985,0x1004060703185,0x2078040a040c82c,0x20080c0a041082c,0x20081424040502c,0x2078040a040502c,0xd010040a040502c,0xd040040a040502c,0x2008bc06040502c,0x20080c0e050502c,0x20083006050502c,0x20080c1c070502c,0x100406070502c,0x80100406070502c,0x100426040482d,0xc0040a040482d],[0x10f40a040482d,0x1004065f0482d,0x10040e120482d,0x10040e1c0482d,0x103c02070482d,0x680802070482d,0x682002070482d,0x10042a030482d,0x10f40a044d02d,0x10040a044d82d,0x100426040d02d,0x103c02070d02d,0x1004065f0a02d,0x103c02070a02d,0x10042a030a02d,0x103c025f0302d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM16 cap_T cap_x_6_0 := capStepF cap_l_5 [0x43510459114510b43109428460c4140f8b82301435c6744d084751f42112,0x4491d4451b441184311745915040ac0410819c1046519451194610e42d17,0xf83e429204251f43d1e4651845d16469154711446d13] (by decide +kernel)
def cap_x_6_1 : List (List EntM) := decD16 cap_WS 512 6 [[0x10041c1d0302d,0x1004061d0302d,0x103c021d0302d,0x8021d0302d,0x103c022d0302d,0x2300406070302d,0x1004d4070302d,0x100484070302d,0x400484070302d,0x103c40070302d,0x10f402070302d,0x112c02070302d,0x118802070302d,0x10d402070302d,0x115402070302d,0x6002070302d],[0xd802070302d,0x87a070302d,0x103c02150302d,0x680802150302d,0x682002150302d,0x100406641d98d,0x10041c1302065,0x400802030e865,0x4008020316865,0x103c020e03865,0x1098020303865,0x10f0020303865,0x10042a0c01865,0x10042a0c019f9,0x1098020303a75,0x85418030510d],[0x68041c0502085,0x100406641d885,0x100406070b085,0x1004060e03885,0x6820020303885,0x8820020303885,0x4008020332085,0x10040607021d1,0x10041c0502095,0x40041c0502095,0x4004060702895,0x4008020303895,0x20020303895,0x40080203039fd,0x20020303995,0x4008020303a79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM16 cap_T cap_x_6_1 := capStepF cap_l_5 [0xf814470140603e46cd70f4970f4970f91d0f83d0f4630f91a35d200f521,0x49524010230100448c04431230110b48c040110a48922424a44843e478ec,0x260a501062498044950e4990d] (by decide +kernel)
def cap_x_6_2 : List (List EntM) := decD16 cap_WS 512 6 [[0x10041c1302029,0xc0041c0502029,0x100406644f829,0x100406b850029,0x10041c0709029,0x1004184802829,0x1124180302829,0xc004180302829,0x17004180302829,0x100406071f029,0x10041c070e029,0x400802030e829,0x4008020316829,0x103c020e03829,0x6808020e03829,0x6820020e03829],[0x1098020303829,0x10f0020303829,0xc020020303829,0x1b020020303829,0x10042a0307029,0x10042a0c24029,0x10045e0c01829,0x1054920c01829,0x1005000c01829,0x10042a0c01829,0x180042a0c01829,0x8020e0e826,0x60020e03826,0xd8020e03826,0x8920c24026,0x8020e0e86a],[0x8027d0701a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_6_2 : LevelM16 cap_T cap_x_6_2 := capStepF cap_l_5 [0x1129490694a0044612648d174951649d2745529011144a035291114a110,0x485204892a4712946d28469274a92a46432] (by decide +kernel)
def cap_x_6 : List (List EntM) := (cap_x_6_0 ++ (cap_x_6_1 ++ cap_x_6_2))
theorem cap_l_6 : LevelM16 cap_T cap_x_6 := (LevelM16_append cap_l_6_0 (LevelM16_append cap_l_6_1 cap_l_6_2))
def cap_x_7_0 : List (List EntM) := decD16 cap_WS 512 7 [[0x200814080905979,0x10040e0605979,0x20080c0a0403285,0x20080c0e0403285,0x200830060503289,0x200854180303289,0x20080c0a0404a05,0x1e01004060403205,0x200830060504a8d,0x80080c080625145,0x20080c080641145,0x20080c080905945,0x20080c081405945,0x207804080605945,0x20080c0e0605981,0x1004060605981],[0x801004060605981,0x20080c0e0605a91,0x200814080605a71,0x80085c0a0605929,0x80c0e0605929,0x20080c0e0605929,0x80080c0e0605929,0x20080c0e0605a09,0x20080c0a040a1a5,0x8010040607031a5,0x20080c0a040a0d1,0x8010040607030d1,0x20080c0a0404a0d,0x2008140806058dd,0x8008140806058dd,0x2008380a04030dd],[0x8008380a04030dd,0x80c0a04030dd,0x20080c0a04030dd,0x80080c0a04030dd,0x200814080605985,0x2008380a0403185,0x20080c0a0403185,0x10040a0403185,0x401018380a040502c,0x20080c0a040502c,0x10020080c0a040502c,0x20081424040482d,0x2078040a040482d,0xd010040a040482d,0x23010040a040482d,0xd040040a040482d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM16 cap_T cap_x_7_0 := capStepF cap_l_6 [0x504d051374d10b4a4673b48d424d705014525420501420014421094a131,0x43c8c03c142e44b0f90e19d0c3881835d0d200670606735c1835c4f06067,0xf9112986f05110440d82e8670604643014360670503120018060183603e,0x460a64640f0fc17050a645c46458bb078e845418078312151403c8544d12,0x49d2a47d2546d1e4751c0407d49121040102b0104210b19c104812248c17,0x11f4b9184792d475264b11c] (by decide +kernel)
def cap_x_7_1 : List (List EntM) := decD16 cap_WS 512 7 [[0x2008bc06040482d,0x20080c0e050482d,0x20083006050482d,0x8010042e050482d,0x20080c1c070482d,0x100406070482d,0x80100406070482d,0x2078040a040d02d,0x2078040a040a02d,0x2008bc06040a02d,0x20080c0e050a02d,0x20083006050a02d,0x20080c1c070a02d,0x100406070a02d,0x80100406070a02d,0x20780426040302d],[0x100426040302d,0x2078800a040302d,0x21e8040a040302d,0x2258040a040302d,0x21a8040a040302d,0x22a8040a040302d,0xc0040a040302d,0x10f40a040302d,0x2078045e040302d,0xd010045e040302d,0xd040045e040302d,0x1004065f0302d,0x801004065f0302d,0x10040e120302d,0x20080c70050302d,0x2078040e050302d],[0x20780418050302d,0xd0100418050302d,0xd0400418050302d,0xd040042e050302d,0x11040042e050302d,0x10040e1c0302d,0x20080c0e380302d,0x20080c0e270302d,0x80080c0e270302d,0x20080c0e160302d,0x2078041c070302d,0xd010041c070302d,0xd040041c070302d,0x20089006070302d,0x20088006070302d,0x22380406070302d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM16 cap_T cap_x_7_1 := capStepF cap_l_6 [0x4cd254b810490104b4314b12b040100c509435230412f4892f4852a4812f,0x50d70f53c4c814050464d43e0401011814438104d936051360513546932,0x51c1405d271881135d465141425c8650c14079424a014504140f41405d26,0x61370612920018050185308552c850614a0501e5241405d30044ec0501e,0x2714c52c1e05d4a0f8141f46c0f8100f9470501450d2a200d7050144d014,0x531140514b44c4b06138529404fc6c0f93d4f83e52014061444ac8006014,0x12c101c810505460406518d45] (by decide +kernel)
def cap_x_7_2 : List (List EntM) := decD16 cap_WS 512 7 [[0x20780406070302d,0xd0100406070302d,0x230100406070302d,0x110100406070302d,0x390100406070302d,0xd0400406070302d,0x110400406070302d,0x680406070302d,0x103c02070302d,0x80103c02070302d,0x680802070302d,0x682002070302d,0x10042a030302d,0x8010042a030302d,0x200814240404a11,0x100c0a0404a95],[0x801004060703215,0x100406750218d,0x100406051d98d,0x1004180302ae5,0x20080c5a1302065,0x801004061302065,0x5201004061302065,0x2078041c0502065,0x213004060502065,0x21e004060502065,0x1801004060502065,0x5201004060502065,0x1004061d02065,0x1004062d02065,0x215004060702065,0x1004061602865],[0x1004180302865,0x80103c020303865,0x10041803029f9,0x213004060502275,0x1004061602ae9,0x10041803029d9,0x10040605022ed,0x1801004060502131,0x1004061602931,0x1004180302931,0x20080cc83b0510d,0x80c2c050510d,0x83006050510d,0x20080c0a1202085,0x20080c0a5302085,0x20080c1c0502085]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM16 cap_T cap_x_7_2 := capStepF cap_l_6 [0xc418050180407205010119171b810194141b81004119041161b8184e410,0x360e2051410f935050634ed3a0f8804cc4a4b10f060d71b8310c4311e915,0x5c140506e0f8140507a0512e051123603e0506e0f814200141e92d05111,0x7c0e0b00d034a40340529c232080d0188c5313652c18528184bc8006018,0x982153c26098260840754c04011524694e54421539500b06905c231914d,0x100c08c1705c1a0b88905c04011565540c548315454f550080740854d50,0x46d58010360bd5b2a02f55c0c0bc1f0100c0740c07c2f] (by decide +kernel)
def cap_x_7_3 : List (List EntM) := decD16 cap_WS 512 7 [[0x200af0060502085,0xd01004060502085,0x2301004060502085,0xd04004060502085,0x1104004060502085,0x100406a602085,0x80100406a602085,0x100406051d885,0x80100406051d885,0x801004060702885,0x8010042e0302885,0x4008020303885,0x20080c0a1202095,0x20080c0a2202095,0x20080c0a5602095,0x20080c0e0502095],[0x1004060502095,0x801004060502095,0x1e01004060502095,0x4004060502095,0x1004060702095,0x10040605021fd,0x8010040605021fd,0x4004060502195,0x1004060702195,0x801004060502279,0x200854180304829,0x200854180303029,0x2009ac0a1202029,0x2008380a1202029,0x801004061302029,0x20080d7a0502029],[0x20080c7c0502029,0x200840380502029,0x20080ca80502029,0x180080c200502029,0x2e0080c200502029,0x2078041c0502029,0xd010041c0502029,0xd040041c0502029,0x20080cee0502029,0x2009b0060502029,0x213004060502029,0x21e004060502029,0xa701004060502029,0x3601004060502029,0x8601004060502029,0x1804004060502029]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM16 cap_T cap_x_7_3 := capStepF cap_l_6 [0x8d590382c0b15e0bc230d8050b02c29c040d15d010045615c010bc01004,0x680407d602f5630101a069621a46c08d5d56d5c568045782f0bca821d5e,0x188332940608c31598230a4041880e594040696458c1a069610681f59162,0x100c5c4040140d5a1740b11c215690156c01582295670100d598330a429,0x1579010045e0050151f5dd615611e5d960475685d5705bc040147b1d804,0x45a57a0142c0142c] (by decide +kernel)
def cap_x_7_4 : List (List EntM) := decD16 cap_WS 512 7 [[0x20080c0e8702029,0x2008400e1c02029,0x1004061d02029,0x1004062d02029,0x20080c0e5402029,0x215004060702029,0x1801004060702029,0x3601004060702029,0x200854061002029,0x2008bc060e02029,0x2008a0180302029,0x200854180302029,0x20080c0a3b5f029,0x20080c0a3b4f829,0x1004060550029,0x20080c0a121d829],[0x100406751d829,0x100406641d829,0x200830060509029,0x801004060709029,0x200830060544029,0x200830060511029,0x80100406070d829,0x801004060729829,0x20080c2c3e02829,0x801004065702829,0x801004061602829,0x18004061602829,0x20080c1c0702829,0x200830060702829,0xd04004060702829,0x200830060e02829],[0x200831120302829,0x2008a0180302829,0x200854180302829,0x1004180302829,0x801004180302829,0x1e01004180302829,0x18004180302829,0x1004f00302829,0x80100406070e029,0x20080c0e1613829,0x801004060713829,0x100406070b029,0x80100406070b029,0x200830061003829,0x801004061003829,0x1004060e03829]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM16 cap_T cap_x_7_4 := capStepF cap_l_6 [0xc97c5f981014045ed5f1a57a5e4045d02603573098260980d1ec053702b,0x8c2308c235a823534235640c08c0c07c2c5ad6a010231902c1a40560520,0x1d869484045b0690740c038040bc0c0101d5c41d2a06c5c0695b0695e96f,0x5c57b08c0c6080c038230bd810316e5b4691f010601220417c5f8045880c,0x12448d765d404010105c97c5c410040236055a0117107572] (by decide +kernel)
def cap_x_7_5 : List (List EntM) := decD16 cap_WS 512 7 [[0x801004060e03829,0x1004180303829,0x80103c020303829,0xd04008020303829,0x2304008020303829,0x1104008020303829,0x3904008020303829,0x6820020303829,0x8820020303829,0x200854180308029,0x1004500c01829,0x10042a0c01829,0x2008300605032fd,0x100c2604030cd,0x26000c0a04030cd,0x21580c0a04030cd],[0x180100c0a04030cd,0x100c2c05030cd,0x2008300605030cd,0x10300605030cd,0x10041c1302026,0xc0041c0502026,0x10041c0709026,0x1004184802826,0x1124180302826,0xc004180302826,0x17004180302826,0x100406071f026,0x10041c070e026,0x100418070e026,0x400802030e826,0x4008020316826],[0x400406072a026,0x103c020e03826,0x6808020e03826,0x6820020e03826,0x1098020303826,0x10f0020303826,0xc020020303826,0x1b020020303826,0x10042a0307026,0x10042a0c24026,0x10045e0c01826,0x1054920c01826,0x1005000c01826,0x10042a0c01826,0x180042a0c01826,0x68042a0c01826]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM16 cap_T cap_x_7_5 := capStepF cap_l_6 [0x695c261670cd650117658d780c5755cc04041810acdc041255dc0408d5b,0x2797f08d7d5f1576040c010230c4235983108d5d08c04068040c57759031,0x7c1007c1d07418090180740d010041f8041f8180342607c0a0340d02810,0x4ad7261571011705bd6e5b52a5b18449d69611265a01e0401e0441807c10,0x6192f5f0325ec046157a1a5845e5780112e5dd2d5d92c5d5835d17360cdc,0x182605805fd865f97d] (by decide +kernel)
def cap_x_7_6 : List (List EntM) := decD16 cap_WS 512 7 [[0x1098020303aa2,0x10042a0c01a2a,0x10041c130206a,0x400802030e86a,0x400802031686a,0x103c020e0386a,0x109802030386a,0x10f002030386a,0x10042a0c0186a,0x103c020e03852,0x1004066d03852,0x1098020303852,0x111c020303852,0x10042a0307052,0x10042a0c018a6,0x68042a0c018a6],[0x10042a0c018ca,0x2300418030281a,0x103c02071f01a,0x109802070e01a,0x1004060e0e81a,0x103c020e0e81a,0x8020e0e81a,0x100418030e81a,0x109802030e81a,0x10f002030e81a,0x103c020e1681a,0x109802031681a,0x23004060e0381a,0x1004d40e0381a,0x1004840e0381a,0x4004840e0381a],[0x103c400e0381a,0x112c020e0381a,0x1188020e0381a,0x10d4020e0381a,0x1154020e0381a,0x60020e0381a,0xd8020e0381a,0x2300418030381a,0x100582030381a,0x130802030381a,0x103c02150701a,0x680802150701a,0x682002150701a,0x1004920c2401a,0x1004fa0c0181a,0x180042a0c0181a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_6 : LevelM16 cap_T cap_x_7_6 := capStepF cap_l_6 [0x61d390993611c04441350f95454d5201133545875414f61d325395555804,0xf4975043e5013f4f83d4f4144f03d0f4260f43d4ed3818c3d0f98860d3a,0x52d4a6200042800520180f8180518551c180503e05d84519455103d25d43,0x620ed6194c] (by decide +kernel)
def cap_x_7_7 : List (List EntM) := decD16 cap_WS 512 7 [[0x230042a0c0181a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_7_7 : LevelM16 cap_T cap_x_7_7 := capStepF cap_l_6 [] (by decide +kernel)
def cap_x_7 : List (List EntM) := (((cap_x_7_0 ++ cap_x_7_1) ++ (cap_x_7_2 ++ cap_x_7_3)) ++ ((cap_x_7_4 ++ cap_x_7_5) ++ (cap_x_7_6 ++ cap_x_7_7)))
theorem cap_l_7 : LevelM16 cap_T cap_x_7 := (LevelM16_append (LevelM16_append (LevelM16_append cap_l_7_0 cap_l_7_1) (LevelM16_append cap_l_7_2 cap_l_7_3)) (LevelM16_append (LevelM16_append cap_l_7_4 cap_l_7_5) (LevelM16_append cap_l_7_6 cap_l_7_7)))
def cap_x_8_0 : List (List EntM) := decD16 cap_WS 512 8 [[0x200814080605979,0x201814080654a2d,0x20080c0a0403205,0x801004060503231,0x20083006050328d,0x20080c0a0404aa9,0x20080c0a04032a9,0x20080c080605945,0x10020080c080605945,0x40101814080605a91,0x101814080605929,0x40101814080605929,0x100101814080605929,0x40101814080605a09,0x20080c0a04031a5,0x10020080c0a04031a5],[0x401018140806048d1,0x20080c0a04048d1,0x401018140806190d1,0x20080c0a04190d1,0x2008142404030d1,0x4010181c0a04030d1,0x20080c0a04030d1,0x10020080c0a04030d1,0x3c020080c0a04030d1,0x20085c0a04030d1,0xd010040a04030d1,0x20080c0e04030d1,0x20080c0a040320d,0x5c020080c0a040320d,0x401018380a040482d,0x20080c0a040482d],[0x10020080c0a040482d,0x401018380a040a02d,0x20080c0a040a02d,0x10020080c0a040a02d,0x20081424040302d,0x40f008380a040302d,0x1a02008380a040302d,0x4602008380a040302d,0x1a08008380a040302d,0x4011200c0a040302d,0x4011000c0a040302d,0x4470080c0a040302d,0x40f0080c0a040302d,0x1a020080c0a040302d,0x46020080c0a040302d,0x22020080c0a040302d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM16 cap_T cap_x_8_0 := capStepF cap_l_7 [0x2f88c0180d0180a0181e4241405d08044d703c0f53d4a03c0f05cee1ac0f,0x79102a41e078230c4f808c230302343cef438743bcbf230ad2308c2b40d,0x44110441154c1e06018040f03e4100408320c0c040f00408320c0c08cdd,0x4408044d84641112c080501405d144491155014045150781105d131ac5c,0x3d120440f020d846d1e1191103cd84745c03c1e0201e47018078311ac11,0x28310280a2107e0280a03c17485200280a0440a0281e0286b028d80211f,0x1a41403c0a0781e064621ac0a0280a02814028310280a0287e0280a02819,0xdc1e19c0a1ac0a0440a0286f0dd23488fa0280a0440a0780a1ac0a0441e,0x3cfb0c43107923078180c46b0780a0500a1bc311ac0a0280a0280a02814,0x4d4314d1330401f0413d4e410040100c50844c104c0104e13a4f00f03d24,0x401f0414550810040101180f450100414150d444c9364dd3b4f8104c410,0x5380f0454b0795505017044174cc621ac1103cd703c0f05d4603c4650014,0x19463531655495a5912803c3f05d2d03d515656349c4b044185415858814,0x412e021690412a1b811060101f5680404b0416704072041495341059810,0x6503c6e0416b0416a] (by decide +kernel)
def cap_x_8_1 : List (List EntM) := decD16 cap_WS 512 8 [[0x72020080c0a040302d,0x1a080080c0a040302d,0x22080080c0a040302d,0xd0080c0a040302d,0x2078040a040302d,0x1002078040a040302d,0xd010040a040302d,0x23010040a040302d,0xd040040a040302d,0x2008bc06040302d,0x1002008bc06040302d,0x20080c0e050302d,0x10020080c0e050302d,0x10020085c1c050302d,0x20083006050302d,0x10020083006050302d],[0x20085c06050302d,0x10020085c06050302d,0x8010042e050302d,0x20080c1c070302d,0x10020080c1c070302d,0x100406070302d,0x80100406070302d,0x20080c0a0404a11,0x20080c0a0403211,0x20080c0a040330d,0x20080c0a0403311,0x20080c0a0403295,0x20080c0a0403315,0x20080c0a0403215,0x10020080c0a0403215,0x20780c0a04048b1],[0x110100c0a04048b1,0x20080c2604030b1,0x30020080c0a04030b1,0x20080c2c05030b1,0x2008300605030b1,0x8010040607030b1,0x1a020080c0a04052ad,0x20080c0a0405319,0x20080c0a042198d,0x4010181424040518d,0x20080c26040d065,0x20080c260403065,0x20080c0a1202065,0x20080c0a1302065,0x1004061302065,0x20080c0a1b02065]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM16 cap_T cap_x_8_1 := capStepF cap_l_7 [0xc47a4a4310440f044080407203c6e5716e0415b5b4464ac0f1b87d5b010,0x501712c4b5c15712c6b4fc594d11a0451535c6e0601e3a01e5bc1807831,0x3c3e5c8140f86b03c7a4d40f494d8050e203c0f524145c54003c6352147,0xf80f498d80503e03c6e050171ac0f4d92f03d2c360143880f1b81403c0f,0x5d01807811079381ac11044110440f03c6e03c0f0f9730503e03c7a03d37,0x601855418051391ac420401805018060180fd525d43f50551045500441e,0x453a1ac11020110444e0fc1406042060145081406157558080604206042,0x3a07d0207d07c9f020113b81105d5a05d7550c1e56411560170217407818,0x4f08013410060180607d5701705c7d27c174ec0846c3e05c1156c1f07808,0x601845d16060105904e5d54458c185884e1381806167060185d01810818,0x604257c425784257418134101353d0408013410108100411c4741846509,0x5b571109615803e13545518104f86b47d1e051185ad655c96f5a4185c168,0x7c11040103c4101ac0f07c1f5d810040f10401f5b1665b8145a8185cc14,0xc43102806030e0028dd0280d5dc0601806018060780a0280f3f0050440f,0x1c0a0283103406018060280a2080a034065dc0a018065e0340283102867,0x8d7808c2308c0c078370440838c0c08c2308c080300d0280c3800a0c40a,0x11a807c1f0400a0040d0140c031d60400c0102c2b80a064230603108c23,0x2c0ae0100d0100d0181f0181f01064010af0281f5e40d07d7a0101f07c06,0x2c0b01c1f094190941f07c070981f0200b0280b02c0707c2c0642607c1f,0x64550101f0640403419365820200a0181b06c04188040342607c082100a,0x641f0200a02c0707c1f0641f098210200a02c07065830200a0180606421,0x1008010080280801c0801c0a5f8080280b01c195f4080280b01c266157c,0x280601c08071870201d] (by decide +kernel)
def cap_x_8_2 : List (List EntM) := decD16 cap_WS 512 8 [[0x20780c3e0502065,0x20080c200502065,0x215004060502065,0x100207804060502065,0xd01004060502065,0x207804060702065,0x20080c2005021f9,0x21a80406050231d,0x20080c2005021d9,0xd010040605021d9,0x20080c0a1202131,0x20080c0a1b02131,0x20080c200502131,0xd01004060502131,0x20080c0a0405321,0x4010181424040510d],[0x10181436040510d,0x1018400a040510d,0x20080cea040510d,0x20080c0a3b0510d,0x1004060502085,0x801004060502085,0x20080c0a0405095,0x20080c0a0404895,0x20080c0a0403095,0x1004060502095,0xd01004060502095,0x20080c0a0405195,0x20080c0a0404995,0x1004060502195,0x20080c260404829,0x401018c40a0404829],[0x30020080c0a0404829,0x20080c2c0504829,0x200830060504829,0x20080c260403029,0x401018c40a0403029,0x30020080c0a0403029,0x20080c2c0503029,0x200830060503029,0x401018400a1202029,0x4012680c0a1202029,0x4010b80c0a1202029,0x60020080c0a1202029,0x10020080c0a1202029,0x1a020080c0a1202029,0x20080c0e1202029,0x4012680c0a8d02029]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM16 cap_T cap_x_8_2 := capStepF cap_l_7 [0x200a0181c0200d02188020100101002004020071cc07208071cc2123806,0x380706807600310197f5f4046242c0280a018060200d021810118602004,0x35840c42108589054040540405464034150340701807064070101a06804,0x10640840601806028060700c0700c6280c040040400c0100c0c5863f421,0x28060140c0140c6340c04004040890100501c08018063c8f201c2120407,0x5cd963c0c0280605c1701062010170280601419028040681a0100502805,0x28060700c0340c6440c04004040040300a0180a030176400c05c040100c,0x7c0c0180100401018040140d054040280602817028040681a0118e0281a,0x740c07c040740c0100c0100c0300d6dc0c75c061900d030060180601806,0xe80c030060300c6500c040100301f010100100c0100c030060300d64c0c,0x7c2c0300c07c0c760230300c0300c0303a0340d0301f0b00c0141f031d8,0x100401004010040102c0b1980b19d0d82c67c040100c0300c011920100c,0x689a3684040119e6802c0bd990bc2c0d0360bc2c0d036654040100401004,0x682c0681a06804028010280401419068040b0346719a65d9b0d99637804,0xb01a0681a0280a0681a07c1a0281a0b01a0681a0281a0681a07c2c0281f,0x680a069ac69c1a07c1f0282c0281f07c2c07c1a0681a07c1a0281a0281a,0x280a029a60281a0c4310281f0281f0280a6a81f029a5029a46ada90680a,0x28060a40d0180c018060b006034060a401010060040a038051880d0a404,0x300a0180a038620340e0380e018060a40d0380602806034060a40601862,0x28060180a0300a0180d0300a0180a065af0380c02806028296c00d0640e,0x742f074230641d0382c010620b00a028040981f0300a0342b034260340d,0x640d07cda029b27b81f0400c0bc1007c100bc100400e075e307c1d0301f,0x381d0381d03819038da03001010620b07e004040980d0300a02c0a07c0d,0x35bb0340c769b30380c03010038100381003810038fe0301d0380c0301d,0x76c1b06ce4010620100d691b57181971ddb785956d0620b01907c7d19c62,0x280d7382b0340d] (by decide +kernel)
def cap_x_8_3 : List (List EntM) := decD16 cap_WS 512 8 [[0x4010b80c0a8e02029,0x401018400a2202029,0x1a020080c0a2202029,0x1004061302029,0x10020080c0a1b02029,0x300080c0a1b02029,0x20080c0e1b02029,0x10020080c0a5302029,0x1a020080c0a5602029,0x20080d580502029,0x20080d1e0502029,0x20080d5a0502029,0x20080d200502029,0x1a020080cf20502029,0x20080c380502029,0x20080cae0502029],[0x20080c4e0502029,0x20080c2c0502029,0x401018400e0502029,0x1a020080c0e0502029,0x20780c3e0502029,0x110100c3e0502029,0x20080cdc0502029,0x4010600c200502029,0x4011400c200502029,0x10020080c200502029,0x3c020080c200502029,0x300080c200502029,0x20080cd60502029,0x20080c1c0502029,0x10020080c1c0502029,0x20080c880502029],[0x20080c620502029,0x200b24060502029,0x200ab8060502029,0x200a44060502029,0x200938060502029,0x200830060502029,0x200960060502029,0x2009e8060502029,0x200964060502029,0x23d804060502029,0x215004060502029,0x21a804060502029,0x100207804060502029,0xca01004060502029,0x1a0801004060502029,0x460801004060502029]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM16 cap_T cap_x_8_3 := capStepF cap_l_7 [0xac190340c02c0a07c0d0640d098191b00a019a51b00d6f07f7040677467,0x3404779e20bc0a02c0a0300a0282b0300a02c0a065b60300a02c0a099cb,0x699df789960340d0c42b7781d7cc2b07404034040340607c0d78c1f0740c,0x341b0100d0340d1882f035c40300a0180d37c040341b0100d0340403462,0x340d0300a0180a030040301d0100d030040302c0300a004040340d01062,0x3404034dc06c040340d0100d188050c02c0100c028010281f0100d07404,0x18040342b0101b010197841b06ce40101b189b9035c50300a0180d37c04,0x101d0741d028060280c0100c0100c3782b0301d0100d03004031c60300a,0xade51a4040300a0180a6e00407404065e20300c0741f075f308c1d0641d,0x28060180a1cc0a2080a1cc0d01806015ba0142b011e61a5a76e40503005,0x741d2031f50300a0280c02806028df0140d028040340d0100d1880a0c40d,0x4004040100100c0181f07dee07c100400c03804015ed0d5ec7d82f031e9,0x74405064103a5eb79c10011f779010040100101007c040300a019b401419,0x340d0100d189326fc040d5ec7e1974c5306f9bd010040400c028066d40d,0x64050640a010310b004038e50342b0300a0180d3640d03405034350d404,0x100a02806028050641a028040680a011a80281a2bc0a0680a0180c02806,0x4040400506410010100380c028060100c0140c040040400c0100c02804,0x101004010028060100c0340c0140c3cdeb030100101003004030040300a,0x1006018040300a018040400d74c05065ec0300c0401f041f97941004010,0x7bc0c0d4040340c0100c0280c018061fc060340502c0a02cd9028041900d,0x30040300a0300a01805064ff028041e0310101f028060280c0340c0140c,0x180a028060180c0140c70c047340c0100c0280a0180a03005030350100d,0x29c20c4066f5b6011fa0b00a02c06018e50180503481028041900d01006,0x6680a011be378de7eda96640a0180a010050641a0101a068046a01f0681a,0x7f1ae] (by decide +kernel)
def cap_x_8_4 : List (List EntM) := decD16 cap_WS 512 8 [[0x220801004060502029,0x720801004060502029,0x1801004060502029,0x2e01004060502029,0x1a1e01004060502029,0x3f01004060502029,0x9201004060502029,0x2301004060502029,0xd04004060502029,0x1104004060502029,0x1004067502029,0x20080c0e1c02029,0x20080c0e2702029,0x20080c200702029,0x207804060702029,0xd01004060702029],[0x1101004060702029,0x2008a0061002029,0x1004500302029,0x100406051d829,0x1004061602829,0x801004060702829,0x200830061002829,0x1004180302829,0x8010042e0302829,0x4008020303829,0xd0100406050232d,0x200830060503331,0x2018142404030cd,0x2018143604030cd,0x401018400a04030cd,0x2018400a04030cd],[0x1a020080c0a04030cd,0x20780c0a04030cd,0xcd0100c0a04030cd,0xd0100c0a04030cd,0x110100c0a04030cd,0x20080c0a04032bd,0x22020080c0a04032bd,0x20080c260403101,0x42b0080c0a0403101,0x30020080c0a0403101,0x20080c2c0503101,0x200830060503101,0x200854180303026,0x2009ac0a1202026,0x2008380a1202026,0x801004061302026]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM16 cap_T cap_x_8_4 := capStepF cap_l_7 [0x6ec05065000adc6011c7738040b062399fe6c42c028040180421dfd0382c,0x142b395aa018060180a701bc0140b03434010340340401806028060280d,0x28040681a6a00a0681a018060180a0280a0140d028040c40d0100e02806,0x681f7fde6069ab0c41a66c1a0280601419068046b40a0680a0040518819,0x10710d0060c4310a4230c60008c296bc310a59c0a4230101a010316fd01,0x34350300c0341f0d40d0140d0340c0140503579034050340d29c0d01006,0x35f03701b06c0406c04034620100d0300c07c0c0300d0140d0300503405,0x1010010100340d0c5c87c81d7cdf10740403404035c90340d371cf7200d,0x340d7e81501015010151900d0340d0c40d7240d74005721f6041f97d410,0x3431034057301a0101a011ff7ec1a068046b031068317340d0340572831,0x31d08080c7480c0300d0300d0c4310340503429012007f4290a5b00c40d,0x300c03405034350300c0340d0140d07c320340c014050340d0340d0340c,0x7dd576423750040100e010045e804010040119f0100c03005030050341f,0x300e0741f0742f074190300c07c0c0302308c0c0302307dd70100403023,0x100c0301f0300c08de20300c08c1f780230300c0641f065f308c1907593,0x400c08de47982b788233782307c2377ce408dde08c2308ddb6840401004,0x776037a9dc07dda041940300e0402f0401f0402f0300c80602031e90300c,0x3cc233a41f19c1f688040100c031ec0300c7a01f0300c0dc1f79ded0300c,0x8df37d0237c82308c237c00468c04010040100401004010040c5eb7b01f,0x180a0c00a0101a069a80281a069fe08e007f4237f1f77e1ff7edf67e823,0x340d034040340d03406034040780e0409e0380e0380e81068038100400a,0x101c0340d0340d034040340d0180d0440d37e080440d06c0406c0d03462,0x440d010180401f818060401f81c060360a0407e0340d06011036090601d,0x28f40340d0181f01804068060440d0440d0460b0441001010040111ac0d,0x340d034e70181f07c1f0360507c0d034150101501015034060180401804,0x68040680a0a01a07c060281f0440d0340d0a4040a40d018040180401806,0x440d03429010290340601006010060280d0340603418068040681a03404,0x60258140d0600d01c061f80623c29084060180a1ac210a404010060181f,0x380e824230600e020050108b03a080107e03607060181c0260201f01cdb,0x7c1e1d8080400e1f8080380e03a0b8281038c0e0200e074080740836c0e,0x6d80d83217035336d48583405839766d09d015b321257] (by decide +kernel)
def cap_x_8_5 : List (List EntM) := decD16 cap_WS 512 8 [[0x20080c7c0502026,0x200840380502026,0x20080ca80502026,0x180080c200502026,0x2e0080c200502026,0x2078041c0502026,0xd010041c0502026,0x23010041c0502026,0xd040041c0502026,0x20080cee0502026,0xd01004880502026,0x2009b0060502026,0x213004060502026,0x21e004060502026,0xa701004060502026,0x3601004060502026],[0x8601004060502026,0x1804004060502026,0x20080c0e8702026,0x2008400e1c02026,0x1004061d02026,0x1004062d02026,0x20080c0e5402026,0xd01004200702026,0x215004060702026,0x1801004060702026,0x3601004060702026,0x200854061002026,0x2008bc060e02026,0x2008a0180302026,0x200854180302026,0x200830060509026],[0x801004060709026,0x200830060544026,0x200830060511026,0x80100406070d826,0x801004060729826,0x20080c2c3e02826,0x801004065702826,0x801004061602826,0x18004061602826,0x20080c1c0702826,0x200830060702826,0xd04004060702826,0x200830060e02826,0x8010042e0e02826,0x200831120302826,0x2008a0180302826]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM16 cap_T cap_x_8_5 := capStepF cap_l_7 [0x4d5be869346f60c865bc849bb19a116e8046e46f0147b1d9b80100403213,0x1dc0470c6a21e1d011c20100487004439c1014e503524700054ddbf86d36,0x85826098267247b1bc05855c80adc70120d879c601404714051bc0471005,0x895cf0146f0121f011ce1a61e7361d1bdcc8600472c2685c267280d18c0d,0x1a5de7746c849dc1a5db83869879da19a1174dd2016254e1d10ca20889d0,0x7940c1d8694e5e40120e1a5e30741d788230101d7840c011e007613075df,0x7a5107a07c042244ed3a79c108822279804] (by decide +kernel)
def cap_x_8_6 : List (List EntM) := decD16 cap_WS 512 8 [[0x200854180302826,0x1004180302826,0x801004180302826,0x1e01004180302826,0x18004180302826,0x6804180302826,0x1004f00302826,0x80100406070e026,0x20080c0e1613826,0x801004060713826,0x4004060713826,0x100406070b026,0x80100406070b026,0xf00802030b026,0x200830061003826,0x801004061003826],[0x1004060e03826,0x801004060e03826,0x1004180303826,0x80103c020303826,0xd04008020303826,0x2304008020303826,0x1104008020303826,0x3904008020303826,0x6820020303826,0x8820020303826,0x200854180308026,0x1004500c01826,0x10042a0c01826,0x180100406050213e,0x100406160293e,0x100418030293e],[0x10041803029f2,0x1004061602b3a,0x2130040605022a2,0x1004180302a2a,0x20080c5a130206a,0x80100406130206a,0x520100406130206a,0x2078041c050206a,0x21300406050206a,0x21e00406050206a,0x180100406050206a,0x520100406050206a,0x1004061d0206a,0x1004062d0206a,0x21500406070206a,0x100406160286a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM16 cap_T cap_x_8_6 := capStepF cap_l_7 [0x302307e2707c1f7b81007e267b4797b023041eb0401f894107aa1083c69,0x741d7cc1d08c0484c1d08c310741d7c9f11b41d7c21419a1387def07c1f,0x421a0c619010040421488213040107d86f08df5894791b4231b4797d023,0x11fa87031866167e41001031042250ae150413e7e21b010230413d4f1f7,0x8dff06804068040c61b0c6180681a069fe260237f4657f0047ec048686f,0x1a00c63e036ca2308e278862089a0207e2507c1f8060008c0408c3108c23,0x8a18c0740c05c680318d0401f0b8891d40c6441007c171a00c6401d03017,0x113f5fe2a8b57e1b57d0862a8b01f5f0696281007e290400c0318b01004,0x9984084630862b09826098210358301c6d609811a8878bc04600040122e,0x61c1d0201d0740c031868bd8509a2c09826] (by decide +kernel)
def cap_x_8_7 : List (List EntM) := decD16 cap_WS 512 8 [[0x100418030286a,0x80103c02030386a,0x1004180302b3e,0x1004061302052,0x2078041c0502052,0x20080c620502052,0x20080cda0502052,0x213004060502052,0x215804060502052,0x223804060502052,0x2008bc060e02052,0x1004061602852,0x20080c1c0702852,0x200830060e02852,0x1004180302852,0x11040042e0302852],[0x4004060713852,0x100406070b052,0x801004061003852,0x1004060e03852,0x801004060e03852,0x80103c020303852,0x1c808020303852,0x6820020303852,0x8820020303852,0x10040613020a6,0x100406b0020a6,0x10040616028a6,0x10041803028a6,0x68041803028a6,0x68200203038a6,0x10040616028ca],[0x10041803028ca,0x88200203038ca,0x20780438130201a,0x2078041c130201a,0x10041c130201a,0x20788006130201a,0x108006130201a,0x521500406130201a,0x21300406130201a,0x24980406130201a,0x2078047c050201a,0x21580438050201a,0x460080c20050201a,0x2078801c050201a,0x2258041c050201a,0x21a8041c050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM16 cap_T cap_x_8_7 := capStepF cap_l_7 [0x19d400523105c0d5ec1007c171a00c6262e0c62d8ad88040088c0100300c,0x5080405069038170741d504478d43f0123401004010048cc04480678c922,0xf810040101bc170500405c3e0741705c231181d21c1f05c1050c108d43f,0x6a3205c238cc148c43e011460500405d455101411a3101004042340fa35,0x74140740822831028080980a0101405023050230101401014050460f814,0x7e380400c0301d0500c0101401014050310f81406a3707c088d81004008,0x5c0d0f82152018050140603d05c1405e0c51c3d90a2a010140502305023,0x5324b52c1425c8692549052488e63a0500d0500790c1f1b40d] (by decide +kernel)
def cap_x_8_8 : List (List EntM) := decD16 cap_WS 512 8 [[0x22a8041c050201a,0xc0041c050201a,0x2e0093806050201a,0x200ac406050201a,0x200b4006050201a,0x21588006050201a,0x22388006050201a,0x21599806050201a,0x26880406050201a,0x181500406050201a,0x2e1500406050201a,0x521500406050201a,0x26900406050201a,0x180114006050201a,0x2078043a1c0201a,0x2078045a1c0201a],[0x2158040e1c0201a,0x20080c201d0201a,0x215004061d0201a,0x20080c202d0201a,0x215004062d0201a,0x100406d30201a,0x2e0080c20070201a,0x460080c20070201a,0x2009b006070201a,0x200ac406070201a,0x2078045e0e0201a,0xd010045e0e0201a,0xd040045e0e0201a,0x1e01004d8030201a,0x1005a8030201a,0x2238045e030201a],[0x2158042a030201a,0x10041c070901a,0x1e0100418031101a,0x100418030981a,0x2078042c3e0281a,0x20080c1c380281a,0x20083006380281a,0x100406d50281a,0x3780406160281a,0x1800406160281a,0x114006160281a,0x2078041c070281a,0xd0083006070281a,0x21300406070281a,0x207804180e0281a,0xd01004180e0281a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_8 : LevelM16 cap_T cap_x_8_8 := capStepF cap_l_7 [0x6901071280710150a014175381103c140441e0464d05017834625364c,0x148d93c1718c140c43100c310c41705c1718e412640d0f63f264991b400,0x9241883880070130700c05c8d0300d43d529515194d50060c09490b0148d,0x8e46c0415604c7d1b03e0423a0201705c1703076554180503e05e4d05014,0x94d5807817948000206955c3e0500c0740c074140741d0501d0f8080f80c,0x159] (by decide +kernel)
def cap_x_8_9 : List (List EntM) := decD16 cap_WS 512 8 [[0xd04004180e0281a,0xd040042e0e0281a,0x11040042e0e0281a,0x100418480281a,0x1005ac030281a,0x20092418030281a,0xd0085418030281a,0x20088018030281a,0x20099818030281a,0x180100418030281a,0x2e0100418030281a,0x3780418030281a,0x1800418030281a,0xd0400418030281a,0x110400418030281a,0xc00418030281a],[0x1700418030281a,0xd0f00418030281a,0x110f00418030281a,0x1f80418030281a,0x680418030281a,0x114018030281a,0x11040802e030281a,0x6804f0030281a,0x100418036b81a,0x100406071f01a,0x10041c070e01a,0x100418070e01a,0x80103c02070e01a,0x20080c1c071c01a,0x20083006071c01a,0x80103c02030e81a],[0x400802030e81a,0x80103c02031681a,0x400802031681a,0x20080c1c071381a,0x80080c1c071381a,0x80090806071381a,0x83380406071381a,0x80780406071381a,0x20080c1c070b01a,0x20090806070b01a,0x23380406070b01a,0x20780406070b01a,0x400406072a01a,0x400406074a01a,0x80103c061f0381a,0xd0400406100381a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_9 : LevelM16 cap_T cap_x_8_9 := capStepF cap_l_7 [0x1c81004069432391b01e841020781e0301105c170460f1895c56c9c56a54,0x201105c17022111d8620407208c101201f02257040100201e0401028417,0x1d8101200807c720441e0301e0201f0201e0c43105ca12a8111e40805e12,0x7a151895d060180f818938140624a062142023a00000062132000407817,0xfa3c0c43e0f83e85a400c63d8ac6c1da4f578131b03e912458ee3a1d876,0x91c1357c139181305014050180500305c1485e43052420f22c0f83118e3e,0x8e81d1a8651b4230746d0c4130f96104c1304c181a831074650746f58013,0x10120181cc2308c1308c3108c231d03e0c4130c4310fa180f83e] (by decide +kernel)
def cap_x_8_10 : List (List EntM) := decD16 cap_WS 512 8 [[0x110400406100381a,0x200890060e0381a,0x200880060e0381a,0x223804060e0381a,0x207804060e0381a,0xd01004060e0381a,0x2301004060e0381a,0x1101004060e0381a,0x3901004060e0381a,0xd04004060e0381a,0x1104004060e0381a,0x6804060e0381a,0x103c020e0381a,0x80103c020e0381a,0x6808020e0381a,0x6820020e0381a],[0x80100406310381a,0x801004066d0381a,0x21580418030381a,0x20780418030381a,0xd0100418030381a,0x110100418030381a,0x680418030381a,0x801004b0030381a,0x801004b2030381a,0x801004d4030381a,0x80100484030381a,0x400484030381a,0xd0400448030381a,0xd0400440030381a,0x80103c40030381a,0x882040030381a],[0xd011c002030381a,0x80112c02030381a,0x8011c402030381a,0x80118802030381a,0x80119c02030381a,0x419c02030381a,0x20789802030381a,0x109802030381a,0x80109802030381a,0x8010d402030381a,0x80115402030381a,0x8010ac02030381a,0x80111c02030381a,0x21e03c02030381a,0x10f002030381a,0xc02002030381a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_10 : LevelM16 cap_T cap_x_8_10 := capStepF cap_l_7 [0x563c0416712c31280105987204248930342804c041651946392c3413023,0x8d6d040481196c1b8140416b194141b8140416a050105a414041681b818,0x12c188fa3d0fa528e8808b44a8656f0606e0c4180c4311e96e0407205014,0x1e81486d7258c141b8140f81494c800507a86971052480fa315c16205063,0x50100404b8fc1004121050100523248c6f05173590140506e0f81495014,0x4e461be50052450f06604c14060180501807818078310c4650501004014,0x50ab05023052480f834050980501a0d06304c3191c3e0f8460c46f04c14,0x19404944149283c1b004050041a4149243c1b0040d014084c10507208c72,0x406a0fa3b8a0c2870310544b9022e04c230c42308c2308c2308c2305013,0x8bc4c050a08d0040500413014930041301492c0400233010000004c0c431,0x501805c030f8080521e188001a8310c4101a80305c171a21d0c44c12e41,0x1a403000140524d] (by decide +kernel)
def cap_x_8_11 : List (List EntM) := decD16 cap_WS 512 8 [[0x1702002030381a,0x1b02002030381a,0x2302002030381a,0x1f82002030381a,0x2d02002030381a,0x10042a030701a,0x8010042a030701a,0x10042a0c2401a,0x6804500c0181a,0x10045e0c0181a,0x200854920c0181a,0x1005000c0181a,0x2158042a0c0181a,0x2078042a0c0181a,0x10042a0c0181a,0xd010042a0c0181a],[0x11010042a0c0181a,0x68042a0c0181a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_8_11 : LevelM16 cap_T cap_x_8_11 := capStepF cap_l_7 [0x1405014938140603e0f83e120140521f18800050140501805c0305023,0x50140c40005014060230501408c0005014050149102308c140502300014,0x884625d65404e355d01894c189481804c13062202000005000050140503e,0x8c22904c170781e07a244346c9625588c17044118881e0201f9541307818,0x1e0623789ca108e380784894e3604c1e05c188965607a52] (by decide +kernel)
def cap_x_8 : List (List EntM) := (((cap_x_8_0 ++ (cap_x_8_1 ++ cap_x_8_2)) ++ (cap_x_8_3 ++ (cap_x_8_4 ++ cap_x_8_5))) ++ ((cap_x_8_6 ++ (cap_x_8_7 ++ cap_x_8_8)) ++ (cap_x_8_9 ++ (cap_x_8_10 ++ cap_x_8_11))))
theorem cap_l_8 : LevelM16 cap_T cap_x_8 := (LevelM16_append (LevelM16_append (LevelM16_append cap_l_8_0 (LevelM16_append cap_l_8_1 cap_l_8_2)) (LevelM16_append cap_l_8_3 (LevelM16_append cap_l_8_4 cap_l_8_5))) (LevelM16_append (LevelM16_append cap_l_8_6 (LevelM16_append cap_l_8_7 cap_l_8_8)) (LevelM16_append cap_l_8_9 (LevelM16_append cap_l_8_10 cap_l_8_11))))
def cap_x_9_0 : List (List EntM) := decD16 cap_WS 512 9 [[0x4010181408061622d,0x20081408061622d,0x20080c0a0403361,0x4010b80c0a0403231,0x20080c0a0403231,0x2018140806162a5,0x401018c40a04030d1,0x20080c0a04030d1,0x22020080c0a04030d1,0x401018380a040302d,0x200401018380a040302d,0x20080c0a040302d,0x10020080c0a040302d,0x20080c0a0403365,0x40101814080616369,0x20080c0a04048b1],[0x401018142404030b1,0x401018143604030b1,0x401018400a04030b1,0x4010b80c0a04030b1,0x40f0080c0a04030b1,0x10020080c0a04030b1,0x7e020080c0a04030b1,0x1a020080c0a04030b1,0x22020080c0a04030b1,0x20080c0e04030b1,0x20080c0a04052ad,0x20080c0a040518d,0x40f0080c0a040d065,0x40f0080c0a0403065,0x207804060502065,0x1004060502065],[0x10040605021d9,0x220804060502131,0x1004060502131,0x20080c0a040510d,0x40101814240404829,0x40101814360404829,0x401018400a0404829,0x40f0080c0a0404829,0x1a020080c0a0404829,0x22020080c0a0404829,0x40101814240403029,0x40101814360403029,0x401018400a0403029,0x40f0080c0a0403029,0x1a020080c0a0403029,0x22020080c0a0403029]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM16 cap_T cap_x_9_0 := capStepF cap_l_8 [0x28110340601806029090180640ce301837028060340a0780a0340602806,0x180601864018060180602c0a0180b0280b0280b018060280c018060280d,0x300601834030060180d0340d0180601806018060180601806018063d406,0x1805018060140601405014060180601406018050180601805018060180d,0x28060180a060060180d0140d014060140d04c1301806028130340503405,0x1806018060180601806018060281e028063740a078374101e19c0a02806,0x280d42c34078060180a0780d0340d018060180601806018060180601806,0x18060180601806018060180601806018060180a078dd018060340d01806,0x3434020070440d0340d0180601806018060180601806424f50180601806,0x280a0280a0440a02811028110280a0441e0286b02811028070200d02007,0x60610dc0a465181ac0a0446106061078110280a0280b028110281102811,0x28374880a0440b0280a48018028180291c0451f0780a079210281148d1d,0x414e702c0a0280a0280a028180500a07831028310291b0291a0286b0280a,0x4411504110601107811079460441e0414b0601e4986b168100441104411,0x450f0601113810044104bd301394251547531294b8114b44e1381104533,0x535431384e0405a0405a49c101ac5a0405a0401004010449130451142011,0x4c53e4ed350453c4d01116c1816c180612c0444e0404e138105204e07810,0x6014138101394a52417539441385a4a92b041281ac4e4551403d1013937,0x440a0280a02c0a0440a0440a0440a4e1324e93f03d360454003d394f45b,0x44340780a0d01e0d00a044340d0180d034028340d06b028110d0180d01e,0x280a018060180a0280d02831028060180a0d00a0440a028550600a0600a,0x18060180601806018060180601806018060180602831034060180602806,0x55c060180d034060180a034340c4060180a0c40d0340d018060180601806,0x28df56811028e00180d0781103462034060340d02806029580180602837,0x200c0180a0340a3a806028110355b060550600d034060200c0180a0440d,0x280601ce30280a0300a0181103411034115701107811078371ac0d0180a,0x180601957018060195302806018060281e028060280a060370281e19c0a,0x5580a0c4340d034028370180c029590280d3800a028340281e3740a03406,0x1806028060c40a04431034180d0230dd5d08c34034060d0060d02301955,0x5500a0280702806018060280a0280a0340a0783103406018060180601806,0x3406018060195801806018060180a0180a0600a078310c40a0180a0180a,0x340d0340d0340d0340d0340d0340d0340d018e70280a0280d3a80a07831,0x340d0340d0340d0355d0d01e0340d078340780d0340d0340d0340d0340d,0x10040100d0342b0340b034010180d0342b03404010040100d034310780d,0x180d0340d018060340d0100401004010040100401004010040100441804,0x1004011c507d5f07c0b07c010180d0342b0b004010040100d0195e0bc0d,0x180d58404010040100419004010040100458004010b0010040100401004,0x18060180701806018210181501806018060b00607c1f07c060180d07c0d,0x181501806018060180b07ceb0180b5880b0840b0100b010640541f0180b,0x840b0100b010640541f0180b01c06010060100b01806018070180601821,0x5b421054060203802c060e0060180607c06064060540b07ceb0180b58c0b,0x200b01d6602d6502c0a018070656b0200b01c0402c0402c0a0180719015,0x1004010040100401004010040100402c075a8080280601c083ad6801821,0x1004010040100b0196c5a40b0181c59c0b0181c59004010040100401004,0x5c57002c0601413014060141301004010040100401004010040100401004,0x100441ce601004010040100401004010040100401004010040100402c06,0x2c0a0d00b028060280c02c0a0d00a028060840c02c0a0d00b0280602817,0x5cc0b0181c5c804010040100401004010040100401004010040100401004,0x19b907d5f031d20357a0342b031db0117b010040100b019755d00b0181c,0x1004010040100401004010040100e010045800401004010040100b03001,0x340406c0d034620100d030060181f5e40c03006035780300c0180d5dc04,0x340d0100d034d96201f02c060341b01193035910340d034626882b03404,0x181f07c0d6241f074046741f0340c07c0d0340d6901f03404030040740d,0x4004041b307c100301f041bb07c100100c0102f0401004010038040400b,0x10640341f0180a018060180d01815018060180602c060341f0341f6281f,0x7c1a0281a6941a0681a0117f07c1a0680b07c060180b6180b0340b0100b,0x2806034060a4066100b0180602c060342b068040681a7380a0680406804,0x3401010190100d06cda188040340d0180b61c0602c0d02c040a40d0b006,0x34da0100d0300d3658d0380b0180d06c040341b0340d0341b0340d18801,0x181f0380d6380e074040340c0300d0341c0340d0040d00404030040341c,0x10100380c03010038100040e00404030040381003810038da0100e0300b,0x10060180a018060180d0180d01806018060180b0180d038050398f03810,0x68da0280b038060180562c0b0340b0100b010640340d018010280101006,0xac1a0101a06801028010101a0101f0680a0680a068270681a068046001f,0x40a004040180403406018060280603406034060380b018060180b01805,0x180b630060140d02c040a40d] (by decide +kernel)
def cap_x_9_1 : List (List EntM) := decD16 cap_WS 512 9 [[0x20080c0a1202029,0x20080c0a2202029,0x20080c0a1b02029,0x20080cf20502029,0x20080c0e0502029,0x20080c3e0502029,0x20080c200502029,0x200934060502029,0x20085c060502029,0x200914060502029,0x200890060502029,0x220804060502029,0x22d804060502029,0x207804060502029,0x3001004060502029,0x801004060502029],[0x1e01004060502029,0xd01004060502029,0x1101004060502029,0x1004060702029,0x20080c0a04030cd,0x100c0a04030cd,0x40101814240403101,0x40101814360403101,0x401018400a0403101,0x40f0080c0a0403101,0x1a020080c0a0403101,0x22020080c0a0403101,0x200830060503172,0x20080c2c050336e,0x20080c2604030ea,0x2078042604030ea],[0x42b0080c0a04030ea,0x30020080c0a04030ea,0x20080c2c05030ea,0x2008300605030ea,0x200830060503372,0xd01004060502376,0x20080c260403026,0x401018c40a0403026,0x30020080c0a0403026,0x20080c2c0503026,0x200830060503026,0x401018400a1202026,0x4012680c0a1202026,0x4010b80c0a1202026,0x60020080c0a1202026,0x10020080c0a1202026]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM16 cap_T cap_x_9_1 := capStepF cap_l_8 [0x359206d960341969c2b01019035770340d584620340d0100d0ac190341b,0x640d655900640d034190342b034d9035ca0ac2b0640b064060359406c19,0x18340d00d0340d0d0060100601806018060180601806010060040601806,0x66999018060340d034063d8060342b035cb01806019be01806018340d006,0x34197702b6a42b0100c035780300d0341f0340d0100d0ac0c0341d01806,0x7c0c0300d0340c0340d0640b03006031c007c2b0319c0300c0341f0759e,0x100401004010040100401004010f701004010040100401004010040300c,0x180d015a30340b014010180d015a10340503405018060140d0100401004,0x10e401004010040100401004010040100401004010040100d019a50bc0d,0x340d015a60340d0159e0340d0140d0340d01596035dd010040100401004,0x1806018040180101806018060180d035ab6a80d0340d015a80340b01406,0x18060280d03406018060d03101806028310d006010060340d0340601806,0x401f0101057c0c0402f040106b4060180a0dc066b00673406018060340d,0x7640d6c02b031b10300c0401f041df779bd6bc04031d56a810041790300e,0x10040100401004010040300c07c0c0dc0b03006031b20300c6641f641da,0x1882b65c0a64404010040100401004010041900401004010040100401004,0x10040100a019ce029ba07c0b028010180a07c0a018060341f028060340a,0x6600a649e001004010043a4040100419c040100401004010040100401004,0x340d0340a07dcf029bc07c0b028060280a07c0a0283507c0a0d00d0282b,0x343507c0a0340d014040340a0c40d0140d0340d014040140d0340a03405,0x1806018060280d034056fc0d02c050180a0281f0280a0340503405034d9,0x34340300601834018040181f0d00d0340d0180601806010060040601806,0x100401004010060181f03006019c3018060180d030060180d018060180d,0x2c0a0ac0b028060281901004010e6010040100401004010040100401004,0x1406034620140d0180d02c0a0d00b028060280c02c0a0d00a028060340c,0x3d8060140d0d40c02c050100b0100b028060283103405034060300d02cf7,0x180607c06034060540b015c102c0a0180a0300b015ae0280a0180503006,0x28197100c02c0a0100b0100b0280602864055d6034150180c5d80b0e006,0x10040100b029c202c0a0180a030066b0060340c02c0a66c0b0ac0b02806,0x10040100401004010040100401004010040100401004010040100401004,0x182c018067381f6d01f07db307c1f0180d0342b07c0d6741f0340603593,0x7740401004010045f17d0100401004010040100401004010040100b0b001,0x741c66c5c40d00d0d42b67c35670350d035650de010040100478004011e1,0x140d0340d034050340d034050340d0340b724060d1d17203473dc76d5b6,0x6c80d0340d0140d0340d0140d034050100d0d4350340d0d4350340503404,0x605825f81f0681f09c0a07c1a5781a0680b014060340d0340d015b7035cc,0xada07301f0299a0299573c0a0101a741c60680a0680a069d76ac1a0100a,0x2d8302c0603039018060b006034060a40b028060280a07c1f0280a0340a,0x282b02c0d0300a0180a0640b0280402dd17200c02806028297600d06585,0x100401004010040100401004010040180602c0a6e00a0280c029ad0180b,0x18060100401004011d8035d7755d60340d7500d0340d74de10100401004,0x1004010040100401004010040100d010040340401004010040180601806,0x19e8799e9018060180d0340d018060180d0340401004010040100401004,0x102a010040a80401004010047a8067a406034060100401004011ec01806,0x6de4034110141101001045eb79c0d7940d7900401004010040100401004,0x380804418044df7c40e084061c01b06c0406c1b044db060620041100404,0x18180381c7c80e074040201c020db03801038010100e039e50341801404,0x4004040080407e0200e0040e004040380e039e779810038040040803821,0x180601cf4084150340d019e9018060180607df0018110700e0140e7cc0e,0x7a01a0380707c0e07c06015ef07c18034150101501015054060040401804,0x180607c0601418068040681a00404068040201a01cdb09c1a0380e039eb,0x440506029010290840101006010060180a36c210a4047b5ee019ec01806,0x4c1d00c180386205c62040900380e038890200c1d41005c100201039c1f,0x600d0600305c180100e0740e074832780e0380e03808030680740806013,0x7c250941f034647bc180601f060700980807c8b01c0d060250500802c0a,0x14771980422c0e01295089f0018041f80a0100a07c7007c260200d07c1f,0x7c700381d0201d1f8080380e03ab003818022b203018060170601300df1,0x1d81e1d8080400e1f8080380eb0c0e04008b340c0401005c10060107c818,0x780e0409e0380e0380e038080306804008042d00b810041f3040760441f,0x500801c0d0ac0305c0d7881a0280607c0a02830028040681a78c100101e,0x18918630841f8010100a0280462c0d0980d030840280b0281f034190341f,0x380e0740e0740e066b10381d02008060170741300d8d004042106203c04,0x38100381003810b100e0400805c10020100b8106381d0381d0380c2100c,0x28851f467644622749164066035fb0340c85d8f0401f7d00e030840300e,0x651f619a08066098621e035937d4621982c0641f28992] (by decide +kernel)
def cap_x_9_2 : List (List EntM) := decD16 cap_WS 512 9 [[0x1a020080c0a1202026,0x20080c0e1202026,0x200914061202026,0x4012680c0a8d02026,0x4010b80c0a8e02026,0x401018400a2202026,0x1a020080c0a2202026,0x1004061302026,0x10020080c0a1b02026,0x300080c0a1b02026,0x20080c0e1b02026,0x1e01004061b02026,0x10020080c0a5302026,0x1a020080c0a5602026,0x20080d580502026,0x20080d1e0502026],[0x20080d5a0502026,0x20080d200502026,0x1a020080cf20502026,0x20080c380502026,0x20080cae0502026,0x20080c4e0502026,0x20080c2c0502026,0x401018400e0502026,0x1a020080c0e0502026,0x20780c3e0502026,0x110100c3e0502026,0x20080cdc0502026,0x4010600c200502026,0x4011400c200502026,0x10020080c200502026,0x3c020080c200502026],[0x300080c200502026,0xd0080c200502026,0xd01004200502026,0x20080cd60502026,0x20080c1c0502026,0x10020080c1c0502026,0x20080c880502026,0x20080c620502026,0x200ab8060502026,0x200a44060502026,0x200938060502026,0x200830060502026,0x200960060502026,0x2009e8060502026,0x200964060502026,0x1101090060502026]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM16 cap_T cap_x_9_2 := capStepF cap_l_8 [0xc462274666580d0340a8442b0340d8601b06c69064041880d011951ec0d,0x19991b00d7f07f80c06869980286765c0a2440a1ec661987b07c0a21466,0x28197dc0c0280b028268342b0641f0300a0342b034260359a0646c02806,0x7c0d8801f074046700d24a1b87c0d66d860280b0280c0280a0ac0c0280b,0xd4791b40c6780d0340d034310ae1b076330ac1d0100d034046740d01406,0x340d03404189a00283067c358721f074791b46d1e40c07c0d2486d8d40c,0x10620341b0100d0340d188936840d0bc0d8180c02806034050100d06c04,0x28060280c014040301d0100d0340d0340424da20342c0300a004040340d,0x1430010b1385a4034040300a0040a07c040341d0100d0300d0349368c0d,0x35f9036070300a0180d1980d01404034040341b06c040340d03404189a5,0x340469c1b8200c028060100d0ac310101b010198781b06c1906c04189a6,0x741d6a00d1a80a0180a0306d030050100c0100c0301d0ac0c074040340d,0x100c02806029f80d404074040661f0300c0741f0763308c1d0641d07404,0x287303406019ab015fa0142b012231a4046a9f90140c0142b888696a41d,0x340a0280418958019ad0180a018310340601957019ac0180a1cc6302882,0x8dc106c00c89daf84e15032366b80d0300a0280c02806028050140d02804,0xc40a028a36cc100280607c1f8b01f04010011b21dc790162b6c46f0d62a,0x64100400404010040100106e1dc0c1bc0c83c1f28c6e1dc1f1be2d07c31,0x4229890100123888410040100400453c1f6d01007c1f0100c028067d405,0x8962a8e41049d266d4107f8317f404010100300a019f603614014190401f,0x280603466034050340d0140d0d4350100d0340d010624a1b67fe0001035,0x6e1870280a0180c02806064050640a028040c40a028046dc0d8080d0ac0c,0x400c0408320dba0400a0180a0100c0140c040040401004004040834640a,0x30108a40c0400404010040044341f6ec100100c02801010100141904004,0x7c108ea22040100401001010041bc0406a0280602804030940340c0140c,0x28041900d01804019bd040040300a018310101003616014198a80c03010,0x8b80c0d4040340d034046f8060280c018061fc060340502c0a02c660280d,0x14190640a010780c40a010786fc0d028060280a03079030050340c0140c,0x631947201871194651c40d01865019c007c0a0300a0180c1e01f] (by decide +kernel)
def cap_x_9_3 : List (List EntM) := decD16 cap_WS 512 9 [[0x23d804060502026,0x215004060502026,0x21a804060502026,0x100207804060502026,0x1a0801004060502026,0x460801004060502026,0x220801004060502026,0x720801004060502026,0x1801004060502026,0x2e01004060502026,0x1a1e01004060502026,0x3f01004060502026,0x9201004060502026,0x2301004060502026,0xd04004060502026,0x1104004060502026],[0x20080c0e1c02026,0x20080c0e2702026,0x20080c200702026,0x207804060702026,0xd01004060702026,0x1101004060702026,0x2008a0061002026,0x1004500302026,0x1004061602826,0x801004060702826,0x200830061002826,0x1004180302826,0x8010042e0302826,0x4008020303826,0x20080c0a120213e,0x20080c0a1b0213e],[0x20080c20050213e,0xd0100406050213e,0x20080c2005021f2,0xd010040605021f2,0x21a80406050237a,0x20080c20050222a,0x20080c26040306a,0x20080c0a120206a,0x20080c0a130206a,0x100406130206a,0x20080c0a1b0206a,0x20780c3e050206a,0x20080c20050206a,0x21500406050206a,0x10020780406050206a,0xd0100406050206a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM16 cap_T cap_x_9_3 := capStepF cap_l_8 [0x814048401f07c047040d0280a0180a0280c014050306a0d4040340d03404,0x180503481028041900d0180401804019c207c0a0280602806030050306a,0x7f86f0101a8f004069c402a040c4067f5f70123b019c30180a02c060180c,0xb004189c90d23f0a5c80280401865010878f80671dff8f404069c602804,0x343401034034060100672988028060280d7ec05064190ac1f8200482611,0xc40d0180401804730050ae021dc2b1b40d72c06018060180a805fc0140b,0x7381a028010280518819028040681a73406018060180a0280a0140d02804,0x80031068040681f902230681a0681a069cf0680a018050641a0280402804,0xa404018041c434018310c429010230c64108c290a4237401a0101a01031,0x74c0d82c0d034660340584a0a0340d8bc1b06c1b0101b0100d1880d011d1,0x4010011d40346a1b40d0140d0343182a328c41d076338c01d0100d03404,0x54040540405464035d50420f0c4310360b036130160a8dc108ea3604004,0x101a012408f01a0681a0101a011d603431840630340d0160c0c40d0363b,0x34650340d0c4310340503429012418f8290a5d7068310360f0c4058381a,0xc80d030050340d0340d035d907c0c07c0c0321390c0c8540c07c1f031d8,0x8c197680d0300c0140c0140d07c0c0300d0140d0d40c0300d034050341f,0x8e1f0300c08c1f8763508c0c0301907c198cc230662007c0c07c1d0bc1d,0x8c1f08c698701908e1b08c2308e180100401004011dc6240c0301f0300c,0x7781f0301f0300c90a43032270301f07c0c7740408e2188c2b87c2303023,0x7c0c0303707e248ac0c0321a912288641f85e2c07c0c0bc1007c100bc10,0xc6298a81f0301f08e2507c1f19c1f01004011df6280c0322a0300c89a2d,0x8ec2308e338d0238ca3108c2308e2f010040100401004010040100478004,0x300a0181705c041a00d1881b011e10123f08e418f8238f6388e6408f237,0x706d0300d028060280c05e4603017010680301c0117206c171980a03645,0x28041a00a5d0100300a028060700c0340c91c0c04004040680301001173,0x9200c04004040891d40c014045d41a028060300a02817028040681a02804,0x300a01419028040681a01404028041d40a5c0100300a028060140c0140c,0x40045bc0601c08018060200601c21204070106408406018065c41a02806,0x1c180940305c1f5b8100300a028060700c0700c92c0c04004040100300c,0x1881b0116307c2607c082100a02c0b01c1f094190941f0500802c0a02c0b,0x64550100b02c21064210116406c1919807036520200a0181b06c040640d,0x280b02c0707c2c0642607d65084210200a02c07066530200a0180606421,0x280801c0801c0a938080280b01c19934080280b01c269564c0641f0200b,0x848e019670706d0200d0280601c08072570201d0101c0300c0700459962,0x181c0200d0225802010010100400c0301001168018071cc6301c8201c73,0x5a81f0280a0180701808034081aa510125607c1f0100b02d690400801c0a,0x200701c1901c040681a01c0401c040280a5ac079403101a4f9340496406,0x5b01a01c06] (by decide +kernel)
def cap_x_9_4 : List (List EntM) := decD16 cap_WS 512 9 [[0x20780406070206a,0x20080c260403176,0x30020080c0a0403176,0x20080c0a1202052,0x20080c0a1b02052,0x20080c0a5302052,0x20080c200502052,0x10020080c200502052,0x20080c1c0502052,0x10020080c1c0502052,0x207804060502052,0x100207804060502052,0xd01004060502052,0x2301004060502052,0x1101004060502052,0x3901004060502052],[0xd04004060502052,0x1104004060502052,0x801004060702852,0x8010042e0302852,0x4008020303852,0x30020080c0a040337e,0x3f01004060502382,0x20080c0a12020a6,0x20080c0a1b020a6,0x20080c0a56020a6,0x1a020080dc205020a6,0x20080c2005020a6,0xd0080c2005020a6,0xd010042005020a6,0x2078040605020a6,0xd010040605020a6],[0x23010040605020a6,0x11010040605020a6,0x5a010040605020a6,0xd040040605020a6,0xd010040607020a6,0xd010040605022ca,0x23010040605022ca,0xd0100406050238a,0x401018c40a04030ca,0x20080c0a12020ca,0x20080c0a1b020ca,0x20080c0ab3020ca,0x20080c2005020ca,0x20080c6205020ca,0x11010900605020ca,0xd010040605020ca]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM16 cap_T cap_x_9_4 := capStepF cap_l_8 [0x5c085b4150c65618c0d0840d95031084219641501015010151901503415,0x3c0e0840605c170100d06c0425426254080340c0201f0280801c080c003,0x741d074041b40e050210181f0381798c0e05c040341c070040506607014,0x9980e04004040100400403c040383f0181f0501d19c690501798c1405c04,0x4266994100126b9901004010040041bc3f05e6a0381f980060700e0700e,0x3c040fc1705e6c4a92903c46970040101003a610181407262070140401f,0x3c0e18c060181c96c1f050150101501064054060100601006018064ac0f,0x180e07c0f0500f0100f0680f0100f0100f0680f97c0f01a5c050049b404,0x180603e5d03c1403c0f0100f0840601006010060180f0180f050170680f,0x3c0f1180f0101a07e6f0501a03c1a0680f9780f0502319e6e050170a465,0x100401004018041c40f0180f03c0f0102399e700502903c2908c0403c04,0x1076050149901498c1405c0e05c2305c141a41405014050230502305004,0xf8040100401004010040100419e679981705c0e05c2305c1f07c6705c04,0x3e6e050239c01408c149ae6c9bc149aa6d08c149a417052680f81708c17,0x500f0200a0181b06c040341b01006018060280a0280a0500a0100f08406,0x106a1b4080500a018070208a072730201d010140341c010142041419807,0x20100100709c302401403c1401c0f0200a018070508a0f83e010300c027,0x9d4080c4310287a020070200a01814070080700802274020100101004010,0x19015018040180401806018081b8141dc080206f0203e1e81f1b8770206f,0x200701c1401c0403c1a028070206302006018079c4070508101c0401c04,0x180601c0a028140280403c210180401804018070180801c140680a01c06,0x3c04068089d8140680f0681a18c0801e7201c1401c0401c0403c3102865,0x100a0c4210f8310703e06804068049d8140681a0680403c0403c0f0c48a,0x140401c04028070180705017028070180801c07050070100f0680701007,0x6c040346206c044687e028040280a010070180801c051881401c0403c1a,0x340a0180a0308a072770301d010140301c010141980a0340f0300a0181b,0x30100106a03c0a050060300a0180a0508a0843e0100b084210106a1b40c,0x28140280a010310280a028040300a028060700c0340c9e00c0400404010,0x28040280402863194721c465194710849a1951b0280a028060300a01814,0x28060300a028140280403c1a] (by decide +kernel)
def cap_x_9_5 : List (List EntM) := decD16 cap_WS 512 9 [[0x11040040605020ca,0x11010040607020ca,0xd0100406050238e,0x20080c0a133901a,0x100406133901a,0x20780c3e053901a,0x21500406053901a,0x2008380a120201a,0x2008c40a120201a,0x4012680c0a120201a,0x4014a80c0a120201a,0x42a0080c0a120201a,0x4350080c0a120201a,0x22800c0a120201a,0x20080c70120201a,0x40f0080c0e120201a],[0x200a5806120201a,0x4012680c0a8d0201a,0x4014a80c0ae40201a,0x4012700c0a220201a,0x42a0080c0a220201a,0x20080c38220201a,0x401018400e220201a,0x20080cdc220201a,0x3c020080c20220201a,0x20080c88220201a,0x4350080c0ae50201a,0x42a0080c0a130201a,0x40f0080c5a130201a,0x40f0080c0e130201a,0x20080c3e130201a,0x20780c3e130201a],[0x20080c20130201a,0x20085c06130201a,0x20089006130201a,0x21500406130201a,0x10020780406130201a,0xa4020780406130201a,0x3c020780406130201a,0x80100406130201a,0xd0100406130201a,0x20085c06e60201a,0x6f0080c0a1b0201a,0x300080c0a1b0201a,0x22800c0a1b0201a,0x40f0080c0e1b0201a,0x4013400c0a560201a,0xb40100406560201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM16 cap_T cap_x_9_5 := capStepF cap_l_8 [0x1279050290a40d010060107103c0603c8a03c0408c319e4140a40f0a423,0x10070180801c07050070100f06807010070100a19421034310c40d08429,0x981f18c3e0200a02c070643e0200a02c0704c3c0f0190f00002c2c0642c,0x200a02c070643c0f0080280b01c260f03c0641f0200a02c0b01c1f0b019,0x4c07c041d40b1cc6301c8207873078072380a0286302007020070283e,0xa18050440507811aa41405c1105df61886b0280a0200701c0804c081304c,0x50660280503c0a0140a0141e078191886b4b01104414214110168903c11,0x181b06c0406462034042341b20466a440d00cc30508b1889d0649147011,0x1c3e1b00d0f83c0343e0f81304c0304c13034621d0181980a036950300a,0x1c1422c07064911986601c6600c370280a02813028620f81310c6906c0d,0x600d0f0180341300c13034881d0620146ca4a9400caa1b005a2a8c00c17,0x1b00a00c6c0280a0281302874188180169e216a000c170600d0500a18c66,0x841403403028660200da98180341304c130340d1d0623107fa96aa0300a,0x280a034070f27a0f0641a42101c3c9e83c190699300d00e930340301c81,0x207318c8201c730c4072380a5640a0300a01c0a0200a0280a00c0a03431,0x280707c70020070300a020181fea60201800c18aac0805c08a6c0c0600d,0x209b14c0303417020551a00b0340801c0801c0a01c030207d01c1705c67,0x280801c070200b9fe8100c6a05c081929c034081a00b07c650200a18c07,0x7dc1f01e8118c3e08407a067f18c6d0fa4e01e800527d9ec3cb641f9340a,0x2a7e0500d050079f01406014050030500805c3c022da050170365b0501f,0x200705c1719c0a01c1f1c0070280801c0700c07098140c4079c40707c0a,0x380dac40e07414034040148f0381cac00e074140700401c0801c0a01c03,0xf83100c13192e30706d0300d028060280c072b20301d0100c0340401406,0x28661e4072483101c620280a0280a00c30] (by decide +kernel)
def cap_x_9_6 : List (List EntM) := decD16 cap_WS 512 9 [[0xd0100406b00201a,0x20080d1e050201a,0x20080dce050201a,0x20080dd0050201a,0x20080d20050201a,0x20080c7c050201a,0x20084038050201a,0x4620080c38050201a,0x40f0080c38050201a,0x20780438050201a,0x40f0080cae050201a,0x4010184070050201a,0x401018412e050201a,0x40f0080c3a050201a,0x20080c3a050201a,0x40f0080c5a050201a],[0x40f0080c2c050201a,0x20080ca8050201a,0x20080d28050201a,0x1a01018400e050201a,0x401018c40e050201a,0x42b0080c0e050201a,0x30020080c3e050201a,0x22580c3e050201a,0x23880c3e050201a,0x21580c3e050201a,0x10020780c3e050201a,0x20080dd2050201a,0x200840dc050201a,0x4011000c20050201a,0x4013300c20050201a,0x30020080c20050201a],[0x5c020080c20050201a,0x6f0080c20050201a,0x300080c20050201a,0x1a080080c20050201a,0x22080080c20050201a,0x180080c20050201a,0x2e0080c20050201a,0x1a1e0080c20050201a,0x221e0080c20050201a,0x3f0080c20050201a,0x22800c20050201a,0x20080dd4050201a,0x20080cd6050201a,0x4011200c1c050201a,0x4011000c1c050201a,0x4470080c1c050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM16 cap_T cap_x_9_6 := capStepF cap_l_8 [0x341b0040406c040346224c070280801c0700c070c40f0c4079c80707c0a,0xc170001b06c1b004041889303c0800c0101005034041880305c000340d,0x140a018030040e0100305c000700807001010030040a018040142102004,0x3840401403004070440400c170000d0300d0341c00404070040349338404,0x44080280600011000030780805c0304403002d10601e7e06b00404,0x1980d04c1ba0c6f03c1101411014181ec11014111d81105c1e7e48818a82,0x167a0340d05c431900d220210340d018621cc181980d04c1b0340d06063,0x84170200d04017a128b0186c01410ab8070340d00c0d04cc506c4018c06,0xf83c00c000f0000346903426034010100d0340d0343c034070f06401c69,0x1c3c190691546303c0802805018050343e0340d0343e0000d000030f003,0xf803000227e8010106201c3ea08030340804c64b8c1d01c0d0343100c0d,0xf8030000d0340d004041d03e03c050280601c050883e088000880000c14,0x14031a46f31ab41a40d1a80601409014070440d0343e0000d000030503e,0x2180d0280a1895a03477028061ec220143ea0c0500c690111d044050441e,0x1ccc70780a1ac0a3a87801c0800c860340a028e0208820189b0288200c0a,0x5480a02806020030180500c0a0001e02801010111cc06b98061cc7301808,0xb00720428d13006036bf0400a1dc0c02805030050307b030050301e03062,0xb0c0e04010040101e8041fcc8036c20207719822b04720607fa3e9401805,0x15c6fb16e707c070180e03ac40381004010040041e80728c8f1e80e038c9,0x7f0061dc071dc180207704403046c704417079fb1dc6204072156c6ba010,0xb2c110781e0280a1ac181c8aab28111e477b247f01c0606003b201805e9e,0x100c0280a0181c0300d032cd03010010100300d0106e01c6e0186e044a3,0x4000040100406b004045441103c030200a018050140500c100000503401,0x413119463a1c3418c4c0180d022e95401103c1f01008024060440500c10,0x4cc4b0c411a9c10032eb041321c810a16880d28e1300603410afeea] (by decide +kernel)
def cap_x_9_7 : List (List EntM) := decD16 cap_WS 512 9 [[0x40f0080c1c050201a,0x1a020080c1c050201a,0x46020080c1c050201a,0x22020080c1c050201a,0x72020080c1c050201a,0x1a080080c1c050201a,0x22080080c1c050201a,0xd0080c1c050201a,0x2078041c050201a,0x1002078041c050201a,0xd010041c050201a,0x23010041c050201a,0xd040041c050201a,0x20080cee050201a,0x5c020080cee050201a,0x4eb0080c88050201a],[0x40f0080c88050201a,0x30020080c88050201a,0x1a020080c88050201a,0x22020080c88050201a,0xd0100488050201a,0x20080c62050201a,0x10020080c62050201a,0x3c020080c62050201a,0x20085c62050201a,0xd0100462050201a,0x20080cda050201a,0x10020080cda050201a,0x200a4406050201a,0x2079cc06050201a,0x24c1cc06050201a,0xd0093806050201a],[0x230093806050201a,0x42b0083006050201a,0x40f0083006050201a,0x1a020083006050201a,0x22020083006050201a,0xd0083006050201a,0x200bb006050201a,0x200bb406050201a,0x30020085c06050201a,0x5c020085c06050201a,0x207a5806050201a,0x200bb806050201a,0x2009b006050201a,0x10020096006050201a,0xd009e806050201a,0x42b008a006050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM16 cap_T cap_x_9_7 := capStepF cap_l_8 [0xfc08bb8104d40f01c2202008bb4104d06e0441501818034101f408bb010,0x1193803c6e03c3f1f40cbc0104dc6503c6e0281003c0d04009bbc104d80f,0x441ebcc18078310c47a4e8101c80f1b80f156bab1af24e41015eb9b16f1,0xa881712c4bad864bd2b312c6b93c597f4064ec111b8180441e2700807acc,0xbd8140f86b03c7a7f93d03c0fa1414bd65c4f12d03c6312c060467c9ec14,0x4bc0f1b80f0503f05c171ac0f7fd3e4b80f1b80f0201403ea303c0f0fab7,0x1e80401011404c00f03c6e03ea403c3eae2f70503e03c7a03e000f93f,0x140d034181980c04c1c4940f0600d4901103c0302009018050440500c17,0x808621c41102811060660241c01c080201c03c111982218c181980804c1c,0x24060440500c0a028000780a1ac010100d020050502204c6f0881c03c1c,0x1ac7048011014111e40547c0a1bc0a0400f0dc17be25d4780a0280a01808,0x1ac01011220280a020140286f0c46b0280a4840a0280a050370001e19c0a,0x281003c1705ef9979160280a0280a0200a01811014030280a028000780a,0x1008024010101001403040000400c0381000404040040408320d170280f,0x1f07305c6701c681c0dd18c73018070200701c071cc0d19c06018734381f,0x1a8940200805c9601c0a1a8072500801ecc0201e0789601c0a3986a01cca,0xb14081dafc040070400612c1703408040cbbec100281007aa803010be810,0x78180c4310381e1940a0400f0340c042c6bf41001c1003c0703c2202010,0x280500c370780a0000a07867028010101e0441e0201e0c41e02011bfab4,0x1f40a0200a018000280500c170280a05c6702801010671a8060200901800,0x280101063018080140701c071cc0d0180601c1ea281701c130780819c17,0x600500c1805c00a8203004041d0e10180500c0600c0a0340500c0a0000d,0x1c0a018070600f0600d05066022ff0190a060030200901403046a503005,0x506018014180700701408b3c080c422] (by decide +kernel)
def cap_x_9_8 : List (List EntM) := decD16 cap_WS 512 9 [[0x10020096406050201a,0x200bbc06050201a,0x2009a806050201a,0x200bc006050201a,0x20090806050201a,0x200ad406050201a,0x30020089006050201a,0x1a080089006050201a,0x1a020088006050201a,0x46020088006050201a,0x1a080088006050201a,0x20788006050201a,0x10020788006050201a,0x110108006050201a,0x390108006050201a,0x110408006050201a],[0x300200bc406050201a,0x1a020099806050201a,0x110119806050201a,0x2079a006050201a,0x11011a006050201a,0x5a011a006050201a,0x1a023800406050201a,0x30022080406050201a,0x27900406050201a,0x10022580406050201a,0xd3d80406050201a,0x27980406050201a,0x10023880406050201a,0xd1500406050201a,0x40f1300406050201a,0x21300406050201a],[0x10021300406050201a,0x40f4980406050201a,0x24980406050201a,0x21a80406050201a,0x10021a80406050201a,0x22a80406050201a,0x10022a80406050201a,0x27a00406050201a,0x10021580406050201a,0x3c021580406050201a,0x10022380406050201a,0x43c0780406050201a,0x30020780406050201a,0x5c020780406050201a,0xa4020780406050201a,0x21e00406050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM16 cap_T cap_x_9_8 := capStepF cap_l_8 [0x14030280d014031980a0340a0000d028010100704c0f0602224808c001f,0x18080140301c0301c0801c0001c0001c640346701801010063840601409,0x1c0801c050200500c0700c07020071901719c0a004041c06301c0801805,0x5c67028010107001c0501c0602008014030203101c001e0220280101070,0x3c7101c0603c340181a0d0630230426c7101c0501c060200500c0801c78,0x9fa7d034170d0640347501806018060d00f1c40f06b050680f1c40f0181a,0x1c80d1c47203c0f1c40d1d406268710180f03e85053060180f0186301806,0x2680f1c43408c0f03c710507c1c47c2c87c05c7503c341f0060187103c71,0x34680186518c07018530180f1c40603c711c8711c80f08ecec1c140d00f,0x3c0d1a0060180718c0601c071900d1a006018060186518c720146504c65,0xd0031f24501c3403c34c2006068631c80701c0f0c46801c0a0187201c72,0x86c24210100302003018060140500c0d020170000d004041a00d1880a,0x404028041a00a18808020051a831088081a8680280aa400f036860506c,0x1a00a0280d03c0d00086c28210100a014030180c01c05014030280a00022,0x130010124a010758101f0c4150184ba004c01f0e9400601c071a8310c407,0x97c0400000130080c40a0183101810014030206a024001300013008c3eb5,0x1403a04030340805c001900d004041a00d0340d18e8101c550840000310,0x20060140320407000640340101006010680180600c08028050180503408,0x7000640340101006010750180601c4c03e87003110180401c0801806,0x340101006010680180601c4c03e88003120180401c08018060180500c07,0xc1c0284c03e8d003139800401c08018051fc060140301c032040700064,0x1a83101c4c0184b05c871331501a510284c03e8e003149840401694a3c79,0x1c0da4c6301c6d00c3e94c07a529218c6300c34018070369118c030fa52,0x206a0c40a0183101c10014030206a13008c581705c0101017010688140e,0x0] (by decide +kernel)
def cap_x_9_9 : List (List EntM) := decD16 cap_WS 512 9 [[0x27a80406050201a,0x27b00406050201a,0x27b80406050201a,0x360100406050201a,0x860100406050201a,0x460100406050201a,0xf80100406050201a,0x3f0100406050201a,0xf90100406050201a,0xfa0100406050201a,0x920100406050201a,0xfb0100406050201a,0xfc0100406050201a,0xfd0100406050201a,0xfe0100406050201a,0x180400406050201a],[0x2e0400406050201a,0x3f0400406050201a,0x5a0400406050201a,0xd0114006050201a,0x20080c0e870201a,0x20080c701c0201a,0x2008400e1c0201a,0x4620080c0e1c0201a,0x40f0080c0e1c0201a,0x2078040e1c0201a,0x401018400e380201a,0x40f0080c0e1d0201a,0x20080c0e1d0201a,0x207804061d0201a,0x1004061d0201a,0x207804062d0201a],[0x1004062d0201a,0x4012100c0e270201a,0x4670080c0e270201a,0x40f0080c0e270201a,0x20080c0e540201a,0x20080c0e940201a,0x20780c3e070201a,0x42b0080c20070201a,0x40f0080c20070201a,0x1a020080c20070201a,0x22020080c20070201a,0xd0080c20070201a,0xd0100420070201a,0x20080c62070201a,0x20096006070201a,0x20096406070201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM16 cap_T cap_x_9_9 := capStepF cap_l_8 [0x1a00a1c0070206a01c060206a014030c407000640c401010070106802870,0x1c001e0220040401c041a00a1e0070206a01c0601403190170040401c04,0x1403050140880f0000f088010100f012071880701407018081e00500c81,0x1c0503c05014030503f05c010100f012081880a018070140f0146f03c11,0x1406014650180601c11a100500c0d03c0003c0d00404018040180602806,0x3c0d00404018040180a0140f014070440500c2305c010100f0103408c06,0x280a014030280003c0a0c4010100a0100a01806018070280a0140302800,0x1c05028051dc0c0280500c0a0280003c220040402804028620280602807,0x3c0d004040180401807004070146200c070000f06801010070100a02806,0x280601c0a014030281700404028040286701806018070280a0140302800,0x3c310040401c04028060140601c0a0280500c0a0000f034010100601006,0xc1415c0f0003e05f170501703e091883e01c051fc070140301c0301c00,0x180f0600303c0008c17c601405c0603c060d023000030000f03e8903c11,0x60000f0180f0440f000230c71b0503103c0f0c423000030000f1c40f,0x681a02804028040280003c0003c0f03c0f000310231c0503103c0f0c41f,0x4c0d220621d0310343306003078030020a01404028060300a0281802804,0x5c1882c881880d0f80d198310343e1b00d0f83c0343e0f81304c1304c13,0x541b0343e0f866034130c41ba603e1ec1e0146f0f81e0141e0143eb4c1e,0x36d610063016960340db501710c43190880840d03462034730f86604c43,0x143e0f0030003c0000d0340d01404036960343c264150846c0f805a7ea1,0x9831190310c40d95031084310c42118c0d0f80d0340d0f83e0cc0d0140d,0xf03c0980d0840d8300d0342103421034210c69a18c0d0c696b5c310f031,0xc4260c46303431a64310343e0f831034310fad80f0260c40d0c43c09803,0x5c260c69c18c310c4170f0310f297b64170f03109831190319543109831,0xc4170f8170f8170fada05c2605c2605c3c0983e09831834260c42605c26,0xcedf04c99b8c1c1a86a1b40db7ae20706d0cedd04cccb843115431a6c31,0x88220143103422016e40f83e0f8030003e0020e188050106a18c6d0f831,0x346a0340d0f80d0140d0143107ae50f83e0f8030000d1d0050103e0883e,0x406e18e990341012efb0401eaa2fa0407318c311cee6078181cc212380d,0x83c6e1bc1e0786f062fe0781e0c4311e8721b80dba2fd04022042e70fafc,0xc40d0780507af80781805c000c46b014041b83e1bc330f8141bc330f87a,0x143c0600d19818036ff05c000600006064034050100d48c1e0c43103410,0xcc780880508822c001700018000181e031014041e0310cc0d014850340d,0x68050c40d] (by decide +kernel)
def cap_x_9_10 : List (List EntM) := decD16 cap_WS 512 9 [[0x2009a806070201a,0x20090806070201a,0x1a020089006070201a,0x110109006070201a,0x22580406070201a,0x23880406070201a,0x23100406070201a,0x23380406070201a,0x40f1500406070201a,0x21500406070201a,0x21a80406070201a,0x21580406070201a,0x180100406070201a,0x2e0100406070201a,0x360100406070201a,0x460100406070201a],[0x3f0100406070201a,0x5a0100406070201a,0xd008a006100201a,0x20085406100201a,0x2008bc060e0201a,0x1002008bc060e0201a,0x2008a018030201a,0x20085418030201a,0x1e01004b0030201a,0x21580450030201a,0x20780450030201a,0xd0100450030201a,0x110100450030201a,0x1e01004b2030201a,0x18010048a030201a,0x20083006050901a],[0x80100406070901a,0x20083006054401a,0x20083006051101a,0x80100406071101a,0x80100406070d81a,0x80100406072981a,0x20080c2c3e0281a,0x80100406570281a,0x20080c2cff0281a,0x80100406380281a,0x80100406970281a,0x20080c3e160281a,0x20085c06160281a,0x200ad406160281a,0x22080406160281a,0x28000406160281a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_10 : LevelM16 cap_T cap_x_9_10 := capStepF cap_l_8 [0xc433034050340d0143c0c40d198310370105c000c4000c464034050100d,0x841a01431034330880508822c0f020c41700031000311e031014041c063,0x100d0346218c651c80d19472050651c40d0d0680849a1946319434c1308,0x34310cccd03405034050f0310346c0340dc24171a431000860c40501021,0x84040340d1880d0140d0c41e034050340dc2817000860c405010210100d,0x340d0c43318c0d0140d0143c0c40d1b00d0370b05c000c4002183101404,0x26656034051a80d1a8310780d0140d0370dc303105c00218310140408404,0x3431034101a8050cc400cc6ac583305c0013005010688403118e9a13315,0xcc0d03433034050340dc441700031000311900501021010680340d0c431,0x140484462034330cc0d0781e0143ea631305c000c40501031010310c41a,0x5c34014040340d0c40d0680507805088220f80805c690f800c5c1405c3e,0x3190503e0f8050103e012121880d0140d0c41ea78050340d05c00c6014,0xd005010210100d034310341a014220146f0f81e014220883e088170003e,0xc405010210100d03405034051940d0343107a9f0140d034170031a05034,0xc400c70140c431014040c4040c40d0340d0681e07805034170031b05031,0xc981e05c1384c050706e1dc1e1bf200201e0201f1e8630169d0c43e05c00,0x46a70341ec74180781107b210441e046141ac05044330781eaa00d0cc18,0x2011854050380e039420fea404f1e0fc3f98941046a3046a20441304c11,0x8580507017078090200c03405014170601e02011024080301ec982e05c18,0x34081fc0d034082340d0340d04c1e05c0d0781704c1e05c1e05c1e05c1e,0x24080200506018020110440c04ea80141c0300e0300ca980d0200801466,0x1ec0802063016a60200d18c0c0200804c0804c0d23405070080340c0300d,0x141c0300d030080340506008020081ec220201315c221ec05070080381f,0x1e40d088081e47b088920207b07c0e1ecce020090140d02011030131540d,0x5c1185c761880e040080203719805198081ec3f15c081981f1886608805,0xc5c1405014c24140521818833010110441705c6602017b1ec10440803011,0x5c170fc0803017020118640e04014aa4140601400c130f8080506905003,0x1018aa86c0301705c17b22c205c0805c170201186874038100781819c69,0xc00140508a86c3301014050180500304c140531805014052ff0501408c23,0x60141a40304c0004c3f0503f050ab0506987033010140601400c13c2814,0x201704c1306008030180fad10f81804c1804c038746b0381833c6905069,0x74140501105003024030201708c0000c1404c0004c000521e01062ab03e,0x8c041d0231f00c05c3e04c1308c080201808c230641308c1300c232a40e,0x18340107408c2308ead0f82308c080201304c131b01304c3e0001300023,0x607c050060501805003024030201704c0804c0304c130500004c0001814,0x5c080200304c6707c080747056c18030080500805c1808c1300c2308c0e,0x20230200805c080200305c6707c080747002008020230000800c0800c08,0x30081a8080600c00c0600c7c018170300c00c13032460301d1a00c02008,0x30081a8080607c030170300c00c17032490301d1a00c] (by decide +kernel)
def cap_x_9_11 : List (List EntM) := decD16 cap_WS 512 9 [[0x20780406160281a,0x80100406160281a,0xd0100406160281a,0x110100406160281a,0x20080c1c070281a,0x10020080c1c070281a,0x20083006070281a,0x10020780406070281a,0xd0400406070281a,0x110400406070281a,0x200830061f0281a,0xd0083006100281a,0x200830060e0281a,0x100200830060e0281a,0x20085c060e0281a,0x10020085c060e0281a],[0x8010042e0e0281a,0x20083112030281a,0x801004e6030281a,0x100602030281a,0x8010056c030281a,0x80085c9c030281a,0x20085c18030281a,0x2008a018030281a,0x20091418030281a,0x20085418030281a,0x22080418030281a,0x22d80418030281a,0x21580418030281a,0x20780418030281a,0x28100418030281a,0x100418030281a],[0x80100418030281a,0x1e0100418030281a,0xd0100418030281a,0x110100418030281a,0x680418030281a,0x1002008802e030281a,0x2380042e030281a,0xd040042e030281a,0x11040042e030281a,0x1004f0030281a,0x80100406070e01a,0x80100406071c01a,0x20080c0e161381a,0x80100406071381a,0x400406071381a,0x100406070b01a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_11 : LevelM16 cap_T cap_x_9_11 := capStepF cap_l_8 [0x10080206303008022af0203eab0080200302003b8c0895c080740c0301f,0x7c0c08c140201805008024230201304c1300c09000130000e98c1403a1f,0x9dc0c0380e0300808c0802008020130500800c6d020140f8089cc080380e,0x50181a41800e211ac42040650200902018030130500c00c79024140f80c,0x50130526450c1805018acc0000018ab40806018060420604206018aa418,0x44170b8170b81705c6905c030b8178880e0402e04144050000601310818,0x10414ad414acc080f86904c1401000ad01805c08032ae05c030240302076,0x50000500005014060140f8140f80805014050140c4140c4140501488c1a,0xdc0e0400005014050230502308c14050140502305023050140502308c23,0x1df20020180200807c7a03808570110440c022cb0dc11020170441e06011,0x204e138110200c0471d078180472104418046241ac0e0406e1bc310201e,0x44081f41119c1f27d4705eb805c4ec783f995460441eadc11ad817,0x1f6ba05c171387d0fc9f05e251d949046b90001307d480441e270080207d,0x1f00c05c4e1381e0201e0781e020110781ec8c1e0b817898a90381052945,0x1806018060180642c2308c2308c08078310200019c1308c230110c07823,0x24080180602008018060201102408018060340d03408034060180601806,0x201707c871d8060c406024060201708c110c40019c1305c670d00401806,0x380e020080201e0000805c080201705c6707c0804076024870c417000d0,0x5c1f02010024080301805c1806008044090200c0602e06008046270380e,0x5c2e05c6905c170b8178a00e0402e05c080200806008060080202e19808,0xc4080440c05c1703247030101a00c05c08032bd04ebe022bb05c110602e,0xc4080446c030170b80c9200c0407503062030081a80c018060247c01817,0x20080301e07831020110440c05f240324b0300e0300c03008032bc0301e,0x20630204e0201e0780803008ad808aac0805f2502258020100300c07c09,0x38080380e0380c0206a1f00c05c31020110301705c0c9680c0406803008,0x301eb30080200804408044090200c05f2605c170201102408032290380e,0xafec60200908c08046c50001705c1305c1303a6605c0e8a8040240802408,0x201f1d80cb02ca05c1e25008046c91e408026aa0b8080380e2262b0380c,0x380e030080dc310200807ac502008022b702017b2408c9c089d0080380e,0x8b41f0381e0201103818284080240c07ac6020110c40c05ecaca00c9e00c,0x10080c408078310780804408044080603106329af818020110227507c0e,0x686f000310206a018060200605c0819c0805c6807c061c0b2b3800afc23,0xae8230c6670c4231d8000200002008002ccb14080c49cae4080200807c1f,0x4c1304c0804c090200c8b80e0380e0200e0380e002ce0c41eb182302031,0xfa2f220620cc04024080240803023b3c080200806008060090240803013,0x103eb483e0603e0fad404c130f86604c13052d10f818c64140f833c2c23,0x8c23b543e04c1304c131b01304c3e05023c681408c23c042308c231d023,0xcc3e0cc1d8c4330106a1b41304c1304c130fae208ee10cc968c03307423,0x5e68074238c81d0cc1d04c130cc1d0f823b6c3e0cc1304c1304f0c08f02,0xcc1d04c1305c1d05c2305edcb7c2304c1304c1304c13c36de08f03b7433,0xf833b8c2304c1304c1304c1304c0004c1305c2305ed10f833074238cc1d,0xf823] (by decide +kernel)
def cap_x_9_12 : List (List EntM) := decD16 cap_WS 512 9 [[0x80100406070b01a,0xf00802030b01a,0x801004061f0381a,0x20083006100381a,0x80100406100381a,0x1004060e0381a,0x801004060e0381a,0x100418030381a,0x80100448030381a,0x80100440030381a,0x11c002030381a,0x80103c02030381a,0xd0400802030381a,0x230400802030381a,0x110400802030381a,0x390400802030381a],[0x682002030381a,0x882002030381a,0x20085418030801a,0x1004500c0181a,0x10042a0c0181a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_9_12 : LevelM16 cap_T cap_x_9_12 := capStepF cap_l_8 [0x8c3e05ee00f81304c1304c1304c1304c1708c170f8179a4170763405c04,0x8c1304c130246d0200c08c080f80e038b30240803235038080380e03817,0x8f1b0502308c2308c1308c2308c230100c04c7902408020131b40802008,0xcc3307818be81e0781e07b260781707a360cc105742308c180c423b9814,0x134101341010810ba0181bc14b9f1308c330cc3e04c3304c339aa370cc04,0x1384e062eb06042b6c42b5442b4818c7442b4418134101363804080,0xf813c78130f84d9ae6c042391ac330114d52eefba6f6bceed062f4bb018,0xcc1005c105394cbc2eabc814bbaf7052f1bd4000004e0cf1408c42b82dc,0x7afb078171381e05c3305ed6c981700c1705ed307833040338e81005c10,0xba70418f1108c2308c2304c2308c6808c23012fd0cc0005c1e05c1ebfafc,0x2308eeac1706c482308c2308c1308cab08c7508c23010230106505023,0x340d0340d0340d03421034680340d0340d0340d0349805023c1c1408c00,0x8ec15000170cc0d0340d0340dc203305c340d00d0340d1a80d034030340d,0xc433c183118ef4bd6ec0c423b9ae3b7c13b62d70fad49b4330125901049,0x52ed1bc14b9c130f83e0503e05004050040501406a3c0530fc430ec7014,0x8c14052ee0501305c1705c1401014010148f414000140001408c14c12f6,0x141941408c14be2ef052e804c3e0f8140f8140101401014050238f814,0x6841068980502305014be6f00501305c1705c14010140126e050238fc14,0xbdef3bc4310c414b903e0503e0c43e0c43e05276068149bc1a0c64006831,0x527908c149c02308e4108c3108c2308c140002000014c70140c414c1414,0xcc1e0500005014c1c23c70140c414bc83108c14b943e0503e08c2308c3e,0x440804408044090200c90c0e0380e0380e0200e0cc330781e0632407a42,0x7d017180170783307809020090200c060090200c07b260b818c800802008,0x5c3305f2204c170781707b29c9c1ec941e05f1f07817c741e0cc330ce44,0xca033] (by decide +kernel)
def cap_x_9 : List (List EntM) := (((cap_x_9_0 ++ (cap_x_9_1 ++ cap_x_9_2)) ++ (cap_x_9_3 ++ (cap_x_9_4 ++ cap_x_9_5))) ++ ((cap_x_9_6 ++ (cap_x_9_7 ++ cap_x_9_8)) ++ ((cap_x_9_9 ++ cap_x_9_10) ++ (cap_x_9_11 ++ cap_x_9_12))))
theorem cap_l_9 : LevelM16 cap_T cap_x_9 := (LevelM16_append (LevelM16_append (LevelM16_append cap_l_9_0 (LevelM16_append cap_l_9_1 cap_l_9_2)) (LevelM16_append cap_l_9_3 (LevelM16_append cap_l_9_4 cap_l_9_5))) (LevelM16_append (LevelM16_append cap_l_9_6 (LevelM16_append cap_l_9_7 cap_l_9_8)) (LevelM16_append (LevelM16_append cap_l_9_9 cap_l_9_10) (LevelM16_append cap_l_9_11 cap_l_9_12))))
def cap_x_10_0 : List (List EntM) := decD16 cap_WS 512 10 [[0x4010187c0a04030b1,0x20080c0a04030b1,0x20080c0a0404829,0x20080c0a0403029,0x1004060502029,0x20080c0a0403101,0x401018400a0403172,0x40f0080c0a0403172,0x1a020080c0a0403172,0x22020080c0a0403172,0x1e01004060403172,0x401018142404030ea,0x401018143604030ea,0x401018400a04030ea,0x40f0080c0a04030ea,0x1a020080c0a04030ea],[0x22020080c0a04030ea,0x2078040a04030ea,0x40101814240403026,0x40101814360403026,0x401018400a0403026,0x40f0080c0a0403026,0x1a020080c0a0403026,0x22020080c0a0403026,0x20080c0a1202026,0x20080c0a2202026,0x20080c0a1b02026,0x20080cf20502026,0x20080c0e0502026,0x20080c3e0502026,0x20080c200502026,0x200934060502026],[0x20085c060502026,0x200914060502026,0x200890060502026,0x220804060502026,0x22d804060502026,0x207804060502026,0x3001004060502026,0x801004060502026,0x1e01004060502026,0xd01004060502026,0x1101004060502026,0x1004060702026,0x22080406050213e,0x100406050213e,0x10040605021f2,0x40f0080c0a040306a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM16 cap_T cap_x_10_0 := capStepF cap_l_9 [0x18060180601806018060180601806018060180601806018060180601806,0x18060280d03406018060d01e01806028110d006018060340d0340601806,0x18064590d0190942006034060d006018060180a0440647806018060340d,0x4640d0180d4611d0d0340191b0d1210343403406019170180d0180d0180d,0x100401004010040100401001004040100401004011200191f4691c0180d,0x352d034060352c0100401004010040100401146010040113f010040113b,0x100100401010010100436801010040100401004010014c4064c12e4bc06,0x4c8040100401004010040100400401010010040101001004010100100401,0x114b4f0040112b0040448c044880401137019364d1350180d4cc0d0180d,0x40401004010040054a509494f9454f5484e9444e5414e1470114301140,0x4040040101001004db00401004010040100401010040114d5300401001,0xc100415301952541510181c53c1c0181c5380401004010040100401004,0x40020401020c01010900380e038890200c1d4100206b040050380500c08,0xc0600c0b01806018070180d0180e060190180e188620140e014035500e,0xc62188150081500864034010100601006018062400d0180d0180501c05,0x1407014030500303c0802875050070501a0501403863018060340500c16,0x340605006038180146200c1418862050020501a0040405004068900500e,0x500d004040180401890034060140a01403018030340602c060180602806,0xc7500c0300c0500c030140300c6501806050181880500c0d1886205002,0x34050140504c0e0340d04c1200405014050140503405014050140500c03,0x34130141100c010440100c030101704462014050340d01462014140380d,0x38210187006c1b0101b06c8b0440506062004110040406c140460506411,0x2224030180340500e2b0381800c030101704d4e04411084181981101559,0x18181e00e1c01c5680e074040201c1f8080140e0040e0040403a2203818,0x3810022520301004001038010100801018040100414f0601f1b40e01421,0x18110700e0140e0415b0381001010020101f80803801038010100e03a49,0x10060189101c060841507c0602c06018060340605406540100381107d58,0x7c0e18c1f07c06018055581f0600d084150101501015054150180101006,0x68010101a010080688b01c0e09c1a03c08b2c0a0681a088140681a54406,0x3c0602c0601806034060a4065481a07c060381107c05060780680406870,0x14180a4040a4700840101006010060187e028060842902c0a0180401804,0x18060540601806018060180601806018061900654c06194060181f04406,0x18150547005415054060181503415018060180101806018060180601821,0x36010340500c628a42b0340300c0405c0d07c1f018060341f0355708406,0x2c060341b0100d06c84034050341b0340d1880103401010190100d06c14,0x88c0e034080200d014038b00e0340300c0405c0d4c80d03466034055800e,0x7c0e035610381d0100d03084030050341c0340d0040d00404030040341c,0x424a03810020080427403810010080102d04010041330346d0340502c06,0x38050396203810010100380c2100c0380e04001038010100c0100e0400e,0x18060180d0180d0181f01807018060180d01815019340400e07c0b0180d,0x18060155e02c0d02c0402c041900d034060040a00404018042d0060180a,0x68270681a06ac201c1a0101a0100f02007068220501a069350180b03863,0x4d81a02c060381f0142b068040681a0040a004040680407c1a2100a0380a,0x2801010060100d018b50180602806034060340603c0602806034060a406,0x3462035770ac040341b03537018650180602d5f018050340b0102903401,0xac2b0640b064060356706c190356506d69034195f02b010195980d5900d,0x40601006018064e12c0640d5a1630640d034190342b034665a80d035a0,0x65006018060d034018060d0340340d034340180401806018060180601806,0x740d4e406018065b96d018060340d0346c0180d0180d0ac0d6840601806,0x300d07c1d5c80d065b00ad7e0ac040317107c0c07c0d0340d5e41f0100c,0x300c07c0c0300d1b5730340d0300d0341902c0c0180c6581f0ac0c5c00c,0x1004010040100401004010040100401004010b1010040100424c044e92d,0x3406034055e00d02c0500406034055d80d0140d01406018050340401004,0x1a40401004010040100401004010040100401004010044ec04034065e82f,0x34055ec0d034055c80d034050340d034055a40d6c404010040100401004,0x4060100601806018064f0040340d6017f0340d034055f40d02c050180d,0x280d03406018060d03101806028310d006010060340d034060180601806,0xbc100401045c064f406608060180a0dc066040668c06018060340d01806,0x6180c0301007c106cdb264d840100c6a97f0418807c0c07c106441f0100c,0x4b80c0318a6241f0303702c0c0180c61c0c0316d07d636bdae035850ac0c,0x1004010040100401064010040100401004244040100401004010830113e,0x6401f02c0a004060281f028060180d07c0a0180d028620ad6b0296401004,0x10040100419c040100401004010040100401004010044fc04028066900a,0x2c0a0180a0281f0280a0d41f028340340a0ad6c029656d0040100401004,0xc40d0140d0340d034050100d0280d0140d0340d500040281f6940a6481f,0x180a0281f0280a0340503405034665a80d0343507c0a0340d014040340a,0x34060180600406010060180601806018065040d0280d034056540d02c05,0x18060340c0180603406018060340d0d00c018060d0060100607c340340d,0x100401004010040100401004011420186565c060181f030630180666806,0x2c0a0d00a028060340c02c0a0ac0b0280602819010041f0040100401004,0x2831034050340d0180a01805188060340650c0402c0a0d00b028060280c,0x2c0560c0a028060140c1b006034060140d0d40c02c050100b0100b02806,0x190156ac0d0541f0180a0180603406054065100d02c056600b028060280c,0x180d0300b0296f02c2b02c0a0180a0659b0300b0280402c0402c0a0180a,0x10a201004010040100401004011454bc0b0299902c0a18c060280c01981,0x340d0ac1f0357107c0d0180d59804010040100401004010040100401004,0x100401004010045180402c2c004060b006019a407d8b07c1f6201f07c06,0x100401004010046d004011b56c404010040100401004010040100401004,0x183469d9e0d1a56758c635a66718666c34034350ad740d5700d4340d567,0x340d0d435034050340d014040340d0340d034050340d0340d51c0402d9f,0x34056380d689870340d1b5730340d0140d0340d0140d034050100d0d435,0x6001a6900a0115d0101a07c1a0281a5e81a0681a5200d02c050180d0340d,0x280a0340a0ad756881f0296e029686940a0101a6999c0680a0680a069ac,0x28296b40d0642c0180a0180d01829019494c00b028060280a07d8a6241f,0x280c029820180b0282b02c0d0300a0180a0640b0280402da76780c02806,0x100401004010040100401004010040100452931195970180602c0a63c0a,0x100401004010040100452c046b40d6b1aa6ac0d035a90340d035a86d404,0x300b0283402c0a0180a05c040107c01004010040100401004010041a004,0x10040100401004011290100b0283402c0a0180a0300b028340280a01821,0x6e5b802c06071b702c06071b601004010040100401004010040106801001,0x1004010040100401004010041d404004040100401004010044a80402c06,0x1807018060180d01815019280100b019bb6e80b0180504c050180504c04,0x1901507c0602c070180b01806018070180601821018150181f0180b01806,0x1250180b07c630180602dbe02c2102c0402c04] (by decide +kernel)
def cap_x_10_1 : List (List EntM) := decD16 cap_WS 512 10 [[0x20780406050206a,0x100406050206a,0x40101814240403176,0x40f0080c0a0403176,0x1a020080c0a0403176,0x22020080c0a0403176,0x1004060502052,0x801004060502052,0x1a020080c0a04030a6,0x10040605020a6,0xd010040605020a6,0x22020080c0a04030ca,0x10040605020ca,0x11010040605020ca,0x20780406053901a,0x4010187c0a120201a],[0x401018400a120201a,0x4010b80c0a120201a,0x4011200c0a120201a,0x4410080c0a120201a,0x40f0080c0a120201a,0x10020080c0a120201a,0x1a020080c0a120201a,0x22020080c0a120201a,0x20080c0e120201a,0x20091406120201a,0x4010b80c0a8e0201a,0x401018400a220201a,0x4010b80c0a220201a,0x40f0080c0a220201a,0x10020080c0a220201a,0x1a020080c0a220201a],[0x22020080c0a220201a,0x20080c0e220201a,0x22d80406220201a,0x1e0100406220201a,0x40f0080c0a130201a,0x20780406130201a,0x100406130201a,0x4010187c0a1b0201a,0x4010b80c0a1b0201a,0x4410080c0a1b0201a,0x40f0080c0a1b0201a,0x10020080c0a1b0201a,0x1a020080c0a1b0201a,0x22020080c0a1b0201a,0x20080c0e1b0201a,0x1e01004061b0201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM16 cap_T cap_x_10_1 := capStepF cap_l_9 [0x2c0402c0a0180719015720210541f0180b0180b01807018060840605406,0x18c0601c08019c3018210200b01dc102dc002c0a01807065c60200b01c04,0x100401004010040100401001010040100401004011264900b01dc50200a,0x6c0300c0405c1349c0402c0671dc402c06071c202c06071bf0100401004,0x728080300606c1b010950500506c1b188010101b0640d80811014038a830,0x18060180602c07018040180402c060180601c0603406054060846602005,0x200818c0601805724080840801008010640549502006004040180401806,0x1430020040681a0040402004254080381a0201a0280801c080880806808,0xa42100404018042880901806018060180602806034060a4060200602008,0x100401004010040100401004010040100419406018080dc050840d03004,0x1004010040100475806751ce74806071cc07006071cb010040100401004,0xfc140fc1401004010040100476c04011dc7680401004010040100401004,0x681a75c0f018347640f0d1d503dd0745d803dcf74c340700f7341403c14,0x101a0682701c0e03c080281a01c1a09c140681a03c080281a01c1a08814,0x1004010040100401004010040100401004010040101f0180e07c1c0c01a,0x295d06807069e20501a069e9019e778de60181c7801c0181c77c0401004,0x7841403c080281401c147a0070101a7ac0f0200a06807069ec0f81403c08,0x180f018060180a0180d01829019ea01c060280a021e57900801c0a07007,0x10650180602df002c2102c040a42102c0a0180f018060180a0182101829,0x7c80b0181c7c404010040100401004010040100401001010040100401004,0x180a0a5f90841403c060180b0180a01821018290180b019f77d00b0181c,0x7d40a0280c0280602c0a7cc0b03c0c028060281402c0a0100b7e00f0300a,0x200b01c0402c0402c0b0280b02c07054150b01505415195f60180602c0a,0x1540802c077f00b7ec0b0280b01c19110440200a02c0719015110440541f,0xc170340d0781103405034620340602c077f80802863020070200b7f40a,0x440d044140340d1ec0a034130280500e3e0463f02811018130281100c06,0x44130441100c0800c11c1c1105c110781e041630440504462038104600d,0x141b1c0621480405011044190341819808060130440500e4d91c110200c,0x5c0d05c1301c0500c8501c13a00080281705c7d0441304c6704c6700165,0x200b26c06a800d14c030180305c0d034550d0680340503462034060501e,0x56d81706c6806462034041941403463206040340d01403198080368e,0x440500c1700c171980a0369f0300b0281700c1700c0a0187c0341304c13,0x200a0181704c1904c4381e32054056fc1906c19064211880d0181415417,0x15cb0501b59c620380404c1480c632040d0440500c1600c1619807036b4,0x4ebc03c1400c1400ec703c14026a10501304c1305f0804c13c3c1404c00,0xf83e0500577c1406d681880e0501403414051ff050110500500c1419813,0x501b06462034060500d050112040500c141ec070500f0200a0501404c14,0x5003050660280d02c0a050030500303c0902806050130503e0f814015f1,0x6c055a40d0141b014620140500c0300c0504c650500d052000501101403,0x4ef400c0300eec00c0300f0804c1304c0d04c1304c1300c6900c0000c05,0x14620149d014660440300c0504c3e0343e07a070340504c058180d04c05,0xc180300c0300c130200a0341301413214071981104c0300c05020055a80d,0x19c005b01706c701883f0100a02005020058200a1ec0719808198071ec0a,0x1d00e04014078170781704c0704c070fc08028170001305c1304c1319c13,0xe4e92018020081fc11a10180600302003c281805c1383a340416d01406,0x4c1319c1300034014061c0740d0040501802c068406c030180600d06005,0x82c0b018131b00a04c0500c1700c17a0408a2c0705c0305c0301c1705c13,0xad40601c0602c1302c1318c6403434018050180601806018061d00601814,0x501814018341d00e0101302e0c18c060180d0140302c031b00602c16,0x4c14af80f0500305003b200f05009a141404c1304c17c2c1304f1205013,0x5005018140196e1d00e0500b0181401814050180500d04c0500c131b013,0x1403050030506c02814052c601c1400c1400c0f020070501404c140f83e,0x500f0180a0180b04c143440d0d0060140601806018740180602c0605018,0x140d1d0050140500c0300c05034650180602c1802c0a01403034b60180b,0xc0300ee600c0300f0b04c130340d04c1304c1300c0000c05034050340d,0x18050180318803014060340d0fa0e0340d034050340b0140d0160d036f5,0x300b0140b02cb70186c0180a04c1300c03014061d00501805348050186c,0xc050340b0140b2d8061b0060280c0160f0286c018b70180300c0300c13,0x34050341304c0d0341304c1300c031d00501405034050340d0140d00c03,0x2c21094160340602c050340d034058440d052100340d00c0300f0000c03,0x280b01c16ad8080280601c1602dfb02c3c1921505a370540b7000b0840b,0x2dbe02c0b0280b02c0755c1f094160941f02e1318c0b0621e0200b01c0b,0x2c0705a1c0200b01dfc02c3c02c0a02c0719031b5e140581f0200b01dc1,0x2d6f578255580300c250f00b01e1b0200a18c0801c0802e1702a1d0200a,0x180b86a208600b8580300c0300c0300e1f0f00b0f2190f2d800c03095c9,0x9000a0600602878046830281800c0600c170340dc4c1815418034050340d,0x4c1319f14020130001f0141c1c01f011190340c020140206d0340d01403,0x300d01008020080346d020130140302808a3407020030200301c0802008,0xc0b0280c00c0c00c0a0180a0307c0301304f1603013000056dc0c07068,0x19225c60088e008015c20201c0300c07c0d0180c0206a020181b40c03405,0x18c0c0206d0200d014030200302c0702003020030280601c080201302013,0xa20090200904c08c301304f190241300005730140388a5c00e0100e02008,0x2005780080380e07c0e0200c03414020180501303c0500c9202413a9009,0x300d018080340802008014031b4080500a020070200804c140fb1a0203e,0x2018014031e4090340a0180a0240c04c140fb1b0243e024057c80c0380d,0xd1c0304c03000030141c0157203405070050140500c0300c0504c6502009,0x3413014130140d01413bb40300c03b9c0300c03c301304c130341304c13,0x4c0300c05014b30146d020055cc0d0140e00c0300c050383e0343e0ce25,0x2079020080340300c03c140300c1301413248091b4080300d02013d2403,0x5034790246d0200504c6d] (by decide +kernel)
def cap_x_10_2 : List (List EntM) := decD16 cap_WS 512 10 [[0x10020080c0a530201a,0x1a020080c0a560201a,0x22020080c0ab30201a,0x20080c38050201a,0x20080cae050201a,0x20080c70050201a,0x20080d2e050201a,0x20080c4e050201a,0x20080c2c050201a,0x401018400e050201a,0x40f0080c0e050201a,0x1a020080c0e050201a,0x22020080c0e050201a,0x20080e06050201a,0x401018403e050201a,0x4010b80c3e050201a],[0x40f0080c3e050201a,0x10020080c3e050201a,0x7e020080c3e050201a,0x1a020080c3e050201a,0x22020080c3e050201a,0x20780c3e050201a,0x2078043e050201a,0x20080e08050201a,0x20080cdc050201a,0x4010600c20050201a,0x4010b80c20050201a,0x4011400c20050201a,0x4012280c20050201a,0x4410080c20050201a,0x45b0080c20050201a,0x42b0080c20050201a],[0x40f0080c20050201a,0x10020080c20050201a,0x3c020080c20050201a,0x1a020080c20050201a,0x22020080c20050201a,0xd0080c20050201a,0xd0100420050201a,0x20080c1c050201a,0x10020080c1c050201a,0x20080c88050201a,0x20080c62050201a,0x22020080c62050201a,0x200c1406050201a,0x20093406050201a,0x200a5406050201a,0x4010b9cc06050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM16 cap_T cap_x_10_2 := capStepF cap_l_9 [0x243f0503f0501304c1305f0d04c13c641404c00051cd0501d5d00e01013,0xf8140f83e05014784140c1751880e0501415414050180501303c1303c00,0x7cc0b0840b1d00d01814898140622701c1403c1401c0f0200a0500705014,0x1941402c0b0600b0280b03c0a0500f0240a0180a0500b0f8140f83e0500b,0xc130001104c0504c0506c055ec0d220050440101404044051880501413,0x340504c058340d19813014050440004c00014030441304c130341304c11,0x4170101b00c6200c1304c3e0343e8b8118c630036bb0f8090440b8bc06,0x4c0000c0300f0f04c1304c1304c1304c1300c0300c3e06c555f01b1781b,0x7a3207abc05c090780b05c060780004c1304c0300c0300c0304c0300c00,0x180d0140d0340501805018060140600405010061d005014050183e1543e,0x1405018058180d000060000500c06c441304c130180604c1304c0301800,0xc0d01806018060183e8cc0601abd0180601a8a018060180d0140d1b006,0x4c130180604c1304c1300c0300c0d018060d006034060040d010061d003,0x4c0601a8b05c340d01300c0304c0300c0300c03000130000300c03c4813,0x157d0340503801014040200501405038340183e8d03401abe05c090d000,0x500c0802413024080300d0201300c0900c090000804c0504c9601408,0x2008020080340b024060228c020090206d02405014080140d0141300009,0xc1300c0300c0e0240e5f81d0381d0040e0101d00c030380e04c130246a,0xc0300c0300c0004c0000c0300f1904c090271604c1304f1404c1304f47,0x38100b4100f8090f8098e055000130240902c170183ea34178b43e04c03,0xb4330b60e0b41e0142d014030780310018c784005c001a4180417f01404,0x340d034060340d0fa3b8f40d0b408032330222e0442d0142d014090202d,0x340500e1500c0d0340d81f1f05c0011000110641a40d05405010210100d,0x881a0f84018c0d0340d0200501c058da350340a018078c6300340d89405,0x883e0883e0883e05c0008000c8014080201a414068050103e011800381a,0x340d0f80d0fa3b01407016390f82203c080283e01c3e01422014030f803,0xf8030343e0340d0343e05c00c84140f83e1a40d0a405010210100d03406,0x1806018650340d0fa3c0140a0163a0f80d03409028060283e0140d01403,0x18080472b01834018000180d0340d018060180601806018010180401806,0x3810018060200818c060180902006018080341301805018030180902006,0x440a018080181103411034110601107b220441e0441e0401e0dc6b03406,0x1e19c0a028061c00a0111a044370280c022410281101a510dc0a0226d,0x18060180646c0a0281e028060780a01c0a0200a060d3028170dc0a0780a,0x180a0340a0180a0d00a0780a0180a0c40a0180d01806018060198101806,0xd00d01834018340380408d1c0180a0dc0a0180a0300a0180a8580a0340a,0xb100f028060d006b240f0c4090341804c140d01e08c37cb03405c00d2823,0x180a07831028060340601806018060180647434028060c40a044310d242,0xc40a0180a0180a0281a47806018060180a0280a0180a018060180a0340a,0x18060191f0280a01837028730280702808028181e00a0500a078310281a,0x28730180a028060280d0280a0180a078310280a0180d018060180660806,0xb780d0600d0180770c062380701825018060340603406480061c8060180a,0x200a18c060340801e170608201c11028069080801dfd078071cc1102806,0x180d0340d01806018060188e018060180601806018060180601c081cc07,0x1806018060340c0280b02c8201806018060d00c0280b02c061cc0601864,0x110d034060340d00a0d0341ac0a044010280404434060340780a02c73,0xa0180a1541802818028110140a00c110d01e0283407834028110d00a,0x14110040501011014620140504d150d00a0d00a0440b0280ab000a02411,0x14110140500c1104c130280d0281104c0a0001104c0504c050700560c0d,0x380e0280d02a440440b0280ab040a0241100c0a0180a014130160f03405,0xb418bf8090fc09024080301e02011024080274b1001e061840380e03809,0xcb80805c000786707c080401007c04024080301e0241e020119e409bec1e,0x14090380e020080201e1bc0801c1e02808020181fc13020130200802010,0x2011a1c09024080301802011024080242d0432f0243f0242d061850380e,0x140801403020101ff300203f0202d07c080406b01408024080301802418,0x4e031b8030101a00c0340402008020181dc0801c7f028080206602018,0x300a0201102c0a0300903008028060301804c0c0340c1f00c0433203017,0x300500c0c1380c043330303f0302d031ba030101d40c014061880c0206a,0x300c03809030080300a0224403011014050300903008028061b00c06005,0x280804411024090200c06301026870240c0433402679026df031bd0300e,0x2008138080404bcd4089e808b8008710080400c0301f034060240802009,0x39860380403808020631b80801c0c0200a0186302218020181ff020200d,0x264bac0090b41804c0904c090200913808ce00905c00d30401380e739cf,0x240500c2d04094ce4090fc090b40e0388961c050240e03245930080446f,0x380e0201f0200e038080324694008044770264fac4091e4080261002005,0x201893c0802014c0c08088080201092c080203ece8089ec08b840878c08,0x30109333b0267c026e2031f40300e0380c0340602037028080203702808,0x440e0200e0600e0787202009020111b8090280a0180c06250c100903409,0x20070780a0786f01c11cf3239f41e022e38ec1801de407c0a6241f1e807,0x6280e024080380e0380e01c0a1b8070280a020070600a0607701c11be818,0x5009024080203e1bc090200c0f80902408b903e050087940e1e8090200c,0x1ac5a04001168040405a04010040080dc6e0240802408020141dc090200c,0x404e13810c984e07810cdf241381e00010d371c1384e0405a0405a63010,0x1384e0241102e570181116c1816c18061ff04413bf005060030444e,0x34ec744e169d0744106346b03804139134465b9566297e590466096011,0x976610000013809ac83416c1805013bf4130504e0404eca32705f38c9417,0x6380d0141c0440101404044051880501413451129725697a6303e5a9900f,0x441304c05014030441304c130341304c1104c130001104c0504c0507005,0x366c9a8119a00d034039a4090440b99c060340504c058440d1981301405,0x9fc0a00011b963c060610dc0a63d5f1ac0a0440102804044610606107a6b,0x241102c0a0180a9bc180281802a0004405028030466e0780a07a7002811,0x280a0a431029f5029f00286b0280643d0e028379c40a0440b0280aafc0a,0x10044400a194370280b0280a0280a0280902806028180500a0500a07831,0x1004000040106b0100400c0301004010040100101004010040100400c03,0x1c6b020071ac060140300c0300c0300c620040300c6200c030100401004,0x1004010040109101004010040100420c040280601405024050140501805,0x1e010100401004010040000401064010040100401004010040100400404,0x2806b08070240802c070040601c0801c060180d0200a0180501c6200e09,0x10040100401004010040040401004010040108b01004010040100420c04,0x20070181c0200a0180501c0382807808040100401004010000100422004,0x28000281e078670280a0180a0107002806080070040802c070180601c09,0x42c0a0281e9d80a01c0a020070000a0281e028170dc0a] (by decide +kernel)
def cap_x_10_3 : List (List EntM) := decD16 cap_WS 512 10 [[0x2009cc06050201a,0x200ad806050201a,0x4010b93806050201a,0x20093806050201a,0x20083006050201a,0x4011205c06050201a,0x40f0085c06050201a,0x4980085c06050201a,0x1a020085c06050201a,0x46020085c06050201a,0x22020085c06050201a,0x200a5806050201a,0x20096006050201a,0x2009e806050201a,0x20096406050201a,0x40f0091406050201a],[0x1a020091406050201a,0x22020091406050201a,0x4350089006050201a,0x40f0089006050201a,0x10020089006050201a,0x1a020089006050201a,0x22020089006050201a,0x110089006050201a,0x110109006050201a,0x20088006050201a,0x10020088006050201a,0x20099806050201a,0x2009a006050201a,0x1a02009a006050201a,0x28300406050201a,0x22800406050201a],[0x28380406050201a,0x28400406050201a,0x23800406050201a,0x1a022080406050201a,0x22580406050201a,0x23d80406050201a,0x23880406050201a,0x1a022d80406050201a,0x40f1500406050201a,0x21500406050201a,0x21a80406050201a,0x21580406050201a,0x10020780406050201a,0x3c020780406050201a,0x1a020780406050201a,0x24c00406050201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM16 cap_T cap_x_10_3 := capStepF cap_l_9 [0x6028340780d034670340601806018060040601006018060180601806,0x180600006018060340d018060140600c060280dca83407834018060d006,0xd0060040a010060280603406034670190c0180601ac3018060180a07a75,0x28060140a00c1702817cb0170780a0180602834078340346705c0d01806,0x401f0107002806b100a0241e0000a018060281e028060000a0d00a03417,0x1c00020940201e04c0804c08cb40805f2e02017000080401e19c9607c08,0x258090200c6480e00409010080200e0380e0380e1aa78020070201e02808,0x2405024030200807809138090200c043370244e02400020080404e10010,0x138100246a0200b0240602277020080201e0000802408250090200c82c13,0x5c4e0434fc784e05c4e0400e0240e64c100040e0101003810038100380e,0x5c4e0783f0243f05c13bfc0505c0305c3f05f3805c090273205c4e0432e,0x19c6807c1f01008018709f009000170240902c170181e9f67b0267a07800,0x1a80801ab902007018060206301c0804c08020530233e02017000080d034,0x2007000070007d01c150c46701c0401c040280a01c06054650200a02008,0x1c0070206301c0802c0701c0001c0001e75018070280701e1901c1701c16,0x1c089d80a01c078840705c0705c0801c1505c6701c0401c041a00a01c15,0x5007000070033f020201d8070682019c07010070100a01c1a1c0070206a,0x28070687001c0a0800701c0001c0001e770200701c0a1bc0801c0705c07,0x280a0187001c0a9e00801c070280705c070500801c1705c6701c0401c04,0x240a018079c00a0280a05c0a0500a003400dc31028290c4670280402804,0x1805018060040501006014060140501406194080280b028079f80a0280a,0x14050180501403018058200d04c130180604c0600006028130340503405,0xc03034064280601806b14060180602818a080601803018060180d0140d,0x2806a2c070001801c64062e600c0303406019940180101c040180701806,0x1c7f0200701806c000300c0300c0300c0300c0300c031980300c03a1408,0x20056540d00405010080140e014050140e02806b18070240802c0701806,0x4c090140500c0801413024080300dd040904c09000080201304c0504c05,0x381f0240802c0901808a18080200803403020090207902405014080140d,0xa34070001801c78062e700c03038080299607c0101c04060071e01800c03,0x180a01c09020071e00ac140300c0300c0300c0300c0300c03a200802831,0x4c0704c070546403405070070340a028070180d02808080070240802c07,0x200501c0500c0700c07a080601c7f2080a01c080140301c031980703407,0xc081ec070500704c3101c1a1e0220141c01c1c028070687801c0818c07,0x280a018070280501c0500c0700c07a180801c0702877020071e00500c07,0x280a028090280601c0a01403034660280d028130c40a0a40d0141c0280d,0x1881020340d0061900d01806018061a00601806018650200a0140a01689,0x1806018630180601808020650200618c060180818c0601806018080340d,0x180701808868080349b18c0d018080d0080d06301834018640340601806,0x8c170000800008d40230d00d01834018680d00e0100e020081940801806,0x200623c6807c0e0200b018650243402255a3c63ab0090345304c0902009,0x18c08018650200a0200818c070200814c080880802034a3e9e022ea02006,0x180d0180b0d0340240b018340180d018060180601806019970180601806,0x186501806018060180601806018080dc0a024080180a0180b0340d0240b,0x18060180a0340a02c65018710183401806028310340d034060180626806,0x246501806018080180d0180d0180a0286501872018060180a02c7101865,0x19408024060201402c34194091c4080240602034bac0d0506802df60189a,0x1804018040180601806018060186302037194081c8080200602c141c409,0x180d034340d034018060d006000060d0340340d03406018750180601801,0x1800000060180601a909169301806ab406018060340d018060180501803,0x8c17000230033dd44230d00d01834018750d00e01034010231c69501806,0xa580f0d29703c34000000d009a4656a4a94ab8340345505013050340d017,0x18000181304c0d0140d014061a005018060040501006014060140501406,0x18c0601aaf018060180503405014060140500c060140d04c130180601813,0x180601801018040180401806018060180601a9a0180600c0601806a6646,0x18060140600c060280d0d031018060d00600006028310340d0340601868,0x1a00a0295d0281aa700601abf018060180a0de9b01806aac06018060340d,0x1c0a0280a020370280701c0a02a2602814028310c40a068310280602806,0x100300c0401001010040100401075010d401004010040100300c040129d,0xc0300c03004031d40300c0300c03010040100400004354041d40401004,0x10040100401004014050180502c061d4060280c014050180502c061d406,0x10040100401004010040100401004004040100401004010042d00401004,0x18010180b018060180d03005018030180b018060180a064040100401000,0x1004010b5010040100401004010040100b018060180b018060180a0300b,0x18060281901004010040000401004010040100401004010040040401004,0x380b0180101806018060280902c060180602c060180d02405018030180b,0x200b0d0080d0340d03423c0902001024040206802c34038080380e0380e,0x22b802009020080d0091a8080140900c0802c34020550d0090203402400,0x1034010061a0060d0060340603406034060180b0240800009018080206a,0xc17034060341705c090241701806cf8170d3520343403417034060040d,0x280005c09024340d0060001701806a7809ae4170d0340d006034090140d,0x300a01c0a0281702814028000807c0281a0800a0100a0100a6e40a06868,0x2c0402c0b0280b02c0a08403188030342102c07028340280a0280802806,0xc0300ea10300b0280002c0002c0a2180b02831bb00300c0d0300102804,0x289b02c0a0300b028130280a8fc0a00c0300c0300c0300c0300c6c00c03,0x4c0504c051a80800405010081a0056600d0140e014050140e02c0a0240b,0x200d014050200501403020050340504c091a80804c090000802c0d02013,0x2c0a02c0b0282100c030342102c090200302406022a202008ae80802408,0xc03a900902c0a0000b0288602c0a0c6ed00c03034090040a0100b0100b,0x28090240a024090280902c0a90c0a02a400280300c0300c0300c0300c03,0xc6c02814028130c40a0800a068220141c02806029bb0281a1d40a1880b,0x201f0340602c0b07c0501c05a8c0a0280aa88080280a0180c0280702805,0x18c0601c070200b0200886c0884c0d0206a021fe0204cacc08192f0021c5,0x1004c0240800409010081a00b6640e0200e0380e0380e02c0801c0a18c0a,0x2037024080140900c0802e0c022030246a022b7024000200b13008132f1,0x199a0180701806034060340602c090200b02406022a502008aac0802408,0x812ac022b901c000c40a0180719031bc80d0c40d0180101c046f00401868,0x24080280602c070180601c090200701806034080140700e120280601c81,0xc6f38f419038090040a0100b0100b02c0a02c0b02958038190383108007,0x9b40a02a4102ab1024050280302c0a02c0a066b00240b0280002c0a02c0a,0x1100d749d30180e011c60105866c1507c0b028090240a024090280902c0a,0x1e60986580c4349080d0581387e1c0500805417000440004402064d4f1f,0x141c0840d0340d0340d02c0f01ea7aa2a6b280f0c40902a93a50060c463,0x18c079a00d0346d0200d014038780303408034150fc13154121900d03406,0x1903101de601c0601dc701c1a0280a07c0501407aa80daa40f0240a18c06,0xa6c07018631b80801c730280701c1601e2001c14204070543101c2001c1a,0x100b1a00a02c0b01c700542c054150540b01c07aac0701c07a940801c07,0xc0b00c0b0280b01c1705c080280b01c640544405c1507c08004070100b,0xb01c091a8080280801c0801c0a0fc0801407] (by decide +kernel)
def cap_x_10_4 : List (List EntM) := decD16 cap_WS 512 10 [[0x1090100406050201a,0x6f0100406050201a,0x300100406050201a,0x1a080100406050201a,0x46080100406050201a,0x22080100406050201a,0x72080100406050201a,0x180100406050201a,0x2e0100406050201a,0x1a1e0100406050201a,0x221e0100406050201a,0x3f0100406050201a,0x460d0100406050201a,0x1680d0100406050201a,0x220d0100406050201a,0xb40d0100406050201a],[0x230100406050201a,0x390100406050201a,0x5a0100406050201a,0xd0400406050201a,0x110400406050201a,0x114006050201a,0x20080c0e1c0201a,0x20080c0e380201a,0x20080c0e270201a,0x20080c3e070201a,0x20080c20070201a,0x20089006070201a,0x20780406070201a,0xd0100406070201a,0x110100406070201a,0x2008a006100201a],[0x100450030201a,0x100406160281a,0x80100406070281a,0x20083006100281a,0x100418030281a,0x8010042e030281a,0x400802030381a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM16 cap_T cap_x_10_4 := capStepF cap_l_9 [0x1004010040100400c0300404010040100401004010040100400c0301004,0x94c0503c890380d0180300c0100c0300c0300c0300c03010040000435804,0x100425404010040100401004010040100401005014060140d23c0601405,0x381c0181c05004010000100401004010040100401004010010100401004,0x100402c0f0180603c8f0182003c0107c0f9240e07c060140f00c1403e22,0x10040100401004004040100401004010a20100401004010040100401004,0x3e4a0381f01805034030500d88c0e034060341401004000040100401004,0x800e0100f0100e7500f0680f0699c07c0b03c010180f01806b080f9501f,0x1e6203e591bc0992c0f0500f0500f0500f0000f000200201a08008d5014,0x50170380403c0403dd503c1a6741f0800703c0003c0003c3402a9003e8f,0x3c0603c296783e03c3402a9103e6303e5a03c0f0500f0500805c2002355,0x3c140341403c1403c0003c0021c090a43e0df560503e0380403c04035d6,0x75c0f0a59f0f80b0280f0000f0000aa540f018650243403e6e02a5b03e4c,0x3c3403c0f9cc0a9700f03c1403c14030170f817d5c1405c0e0100f0100f,0xa7c3ea003ebd00300c0103c047740f7285f6816017d5900c6200c5f0fa96,0x93647ad23e00c0300c0300c0300c0300c03c180300ebc03c000fac703c3e,0x180d01806019a10180d0180300c0d0180b03c06a600fa382003c139a40f,0xc0300c0300c0300ebe03c000d2c803c340d006a0434bd40300c0103404,0x381a6881402c0f0180603c0601ac603e659980f93a48ad40600c0300c03,0x3e6a1dc0993c0500c0f00c6d020140500803c1203c1a03c220141c03c1c,0xa40f034050700f0340d0180d0340d014070140303c0303c0d02a9901e6c,0x2a9a034061c4090340f9bc0a9ae500140303c031e4090340d0340f0480d,0x500102804778040180d0180668c060280603406034060140a0140303c03,0x1805028030500d0500a0180a052c4028000c6c903c310280602831be00d,0x1ded01c1a01de801c1a0280b028060180a018060800a9b40a02a510dc0a,0x1def01c1a0141c01c1c02807028070280801c07050070502001c1a03c20,0x29f70281a029e90280602807028070280801e2701c1401c1a01c1303c22,0x2a9c0280619408028079c40a0286e0240a02814028140281a0282903c31,0x500708007068070c40f0c4077e807068077a80707c0a02c0a01ebf0280a,0x101a03c08029a5068070683f0501706a9d01c0a18c0801c078a00705007,0x280501c030500f0200a050070500f0200a068070682005c1400407011ee,0x100b0100b03c0c0280b02c0a0a42c050170a40b01c060280a0200702007,0x280a0140a00c0b03c0c0280b0281403c0c0280b02c0a0a45105c140040a,0x1c0402c0402c0f0200a02c0b01c1f0b0140b01f0280b02c0a9c80a0280c,0x2c0f0200a02c070500b01c0002c0002eca03c080280b01c31be43e05001,0x7601a0c5a606831068570501a0801a0286302007020070280501c0302c03,0x5031050310500f08000068200801acfc2006b58c80200801403deb0680f,0x154140a4510a40f000200000fb280f0c40fa480f9925f974310c40f0500f,0x290c4510a7400c429d67211443e0500f7e02903dd90a43169c290c429,0xf03c71a5c060d2ca03c3103e5e0c43103c1403c140c4140c41403c51,0x814040100401004010040100401004010040100401004010040100f00051,0x34880141b01462014050140406c0504c0b01acb9480b0181c8900b0181c,0x7aeeb3c0d0374204c1304c0d04c1304c1304c1300013000130141b015a8,0x100d0140d0f80d0face07ad1b400d01413016cd0346604c05016f60facc,0x4c1304c0d0341304c1304c0d0000d0140d0140d03405034740140501405,0x343eb480d0340d0140d1b00d01405016cd036f70340d036e80340d03743,0xd1f4404c130001325805070056a40d0141c01405014050101c014130340d,0x14050140d01413bbeda0340dba6d9b3033d1b4504c1304c130341304c13,0x340d0340d0340d03405034040340d0340d0343e1a80d0f833b6c0d1b413,0x340d0340d0340d0340d0140d0340dd28340780d0341e0d01e0d00d0000d,0xcdaa04033040050cc040402d04010041210340d034310780db780dbe00d,0xb381e04efb0142db301ed304e0404e0401e13810d3f4b1381e000100cc10,0x100d0340d0340d0340db8833b92e3b86e007af3b7c0d0782d0cc2db482d,0x340dd40340cc0d037520343403400034340d0340340d1a00d0340d0140d,0x5465bac0d036ea0cc630340dbc80d0340d0346a0340d0340d0140d0340d,0xc40d0c44419015034150140d011c8010151400d6ac0d034150540d0340d,0xb780d036db0140db5ad5b52d30340d036d1b435311015110310004400015,0x7b0040683e068316b01a0c41a0881a0681abe431bc6f00c46303431b800d,0xf8220f8220f820080000800006b58d50200801a0801a08020068050c404,0x6b40d034210340d03421be431034310c6eab92e3b84310c40508adc0f822,0xf8510c4000a759d58510f8290c40d0c4510a405034047e4040840d0840d,0x200e03865bac0d036f90c6e50c431b883103405036dd0f80d0f80d0340d,0x7afb0b41802011d6c09bf8090240802408031ae0380e038080380502409,0x141c01413024080240803018026fa02008044080470102409020090200c,0x140dc0c09c080d0141304c0904c0d04c0504c1304c05024056bc0d01405,0xc0300c0300c03d1c0300c0e0240e6c1610395a0395500c03c100901409,0x6c4040ec0404c040101304c040131b0271a02718c4f1902717c4315c3b49,0x4c131a70d00c1304c13c301304c13c2c1304c13c2013051da0101401023,0x8c14c731dc80141031f08c1300f1900c1304c0904c1304f1104c1304c13,0x272f02409020090200c6c80e0380e0200e03809024080380e05023c8414,0x200c07809c8c080201102011cd009024080240803018d6840060080475b,0xc933902733c2b5ccc709cc30703809039b35880e5700e56c0e5500902009,0x10376d00402004010081d80404c04cec09ce009cdb29cf33a02735c8b2e,0xca326c9f3f020080203704c6705c130201305c13020170201705ddb0101f,0x6d4040ec0404c0405f3dd003702008cdf38cb81702009cb4080232a0dc08,0xd574dd3b58d534cd4f4a04f47d2013d1b4504f4304f420eddc0103b0103b,0x357d4759d5b50] (by decide +kernel)
def cap_x_10 : List (List EntM) := ((cap_x_10_0 ++ cap_x_10_1) ++ (cap_x_10_2 ++ (cap_x_10_3 ++ cap_x_10_4)))
theorem cap_l_10 : LevelM16 cap_T cap_x_10 := (LevelM16_append (LevelM16_append cap_l_10_0 cap_l_10_1) (LevelM16_append cap_l_10_2 (LevelM16_append cap_l_10_3 cap_l_10_4)))
def cap_x_11 : List (List EntM) := decD16 cap_WS 512 11 [[0x20080c0a0403172,0x20080c0a04030ea,0x20080c0a0403026,0x1004060502026,0x20080c0a0403176,0x20080c0a120201a,0x20080c0a220201a,0x20080c0a1b0201a,0x20080c0e050201a,0x20080c3e050201a,0x20080c20050201a,0x20085c06050201a,0x20091406050201a,0x20089006050201a,0x22080406050201a,0x22d80406050201a],[0x20780406050201a,0x80100406050201a,0x1e0100406050201a,0xd0100406050201a,0x110100406050201a,0x100406070201a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cap_l_11 : LevelM16 cap_T cap_x_11 := capStepF cap_l_10 [0x4900040100401005c800c0300db61d40300c036500300c030100300002,0x4480300c6200c0300c6200c0400804008040080400c02004010040400401,0x7240401004775b7010040100404c0400c040100400004444064410e43c06,0x10041c00401004010040040400401010011f80100401004010040100401,0x100301004010000110d0111801917455194580607114070060711301004,0x401004010040400401004040040100404005ca01004011950100401013,0x4791c474060351b034060351a01004010040100401004010010040400484,0x485294812f0112b0112801133490044b80449c0448c040100442c0447c06,0x119601004010130100301004010000110c429324a9314992d495304892c,0x1004010040100425401004010040400401010010040100404005b801004,0xc6200c0100c0300c5d04d3d0193c0253b0181c0241c0181c4e80401004,0x6f00300c035341352c13524135400300d6c00c0000c5d4e85d4811a17513,0xc0300c0d0194f5294e5214c51c0300c0300c031995100c0373c0300c03,0x558130d006550135640300d6e00c0000c0d0180648406034061d00300c01,0x5600655d535540656c0300c6c5680300c0300c037400300c036900300c03,0x5980300de900d7000c0000c0e0240e4891b0391400c030040300c0303813,0x5895f1b56700c0300c0300c036f80300c036980300c0358c095841358013,0x5010054900401404004050100404c0501003000005940959009,0x156b04c130156600c130155900c130155000dea00000000000000000069,0x1801018040180d0180d01974035735c572034130156f04c130156d03413,0x51c1303403019790d034019770d1990d000019e10343403406019250180d,0x10090390e0384e425085f0065ed765f97d5e1d35e9750180d57c0d0180d,0x624096144e6084e7b1eb6718100009789711380e0240e4991c039150040e,0x18c0258e6358b6217670d875d4096280961953611487a1e704d8300c09,0x6700052010524a0040045201004148700101301000,0x6859b669c767d9865da06099e5dc13580135501304c0354813525ed00000,0x4c1304c13014030141c015290340101404014050700500c0504da2675d8,0x4c0568c0d6a18469c0d04c0500c0500c665440300c1304c130341301400,0x3434034061a0064a80600406010060340603406034066a40d04c0569413,0x6a9750180d0240d01813034030180d529ac02434019ba0d0000199d0d1e3,0x4d534010041a00b4ac041500404c0400000195b06bdae6b40918dab019c2,0x5841302c030d00b0d01352c000007c00000000000000000000150040040b,0x4b00d0141c0146200c0504dd902db90d00b0d1bb615c702d7f0d00b0d013,0x4c130140004c0004c0b0341304c13014030141c004054d813010051d405,0x11013015bd04c0b035bf618130158004c0b0340500c6c5680300c0500c13,0x67864111e45c8440e13b0040b4e538011370e00b4b51d0e1194583843c38,0x5f5787156204c0b5795d00d5c02d5569d4c7104471c0b001460004402c44,0x1004158041592f010560101301000000007680b705c002c636adc66217e,0x4d6304d5604d4d0000000000000007b400001ee7a80000000004564f93f,0x4480301413765ce6c5b2771cd6b1d87318f641db72d897117904c1300d68,0x140004c1304c130341304c130140300405010050141c015300340507005,0x15b3035d2034130159104dd1629c50346d59c0300c0556c0304c0500c13,0x81a0081e55cc2000427505420114009d3c09d314782745c274402708013,0x6b58e6358b7197b04dd500d69745646fd576a14e761d40002076dcb081bb,0x5d0510040b51145011430e53d02d3247c394603944439145da75db46d5d6,0x2d7c04c0b00d6a7496502d586a54f7640b00051771cd1440b145a2145e6,0x45010454cc041140404c0400000195b06bdae7680b649937598c,0x1e678de5789e4784137801377c13779ee0000000000] (by decide +kernel)
def cap_x_12 : List (List EntM) := [[([0, 1, 2, 3, 4, 5].map xN, 10, 2)]]
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM16 cap_T cap_x_12 := capStepF cap_l_11 [0x45d0e4510d464004580044c0047510000014300142d0a005090050800400,0x4711546d12461114690f] (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := by
  intro e he; rcases List.mem_singleton.mp he with rfl
  exact cap_l_12 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)
def T_raw : Nat := 6196109759511015424
def wit : Circuit := ⟨[⟨.or, [1,5]⟩, ⟨.and, [4,0]⟩, ⟨.or, [4,3]⟩, ⟨.and, [6,3]⟩, ⟨.or, [2,1]⟩, ⟨.not, [7]⟩, ⟨.and, [11,4]⟩, ⟨.and, [10,8]⟩, ⟨.and, [11,5]⟩, ⟨.or, [14,13]⟩, ⟨.not, [9]⟩, ⟨.or, [16,12]⟩, ⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 12) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_128675__k13_aux

theorem PEqualNP.Outside.V_meta_128675__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128675__k13_aux.upper, PEqualNP.Outside.V_meta_128675__k13_aux.lower⟩
