import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127168__k13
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
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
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
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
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
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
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
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def w0 : Nat := 0xaaaa

def w1 : Nat := 0xa0aaaaa

def w2 : Nat := 0xa0a0aaaa

def w3 : Nat := 0xaaaaaaaa

def w4 : Nat := 0xcccccccc

def w5 : Nat := 0xeeeeeeee

def w6 : Nat := 0xf0f0f0f0

def w7 : Nat := 0xf0f0fafa

def w8 : Nat := 0xff00ff00

def w9 : Nat := 0xaa000000aa

def w10 : Nat := 0x80800000808

def w11 : Nat := 0xa0a00000a00

def w12 : Nat := 0xa0a00000a0a

def w13 : Nat := 0xa0a00000aaa

def w14 : Nat := 0xa0a0000aaaa

def w15 : Nat := 0xa0a00aa0aaa

def w16 : Nat := 0xa0aaaaaaaaa

def w17 : Nat := 0xc0c00000c0c

def w18 : Nat := 0xc0c00cc0ccc

def w19 : Nat := 0xc0ccccccccc

def w20 : Nat := 0xf0a00000f0a

def w21 : Nat := 0xf0f00000000

def w22 : Nat := 0xf0f00000a0a

def w23 : Nat := 0xf0f00000f00

def w24 : Nat := 0x2a2a00002a2a

def w25 : Nat := 0x3f3f00003f00

def w26 : Nat := 0x4444000044cc

def w27 : Nat := 0x44440000cccc

def w28 : Nat := 0x444400cc44cc

def w29 : Nat := 0x4444cccccccc

def w30 : Nat := 0x555500005500

def w31 : Nat := 0x5f5f00005f00

def w32 : Nat := 0x888800008888

def w33 : Nat := 0x88880000cccc

def w34 : Nat := 0x8888cccccccc

def w35 : Nat := 0xa0a00000a0a0

def w36 : Nat := 0xa0a00000aaaa

def w37 : Nat := 0xa0a0aaaaaaaa

def w38 : Nat := 0xaa0a0000aa0a

def w39 : Nat := 0xaaaa00000000

def w40 : Nat := 0xaaaa00000a0a

def w41 : Nat := 0xaaaa00002222

def w42 : Nat := 0xaaaa0000aa00

def w43 : Nat := 0xaaaa0000aaaa

def w44 : Nat := 0xaaaa00aaaaaa

def w45 : Nat := 0xaaaaaaaaaaaa

def w46 : Nat := 0xaaaacccceeee

def w47 : Nat := 0xaaaaf0f0fafa

def w48 : Nat := 0xafaf0000af00

def w49 : Nat := 0xc0c00000cccc

def w50 : Nat := 0xc4c40000c4c4

def w51 : Nat := 0xc4c400ccc4cc

def w52 : Nat := 0xc8c80000c8c8

def w53 : Nat := 0xcccc00000000

def w54 : Nat := 0xcccc0000cccc

def w55 : Nat := 0xcccc00cccccc

def w56 : Nat := 0xcccccccccccc

def w57 : Nat := 0xeeee0000eeee

def w58 : Nat := 0xf0f00000f000

def w59 : Nat := 0xf0f00000f0f0

def w60 : Nat := 0xf0f00000fafa

def w61 : Nat := 0xf0f00000fcfc

def w62 : Nat := 0xf0f0aaaafafa

def w63 : Nat := 0xf4f40000f4f4

def w64 : Nat := 0xf4f40000f4fc

def w65 : Nat := 0xf4f40000fcfc

def w66 : Nat := 0xf5f50000f500

def w67 : Nat := 0xf5f50000f5f0

def w68 : Nat := 0xf8f80000f8f8

def w69 : Nat := 0xfafa0000fa00

def w70 : Nat := 0xfafa0000faf0

def w71 : Nat := 0xfafa0000fafa

def w72 : Nat := 0xfafa00fafafa

def w73 : Nat := 0xfafafafafafa

def w74 : Nat := 0xfcfc0000fcfc

def w75 : Nat := 0xff000000ff00

def w76 : Nat := 0xff00ff00ff00

def w77 : Nat := 0xffaa0000ffaa

def w78 : Nat := 0xffff00000000

def w79 : Nat := 0xffff00000a0a

def w80 : Nat := 0xffff0000aaaa

def w81 : Nat := 0xffff0000cccc

def w82 : Nat := 0xffff0000f0f0

def w83 : Nat := 0xffff0000ff00

def w84 : Nat := 0xffffaaaaaaaa

def w85 : Nat := 0xffffff00ff00

def w86 : Nat := 0xaa00aa00aa00aa

def w87 : Nat := 0xcc00cc00cc00cc

def w88 : Nat := 0xcccccc00cccccc

def w89 : Nat := 0xee00ee00ee00ee

def w90 : Nat := 0xf000f000f000f0

def w91 : Nat := 0xf0aafa00f0aafa

def w92 : Nat := 0xff00ff00000000

def w93 : Nat := 0xa0a0a0a0a0a0a0a

def w94 : Nat := 0xa0a0a0aaaaaaaaa

def w95 : Nat := 0xa0aaaaa0a00aa00

def w96 : Nat := 0xa0aaaaa0a0aaaaa

def w97 : Nat := 0xa0afafa0a00faf0

def w98 : Nat := 0xa0afafa0a0afafa

def w99 : Nat := 0xa0affff0a0a0a0a

def w100 : Nat := 0xc0c0c0c0c0c0c0c

def w101 : Nat := 0xc0c0c0c0ccc0ccc

def w102 : Nat := 0xc0c0c0ccccccccc

def w103 : Nat := 0xf0f00000f0f0000

def w104 : Nat := 0xf0f00000f0faaaa

def w105 : Nat := 0xf0f0000afafaaaa

def w106 : Nat := 0xf0f0a0a0f0f0a0a

def w107 : Nat := 0xf0f0f0f00000000

def w108 : Nat := 0xf0f0f0f00000a0a

def w109 : Nat := 0xf0f0f0f0a0a0a0a

def w110 : Nat := 0xf0f0f0f0f000f00

def w111 : Nat := 0xf0faaaa0f0faaaa

def w112 : Nat := 0xf0fafaf0000aaaa

def w113 : Nat := 0xf0ff0f00f0ff0f0

def w114 : Nat := 0xf0ff0f0afaffafa

def w115 : Nat := 0xf0ffafa0f0ffafa

def w116 : Nat := 0xf0fffff00000000

def w117 : Nat := 0xf0fffff0a0aaaaa

def w118 : Nat := 0xf0fffff0f00ff00

def w119 : Nat := 0xf0fffff0f0ff0f0

def w120 : Nat := 0x1111555511005500

def w121 : Nat := 0x2222222222222222

def w122 : Nat := 0x22222a2a22222a2a

def w123 : Nat := 0x2222aaaa2200aa00

def w124 : Nat := 0x2222aaaa22222222

def w125 : Nat := 0x2222aaaa2222aaaa

def w126 : Nat := 0x2a2a2a2a2a2a2a2a

def w127 : Nat := 0x3030303030303030

def w128 : Nat := 0x30f030f030f030f0

def w129 : Nat := 0x3232323232323232

def w130 : Nat := 0x3232fafa3232fafa

def w131 : Nat := 0x3300330033003300

def w132 : Nat := 0x33003300ff00ff00

def w133 : Nat := 0x3300ff003300ff00

def w134 : Nat := 0x3333333300000000

def w135 : Nat := 0x33333b3b00000000

def w136 : Nat := 0x33333f3f33003f00

def w137 : Nat := 0x3333bbbb00000000

def w138 : Nat := 0x3333ffff00000000

def w139 : Nat := 0x3333ffff3300ff00

def w140 : Nat := 0x3f3f3f3f3f003f00

def w141 : Nat := 0x4040404040c040c0

def w142 : Nat := 0x4444444444444444

def w143 : Nat := 0x4444444444cc44cc

def w144 : Nat := 0x44444444cccccccc

def w145 : Nat := 0x44444c4c44444c4c

def w146 : Nat := 0x4444c4c444ccc4cc

def w147 : Nat := 0x4444cccc44444444

def w148 : Nat := 0x4444cccc44cccccc

def w149 : Nat := 0x4444ffff44444444

def w150 : Nat := 0x44cc44cc44cc44cc

def w151 : Nat := 0x5050505050505050

def w152 : Nat := 0x5050505050f050f0

def w153 : Nat := 0x5500550055005500

def w154 : Nat := 0x55005500ff00ff00

def w155 : Nat := 0x5555000055ff0000

def w156 : Nat := 0x5555555500000000

def w157 : Nat := 0x5555555555005500

def w158 : Nat := 0x55555f5f55005f00

def w159 : Nat := 0x5555aaaa55ffaa00

def w160 : Nat := 0x5555f5f55500f500

def w161 : Nat := 0x5555f5f55500f5f0

def w162 : Nat := 0x5555ffff00000000

def w163 : Nat := 0x5555ffff5500ff00

def w164 : Nat := 0x7777777700000000

def w165 : Nat := 0x8080808088888888

def w166 : Nat := 0x80808080aaaaaaaa

def w167 : Nat := 0x8888888800000000

def w168 : Nat := 0x8888888888888888

def w169 : Nat := 0x88888888aaaaaaaa

def w170 : Nat := 0x88888888cccccccc

def w171 : Nat := 0x8888aaaa8888aaaa

def w172 : Nat := 0x8888cccc8888cccc

def w173 : Nat := 0x8a8a8a8a8a8a8a8a

def w174 : Nat := 0x8c8c8c8c8c8c8c8c

def w175 : Nat := 0xa0a00000aaaaaaaa

def w176 : Nat := 0xa0a00a0aa0a00a0a

def w177 : Nat := 0xa0a0a0a0a000a000

def w178 : Nat := 0xa0a0a0a0a0a0a0a0

def w179 : Nat := 0xa0a0a0a0a0a0aaaa

def w180 : Nat := 0xa0a0a0a0a0aaa0aa

def w181 : Nat := 0xa0a0a0a0a8a8a8a8

def w182 : Nat := 0xa0a0a0a0aaaaaaaa

def w183 : Nat := 0xa0a0aaaaa000aa00

def w184 : Nat := 0xa0a0aaaaa0a0aaa0

def w185 : Nat := 0xa0a0aaaaa0a0aaaa

def w186 : Nat := 0xa0a0afafa0a0afa0

def w187 : Nat := 0xa0a0f0f0a000f0f0

def w188 : Nat := 0xa0a0f0f0a0a0f0f0

def w189 : Nat := 0xa2a2a2a2aaaaaaaa

def w190 : Nat := 0xa8a8a8a8a8a8a8a8

def w191 : Nat := 0xaa00aa00aa00aa00

def w192 : Nat := 0xaa00aa00ff00ff00

def w193 : Nat := 0xaa00aaaaaa00aaaa

def w194 : Nat := 0xaa00ff00aa00ff00

def w195 : Nat := 0xaa22aa22aa22aa22

def w196 : Nat := 0xaa88aa88aa88aa88

def w197 : Nat := 0xaaaa0000aaaa0000

def w198 : Nat := 0xaaaa0000aaaaaaaa

def w199 : Nat := 0xaaaa0a0aaaaa0a0a

def w200 : Nat := 0xaaaaa0a0aaaaa0a0

def w201 : Nat := 0xaaaaa0a0aaaaa0aa

def w202 : Nat := 0xaaaaa0a0aaaaaaaa

def w203 : Nat := 0xaaaaa2a2aaaaa2a2

def w204 : Nat := 0xaaaaaaaa00000000

def w205 : Nat := 0xaaaaaaaa0000aaaa

def w206 : Nat := 0xaaaaaaaa0a0a0a0a

def w207 : Nat := 0xaaaaaaaa22222222

def w208 : Nat := 0xaaaaaaaa88888888

def w209 : Nat := 0xaaaaaaaaa0a0a0a0

def w210 : Nat := 0xaaaaaaaaaa00aa00

def w211 : Nat := 0xaaaaaaaaaaaa0000

def w212 : Nat := 0xaaaaaaaaaaaaaaaa

def w213 : Nat := 0xaaaaaaaaff00ff00

def w214 : Nat := 0xaaaaaeae00000c0c

def w215 : Nat := 0xaaaafafaaa00faf0

def w216 : Nat := 0xaaaaffff00000000

def w217 : Nat := 0xaaaaffffaa00ff00

def w218 : Nat := 0xaaaaffffaaaaaaaa

def w219 : Nat := 0xaaffaaff00000000

def w220 : Nat := 0xafafafafaf00af00

def w221 : Nat := 0xb0b0b0b0b030b030

def w222 : Nat := 0xb0b0b0b0b0b0b0b0

def w223 : Nat := 0xb0b0f0f0b030f0f0

def w224 : Nat := 0xbbbbbbbb00000000

def w225 : Nat := 0xc0c0c0c0c0c0c0c0

def w226 : Nat := 0xc0c0c0c0cccccccc

def w227 : Nat := 0xc0c0c4c4c0c0c4c4

def w228 : Nat := 0xc0c0c4c4c0ccc4cc

def w229 : Nat := 0xc0c0c8c8c0c0c8c8

def w230 : Nat := 0xc0c0eaeac0c0eaea

def w231 : Nat := 0xc4c44444c4cc44cc

def w232 : Nat := 0xc4c4c4c4c4c4c4c4

def w233 : Nat := 0xc4c4c4c4c4ccc4cc

def w234 : Nat := 0xc4c4c4c4ccccc4c4

def w235 : Nat := 0xc4c4c4c4cccccccc

def w236 : Nat := 0xc4ccc4c4c4ccc4c4

def w237 : Nat := 0xc8c8c8c8c8c8c8c8

def w238 : Nat := 0xcc00cc00cc00cc00

def w239 : Nat := 0xcc00cc00ff00ff00

def w240 : Nat := 0xcccc0000cccc0000

def w241 : Nat := 0xcccc0000cccccccc

def w242 : Nat := 0xcccc0c0ccccc0ccc

def w243 : Nat := 0xcccc4444cccc4444

def w244 : Nat := 0xcccc4444cccc44cc

def w245 : Nat := 0xcccc4444cccccccc

def w246 : Nat := 0xccccc0c0ccccc0c0

def w247 : Nat := 0xccccc0c0cccccccc

def w248 : Nat := 0xccccc0c0ffccffc0

def w249 : Nat := 0xccccc4c4ccccc4c0

def w250 : Nat := 0xccccc4c4ccccc4c4

def w251 : Nat := 0xccccc4c4ccccc4cc

def w252 : Nat := 0xcccccccc00000000

def w253 : Nat := 0xcccccccccccccccc

def w254 : Nat := 0xcccccececccccece

def w255 : Nat := 0xcece0a0acece0a0a

def w256 : Nat := 0xdcdcdcdcdcdcdcdc

def w257 : Nat := 0xe0e0e0e0e0e0e0e0

def w258 : Nat := 0xecececececececec

def w259 : Nat := 0xee00ee00ee00ee00

def w260 : Nat := 0xeecceecceecceecc

def w261 : Nat := 0xeeeeeaeaccccc0c0

def w262 : Nat := 0xeeeeeeee00000000

def w263 : Nat := 0xeeeeeeeecccccccc

def w264 : Nat := 0xeeeeeeeeeeeeeeee

def w265 : Nat := 0xf000f000f000f000

def w266 : Nat := 0xf000f000ff00ff00

def w267 : Nat := 0xf0f00000f0f00000

def w268 : Nat := 0xf0f00000f0f05050

def w269 : Nat := 0xf0f00000f0f0a0a0

def w270 : Nat := 0xf0f00000fafaaaaa

def w271 : Nat := 0xf0f00a0af0f00a0a

def w272 : Nat := 0xf0f00f0ff0000f00

def w273 : Nat := 0xf0f00f0ff0f00f00

def w274 : Nat := 0xf0f04040f0f040c0

def w275 : Nat := 0xf0f04040ffff4444

def w276 : Nat := 0xf0f05050f0f05050

def w277 : Nat := 0xf0f05050f0f050f0

def w278 : Nat := 0xf0f05050f0f0f0f0

def w279 : Nat := 0xf0f05050f0f0fafa

def w280 : Nat := 0xf0f05050fcfc5454

def w281 : Nat := 0xf0f05a5af0f05a5a

def w282 : Nat := 0xf0f08080ffff8888

def w283 : Nat := 0xf0f0a0a0ffffaaaa

def w284 : Nat := 0xf0f0c0c0f0f0c0c0

def w285 : Nat := 0xf0f0f0f000000000

def w286 : Nat := 0xf0f0f0f00000f0f0

def w287 : Nat := 0xf0f0f0f0c0c0c0c0

def w288 : Nat := 0xf0f0f0f0f000f000

def w289 : Nat := 0xf0f0f0f0f0f0f0f0

def w290 : Nat := 0xf0f0f0f0f0f0fafa

def w291 : Nat := 0xf0f0f0f0fafafafa

def w292 : Nat := 0xf0f0f0f0fcfcfcfc

def w293 : Nat := 0xf0f0f0f0fffff0f0

def w294 : Nat := 0xf0f0f0faf0f0f0fa

def w295 : Nat := 0xf0f0f5f5f000f500

def w296 : Nat := 0xf0f0f8f8f0f0f8f8

def w297 : Nat := 0xf0f0fafa00000000

def w298 : Nat := 0xf0f0fafa0000aaaa

def w299 : Nat := 0xf0f0fafaf000fa00

def w300 : Nat := 0xf0f0fafaf000faaa

def w301 : Nat := 0xf0f0fafaf0f0f0f0

def w302 : Nat := 0xf0f0fafaf0f0faf0

def w303 : Nat := 0xf0f0fafaf0f0fafa

def w304 : Nat := 0xf0f0fafaf0fafafa

def w305 : Nat := 0xf0f0fafafafafafa

def w306 : Nat := 0xf0f0fffaf0f0fffa

def w307 : Nat := 0xf0f0ffff00000000

def w308 : Nat := 0xf0f0ffffa0a0aaaa

def w309 : Nat := 0xf0f0fffff000ff00

def w310 : Nat := 0xf0f0fffff0f0f0f0

def w311 : Nat := 0xf0f0fffff0f0fafa

def w312 : Nat := 0xf0f0fffff0f0fff0

def w313 : Nat := 0xf0fff0f0f0fff0f0

def w314 : Nat := 0xf2f2f2f2f2f2f2f2

def w315 : Nat := 0xf2f2fafaf2f2fafa

def w316 : Nat := 0xf4f4f4f400000000

def w317 : Nat := 0xf4f4f4f4f4f4f4f4

def w318 : Nat := 0xf4f4f4f4f4fcf4fc

def w319 : Nat := 0xf4f4f4f4fcfcfcfc

def w320 : Nat := 0xf5f50000f5f50000

def w321 : Nat := 0xf5f50000f5ff0000

def w322 : Nat := 0xf5f55555f5005500

def w323 : Nat := 0xf5f55555f5f05500

def w324 : Nat := 0xf5f5f0f0f5f5f0f0

def w325 : Nat := 0xf5f5f0f0f5fff0f0

def w326 : Nat := 0xf5f5f5f500000000

def w327 : Nat := 0xf5f5f5f50a0a0a0a

def w328 : Nat := 0xf5f5f5f5f0f0f0f0

def w329 : Nat := 0xf5f5f5f5f500f500

def w330 : Nat := 0xf5f5f5f5f5f0f5f0

def w331 : Nat := 0xf5f5ffff00000a0a

def w332 : Nat := 0xf7f7f7f700000000

def w333 : Nat := 0xf8f8f8f8f8f8f8f8

def w334 : Nat := 0xfaf0fafafaf0fafa

def w335 : Nat := 0xfafaaaaafaf0aa00

def w336 : Nat := 0xfafaf0f0fafaf0f0

def w337 : Nat := 0xfafaf0f0fafaf0fa

def w338 : Nat := 0xfafaf0f0fafafafa

def w339 : Nat := 0xfafafafa00000000

def w340 : Nat := 0xfafafafa0000fafa

def w341 : Nat := 0xfafafafa32323232

def w342 : Nat := 0xfafafafaf0f0f0f0

def w343 : Nat := 0xfafafafaf0f0fafa

def w344 : Nat := 0xfafafafaf2f2f2f2

def w345 : Nat := 0xfafafafafa00fa00

def w346 : Nat := 0xfafafafafaf0faf0

def w347 : Nat := 0xfafafafafafaf0f0

def w348 : Nat := 0xfafafafafafafafa

def w349 : Nat := 0xfcccfcccfcccfccc

def w350 : Nat := 0xfcfcf0f0fcfcf0f0

def w351 : Nat := 0xfcfcf0f0fcfcfcfc

def w352 : Nat := 0xfcfcf4f4fcfcf4f4

def w353 : Nat := 0xfcfcfcfccccccccc

def w354 : Nat := 0xfcfcfcfcfcfcfcfc

def w355 : Nat := 0xff000000ff00ff00

def w356 : Nat := 0xff00ff0000000000

def w357 : Nat := 0xff00ff00ff00ff00

def w358 : Nat := 0xff00ff0fff00ff00

def w359 : Nat := 0xff00ffaaff00ff00

def w360 : Nat := 0xff00ffaaff00ffaa

def w361 : Nat := 0xff00ffffff00ff00

def w362 : Nat := 0xff0fff0fff00ff00

def w363 : Nat := 0xff33ff33ff00ff00

def w364 : Nat := 0xff33ff3bff00ff00

def w365 : Nat := 0xff50ff50ff50ff50

def w366 : Nat := 0xff55ff55ff00ff00

def w367 : Nat := 0xffaaffaaff00ff00

def w368 : Nat := 0xffaaffaaffaaffaa

def w369 : Nat := 0xffaaffffff00ff00

def w370 : Nat := 0xffc0ffc0ffc0ffc0

def w371 : Nat := 0xffccff00ffccff00

def w372 : Nat := 0xffccffc4ffccffc4

def w373 : Nat := 0xffccffccff00ff00

def w374 : Nat := 0xffccffccffccffcc

def w375 : Nat := 0xfff0fff0ff00ff00

def w376 : Nat := 0xfff0fff0fff0fff0

def w377 : Nat := 0xfff0fffaff00ff00

def w378 : Nat := 0xfff5fff5ff00ff00

def w379 : Nat := 0xffff0000ff000000

def w380 : Nat := 0xffff0000ffff0000

def w381 : Nat := 0xffff0000ffffaaaa

def w382 : Nat := 0xffff0000ffffcccc

def w383 : Nat := 0xffff0000fffff0f0

def w384 : Nat := 0xffff0000fffffafa

def w385 : Nat := 0xffff00f0ffff00f0

def w386 : Nat := 0xffff050500000000

def w387 : Nat := 0xffff0a0a00000a0a

def w388 : Nat := 0xffff0a0affff0000

def w389 : Nat := 0xffff0a0affff0202

def w390 : Nat := 0xffff0a0affff0a00

def w391 : Nat := 0xffff0a0affff0a0a

def w392 : Nat := 0xffff0f0fff000f00

def w393 : Nat := 0xffff0f0fffff0000

def w394 : Nat := 0xffff0f0fffff0f00

def w395 : Nat := 0xffff4040ffff40c0

def w396 : Nat := 0xffff4444ffff4444

def w397 : Nat := 0xffff5050ffff5050

def w398 : Nat := 0xffff5050ffff50f0

def w399 : Nat := 0xffff555500000000

def w400 : Nat := 0xffff5555f0f05050

def w401 : Nat := 0xffff5555ff005500

def w402 : Nat := 0xffff5555ffff0000

def w403 : Nat := 0xffff5555ffff5500

def w404 : Nat := 0xffff777700000000

def w405 : Nat := 0xffff8888ffff8888

def w406 : Nat := 0xffffa0a0ffffa0a0

def w407 : Nat := 0xffffaaaa0f0f0a0a

def w408 : Nat := 0xffffaaaaff00aa00

def w409 : Nat := 0xffffaaaaff00aaaa

def w410 : Nat := 0xffffaaaaffff0000

def w411 : Nat := 0xffffaaaaffffaa00

def w412 : Nat := 0xffffaaaaffffaaaa

def w413 : Nat := 0xffffaaaafffffafa

def w414 : Nat := 0xffffc0c0ffffc0c0

def w415 : Nat := 0xfffff0f000000000

def w416 : Nat := 0xfffff0f0f0f0f0f0

def w417 : Nat := 0xfffff0f0ff00f000

def w418 : Nat := 0xfffff0f0fff0f0f0

def w419 : Nat := 0xfffff0f0ffff0000

def w420 : Nat := 0xfffff0f0fffff000

def w421 : Nat := 0xfffff0f0fffff0f0

def w422 : Nat := 0xfffff0f0fffffafa

def w423 : Nat := 0xfffff0f0fffffcfc

def w424 : Nat := 0xfffff3f300000000

def w425 : Nat := 0xfffff4f444444444

def w426 : Nat := 0xfffff4f4fffff4f4

def w427 : Nat := 0xfffff5f500000000

def w428 : Nat := 0xfffff5f5f0f0f0f0

def w429 : Nat := 0xfffff5f5ff00f500

def w430 : Nat := 0xfffff5f5fff0f5f0

def w431 : Nat := 0xfffff5f5fffff0f0

def w432 : Nat := 0xfffff5f5fffff5f0

def w433 : Nat := 0xfffffafafff0faf0

def w434 : Nat := 0xfffffafafffff0f0

def w435 : Nat := 0xfffffafafffffaf0

def w436 : Nat := 0xfffffafafffffafa

def w437 : Nat := 0xffffff00ff00ff00

def w438 : Nat := 0xffffff00ffffff00

def w439 : Nat := 0xffffff05ff00ff00

def w440 : Nat := 0xffffff55ff00ff00

def w441 : Nat := 0xfffffff0fffffff0

def w442 : Nat := 0xfffffff5ff00ff00

def w443 : Nat := 0xffffffff00000000

def w444 : Nat := 0xffffffff00000a0a

def w445 : Nat := 0xffffffff0000aaaa

def w446 : Nat := 0xffffffff0000fafa

def w447 : Nat := 0xffffffff0a0a0a0a

def w448 : Nat := 0xffffffff0a0aaaaa

def w449 : Nat := 0xffffffff50505050

def w450 : Nat := 0xffffffff55005500

def w451 : Nat := 0xffffffffaaaaaaaa

def w452 : Nat := 0xffffffffccccc4c4

def w453 : Nat := 0xffffffffcccccccc

def w454 : Nat := 0xfffffffff0f0f0f0

def w455 : Nat := 0xffffffffff00ff00

def w456 : Nat := 0xffffffffffff0000

def w457 : Nat := 0xffffffffffff5050

def w458 : Nat := 0xfffffffffffff0f0

def n14_T : Nat := 0xacacacacacacacac
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,0x80]
def n14_QM : List Nat := [1,2,16,64]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d2_0 : List (List Nat) := [[w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)

def n15_T : Nat := 0xaafcaafcaafcaafc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n17_T : Nat := 0x8e8e8e8e8e8e8e8e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x80]
def n17_QM : List Nat := [1,16,32,64]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x88e088e088e088e0
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [32,64,0x80,0x800,0x8000]
def n18_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d2_0 : List (List Nat) := [[w90,w195,w253]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 1) rfl rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 1 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w128,w212,w253,w357],[w90,w191,w212,w253],[w195,w253,w289,w357],[w86,w90,w212,w253]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 1) (nx := n18_x2) (hintWords 8 21 [35]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 4 = n18_d3.length := by decide +kernel
def n18_d4_0 : List (List Nat) := [[w168,w212,w253,w289,w357],[w191,w212,w253,w289,w357],[w86,w212,w253,w289,w357],[w90,w212,w253,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 4) (nx := n18_x3) (hintWords 16 16 [0xa864006924701]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 4 = n18_d4.length := by decide +kernel
def n18_d5_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 4) (nx := n18_x4) (hintWords 16 16 [0x2020151410101213,0x600002928]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)

def n20_T : Nat := 0x88f088f088f088f0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n14_B n14_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n20_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x88fe88fe88fe88fe
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
def n21_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,16,32,64,0x80,0x800,0x8000]
def n21_QM : List Nat := [1,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n23_T : Nat := 0x8888fef08888fef0
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n23_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n23_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n23_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n23_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s4 : SliceProp true n23_R n23_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n23_B n21_B n21_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
  · exact n23_s4
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(2,[(0,0,1)]),(0,[]),(1,[]),(2,[]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(2,2,3)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[4,5,6,7,9,10,11,12,13,14,15,19,23,27,31],[0,1,2,3,8,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n23_QM : List Nat := [1,2,4,8,0x100,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 11 11 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d6_0 : List (List Nat) := [[w212,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3736303135353432,0x1494840414545,0xa100155555551]) n23_cfg (LevelN_nil true n23_T 5) rfl rfl (by decide +kernel)
def n23_d6 : List (List Nat) := n23_d6_0
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := n23_l6_0
def n23_x6 := toC16 n23_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len6 : 1 = n23_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 7 :=
  lowSearch n23_B n23_l6 (by decide +kernel)

def n25_T : Nat := 0x88a088a088a088a0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [32,0x80,0x800,0x8000]
def n25_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n28_T : Nat := 0x8080aa008080aa00
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,19,23),(3,1,9),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n28_B n20_B n20_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[9,11,13,15,23,31],[0,1,2,3,4,5,6,7,8,10,12,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [0x200,0x800,0x2000,0x8000,0x800000,0x80000000]
def n28_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 67108863 6 26 67108864 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w212,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0x1818181818181818
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,16]
def n29_QM : List Nat := [1,2,4,32,64,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 63 2 6 64 65 0xfff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d2_0 : List (List Nat) := [[w168,w264,w289],[w212,w253,w314],[w212,w222,w253],[w212,w258,w289],[w126,w253,w289],[w190,w253,w289],[w129,w212,w289],[w93,w151,w253]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 8 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w168,w212,w253,w289],[w212,w253,w264,w289],[w121,w212,w253,w289],[w178,w212,w253,w289],[w212,w253,w289,w348],[w93,w212,w253,w289],[w127,w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 8) (nx := n29_x2) (hintWords 16 16 [0xf76dc3a100]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 7 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 7) (nx := n29_x3) (hintWords 16 16 [0x6cbad5439210]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0x2e2e2e2e2e2e2e2e
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,32]
def n30_QM : List Nat := [1,16,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 15 4 4 16 0x1111 0xffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d2_0 : List (List Nat) := [[w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 1) rfl rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 1 = n30_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 3 :=
  lowSearch n30_B n30_l2 (by decide +kernel)

def n31_T : Nat := 0x3ca03ca03ca03ca
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n31_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n31_B n14_B n14_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,64,0x80,0x100,0x200]
def n31_QM : List Nat := [1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d5_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x333020333010303,0x218127621541]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)

def n32_T : Nat := 0x7e7e7e7e7e7e7e7e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,16,32,64]
def n32_QM : List Nat := [1,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 3 6 2 4 0x555 0xfff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w168,w264,w289],[w212,w253,w314],[w173,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 3 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w168,w212,w253,w289],[w212,w253,w264,w289],[w93,w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 3) (nx := n32_x2) (hintWords 16 16 [0xb400]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 3 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w212,w253,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 3) (nx := n32_x3) (hintWords 32 12 [0x8a1497088359420]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n34_T : Nat := 0x2afc2afc2afc2afc
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n34_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n34_B n14_B n14_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,5,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000]
def n34_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 8 8 127 9 7 128 0x102040810204081 0x7fffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d5_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1851640000402201,0x7595]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)

def n35_T : Nat := 0xaaacaaacaaacaaac
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n14_B n14_L (by decide +kernel)
def n35_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def n35_QM : List Nat := [1,2,16,64,0x100,0x400,0x1000,0x4000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n37_T : Nat := 0x280028002800280
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n29_B n29_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x80,0x200]
def n37_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 13 13 16383 2 14 16384 0x4001 0xfffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d5_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n39_T : Nat := 0x2ce02ce02ce02ce
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n39_B n14_B n14_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,64,0x80,0x200]
def n39_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0xac80ac80ac80ac8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n40_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n30_B n30_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,64,0x80,0x200,0x800]
def n40_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w87,w212,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 1) (nx := n40_x3) (hintWords 4 32 [0x9c]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0xa8c8a8c8a8c8a8c8
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n41_B n14_B n14_L (by decide +kernel)
def n41_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,64,0x80,0x800,0x2000,0x8000]
def n41_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n44_T : Nat := 0x8888aaa08888aaa0
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n44_B n15_B n15_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[5,7,9,11,13,15,19,23,27,31],[0,1,2,3,4,6,8,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [32,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n44_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 1 1 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w212,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n46_T : Nat := 0x8180818081808180
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xff00,5,[0,1,2],true) :=
  mkSlice (w := 8) n46_B n32_B n32_L (by decide +kernel)
def n46_Z : List SliceD := [(0xff00,5,[0,1,2],true)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[7,8,15],[0,1,2,3,4,5,6,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [0x80,0x100,0x8000]
def n46_QM : List Nat := [1,2,4,8,16,32,64,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d5_0 : List (List Nat) := [[w212,w253,w289,w357]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n50_T : Nat := 0xa8a8a8c8a8a8a8c8
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n50_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n50_B n41_B n41_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n50_s0
  · exact n50_s1
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[3,6,7,11,13,15,19,21,23,27,29,31],[0,1,2,4,5,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,64,0x80,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n50_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 2 2 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w212,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0x1f0]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n92_T : Nat := 0xa0a00404aa88ae80
def n92_R : List Nat := [0,1,2,3,4,5]
def n92_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_B : baseOK n92_T n92_R n92_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s0 : SliceProp true n92_R n92_T (0xaaaaaaaaaaaaaaaa,7,[2,4,3,1,5],false) :=
  mkSlice (w := 1) n92_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s1 : SliceProp true n92_R n92_T (0x3333333333333333,5,[0,2,4,3,5],false) :=
  mkSlice (w := 0) n92_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s2 : SliceProp true n92_R n92_T (0xf0f0f0f0f0f0f0f0,5,[0,4,1,3,5],false) :=
  mkSlice (w := 4) n92_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s3 : SliceProp true n92_R n92_T (0xffff0000ffff0000,5,[0,2,1,3,5],false) :=
  mkSlice (w := 16) n92_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s4 : SliceProp true n92_R n92_T (0xffffffff,6,[0,3,1,2,4],false) :=
  mkSlice (w := 0) n92_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s5 : SliceProp true n92_R n92_T (0xff00ff00000000,6,[0,2,4,1],false) :=
  mkSlice (w := 32) n92_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s6 : SliceProp true n92_R n92_T (0x2222222222222222,4,[2,4,3,5],false) :=
  mkSlice (w := 1) n92_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s7 : SliceProp true n92_R n92_T (0x8888888888888888,5,[2,4,3,5],false) :=
  mkSlice (w := 3) n92_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s8 : SliceProp true n92_R n92_T (0xa0a0a0a0a0a0a0a0,4,[4,1,3,5],false) :=
  mkSlice (w := 5) n92_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s9 : SliceProp true n92_R n92_T (0xaa00aa00aa00aa,6,[2,4,1,5],false) :=
  mkSlice (w := 1) n92_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s10 : SliceProp true n92_R n92_T (0xaaaa0000aaaa0000,4,[2,1,3,5],false) :=
  mkSlice (w := 17) n92_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s11 : SliceProp true n92_R n92_T (0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false) :=
  mkSlice (w := 2) n92_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s12 : SliceProp true n92_R n92_T (0x3030303030303030,4,[0,4,3,5],false) :=
  mkSlice (w := 4) n92_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s13 : SliceProp true n92_R n92_T (0xcc00cc00cc00cc00,6,[5,2,4,0],true) :=
  mkSlice (w := 10) n92_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s14 : SliceProp true n92_R n92_T (0xcccc0000cccc,6,[3,0,2,5],false) :=
  mkSlice (w := 2) n92_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s15 : SliceProp true n92_R n92_T (0x3333000033330000,4,[0,2,3,5],false) :=
  mkSlice (w := 16) n92_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s16 : SliceProp true n92_R n92_T (0xcccccccc,4,[0,3,2,4],false) :=
  mkSlice (w := 2) n92_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s17 : SliceProp true n92_R n92_T (0xcc00cc00000000,5,[0,2,4],true) :=
  mkSlice (w := 34) n92_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s18 : SliceProp true n92_R n92_T (0xf000f000f000f,6,[1,0,4,5],false) :=
  mkSlice (w := 0) n92_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s19 : SliceProp true n92_R n92_T (0xf000f000f000f0,4,[0,4,1,5],false) :=
  mkSlice (w := 4) n92_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s20 : SliceProp true n92_R n92_T (0xf000f000f000f00,4,[1,0,4,5],false) :=
  mkSlice (w := 8) n92_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s21 : SliceProp true n92_R n92_T (0xf0f00000f0f,5,[1,3,0,5],false) :=
  mkSlice (w := 0) n92_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s22 : SliceProp true n92_R n92_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n92_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s23 : SliceProp true n92_R n92_T (0xff000000ff,6,[1,0,2,5],false) :=
  mkSlice (w := 0) n92_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s24 : SliceProp true n92_R n92_T (0xff000000ff00,4,[1,0,2,5],false) :=
  mkSlice (w := 8) n92_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s25 : SliceProp true n92_R n92_T (0xff000000ff0000,4,[0,2,1,5],false) :=
  mkSlice (w := 16) n92_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s26 : SliceProp true n92_R n92_T (0xff00ff0000000000,6,[0,2,4,1],false) :=
  mkSlice (w := 40) n92_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s27 : SliceProp true n92_R n92_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n92_B n41_B n41_L (by decide +kernel)
def n92_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[2,4,3,1,5],false),(0x3333333333333333,5,[0,2,4,3,5],false),(0xf0f0f0f0f0f0f0f0,5,[0,4,1,3,5],false),(0xffff0000ffff0000,5,[0,2,1,3,5],false),(0xffffffff,6,[0,3,1,2,4],false),(0xff00ff00000000,6,[0,2,4,1],false),(0x2222222222222222,4,[2,4,3,5],false),(0x8888888888888888,5,[2,4,3,5],false),(0xa0a0a0a0a0a0a0a0,4,[4,1,3,5],false),(0xaa00aa00aa00aa,6,[2,4,1,5],false),(0xaaaa0000aaaa0000,4,[2,1,3,5],false),(0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false),(0x3030303030303030,4,[0,4,3,5],false),(0xcc00cc00cc00cc00,6,[5,2,4,0],true),(0xcccc0000cccc,6,[3,0,2,5],false),(0x3333000033330000,4,[0,2,3,5],false),(0xcccccccc,4,[0,3,2,4],false),(0xcc00cc00000000,5,[0,2,4],true),(0xf000f000f000f,6,[1,0,4,5],false),(0xf000f000f000f0,4,[0,4,1,5],false),(0xf000f000f000f00,4,[1,0,4,5],false),(0xf0f00000f0f,5,[1,3,0,5],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xff000000ff,6,[1,0,2,5],false),(0xff000000ff00,4,[1,0,2,5],false),(0xff000000ff0000,4,[0,2,1,5],false),(0xff00ff0000000000,6,[0,2,4,1],false),(0xffff,5,[0,3,1,2],false)]
theorem n92_Z_ok : ∀ s ∈ n92_Z, SliceProp true n92_R n92_T s := by
  simp only [n92_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n92_s0
  · exact n92_s1
  · exact n92_s2
  · exact n92_s3
  · exact n92_s4
  · exact n92_s5
  · exact n92_s6
  · exact n92_s7
  · exact n92_s8
  · exact n92_s9
  · exact n92_s10
  · exact n92_s11
  · exact n92_s12
  · exact n92_s13
  · exact n92_s14
  · exact n92_s15
  · exact n92_s16
  · exact n92_s17
  · exact n92_s18
  · exact n92_s19
  · exact n92_s20
  · exact n92_s21
  · exact n92_s22
  · exact n92_s23
  · exact n92_s24
  · exact n92_s25
  · exact n92_s26
  · exact n92_s27
def n92_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(1,[]),(6,[]),(8,[]),(2,[]),(19,[]),(20,[]),(10,[]),(3,[]),(0,[]),(12,[]),(15,[]),(0,[(1,2,4)]),(0,[(2,2,4)]),(24,[]),(21,[]),(7,[]),(18,[]),(23,[]),(5,[]),(11,[]),(26,[]),(14,[]),(17,[]),(18,[(0,0,1)]),(23,[(0,0,1)]),(5,[(0,0,3)]),(25,[]),(4,[]),(5,[(2,0,2)]),(27,[]),(18,[(2,1,2)]),(4,[(1,3,4)]),(14,[(1,0,3)]),(0,[(2,3,4)]),(18,[(0,1,3),(2,0,4)]),(23,[(0,1,3),(2,0,4)]),(5,[(3,0,3)]),(22,[]),(18,[(0,1,3)]),(23,[(0,1,3)]),(11,[(0,1,3)]),(14,[(0,1,3)]),(11,[(0,1,3),(1,0,3)]),(14,[(0,1,3),(1,0,3)]),(5,[(1,1,2)]),(21,[(1,1,3)]),(11,[(1,0,3)]),(18,[(2,1,3)]),(5,[(0,0,1)]),(18,[(3,2,3)]),(11,[(2,0,3)]),(13,[(1,1,3)]),(14,[(1,1,2)]),(17,[(1,0,1)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(21,[(2,1,3)]),(9,[(0,0,2)]),(26,[(0,0,3)]),(0,[(1,3,4)]),(14,[(2,0,3)]),(9,[(0,1,2)]),(5,[(2,0,2),(2,3,4)]),(11,[(2,1,2)]),(17,[(2,0,2)]),(13,[(3,2,3)]),(23,[(3,0,1)]),(23,[(2,0,1)]),(13,[]),(0,[(3,3,4)]),(11,[(3,1,3)]),(14,[(3,1,3)]),(18,[(2,0,2),(0,0,1)]),(9,[(3,1,2)]),(9,[]),(13,[(0,0,3)]),(26,[(1,1,3)]),(5,[(1,1,3)]),(18,[(0,0,1),(2,0,2)]),(26,[(1,1,3),(3,2,4)]),(5,[(1,1,3),(3,2,4)]),(26,[(1,1,2),(2,3,4)]),(5,[(1,1,2),(2,3,4)]),(26,[(3,2,3)]),(5,[(3,2,3)]),(14,[(2,1,3)]),(17,[(0,0,2)]),(26,[(1,1,2)]),(17,[(0,0,1)]),(11,[(2,1,3)]),(5,[(3,0,3),(1,1,4)]),(18,[(2,0,1)]),(14,[(2,1,2)]),(11,[(1,1,2)]),(0,[(2,0,4)]),(13,[(3,1,3)]),(17,[(2,0,1)]),(26,[(3,0,3)]),(11,[(1,0,3),(0,1,3)]),(14,[(1,0,3),(0,1,3)]),(21,[(2,0,2)]),(9,[(1,0,1),(0,2,4)]),(9,[(1,0,1)]),(5,[(3,0,3),(0,0,1)]),(0,[(0,1,4)]),(11,[(0,1,2)]),(5,[(0,0,2)]),(23,[(2,1,3)]),(11,[(2,1,3),(1,0,3)]),(5,[(2,0,1)]),(5,[(0,0,1),(1,0,1)]),(11,[(1,2,3)]),(18,[(1,2,3)]),(0,[(2,0,3)]),(18,[(1,1,2)]),(10,[(1,1,2)]),(26,[(1,0,1)]),(5,[(0,2,3)]),(5,[(1,0,1)]),(23,[(1,1,2)]),(5,[(1,0,2)]),(5,[(0,1,3)]),(18,[(0,0,3)]),(23,[(0,0,3)]),(18,[(2,0,3)]),(23,[(2,0,3)]),(5,[(3,1,2),(2,0,4)]),(0,[(0,0,1)]),(4,[(2,3,4)]),(5,[(2,1,2)]),(5,[(0,1,2)]),(0,[(2,1,4)]),(5,[(2,0,2),(1,1,4)]),(26,[(1,0,2),(2,3,4)]),(5,[(1,0,2),(2,3,4)]),(9,[(2,2,3)]),(11,[(1,0,3),(3,2,4)]),(0,[(1,2,4),(2,3,5)]),(5,[(2,0,1),(1,2,4)]),(0,[(0,0,4)]),(18,[(0,2,3),(2,0,4)]),(0,[(0,1,4),(1,2,5)]),(9,[(3,0,3)]),(26,[(2,0,1)]),(9,[(3,1,3)]),(14,[(1,1,3)]),(26,[(2,0,2)]),(5,[(2,0,2),(3,2,3)]),(5,[(1,0,3)]),(5,[(2,0,1),(2,3,4)]),(26,[(2,0,1),(2,3,4)]),(18,[(2,1,2),(2,0,4)]),(3,[(1,2,3)]),(23,[(2,1,2),(2,0,4)]),(5,[(2,1,2),(2,0,4)]),(16,[(1,2,3)]),(23,[(3,1,3)]),(9,[(3,0,1)]),(5,[(3,0,1)]),(23,[(2,1,2)]),(26,[(2,0,1),(1,2,4)]),(26,[(2,0,2),(1,1,4)]),(6,[(0,0,1)]),(5,[(2,0,2),(2,1,4)]),(14,[(1,0,1)]),(0,[(2,1,2)]),(18,[(0,1,3),(1,2,4)]),(18,[(2,0,2)]),(23,[(1,1,3)]),(18,[(3,1,3)]),(22,[(2,2,3)]),(11,[(2,2,3)]),(26,[(3,2,3),(2,0,2)]),(26,[(3,1,3)]),(5,[(3,1,3)]),(23,[(2,0,2)]),(0,[(3,2,3)]),(20,[(2,0,2)]),(26,[(2,0,2),(3,2,3)]),(22,[(0,2,3)]),(18,[(2,0,3),(2,0,2)]),(0,[(2,0,2)]),(4,[(3,3,4)]),(0,[(0,0,4),(1,2,5)]),(0,[(2,0,4),(2,1,5)]),(5,[(2,0,1),(2,2,4)]),(9,[(0,0,3)]),(17,[(2,0,2),(1,1,3)]),(0,[(3,2,4)]),(5,[(3,0,2),(2,3,4)]),(23,[(1,2,3)]),(18,[(3,1,2),(2,0,4)]),(5,[(3,0,1),(1,2,4)]),(5,[(3,0,2),(1,1,4)]),(5,[(3,0,2),(2,1,4)]),(5,[(3,0,2)]),(0,[(1,2,3)]),(26,[(3,1,2)]),(13,[(1,1,2)]),(26,[(1,0,3)]),(9,[(1,2,3)]),(0,[(1,2,4),(1,3,4)]),(0,[(1,3,4),(1,2,4)]),(0,[(2,3,4),(1,2,4)]),(0,[(1,2,4),(2,3,4)]),(0,[(2,2,4),(2,3,4)]),(0,[(2,3,4),(2,2,4)]),(23,[(1,0,3)]),(17,[(1,0,2)]),(11,[(0,1,3),(2,2,4)]),(18,[(0,1,2)]),(11,[(0,1,3),(1,2,4)]),(18,[(0,0,2)]),(27,[(0,2,3)]),(9,[(1,0,1),(0,3,4)]),(18,[(1,1,3)]),(11,[(1,1,3)]),(5,[(0,1,2),(1,1,2)]),(5,[(1,1,2),(0,1,2)]),(5,[(3,1,2)]),(26,[(0,1,2)]),(26,[(1,1,2),(0,1,2)]),(17,[(1,1,2)]),(14,[(2,1,3),(1,0,3)]),(26,[(2,1,2)]),(17,[(3,1,2)]),(11,[(2,0,2)]),(11,[(3,2,3)]),(11,[(0,2,3)]),(5,[(1,2,3)]),(17,[(2,1,2)]),(14,[(3,2,3)]),(5,[(3,2,3),(2,1,2)]),(26,[(3,2,3),(0,0,2)]),(5,[(3,2,3),(0,0,2)]),(11,[(3,2,3),(1,0,4)]),(0,[(2,1,3)]),(11,[(3,0,2)]),(1,[(0,1,2)]),(11,[(2,0,3),(1,2,4)]),(18,[(2,2,3)]),(18,[(0,2,3)]),(5,[(2,1,2),(1,0,4)]),(26,[(3,0,2)]),(26,[(0,0,2)]),(5,[(0,0,2),(2,3,4)]),(26,[(0,0,1)]),(26,[(0,2,3)]),(26,[(0,1,3)]),(17,[(2,0,1),(1,2,3)]),(17,[(3,0,2),(2,1,3)]),(5,[(3,0,3),(3,0,1)]),(24,[(2,0,2)])]
def n92_t : Tabs := (n92_C.map (mkCut true n92_Z),[],[[],[3,2,3]],[7,9,10,11,13,15,19,23,25,27,29,31,34,42,53,55,61,63],[0,1,2,3,4,5,6,8,12,14,16,17,18,20,21,22,24,26,28,30,32,33,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,54,56,57,58,59,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_tp : TabsP true n92_R n92_T n92_t :=
  mkTabsP (cutsGood n92_Z_ok (by decide +kernel)) (by decide +kernel)
def n92_PM : List Nat := [0x80,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000,0x400000000,0x40000000000,0x20000000000000,0x80000000000000,0x2000000000000000,0x8000000000000000]
def n92_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000,0x100000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def n92_C16 := toC16 n92_t.cuts
def n92_K16 := toC16 (n92_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_cfg : DagCfg true n92_R n92_T n92_E n92_t 254 254 70368744177663 18 46 70368744177664 0x4000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n92_PM n92_QM n92_C16 n92_K16 := mkDagCfg n92_B n92_tp (by decide +kernel)
def n92_d3_0 : List (List Nat) := [[w175,w250,w421,w455],[w143,w175,w421,w455],[w175,w253,w435,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l3_0 : LevelN true n92_T 3 n92_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n92_cfg (LevelN_nil true n92_T 2) rfl rfl (by decide +kernel)
def n92_d3 : List (List Nat) := n92_d3_0
theorem n92_l3 : LevelN true n92_T 3 n92_d3 := n92_l3_0
def n92_x3 := toC16 n92_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len3 : 3 = n92_d3.length := by decide +kernel
def n92_d4_0 : List (List Nat) := [[w3,w176,w253,w421,w455],[w175,w253,w421,w436,w455],[w175,w250,w357,w421,w443],[w12,w175,w253,w421,w455],[w175,w210,w253,w421,w455],[w157,w175,w253,w421,w455],[w143,w175,w289,w380,w455],[w175,w253,w289,w411,w455],[w116,w212,w250,w421,w455],[w116,w143,w212,w421,w455],[w116,w212,w253,w435,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l4_0 : LevelN true n92_T 4 n92_d4_0 :=
  levelStep_fast (nl := 3) (nx := n92_x3) (hintWords 512 7 [0x3fa00ff803fdfcfe,0x200ff]) n92_cfg n92_l3 n92_len3 rfl (by decide +kernel)
def n92_d4 : List (List Nat) := n92_d4_0
theorem n92_l4 : LevelN true n92_T 4 n92_d4 := n92_l4_0
def n92_x4 := toC16 n92_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len4 : 11 = n92_d4.length := by decide +kernel
def n92_d5_0 : List (List Nat) := [[w212,w250,w289,w380,w443,w455],[w3,w178,w253,w303,w380,w455],[w3,w43,w178,w253,w421,w455],[w186,w212,w253,w380,w443,w455],[w71,w139,w212,w253,w289,w443],[w212,w228,w289,w380,w443,w455],[w55,w71,w212,w289,w443,w455],[w212,w253,w281,w380,w443,w455],[w212,w250,w289,w391,w443,w455],[w51,w212,w289,w380,w443,w455],[w212,w250,w276,w380,w443,w455],[w212,w250,w289,w378,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_0 : LevelN true n92_T 5 n92_d5_0 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 2 64 []) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_1 : List (List Nat) := [[w212,w250,w289,w380,w442,w443],[w212,w250,w289,w367,w380,w443],[w204,w212,w250,w289,w380,w455],[w3,w212,w250,w289,w380,w455],[w212,w250,w289,w364,w380,w443],[w212,w250,w288,w380,w443,w455],[w83,w212,w250,w289,w443,w455],[w212,w251,w289,w380,w443,w455],[w204,w212,w233,w289,w380,w455],[w204,w212,w253,w289,w390,w455],[w99,w212,w253,w350,w357,w443],[w43,w182,w253,w357,w414,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_1 : LevelN true n92_T 5 n92_d5_1 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 2 64 []) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_2 : List (List Nat) := [[w99,w212,w246,w253,w357,w443],[w43,w182,w246,w253,w357,w443],[w43,w136,w212,w253,w289,w443],[w18,w43,w212,w289,w443,w455],[w97,w212,w253,w380,w443,w455],[w212,w233,w289,w390,w443,w455],[w212,w233,w289,w321,w443,w455],[w212,w253,w277,w411,w443,w455],[w172,w212,w289,w394,w443,w455],[w212,w253,w312,w397,w443,w455],[w212,w217,w253,w289,w394,w443],[w203,w204,w253,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_2 : LevelN true n92_T 5 n92_d5_2 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 2 64 []) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_3 : List (List Nat) := [[w136,w204,w212,w253,w289,w380],[w18,w204,w212,w289,w380,w455],[w212,w253,w270,w421,w455],[w3,w96,w212,w253,w421,w455],[w114,w212,w253,w357,w421,w443],[w3,w176,w253,w357,w421,w443],[w3,w113,w212,w253,w421,w455],[w139,w212,w244,w289,w380,w443],[w1,w96,w212,w253,w421,w455],[w95,w212,w253,w421,w443,w455],[w212,w253,w322,w421,w443,w455],[w212,w231,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_3 : LevelN true n92_T 5 n92_d5_3 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 256 8 [0x9c9c11116d6d9c30,0x9c9c2e279cfefe]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_4 : List (List Nat) := [[w175,w253,w357,w421,w436,w443],[w12,w175,w253,w357,w421,w443],[w175,w212,w253,w421,w455],[w175,w210,w253,w289,w380,w455],[w157,w175,w253,w289,w380,w455],[w116,w212,w253,w421,w436,w455],[w116,w212,w250,w357,w421,w443],[w12,w116,w212,w253,w421,w455],[w116,w210,w212,w253,w421,w455],[w116,w157,w212,w253,w421,w455],[w23,w116,w212,w253,w421,w455],[w116,w143,w212,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_4 : LevelN true n92_T 5 n92_d5_4 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 512 7 [0x45389c80c0138ff,0x40e05017f9b4da11,0x40e050588410da6d,0x41939068036d38ff,0x4220e9c810453901,0x20f0481a70222e]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_5 : List (List Nat) := [[w116,w212,w253,w289,w411,w455],[w115,w212,w253,w421,w443,w455],[w212,w250,w267,w421,w443,w455],[w212,w253,w271,w421,w443,w455],[w176,w212,w253,w421,w443,w455],[w212,w253,w272,w421,w443,w455],[w143,w212,w267,w421,w443,w455],[w212,w253,w267,w435,w443,w455],[w118,w210,w212,w253,w421,w443],[w212,w253,w323,w421,w443,w455],[w212,w253,w273,w421,w443,w455],[w83,w200,w210,w253,w289,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_5 : LevelN true n92_T 5 n92_d5_5 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 512 7 [0x4220efe832721105,0x271b42f]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_6 : List (List Nat) := [[w212,w249,w289,w380,w443,w455],[w146,w212,w289,w380,w443,w455],[w143,w212,w289,w390,w443,w455],[w143,w212,w277,w380,w443,w455],[w143,w212,w289,w398,w443,w455],[w143,w187,w212,w380,w443,w455],[w143,w212,w289,w395,w443,w455],[w143,w212,w223,w380,w443,w455],[w143,w212,w274,w380,w443,w455],[w64,w143,w212,w289,w443,w455],[w159,w212,w253,w289,w443,w455],[w42,w212,w253,w325,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_6 : LevelN true n92_T 5 n92_d5_6 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 256 8 [0x2efafb]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5_7 : List (List Nat) := [[w83,w210,w212,w253,w325,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_7 : LevelN true n92_T 5 n92_d5_7 :=
  levelStep_fast (nl := 11) (nx := n92_x4) (hintWords 256 8 [0xc2]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5 : List (List Nat) := (((n92_d5_0 ++ n92_d5_1) ++ (n92_d5_2 ++ n92_d5_3)) ++ ((n92_d5_4 ++ n92_d5_5) ++ (n92_d5_6 ++ n92_d5_7)))
theorem n92_l5 : LevelN true n92_T 5 n92_d5 := (LevelN_append (LevelN_append (LevelN_append n92_l5_0 n92_l5_1) (LevelN_append n92_l5_2 n92_l5_3)) (LevelN_append (LevelN_append n92_l5_4 n92_l5_5) (LevelN_append n92_l5_6 n92_l5_7)))
def n92_x5 := toC16 n92_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len5 : 85 = n92_d5.length := by decide +kernel
def n92_d6_0 : List (List Nat) := [[w212,w253,w289,w303,w380,w443,w455],[w212,w250,w289,w357,w380,w443],[w12,w212,w253,w289,w380,w443,w455],[w43,w212,w253,w289,w421,w443,w455],[w68,w212,w253,w289,w380,w443,w455],[w182,w253,w289,w357,w380,w405,w443],[w212,w253,w282,w289,w357,w380,w443],[w168,w212,w232,w289,w380,w443,w455],[w32,w212,w243,w289,w380,w443,w455],[w212,w253,w289,w296,w380,w443,w455],[w10,w212,w253,w289,w380,w443,w455],[w32,w204,w212,w253,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_0 : LevelN true n92_T 6 n92_d6_0 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 256 8 [0x606fe0005fe,0xfe]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_1 : List (List Nat) := [[w54,w168,w212,w289,w357,w399,w443],[w43,w54,w168,w212,w289,w443,w455],[w144,w168,w212,w289,w367,w380,w443],[w144,w168,w204,w212,w289,w380,w455],[w54,w168,w204,w212,w289,w380,w455],[w17,w168,w212,w289,w380,w443,w455],[w8,w17,w168,w212,w289,w380,w443],[w54,w168,w198,w289,w357,w443],[w212,w253,w289,w396,w421,w443,w455],[w212,w253,w289,w380,w426,w443,w455],[w63,w212,w253,w289,w380,w443,w455],[w182,w253,w289,w357,w380,w396,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_1 : LevelN true n92_T 6 n92_d6_1 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 256 8 [0xc370037000c0c10,0x7560707490d2f0c,0x3fe060657570b07]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_2 : List (List Nat) := [[w212,w253,w275,w289,w357,w380,w443],[w142,w212,w246,w289,w380,w443,w455],[w212,w253,w289,w357,w380,w425,w443],[w43,w212,w253,w289,w406,w443,w455],[w3,w212,w253,w289,w336,w380,w455],[w83,w212,w253,w289,w406,w443,w455],[w31,w212,w253,w289,w380,w443,w455],[w83,w212,w253,w289,w336,w443,w455],[w3,w178,w253,w303,w357,w380,w443],[w178,w212,w253,w303,w380,w443,w455],[w3,w43,w178,w253,w357,w421,w443],[w3,w43,w178,w253,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_2 : LevelN true n92_T 6 n92_d6_2 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0xc0017895fc03,0x1b2000307bfdfe06,0x200ff]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_3 : List (List Nat) := [[w43,w178,w212,w253,w421,w443,w455],[w3,w178,w212,w253,w380,w421,w455],[w163,w212,w253,w289,w421,w443,w455],[w83,w178,w212,w253,w421,w443,w455],[w23,w178,w212,w253,w380,w443,w455],[w163,w210,w212,w253,w289,w380,w443],[w143,w178,w212,w289,w380,w443,w455],[w178,w212,w253,w346,w380,w443,w455],[w83,w197,w210,w212,w253,w289,w443],[w52,w212,w253,w289,w380,w443,w455],[w54,w212,w237,w289,w380,w443,w455],[w130,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_3 : LevelN true n92_T 6 n92_d6_3 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x181900184000c06,0x1bcd06b108020206,0x71ac420e]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_4 : List (List Nat) := [[w71,w212,w240,w253,w289,w443,w455],[w182,w225,w253,w357,w380,w412,w443],[w212,w225,w253,w283,w357,w380,w443],[w139,w212,w253,w289,w348,w380,w443],[w54,w71,w212,w253,w289,w443,w455],[w71,w212,w253,w289,w421,w443,w455],[w185,w253,w289,w348,w380,w443,w455],[w59,w106,w212,w253,w380,w443,w455],[w71,w182,w253,w289,w357,w380,w443],[w71,w212,w253,w289,w362,w380,w443],[w212,w227,w253,w289,w380,w443,w455],[w71,w108,w212,w253,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_4 : LevelN true n92_T 6 n92_d6_4 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x1800760f4081d02,0x10fe00]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_5 : List (List Nat) := [[w71,w212,w253,w289,w380,w439,w443],[w69,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w295,w380,w443,w455],[w71,w212,w253,w289,w379,w443,w455],[w71,w83,w212,w253,w289,w443,w455],[w83,w212,w253,w289,w380,w408,w443],[w28,w212,w289,w380,w408,w443,w455],[w28,w212,w289,w380,w443,w455],[w212,w253,w289,w380,w433,w443,w455],[w83,w212,w253,w289,w345,w380,w443],[w55,w212,w289,w348,w380,w443,w455],[w72,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_5 : LevelN true n92_T 6 n92_d6_5 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x224000682216b000,0x229148a438911400,0x38220012091148a,0x550f4101c89]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_6 : List (List Nat) := [[w212,w253,w289,w394,w412,w443,w455],[w40,w212,w253,w289,w357,w407,w443],[w54,w212,w243,w289,w357,w399,w443],[w43,w54,w212,w243,w289,w443,w455],[w204,w212,w232,w253,w289,w380,w455],[w212,w253,w289,w352,w380,w443,w455],[w50,w212,w253,w289,w380,w443,w455],[w212,w232,w289,w371,w380,w443],[w212,w225,w243,w289,w380,w443,w455],[w43,w199,w253,w289,w380,w443,w455],[w212,w253,w281,w303,w357,w380,w443],[w212,w253,w281,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_6 : LevelN true n92_T 6 n92_d6_6 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x532007f0400c8b,0x6e0a001fbf93496]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_7 : List (List Nat) := [[w35,w212,w253,w303,w380,w443,w455],[w212,w253,w289,w331,w357,w380,w443],[w212,w250,w289,w357,w391,w443],[w12,w212,w253,w289,w391,w443,w455],[w182,w253,w289,w357,w380,w391,w443],[w212,w253,w279,w289,w357,w380,w443],[w212,w253,w289,w303,w359,w380,w443],[w212,w253,w289,w303,w357,w381,w443],[w212,w253,w303,w357,w399,w421,w443],[w212,w253,w289,w303,w380,w440,w443],[w43,w212,w253,w303,w421,w443,w455],[w43,w212,w253,w289,w391,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_7 : LevelN true n92_T 6 n92_d6_7 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x200800830160d05,0x32713808]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_8 : List (List Nat) := [[w212,w253,w289,w303,w367,w380,w443],[w204,w212,w253,w289,w303,w380,w455],[w3,w212,w253,w289,w303,w380,w455],[w125,w212,w253,w289,w357,w391,w443],[w212,w253,w289,w371,w391,w443],[w212,w225,w253,w303,w380,w443,w455],[w54,w212,w253,w289,w391,w443,w455],[w212,w229,w253,w289,w380,w443,w455],[w8,w212,w229,w253,w289,w380,w443],[w212,w253,w289,w391,w421,w443,w455],[w212,w253,w271,w289,w357,w391,w443],[w59,w212,w253,w303,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_8 : LevelN true n92_T 6 n92_d6_8 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 256 8 [0x85a08b99996cff,6]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_9 : List (List Nat) := [[w205,w212,w253,w289,w357,w391,w443],[w212,w253,w289,w357,w387,w391,w443],[w212,w253,w293,w357,w391,w443],[w212,w253,w289,w303,w377,w380,w443],[w212,w253,w289,w303,w357,w384,w443],[w212,w253,w289,w299,w357,w380,w443],[w83,w212,w253,w289,w303,w357,w443],[w212,w253,w289,w299,w380,w443,w455],[w66,w212,w253,w289,w380,w443,w455],[w212,w253,w288,w380,w391,w443,w455],[w83,w212,w253,w289,w303,w443,w455],[w212,w253,w289,w303,w361,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_9 : LevelN true n92_T 6 n92_d6_9 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x271380545810080a,0x216b800000100200]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_10 : List (List Nat) := [[w212,w250,w276,w357,w380,w443],[w212,w250,w289,w357,w380,w443,w445],[w212,w250,w289,w326,w357,w380,w443],[w43,w212,w250,w289,w380,w443,w455],[w12,w212,w253,w276,w380,w443,w455],[w12,w212,w253,w289,w378,w380,w443],[w12,w212,w254,w289,w380,w443,w455],[w212,w250,w289,w357,w380,w443,w444],[w212,w250,w289,w357,w380,w427,w443],[w12,w212,w250,w289,w380,w443,w455],[w212,w250,w253,w289,w380,w443,w455],[w8,w212,w250,w253,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_10 : LevelN true n92_T 6 n92_d6_10 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x42006080428d4608,0x4161108ad816121b,0x140b0a02bfa1200,0x41ab600]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_11 : List (List Nat) := [[w204,w212,w250,w289,w357,w380,w443],[w3,w212,w250,w289,w357,w380,w443],[w212,w250,w289,w357,w372,w380,w443],[w212,w250,w289,w357,w380,w443,w452],[w135,w212,w250,w289,w357,w380,w443],[w212,w250,w289,w357,w380,w443,w455],[w212,w250,w289,w380,w443,w455],[w8,w212,w250,w289,w380,w443],[w92,w212,w250,w289,w357,w380,w443],[w12,w212,w253,w289,w380,w442,w443],[w12,w212,w253,w289,w367,w380,w443],[w12,w204,w212,w253,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_11 : LevelN true n92_T 6 n92_d6_11 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x194090c02c2c0295,0x20ca0432c34ca08,0x20ca05021940b0e,0x162164b2c3e1b0c,0x214007f3f80a05,0x430010b]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_12 : List (List Nat) := [[w3,w12,w212,w253,w289,w380,w455],[w212,w253,w289,w357,w380,w429,w443],[w11,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w380,w429,w443,w455],[w12,w212,w253,w288,w380,w443,w455],[w12,w83,w212,w253,w289,w443,w455],[w212,w253,w276,w357,w421,w443,w445],[w79,w212,w253,w289,w320,w357,w443],[w43,w212,w253,w276,w421,w443,w455],[w212,w253,w289,w327,w357,w380],[w98,w212,w253,w357,w380,w443,w447],[w43,w104,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_12 : LevelN true n92_T 6 n92_d6_12 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x2162200028021a37,0x272200642c3c0a8b,0x780e03]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_13 : List (List Nat) := [[w0,w111,w212,w253,w289,w357,w443],[w43,w212,w253,w289,w421,w440,w443],[w43,w212,w253,w255,w289,w357,w443],[w43,w93,w212,w253,w421,w443,w455],[w43,w212,w253,w289,w367,w421,w443],[w43,w54,w204,w212,w253,w289,w455],[w43,w204,w212,w253,w289,w421,w455],[w42,w204,w212,w253,w289,w380,w455],[w204,w212,w253,w289,w329,w380,w455],[w43,w83,w204,w212,w253,w289,w455],[w3,w43,w212,w253,w289,w421,w455],[w43,w105,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_13 : LevelN true n92_T 6 n92_d6_13 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x18180c088180ca7,0x5a2ce000609c0006,0x100060c01827]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_14 : List (List Nat) := [[w3,w43,w103,w212,w253,w289,w455],[w3,w99,w212,w253,w289,w357,w380],[w212,w230,w253,w289,w380,w443,w455],[w24,w212,w253,w289,w380,w443,w455],[w43,w107,w212,w253,w357,w414,w443],[w43,w212,w253,w289,w414,w443,w455],[w99,w212,w240,w253,w289,w357,w443],[w43,w182,w225,w253,w357,w380,w443],[w43,w140,w212,w253,w289,w380,w443],[w17,w43,w212,w253,w289,w443,w455],[w54,w99,w212,w253,w289,w357,w443],[w43,w100,w182,w253,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_14 : LevelN true n92_T 6 n92_d6_14 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x1a2b69003f80e0c,0x2a019150502a2806,0xc0807]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_15 : List (List Nat) := [[w43,w212,w253,w289,w350,w443,w455],[w43,w139,w212,w253,w289,w443],[w54,w112,w212,w253,w289,w357,w443],[w43,w54,w182,w253,w289,w357,w443],[w212,w253,w289,w357,w389,w443],[w212,w253,w280,w289,w357,w380,w443],[w212,w236,w289,w357,w380,w443],[w43,w107,w212,w246,w253,w357,w443],[w43,w212,w246,w253,w289,w443,w455],[w8,w43,w212,w246,w253,w289,w443],[w43,w212,w253,w298,w357,w421,w443],[w43,w94,w212,w253,w357,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_15 : LevelN true n92_T 6 n92_d6_15 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0xc821e070386e2e,0x5ac0a97018000003,0x3d380f1cc605d17,15]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_16 : List (List Nat) := [[w43,w112,w212,w253,w357,w421,w443],[w99,w212,w253,w357,w421,w443],[w43,w182,w253,w357,w421,w443],[w212,w253,w289,w357,w401,w421,w443],[w42,w212,w253,w289,w421,w443,w455],[w212,w253,w289,w401,w421,w443,w455],[w43,w212,w253,w288,w421,w443,w455],[w43,w110,w212,w253,w421,w443,w455],[w43,w212,w253,w289,w417,w443,w455],[w23,w43,w212,w253,w289,w443,w455],[w43,w111,w212,w253,w289,w443,w455],[w42,w103,w212,w253,w289,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_16 : LevelN true n92_T 6 n92_d6_16 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x27138070381c0e0e,0xc4c2603c580e07,0xe2e0301a71380e,0x180c06030183c1e,0x6b781a3206]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_17 : List (List Nat) := [[w59,w212,w253,w329,w380,w443,w455],[w43,w212,w253,w289,w309,w443,w455],[w212,w234,w289,w357,w380,w443],[w212,w233,w289,w357,w380,w443],[w212,w253,w289,w357,w390,w443],[w43,w212,w244,w289,w380,w443,w455],[w43,w212,w253,w302,w380,w443,w455],[w43,w212,w253,w277,w380,w443,w455],[w43,w212,w253,w289,w411,w443,w455],[w42,w212,w253,w289,w380,w401,w443],[w42,w212,w244,w289,w380,w443,w455],[w212,w233,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_17 : LevelN true n92_T 6 n92_d6_17 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0xa8b02a580a96,0x152d12b8dc00000,5]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_18 : List (List Nat) := [[w42,w212,w253,w302,w380,w443,w455],[w212,w253,w289,w302,w380,w443,w455],[w212,w253,w289,w390,w443,w455],[w42,w212,w253,w277,w380,w443,w455],[w42,w212,w253,w289,w411,w443,w455],[w43,w83,w212,w253,w289,w401,w443],[w210,w212,w253,w289,w329,w380,w443],[w83,w212,w253,w289,w380,w401,w443],[w212,w253,w289,w380,w430,w443,w455],[w43,w143,w212,w289,w380,w443,w455],[w43,w83,w210,w212,w253,w289,w443],[w212,w253,w289,w300,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_18 : LevelN true n92_T 6 n92_d6_18 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x140a8b8981ae0bc,0x11d8ea16e22f,0x183a2106030006e]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_19 : List (List Nat) := [[w13,w212,w253,w289,w380,w443,w455],[w43,w101,w212,w289,w380,w443,w455],[w43,w212,w253,w289,w420,w443,w455],[w43,w212,w253,w289,w409,w443,w455],[w43,w55,w212,w289,w443,w455],[w43,w212,w253,w289,w418,w443,w455],[w43,w212,w253,w289,w312,w443,w455],[w83,w174,w212,w289,w380,w443,w455],[w83,w212,w253,w289,w397,w443,w455],[w48,w212,w253,w289,w380,w443,w455],[w48,w212,w253,w289,w397,w443,w455],[w83,w212,w220,w253,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_19 : LevelN true n92_T 6 n92_d6_19 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x4824940f0381c06,0x47c0c060347c0d73,0x35d40c06]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_20 : List (List Nat) := [[w48,w212,w220,w253,w289,w380,w443],[w151,w212,w253,w312,w380,w443,w455],[w144,w204,w210,w212,w289,w380,w455],[w65,w212,w253,w289,w357,w443],[w144,w181,w212,w289,w357,w380,w443],[w65,w144,w212,w289,w357,w443],[w144,w200,w212,w289,w357,w380,w443],[w200,w212,w253,w289,w367,w380,w443],[w212,w214,w253,w289,w357,w380,w443],[w203,w204,w253,w289,w357,w380,w443],[w17,w204,w212,w253,w289,w380,w455],[w200,w204,w212,w253,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_20 : LevelN true n92_T 6 n92_d6_20 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x2eb1f80dcc0d75,0x60344094468a,0x140000028000a,0x50001400,0x402d2010081004,0x15c841921]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_21 : List (List Nat) := [[w212,w253,w261,w289,w357,w380,w443],[w204,w212,w246,w253,w289,w380,w455],[w83,w204,w212,w253,w289,w421,w455],[w204,w212,w253,w289,w380,w417,w455],[w23,w204,w212,w253,w289,w380,w455],[w143,w204,w210,w212,w289,w380,w455],[w143,w204,w212,w289,w380,w455],[w204,w212,w253,w289,w346,w380,w455],[w83,w204,w210,w212,w253,w289,w380],[w180,w204,w212,w253,w289,w380,w455],[w204,w212,w253,w289,w312,w380,w455],[w117,w212,w253,w357,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_21 : LevelN true n92_T 6 n92_d6_21 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x4da800028180000,0x48c00d71389c5722,0x2542e881288c0095,0x302225442284a95,0x27006030180cc813,0x361b4a35180c069c]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_22 : List (List Nat) := [[w185,w212,w253,w289,w357,w381,w443],[w212,w253,w270,w357,w421,w443],[w212,w253,w270,w289,w380,w455],[w3,w96,w212,w253,w357,w421,w443],[w3,w96,w212,w253,w289,w380,w455],[w3,w116,w212,w253,w357,w421],[w3,w113,w212,w253,w357,w421,w443],[w3,w212,w253,w267,w421,w455],[w3,w200,w212,w253,w289,w380,w455],[w3,w185,w212,w253,w289,w380,w455],[w3,w185,w253,w289,w380,w455],[w212,w253,w289,w315,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_22 : LevelN true n92_T 6 n92_d6_22 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x2701e0f2d1693830,0xc0603092368609c,0x44226d361b46000,0x2701e3018490d830,0x361b725000c24a20,0x3c0c064e271389c,0x3e4c5a2d0c1bc0f,0xc1b6276d4a04127,0x4946011028c06124,0xc25030369b5b4da,0x1fcfe6c3f800d8db,0xfe6c361b1c0e0]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_23 : List (List Nat) := [[w182,w212,w253,w357,w380,w414,w443],[w123,w139,w212,w253,w289,w380,w443],[w120,w139,w212,w253,w289,w380,w443],[w25,w140,w212,w253,w289,w380,w443],[w203,w212,w253,w289,w380,w443,w455],[w8,w203,w212,w253,w289,w380,w443],[w200,w212,w253,w289,w373,w380,w443],[w200,w207,w253,w289,w357,w380,w443],[w96,w212,w253,w357,w421,w443,w448],[w1,w96,w212,w253,w357,w421,w443],[w1,w96,w212,w253,w289,w380,w455],[w96,w212,w253,w421,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_23 : LevelN true n92_T 6 n92_d6_23 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x481c4194a262a0f,0x271380190819c428,0x180d2a138025427,0x27254204e0985c2e,0xbe4a26170ba592b,0x44222f]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_24 : List (List Nat) := [[w95,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w322,w380,w443,w455],[w175,w212,w253,w357,w421,w443],[w175,w212,w253,w289,w380,w455],[w116,w212,w253,w357,w421,w436,w443],[w12,w116,w212,w253,w357,w421,w443],[w116,w212,w253,w421,w455],[w116,w210,w212,w253,w289,w380,w455],[w116,w157,w212,w253,w289,w380,w455],[w115,w212,w253,w357,w421,w443],[w212,w253,w267,w421,w436,w443,w455],[w212,w250,w267,w357,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_24 : LevelN true n92_T 6 n92_d6_24 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x4ac0a000701a5a00,0x3c1e9c4e000232c,0x2725f2e2d169389c,0xc2602018168b49c,0x1b4da11088000030,0xc26531361b06030,0xc2606c181b4d86d,0x27266db4e03e5c30,0x271b5344e271b6da,0x813820102726b2f,0x369389c4e2713930,0x2705e11088445c9c,0x4d85d35998b85e9c,0xbd382f174dc0c06,0xb938064e0bd382f,0x26211004e00c06,0x466c0e9d01b1f39,0x10080301cde6400,0x4ec08a302011389c,0xc06da134ce7605,0x194086577bbd4604,0x167934]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_25 : List (List Nat) := [[w212,w253,w271,w357,w421,w443],[w12,w212,w253,w267,w421,w443,w455],[w176,w212,w253,w357,w421,w443],[w113,w212,w253,w421,w443,w455],[w210,w212,w253,w267,w421,w443,w455],[w157,w212,w253,w267,w421,w443,w455],[w118,w212,w253,w421,w443,w455],[w23,w212,w253,w267,w421,w443,w455],[w119,w212,w253,w357,w421,w443],[w143,w212,w267,w289,w380,w443,w455],[w212,w253,w289,w335,w380,w443,w455],[w212,w253,w267,w289,w411,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_25 : LevelN true n92_T 6 n92_d6_25 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x2700804020100603,0x4d67b3c178167a9c,0xd389c0180c060f,0x4f85c1f9f49c0603,0x9a7e2e4e2700c06,0x4ac0d40178140b28,0x50a6cda0289c5d41,0x4ae6eda138440d43,0x18229c030185c06,0x1a84da130180c9c,0x440c2e178185e2f,0x10080301ce28806,0x368080a0180d389c,0x28139128100805,0xa0ceade11]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_26 : List (List Nat) := [[w118,w210,w212,w253,w289,w380,w443],[w212,w253,w289,w323,w380,w443,w455],[w145,w212,w253,w289,w380,w443,w455],[w8,w145,w212,w253,w289,w380,w443],[w200,w210,w253,w289,w357,w380,w443],[w158,w212,w253,w289,w380,w443,w455],[w200,w210,w253,w289,w380,w443,w455],[w157,w200,w253,w289,w380,w443,w455],[w83,w200,w212,w253,w289,w443,w455],[w212,w250,w289,w380,w421,w443,w455],[w122,w212,w253,w289,w380,w443,w455],[w8,w122,w212,w253,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_26 : LevelN true n92_T 6 n92_d6_26 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x2343a120c5e06,0x3fa7945a2e680c04,5]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_27 : List (List Nat) := [[w182,w212,w246,w253,w357,w380,w443],[w136,w212,w253,w289,w380,w443],[w212,w248,w253,w289,w380,w443],[w45,w212,w253,w305,w357,w421,w443],[w143,w212,w289,w380,w421,w443,w455],[w212,w253,w289,w380,w435,w443,w455],[w83,w210,w212,w253,w289,w421,w443],[w23,w210,w212,w253,w289,w380,w443],[w212,w253,w289,w403,w421,w443,w455],[w212,w253,w289,w380,w432,w443,w455],[w44,w212,w253,w289,w421,w443,w455],[w180,w212,w253,w380,w421,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_27 : LevelN true n92_T 6 n92_d6_27 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x5b45c051745c060f,0x18ccf06fc8a302e,0x3c0c1b0d8140a39,0x51512f1005040d40,0x180c0616a24182d,0x30180146]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_28 : List (List Nat) := [[w15,w212,w253,w289,w380,w443,w455],[w18,w212,w289,w380,w443,w455],[w201,w212,w253,w289,w380,w443,w455],[w183,w212,w253,w289,w380,w443,w455],[w160,w212,w253,w289,w380,w443,w455],[w83,w185,w212,w253,w289,w443,w455],[w210,w212,w253,w289,w309,w380,w443],[w83,w212,w253,w289,w380,w392,w443],[w212,w215,w253,w289,w380,w443,w455],[w59,w143,w212,w289,w380,w443,w455],[w59,w212,w253,w289,w411,w443,w455],[w59,w110,w210,w212,w253,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_28 : LevelN true n92_T 6 n92_d6_28 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0xe4a7238c8badc2e,0x1fd367f42e70008d,0xcf3003701c89,0x410bd161b]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_29 : List (List Nat) := [[w161,w212,w253,w289,w380,w443,w455],[w59,w212,w253,w330,w380,w443,w455],[w205,w212,w234,w289,w357,w380,w443],[w212,w234,w293,w357,w380,w443],[w210,w212,w233,w289,w357,w380,w443],[w210,w212,w253,w289,w357,w390,w443],[w143,w210,w212,w224,w289,w380,w455],[w143,w177,w212,w289,w380,w443,w455],[w143,w212,w289,w346,w380,w443,w455],[w42,w143,w212,w289,w380,w443,w455],[w143,w152,w212,w289,w380,w443,w455],[w83,w143,w210,w212,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_29 : LevelN true n92_T 6 n92_d6_29 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x40096328152c9b,0x8d140050829f497,0x84468a341851025,0x2291425d052a939d,0x12a5514fc]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_30 : List (List Nat) := [[w141,w143,w212,w289,w380,w443,w455],[w143,w212,w289,w318,w380,w443,w455],[w26,w143,w212,w289,w380,w443,w455],[w143,w212,w221,w289,w380,w443,w455],[w143,w212,w224,w289,w380,w455],[w148,w210,w212,w289,w380,w443,w455],[w177,w212,w253,w346,w380,w443,w455],[w83,w210,w212,w253,w289,w411,w443],[w70,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w339,w346,w380,w455],[w210,w212,w233,w289,w380,w443,w455],[w210,w212,w253,w289,w390,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_30 : LevelN true n92_T 6 n92_d6_30 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x16d142545097454c,0x944a87450969fa3,0xa1140012a21148a,0xa0f2d137e95ec12,0x2580b12450002285,0x8b02c4e90fa]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_31 : List (List Nat) := [[w210,w212,w253,w277,w380,w443,w455],[w42,w155,w212,w253,w289,w443,w455],[w210,w212,w253,w289,w398,w443,w455],[w187,w210,w212,w253,w380,w443,w455],[w83,w155,w210,w212,w253,w289,w443],[w210,w212,w253,w289,w312,w380,w443],[w67,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w304,w380,w443,w455],[w83,w212,w244,w289,w380,w443,w455],[w83,w212,w253,w302,w380,w443,w455],[w83,w212,w253,w277,w380,w443,w455],[w212,w253,w289,w337,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_31 : LevelN true n92_T 6 n92_d6_31 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 512 7 [0x290362717476922f,0x6980d4a17d445d50,0x9e962fd3b043627,0x37112c409d498611]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6_32 : List (List Nat) := [[w83,w212,w242,w289,w380,w443,w455],[w184,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_32 : LevelN true n92_T 6 n92_d6_32 :=
  levelStep_fast (nl := 85) (nx := n92_x5) (hintWords 256 8 [0x7f8506fd]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6 : List (List Nat) := (((((n92_d6_0 ++ n92_d6_1) ++ (n92_d6_2 ++ n92_d6_3)) ++ ((n92_d6_4 ++ n92_d6_5) ++ (n92_d6_6 ++ n92_d6_7))) ++ (((n92_d6_8 ++ n92_d6_9) ++ (n92_d6_10 ++ n92_d6_11)) ++ ((n92_d6_12 ++ n92_d6_13) ++ (n92_d6_14 ++ n92_d6_15)))) ++ ((((n92_d6_16 ++ n92_d6_17) ++ (n92_d6_18 ++ n92_d6_19)) ++ ((n92_d6_20 ++ n92_d6_21) ++ (n92_d6_22 ++ n92_d6_23))) ++ (((n92_d6_24 ++ n92_d6_25) ++ (n92_d6_26 ++ n92_d6_27)) ++ ((n92_d6_28 ++ n92_d6_29) ++ (n92_d6_30 ++ (n92_d6_31 ++ n92_d6_32))))))
theorem n92_l6 : LevelN true n92_T 6 n92_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n92_l6_0 n92_l6_1) (LevelN_append n92_l6_2 n92_l6_3)) (LevelN_append (LevelN_append n92_l6_4 n92_l6_5) (LevelN_append n92_l6_6 n92_l6_7))) (LevelN_append (LevelN_append (LevelN_append n92_l6_8 n92_l6_9) (LevelN_append n92_l6_10 n92_l6_11)) (LevelN_append (LevelN_append n92_l6_12 n92_l6_13) (LevelN_append n92_l6_14 n92_l6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n92_l6_16 n92_l6_17) (LevelN_append n92_l6_18 n92_l6_19)) (LevelN_append (LevelN_append n92_l6_20 n92_l6_21) (LevelN_append n92_l6_22 n92_l6_23))) (LevelN_append (LevelN_append (LevelN_append n92_l6_24 n92_l6_25) (LevelN_append n92_l6_26 n92_l6_27)) (LevelN_append (LevelN_append n92_l6_28 n92_l6_29) (LevelN_append n92_l6_30 (LevelN_append n92_l6_31 n92_l6_32))))))
def n92_x6 := toC16 n92_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len6 : 386 = n92_d6.length := by decide +kernel
def n92_d7_0 : List (List Nat) := [[w43,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w443],[w12,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w421,w443],[w43,w212,w253,w289,w380,w443,w455],[w144,w212,w289,w357,w380,w443],[w204,w212,w253,w289,w380,w455],[w212,w253,w289,w380,w421,w443,w455],[w182,w212,w253,w289,w357,w380,w443],[w68,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w333,w380,w443,w455],[w8,w212,w253,w289,w333,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_0 : LevelN true n92_T 7 n92_d7_0 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc080200601008,0x8040100301003,0x2801010010100a,0x20040140401004,0x10050100503c04,0x10000100801006,0xc04014fe01013,0x10040400a01001,0x1404010043fc01,0x4c040200401404,0xc080150000004,0x200f00c0802008,0x80080240802008,0x20020200800c03,0xc0f0200302002,0x210380e06d01,0x19003f80608400,0x1304c000300c,0x300e074060181d,0x84120300c0380c,0x6c1b0741204901,0x28010080100801,0x10000102801,0x102c0102c01,0x80a0082200001,0x8220082200822,0x822008000080b,0x28230282302823,0x2823028000280b,0x94000900b02c23,0x2c000002508c25,0xc04c0c02c24,0x1c0000005c00,0x1c000270001c,0xc04c0d04c28,0x300c0300c03000,0x300c0300c0300c,0x2b000270300c,0x130002c00028,0xa0270982700013,0x4c2804c2704c27,0x4042ea0c2e04c28,0xb426031000302e,0x38060002f0002e,0xb80e0380e01811,0xb8060182d0b82d,0xb8130002d0b82d,0x142d018060b800,0x30040401005,0x14020100400c01,0x20080380301803,0x28030240200003,0x1e00c0401003,0xc43000c030c003,0x4070200202030,0x404020010200b,0x10050200602006,0x1c000201302004,0x10080280302007,0xdc370dc1b40804,0xdc370dc060000c,0xbc000300003037,0xe4083703837,0x18060d80004c37,0x14050140501437,0xe0370140501405,0xe00d000050e005,0x14000140003405,0x506c050e405,0x4c05]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_1 : List (List Nat) := [[w78,w212,w253,w289,w333,w357,w380,w443],[w168,w212,w232,w289,w357,w380,w443],[w168,w212,w253,w289,w332,w357,w380,w443],[w32,w168,w212,w253,w289,w380,w443,w455],[w8,w32,w168,w212,w253,w289,w380,w443],[w32,w212,w243,w289,w357,w380,w443],[w212,w253,w289,w296,w357,w380,w443],[w10,w212,w253,w289,w357,w380,w443],[w32,w212,w253,w289,w357,w380,w404,w443],[w32,w204,w212,w253,w289,w357,w380,w443],[w32,w212,w253,w289,w380,w443,w455],[w8,w32,w212,w253,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_1 : LevelN true n92_T 7 n92_d7_1 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x100806004a1403,0x80101434a1804,0x4010040900401,0x4010400100404,0x401008010400b,0x4140101c0100c01,0x4000043c0043a,0xa1c21038180ec01,0x6c3e0f4390dc37,0x24010040200438,0x20010041b02801,0x100306d060043f,0x4010080401003,0x4010280101001,0x100040200401404,0x10060100501005,0x10130100001008,0x4010080101507,0x40500404004ff,0x4130040800405,0x40104c0542000,0x104c0106c42,0x6c420041000013,0x18214182108509,0x370dc0642107,0x18061040004c13,0x6c410844142441,0x6c1b0141b0141b,0x6c4406c4306c21,0x1b06c3901405,0x6c13]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_2 : List (List Nat) := [[w144,w168,w212,w289,w357,w380,w443],[w168,w212,w253,w289,w326,w357,w380,w443],[w43,w54,w168,w212,w289,w357,w443],[w43,w168,w212,w253,w289,w380,w443,w455],[w144,w168,w204,w212,w289,w357,w380,w443],[w168,w204,w212,w253,w289,w367,w380,w443],[w54,w168,w204,w212,w289,w357,w380,w443],[w78,w168,w204,w212,w253,w289,w357,w380],[w168,w204,w212,w253,w289,w380,w455],[w74,w168,w212,w289,w357,w443],[w17,w168,w212,w289,w357,w380,w443],[w54,w168,w212,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_2 : LevelN true n92_T 7 n92_d7_2 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x4010240100401,0xc010040200401,0x4020040101c01,0x4100040a0040a,0x40b0040b00410,0x10041004001,0x10400105c17,0x240201c180ee8c,0x8020080700802,0x428071240700807,0x8020080900802,0x80200c0200802,0x42c020400204002,0xdc0e000370844a,0xf00042c370de87,0x100000104001,0x4c370010d05d0c,0x350c0dc000dc00,0x410004160240c,0x438070641911410,0x1c4c0080704007,0x130dc00,0xde8b0dc270300c,0xdc170dd090dc28,0x434370301a0dc13,0x30000000c05c0d,0x43837a403703017,0x280702c070dc17,0xc0701c0300c07,0x13c070580713c03,0x40100580705807,0x280a00c0302810,0x28101400a04010,0xc101440a04010,0x40030400300c03,0x124030400304003,0x124031240312403,0x5c4905c1712403,0x4010240100417,0xc010040100801,0x4520080101c01,0x8020080200453,0x500300c1401c03,0x48070591043c03,0x30210380c0300c,0xdc3743c210840c,0xdc0e0bc2f08417,0x380e1545503837,0x5c1705d0e42c21,0x5c2105c210bc2f,0x6419]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_3 : List (List Nat) := [[w8,w54,w168,w212,w289,w380,w443],[w54,w78,w168,w212,w289,w357,w443],[w168,w200,w212,w253,w289,w357,w380,w443],[w168,w212,w253,w289,w380,w421,w443,w455],[w8,w168,w212,w253,w289,w380,w421,w443],[w168,w212,w253,w289,w357,w380,w415,w443],[w165,w212,w253,w289,w357,w380,w443],[w168,w182,w212,w253,w289,w357,w380,w443],[w168,w182,w253,w289,w357,w380,w443],[w4,w212,w289,w317,w357,w380,w443],[w212,w253,w289,w357,w396,w421,w443],[w212,w253,w289,w357,w380,w426,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_3 : LevelN true n92_T 7 n92_d7_3 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x84190641906419,0xf4390340d03412,0xe1100f43d0340d,0xe0380e4430cc38,0x1244a0645515439,0x1c0701c1706449,0x1c070580701c07,0x1c0701c0b01c07,0x124074440701c07,0x1c0b0640701c07,0x1c0702c5502c54,0x100c0105c17,0xdd080dc2e00403,0x14050e42f43c37,0x4001061100e038,0x603b0041000001,0x10010040100801,0x14010180102801,0xf00102c0102001,0x4030040200001,0xc01164590040b,0xc030040300001,0xc0a0101000c0a,0x280a40c0401003,0x28030280a00c00,0x285aa4c0302803,0x880a164591680a,0xf00a0285b0280a,0x88220080200802,0x2c0a02c0a00401,0xc0316c5b02800,0x8080200300c03,0x2001020010281b,0x200f0200302840,0x448031000800c08,0x2001024080201b,0x100300c0302020,0x10010280500804,0x1000402801010ff,0x1004014040100a,0x40200544c05,0x404c04]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_4 : List (List Nat) := [[w63,w212,w253,w289,w317,w357,w380,w443],[w63,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w316,w317,w357,w380,w443],[w212,w253,w289,w317,w380,w443,w455],[w78,w212,w253,w289,w317,w357,w380,w443],[w212,w224,w253,w289,w380,w455],[w142,w212,w246,w289,w357,w380,w443],[w142,w212,w253,w289,w380,w421,w443,w455],[w142,w212,w253,w289,w357,w380,w415,w443],[w149,w212,w253,w289,w357,w380,w443],[w142,w182,w253,w289,w357,w380,w443],[w142,w212,w226,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_4 : LevelN true n92_T 7 n92_d7_4 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x10040100e00407,0x2c0101c0800808,0x18010100800408,0x10040140801808,0x1c070000804c08,0x200a02c1b02007,0x6c080100402c5e,0x28101740806d14,0x3004010051805f,0x30000180c0300c,0xbc2f0bc0c0300c,0x16c5b16c000bc00,0xbc2fa500c0305b,0xe4511303861,0x18061840004c13,0x429700c0501461,0x18298010040200a,0x300c0300001c05,0x30000000c0000c,0x300c0300c0300c,0x300c0300c0300c,0x70000002500000,0x700018c0007000,0xac170341719000,0xb0000b0000ac00,0xac000940005c00,0x94250ac2c0ac26,0x417094250b017,0x4013fc0100402,0x20010040101001,0x4020040100401,0x188010080200802,0xc010940100462,0xc6500c0305007,0xba9401c6519917,0xb80c44c0c0b912,0x42f0dd170982d,0x188010400000518,0x407008020205c,0x100401c010200b,0x40501c0601c06,0x40901c0702008,0x15c5601c0702c00,0x100a00c0300c57,0xc0000c0345404,0x168030280a00c03,0x1645a00c0a1a00a,0x70010040200459,0x40b0040400401,0x4010000100401,0x4620080200402,0x5c170043c]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_5 : List (List Nat) := [[w43,w212,w253,w289,w357,w406,w443],[w3,w212,w253,w289,w336,w357,w380,w443],[w212,w253,w289,w336,w380,w443,w455],[w3,w162,w212,w253,w289,w357,w380],[w43,w178,w212,w253,w303,w357,w380,w443],[w178,w212,w253,w303,w357,w380,w443],[w3,w43,w178,w253,w289,w357,w380,w443],[w43,w178,w212,w253,w357,w421,w443],[w43,w178,w212,w253,w289,w380,w443,w455],[w178,w212,w253,w291,w357,w380,w443],[w178,w212,w253,w289,w357,w380,w381,w443],[w3,w178,w212,w253,w357,w380,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_5 : LevelN true n92_T 7 n92_d7_5 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc080200800c08,0x2408020080200f,0x20020200809808,0x6d1900c0802002,0x3c040100f03c04,0x4680300c0303c07,0x19000302ea6c2e,0x210002e4681e,0x782e0380e0380e,0x38060b80ea742e,0x182e0002e04c00,0x14054742ea7806,0x1c0701c0001c69,0xc030080200802,0x1c0701c151b007,0x206c01c071b007,0x10040080801804,0x3c0300c0300c0a,0x80203c0302008,0x1c020080247803,0x4786c0780f07d1f,0xc0700c0348520,0x1c0200c0301c0f,0xc030980702403,0x80300c0f00c03,0x8024800300c02,0x19000480607d22,0x48921049190191f,0xc0300c0a01004,0xc0030c0030c003,0x1c030080200802,0x20061b0080c031,0xc0700c0700c08,0xc00f00c0f01c0f,0x748c0948003]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_6 : List (List Nat) := [[w3,w178,w212,w253,w289,w380,w455],[w178,w212,w253,w380,w421,w443,w455],[w163,w212,w253,w289,w380,w443,w455],[w178,w210,w212,w253,w289,w380,w443,w455],[w83,w197,w212,w253,w289,w443,w455],[w83,w178,w212,w253,w289,w380,w443,w455],[w178,w211,w212,w253,w289,w357,w380,w443],[w52,w212,w253,w289,w357,w380,w443],[w54,w212,w237,w289,w357,w380,w443],[w212,w237,w253,w289,w380,w443,w455],[w212,w253,w289,w348,w371,w380,w443],[w130,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_6 : LevelN true n92_T 7 n92_d7_6 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x30310c0130c430,0x3030030110c031,0x300c1b4370dc30,0x4c301b030a7030,0x300c0306d0c430,0xc5210300c0c00c,0xc03048c6d0c00c,0x440e01a830b831,0x802e0b82e03806,0x300c4882ea982e,0x18060bc2e48c26,0x4982e4942e0982e,0x380c0181d04439,0x38060380000021,0x380e0180e01a9e,0x380e0001103800,0x840e039271ac1e,0x380e039240840e,0x1b80604c0603812,0x19294a02faa413,0x380eab0310440c,0xaa00e038210300e,0x840e0740e0380e,0x180e038130391d,0x392a1ac1e0180e,0x3806038120840e,0x391b498060191c,0xc040200301925,0x4020040200407,0x40a0040400401,0x4080040500406,0x4ac020080000413,0x2401004010081b,0x1c010040400401,0x8020080200801,0x1c01004010040e,0x1292c01c0a00410,0x18000300c01c35,0x300c0300c0300c,0x2f0dc060300c,0xdc000392b0dc0e,0xdc060183600013,0xdc364b0370bc37,0x802028020600d,0x8010080100802,0x8120080a00874,0x80b0080e00806,0x1e0770087600875,0x10010040200802,0x4040100a00402,0x10000080600805,0x8130080000808,0x1e12d0080700802]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_7 : List (List Nat) := [[w71,w212,w240,w253,w289,w357,w443],[w78,w212,w240,w253,w289,w348,w357,w443],[w212,w225,w253,w289,w380,w412,w443,w455],[w54,w71,w212,w253,w289,w357,w443],[w54,w212,w253,w289,w348,w380,w443,w455],[w212,w253,w289,w348,w373,w380,w443],[w212,w253,w289,w341,w357,w380,w443],[w4,w212,w253,w289,w339,w357,w380],[w71,w212,w253,w289,w357,w421,w443],[w212,w253,w289,w348,w380,w421,w443,w455],[w185,w253,w289,w348,w357,w380,w443],[w59,w106,w212,w253,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_7 : LevelN true n92_T 7 n92_d7_7 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x8020080b00802,0x8020000b0280a,0x10040200800802,0x3eb11e12e00802,0x30061d800ac80b,0xac006acc79abc06,0x1009020081e826,0x10020200800808,0x20020200202004,0x8000200a02008,0x400206c0200802,0x300c4ac1b4c802,0x79320482f4b021,0x8020080a00855,0x4020040200802,0x18021d40202802,0x80202c0203802,0x4c130080207000,0x8020080503002,0x4020280200402,0x8220080100804,0x10010100a00800,0x20000080000800,0x10000080000808,0x8020080200000,0x8000000201004,0x8020080200807,0x810000020080a,0x20000000200002,0x3c040200401003,0x20090100801004,0x8040100400c20,0x3c040100400804,0xa0c0c0b8054cc04,0x4000c0b9330b811,0xc040102d0980e,0x380f0100401004,0x20054d07f01004,0x10020200800880,0x204080200701c04,0x1b4d40802881]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_8 : List (List Nat) := [[w59,w212,w253,w289,w380,w412,w443,w455],[w71,w212,w253,w289,w357,w380,w443,w454],[w182,w253,w289,w348,w357,w380,w443],[w212,w253,w289,w348,w362,w380,w443],[w71,w107,w212,w253,w289,w357,w380,w443],[w212,w227,w253,w289,w357,w380,w443],[w71,w212,w253,w289,w303,w357,w380,w443],[w71,w212,w253,w289,w357,w380,w443,w446],[w71,w212,w253,w289,w357,w380,w386,w443],[w71,w212,w253,w289,w380,w443,w455],[w29,w212,w253,w289,w357,w380,w443],[w29,w212,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_8 : LevelN true n92_T 7 n92_d7_8 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xa000603006ad80c,0x2004208264d406,0x100400c2601004,0x28040280400c04,0x10050100401004,0x1360103001030,0x100400c0509804,0x280300c0400c04,0x14040100a01004,0x4dc040380401404,0x10040700001004,0x10050300404c13,0x4d80703c0402083,0x8020040406d37,0x4020080200401,0x40a0040400401,0x4080040500406,0x1000004130040b,0x400b0040104001,0x18040203a4e001,0x80200401004,0x4e808020844e40f,0x4ac0e0180c0301b,0x400fe01aba00000,0x4c130000c03006,0x32be018064ec00,0x4b80c0300c0300c,0x6d3e4f6b74cd32,0x402004020041b,0x40a0040400401,0x4080040000400,0x400004000040b,0x40a0040100802,0x400004000040a,0x4000040b0040b,0x4020040000000,0x40a0040a00402,0x40b0040000400,0x8800004000040b,0x88020880202802,0x202c0208802,0x2180a0900208802,0xa02c0a0900a,0x2c0b0900a21c0a,0x220240708700024,0xb0900b00000]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_9 : List (List Nat) := [[w212,w253,w289,w339,w380,w455],[w83,w212,w253,w289,w380,w412,w443,w455],[w212,w253,w289,w345,w380,w443,w455],[w212,w253,w288,w289,w380,w412,w443,w455],[w83,w212,w253,w289,w348,w380,w443,w455],[w56,w212,w289,w348,w357,w380,w443],[w212,w253,w289,w348,w380,w437,w443],[w73,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w383,w412,w443],[w212,w253,w289,w340,w357,w380,w443],[w182,w253,w289,w357,w380,w412,w443],[w212,w253,w289,w357,w393,w412,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_9 : LevelN true n92_T 7 n92_d7_9 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x300c030000000c,0x300c030000300c,0x300c0300c0000c,0x270300c0300c,0x1c000000002b,0x1e0001e0001c,0x70000007700036,0x98270982700027,0x7000098271dc27,0x784b0344b07000,0x740e0381e1dc77,0x4c1e0740e03006,0x300c0300c0393f,0x300c0300c01806,0xb08360bc3600036,0x1dc061dc36002c3,0xb100eb04771b806,0x300c0000c0393b,0x300c0001104427,0xb183709c2750c77,0xafc06b1c0603006,0x393b046c804c26,0x4c1e4f80e0380c,0x8010080103943,0x8020080202802,0x80e0088d0080a,0x8000080b0080e,0x188e1e02600855,0x35018060188e,0x2380e2380f0008e,0x23806018120380f,0x140c0001323800,0x10000200869,0x40100600400,0x100e0140601805,0x90100803808,0xd40f1a46903c69,0x1c071e02603c0f,0x20070200802007,0x200602c080200b,0x201b1e40f03c08,0x200806c7901808,0x1e408020080200f,0x210842100804c08,0x4000040203802,0x180403c0f01800,0x140601805b2404,0x210000380801000,0x1c071e07701008,0xc0300c0303803,0x780300c0a00d2f,0xc1e23c1e01004,0x20080200300c00,0x200a00c0302003,0x200806c1e01004,0x2000020080101c,8]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_10 : List (List Nat) := [[w212,w253,w283,w289,w357,w380,w443],[w212,w253,w289,w348,w361,w380,w443],[w43,w212,w253,w289,w296,w357,w380,w443],[w32,w212,w253,w289,w357,w380,w399,w443],[w32,w43,w212,w253,w289,w380,w443,w455],[w212,w232,w253,w289,w326,w357,w380,w443],[w43,w212,w253,w289,w352,w357,w380,w443],[w43,w54,w212,w243,w289,w357,w443],[w43,w212,w243,w253,w289,w380,w443,w455],[w8,w43,w212,w243,w253,w289,w380,w443],[w204,w212,w232,w253,w289,w357,w380,w443],[w212,w253,w289,w352,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_10 : LevelN true n92_T 7 n92_d7_10 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc010080400803,0x100300d3000001,0xc0600c0502004,0x2000010080200e,0x23c1e0780300c09,0x1c0701c0701807,0x701c0b01c07,0x1c0601c1b01c90,0x701c0802007,0x1c1304c0701c1c,0x1008010080140c,0x248030200801804,0x84370840006c42,0x10400100106,0x18001042ca0006e,0x1004020400105c,0x20080201002010,0x100080080800808,0x20080200852008,0x8940081b00802,0x48214180006d49,0x481b06c005240c,0x4002540106c1b,0x8021706000410,0x100300c0352802,0x10010100100804,0x2801010ff01001,0x40a1000a01404,0x10040140401401,0x1008010040400e,0x154b0101301000]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_11 : List (List Nat) := [[w50,w212,w253,w289,w357,w380,w443],[w137,w212,w243,w253,w289,w357,w380,w443],[w87,w212,w232,w289,w357,w380,w443],[w212,w225,w243,w289,w357,w380,w443],[w4,w212,w232,w289,w357,w380,w443],[w212,w232,w253,w289,w380,w443,w455],[w8,w212,w232,w253,w289,w380,w443],[w43,w199,w253,w289,w357,w380,w443],[w35,w212,w253,w303,w357,w380,w443],[w35,w212,w253,w289,w357,w380,w443,w445],[w35,w43,w212,w253,w289,w380,w443,w455],[w12,w212,w253,w289,w357,w391,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_11 : LevelN true n92_T 7 n92_d7_11 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x4010080100801,0x18010280101001,0x4c010200101401,0x20020080100001,0x45e020010041b,0x108010401306d4c,0x8010040100444,0x10010041100401,0x2580b0041000401,0x28020080100801,0x2c050040100401,0x8020045c25c01,0x4013fc0100402,0x6cf2600102801,0xfc010040800401,0x2c010040400401,0x4985380a1940a,0x4010700100402,0x2c010049600404,0x8020040204001,0x4010040b0040a,0x62589600001,0x1854a0bd0503011,0xc030060be88,0x4c000394cb340e,0x184060186100013,0x258960bed00bc2f,0x1705c1842f25896,0x1705c1700517005,0x3411000390bc5c,0x1439014050cc3a,0xe41b06c3900005,0x14050001304c00,0x1c08258962689a,0x20080200802009,0x200826c0802006,0x200802c0801c08,0x20070201b53c0f,0x201b545500200a,0x6d520208502008,0x5491953d00b549b,0x10040100301006,0x1005010045500a,0x5540422c0902004,5]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_12 : List (List Nat) := [[w212,w253,w289,w303,w357,w360,w380,w443],[w9,w212,w253,w289,w303,w357,w380,w443],[w39,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w443,w445],[w0,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w399,w443],[w43,w93,w212,w253,w289,w357,w391,w443],[w43,w212,w240,w253,w289,w303,w357,w443],[w43,w54,w212,w253,w289,w303,w357,w443],[w43,w212,w253,w303,w357,w376,w380,w443],[w43,w90,w212,w253,w303,w357,w380,w443],[w43,w212,w253,w303,w357,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_12 : LevelN true n92_T 7 n92_d7_12 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x101b0181b0101b,0xb60110100801006,0x5615703c0402840,0x780403c2802005,0x20040180403c13,0x3c045695909804,0x403c040009d,0x10040100556c1d,0xc0303c0220004,0x20030200f00c02,0x20080200402006,0xc0800c0802006,0xd5a020080200f,0x200802c0802003,0x1b5700307808]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_13 : List (List Nat) := [[w43,w212,w253,w303,w357,w380,w443,w454],[w6,w43,w212,w253,w303,w357,w380,w443],[w43,w212,w253,w289,w303,w380,w443,w455],[w8,w43,w212,w253,w289,w303,w380,w443],[w43,w212,w253,w289,w357,w391,w443],[w204,w212,w253,w289,w303,w357,w380,w443],[w3,w212,w253,w289,w303,w357,w380,w443],[w212,w225,w253,w303,w357,w380,w443],[w54,w212,w253,w289,w357,w391,w443],[w212,w229,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w391,w438,w443],[w90,w212,w253,w303,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_13 : LevelN true n92_T 7 n92_d7_13 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x2008020040200f,0x57006b5d5201808,0x6c390141b0480c,0x280801c0807c1b,0x201b0200401008,0x22c090200802004,0x8080080802008,0x1001b5740302008,0x10040000f0100a,0xc0300c055789f,0x10041b00403d5f,0xc6c4780f56426,0x3ee30296000c03,0x280a028040100a,0x20080280ab901f,0x28040100a02885,0x7d63028000280b,0x10040280801c08,0x2008020040201b,0x1c0701c0822c10,0x28080200a06c08,0x590080280a17808,0x802004080001b,0x4010040200801,0x4060040a00404,0x40b0040800405,0x594010100000413,0x2c0801c0701d66,0x1404010080280b,0x2840806c0802008,0x2004044080201b,0x280a0140f28008,0x20080100401405,0x14a20140503c05]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_14 : List (List Nat) := [[w212,w253,w289,w357,w391,w421,w443],[w59,w212,w253,w303,w357,w380,w443],[w212,w253,w289,w357,w391,w443,w456],[w6,w212,w253,w303,w357,w380,w443],[w212,w253,w289,w297,w303,w357,w380,w443],[w7,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w443,w455],[w212,w253,w289,w303,w380,w443,w455],[w8,w212,w253,w289,w303,w380,w443],[w92,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w443,w456],[w78,w212,w253,w289,w303,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_14 : LevelN true n92_T 7 n92_d7_14 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x10030200301003,0x20040100a01004,0x3c04010040100f,0x200559c0501004,0x20200100402404,0x280801c0803c04,0x10040201bba808,0x200801c0702085,0x1c0706d6920481,0x10040200a02007,0x806c0806c8b,0x101c0200802008,0x2aec03c0803c08,0x3c0f07eed03c0a,0x100403c08bb808,0x284007c8500000,0x156d04c0403c04,0x5b8000100f01004,0x288a2010040100f,0x44060181103c04,0x3c05010060116f,0x380c04adf47d70,0x596e658d6057c06,0xba6d740000b3800,0x18852148521569,0x4c130000e0300c,0xbd6f4018065c400,0x14050140501574,0x7cfe0140501405,0x7c0d0140507c05,0x14000140059805,0xe41f0141b01405,0x4c050000506c05,0x10040000f01000,0x1026020043f813,0x3c04b600301008,0x157520c0401008,0x3c08]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_15 : List (List Nat) := [[w43,w212,w250,w289,w357,w380,w443],[w12,w212,w253,w276,w357,w380,w443],[w12,w212,w253,w289,w357,w380,w443,w445],[w12,w212,w253,w289,w326,w357,w380,w443],[w12,w43,w212,w253,w289,w380,w443,w455],[w12,w212,w254,w289,w357,w380,w443],[w12,w212,w250,w289,w357,w380,w443],[w212,w250,w253,w289,w357,w380,w443],[w212,w250,w289,w357,w380,w443],[w12,w212,w253,w289,w357,w380,w443,w444],[w12,w212,w253,w289,w357,w380,w427,w443],[w12,w204,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_15 : LevelN true n92_T 7 n92_d7_15 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x40802c0101c08,0x2004b580402008,0x140806c085d865,0xbe8085dc0802008,0x20020200202008,0x1c0806d7900c08,0x217602c0802008,0x2008020065440f,0x200b00c08020a4,0x5dc9206d7a00c08,0x5ed535e0000988b,0x575790842e01805,0x280400c045ead7,0x100501004010ff,0x10170100801005,0x1003010055f000,0x12d6010040400a,0x550080100501005,0x157f5f8045f404,0x8010040200801,0x10010040100402,0x14010180102801,0x4c0102c0102001,0x28010100100001,0x20010140110001,0x100011000102c01,0x4020080160580,0x8050080401003,0x8080200700866,0x10010098300982,0x14016100102801,0x6140102c0102001,0x10050100561801,0x10650100801065,0x6c080200501065,0x629890158861c05,0x5f4170206502065,0x14000100422c85,0x62c04010135f800,0x403c0401405,0x28400001360800,0x18d0158c]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_16 : List (List Nat) := [[w3,w12,w212,w253,w289,w357,w380,w443],[w12,w212,w253,w289,w357,w380,w443,w455],[w12,w212,w253,w289,w380,w443,w455],[w8,w12,w212,w253,w289,w380,w443],[w12,w92,w212,w253,w289,w357,w380,w443],[w212,w253,w276,w289,w357,w380,w443,w445],[w0,w212,w253,w276,w289,w357,w380,w443],[w43,w93,w212,w253,w276,w357,w380,w443],[w43,w212,w253,w276,w357,w421,w443],[w43,w212,w253,w276,w357,w380,w443,w454],[w43,w212,w253,w276,w289,w380,w443,w455],[w43,w212,w253,w289,w294,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_16 : LevelN true n92_T 7 n92_d7_16 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x3c040100f03c04,0x701360c1003c08,0x1806045870bd8e,0x3d8f0100601011,0xb82e0200f01404,0x5fc000bc005f108,0xa01553fad762180,0x19900001304c00,0xc55926398d64406,0x14050140564f14,0xe4054000501405,0x14000cc0001405,0x6c050140562581,0x140504c1301400,0x404c0407000,0x78132110062800,0x19940780601000,0x20080200855f17,0x20070200402008,0x200b0200b02007,0x201b0200602003,0x21940200802008,0x2c080200701c26,0x6581e03c0803c08,0x18fe020080101b,0x6581e074120317a,0x18040100801008,0x302008]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_17 : List (List Nat) := [[w43,w198,w253,w289,w357,w380,w443],[w43,w212,w245,w289,w357,w380,w443],[w43,w212,w253,w289,w301,w357,w380,w443],[w43,w212,w253,w301,w357,w380,w443],[w43,w212,w253,w278,w357,w380,w443],[w43,w212,w253,w289,w359,w380,w443],[w43,w212,w253,w289,w357,w410,w443],[w39,w212,w253,w289,w357,w380,w445],[w212,w235,w253,w289,w357,w380,w443],[w212,w235,w289,w357,w380,w443],[w212,w253,w289,w357,w388,w443],[w39,w54,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_17 : LevelN true n92_T 7 n92_d7_17 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x20080200901c08,0x200802008b600b,0x1c080200002008,0x786c0200802c08,0x200b004070201b,0x20260200a02001,0x20080201b0201b,0x808020000203f,0x781e0200800808,0x2026010040201b,0x20030200601004,0x200b0200702003,0x2026010040200a,0x2008020050201b,0xc080200002085,0x78030200802c08,0x200b020070201b,0x20060200f0200b,0x20080201b02006,0x1c0802000020a4,0x780f0200802c08,0x200b020070201b,0x2006021580200b,0x20080201b02006,0x1c08020000201d,0x301e0200802c08,0x20a7020070201b,0x20080240802008,0x20020200800008,0x6c1e00c0802002,0x20080200801c08,0x74080200802008,0x4010080200719,0x4010040100802,0x4000040a00404,0x40b0040800400,0x4040040000400,0x400004000040a,0x4000040b0040b,0x8020040000000,0x14020100400c01,0x2c020780225c02,0x4022580200002,0x4000040a00404,0x40b0040b00400,0x14040140000400,0x402c0408c04,0x2c0b0140408c04,0x70050709600097,0x280b2580b00000,0x100400c0300003,0x1c032840301403,0x22c030000302008,0x280a0100402803,0x20080280002800,0x1400028000280b,0x200429c0401404,0x140429c0400004,0x708b0001b02008,0x22c080000007005,0x20080400802008,0x200802c0801c08,0x20a803c0802008,0xa80b0200002008,0xb0000701c08,11]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_18 : List (List Nat) := [[w43,w204,w212,w253,w289,w357,w380,w445],[w43,w212,w253,w289,w357,w421,w443,w445],[w43,w103,w212,w253,w289,w357,w443,w445],[w43,w108,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w290,w357,w380,w443],[w43,w212,w253,w289,w357,w381,w443],[w0,w212,w253,w289,w357,w380,w399],[w0,w43,w103,w212,w253,w289,w357,w443],[w3,w43,w212,w253,w289,w357,w380,w399],[w43,w54,w212,w253,w289,w357,w399,w443],[w43,w212,w253,w289,w357,w399,w421,w443],[w43,w212,w253,w289,w357,w380,w428,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_18 : LevelN true n92_T 7 n92_d7_18 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x211940200002008,0x109dc680303c20,0x1f17010040201e,0x10080100800c0f,0x20030200801804,0x6c085640b02007,0x24080200802008,0x20080200804c08,0xc080200202002,0x200801c0806c1d,0xa01b24f1907808,0x20080219a0a199,0x40085200024c84,0x1a4265681b10802,0x101b66c0303c08,0x1d0100402026]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_19 : List (List Nat) := [[w43,w212,w253,w289,w380,w440,w443],[w3,w212,w253,w289,w326,w357,w380],[w54,w212,w253,w289,w357,w399,w443],[w34,w212,w253,w289,w357,w380,w443],[w43,w93,w212,w225,w253,w357,w380,w443],[w43,w54,w93,w212,w253,w289,w357,w443],[w43,w93,w212,w253,w357,w421,w443],[w43,w93,w212,w253,w289,w380,w443,w455],[w43,w144,w212,w289,w357,w380,w443],[w43,w212,w253,w289,w342,w357,w380,w443],[w43,w212,w253,w289,w367,w380,w443],[w43,w54,w204,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_19 : LevelN true n92_T 7 n92_d7_19 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x10800000420380e,0x2388e01afd56c06,0x740024c060189d,0x388e2380e0001d,0x799b1084224c1e,0x6c0c24c93,0x80200c0301004,0x8030080218461,0x1b8151b8900981e,0x120002740701c6e,0x428002b0ab,0xad0004100012,0x4000,0x3c00,0x8010080102008,0x28010100100401,0x20010000100001,0x10000102c01,0x40a0080200402,0x10040b,0x81000b1e0280f,0x2a0082a00301c0f,0x440301c0202016,0x80300c0700c03,0xc2601c0900c07,0x240300c0200c03,0xc020080307803,0x450019d9d00802,0x495d046df03806,0x2c0102c0b0059d,0x2c230280a02c22,0x2c020082302c62,0x2c020080002c25,0x781e02c0b00802,0x10040202701088,0x380e00c0800c0f,0x578061080000042,0xa006018930198c,0x1304c000300c,0x108420380c0300e,0x200006c0c0799e,0x8100201600000,0x67c0206c42]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_20 : List (List Nat) := [[w4,w43,w204,w212,w253,w289,w357,w380],[w43,w204,w212,w253,w289,w357,w421,w443],[w43,w204,w212,w253,w289,w357,w380,w454],[w43,w204,w212,w253,w289,w380,w455],[w43,w212,w253,w289,w291,w357,w380,w443],[w3,w43,w212,w253,w289,w357,w421,w443],[w3,w43,w103,w212,w253,w289,w357,w443],[w3,w43,w107,w212,w253,w289,w357,w380],[w3,w43,w212,w253,w289,w380,w455],[w212,w230,w253,w289,w357,w380,w443],[w24,w212,w253,w289,w357,w380,w443],[w43,w126,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_20 : LevelN true n92_T 7 n92_d7_20 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x8100080000800,0x100200242703c08,0x201b6780303c0b,0xc2700da000c0f,0xa00004c1300026,0x9ecc000004240c,0x6840c030276355f,0x780c0772404c13,0xa04b0341e0781e,0x6819f0780c0300c,0x20040c1a30781e,0x20030780f01004,0x200f00c0803c03,0xd20098090c00f,0x98036942803da4,0x24c0700f2969809,0x741d1b01d04c03,0x1b00c06c1d0740c,0xc0410dc371040c,0x740c0303063960,0x1b00c4841d04c13,0x1040c0740c0300c,0x2c1d075a669041,0x71e03c0103802,0x100402c010200b,0x40502c0602c00,0x2c1302c0b02008,0x201f6a00200800,0x200802c0800407,0x1004020083fc01,0x20060201001808,0x20130200802005,0x201b6a40800800,0xb8c020400e00402,0x20200f]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_21 : List (List Nat) := [[w43,w212,w253,w289,w370,w380,w443],[w43,w212,w253,w289,w357,w414,w443],[w43,w107,w212,w225,w253,w357,w380,w443],[w43,w212,w225,w253,w289,w380,w443,w455],[w17,w43,w212,w253,w289,w357,w443],[w43,w100,w107,w212,w253,w357,w380,w443],[w43,w100,w212,w253,w289,w380,w443,w455],[w8,w43,w100,w212,w253,w289,w380,w443],[w43,w54,w87,w212,w289,w357,w443],[w43,w212,w253,w289,w350,w357,w443],[w43,w212,w240,w253,w289,w443,w455],[w4,w43,w54,w212,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_21 : LevelN true n92_T 7 n92_d7_21 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x500b02c010380b,0x2c0bb3c0102c0b,0x3c0602c0ab900a,0x8020440b0180b,0x80b24c0b1e80b,0x80202c0f02c02,0x1c0807c1d03c0b,0x20080040802001,0x20080040f01808,0x1c070980802408,0x20020200202008,0x6a80f0200302008,0x280002b2e06dab,0x19a96a0066a9ad,0x49ab019635382f,0x2408020216b81d,0x20080080802008,0x80800c0800808,0x20a800c0802008,0x6c0200802008ab,0x6bc031000210002,0x6c40304004cc81b,0x46e6b382f0bd08,0x6c33014216bc12,0x2c01b0481101405,0x2c02008b10080b,0x2c0202c0200802,0x802008ad02cb2,0x8020580200802,0x2501b0080200802,0x3c1b2cc0200802,0x3c0303c0300c03,0x2d01000c1000c03,0x8020080300cb4,0x3c020080800802,0xdc0e038126c803,0x2e0b80000037,0x780c0304110400,0x48126c82104841,0x48126cc4104812,0x8020080202c02,0x40020089400802,0x2c02008220080b,0x80002cb502c02,0x8020580200802,0x942500200802]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_22 : List (List Nat) := [[w43,w54,w107,w212,w253,w289,w357,w443],[w43,w54,w212,w253,w289,w443,w455],[w8,w43,w54,w212,w253,w289,w443],[w43,w212,w253,w289,w373,w380,w443],[w46,w212,w253,w289,w357,w380,w443],[w41,w212,w253,w289,w357,w380,w443],[w43,w207,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w292,w357,w380,w443],[w43,w91,w212,w253,w289,w357,w380,w443],[w91,w212,w253,w289,w357,w380,w443],[w38,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w385,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_22 : LevelN true n92_T 7 n92_d7_22 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x6d40200c086d003,0xbc0c06c4200810,0x84120480c0000c,0xa82a14900000,0x300c0844110400,0x105af0841204821,0x2504167c2142c21,0x6c1b06c9425094,0x6c2106c1b06c1b,0x481b06c000341b,0x2a01b06c000001b,0x6c1b0341b00000,0xf44a06c3d0481b,0x2c010380b25094,0x180a0280b0040b,0x80224c0b0180b,0x80b0000b04c0b,0x80224c1e02c02,0x6c0c02c210840b,0x2c01000010080b,0x40100b00408,0x20010000b0000b,0xb0000802c08,0x2c0202c0207400,0x1c08000001200b,0x4080200b02001,0x1338010080201c,0x20060200f01808,0x20000200802005,0x2a0200800800,0x40202000,0x20020080802c02,0x200600db701004,0x4050080203c0f,0x10040140100000,0x18050140402005,0x4c050000502008,0x4070200524c00,0x4080201002c08,0x2004010080233a,0x14040140803c05,0x804c0802008,0x200801c0801493,0x20080180f01808,0x24c080240802008,0x20020200202008,0x6c9300c08]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_23 : List (List Nat) := [[w43,w212,w253,w289,w380,w421,w443,w455],[w43,w212,w246,w253,w289,w357,w443],[w43,w212,w253,w285,w357,w421,w443],[w43,w107,w212,w253,w357,w421,w443],[w43,w212,w253,w289,w357,w421,w443,w455],[w43,w212,w253,w289,w421,w443,w455],[w8,w43,w212,w253,w289,w421,w443],[w43,w92,w212,w253,w289,w357,w421,w443],[w43,w59,w212,w253,w289,w380,w443,w455],[w43,w111,w212,w253,w289,w357,w443],[w43,w103,w212,w253,w289,w443,w455],[w43,w212,w253,w289,w298,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_23 : LevelN true n92_T 7 n92_d7_23 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x3100030060bae9,0x2c120480c0b82e,0x2c0202c0202c02,0x2d00b03c0f02c0b,0x8020080200802,0x8020080302008,0x6edba6e40f00803,0x2700f6f09c03c0f,0x3c9c2700f0180f,0x3c0f03c0f03dbd,0xc0f03c0f03c40,0xd04036f81f07803,0xc0300c0f00c03,0xc0300c032709c,0xc0300c0300dc0,0x6e40300c0300c0f,0x180300c1e07803,0x6c0303dc102006,0x570060b82e0200f,0x300c0181101996,0x70dc2080200302e,0xb80c0302e67522,0x48126bdba691a0,0x71dc6715c40781e,0x6c1b06c1b06c1b,0x6c1b0e41b4041b,0x6c1b06c110e41b,0x19c1f0801b0341b,0x6dbb06c0d06c1b,0x18060781f06c1f,0x5a4064000c01901,0xc034054f03006,0xc03058162000f,0x80266b1a04812,0x2c0b00c0800802,0x380e049c8049c8,0xd31c92dcb701806,0x40412084120300c,0x84216981e72c12,0x21bc0000f07c1f,15]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_24 : List (List Nat) := [[w212,w253,w289,w298,w357,w380,w443],[w14,w212,w253,w289,w357,w380,w443],[w43,w94,w212,w253,w289,w357,w380,w443],[w43,w102,w212,w289,w357,w380,w443],[w43,w212,w253,w289,w375,w380,w443],[w43,w212,w253,w289,w357,w419,w443],[w43,w212,w253,w289,w357,w380,w400,w443],[w43,w209,w212,w253,w289,w357,w380,w443],[w43,w47,w212,w253,w289,w357,w380,w443],[w47,w212,w253,w289,w357,w380,w443],[w40,w212,w253,w289,w357,w380,w443],[w43,w206,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_24 : LevelN true n92_T 7 n92_d7_24 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x3c0f0080e0080f,0x1000011000f,0x3c0f0100601006,0x14060180503c85,0x210000380802000,0x1c0807c1e01008,0x10080040802c01,0x14080180801804,0x82100402008,0x3c0806c1e02008,0x6f40f0200f03808,0x3c0b0040b02c01,0x180b0180a0280b,0x2bc0b008020440b,0x80b008020000b,0x7c1e03c0b02c02,0x10000000400380e,0x18110180f03c06,0x4c002e0b804406,0x38b82e00e00013,0x6c0c03c0f1000f,0x20080180801c08,0x20000200902008,0x20080080800808,0xc080101b07803,0xc0809c0303804,0x80f03c082e406,0x4000000103802,0x18050000401006,0x20082e40601406,0x4c040200f0380f,0x3c4003cb92e400,0x4070201f0740f,0x4080201002c08,0x2004010080234e,0x14080180803c06,0x404c0802008,0x3c080200b01c08,0x380803c0806c1d,0x3c0803eec]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_25 : List (List Nat) := [[w43,w212,w253,w289,w357,w383,w443],[w43,w112,w212,w253,w289,w357,w380,w443],[w99,w212,w253,w289,w357,w380,w443],[w36,w212,w253,w289,w357,w380,w443],[w43,w182,w212,w253,w289,w357,w380,w443],[w43,w182,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w362,w380,w443],[w42,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w401,w443],[w212,w253,w289,w329,w357,w380,w443],[w43,w110,w212,w253,w289,w357,w380,w443],[w43,w83,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_25 : LevelN true n92_T 7 n92_d7_25 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x2c0802c0801c08,0x2008bb80f02008,0x6c080180803c06,0x20080200802008,0x201d0201302009,0x20080080800808,0x101b0741d03c03,0x80f6f80e01c03,0x4000000101808,0x18050180401008,0x38080200401406,0x1c070000417c00,0x6c1accd82669c26,0x982601dbf01c26,0x407020ba2e826,0x1004020010200b,0x20050200602006,0x20000208402008,0x78030200802c03,0x200e010030201b,0x3c0303c0300c03,0x10040280a03804,0xc0e0000000c03,0x6d41e6c5ad03803,0x7803079c007803,0x280e0381e,0x1406010040180a,0x300c0501806,0xc030380004c13,0xc42108930780e,0x201b0309324c03,0x201002c0800407,0x10080234f00408,0x200f0180801350,0x14080201501808,0x80440802008,0x6c1d0a0080200b,0x200f24c0624c9d,0x240aa0080f00806,0x1184aa1b8bb,0x10060100600001,0x240052ab432a8aa,0x38042a80005406,0x14110000e02008,0x2006010aa1b804,0x200324c0401804,0x20080240802003,0x217002c0801c08,0x20130200801808,0x8080200800808,0x1c070200802003,0x6c1d02c0b01c07]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_26 : List (List Nat) := [[w42,w43,w212,w253,w289,w380,w443,w455],[w42,w212,w253,w289,w380,w443,w455],[w43,w212,w253,w289,w380,w401,w443,w455],[w212,w253,w289,w329,w380,w443,w455],[w43,w210,w212,w253,w289,w380,w443,w455],[w43,w212,w253,w288,w289,w380,w443,w455],[w43,w110,w212,w253,w289,w380,w443,w455],[w43,w212,w253,w289,w379,w443,w455],[w43,w83,w212,w253,w289,w380,w443,w455],[w43,w83,w212,w253,w289,w443,w455],[w43,w212,w253,w289,w310,w357,w380,w443],[w43,w212,w253,w289,w361,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_26 : LevelN true n92_T 7 n92_d7_26 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x745d073c2103806,0x1040e039d3075d2,0x105d40002f00041,0x6435a75dd601b57,0x7976811019d9,0x6841d74c0004411,0x6dc9708411041d,0x3012075d30181b,0x6880c04406019db,0x184611846e7706e,0x180c0180018400,0x3b5f1b9cad140c,0x44110000e5cb60,0x74aa2a86ed5400,0x875e04c0e01812,0x741b03012749df,0x1806789e1019e0,0x71012791e308592,0xc5406bd00601990,0x840e039c571c12,0x4c1279714bd421,0x780c0300601813,0x79812084120481d,0x481207412049e7,0x7740e030060381d,0x30120480e0380e,0x380e030060300e,0x4c1364d7410441,0x300e76c060181d,0x71de8104410380c,0x75e0075a304812,0x3c0406c1b0841d,0xc082000401008,0x2c0802c0801c08,0x1808018085d408,0x4c080200806c08,0x20070200800008,0x48080200b01c07,0x6c0c0201b]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_27 : List (List Nat) := [[w172,w212,w289,w357,w380,w443,w454],[w172,w212,w289,w380,w443,w455],[w212,w253,w289,w357,w397,w443,w456],[w212,w253,w289,w324,w380,w443,w455],[w212,w253,w289,w397,w443,w455],[w212,w253,w289,w357,w397,w443,w457],[w188,w212,w253,w380,w443,w455],[w212,w216,w253,w289,w380,w455],[w212,w216,w253,w289,w369,w380],[w212,w217,w253,w289,w380,w443,w455],[w212,w217,w253,w289,w380,w443],[w83,w151,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_27 : LevelN true n92_T 7 n92_d7_27 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc030280100c01,0x8030080300c03,0xc0300c0303c03,0x380300cc02fcbe,0xc5f01c0300c0e,0xdc2e0300c0300c,0x38120dc0e0dc21,0x38210dcbe0dc21,0x300c0300c0dc0e,0x380c0300c0300e,0x300c0300c0300c,0xb80e0300e0380c,0x782e2f82e0382e,0x480edac0e0382e,0x380e0380e0480e,0x1c0701c1203412,0x8020200801c07,0x20080180b02008,0x200806c1b30403,0x20080200002006,0x20080200802408,0x300c0300c02084,0x300c0300c03006,0xdc210dc2e0300c,0x380e000210002e,0x3082e0382e0b80e,0xdb00e0382e0782e,0x4c00038060b80e,0xdb4060182e0002e,0x300c0300c01405,0x180c0300c03006,0x300c0300c0300c,0x180c0300c0300c,0x18110dc0603006,0xdc2f0dc2f0dc2e,0xdc060182f0dcc1,0x44060b8060b806,0x18060180604406,0x182e0982e3042e,0x1c11034117b006,0x200801c0701c07,0x180b0200800802,0x6c1b3040302008,0x200f0200602008,0x18082100802008,0x18370180c0180c,0x180e0182e01811,0x18060181101811,0x380c0300c03006,0x300c0300e0300c,0x18060300c0300c,0xbc0e048370380c,0x18060bc3730c37,0x38120381203837,0x440d0440e01806,0xc0300c03000,0x300c030000000c,0x380c0300e0300c,0x300e0380c,0xb8000700000000,0x34120380004800,0x3800084000b812,0x38000840004800,0xb80e0b82e03800,0x380e038260380e,0x300c0300c0000e,0x300c0000003000,0x380e0300c0300c,0xe0300c0380c,0x1c0000000000,0x48000480d0482e,0x210002e03800,0xe0000e00021,0x980e0382e00012,0x380e0382e0b80e,0x30060380c0380e,0x380c0300c0300e,0x3800000210300e,0x180e01b6d03806,0x380c0000e0380e,0x380e000110440e,0x382e0dc0e03821,0x380e0380edbc0e,0x380e0301203812,0x300c0300c0300c,0x300c0380c0300c,0x300c0300e0300c,0xdc0e0840c0300c,0x380edc00e0b80e,0x380c0300e0380e,0xb80e034120480c,0x48370383708437,0x3837310370840e,0xb8c40b80e0b82e,0x1812038120381e,0x84067bc067ac0e,0x381e04c0e7a9e9,0x1ed]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_28 : List (List Nat) := [[w212,w253,w289,w306,w357,w380,w443],[w20,w212,w253,w289,w357,w380,w443],[w77,w212,w253,w289,w357,w421,w443],[w204,w212,w263,w289,w380,w455],[w144,w212,w253,w289,w367,w380,w443],[w4,w144,w204,w212,w289,w357,w380],[w144,w204,w212,w253,w289,w380,w455],[w144,w212,w289,w367,w380,w443],[w144,w154,w212,w289,w380,w443],[w144,w204,w212,w289,w357,w380,w455],[w144,w204,w212,w289,w380,w455],[w212,w253,w289,w319,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_28 : LevelN true n92_T 7 n92_d7_28 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 512 7 [0x280603010100803,0x10080a008100204,0x180805020141004,0x102604000101004,0x100404630380a0e,0x100801020280203,0x101004028100a04,0x103e03018000813,0x200608042800a58,0x2010080780c1008,0xc06032c0201208,0x200608010081003,0x160365803020061f,0x5c38004aa552a08,0x3800318003800,0x370bb242e64,0x32c58cb1332c56ca,0xad96956585d961e,0x5c58000b8ac0017,0x25400170005c5800,0x254562c158985600,0x4c2e954a8b02e95,0xc00000001800,0x3800060009c0026,0x3c00,0x98002666000010c,0x3c0031000c400,30,0x82000010080400,0x80002000080002,0x80002010400002,0x10000400,0x60002600,0x780028000980027,0x940000098002e00,0xb8000000,0x4ccc000021a17,0x5c001e000780026,0x19a00128004a00,0x1880025000980026,0xf0003c00,0x1899826660980000,0x3303ccc0f3304acc,0x188c462000959800,0x940026130984c62,0xc462311880025,0x940000128944a25,0x9400250008c0025,0x4c00118019c00,0x780024,0x8c462567b3c4600,0x48231208c4623,0x940025118944a25,0x2219e2467a219e23,0x98460012b3c00cf,0x23128004823,0x4a950b8004825,0x4a25010080062,0x2204a2312800c423,0x804cc313304a25,0x944c2512988c425,0x784a00001884a62,0x19a001285c2e00,0x78001e000980026,0x944a00128011000,0x70001c000700025,0x3304c88442203800,0x7c1981e660799826,0x984c26133304acc,0x944a1e130944a26,0x808040180c061e,0x700801020040801,0x1400020280204,0x100a0b02004020a,0x10080f070100805,0x10000400013e208,0]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_29 : List (List Nat) := [[w27,w212,w253,w289,w357,w380,w443],[w54,w144,w212,w289,w357,w380,w443],[w144,w207,w212,w289,w357,w380,w443],[w144,w212,w289,w319,w357,w380,w443],[w27,w144,w212,w289,w357,w380,w443],[w144,w212,w289,w357,w380,w421,w443],[w144,w212,w289,w380,w443,w455],[w8,w144,w212,w289,w380,w443],[w212,w253,w289,w357,w380,w434,w443],[w212,w253,w289,w367,w380,w421,w443],[w17,w204,w212,w253,w289,w357,w380,w443],[w4,w54,w204,w212,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_29 : LevelN true n92_T 7 n92_d7_29 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x4010080100801,0x18010280101001,0x340010200101401,0x20020080100001,0x487020010041b,0x200006cd10200a,0x40103c0100401,0x4020040200401,0x42a0040a0040a,0x4250040b00423,0x4010380200400,0x8010400b00401,0x1705c0a02802,0x402004020080b,0x4020000200002,0x20280200001,0x2c020000200002,0x8020000200002,0x4000280000000,0xa0280a0040a,0x28027c80a0000a,0x8c0b0280100402,0x78240280a1880a,0xa7cc0b0280a,0x4000000a0000a,0x4020040200401,0x4620040a0040a,0x4250040b00423,0x4012180200400,0x80121c0b00401,0x1e0780a02802,0x40a0280a0280b,0x780a0980a0040a,0x2802028027d00b,0x280a0280a0980b,0x1880a0282302820,0x2c200280b09826,0x250282502800,0x2600026000cd,0x1e0001e,0x250700000025,0x330263302600025,0x70003301e3301e,0x3302500025094cc,0x98260982633025,0x94250002509400,0x250940009425,0x94250942509425,0x8c250000008c25,0x8c2308c2533ccf,0x942408c2408c23,0xce0002509425,0x240002600023,30,0x338243388833823,0x253380033888,0x94000902309823,0x240940000023,0x10030200301003,0x28010100100804,0x10040102602004,0x10040140408004,0x80040200509805,0x980403c0400008,0x6300c7d59e07b20,0x1600031c0031c0c,0x38060980e01858,0x16058160580380e,0x142e0185801858,0x4c001605801806,0x17d80100013,0x414008027dc09,0x200f014c70100f,0x8077e0030a402,0x8021541000802,0x8020582a00802,0x20082a00802,0x1545400855,0xa42900802]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_30 : List (List Nat) := [[w54,w204,w212,w253,w289,w380,w455],[w54,w78,w204,w212,w253,w289,w357],[w204,w212,w253,w289,w373,w380],[w204,w212,w253,w289,w292,w357,w380],[w4,w204,w212,w253,w289,w357,w380,w421],[w200,w204,w212,w253,w289,w357,w380,w443],[w204,w212,w246,w253,w289,w357,w380,w443],[w204,w212,w253,w289,w357,w380,w421,w455],[w204,w212,w253,w289,w380,w421,w455],[w204,w212,w226,w253,w289,w357,w380],[w204,w212,w253,w289,w361,w380],[w83,w204,w212,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_30 : LevelN true n92_T 7 n92_d7_30 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x31090001e19000,0xb0270a0280b00c,0x4c170000009df8,0x7864154550b013,0xb10e05c4a00000,0xa0000002867c2c,0x5c2c0ac2b15455,0x1c070000701c07,0x1c0701c2a00007,0x1c0701c0701c07,0x1c00,0x4c131500001c07,0x80005c0000813,0x630001c0001c,0xd0540003015,0x802008640001c,0x5402098020ac02,0x78020b00205402,0x8000080000802,0x8000080000800,0xac150ac150ac00,0x54150b02c0ac26,0xc00000030002c,0x8000000000c00,0x8020080200802,0xc1300c2900c02,0x500200c0700c07,0x3c030002900800,0x7d5f41a80300c04,0x4007e8017e4d3,0x354c70280f00414,0x1309c1502c0f,0x9c052d1fb35829,0x1c1509c1509c03,0x98260b42d00c03,0x98000802008020,0xc882619c6709800,0x318d031f96801e,0xa027001f8001fb,0x98280a02809c26,0x7f5fc0782709f7e,0x2001fe04c13,0x8000000200002,0xc020080200802,0xc0201c0200002,0x4c1304c0200002,0x70000004c00000,0x54000700007000,0x1c00034150000c,0x1c0001c4c0a007,0x1c1501c2601c26,0x1c0701c0701c15,0x150004c0004c,0x701c2800015,0x1c280541505415,0xa00701c280a007,0x8020080201c28,0x1c150a00700c03,0x5c0704c0701c07,0x1c2801c280541e,0xa0281900701c07,0xa00701c2801c07,7]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_31 : List (List Nat) := [[w204,w210,w212,w253,w289,w380,w455],[w83,w204,w212,w253,w289,w380,w455],[w212,w213,w253,w289,w380,w443],[w117,w212,w253,w289,w357,w380,w443],[w212,w253,w267,w357,w421,w443,w451],[w80,w212,w253,w289,w357,w421,w443],[w22,w212,w253,w289,w357,w380,w443],[w185,w253,w289,w357,w380,w443,w451],[w212,w253,w289,w308,w357,w380,w443],[w59,w109,w212,w253,w357,w380,w443],[w80,w212,w253,w289,w311,w357,w380,w443],[w212,w253,w289,w311,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_31 : LevelN true n92_T 7 n92_d7_31 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x4c0c04c1109c27,0x4c4b04c4b7c017,0x170001705c0c,0xc8e0109e0005dff,0x3028687830a027,0x4c0c0300c05c0c,0x4f8404c1305c0c,0x6840012c4b00202,0x5f850300c,0x4c277fa0409c17,0x5c1304c280a013,0x78132441e0781e,0x4c1705c13809a3,0xa0130a01e7f064,0x300c0300c03013,0x300c0300c00000,0xc0300c0300c,0x5c0004c0c0300c,0x982609c1700000,0x280781e0a027,0x9c00034270300c,0x5c000a00005c00,0x9c000000000000,0x9c130002809c26,0x200000a01300000,0x40600802,0x14060100402001,0x20080100501806,0x200000c0d80000e,0xcd92a4d936080,0x3608300c0781407,0xc033680300c03,0xc0a28ca300c03,0x36cd800cd805003,0x3600300c0f00c06,0xc05360da81403,0x10030100301803,0x200800c0800c30,0x20080200f00c08,0xc0303c0802408,0x200200c0300808,0x201b00c2d02003,0x80404c0806c2d,0x4040280100c04,0x14040140401004,0x404c0402004,0xc000142d00c03,0x1c0300c9200c03,0xc0e2a47f01004,0x8040080300c6c,0xc0100c9200c03,0x10020100300001,0xc0600c0501c03,0xc0000c0802006,0x200072a4dc0106c,0x14070080200802,0x1c0701c1301004,0x1c070180f01c07,0x10083608201c0a,0x100300c0802006,0x100a00c0300804,0x10040280101001,0x10050100502004,0x10000100801006,0x14dc01013]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_32 : List (List Nat) := [[w80,w212,w253,w268,w289,w357,w380,w443],[w212,w253,w289,w357,w381,w421,w443],[w59,w212,w253,w291,w357,w380,w443],[w212,w253,w269,w289,w357,w380,w381,w443],[w212,w253,w289,w357,w380,w422,w443],[w60,w212,w253,w289,w291,w357,w380,w443],[w60,w212,w253,w289,w357,w380,w443],[w212,w253,w270,w289,w357,w380,w443],[w3,w96,w212,w253,w289,w357,w380,w443],[w3,w116,w212,w253,w289,w357,w380],[w3,w212,w253,w267,w357,w421,w443],[w3,w212,w253,w267,w289,w380,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_32 : LevelN true n92_T 7 n92_d7_32 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x20030200802004,0x20070200701c07,0x200f020060200b,0x202d0b4081b008,0x3c080201b0b41b,0x4c080200f02008,0x20c300280ae2030,0xc013010040c030,0x380e0280a09c30,0x1b0080c08203c06,0x10030200802004,0x8040100302003,0x10040280101001,0x142d0140401005,0x10090100001008,0x10040100e01030,0x2c0101c0800808,0x18040100800408,0x10040140801808,0x1c070000821008,0x10040200a00c08,0x8000083006c82,0x168300000100001,0x2004010061686c,0x200e0140601805,0x90080001008,0xc0300c2071b030,0x3c300c03082083,0x82a090701300006,0x36083,0x380e0180601806,0xc030080200802,0x1c300c0150c0dd,0xc05a1b05a0c007,0x9cda0c03082c6c,0x36c06028da0500a,0x3c060c03081c30,0x100f0140601805,0x8243000c0303c04,0x1685a3680300cda,0xc030830303685a,0x834da0c20b36c30,0x9c8300c030c030,0xc0138203020c30,0x3030044110c013,0xdc3020c830320a,0x1b46c1b4300dc6d,0x4c301b0300c030,0xc20d1b03020c30,48]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_33 : List (List Nat) := [[w3,w200,w212,w253,w289,w357,w380,w443],[w3,w78,w212,w253,w289,w357,w421],[w3,w212,w253,w289,w380,w421,w455],[w3,w21,w212,w253,w289,w357,w380],[w62,w212,w253,w289,w357,w380,w443],[w3,w185,w212,w253,w289,w357,w380,w443],[w3,w185,w253,w289,w357,w380,w443],[w3,w212,w253,w289,w307,w357,w380],[w3,w59,w107,w212,w253,w357,w380],[w3,w59,w212,w253,w289,w380,w455],[w78,w84,w212,w253,w289,w357,w380],[w3,w212,w253,w289,w310,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_33 : LevelN true n92_T 7 n92_d7_33 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x3c030000400c0f,0xb60e00c0303c07,0x1c2d0b4070b407,0x1c0701c0701c07,0x1b00737c0701c07,0xb42d0b4260b407,0x142d04c2d04c2d,0x839a4a972648c11,0x37c2d0b40c6380c,0x8346c0c03737c37,0xb42d1b06c1b030,0x4c2d0b42d0c030,0xc0000c2d0b413,0xc030080200802,0xc0300c150b403,0x400020020c007,0x10040180100000,0x38050180601406,0x24020200e02004,0xc05a16b270c000,0x1b00701c3020830,0xc0f8180001003,0xc6c83c0300c03,0x3804010000100f,0x300c0e1b07f,0x158561580000c03,0x1b00300c6c1b07f,0x1b06c1b06c8407f,0xc030100400000,0x2008000380e,0xc030080215856,0x1b0151b0c61b06c,0x208d82080701c6c,0xc0300c0830c027,0x168303840300c5a,0x2083004c820c05a,0xc01106c3020827,0xe44300300c03030,0xc06d0dc370c392,0xc0130c02d0c030,0x1b48220b280c082,0xc06c0c0300c06d,0x1c0701c6901c82,0x1c0701c0701c07,0x370a901c072a407,0xcdc00cdc00c03,0x388030080200c03,0xc0300c0200803,0x700cdc00c07]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_34 : List (List Nat) := [[w33,w212,w253,w289,w357,w380,w443],[w54,w170,w212,w289,w357,w380,w443],[w54,w212,w253,w289,w357,w402,w443],[w212,w253,w289,w357,w402,w421,w443],[w212,w253,w289,w357,w380,w431,w443],[w212,w253,w289,w366,w380,w421,w443],[w212,w253,w289,w315,w357,w380,w443],[w24,w126,w212,w253,w289,w357,w380,w443],[w125,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w350,w380,w443,w455],[w78,w212,w253,w289,w350,w357,w443],[w166,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_34 : LevelN true n92_T 7 n92_d7_34 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x4010080100801,0x18010280101001,0x340010200101401,0x6c410080200001,0x4090040102000,0x40100c0100801,0x38020040000407,0x40070040100401,0x28020080200801,0x8070001705c07,0x200800c0202008,0x80240802008,0x8020200200802,0x2002020080081b,0x6c410200f00810,0x200300c0302000,0x200200c0300808,0xc080200f02003,0x201b0980308008,0x20200200802408,0x8040100302000,0x28010100100c03,0x10050102001004,0x10080142601404,0x100f0100002020,0x80300c0300c03,0xc0200c0300803,0xc2601c0300002,0x160031600300c03,0x1c050b80600c03,0x4c030000716003,0x4040080400803,0x10020040400402,0x38040140401404,0x4c040000402004,0x400f0380584404,0x380202010b8c02,0x1821000000840e,0x300c00006cae11,0x1040004c130000e,0x38210844101806,0x4812048410780e,0xbb2d0b81204841,0x79b20b80ccac0c,0xbc000b82f0b8df,0x480e0b80e03800,0x37c2e37c2e0382e,0x182e0b8120382e,0xb8000b81300000,0xb8df0b8df01806,0x3f942d005014df,0x5c0f03c0f03cb4,0x3c122d00f03c0f,0x2cdf2d32c03c0f,0x2700b02c0802c0b,0x1237c0f04c9c,0x18010000000400,0x18060140601004,0x40e0200803805,0x8000000002402,0x1c1643016402]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_35 : List (List Nat) := [[w182,w212,w225,w253,w357,w380,w443],[w139,w212,w253,w289,w380,w443],[w203,w212,w253,w289,w357,w380,w443],[w17,w212,w253,w289,w357,w380,w424,w443],[w17,w87,w212,w289,w357,w380,w443],[w4,w17,w212,w289,w357,w380,w443],[w17,w78,w212,w253,w289,w357,w443],[w17,w212,w253,w289,w380,w443,w455],[w8,w17,w212,w253,w289,w380,w443],[w189,w212,w253,w289,w357,w380,w443],[w54,w207,w212,w289,w357,w380,w443],[w49,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_35 : LevelN true n92_T 7 n92_d7_35 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc0300280a,0xc0300000003c0f,0x6b52f0280a,0xc2120c03000c03,0x3a1403a130c059,0x382e0388903821,0x380e0380e03b97,0x38110481103812,0x4c42e0848922421,0x48120480e0bb30,0x1d87607817039b3,0xb8892242e05c17,0x1d821038120480e,0x382e0b80e22476,0x480e05c2e1d82e,0x801004010480e,0x8040100300402,0x20070080600805,0x8130080000808,0x20080100400401,0x41385e16009f7,0x3ce50040114c01,0x200f014c701004,0x40103c0100408,0x4010280100402,0x80102c0101401,0x8020045301401,0x2c0a0080200802,0x1480a2a00a028a8,0x3c010040b2c005,0x4010080100401,0x14c010040100453,0x2c010280100402,0x8020000100401,0x2c0a0080200802,0x14c0a14c0a02814,0x4c080200b14c53,0x3900802c0802008,0x1c080200804c08,0x3c080200802008,0x1c0f02008020a8,0x6c0701c0701c07,0x37c9c2700b14c0b,0xba160300c4201b,0x2f0bc2f0842e,0x180637c0004c13,0x87310bc2f43cdf,0x14c5314cdf7e1af,0x2c0a80bcb02a053,0x37c2137c2f37c2f,0x14050140537c21,0x14050140501405,0x34050bc0501405,0x14050e40585c05,0x504c0006c05,0x6cb0014a80cd10,0x14a806c0514c53,0x41b2c0052a005,0xc010080200401,0x18020140201004,0x20200803802,0x10010040202402,0x164020000b00804,0x8020080200859,0x400008020a802,0x80e0080e00801,0x8020081000802,0x55154290a455,0x4020040200400,0x40a0040400401,0x4080040500406,0x39c0200800004d0,0x80001b]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_36 : List (List Nat) := [[w54,w182,w212,w253,w289,w357,w380,w443],[w54,w212,w226,w289,w357,w380,w443],[w54,w212,w253,w289,w357,w393,w443],[w54,w198,w212,w253,w289,w357,w443],[w54,w78,w212,w241,w289,w357,w443],[w54,w78,w212,w253,w289,w361,w443],[w87,w200,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w373,w380,w421,w443],[w200,w212,w252,w253,w289,w357,w380,w443],[w212,w253,w289,w344,w357,w380,w443],[w207,w212,w253,w289,w357,w380,w421,w443],[w181,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_36 : LevelN true n92_T 7 n92_d7_36 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc0a0580100c01,0x200f0400100c30,0x4010085a6d40a,0x4040040103c01,0x8010000102c01,0x40e0080200802,0x41002c0100401,0x2c0005c170280a,0x10040280802003,0x20100200802004,0x1c0801c0701c00,0x28080200a06c07,0x39c080280a3a408,0x200701c080001b,0x20071586c01c08,0x3c0001c0701c08,0x4440b01c0700007,0x1c00ccc0701c07,0x15c573aceb3a856,0x20160200802008,0x2c0801c0802008,0x80200839008,0x2c0001c0701c07,0x20080000002c00,0x840b0200802013,0x20080200002008,0x20080200b02007,0x1c000201b020ec,0xb0000701c07,0x403004000000b,0x840a0bc010400f,0x9802028028600b,0x280a0040a00458,0x280a0280a0bc0b,0x180a028580282f,0x2c210280b0142e,0xc010281302800,0x100234e180040f,0x10010080101002,0x10290100400801,0x10050100501000,0x1000010080100e,0x3c0a0147701013,0x10040000803c04,0xa4020000286402,0x40000c0101004,0xc050080101003,0xc080200e00c06,0x100400c1000c00,0xc4311680300802]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_37 : List (List Nat) := [[w212,w253,w289,w357,w382,w421,w443],[w212,w253,w289,w357,w380,w423,w443],[w61,w212,w253,w289,w292,w357,w380,w443],[w61,w212,w253,w289,w357,w380,w443],[w4,w200,w212,w253,w289,w357,w380,w443],[w193,w212,w253,w289,w334,w357,w380,w443],[w212,w253,w289,w334,w357,w380,w443],[w96,w212,w253,w289,w357,w380,w443,w448],[w1,w96,w212,w253,w289,w357,w380,w443],[w96,w212,w253,w357,w421,w443],[w96,w212,w253,w289,w380,w443,w455],[w175,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_37 : LevelN true n92_T 7 n92_d7_37 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x1c070200701c07,0x200f0200a00401,0xb40a2700802808,0x200103c080201b,0x100304c080200f,0x100100c0300804,0x10050100402801,0x10080000001404,0x40b0100001000,0x808010040100e,0x40802c0101c08,0x18080180101008,0x4c080100401408,0x1c0700c0800008,0x6c82010040200a,0x100c0102000,0x101b0040086403,0x100400c0400c06,0x100a0040400402,0x38040140401404,0x4c040000402004,0x13098051d404,0x86c2604c270021a,0x501403c0f03e1c,0x44110441105014,0x3c0f00c0303c0f,0x802686e1a08026,0xc1100c1400c14,0xc0303c0300c11,0xe0900c2603c03,0x500f0441104411,0x501403c1400c03,0x3c0300c0f05014,0x44110461d04411,0x180600c0f00c0f,0x30060bc000002f,0x380c0300e0180c,0x4e1c04c1c00026,0x87c0601a1e00013,0x828260380e01806,0x48110bc120bc11,0x11044110461d,0x18010000000400,0x18060140701004,0x30200803805,0xc05a1680002402,0xc0000006c1b030,0x8806c0c05a1b05a,0xc221070300c030,48]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_38 : List (List Nat) := [[w116,w212,w253,w357,w421,w443],[w116,w212,w253,w289,w380,w455],[w212,w253,w267,w357,w421,w436,w443],[w12,w212,w253,w267,w357,w421,w443],[w113,w212,w253,w357,w421,w443],[w212,w253,w267,w421,w443,w455],[w212,w253,w267,w357,w421,w443,w458],[w210,w212,w253,w267,w289,w380,w443,w455],[w157,w212,w253,w267,w289,w380,w443,w455],[w118,w212,w253,w289,w380,w443,w455],[w145,w212,w253,w289,w357,w380,w443],[w200,w212,w253,w289,w357,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_38 : LevelN true n92_T 7 n92_d7_38 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x88020270200809c,0x449c2709c2709c,0x3c9c0441127020,0x3c9c03c0f270da,0x44142709c0500f,0x88e2203c1104411,0x82cda368202700f,0x3c9c0449c0449c,0x2709c0501427014,0x3c142709c0509c,0x44112700f04411,0x449c0441189020,0x2700f03cda03c9c,0x8841c0001c07000,0x44000000000000,0x38000480001800,0xbc1104411,0x3806044110182f,0x18068940e04812,0xbc110001101a26,0xbc120001203800,0x1800018000bc00,0x4406890120442e,0x1806018060440e,0xc03038060180e,0x10030100401003,0x28040100a010a3,0x3e270100f0100f,0x10040140501222,0x1004010058a005,0x1004368040980f,0x10140280401003,0x8a80f0122902804,0x10040140401404,0xc030980436804,0x100a0100301004,0x162b88c0f0100f,0x8b00f00c0303c0f,0x3c050280f03c0a,0x3c0f03c0f0140f,0x282003c0f03c0f,0x44030140305003,0x98030100400c03,0x28110280383003,0x280a0100402805,0x10040141402814,0x44058b41101405,0xbc0403c0403c11,0x44110182f0bc2f,0x8ae280b80687411,0x834da368260982e,0x1a2f018068b826,0xbc2f0b80604411,0x368da0bc2e0bc2f,0xb82f018060bc2f,0x4411044068b411,0x1a240801104406,0xba300180601811,0x18060b8260b8da,0xc030441104631,0x100300c0300c04,0x100a0100a00c04,0x36c0f0100f02804,0x140536a320100f,0x100f0100501004,0xbc0403c0401004,0xedc0687a3401a33,0x20c1109c0e8d406,0x1a2e8d81389413,0x20c270440603237,0x300687a2f89813,0x1806000000bc06,0x38060380601806,0x18060440001806,0x98060180004411,0x382f018068d883,0x8c00e0182f0182f,0x180e0180601806,0x8010080101811,0xc010100100401,0x20010140101801,0x104c0101c01,0x46a0046a00801,0x44060182e8e638,0xe3a00c0600c0f,0x703cd300c0f]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_39 : List (List Nat) := [[w200,w212,w253,w289,w380,w443,w455],[w8,w200,w212,w253,w289,w380,w443],[w92,w200,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w380,w421,w436,w443,w455],[w212,w250,w289,w357,w380,w421,w443],[w12,w212,w253,w289,w380,w421,w443,w455],[w122,w212,w253,w289,w357,w380,w443],[w78,w212,w246,w253,w289,w357,w443],[w212,w246,w253,w289,w380,w443,w455],[w8,w212,w246,w253,w289,w380,w443],[w17,w212,w253,w289,w380,w421,w443,w455],[w45,w212,w253,w289,w357,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_39 : LevelN true n92_T 7 n92_d7_39 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x8e0000002e4002e,0xb80e0180e0b806,0x2e04c0003806,0xb82e8ec060182e,0x8f63c839f90b82e,0x34c398f82ef002e,0xb8d30e40534c05,0x8e4000003901405,0x6c0d034050140d,0x3904c000341b,0xc0006c1b01405,0x8a00c0b82e03c03,0xc2d099004ceb5,0x100400c0800c04,0x100a0040400402,0x1004010048a408,0x14040100501065,0x2065010080163f,0x8fc2f0106501065,0x8ac2e0b80c59ee9,0x8020080100401,0x1004000ff00402,0x20180201402,0x4c020000202008,0xc010080200402,0x2e419000201c02,0x2c0b02c0b02fc4,0x3c0b02c0b03c0f,0x37cb4cec0f01c07,0x2c0b02c0f02008,0x2709c02c0f02c13,0x32400302e37cdf,0x6e82ecf02e45c2f,0xb8060bc2e37dfb,0x60b80e0000e,0xb82e0002e04c00,0x90cdf0b80604c06,0xbcdf0b82e0b82e,0xb82e0b82f0b82e,0xb8df0b8df0b8df,0xe4d5014d50e4df,0x354390443901644,0xe42e3543935439,0xe4660cc0d9040d,0xe405015bb0e73d,0x6c1b0e40001405,0x14000e41300000,0x354390e41b06c05,0x37c3937c390e439,0xbc2e0b8000bc21,0x9140603c0f2a0b0,0x200f03c0f0180f,0x3f3f03c0f03c20,0x580f0802003c0f,0x48260800f03c0f]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_40 : List (List Nat) := [[w212,w253,w289,w357,w393,w421,w443],[w212,w253,w289,w361,w380,w421,w443],[w182,w212,w253,w357,w380,w421,w443],[w210,w212,w253,w289,w357,w380,w421,w443],[w83,w212,w253,w289,w357,w421,w443],[w23,w212,w253,w289,w357,w380,w443],[w210,w212,w253,w289,w380,w421,w443,w455],[w157,w212,w253,w289,w380,w421,w443,w455],[w212,w253,w288,w380,w421,w443,w455],[w83,w212,w253,w289,w380,w421,w443,w455],[w83,w212,w253,w289,w421,w443,w455],[w212,w253,w289,w380,w417,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_40 : LevelN true n92_T 7 n92_d7_40 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xc040200301003,0x20040100a00c03,0x3c04010040100f,0x24040200509804,0x40200f01004,0x200701c0701004,0x1c0701c0802007,0x200602c080200b,0xb8080380802012,0x200806c0806c58,0xb808020050b806,0x10080b80800008,0xc0303c0e00c04,0xc0a00c0f00c03,0x11c00780300c03,0x78039080308004,0x5020080030c01e,0x200f1600403c0a,0x323a03c040100f,0x20070202705427,0x200803c0602008,0x200f0200802008,0x1c0701c0701c0f,0x2c0b02c0701c08,0x202d0c80803808,0x201b0b40801808,0x4030100201013,0x1004010010100a,0x14040101501404,0x40440402004,0x200300c0301003,0x142d0280a00c03,0x7082ed102e9182f,0x14260b99091c2e,0x923ca8b82d0323c,0xba4a0bbcc92413,0x98110b80c92c0c,0xf382e8bc2d0323d,0xb4266482e7102e,0x38060bc2e0b82e,0xb80e0380e01811,0xb8060182d0b82d,0x182e04c2d0b82d,0x180e038110e406,0xb80e0380e0b406,0x3806f3dc20382e,0x3806018110180e,0xb82e0b82d0442e,0xb5fc64e3ed1d25,0x2242d37cdf0b648,0xb42d0b42d0380e,0x182e0182e04c13,0x7182ed202e06c1b,0xb5fd0324e0302e,0xb8df0bc2e0002e,0x38060b8060024f,0x18060b80e0b82e,0x2e044000b82e,0x3c8390b42e]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_41 : List (List Nat) := [[w23,w212,w253,w289,w380,w421,w443,w455],[w23,w212,w253,w289,w380,w443,w455],[w16,w212,w253,w289,w357,w380,w443],[w19,w212,w253,w289,w357,w380,w443],[w19,w212,w289,w357,w380,w443],[w212,w253,w289,w358,w380,w421,w443],[w202,w212,w253,w289,w357,w380,w443],[w212,w247,w253,w289,w357,w380,w443],[w2,w185,w212,w253,w289,w357,w380,w443],[w185,w212,w253,w289,w380,w443,w455],[w37,w212,w253,w289,w357,w380,w443],[w59,w182,w212,w253,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_41 : LevelN true n92_T 7 n92_d7_41 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0xb82e8c4060180e,0xdf9400c03190,0x18060380e37c00,0xb82e0001104400,0xb5fe71ea8d2526,0x14052242d0b649,0x4000000100000,0x18050180401006,0x38080200e01406,0x3c0f0000900804,0xc030000003c0f,0x80101c070701c,0x10010040100801,0x10000102801,0x102c0102001,0x4020080100001,0x10280102801,0x2c0102c0100001,0x100001,0x28010080100801,0x10000102801,0x102c0102c01,0x80a0080f00001,0x80f008520088d,0x853008000080b,0x280f0280f0280f,0x280f028000280b,0x14c0003c0b02c0f,0x2c000001c2341c,0x20030100302c0f,0xc0300c0401003,0x2004028040100a,0xb8040100401026,0xb8050100401404,0x80b80402005,0x404010040b804,0x100400c0100003,0x1c030180301402,0x24020000202008,0x20040100302803,0x41c0700300008,0x8010080100802,0x4040040100402,0x400004000040a,0x4000040b00408,0x4010200101000,0x818280000000000,0x840e0380300c0f,0x400fe0182100000,0xe0300c01806,0x18069440004c13,0x780e03ad14d3d4,0x84218407f83c7f,0x7c1f94c1204812,0x4000000100000,0x18050180401006,0x38080200e01406,0x900808,0xc01c0c0301685a,0xc0300c03001c07,0x9c8100c0316830,0x1685a03c060380e,0x1685a204810781e,0xc026]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_42 : List (List Nat) := [[w212,w253,w289,w309,w380,w443,w455],[w59,w210,w212,w253,w289,w380,w443,w455],[w59,w157,w212,w253,w289,w380,w443,w455],[w59,w110,w212,w253,w380,w443,w455],[w59,w83,w212,w253,w289,w380,w443,w455],[w45,w212,w253,w289,w305,w357,w380,w443],[w212,w253,w289,w305,w357,w380,w443],[w14,w94,w212,w253,w289,w357,w380,w443],[w45,w212,w253,w289,w380,w443,w455],[w56,w212,w289,w380,w443,w455],[w85,w212,w253,w289,w380,w443],[w212,w253,w289,w347,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_42 : LevelN true n92_T 7 n92_d7_42 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x72c0e0300e03a51,0x842103a543701e,0x2240e0000e00021,0x380e0b40603806,0x380e01806f5c0e,0x380e0001103800,0x95806038320380e,0x95c2ff5813f4c06,0x6c270ba58d2c06,0x30069680696482,0x188209c1101a5b,0x182f01bd501806,0xd2c060180604c2d,0x18060440603806,0xbc069648209806,0x18060442f0182f,0x9540e0b42d0180e,0x3c060100f0180e,0x100400e451a40f,0x100403c0400c04,0x10010100a01002,0x14040100402801,0x100503c0403c04,0x10080100e01005,0x14260100901000,0x3c0803c0e,0x98060840000021,0x380c0300e01826,0x300c0740c0001c,0xb81d0180607400,0x70000700e0382e,0x84120741d0001d,0x48120481204826,0x2e0002100021,0x120000e00021,0x550000000000,0xb8260982e0000e,0x7000038120480e,0x38550005515455,0x382e0b80e1540e,0x382e0002e15400,0xe048001540e,0x48120380e0380e,0x6c0e06c0e06c12,0x6c0e06c0e00000,0xe0380e0380e,0x84000341b0300e,0x98910b82100000,0xe06c1b0382e,0xb80004c1304c1c,0x120380008400,0x841b,0x381b0981b03800,0xb81300012,0xc000480e04c1b,0x4020100400c04,0x1c040100a00404,0x1404014041dc04,0x40200401c04,0x51dc0403c04]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_43 : List (List Nat) := [[w179,w212,w253,w289,w357,w380,w443],[w205,w212,w253,w289,w343,w357,w380,w443],[w212,w253,w289,w343,w357,w380,w443],[w40,w206,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w383,w413,w443],[w40,w212,w253,w289,w357,w383,w443],[w212,w218,w253,w289,w361,w380,w443],[w182,w212,w226,w253,w289,w357,w380,w443],[w182,w212,w253,w289,w362,w380,w443],[w182,w212,w253,w266,w289,w380,w443],[w165,w182,w212,w253,w289,w357,w380,w443],[w147,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_43 : LevelN true n92_T 7 n92_d7_43 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x40000c0101004,0xc050080401003,0xc080200600c06,0x100400c6c00c00,0xc43101c0300c59,0xc0400c060100f,0x4040040201004,0x1404014040100a,0x40200403804,0x38051dc0404c04,0x200fbb3de0500f,0x1c080200801c0f,0x180b0200802c08,0x6c7903c0f02008,0x201b1e40602008,0x200804c081e408,0x201402c0802007,0x3c08023df02c08,0x200f01808022ee,0x20080201b02006,0x1c080201d02013,0x3c0f0200802c08,0x2c080201b0741d,0x200706c2601c07,0x2c0701c0001c08,0x98070180700007,0x1c070180706c07,0x480001c0702008,0x300704c1301c07,0xc01000030040d,0x30000300801,0xc0a0100400c30,0xc040100300c00,0xc0e00c0600c05,0xc030000300c1e,0x10030280304c13,0xc1e00c0301404,0xc2600c0307000,0xc03100c0309803,0xc0000c0a01004,0x100300c3000c05,0xc1b00c3900c04,0xc0a00c3000c00,0x7803010040c003,0xc03100c3000c00,0x403000000c003,0x8010080100c03,0x28010100100401,0x20010140101801,0x10240101c01,0x4f60045600801,0x15c57]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_44 : List (List Nat) := [[w212,w253,w289,w338,w357,w380,w443],[w36,w182,w212,w253,w289,w357,w380,w443],[w182,w212,w253,w289,w380,w443,w455],[w8,w182,w212,w253,w289,w380,w443],[w212,w226,w253,w289,w362,w380,w443],[w124,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w351,w357,w380,w443],[w143,w210,w212,w289,w357,w380,w443],[w143,w212,w289,w357,w380,w443],[w210,w212,w253,w289,w346,w357,w380,w443],[w212,w253,w289,w346,w357,w380,w443],[w42,w210,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_44 : LevelN true n92_T 7 n92_d7_44 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x8040100301003,0x10040280101001,0x10070100501005,0x10090100001008,0xc080780e01426,0x590000000c03,0x181304c0616400,0x300381e0780e,0x44000300c0c40c,0x98591641101806,0x70000701e07826,0x164590c43100031,0x70310c0300981e,0xc0050c0050c030,0xc4300c030,0x140d1640000059,0xe41b06c3903405,0x164590000d03400,0x788f01405,0xc0a0c01e16430,0x3e40000c0300c00,0x28040100a01004,0xa0000a0000a,0xa0000a0000a,0x28000000a01004,0x401000000000a,0x4020080200801,0x2010040001c,0x20080000200002,0x4020000200002,0x1c020000100802,0x100400c0000002,0x4010040300c02,0x14010040a00404,0x400e0100401404,0x10000100801004,0x254170000001000,0x94622282509410,0x8c230280a08c25,0x88a0946209462,0x94250900b02c24,0x228250948a00823,0x94620946209425,0x8010080109425,0x94010280102801,0x2c0102c0108c01,0x8230940109401,0x825008230080a,0x8250080b00824,0x28230282300825,0x28230280b02823,0x900b02c2302823,0x942508c2509423,0x283602c2402c24,0x30151d40601027,0x8040100301003,0x10040280101001,0x10050102701027,0x10080100e01005,0x14770101101000,0x9fe1f80170380e,0x209302c4109c15,40]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_45 : List (List Nat) := [[w180,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w312,w357,w380,w443],[w143,w210,w212,w289,w380,w443,w455],[w143,w212,w289,w380,w443,w455],[w177,w210,w212,w253,w289,w380,w443,w455],[w210,w212,w253,w289,w346,w380,w443,w455],[w212,w253,w289,w346,w380,w443,w455],[w42,w210,w212,w253,w289,w380,w443,w455],[w152,w210,w212,w253,w289,w380,w443,w455],[w83,w210,w212,w253,w289,w380,w443],[w212,w253,w289,w330,w380,w443,w455],[w44,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_45 : LevelN true n92_T 7 n92_d7_45 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x40000c0101004,0xc050080401003,0xc080200600c06,0x100400c0600c00,0xc0060180300c06,0x8040100300c04,0xc0300c0300c03,0x2801010010100a,0x2004010040280a,0x10060100501005,0x10110100001008,0x9495254170140e,0x942522a6009425,0xf8e64f966298425,0x800257ffe698fe4,0x2288a0942509425,0x9425094257fc8a,0xf9c25228250948a,0x228250942599425,0x9a7ea99e660948a,0x948afae68fa7e8,0x948a9a82509425,0x22b612292809425,0x80025229df22aaa,0x22825228250948a,0xf665791a3322825,0x94250942509425,0x94250942509425,0x94250942509425,0xaa7ed05c6e1b825,0x442701a6c9842f,0x1b5c9b2620d831,0x9c0cfbc7701601,0x3013d512903013,0x361de0101806,0xf6bb7d706e00036,0x91c0e1dc771dc77,0x440c0026f03a6e,0x180c0001104427,0x380e0140503006,0x1075e9cbf3fc817,0x741b6867376a63,0x4c0c04ff79d077,0x9ff501a640bc0c,0x300c03bf827c11,0x380c0300e0380c,0x4c139267705c17,0x224170380e09c13,0x9da6d03a6522421,0x5c1b0a0128080e,0x4c13809e04a817,0xf6e4805c1704c13,0x18060300c04c13,0x300c0300c0300c,0x610006118461,0x1b86e96fcc0300c,0x440003a7892c0e,0x1b8060186e00011,0x210380e01405,0x1b649e40608400,0x4c000380c03006,0x74060181d00013,0x741d0741e0380e,0x481204a4c08412,0x4812]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7_46 : List (List Nat) := [[w55,w212,w289,w380,w443,w455],[w212,w253,w289,w380,w418,w443,w455],[w42,w83,w212,w253,w289,w380,w443,w455],[w30,w83,w212,w253,w289,w380,w443,w455],[w180,w212,w253,w289,w380,w443,w455],[w58,w83,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w312,w380,w443,w455],[w23,w83,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_46 : LevelN true n92_T 7 n92_d7_46 :=
  levelStep_fast (nl := 386) (nx := n92_x6) (hintWords 1024 6 [0x842e0842108421,0x38120480e0b821,0x38551545515455,0xbb655102e1540e,0x39e6048120480e,0x154551545507855,0xb80e1540e03855,0x1542e1542e0382e,0x480e1540e0382e,0x380e0380e0480e,0xbb660b81204812,0x780cd900c0b9e7,0x3800084000b82d,0xb82d0b80e0380e,0x60182e0382d,0x18060b8000b811,0x9e821030050142d,0x380e774799f27b,0x393f078120741d,0x186e0180e,0x18060180601859,0x18130000e01bff,0x18060180601800,0x18060183180c06,0xb4060c00693459,0x180e9542d9f821,0x300e03a7f7bec8,0x3a77372047a00e,0xe000e2388e2,0x380e0382d2240e,0x380e018060380e,0x180e0001103800,0x18060140503806,0xe0382e]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7 : List (List Nat) := (((((n92_d7_0 ++ n92_d7_1) ++ (n92_d7_2 ++ (n92_d7_3 ++ n92_d7_4))) ++ ((n92_d7_5 ++ (n92_d7_6 ++ n92_d7_7)) ++ (n92_d7_8 ++ (n92_d7_9 ++ n92_d7_10)))) ++ (((n92_d7_11 ++ (n92_d7_12 ++ n92_d7_13)) ++ (n92_d7_14 ++ (n92_d7_15 ++ n92_d7_16))) ++ ((n92_d7_17 ++ (n92_d7_18 ++ n92_d7_19)) ++ (n92_d7_20 ++ (n92_d7_21 ++ n92_d7_22))))) ++ ((((n92_d7_23 ++ (n92_d7_24 ++ n92_d7_25)) ++ (n92_d7_26 ++ (n92_d7_27 ++ n92_d7_28))) ++ ((n92_d7_29 ++ (n92_d7_30 ++ n92_d7_31)) ++ (n92_d7_32 ++ (n92_d7_33 ++ n92_d7_34)))) ++ (((n92_d7_35 ++ (n92_d7_36 ++ n92_d7_37)) ++ (n92_d7_38 ++ (n92_d7_39 ++ n92_d7_40))) ++ ((n92_d7_41 ++ (n92_d7_42 ++ n92_d7_43)) ++ (n92_d7_44 ++ (n92_d7_45 ++ n92_d7_46))))))
theorem n92_l7 : LevelN true n92_T 7 n92_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n92_l7_0 n92_l7_1) (LevelN_append n92_l7_2 (LevelN_append n92_l7_3 n92_l7_4))) (LevelN_append (LevelN_append n92_l7_5 (LevelN_append n92_l7_6 n92_l7_7)) (LevelN_append n92_l7_8 (LevelN_append n92_l7_9 n92_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n92_l7_11 (LevelN_append n92_l7_12 n92_l7_13)) (LevelN_append n92_l7_14 (LevelN_append n92_l7_15 n92_l7_16))) (LevelN_append (LevelN_append n92_l7_17 (LevelN_append n92_l7_18 n92_l7_19)) (LevelN_append n92_l7_20 (LevelN_append n92_l7_21 n92_l7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n92_l7_23 (LevelN_append n92_l7_24 n92_l7_25)) (LevelN_append n92_l7_26 (LevelN_append n92_l7_27 n92_l7_28))) (LevelN_append (LevelN_append n92_l7_29 (LevelN_append n92_l7_30 n92_l7_31)) (LevelN_append n92_l7_32 (LevelN_append n92_l7_33 n92_l7_34)))) (LevelN_append (LevelN_append (LevelN_append n92_l7_35 (LevelN_append n92_l7_36 n92_l7_37)) (LevelN_append n92_l7_38 (LevelN_append n92_l7_39 n92_l7_40))) (LevelN_append (LevelN_append n92_l7_41 (LevelN_append n92_l7_42 n92_l7_43)) (LevelN_append n92_l7_44 (LevelN_append n92_l7_45 n92_l7_46))))))
def n92_x7 := toC16 n92_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len7 : 560 = n92_d7.length := by decide +kernel
def n92_d8_0 : List (List Nat) := [[w168,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443],[w204,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w380,w421,w443],[w78,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w380,w443,w455],[w8,w212,w253,w289,w380,w443],[w212,w253,w289,w333,w357,w380,w443],[w32,w168,w212,w253,w289,w357,w380,w443],[w32,w212,w253,w289,w357,w380,w443],[w167,w168,w212,w253,w289,w357,w380,w443],[w167,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_0 : LevelN true n92_T 8 n92_d8_0 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 1024 6 [0x24090040904002,0x50010400a03c01,0x4010044010400a,0x3c010401005401,0x400b058010400b,0x4c010401005c01,0x8090240204010,0x28020240900410,0x24020240202402,0x24020240202c02,0x50010400a00402,0x410004100040a,0x40b058010400b,0x600a0601000410,0x600a02c0a0600a,0x2c0b0600a0600a,0x5c1805c1a06019,0x1c0b0640b0641a,0x400b058080240f,0x3c080580b04008,0x3c0f400083fcfe,0x48080481b04408,0x2009024080441b,0x7813020130741c,0x24070240702c1c,0x240706c0702407,0x1c090200f01c07,0x1c0901c0902409,0x400b0400b0400b,0x20080480b06c0b,0x400b0400b02c16,0x200f06c0f07c1b,0x740f0480f02101,0x6c080201b0780f,0x481206d020481b,0x4c090200f0200f,0x40170001700009,0x5c1c0001000014,0x260700f00103,0x4c110000f09c1c,0x9c130001504c15,0x700f0001104413,0xf0a01c0001e,0x24000000902409,0x24090240902409,0x24090240902409,0x130240902409,0x9c000a40009c09,0xa8000a00004c00,0x4c000001700000,0x9c2709c2709c00,0x4c130002809c26,0x9c2809c1c00027,0x4101304c1300028,0x4c0004c0004c27,0xc0a070000a013,0x100403c0300c14,0xc1100c0500f31,0xd010200803c07,0x400040240403c03,0xc2d00c2602403,0x440a028040100a,0x2c080200a0140a,0x50040400403c0a,0x500a0b40a0400a,0x3c0f0100501005,0x3c0403c080440f,0x100f03c0f03c04,0x20080141e0100f,0x10110100f0141b,0x414110140f01411,0x3c0f0201104405,0x980803c0803c0f,0x3c0f04c0403c0f,0x24070700807004,0x5808cd80702408,0x580b040080400b,0x70080981c03c08,0x541b0440803c0f,0x481b0480805412,0x1204c0804411,0x1c0001c0b03c0f,0x1c1b01c2601c0f,0x1c080200701c12,0x1c1304c0707000,0xb0000b0000b,0x20080480b0000b,0xb0000b02c16,0x200f06c0f0c81b,0x4c000480f02026,0x6c080201b0000f,0x1206c1304800,0x3c0f04c0803c00,0x440c0bc0c05c12,0x4080c0480ccc80c,0x4c130310404c0c,0x440c04c0c04c0c,0x842f048110bc2f,0x4c1304c1304c12,0x45050441304c13,0x44130441304412,0x48130481304413,0x44130481304813,0x440d0341104411,0x44110441104411,0x44110441104411,0xcc0d05c1304411,0x480d0440d0440d,0x4c0d04c0d0480d,0x4811044110440d,0x4c1304c1204812,0x44110441104413,0x48120481104411,0xc030400302812,0xc030400401010,0xc100100901010,0x40030400301409,0x40030400304003,0x40040101002803,0x1010010090280a,0x28100281002809,0x28100281002805,0x40140101002810,0x10180100501005,0x10180101801018,0x54050400404405,0x400403c1004004,0x70100400441c10,0x400404c1004004,0xd8050d4050d005,0xd8350d90901508,0x40f0040142835,0x73b0040105802,0x43b0040a0040a,0x41a0040b00418,0x401004020073c,0x4100040a0040a,0x410020010041b,0x4001040010400b,0x40a0040100402,0x58024390d00407,0x3c010590f00416,0x3c0a444014400a,0x54010541b04401,0x410040080441b,0x44813004131041c,0x10001008020041c,0x1080206c0202802,0x44c020200801c02,0x40a0040210402,0x41b004100040a,0x4100040b00408,0x640a1000a06c10,0x1000a1000a02008,0x6c1b0200806c0a,0x64414541b45041,0x4c010040806408,0x458010041700801,0x4010280102801,0x5c18004011143b,0x400102c0102c01,0x28010040100801,0x40010400102801,0x400102c0102c01,0x8100000100410,0x2c010280100401,0x5c170081705c01,0x3c0140c1707001,0x3c0a070010980a,0x54150703b04401,0x441105c1a05401,0x70010780b03c01,0x4100400003c0b,0x28020a40100802,0xa8020ec0206802,0x68020000202c02,0x40a0040a00402,0x40b0040000400,0x6800004000040b,0x2c0a0a40a0a40a,0x680a0680a0000a,0x5c1a0002a02c0b,0x680b0000005c1a,11]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_1 : List (List Nat) := [[w164,w212,w253,w289,w357,w380,w443],[w43,w168,w212,w253,w289,w357,w380,w443],[w168,w204,w212,w253,w289,w357,w380,w443],[w168,w212,w289,w354,w357,w380,w443],[w54,w168,w212,w289,w357,w380,w443],[w168,w212,w253,w289,w357,w380,w421,w443],[w78,w168,w212,w253,w289,w357,w380,w443],[w168,w212,w253,w289,w380,w443,w455],[w8,w168,w212,w253,w289,w380,w443],[w212,w253,w257,w357,w380,w443],[w57,w212,w253,w289,w357,w443],[w212,w253,w259,w289,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_1 : LevelN true n92_T 8 n92_d8_1 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 1024 6 [0x24000244604000,0x40000240004010,0x40000240004000,0x3c100400009810,0x54150401004000,0x44110401004000,0x40000781004000,0x40170400003c10,0x40460404600000,0x40460404604046,0x118100004604046,0x40000400004010,0x40000400004000,0x100000004000,0x11c3b0680004000,0x4811c2611c1a,0x683b068000681a,0x5c1a05c1a00048,0x20000681a00000,0x201002c0b05801,0x2c0f0040b0400b,0x2c1002c0b00409,0x280a02f3b0040b,0x81802c3b02c18,0x2f4702c1a02c02,0x2c1002c0701c09,0x2c1b02c1002c10,0x2c0b020100200b,0x1c1002c1002c10,0x80202c0702c0b,0x8070080b0400b,0x12d190580b46007,0x40100401700001,0x40000401304c01,0x40270240900000,0x40150402704343,0x40000411304028,0x40000401304010,0x4010040010241a,0x28184580146810,0x1143b46c180600a,0x2c1905c1805c3b,0x9008020640b,0x24020241a02400,0x47010d30100081a,0x5c17d341700802,0x411d05c1705d1e,0xc0303c0a04010,0x28100400a0400a,0x28101340a04010,0x40100281002810,0xc0300c101380a,0xc030240300c03,0x40030400304009,0x40030400304003,0xc180401400c03,0xc1800c1800c18,0xc1000c1800c18,0x40030401000c10,0x400347c1604010,0x60160600304003,0x5c1805c1706016,0x4160581605817,0x24010240904801,0x24160080103c01,0x28010580202401,0x58010292000416,0x4100400706401,0x50140081600416,0x40010280102801,0x3c010405400454,0x3c1002c0104007,0x40550045504001,0x8190080a00814,0x1c020580700845,0x8170091c00918,0x50190281402819,0x28140281401c07,0x640701c1902814,0x5d220652105c19,0x48c070640705819,0x100a00c030500a,0x140a1600a02804,0x280102c080200a,0x1001040040280f,0xb40a0400a02911,0xc0a028030980a,0x92402c1602814,0x1c0700c030080a,0xc010400302801,0x281402c0a02920,0x600a0500a0280a,0x2d264943b0280a,0x680a49c0b0580a,0x2c0b070010200a,0x40b0400b02010,0x8090080b02f58,0x2c0b0075ad640b,0x2c180280a02c01,0x600b02c450ec0b,0x2c1902c0b02c17,0x2d0a02c0701c00,0x2c1b02c1502c0f,0x2c1302c0b02008,0x4740702c0b01c00,0x2c0702c0b05817,0x5c170580b48c07,0xbc370680b02c0b,0x442f0300c0302f,0x4437d133d42037,0x4510dce03704821,0x4c3705c1704837,0x5c1705c3704c1a,0x5c3704c1a04c37,0x302f0dc2f0300c,0x840cd240c0bc0c,0x311e05c0c4640c,0x301705c0c05c1a,0x5c370bc170301a,0x5c3708437d442f,0x683705c3748421,0xdc1a0dc1705c37,0xbc210bd250bc17,0x681a0bc170681a,0x84170681a08417,0x5c17068170681a,0x443805c3804418,0x5c0d0341805c17,0x601805c380e018,0x64180641806018,0xcc330e01705c1a,0xe0110600d0340d,0x64110e345cf909,0xe11543b390e012,0x68130e01705c12,0xcc0d034170e013,0x34180340d0cc38,0x344b034190344b,0xe0180341a03417,0xe0190e3520cc17,0xe0170e1220f417,0x6418498180e01a,0x681905c1806818,0x24090240905c19,0x24090240902409,0x24090240902409,0x400f0240902409,0x40110401104011,0x4014040140400f,0x440f0440f04014,0x440f03c0f03c0f,0x3c110440f0440f,0x44110441704411,0x24090580f0580f,0x50100401402409,0x58160501405014,0x58160581605816,0x24090240902409,0x24090240902409,0x24090240902409,0x40140401404014,0x40140401705014,0x50140401705014,0x50140501405014,0x5c1705c1705c17,0x24090240902409,0x24090240902409,0x24090240902409,0x44110401102409,0x40110401104011,0x40130401204012,0x44110441104013,0x44110441104411,0x44110441104413,0x44110441104411,0x481204812]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_2 : List (List Nat) := [[w89,w212,w253,w289,w380,w443],[w212,w253,w262,w289,w357,w380],[w5,w212,w253,w289,w357,w380],[w212,w253,w289,w317,w357,w380,w443],[w212,w224,w253,w289,w357,w380,w443],[w142,w212,w289,w357,w380,w443,w453],[w4,w142,w212,w289,w357,w380,w443],[w142,w212,w253,w289,w357,w380,w421,w443],[w78,w142,w212,w253,w289,w357,w380,w443],[w142,w212,w253,w289,w380,w443,w455],[w212,w253,w289,w336,w357,w380,w443],[w162,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_2 : LevelN true n92_T 8 n92_d8_2 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 1024 6 [0x40140240902409,0x50140501405010,0x54150581605816,0x24090541305413,0x24090240902409,0x24090240902409,0x40140401402409,0x40140401404014,0x50140501404014,0x58160501405014,0x24090240905816,0x24090240902409,0x24090240902409,0x40140240902409,0x40140401705014,0x40140401404014,0x50140401404014,0x5c1705c1705014,0x58160581605c17,0x50140501405014,0x58160581605014,0x40130240902409,0x4c1304c1304c10,0x4c1304c1304c13,0x240904c1304c13,0x24090240902409,0x24090240902409,0x40140401402409,0x40140401304013,0x4c1304c1304014,0x4c130501405014,0x24030240a04c13,0x10090100300c09,0x24040240302403,0xc050240302404,0xc0900c0900c09,0x500a00c0900c09,0x500a0281401004,0x400a0500404004,0x144b028140400a,0x400a0400a0400a,0x24040412b02814,0x170040140401409,0x170040505cd7004,0x10110140417004,0x174110101501415,0x112f4b92d0100f,0x184130101c4c00f,0x14600141c01013,0x12c054c4610145d,0x1321746117461,0x90240902409,0x24090000002409,0x24090240902409,0x90240902409,0x90000902409,0x40000402500017,0x3c0040c1707000,0x3c29070000981c,0x54150706204400,0x441105c2505400,0x70000781c03c00,0xa4090240003c2a,0x18800094000a400,0xa8000a800,0x94170002500017,0xa4250a46209400,0x5c250002a0a426,0x94620941c00025,0x4cc1705c250002a,0x940005c0005c25,0xf03c0700009417,0xf03c0503c0f03c,0xf03c0f03c0f03c,0xf03c0f03c0583c,0xf0250f03c0f03c,0xf03c0f03c0403c,0xf03c0f03c0f03c,0xf03c0f03c0f03c,0xf03c0f03c0f03c,0x50140942509425,0x94250942505014,0x40100401004010,0x94250942509425,0x40100942509425,0x94250941004010,0x40100401009425,0x4100881004010,0x880140c2209401,0x88020880108801,0x28010882500801,0x4250940102801,0x2c0102c0109425,0x88220083c04010,0x28220052b02801,0x2c010880108801,0x880102c220075b,0x94220880108822,0x8220080a00822,0x80b0082200822,0x8220880208822,0x28140282502825,0x2825028250280b,0x94250940b02c25,0x2c250942509425,0x280300c0302c25,0xc04d700400c03,0x14031600303c03,0xc084b00800c03,0xc0900c0103c07,0xc09010014b404,0x98030b40303c03,0xc030280300c03,0x8030080300c03,0xd3400c0102814,0x28140400302801,0xc0300c1401c03,0xc031700305003,0x580301c674d462,0x2003094034d807,0x213701c0702401,0x1c090040707007,0x1c070080900807,0x1c1002c0700768,0xc0301f6900407,0x1c451880701c5c,0x1c0701c1717007,0x1c0b01c0701c69,0x1c1501c0f01d32,0x1c070200801c1b,0x701c1304c07,0x1c0b01c0701c1c,0x940702c0b05807,0x1c1705c1601c0b,0x300c0302501c07,0x300c030170300c,0x30110300c03131,0x300c033610300c,0x4c0c0300c03012,0x5c0c0300c03013,0x30130300c03133,0x300c030170300c,0x300c0bc0c0300c,0x300c0300c0300c,0x300c0300c0300c,0x300c0300c05c0c,0xdc210dc2f0dc2f,0x94250dc170dc21,0x94250dc170dc25,0x842f4d42f0dc25,0x942f05c250942f,0x5c250942105c25,0x342505c2509421,0xc031a80302817,0xc03da8040100f,0xd00010090100f,0x1c030480301409,0x4ec030780301c03,0x280a0100402803,0x2816010100100f,0x28050281202810,0x286a0280f01c07,0x100503c0f0106a,0x1c0403c0f01005,0x3c0403c0f03c04,0x480403c0507804,0x24070440403c05,0x240403c0703c04,0x3c0f04c0403c0f,0x3c0701c0507004,0x48120153c04805,0x700701c0f01c0f,0xcd8070240702407,0x40070400005807,0x981c03c0705800,0x440703c0f07007,0x48070541207012,0x24070441104812,0x24070480704807,0x70580f03c00,0x48070980703c07,0x1c0701c0704807,0x4f46b01c1c00007,0x48000580003c07,0x1c1203c0004800,0x5807,0x3c1203c1203c00,0x1203c0709807,0x1c0703c0003c6b,0x4812070120000f,0x3c0f01c0f00000,7]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_3 : List (List Nat) := [[w43,w178,w212,w253,w289,w357,w380,w443],[w3,w178,w212,w253,w289,w357,w380,w443],[w178,w212,w253,w357,w380,w421,w443],[w178,w212,w253,w289,w380,w443,w455],[w178,w212,w253,w289,w357,w380,w443,w456],[w212,w237,w253,w289,w357,w380,w443],[w212,w225,w253,w289,w357,w380,w412,w443],[w54,w212,w253,w289,w348,w357,w380,w443],[w212,w252,w253,w289,w348,w357,w380,w443],[w4,w212,w253,w289,w348,w357,w380,w443],[w212,w253,w289,w348,w357,w380,w421,w443],[w59,w212,w253,w289,w357,w380,w412,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_3 : LevelN true n92_T 8 n92_d8_3 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 1024 6 [0x48030480f01808,0x3c0603d0000c08,0x10010040400240f,0x3c034fc034f806,0x44060181103c06,0x98310c42600c03,0x2c100400b0240f,0x6c0f07c1b01c07,0xc084e80800c0f,0x780f0740f0480f,0xc0f01c0f02407,0x1000f5000902403,0x1d4101c031000f,0x3c060c01f50803,0x4c0304d0600c31,0xc4090c40f01830,0xc310185a04010,0x440f0183000d43,0xc54403c1101806,0xc0090c00300c0f,0xc0090245a04010,0xc36b0c0300c030,0xc01304c030c06c,0x240916b6d0c403,0x500090243002409,0x168300240300c31,0xc030c1450c45a,0xc4300c1460c430,0xc0fcc40f00c26,0xc0f00c0f00c0f,0x1c030440f03c0f,0x3c0f00c0f00c0f,0x780303c0303c0f,0xc1100c1400c14,0x1c0303c0700c11,0xc0900c0300d41,0xd4500c2602403,0x1c0f0441104411,0xc0303c0f03c07,0x50140501403c14,0xc0f03c0701c0f,0x45470441103c03,0x3c0f03c0704411,0x3c2601c0f01c0f,0xcc8110440303c03,0x44060bc1104406,0x180c030060bc11,0xb81101b6c0b811,0x18130441101812,0x18110181c04411,0xbf780181101813,0x440c0300c0bc0c,0x302e0300604411,0xc40c0982603142,0x30060194903146,0x182f0441104406,0xc42f0b82f0bc2e,0xbc060182f0bc31,0xb811019470b806,0x44060440604406,0xc42ede80601806,0x52c060182e0982e,0x2c6e03c1104411,0x6c0701c0b03c70,0x200803c1b03c71,0x183103c1303c0f,0x18130200303c0f,0x1c1e0c40303c08,0x530310980703c0f,0x1c07003c030c403,0x180701c100c410,0x44710c40301803,0x3c0f03c0604406,0x40f03c3103c31,0x4090080900809,0x4020240200409,0x240a0080902409,0x24020240202402,0x24020240202c02,0x3c010240900402,0x400a050010400a,0x54010401004401,0x400b03c0104010,0x70010400b53401,0x401004c0104010,0x28140041002801,0x2c010400104001,0x400102d4e00410,0x28180281804001,0x28180280b02818,0xd40b02c1802818,0xd84b0614f0d818,0x80202c3502c35,0x2c020080200802,0x8020080200802,0xe0073008021c802,0x20020481b00802,0x80f0080102c08,0x8090200102408,0x78021e402e0402,0x8010080200c02,0x80602c0b00801,0xe0802028020080f,0x180200811e0c0f,0x8260080b1cd54,0x802008020087a,0x28040100200802,0x24040094d00801,0x58020080901001,0x1c02014020d402,0x8020d4021dc02,0x8020080202802,0x94e0080100802,0x8100500200801,0x81001c0200802,0x81b01c0a0080a,0x201201c0200854,0x81e0095502002,0x1c351295600855,0x28020080200802,0x8020080200802,0x28040100200802,0x24040081c00801,0x5c020080901001,0x80255c7500802,0x3c0201c0204405,0x8010080111802,0x80a0080204002,0x87c008150087b,0x81c000020080b,0xd8360081304c02,0x8020080200802,0x8010280401002,0x10010240400813,0x1dc025600200809,0x3c0201c0201402,0x2802008020f002,0x8020080200802,0x8802008010080a,0x8100082200801,0x80a0400200802,0x87e008770087d,0x959000020080b,0x1dc770081304c02,0x10030100401003,0x100f0100300c03,0x100a0240400804,0x28040100202804,0x44070133101004,0x100f0100401004,0x1c040100501005,0x115a020040100f,0x24040100f01004,0x24040110001004,0x10050102d01026,0x10070155b01404,0x100f0100f01c0f,0x20080240202008,0x80802c08e3007,0x6c0806c0820008,0x200f0200802008,0x20090200802408,0x78081e408cbc08,0x20080200701c07,0x200b0200b02007,0x20030200802c08,0x3c080200f02006,0x6c080780f57408,0x6d5e018080201b,0x202603c0802008,0x2082]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_4 : List (List Nat) := [[w212,w253,w289,w348,w357,w380,w443,w454],[w78,w212,w253,w289,w357,w380,w412,w443],[w71,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w339,w357,w380,w443],[w212,w253,w289,w348,w380,w443,w455],[w212,w253,w285,w289,w357,w380,w412,w443],[w212,w253,w289,w348,w357,w380,w443,w456],[w6,w212,w253,w289,w357,w380,w412,w443],[w78,w212,w253,w289,w348,w357,w380,w443],[w32,w43,w212,w253,w289,w357,w380,w443],[w43,w212,w243,w253,w289,w357,w380,w443],[w212,w232,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_4 : LevelN true n92_T 8 n92_d8_4 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 1024 6 [0xc040101101003,0x980400c0300c04,0x28090100201004,0x10040080a01004,0x1004044040100a,0x14040100401011,0x57c0403c0401404,0x10040987701004,0x98040100404c13,0x4c040100901004,0x14051dc0901004,0x100403c0501004,0x8080200417c07,0x239001c0802009,0x2003020020200b,0x239106c080200f,0x20080201206c08,0x20090200807008,0x20130200802408,0x1c080200801c69,0x2c0802c0701c08,0x3c120200b02008,0x6c1b0239202008,0x201b0781b02008,0x20120200802008,0x4c130200807000,0x200901c0902008,0x2d4d0200901c09,0x239302c1002010,0x3d00020ff5900f,0x201506c110200f,0x24090201106c15,0x4c0804d6507008,0x1c0901c0b07166,0x1c090240702409,0x200701c0901c1b,0x1c090240702009,0x400b0400b01c09,0x5480b06c0b0400b,0x400b02d5502008,0x6c0f07c1b0400b,0xe340f0215a0200f,0x201b5880f57c0f,0x6d6712c1b06c08,0x200f0200f12c4b,0x24090240000009,0x24090240002409,0x24090240002409,0x24090240902409,0x24000240902400,0x70000002900027,0xe60000501c04000,0x2704000e641c,0x1e0001e00075,0x1590000007000,0x3c270981c03c00,0x9c2709c2707000,0x1dc000982709827,0x44000700009c26,0x54000541507075,0x3c000441112c27,0x3c1c070000781c,0x9c7509c0902400,0x5a81c12c7700075,0x1dc0012c0012c27,0x300c070001dc1e,0x30110300c0300c,0x300c0300c0300c,0x300c0300c0300c,0x300c0300c0300c,0xdc2f0dc110300c,0x300c0300c53c0c,0xdd560df840bc0c,0xdc360dc770dc36,0x440ccc80c0dc77,0x44770478e0455b,0x339b0447704426,0x31670300c03012,0x316a0700c0300c,0x301304c0c0300c,0x300c0316c0300c,0x1dc770980c03013,0x456e1dc77e7426,0x88c0088c0440d,0x2308c2308c03c8c,0x3c020400f04002,0x5e1780f0439f,0x3c1b17c0f0008c,0x481b03c0fe8073,0x2300003c080200f,0x2000024082300f,0xc03e848c03c09,0x3c062300603c0f,0x181100c0f1e403,0x2300f1cc1e0188c,0x3c070001323000,0x1c0701c0701c07,0x1c0b0080700807,0x400201c021c007,0x10070100f01c6e,0x200701c7701c1b,0x1c1e1dc0701c08,0x1c0701c1304c07,0x2007024080101e,0x1dc770240701013,0x1dc071dc0701c05,0x1c8401c0701c07,0x400217c020085f,0x1cc1b2300f00810,0x5c80803c0f06c0f,0x17c060480f03c08,0x20060240817c0f,0xc03e8c5f03c09,0x17c5f17c5f03c5f,0x17c060505f17c5e,0x1e40300c0f03c06,0x1cc790185f01811,0x17c1317c7917c0f,0x1c020240201c07,0x80704002e9007,0x1c04e940401c07,0x1c1c01c080440f,0x1c090100802404,0x5dc7501c07e9807,0x1c070440501c07,0x1c0703c071a407,0x1c0b01c0701c07,0x1c2601d5300007,0x1c1501c1b09807,0x701c0802007,0x1c1304c0701c1c,0x1dc0701c0724426,0x58070201002008,0x3c085e00802c08,0x200806c0806c08,0x201e0201d02010,0x20080580b02007,0x100080280843c01,0x200806c0806c08,0x20085e40810408,0x58080200202002,0x2c0b1100b06d7a,0x200b43c0102010,0x1000a0280b0580b,0x8021100b1080b,0x1c0beac0b1040b,0x80b0580b01c12,0x5f00b0200802c02,0x6c0b24c0b03c0b,0x20020201202c02,0x780b0740b02c09,0x200202c160580b,0x2c0b0597d02002,0x80f0057f5f816,0x4090041100809,0x17001050020090b,0x180021700202802,0x6000202c0217402,0x533f0040218402,0x24010240a03c01,0x5460044010400a,0x3c010445c05401,0x3c0b60801ec40b,0x4c0104c6107001,0x41402801073b3,0x4140400102814,0x40bed40104184,0x414040010500b,0x285c0285c04186,0x285c0280b0285c,0x1740b02c5c0285c,0x18588171871845c,0x2c5d02c5d]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_5 : List (List Nat) := [[w35,w43,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w303,w357,w380,w443],[w212,w253,w289,w303,w357,w380,w443],[w12,w43,w212,w253,w289,w357,w380,w443],[w12,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w276,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w360,w380,w443],[w9,w43,w212,w253,w289,w357,w380,w443],[w39,w43,w212,w253,w289,w357,w380,w443],[w39,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443,w445],[w0,w43,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_5 : LevelN true n92_T 8 n92_d8_5 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x701040004008,0xb01002c04189,0x803602007808,0x82740200401b,0x70100780401d,0x801602005808,0x6010020c500f,0x1b0100180400f,0x831602004008,0x800e02004026,0x18c01e0200400b,0x4001403c0781b,0x18a01e02005040,0xf01eef402008,0x18f31c0140780f,0x19132000c01805,0x127884f8c9992,0x301e01c07807,0xb01602c07803,0x19632a04005810,0x333065c04008,0x19a006020cc808,0x1b12624c0d99b,0x80120200180f,0x1d03c04807803,0xa33a6700f01d,0x13f00600c20003,0x3006f3802004,0xf00802402012,0x9e00601404803,0x31fc00c07803,0xa0066800199f,0xa7a4010021a1,0x4020010d180a,0x40014040053b2,0xa0800280280a,0x400141000500f,0x400aef480004,0xf00869402bd4,0x434e03deb004,0x1a901ef600200f,0x1500804402804,0xf0220100a805,0x92c80240200f,0x40386a807804,0x1c00804cd5813,0x501e0143c005,0x1af35c014d69ac,0x836203cd800f,0xf00e02007808,0x802c02c04008,0xfe0106c805808,0x80360200d808,0x803a020cf008,0xb01001c0401e,0x401002005008,0x836603c043bd,0x80100140401b,0x87ca020da008,0x801602001808,0x30366d801808,0xa2220100780f,0x10008050081b7,0x43746e4dc00a,0x50220107fbbd,0x1100a05402015,0x1c008cbcc6808,0x1bc026010099bb,0x308000c0501c,0x500601002003,0x800e00c33803,0x1be0066f401808,0xa00801005003,0xa00a0282000a,0x4001402c04008,0x50080142000a,0x401001007804,0x500803c0200f,0x1bf00a06c04008,0xf384704029c0,0xf01e02007808,0xfe0800500a040,0xf00c0207f80f,0x1136603c0400f,0x8010004403006,0xf04c710e1826,0x1c501e01c09007,0xb01e2004000f,0xb01604005810,0x1b0100202000f,0xf01e06c0781f,0xf01e02004808,0x1e01e07407812,0x1c601003c0781f,0x1c801e71c07808,0xa50360380701f,0x1b31c0182101b,0x802406c04006,0x1b03606c0a806,0x1d03606c0d811,0x1b12606c4981b,0x1b01c01c07807,0xb02002c070a6,0x9303606c0901b,0x802406c0d80f,0x1b12602004008,0x1b0360200401b,0x801024c0d81d,0x802401c04011,0x1c901002c0400b,0x803602007808,0x803a02025808,0xb01001c04093,0x831e02005808,0x1500c02004006,0x80100480d808,0x81260200e808,0x801602003808,0x803624c09008,0x1ca00e02009808,0x802c02c04008,0x801072c05808,0xf010020e69cc,0x1cf036020041ce,0x802406c04008,0x803c020e8008,0xb01002c04007,0x804c020c8008,0x801006c0401b,0x80107440e808,0x70100200e000,0x1e01002005808,0x33603801c0d81e,0x1003802c0e008,0x1c01604004014,0x1c01e02201c02,0x1c0110101301c,0x802203c0e01c,0x1502a0700d811,0x1103806c0a808,0x3c07004011,0xe02c0e01c,0x704c01c13007,0x700e24c0381b,0x700001c04008,0xb00002c0381d,0x1600005800,0x1d50100200f00b,0x160000580b,0x2803624c4981b,0x2605002013008,0x1b0000740e800,0x1d00006c04008,0x700d81c,0xa915202014008,0x18b08224849041,0x1d15270cda191,0x81082105481d,0x13026020e881d,0xa90380740f01d,0x1d3ac2a442084,0x4100e03c03812,0x1001604005841,0xf03a03cec1d7,0x1d0360740e9d9,0xf0100200e81b,0x801002007808,0x701007004008,0xb01002c0401e,0x801e020ed008,0x801006c0401b,0x7010074041db,0x801602005808,0x1b01071004192,0x80100200d808,0x1d01004c09808,0x800e020041dc,0x1d3ba0200400b,27]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_6 : List (List Nat) := [[w43,w212,w253,w289,w357,w380,w399,w443],[w212,w253,w289,w326,w357,w380,w443],[w43,w93,w212,w253,w289,w357,w380,w443],[w43,w204,w212,w253,w289,w357,w380,w443],[w3,w43,w212,w253,w289,w357,w380,w443],[w43,w212,w225,w253,w289,w357,w380,w443],[w43,w100,w212,w253,w289,w357,w380,w443],[w43,w87,w212,w253,w289,w357,w380,w443],[w43,w212,w240,w253,w289,w357,w443],[w43,w54,w212,w253,w289,w357,w443],[w43,w212,w252,w253,w289,w357,w380,w443],[w4,w43,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_6 : LevelN true n92_T 8 n92_d8_6 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x5e44e89d,0x267ca64c133ab,0x6913a24c4989d,0x80260740e869,0x1d0100740e000,0x9d0d21a44e9dc,0x1e00e0480380f,0x1001677c0f1de,0xf03c7800800b,0x93036078079e1,0x1203c06cf101e,0x801e0780f093,0x80100200400f,0x8c0000008b808,0x118098460aa,0x110380244600f,0x901182a804800,0x8c03c2300f08c,0x1e30dc2300e000,0x4700009855000,0x3800000414,0x1000105400010,0x1e000240000aa,0xf000,0x1c01e00000000,0x900003c55009,0xaa1542a8550aa,0x2604c2a80f026,0x15409837000,0x1c1200440001c,0xaa02a0000a815,0xf0000440881c,0x1c0380000f01c,0xaa0380700000f,0x6e00024055090,0x705501c,0x40100003706e,0x802204409100,0xf00803c0780f,0x100200280480f,0x3ce008f100780a,0x502203ce2804,0x300601448090,0xf04c1b837026,0xb02004005809,0x9312606c03807,0x19e0106500781b,0x1e02403dfa808,0x701e0780e81d,0x300603c04807,0x1e782d05cf3009,0x300e7a003803,0x1c000020259e9,0x1301004809812,0x2801e00007813,0x3b000000089809,0x2704e6f4cf827,0x901209c0a815,0x1302604ceb000,0x903a0700001e,0x1002c0400f00b,0x1eb01e7a80581e,0x9303c06c0781e,0x1203612c499ec,0x83a00200f00f,0x700e0480781e,0x701202404828,0x1ed03c01c0e809,0x1f003c7bcf701e,0x4b3e20782581e,0x802601c0384b,0x6c0240480e813,0x1c0100740780f,0x1002002c0481d,0xf03a7c80780b,0xf0360740e81b,0x1d01076c0401d,0x6c00e01c0900f,0x4102004020809,0x300606f8d0030,0x90120c00e81d,0x1302604c0e81d,0x928104c0e9de,0x1d0120240486c,0x4108202403807,0x1d3e87cc0e841,0x1d3ec0740e9f5,0xf01601c0381d,0xb01603c00808,0xb3f002c041f7,0xb01600407801,0x18500202c05814,0xa3420280580b,0x601603c0300b,0xb0040080880b,0x70160980587a,0xb3cc03c039f9,0xb01602c01002,0x1f01602c0800b,0x1203602c059fa,0x83f60200580b,0x1d0160480580b,0xb01e02c0f00b,0xb0160080100b,0x1fc01e0580580f,0x1110020200f9fd,0xb0100500580b,0xb76400405814,0x101602c0080f,0x47a40100580b,0xae0160440780b,0xb0040080280b,0x7016098058af,0xb01602c20007,0x1b01610005810,0x201004805802,0x1d01602cff008,0x4008002c2000b,0xb00400805c17,0x4001e02c0580b,0xb0800080100b,0x1601600c0180b,0x8402800ff840,0x1701602c0a801,0x101605c05808,0xb00203805815,0x101602c0a00b,0x601402805bb4,0x202202c0300b,0x9301604c05802,0xb08201c0380b,0xf0161040580b,0x801002c0800b,0x930160740580b,0xb126048058b1,0xb02c02c01002,0x203602c0580b,0xb40402c0100b,0xf01e04849812,0x20200400580f,0x202002c0800b,0xf0166540780b,0x120160480580f,0x1e0161040f00b,0x20120080101e,0x200400804802,0x282c00807802,0x1e00404801012,0x1200400820802,0x240603c01016,0x1202400807812,0x1200404809002,0x202000809002,0x1000404001010,0xf02000808002,0x4101e04807812,0x2040240480f00f,0x801004809012,0x100100240a009,0x1202401c04808,0x802005805808,0xa80105f401010,0x815010004196,0x1d501006c0401b,0x83c877c04041,0x90100240b002,0x120240080b002,0x1fe0100580b008,0x1b01006c04040,0x202c0200b008,0x202c00801118,0x1b00479c01040,0x23da00821002,0x202000801041,0x202c04001010,0x160200080da02,0x4203604102802,0x400821000d840,0x1b40e1040da06,0x80f802c20a08,0x1701602c0e001,0x101605c05808,0x101602c0081c,0xb0f60280500b,0x20041ec05815,0xb00002c0980b,0x201601c20807,0xb08207805802,0xf0161040580b,0xb41224c0580b,0x80160480d80b,0x202002c05808,0xb01607405802,0x10821040b00b,0x20a01602c09808,0x801604c05801,0x20c00e01c05a0b,0xb41a02c0580b,0x1b0160740580f,0xb0160200400b,0xb0021f805810,0x101602c0a00b,0x7d01402805bb6,0x20fa02c0e80b,0x1604c05802,0x200402c05822,0xb02c074f700b,0x20501600805802,0xb03a02c0580b,0x740e816]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_7 : List (List Nat) := [[w43,w212,w253,w289,w357,w376,w380,w443],[w43,w90,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w421,w443],[w43,w212,w253,w289,w357,w421,w443],[w43,w59,w212,w253,w289,w357,w380,w443],[w43,w103,w212,w253,w289,w357,w443],[w43,w212,w253,w285,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443,w454],[w6,w43,w212,w253,w289,w357,w380,w443],[w43,w107,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443,w455],[w43,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_7 : LevelN true n92_T 8 n92_d8_7 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x140280280700e,0x3d400865c0300a,0x50220180f804,0x1101001403006,0x802a01049811,0x1102207c0a804,0x1302624c01803,0x703e24c0f893,0x300603803893,0x1001607c2000e,0xf0840480800b,0x1b03606c0781b,0x9301e03c01803,0xf0100200781f,0x812607c0e81f,0x20f00a83807806,0x601e84002808,0x140800380700f,0x533001820014,0xf00c03c029a5,0xb600a01803005,0x9302604c498b6,0xb09601c0380f,0x1b03602c08010,0x801e03c0f80f,0x1201e03c04211,0xe12603c0e80f,0x4001e0385b0b6,0xf03603c0781b,0x701007c4980f,0x801402005808,0x8008f5802008,0x80360200780f,0x801002004005,0x80120100400f,0x901002080004,0x704c02016808,0x801e02003807,0xf01001c04003,0x901001c04008,0xb0160200400b,0x801e02c04008,0x1201000c04012,0x1b03c03c0400f,0x803606c04008,0x80368480d808,0x801e02007808,0x701003c0400f,0x80160200780f,0x19900603c0400b,0x1101e71807808,0x80360200d808,0x80100240400f,0x2601002407809,0xb04c780041d7,0x14100600c20003,0x1b0067a001803,0xf00600c33803,0x900602004808,0x33e600cf780f,0xb01e00c0180b,0x21301606c05840,0xb0167f804008,0x303610005840,0x1202400c0180f,0x301e00d0a00f,0x1b0100200da15,0x21803685d0b01b,0x801e02007a19,0x801003c04008,0x820002004009,0x800e02004808,0x801002c0400b,0x6010020d380f,0x1b0100180400f,0x810402004008,0x900e02004026,0x831201c04008,0xf01002c0400b,0x80360200d808,0x803a02080808,0x801001c0381e,0x801002c04007,0x1e01e02007808,0x124360480da1a,0x4002c03c0780f,0x301e03c0b040,0x1203e03c07803,0x1d804c0780f812,0x30060980f1dd,0x300602401809,0x1602400c09012,0x1200640409003,0x302400c0f803,0x308000c0b012,0x1f00600c01803,0x303c00c09003,0x302c03c019f4,0x1203e03c0b003,0x160800580f812,0x301e00c07840,0x1f00603c0180f,0x1202407d0e012,0x1000780f,0x21d01e00004040,0x21f01e0210f00f,0xf00c03c0000f,0x600c0440300f,0x1300023046011,0x22000e03c00013,0xf11823007807,0xb02c03c0800b,0x4001e0411080f,0x1b01e03c2000f,0xf01e8880f80f,0x801e03c0901b,0x1201e03c04223,0x21401e03c0f00f,0xf03a03c0780f,0xf01e07c0f00f,0xf0140500a00a,0x1c7008f600219a,0x1d03a0140880f,0x1303a00c01805,0x2603a0200e813,0x401004c0201d,0xf04c07512013,0x1d3e003c01803,0x4100e07403a25,0x1001604005841,0xf03a03c01803,0x1d03a0740f01d,0xf03a06c0e81b,0xf01e02007808,0x22601e03c04006,0xf01e03c03227,0x700e03d14008,0xb02004005a29,0xf03e06c0780f,0x22a01003c0781b,0xf02403c07808,0x1408003c0781d,0xf33601820014,0xf00c03c079a9,0x5f02201803011,0x1d02604c0e85f,0xf01e17c2f80f,0xf01e03c07840,0x803e0740e80f,0x45c03c8ac0e004,0x403c8b40f008,0x1403c0781c,0x400803c05000,0x502a0540280f,0x1302600001803,0x900e0780f000,0xb45e8b80f007,0x1d03a02c08010,0x9346024c0f01b,0x801e0480d81e,0xf01e03c07808,0x1f503c03c01803,0x340c078ff9fc,0xf0060790a81e,0x1e03c0740781d,0x2f05e1040700e,0x637e6b003041,0x612604408812,0x1202a01849815,0x1d01803008811,0x1d01007409813,0x80260180ea31,0x46303a8c809806,0xe01824c06012,0x1d0960380600c,0x1200e0740384b,0x4102404849821,0x1202002c0800b,0x1242c04849893,0x1246803c0e80f,0x1203604809012,0x1203a0480901b,0x80240480781d,0x1b46a0740400f,0x17a0240480901b,0x2f0420bc10914,0x19c022631db97e,0x11390700db1ad,0x1c03c0300600c,0x1e0260740981d,0x1303a8dd1b01c,0x1198d28e00981d,0xc2840301080c,0xc024048061e9,0x1e0240300600c,0xc3ec074061f1,0x1fd0180740623a,0x20402408500021,0x4102481c10821,0x1d0820840e81d,0x2174240481081d,0x1d03c8700921a,0x1d03a8ec0f01d,0x1e0240740923c,0x23e0240751e812,0x240480923f]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_8 : List (List Nat) := [[w8,w43,w212,w253,w289,w380,w443],[w43,w92,w212,w253,w289,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443,w456],[w43,w78,w212,w253,w289,w357,w380,w443],[w212,w256,w289,w357,w380,w443],[w172,w212,w289,w357,w380,w443],[w212,w253,w289,w365,w380,w443],[w194,w212,w253,w289,w380,w443],[w212,w253,w289,w324,w357,w380,w443],[w212,w253,w289,w357,w397,w443],[w188,w212,w253,w357,w380,w443],[w212,w253,w289,w357,w380,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_8 : LevelN true n92_T 8 n92_d8_8 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x1b02406c0881b,0xd0360480d811,0x1b02406c0901b,0x1f03607c0d812,0x1203606c0d81b,0x1202404881012,0x1b0660f48a81b,0x11036ee0bf833,0x1f38206cd719d,0x1b01a0340d811,0x1303604c0e81c,0x3d01a12c0e01e,0xd0960340f80d,0xd01a06c09012,0x1d01a12c0900d,0x1f4020f40f80d,0x20803606c09012,0x3d03a07420812,0x120368600d81f,0x1e03e0740f812,0x80360480d812,0x130260740a800,0x12604c09808,0x8203807015,0x1c235e01820800,0x1100c01808806,0x130260005e8bd,0x1d00e01c49800,0xf0160400800b,0x1203a03c4981d,0xf01002007902,0xbd17a0380d81b,0x410240742580e,0x1b03a06c09219,0xb01001c04012,0x836002005808,0x1b01006c0400f,0x1301002004008,0x1e03a02004013,0x801007004008,0x802602004009,0x701002004808,0x800e01c03808,0x800e0200401e,0x801602005809,0xf02402005808,0x1b03a07804008,0x80360200401b,0x801002004012,0x1c0100200400f,0x801002404008,0x801202004013,0xb01002c04007,0x801e020d8808,0x801006c0401b,0x802604c04008,0x801007000008,0x701002004807,0xb01002c041ca,0x801e02120008,0x80109040d808,0x80100200901b,0x800e0200400f,0x801002c03807,0x1b03c0200d812,0x902402004008,0x901202404809,0x901202404809,0x901202404809,0xf01202404809,0x1002204008810,0x1402003c08011,0x100280400a010,0xf02203c0880f,0x1101e03c0780f,0x1102203c0880f,0x1102e0440880f,0xf02c03c08811,0x901202404816,0x120200580800f,0x1001e04009010,0x1602005808012,0x901202404810,0x901202404809,0x901202404809,0xf01202404809,0xf01e04807812,0xf48403c0780f,0xf0240480781e,0x1202490c09012,0x1201e04807812,0x901202404809,0x901202404809,0x901202404809,0x901202404809,0x110200440800f,0x1001e04008810,0x1402005008014,0x1101e04407810,0xf01e03c0780f,0x1101e04407811,0x1302204407811,0x1501e04408811,0x90120240a80f,0x1102004008809,0xf01e0440880f,0x1102203c08811,0x902204408813,0x901202404809,0x901202404809,0x901202404809,0xf0200440800f,0x1002604009010,0xf01e03c08013,0x1101e0440780f,0xa02403c0900f,0x900600c04803,0x301201004804,0x900802401809,0x501200c04804,0x901200c04803,0x900602404803,0xf01400c04803,0xa02c01008004,0x1000803c05010,0xa0200280b004,0x1001401405010,0xa0200280800a,0x501202402010,0xf00a0480200f,0x401e03c09004,0xf00803c0780f,0xf8e80100780f,0xf00a0780200f,0x401e01409004,0xf00803c07811,0xf01e0100780f,0xf01e04c0200f,0x501e0140e004,0x548a0480280f,0xf01e03c09012,0x90120240480f,0x901202404809,0x901202404809,0x901202404809,0x1001e02404809,0x1102004408011,0x1002804007810,0xf02005008014,0xf01e04407811,0xf02203c0780f,0xf02204407811,0x1102291808811,0x2601e91c07811,0xf01202404809,0x1101e04408010,0xf01e03c0880f,0x1101e0440780f,0x901202404809,0x901202404809,0x901202404809,0x1002204008809,0x140200480800f,0x1101e0400a010,0x24802204407811,0x1201e04408811,0x90120240900f,0x901202404809,0x901202404809,0x901202404809,0x1102003c04809,0x1002204008810,0x130200500800f,0x1101e04009810,0xf01e03c0880f,0x1101e0440780f,0x1101e0440880f,0x1102204409811,0x2603c0980f]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_9 : List (List Nat) := [[w212,w216,w253,w289,w357,w380,w443],[w212,w216,w253,w289,w357,w380],[w151,w212,w253,w289,w380,w443,w455],[w151,w212,w253,w289,w357,w380,w443,w456],[w212,w260,w289,w357,w380,w443],[w150,w212,w289,w357,w380,w443],[w77,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w368,w380,w421,w443],[w86,w212,w253,w289,w357,w380,w421,w443],[w212,w253,w289,w357,w380,w450],[w212,w219,w253,w289,w357,w380],[w204,w212,w263,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_9 : LevelN true n92_T 8 n92_d8_9 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x901202404800,0x1202400009,0x901202404800,0x901202404809,0x1202404809,0x901202404809,0x2c00004800,0x1600004000010,0x4c07007800,0x1100003c0781c,0x2a0480e012,0x1102204809012,0x2404807800,0x900003c07812,0x2c00007809,0xf00004800012,0x1600000009000,0x2c00008000,0x1201e04807810,0x1e03c0780f,0xf01e0986200f,0x1202403c0e000,0x120240480000f,0x120240492481c,0xf00004800012,0x1e03c09012,0x901202404812,0x901202404809,0x901202404809,0x901202404809,0x160200400b009,0x1201e0701300f,0x1202404925012,0xf01e0480900f,0x100240400b010,0x1202003c08012,0x1201e04807810,0xf01e03c0780f,0xc01803c09012,0xc0180300300c,0xc0180180b82f,0xc00d1cc1780c,0xc01803003011,0xc01801923475,0xc00d1e00900c,0x602604c0600c,0x4790380300600c,0x1301801806006,0xc00c03003013,0xc0180323e47b,0xc0180300300c,0xc0180440600c,0xc0180300600c,0x60180300600c,0x1106e01806006,0x3705e0dc17006,0x2f06e27c1b82f,0x2e00c0dc03006,0x602201817006,0x600c01803011,0x2e04c0b84f82e,0xd02293403006,0x700e01c03811,0xb00e01c0b070,0x700e03c03c72,0x1b00e01c0a871,0x24401001c03812,0x702401c03808,0x700e04c09807,0x900e0080f09f,0x800404c04007,0x703c01c03809,0x700e03c03807,0x200401c01007,0x300c04001007,0x110e227c01807,0xf00e01803807,0x8400e01c03807,0xc502031408007,0x1118a04462811,0xc5024314088c5,0x1318a04c62812,0x10022040088c5,0x1402204008811,0x10024040090c5,0x1102004c08013,0x1102204408811,0x1102204408811,0x1102204408811,0x1102204408812,0x1102204409811,0x6202404809012,0x1102205c588b1,0x110222c408811,0x1202404809011,0x1102604c09813,0xb10222c4088b1,0x1216204858811,0xb10262c4098b1,0x1102204408811,0x1102204408811,0x1102204408811,0x1102604408811,0x1202404808811,0x900e02404012,0x801201c04808,0x1001004005845,0xe01e0202280b,0xf01c93c0424e,0x802403808808,0x901003c07012,0x1301c05404009,0xb02a03809808,0x701201c04807,0x701206c03809,0x800e01c0480e,0x901201c04009,0x1001601c04807,0xb01c02c0800b,0x80100480581b,0xb02002c05845,0x1b01c0380d810,0xe0109400400e,0x1503e0740f812,0xe0100480400e,0x1b02a0380d812,0x802403807012,0x30060540400e,0x300600c02803,0x200600c01803,0x300602801003,0x1000400c01014,0x300803c01803,0x700720001804,0x300600c01811,0x1100604401811,0x110b001801803,0x301003c03803,0x300600d28008,0x30120100100f,0x900600927804,0x70060b401858,0x30b001c09003,0xa00a01401813,0x401e0280a014,0xf00600c07804,0xf00c03c04008,0x60960102c00f,0xf01e1600a804,0x110b00b416858,0x500600c02867,0x6701219c33812,0x1018e16008809,0x600600c080c7,0xe01c0180880e,0x700e1600880e,0x1102a00c03011,0x110b001808803,0x580b004803006,0x901216009813,0x901202404809,0x901202404809,0x901202404809,0x901202404809,0x1102004408011,0x1002404008810,0x1302004c08012,0x1102204408810,0x1102204408811,0x1102204408811,0x1302204408811,0x1202404408811,0x901202409012,0x901202404809,0x901202404809,0x901202404809,0x1002004c04809,0x1102204408813,0x1102204c08811,0x1202404809011,0x1102004408011,0x1002404008810,0x1102204408012,0x1102204408811,0x9502204408811,0x170380004a895,0x2603805000103,0x280a40e000,0x4519007064095,0x9502e25464000,0x1e03805800017,0x2c0a80e000,0x401e03c,0x3c04c0f01483c,0x2a0783201e095,0x3c0780f00f03c,0x3c0002544a895,0x170520000b829,0x1900004a800,0x170540000b82a,0x5c00000,0x2919025400017,0x2a05209814895,0x12a05c4a800,0x2a12a3204a81c,0x25102e05c4a800,0x2e0000b895,0x1c0002540b895]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_10 : List (List Nat) := [[w212,w263,w289,w357,w380,w443],[w144,w204,w212,w253,w289,w357,w380,w443],[w144,w204,w212,w289,w357,w380,w443],[w144,w212,w253,w289,w357,w380,w443],[w144,w212,w289,w357,w380,w443],[w212,w253,w289,w342,w357,w380,w443],[w204,w212,w253,w289,w367,w380,w443],[w212,w253,w289,w367,w380,w443],[w154,w204,w212,w253,w289,w380,w443],[w154,w212,w253,w289,w380,w443],[w54,w204,w212,w253,w289,w357,w380,w443],[w204,w212,w252,w253,w289,w357,w380]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_10 : LevelN true n92_T 8 n92_d8_10 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x140780401e010,0x3c12a0f00a03c,0x160780581e0c8,0x3c12a0f00b83c,0x140280400a014,0x100280404a810,0x140280400a014,0x950200500a010,0x140282541e014,0x140280500a095,0x950282544a814,0x9512a0584a816,0x1612a05c4a817,0x584a895,0x1200009810,0x2600009c00000,0x2a00013800,0x200007800028,0x400004800,0x4a00000013,0x170000000e001,0xa00005c00000,0x620000001480a,0x1704a00000252,0x205402c05800,0x220000008d002,0x2600400000002,0x4a00013000,0x1e00007800062,0x3800001000,0x1700094c00002,0x4a80000b800,0x170000000b800,0x220000940a017,0x4c00013000,0x1e00018800025,0x220000000f000,0x2500094c00000,0x1c03800012825,0x2603807000026,0x6203818812800,0x1c04a18800255,0x1c0380012b025,0x1e0380700001e,0x2204c08811000,0x6204409411026,0x2203c0880f022,0x2504a09411022,0x620c409411000,0x2604c09813025,0x4a09812800,0x6204a1881281c,0x25803895c12800,0x380000e025,0x1c0000940f025,0x101200809801,0x1c00204c01009,0x25901403c00817,0x101e02a45001,0x1500205400011,0xb01e00408800,0xf01696800c89,0x102000004801,0x11600202400013,0x102e00811002,0x201400814822,0x2a00418801025,0x200000805802,0xa04c00401025,0x1701522c00817,0x10c400012801,0x1e00209400062,0xb4b60040b80b,0x2500005c00817,0x2502e00012801,0xa0520281480a,0x250140000500b,0x2a01602c1280a,0x1704a05c12800,0xb04a02c00000,0x264b808811025,0x6204a09a4725d,0x25e91a07812862,0x1c04a0941101e,0x2504506811026,0x2203c08831022,0x25044070111ea,0x250c418812822,0x1c03c0992f826,0x6204a07012825,0x26004a09431025,0x2503809530825,0x290060280e025,0x400809801803,0x402600c01c00,0x900604c02009,0x1e0061d401805,0x303800cf5803,0x400802801877,0x100080980500a,0xa02002a45004,0x2901401405029,0xa0ee0281480a,0x503807002029,0x2604e01002804,0x2703c01013804,0x1c00809c0201c,0x502a01008805,0xf04c04402015,0x404c09931004,0x110080240e00f,0x501201007827,0x7700a1d402875,0x1c0ee09802826,0x130260703b877,0x1c00007000013,0x2e00022817,0x1c0009552901c,0x1c0380001301c,0x1102604c09826,0x3c0700e000,0xc0000780e01c,0xc0000008d80c,0x1501809806026,0xc03c0300980c,0x130180300601e,0x2601800009813,0x2a00013000,0x1e00007800015,0x7000000,0x1502a05400015,0x2604c09813015,0x2605409800,0x1502a0540a81c,0x10402605409800,0x1800009813,0x1c00004c0a813,0x2601805c06045,0xc02a0320e00c,0x1ec01807806013,0xc0260300a80c,0x1502e1140b845,0x1708a0540a815,0x130260540b845,0x1502a0540a815,0x1503c09931826,0x1502a05409813,0x130260540a815,0x1302a03008813,0x1502604c0a813,0x1301a03413815,0x2702600000027,0x2804e09c13827,0x1302600014027,0x2609c82013,0x2604c09813,0x1702e05c00017,0x170380000b800,0x2603804400256,0x2209c0e000,0x1c0000780e012,0xd01a00009028,0x2701a00000017,0xd0500342580d,0x1301a0340684b,0x2701a00009813,0x500000b800,0x2e00000017,0x2604e00009800,0x1302600014027,0x1300007000027,0x1103800014013,0x110220440680d,0x1102204408811,0x1102204408811,0x110260440880d,0xd02e04408811,0x1101a04406817,0xd0240340900d,0x1101a04c06813,0x1202404408811,0x1302604c09012,0x1102204408813,0x1202204408811,0x204809012,0x102c0a80b01c,0x160000592d01e,0x2805402404913,0x274c80a813828,0x4e05415027,0x1303800001000,0x5500004c09802,0x140200a800855,0xf4b60040f010,0x1e03603c0500a,0x1b02e15022854,0x802403c00012,0x201e75404000,0x1ed0540a88e002,0x2a0041542a802,0x2800000014054,0x2650aa0082a802,0x1703c05c14829,0x2e05d33017,0x134ce00003807,0x900000809813,0x202000004814,0x1002e00001009,0x3800808000,0x150000a40001c,0x2e04c0001c,0x20040a80001c,0x202e0080b809,0x200400801009,0x1300409801029,0x20540080a802,0x130260080101e,0x1c00405c0b802,0x1502e05401029,0x1702605401268,0x1c00405c0b802,0x40000102a,0x200000800002,0x1502600001000,0x2904c0a409829,0x2a0260540982a]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_11 : List (List Nat) := [[w4,w204,w212,w253,w289,w357,w380],[w204,w212,w253,w289,w357,w380,w421,w443],[w204,w212,w253,w289,w357,w380,w454],[w78,w204,w212,w253,w289,w357,w380],[w204,w212,w253,w289,w357,w380,w455],[w204,w212,w253,w289,w380,w443,w455],[w204,w212,w253,w289,w380,w455],[w8,w204,w212,w253,w289,w380,w443],[w92,w204,w212,w253,w289,w357,w380],[w212,w253,w267,w289,w357,w380,w443,w451],[w212,w253,w289,w357,w380,w421,w443,w451],[w59,w212,w253,w289,w357,w380,w443,w451]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_11 : LevelN true n92_T 8 n92_d8_11 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x200404008000,0x200402401009,0x2690000080b813,0x400009802,0x200004c01013,0x2600a4c800,0x404c09813,0x1000005008017,0x4c00129802,0x2a04c00029,0x3c00009813,0x20440080102a,0x41e0040a411002,0x202600809802,0x20047b80102a,0x92a0080b800,0x200000800002,0x4ca0080b800,0x2902604c09813,0x130260a814a6a,0xa05a0b409813,0x260280500a026,0xf01e0812f80a,0xf03c01010004,0x584c616013005,0xf04004402826,0x260100800400f,0x2601e03c0000f,0x1c00800131004,0x300603c07826,0x26b3de07a0f826,0x2d006024de809,0x2640009b00182d,0x2804e9a813000,0x280500a013826,0x1e04000c01820,0x26d02a09c0a827,0x2704c09937026,0x2000e01c10027,0x1302600c00026,0x1303800001813,0x1705205c09813,0xf04e0980b829,0x2701e09c01803,0x1304e04c0a813,0x1304c0701301c,0x2900605c09826,0x300600c01803,0x1e00604c01827,0x300600cf8003,0x2701200c01809,0x1304e09c01803,0x1705205c13813,0x300605c09829,0x2700609c09813,0x304e00c13803,0x1304e04c0e003,0x1300609c09827,0x302604c09803,0x704c04c01813,0x701202409000,0x700e03c00009,0x701201c0481c,0x70000700381c,0x2603801e4f800,0x1500e0700e007,0x1500e9c00a81c,0x1302601c0e028,0x4c09813,0x380000001c,0x150000700001c,0x380a00001c,0x2800e0700380f,0xe4740781c,0x704c01c13007,0x700e05403828,0x4c01c03807,0x150000a000026,0x700e07814000,0x1502a0a000267,0x704c01c14028,0x700e0a013028,0x1702604c09828,0x25702e05c0b817,0x2704e07013027,0x1302a04c08813,0x1102204c13815,0x130500700f028,0x1701805c0984b,0xc0960301380c,0x1301803009827,0xc05003006015,0x901804c0604b,0x1704e02406013,0x1302609c13817,0x1304e05409815,0x1305005c0b828,0x1302604c09817,0x2702a09c09827,0x26d04e04c13815,0x1302609c14027,0x1304f28409827,0x2802609c0a828,0x2802604c09815,0x2710260a009813,0x1700004c09813,0x2e0bc0b800,0x26002e0700002f,0x4c07008800,0x120000440e01c,0x1c0380000f01c,0x1301803000012,0x2e12c0984b,0x2601809806000,0xc03c0300f00c,0x1302604c0600c,0x1301800009813,0x2e0300980c,0x1700005c00017,0x1300005c00000,0x1302e00009800,0x2604c00009800,0x1303800013026,0x1c00004c09813,0x2604c09813,0x1302604c0981c,0x1302604c0e000,0x1302604c09813,0x25102e07009813,0x260389612a017,0x1c03c0701301c,0x11e09612c2581e,0xc04c0300b80c,0x1f101807806421,0xc0260313900c,0x1e02f2580b826,0x1302e05d33017,0x264dc0980b813,0x4a302604c1301e,0x134e604c0981e,0xd04e9d00e013,0x9c0980d,0x2704e09c13813,0x1305009c14027,0x1302641009813,0x1700005c00013,0x660000b833,0x110009840b81c,0x270380001301c,0x1e03804800011,0x240a00e000,0x5c0680d,0xd0960341380d,0xd01a12c06828,0x2604c0980d,0x2e0001380d,0x5c00028,0x2600000017,0x5009c13027,0x1c00009c09813,0x5004c09800,0x90220000001c,0x1100002400009,0x1204c5e800,0x1500004c09809,0x2600000000,0x2702a00009813,0x20804c09813,0x2802a00009813,0x4c09813,0x3800000017,0x1100009c0001c,0x1304e0000a813,0x2800007000011,0x2717a00000017,0xbd04e2f4258bd,0x4b17a0a05e813,0x2e000138bd,0x2800004c00027,0x2704e0000b800,0x2704c09c13827,0x2804e0a013828,0x8000420001080,0x8010020040083,0xd802000808002,0x801b2364548d9,0xd800e01c0a080,0x30063606c0d8,0x6106360098d8,0x900420007880,0x801b002401006,0x74ec01c01a75,0xd800c20003003,0x8000c0446c083,0xa901c20007006,0x300600c40030,0x200600801803,0x300600c16803,0x1000400c01003,0x302800c0180a,0x300600d3b007,0x300600c16803,0x300800c0200f,0x2d00600c6c4a7,0x30060141682d,0x705a00c0382d,0x301003c01807,0x305a9dc01808,0xf00600c01813,0x200602401004,0x2d4f000c02009,0x900401c03803,0x295201c03802,0x8000e00803810,0x31b001c6c007,0x8200e04c03803,0x200e03c03808,0x701200804009,0x700e01e55007,0x700e01c03882,0x700e02c038d9,0x700600c03814,0xf00e018410d8,0x27b00e36003807,0x700e06c6c082,0x800e02003806,0x3830]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_12 : List (List Nat) := [[w80,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w291,w357,w380,w443],[w3,w212,w253,w267,w289,w357,w380,w443],[w3,w212,w253,w289,w357,w380,w421,w443],[w3,w59,w212,w253,w289,w357,w380,w443],[w3,w78,w212,w253,w289,w357,w380],[w3,w212,w253,w289,w380,w455],[w170,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w328,w357,w380,w443],[w212,w253,w289,w366,w380,w443],[w192,w212,w253,w289,w380,w443],[w54,w156,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_12 : LevelN true n92_T 8 n92_d8_12 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x801201c04808,0x1701002403809,0xb0200200800b,0x27d4f803c04017,0x801e9f93c008,0x1301004c0d811,0x90120200881b,0x802604c09008,0x701603c54813,0x900e02403809,0x701201c0d807,0x701002404007,0x900e02404809,0xb02002c03809,0x1b01604005810,0x170100200b80b,0x100160400580b,0xa903604c0981b,0x4ab1520213b808,0x1b02604c09813,0x1b02602004013,0x1303604c0981b,0xa902602054813,0x5a00602804013,0x400850c01803,0x420c00c01c0b,0x900607002009,0x37400604c01805,0x302600cf9003,0x402e02801813,0x170140280b804,0xa02e01008004,0x501404c05010,0xa0b40282d00a,0x1300804c05013,0x502601002813,0x4af0080c002013,0x406001140030,0x500804c18013,0x1300a04c02011,0x401f2c408804,0xf008a1141a82,0x1301201007830,0x1300a04402009,0x1302601409805,0x1302604c09805,0x8304e20c09813,0x606016841814,0x1350a0c04180f,0xf00c0c009830,0x1100c0c018006,0x6c01c04403006,0x301002000706c,0x8010602543009,0x5a0200c041880,0x5a0d816818010,0x300600c04185a,0x6c0600c018030,0x3002604c18030,0x6c060a1c41830,0x300600c018288,0x30060a2441830,0xa04c0b43606c,0x2d01e02816814,0xf05a01257804,0x505a0b40280f,0x84fe0201680f,0xf02603c0782d,0x135040101680f,0xf01e0b409804,0x37584651401803,0x937c025451f3,0xdf05a00c0182d,0x2d1be0406f810,0x6c060a2036030,0x30060b43606c,0x3005a0c25d82d,0x2d5180b41682d,0x705a0c01802d,0x305aa2c16807,0x2d00604c09813,0x8201e0201828d,0x1306004d47030,0x2710403c04030,0x60162080a00b,0x30060a0018082,0x600c06c07806,0xf0100200781b,0x90600c003807,0x4c097e0c004809,0x300b404008030,0x300600c018030,0x130600c016830,0x4c11040c018013,0x700e20a12030,0x820b41682d082,0x300d80c018030,0x3052420818030,0x70600c149882,0x1352804c09807,0x1302604c0e013,0x1302604c09813,0x6c0d804c0986c,0xf0d801c0380f,0x900e02403807,0x70ac05c03807,0x29504c01c0b817,0x1300e09946807,0x1300e05409815,0x1302601c0986c,0x2600e15803817,0x70d801e12807,0x700e01c03813,0x5602e1580b807,0x6c0d804c0986c,0x6c02e01c03817,0x6c0d804c0986c,0x4c20d801d45807,0x130d801c0386c,0x1302604c82013,0x1302604c09813,0x1302604c09813,0x1302604c06011,0x14601805c06017,0xc6ec0321300c,0xc02604c061f6,0x1702e04c06013,0x1702e05c0b817,0x1302604c09817,0x13986a4d46289,0x1302604c09813,0x201200409813,0x900402400809,0xf00202404801,0xa98c0040800a,0x1000004400810,0x10200000a801,0x2960020400580f,0x2e0040800b,0x1000004c00810,0x100402401001,0x201400804809,0x900402401009,0x900000805802,0x100402404802,0xa98e0040800a,0x100000400001,0xb52e0040800b,0x20000b801,0xa08e0280d010,0x1402c05047,0xb0340280d00a,0x170340002400b,0xb0000000b81a,0x90060280581a,0x401201001803,0x401200c04803,0x900602402009,0x900602401805,0x901200c04803,0xa00602404803,0xa99001002026,0x40200101300a,0x10014040054c6,0xa0200280280a,0x1001404005010,0x400a02404804,0x4c90082a802005,0x1c154010130aa,0x503801055004,0x1500a05402011,0x401e09808804,0xf0080981329a,0xaa0220100e01c,0x9000a0700200f,0x260dc01448005,0x6e0381b825805,0x90120240e06e,0x901202404809,0x901202404809,0x901202404809,0x4501202404809,0x1002a04022810,0x4502011408015,0x100260400a810,0x2602a0540a815,0x1302a0781329b,0x1502a0540a813,0x1302604c0a815,0x130260540a811,0x901202404815,0x1102204008011,0x1102204408811,0x1302204408811,0x901204408811,0x901202404809,0x901202404809,0x1101202404809,0x1002404008810,0x1302004c08012,0x1102204408810,0x1202204408811,0x200204809012,0x102c00801009,0x90040094b002,0x200400801002,0xaa00400c01002,0x215400824002,0x404c01007,0x200400401002,0x29700200801014,0x201e00805002,0x20041142a002,0x80040080901b,0x1200e00804298,0x200400815002,0x5500400801002,0x200400801010,0x708e00808007,0xe0000b817]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_13 : List (List Nat) := [[w156,w212,w253,w289,w357,w380,w421,w443],[w156,w212,w253,w289,w380,w443,w455],[w125,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w370,w380,w443],[w133,w212,w253,w289,w380,w443],[w212,w253,w289,w350,w357,w380,w443],[w138,w212,w253,w289,w357,w380,w443],[w78,w212,w240,w253,w289,w357,w443],[w212,w225,w253,w289,w380,w443,w455],[w190,w212,w253,w289,w357,w380,w443],[w212,w253,w284,w357,w380,w443],[w74,w212,w253,w289,w357,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_13 : LevelN true n92_T 8 n92_d8_13 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x302800c01803,0x4c900800c0180a,0x301e00c01804,0x3006a6c2c003,0x800600c08805,0xf00e00c04299,0x400602401802,0x30120100129a,0x304c00c07803,0x200600c01803,0x300600c01003,0x400c0102d,0x300609803803,0xaa00608001803,0x6704c05401803,0xe08001807,0xc01800c09803,0x2f0000300000c,0x2e00006000,0xc0000980600c,0xc0180000880c,0x120180300001e,0xc20804c06000,0x189d00980c,0xc01803006000,0xc0180300600c,0xc01803006000,0xc0180300980c,0x2e0000b80c,0x5c00017,0x2600000000,0x2604c09800013,0x2604c00026,0x2604c09813,0x1302600009813,0x1301a04c09813,0x1600403c07802,0x201200804802,0x29c00403c07816,0x1201e00a144cd,0x1202404801011,0x202004008802,0xf00402409009,0x410260080e01e,0x1600407001013,0xf02c00801002,0x202400a14802,0x201e03c01012,0x203c03c01012,0x202000801041,0x1000404001010,0x1200404808002,0x1000404001010,0xf02403c0900f,0x4101e03c0780f,0x1202403c0f00f,0x1253c0480900f,0xf02403c09012,0x140280500a012,0x1101e0440880f,0x38001e04408811,0x1502a054079fa,0x1102204407815,0x1102204407811,0xf02805007811,0xf0280500a014,0xf01e04407811,0xf02203c0780f,0xf02204407811,0x1102204c08811,0x1501e05407811,0x1102204408811,0x1101e04408811,0x1102203c07811,0x110260440880f,0xe31c605808811,0xf02204407816,0x1301e0480900f,0x1101e04c09813,0x1202403c07811,0x1302604c0980f,0xf01e03c0780f,0x1201e04407811,0x140060280900f,0x400803c01803,0x401e00c01c2b,0x90070a002009,0xf00604801805,0x340603c0180f,0xa00637c0181e,0xa0280100200f,0x40200100780a,0x1201404005014,0xa01e0280280a,0x140140500500f,0x400a03c07804,0xf01e03c02005,0x401e03c02012,0xf00803c0780f,0x401e0140f004,0x1100803c02812,0x402403c0780f,0x401e03c0780f,0x1300803c07810,0x50380100780f,0x1200a03c0280f,0xf02404802a9f,0x2a001e03c0780f,0x120700e000,0x160013440e009,0x2000008000,0x2603803c00016,0x1e03c0e000,0x1502407009011,0x1102404809000,0x1202404000011,0x1e03c09000,0x580780f,0xf04c09807816,0xf02404809012,0x1c00003c09012,0xf00005c3b076,0x2400072000,0x1200003c00012,0x5800000,0xf02403c00016,0xf01e03c07812,0x1e05c3b000,0xf0240480781c,0x1202405c09000,0xf02403c00000,0x1e03c02c0000f,0x170173480f00b,0xb02002c05812,0xb401e02c05810,0x1201603c0780b,0x240480581e,0x1202402c0780f,0xb0000000580b,0x1201f0b0a980f,0x1e00004809012,0xb00005c3b076,0x2a001e02c0b012,0x1201603c0900b,0xb02404805812,0x2402c09812,0xb00002c0000b,0x1600005800,0xf02403c0000b,0x1e1d800012,0x1202405c09000,0xc02204403000,0x2f01801a67011,0x1100c0bc1782f,0x2e00d0d008811,0x2602e0b8fe954,0x1702e05c3d07a,0x1102205c03006,0x60220440302f,0x1100d33c17011,0x110220180902e,0x1702204403013,0x1302201808806,0x1100c04403013,0x1105e04669817,0x2e02201808811,0x7a05e0b81782f,0x600c0bc1787a,0x605c0440302f,0x110220181082e,0x1100c05c08806,0x2e02e01803006,0x605c05c1707a,0x110220440b806,0x902004008003,0x302004008003,0x1000602401809,0x1001200c0a003,0x1502004001811,0x301e04008003,0x1000605808010,0x1002000c0b810,0x302004001813,0x300604008010,0x302800c08003,0x302000c0c010,0x302000c08010,0x1702004001810,0x300604008003,0x1002004008010,0x1002004008010,0x1802004008010,0x303000c0c003,0x1800606001818,0x160300580c003,0x1703005c0b818,0x1602c0580b017,0xf02004008010,0x1002204008810,0x1602003c08011,0x1002e0400b810,0x110200440800f,0x1401e04008810,0x140200500a010,0x1101e0400a010,0xf01e03c0880f,0x1101e0440780f,0x1101e0440880f,0x110220440b811,0x1602c03c0b00f,0x1002805808010,0x140282a00a010,0xa802c058540a8,0x1002c0580b016,0x100280400811f,0xa8020050080a8,0x1002e0400b810,0x140202a008017,0x1402804054010,0x1402005008017,0xa81500400b814,0xa80282a0540a8,0xa802e05c54014,0xb817]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_14 : List (List Nat) := [[w17,w212,w253,w289,w357,w380,w443],[w53,w212,w253,w289,w357,w380,w443],[w54,w87,w212,w289,w357,w380,w443],[w4,w54,w212,w289,w357,w380,w443],[w54,w107,w212,w253,w289,w357,w380,w443],[w54,w212,w253,w289,w380,w443,w455],[w8,w54,w212,w253,w289,w380,w443],[w54,w78,w212,w253,w289,w357,w443],[w171,w212,w253,w289,w357,w380,w443],[w196,w212,w253,w289,w357,w380,w443],[w87,w212,w253,w289,w357,w380,w421,w443],[w212,w253,w289,w373,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_14 : LevelN true n92_T 8 n92_d8_14 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x101200888801,0xf002a9001009,0x10280580200f,0x1500205402811,0x1402802008805,0x102637c0e001,0x12000207152813,0x300205001002,0x285c01002014,0x700431c01005,0x23fc02004016,0x100437c01264,0x1400202800804,0x100aa9800814,0x1400202c00808,0x5028a9c00814,0xa801e01002804,0xa80100100a0b0,0x402803c58004,0x800b3600200f,0x2a91be0140d808,0x1601e37d55005,0x155002007808,0x90020240101c,0x160380066d802,0x104c02807801,0x1100203c0501c,0x102a0540e01b,0x1102205c0d815,0x160000580b808,0x100400800816,0x1b004028010e4,0x800e0082a002,0x203800001008,0xa0020080b855,0x100000405001,0xb00202000800,0x5500215400001,0xa1c80280d800,0x140200407c,0x80360282a80a,0x170aa0000d808,0x80000000b81b,0x120020040407c,0x102200408811,0x11620080080f,0x16014004010b1,0x1100202953001,0x120360040b00e,0x102405005811,0x5400205800855,0x102e00800802,0x1401c0280080a,0x5401603c00812,0x101e04805801,0x540aa0042a855,0x1b004028010a8,0x20a803801012,0x2020160080900e,0x20aa0082a002,0xe0140380501b,0xa15002c050a8,0xe0142a0050a8,0xe0360380580b,0xe01c0480d854,0x5401603805812,0x1202415400801,0x10aa00407801,0x2ac00400401055,0x101400405001,0x7e0aa0042a855,0x10aa02c07801,0x550aa03c2a80b,0x104400800855,0x1601400401022,0x5500202953801,0xe602802c3f001,0x10aa1542a801,0x20281540b055,0x550041f80100a,0xb0040583f002,0x24ca15401205,0xa0fc0082a855,0xa0281f805055,0xa0aa0280a00b,0xb0161f805055,0x7e0aa1543f07e,0xb0aa1f82a855,0x40021540587e,0x102c0280501c,0x160080295680a,0xa1d000c0180a,0x40220280500a,0xa0153600200a,0x14014050e8,0xa0000280980a,0xa002ab801002,0x10140280a00a,0xa014028052af,0x1b01402822854,0x2b001002805012,0xa02403c05008,0x2061d00500500f,0x140140280b81e,0xf0140280500a,0xa01402805055,0xa0140280a014,0x5c0b855,0x210180848a021,0x120240841080c,0x2104204417812,0x2f0220bd54821,0x5502e0841782f,0x2104204c2a813,0x550261540b821,0x12104208410813,0x2f0420841782f,0x210240be18156,0x1702481c10821,0x1702e1542aa66,0x2f02e1542a817,0x120240bc1782f,0x1205e0481782f,0x550aa1542a821,0x550aa1541082f,0x2105e04817855,0x5505e0481782f,0x550aa0bc0b855,0x120aa08409017,0x550420480b821,0x1202405c10812,0x120360440d812,0x1b02406c0881b,0x120360480d812,0x1b0240480d812,0x1b0362a00d8a8,0x1202406c0d812,0x3d22a06c10812,0x3d07a0340d80d,0x1103604809012,0xa855406c1e83d,0x1b0240cc0d811,0x1303604c2a817,0x332440f41e83d,0x4a1500f41e833,0x1b02404854431,0x5502e0490401b,0x330662a00b855,0x33036048090a8,0x5507a04809012,0xa80661542a855,0x1215006c0d8a8,0x1202e2a02a8a8,0x170360480d812,0x1302605004008,0x802002009808,0x1201601c04007,0x802c05804012,0x8036020722a8,0x1302c1540401b,0x802c00009808,0x2b100e020039d5,0x802005805808,0xa8010ac805810,0x8150390040ab,0x170360215981b,0x12301604809000,0xe400e05800007,0x703601e17807,0x74ce00003854,0x1601c0b855,0x1600002c0000b,0x160002a00b,0x1b00015405855,0x5500006c72054,0x170aa00000055,0x100200000b81b,0x1001602405810,0xb01202c0800b,0x140160400800f,0x1002202c08010,0x1002004805810,0xb01202c0780b,0x1701604005809,0x1002602c08010,0x100203b405810,0x101da04005810,0xed0203b4080ed,0xed01602c07810,0xed0203b408010,0xb02002c0800b,0x1001604005810,0x1202002c0800b,0x100160400580b,0xf02403c0900f,0x1401e03c0580b,0xb01603c0a00f,0x1202e0480900f,0xf01603c09012,0x100200400800b,0x1102004008009,0x918a31408010,0x1002004007810,0x902004008014,0xc502a04008010,0x1002003c08009,0x100200400b010,0x1302004008015,0xc518a04008010,0xc518a04008010,0xc50203140c010,0x1002031408010,0xc503204062815,0x1502004062810,0x10020314080c5,0x1002804008010,0x1002004008010,0x1002004008010,0x1002004008016,0x180280600c010,0x180280600a018,0x140300680c019,0x160300580c818,0x1802a0680c019,0x190340640d015,0xdf00600c05016,0x40080280500a,0x80140440500a,0xf01400405808,0x400205c0200a,0xa01e02805015,0xa0281600502d,0x120b004405011,0x20140095a00b,0xa0140280500a,0xa00202805805,0x2a60140040a00a,0xa02202c0500a,0xa0220280500a,0x5800c02805011,0xb02402805811,0x1701404c05058,0x15705e05c1782f,0x1502a05417c39,0x21412e1c10815,0x1502604d34015,0x2f05e0bc17815,0x2102604c17815,0x1302a0bc1082f,0x2f02a0bc17813,0x2105ead417815,0x2102a04c0982f,0x1302a0840a815,0x2105e04409813,0x5409813]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_15 : List (List Nat) := [[w132,w212,w253,w289,w380,w443],[w212,w252,w253,w289,w357,w380,w421,w443],[w208,w212,w253,w289,w357,w380,w443],[w212,w253,w287,w357,w380,w443],[w81,w212,w253,w289,w357,w443],[w207,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w292,w357,w380,w443],[w4,w212,w253,w289,w357,w380,w421,w443],[w169,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w363,w380,w443],[w212,w239,w253,w289,w380,w443],[w212,w289,w349,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_15 : LevelN true n92_T 8 n92_d8_15 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x1102204408811,0x1102204408811,0x1102204408811,0x1102604408811,0x3306605c08811,0x1102204408817,0x1302404809012,0x1102204c09813,0x1202404808811,0x1302604c09812,0x1102204408811,0x1202404408811,0xdf00602809012,0xb02c0280a003,0x26004028012b6,0x4014028050df,0x5801402805004,0x1100a028052b5,0x10160200400a,0x170080280780a,0xa01407002001,0xa0020500500f,0xa05a02805001,0xa02802c0500a,0xa0280280500a,0xdf02a0280507b,0xb02c028058df,0x1001404c05000,0x1001204008010,0x1002005008010,0xf0200241e03c,0x1002804008010,0x1002004408010,0x1002004009810,0x160200400800f,0x1001204008010,0x907804c08010,0x100200f01e010,0x3c0200f01e010,0x3c0260401e010,0x3c0200401e010,0x100780401e010,0x100200f009810,0x1002005008010,0x1002004008010,0x1002005808010,0x1002004008010,0x1402604c09813,0x130260500a014,0x1302604c09813,0x1302604c09813,0x1302604c09813,0x1002004008013,0x110200440800f,0x1001e04008810,0x1302004c08016,0x1102204007810,0x1102004408011,0x1002804007810,0xf02004c08013,0x1102203c08811,0xf01e03c0780f,0x1101e04407811,0x1302204407811,0x1301e04408811,0x100200580980f,0x140200400a016,0x130280500a014,0x1302604c09813,0x1002004009813,0x100280400a010,0x1302004c08013,0x1002804009810,0x1302004c08014,0x1002604009810,0x1302604c09813,0x1302604c09813,0x202604c09813,0x202e00809813,0x201200804822,0xf00040c0ba5c,0x28760015b802,0x130040440000f,0x2200809800,0x20b00139c0100f,0x201200007802,0x900404000013,0x20440080b802,0x205205c11002,0x1300404c0143c,0x241800815002,0x1302604c01000,0x202e00001002,0x2000008004dc,0x202e00001000,0x2000008002ac,0x1302604c09800,0x540a55c029,0x1302600009813,0x1302600009813,0x1300000009813,0x602800013,0x300801001803,0x40120115c803,0x300a02401c3b,0x20d0063a001813,0x130069a400003,0x402802801813,0x140140280a004,0xa02801008004,0x1400005010,0xa0000280000a,0x1300800005000,0x400a01002813,0x140fb3a80207d,0x7d02601000004,0x402201402013,0x1100804c02813,0x2bc576010078e8,0xf00003c022bd,0x402600008004,0x1300a04c02811,0x1300a04c09800,0x2604c00000,0xa57000c0180a,0x4ea0080280500a,0xa01e02805004,0xa0140140502d,0xb0140215d008,0xa01e0280080f,0x130080055d804,0x2d01403c0500a,0x1601405005014,0x20140095f00b,0xb01402816a6a,0x140140280080a,0xa014a9c05001,0xb0140b40500a,0xa01402805014,0xa0141f40502d,0xa0160b41682d,0x130140000582d,0x100200400800a,0x1002004008009,0x1001e04004846,0x1002005008010,0x1002004008810,0xf02004008015,0x1002c04008010,0x908c05c08010,0x1002004004810,0x4602004008046,0x460201180a010,0x4602011808010,0x460201180b010,0x1008c05c08010,0x1002004008046,0x1002004008010,0x1002004008010,0x1002004008010,0x140340500a01a,0x1a0280500a014,0x1a02c0680a01a,0x1a02e0680d016,0x1a0340580d017,0x1002004008016,0x1502005008014,0x1002c0400a810,0x1302005408016,0x100280400a010,0x1402005008013,0x100280400a010,0x1402805008013,0x140280500a014,0x1602804c09814,0x1302a0580b016,0x1602a04409813,0x1002205809813,0x1002004008011,0x1002204008810,0x1302004808012,0x1002204009810,0x1102204408810,0x1102204408811,0x1102204c08811,0x1002204008811,0x1302004808012,0x1102204009810,0x1102204408811,0x1202404809011,0x100200440800f,0x1002204008010,0x1202003c08011,0x1002604009810,0xf0220400800f,0x1102203c08811,0xf01e03c0780f,0x1002204407811,0x1202003c08011,0x1002604009810,0x1101e0440880f,0x1102204409811,0x2403c0900f]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_16 : List (List Nat) := [[w88,w212,w289,w357,w380,w443],[w193,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w313,w357,w380,w443],[w96,w212,w253,w289,w357,w380,w443],[w116,w212,w253,w289,w357,w380,w443],[w212,w253,w267,w357,w421,w443],[w212,w253,w267,w289,w380,w443,w455],[w200,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w380,w421,w436,w443],[w12,w212,w253,w289,w357,w380,w421,w443],[w212,w246,w253,w289,w357,w380,w443],[w17,w212,w253,w289,w357,w380,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_16 : LevelN true n92_T 8 n92_d8_16 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0xf02c0580b016,0x1102203c08811,0x1202403c08811,0x1302604c0980f,0x1101e0440880f,0x1201e04408811,0x1302604c07812,0x1101e04407813,0xf01e03c0780f,0x1101e04407811,0x1302204407811,0x1201e04408811,0xf01e03c0900f,0x1b0200580b01b,0xf0360580b010,0xf88006d602bf,0x120360240d80f,0x1b01206c0901b,0x90360240d80f,0x1d02a06c0781b,0x1502a04c0d813,0xf14c05853016,0xa6036298258a6,0xf03604809012,0xf14c06c0d80f,0xf14c07453015,0x1203603c0b016,0x1b03603c0d812,0x1603a0740b00f,0xf03603c0f81b,0x1d01e03c0d81b,0x1203606c0a80f,0x1203606c0901b,0xf0240480d815,0x301406c0781b,0x401e00c018ee,0xf00600e20804,0x388001004804,0x300c00c02809,0x1500606c0180f,0x401400c16803,0x401e02805004,0x1001405802010,0xa00a0280300a,0x2d01403c0501b,0xf01e0107700a,0xf00a04402005,0x600803c03004,0x401e01807804,0xf00a05402006,0x401e01408804,0xf00803c03011,0x601e01007806,0xf00c04c0200f,0x500c0140a804,0x502a01802806,0xf03603c03011,0x1401e03c0781b,0x100280400a014,0x8001e03c0a014,0xf01e02408809,0x1102204408811,0xf01e04408811,0xf01204804880,0x135820701300f,0x1403809809ac2,0xf01e2000a080,0x1101e20008880,0xf01e20008880,0x2601e20009080,0x1101e20143080,0x1101e05008811,0x1201e04408811,0x1401e05009012,0x1101e0500a014,0x1101e03c0880f,0xf02203d61812,0x1101e04407811,0x1101e0440880f,0x1102204562011,0x2403c0900f,0x90000240e01c,0x280016281c,0x1400004000010,0x2204407800,0x1100003c07811,0x2a0440e011,0x1102204408811,0x2404807800,0xf00003c07812,0x140000000a00f,0x1101e0440880f,0x1201e04408811,0x8303800007812,0x1101e00143883,0x1100005008800,0x1201e00008800,0x5009000,0x140000000a000,0xf02203c0880f,0xf58c0480880f,0xf00004407811,0xf00003c07811,0x1100003c08811,0x11022b1c0e011,0x1201e00008800,0x140280000780f,0x1102203c0a014,0x1102203d61811,0x2c959003c08811,0x265109d81300f,0x1101e0440880f,0x1401e04408811,0x1401e0500a014,0x1101e0500a014,0x2ca02203c0880f,0x1101e0440880f,0xf02204407ac6,0x11022b2c08811,0x2601eb3007811,0x605e0bc1782f,0x2c402203008811,0x1102201806006,0xe02404807006,0x28910620c13026,0x2ce00c01966826,0x1105e04408806,0x1100c0440302f,0xe00c0bc08811,0xe05e04809012,0x2f05e20c4182f,0x1100c0bc03006,0x602404407011,0x1302604408811,0x1c02204408806,0x1300c044032c7,0x2e59e01808806,0x1100cb2c09011,0x60220180880e,0x600c01803011,0xe0240380900e,0x1102203803006,0xf20003c01811,0x1001e0400180f,0x301200d68003,0x900603c0180f,0xf02a00c0780f,0x900e0440180f,0x301e01c07803,0x1300603c07809,0x12403800c0780f,0x300600c35003,0xd300603c0180f,0x300e00c33803,0x26b00603c0380f,0x301e00d45003,0x2b40d434c07803,0xf00e01c078d3,0xf0d4af8352b6,0x301e00c07803,0xf00603c01807,0xf00e01c07803,0x2d31a6b49688d3,0x701e01c07ad4,0x301000c02003,0x400401007804,0x400401001809,0x400802805004,0x45900200200a,0x400801002004,0x400a01007b8a,0x400801402804,0x40100156a805,0x801e56802008,0x401e40002004,0x2d0080980200f,0x400800c02004,0xa0080100a00a,0x47ac010022d6,0x800801402005,0x4012010021a6,0x40060980202d,0xf00800c04003,0xa01e01001804,0x800802802004,0x4008010022c9,0x40080140200f,0x40100156b805,0xf00803c0400f,0x900403c00804,0x10120056c002,0x1340020080a002,0x4430140080780f,0x218e0086a802,0x2130160080780f,0x21be00936002,0xf00205007801,0xa01e0040780a,0xf01e03c00810,0xf01e0040a815,0xf0020440880f,0xb01e0040780b,0x1301e03c00810,0x103803c07801,0xa01e0040780a,0x11aa0040a001,0xb01e0040780b,0xf0280040a001,0xf01e0280780a,0xf0160280a00f,0xa01e03c0780a,0xb01f4240500f,0x2da1be3540780b,0xf01e37d6d8d5,0x45b202c0780b,0xa00800c02003,0x500805802004,0x1401001002804,0x2d00804002004,0x300600c13004,0x400602001804,0x101401401004,0x401401007804,0x80080280a00f,0x400801002014,0x400a010078b0,0x800ab7002804,0xf01003c54004,0x1007804]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_17 : List (List Nat) := [[w212,w253,w285,w357,w380,w421,w443],[w212,w253,w289,w357,w380,w421,w443,w454],[w78,w212,w253,w289,w357,w380,w421,w443],[w78,w212,w253,w289,w357,w421,w443],[w212,w253,w289,w357,w380,w421,w441,w443],[w212,w253,w289,w357,w380,w421,w443,w455],[w212,w253,w289,w380,w421,w443,w455],[w8,w212,w253,w289,w380,w421,w443],[w92,w212,w253,w289,w357,w380,w421,w443],[w212,w253,w289,w357,w380,w415,w443],[w212,w253,w289,w357,w380,w421,w443,w458],[w21,w212,w253,w289,w357,w380,w421,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_17 : LevelN true n92_T 8 n92_d8_17 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0xf0280500a014,0xfa1a03c0780f,0xf02204408811,0xf42803c0780f,0x2001e03c0780f,0xf01e0801682d,0x1101e03c0780f,0xf01e04408811,0xf01e03c0780f,0x2d02803c0a00f,0xf01e03c0a02d,0xf01e03c0780f,0xf01e03c0880f,0xf01e03c0780f,0xf01e0780780f,0xf01e03c0780f,0x1103c0440880f,0xf01e03c08811,0xf01e03c0780f,0xf02603c07820,0x300800c0780f,0x300801001803,0x400800c01803,0xa00801005003,0x40140100200a,0x40080100880f,0x400803c02004,0x400a07802004,0x500a0b402804,0x401e01402004,0xf00803c1680f,0x2600802002004,0x400803c07804,0x40080100780f,0x40260100200f,0x1c00801007804,0x80060200200f,0xa01002c04007,0x4a1c01004008,0x801003c07808,0x50100216f81b,0x801002004011,0x80260100400f,0xf0100200e004,0x700e01c07808,0x800e01c04008,0xb00e01c03808,0x801602c04008,0x1201003c05808,0xf02402007808,0x803608007808,0x801006c0d808,0x801006c1301b,0x801003c07808,0x801e0000400f,0x801003c07808,0x51000e02003826,0x801602005808,0xf0100981300f,0x1b01004407826,0x804c06c04026,0x801004c0400f,0xf01e04407813,0x71c801c0580f,0x44504c01c1300f,0x70b001c0d807,0x2000e02004007,0x75160b403826,0xb01e02c7200b,0x2d901606c058e4,0xb016aa004008,0x320363900582d,0x1202403c0d80f,0x2001e0b41000f,0x1b0100200d820,0x260360981681b,0x1301003c0782d,0x301004c0780f,0x800600c01804,0x300601002003,0xa01400c02004,0xa0140100200a,0x800802802004,0x400801002011,0x401e04802004,0x500803c02005,0x5800801407804,0x401001004005,0x400802007811,0x401e01007811,0x110080b402058,0x110b016008c46,0x1bf018b450b012,0x35c20b53680c,0x5805e0440182d,0x2f1be0bc6f811,0x2e0280281680a,0xe00c04417011,0xe01c03803011,0xf02203c16811,0x51205a01007804,0x1105c0440902e,0x150b00180882e,0x2e00c04408811,0x1100a04402815,0x605a04416811,0x1201e0b409006,0x2d01003c0400f,0x2d02604c16ae2,0x600803c1680f,0x401e01807813,0x12500a0157182d,0x14705c4d41782f,0x2e05d11e2115b,0x2e42e849c5b77,0x2d7018b556902e,0x26e04c030171c0,0x2e404ca301682d,0x2f05cb941682d,0x2105e0b81702f,0x2f05eb681702e,0xdf05e0b954adc,0x2d1be0bc1682d,0x120220b81782d,0x1205c044172cb,0x1e05c0480902e,0x2e03c0981702d,0x518a2e0b816ae6,0x2605c0440882e,0x2e04c0981702d,0x2e85ce0b816d16,0x2e0260b40e02e,0x2e905c07013013,0x2ea0260b80982d,0x502204408aeb,0x1100a04402811,0x1100a01408805,0x1b00a04402805,0x502206c02811,0x1100a04402811,0x10502204408805,0x390ce0cc19926,0x3989001402811,0x21803606c09039,0xd00ab4c1c839,0x2601a0e4e0805,0x507219c1682d,0x1b0360e41c805,0x3300ab6c1c839,0xdf0660e555005,0x110720cc1682d,0x502206c08811,0x3902404402812,0x1e00a0e402811,0x120720440881b,0x3904c06c1c81b,0x1307204c0281c,0x30061600e005,0xa0280b40502d,0x2d01e0100200f,0x801003c82811,0x1301e03c0000f,0x1500800009804,0x500a03c07813,0x2d443204a24811,0x2d04c2f4e10bd,0x600037c000df,0xe01c0180880e,0x60220b40880e,0x505a01403011,0x2d02401803011,0x12700004c09800,0xf01e4d800000,0x580b03c80780f,0xf01e03c078f2,0xf01203c07800,0x2d000024002ec,0xf00003c0002d,0xb000079000,0x3c0000f,0x1401e0400000f,0x5dc03d76800,16,0xf01e03c0780f,0xf00003c0780f,0x1e03c0780f,0xf01e03c0000f,0xf01e03c07800,0x1501e03c0000f,0xf02203c0a80f,0x2d00003c00011,0x707901c,0xf01e03c0780f,0xf01e00007800,0xf00003c0000f,0x80060100181c,0x300601002003,0x300801001803,0xa0140100200a,0x800802802004,0x4008010022cc,0x1e0080100200f,0x2d00a01002005,0x500801002805,0x801003c02008,0xf01e01013004,0x400803c07804,0x400803c0e004,0xa00800c02003,0x50e00801005004,0x45de01402004,0x800804402804,0x4026010022de,0x80060100180f,0x300601002003,0xa00801005003,0x400809804004,0x500803c02004,0x504c01402004,0x401003c02008,0xf00801007800,15]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_18 : List (List Nat) := [[w21,w212,w253,w289,w357,w380,w443],[w185,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w307,w357,w380,w443],[w59,w107,w212,w253,w357,w380,w443],[w59,w212,w253,w289,w380,w443,w455],[w59,w212,w253,w289,w357,w380,w443,w456],[w45,w212,w253,w289,w357,w380,w443],[w212,w289,w353,w357,w380,w443],[w56,w212,w289,w357,w380,w443],[w212,w253,w289,w375,w380,w443],[w76,w212,w253,w289,w380,w443],[w212,w253,w289,w357,w380,w416,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_18 : LevelN true n92_T 8 n92_d8_18 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x401200c0e004,0x1c008bc001809,0xa0200100800a,0x404c070022f1,0x1502a07002811,0x110380140a804,0x3c07004011,0x60280780f,0x300801001803,0x700616001805,0x1c00000c04008,0xa006a3416803,0x1402802004,0x80100280000a,0x140000500b,0xf00801402005,0x400001004004,0x80100140200f,0x50380b40001b,0xf0100000001c,0x1601e03c01808,0x1008004001816,0x301200c0b003,0x9006400018ff,0x1202400c0881f,0xf01e04401812,0x301204804803,0x130060700f00f,0x1603800c09af2,0x300600c20003,0x1f006ee40195c,0xf01e00c09003,0x1e01e00c09003,0x3520a3d3c803,0x1600600c0b00f,0x1f0240480f80f,0x1601e0480900f,0x301e1000b040,0x1200603c0180f,0x301e00c0900f,0x1f02403c0180f,0x1f5e60480f80f,0xf02403c09012,0x160000000b012,0x1e0981300f,0x5240380240e01c,0x120240c804800,0xf02404807832,0x2911b83700e000,0xe400005807800,0x2c00000016,0x1000005800010,0xf00004800032,0x9000,0x1c01e00000000,0x1c00003c07826,0xf06403c1900f,0xf02403c0900f,0x1e0986e000,0x1c0240440001c,0x320240000a812,0xf00004408812,0xf02400009012,0xf01e03c0000f,0x1200003c19012,0x481901c,0x1e03c0900f,0x1101e09808811,0x1102203c0880f,0x1101e0500880f,0x1e02203c0880f,0x1101e04c0880f,0x8104c09840811,0x140280517a826,0x1104c04408814,0x2601e03c08811,0xf01e03c07881,0x140280500a00f,0xf02204408811,0x2610203c0f01e,0x11102a4841082,0x1401e04408811,0x1401e0500a014,0x1101e05041082,0x2602204407811,0x8201e04408811,0x110220184080f,0x5230220300300c,0x605e04408806,0x1100c0bc08811,0x620a04417011,0x1100c04c08811,0x60220180e011,0x52600c04403013,0x605e0bc1782f,0x689804408811,0x2605c868af02e,0x2652620841026,0x65f0018032f7,0x2f05c01808811,0x2f05c0bc1782f,0x605e0bc41082,0x2e02201817806,0x602404417011,0x2602201808811,0x600c01808806,0x2605c208172f9,0x115f40180302e,0x800e02008811,0xb01002c04007,0x803602007808,0x80100200401b,0x8201002009813,0x801e0200401e,0xf01002009808,0x700e07804008,0x700e01c03808,0x801601c04008,0x80160200400b,0x8201e02007808,0x801003c04006,0x1b1040780400f,0x800c0200401b,0x80100200400f,0xf01e03c0400f,0x160200580b016,0xf01e0580b010,0xf89f4b57e2fb,0x120240440900f,0xf02204809012,0x90240243480f,0x690380700780f,0x1c0380240e809,0xf0d205834816,0xf0d31403480f,0xf0d204834812,0xf0d20483480f,0x6903a1a40e01c,0xf02c0580781c,0xf02404809012,0xf02c04809012,0xf02c0740e816,0xf01e04807812,0xf02403c07add,0x1201e0700781d,0x2fe02404807812,0x1201e04809012,0xf02404807812,0x1002004008810,0x1102004408010,0x1002c04007810,0xf02013808017,0x1402204008011,0xf02203c0880f,0x1101e03c0780f,0x110200440880f,0x1402005007810,0x4e02005008014,0xf02204407810,0x1102205c08811,0x1601e13807811,0xf02c0580b016,0x1202403c0b016,0x1202403c09012,0x160aa1540b00f,0x1201f144b780f,0x1201e04809012,0x550aa07007812,0x1201e0480781c,0xf01e03c0780f,0x1201e07007855,0x2ff02404807812,0x1201e04809012,0x140280500900f,0xf02204407814,0xf02204408811,0x1302a03d113a0,0x1102203c0a813,0x110220440880f,0x1401e0500a00f,0x1101e05009813,0xf01e03c0880f,0x1101e0440780f,0x1101e0440880f,0x1102204409811,0x1102a03c0980f,0x1102204408811,0x1102203c08811,0xf0220440780f,0x1102204c08811,0x1602c0580b011,0xf01e0440880f,0x1302603c09012,0x1102203c09813,0xf0240480780f,0xf02604c09813,0x1101e03c0780f,0xf02403c0880f,0x31ca00c05012,0x45300801007803,0x302400c02803,0x300603c0180f,0x44f0080240200f,0x2d00607004803,0xa00801005003,0xa00a0280900a,0xf01403c0500f,0xa02c01008004,0xe50140b405010,0xf00801402005,0xf00803c0200f,0xf01e03c07804,0x503801007804,0xf00a03c0280f,0x502201009004,0x504c0480280f,0x401e03c09012,0xf01e03c0200f,0xf01e03c0780f,0xf01e0440200f,0xe004]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_19 : List (List Nat) := [[w212,w253,w285,w289,w380,w443,w455],[w209,w212,w253,w289,w357,w380,w443],[w82,w212,w253,w289,w357,w380,w443],[w205,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w293,w357,w380,w443],[w212,w253,w289,w357,w383,w443],[w212,w253,w286,w357,w380,w443],[w78,w212,w218,w253,w289,w357,w380,w443],[w78,w198,w212,w253,w289,w357,w380,w443],[w182,w212,w253,w289,w357,w380,w443],[w78,w212,w241,w253,w289,w357,w380,w443],[w212,w226,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_19 : LevelN true n92_T 8 n92_d8_19 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x5e0000002f,0x52e02203008811,0x1102201806000,0x2e03c07817006,0x1302604c0e000,0x1300c01809800,0x1105e00008800,0x52f0220bc00017,0x2201808800,0x5c00017811,47,0xc00009800,0x1100004408806,0x2e0220000f02e,0x602604400012,0x2e00d4c009811,0x1105c0440301e,0x2201809811,0x600c01803011,0x2e0000b809800,0x1102204c03006,0x1702604c01811,0x1005204001817,0x301200c0b803,0x900607001826,0x1302600c08827,0xf04c04401813,0x304c09a98803,0x110060240980f,0x1701200c07827,0x300600c14803,0x2700609801826,0x36f800c09803,0x1300604c01a25,0x304e00c09813,0x1302609c13803,0x2902e0a40b827,0x2702604c09813,0x304e00c13803,0x2700609c01827,0x1304e04c13803,0x1304e04c09827,0x1302604c09813,0x801201c13008,0x170114c803809,0xb0200200800b,0x2604c03c04017,0x801e03c0e008,0x1301004c0d811,0x130260200881b,0x802204c09008,0x701603c0780f,0x2600e03c038e4,0x702601c0d807,0x1300e02004007,0x702604c03826,0xb01e02c7200b,0x1701606c05813,0xb01605c04008,0x3203604c05813,0x2601003c0d80f,0x1301e09807808,0x1b02604c07813,0x1303606c04008,0xf02604c0d813,0x802603c09808,0x1602c03c0780f,0x1602005808016,0x30460603c07816,0x1201e03e2c535,0x1202404809011,0x8401e03c08812,0xf01e02409009,0x1302604c04813,0x8402c02442013,0x45910803c42016,0x8402421009084,0x840242100780f,0x130262100980f,0x1602c03c42013,0x120240480900f,0x1301e0480900f,0x1201e04c09813,0xf01e03c0900f,0x1301e04c0780f,0x1201e0480900f,0x1202404809812,0x1201e0480900f,0x315800c05012,0x474401007803,0xf00603c01c5a,0x38b001004804,0x302400c02809,0x1300603c0180f,0xf01400c09803,0xa02c0100b004,0x1000803c0500f,0xa0200280b004,0xf01401405012,0xa0260280780a,0x501e03c02013,0xf00a0480200f,0x401e03c09004,0xf00803c0780f,0xf0260100780f,0xf00a04c0200f,0x401e01409004,0xf00803c07811,0xf01e0100780f,0xf01e04c0200f,0x501e01408804,0x50260480280f,0xf01e03c09012,0x1402804c0780f,0x1102203c0a014,0x110220440880f,0x1301ec1d8300f,0x1101e04c09813,0x1102204407811,0xf02805007811,0xf02604c09813,0xf01e04407811,0x1102203c0780f,0x1101e04c0880f,0x1302204407811,0x1301e04408811,0x140280500980f,0xf02204407814,0xf02204408811,0x1302603c09012,0x1102203c09813,0x110220440880f,0x1301e0480900f,0x1101e04c09813,0xf01e03c0880f,0x1101e0440780f,0x1101e0440880f,0x1102204409811,0x802403c0900f,0x90040200e007,0x266c01c03807,0x300e00803810,0xf400e01c13003,0x4b15201c03b08,0x80d201c03807,0x2600e01c05808,0x1c00001c04008,0xe02c03807,0x704c01c07807,0x700e0540381b,0xe01c04008,0x1302601c03812,0x2600e01c0f007,0x700e01c4881c,0x801201c038c4,0x701001c0e007,0x53900e1580381c,0x704c01c13007,0x700f4e87a807,0x700e01e9d86c,0x70160200406c,0x2600e03c03800,0x702a01c0d807,0x700e02004007,0x1300e01c07800,0x700e02c03813,0xe02004026,0x703c01c0381c,0x703807013007,0x1c0061ac03807,0x100064a18601c,0x3a7a00c0805a,0x1300604c01809,0x30220c004803,0x110060547b815,0x30fa7c00c0781e,0xf06003c01a2d,0x30120c404803,0x5a0064a894811,0x16000600c9c003,0x306000dfd003,0x174006078018f7,0x1c03800d17a2e,0x3003800c18803,0x309c200c01aa2,0x1e0603dc2d030,0x310b21695705a,0x300060c02d031,0x305c000c18003,0x300060c001af5,0xf70603dc18003,0x311060c4018830,0x1c0620c40e031,0xba720080100b,0x1c0020200800b,0xb02c02c0400b,0xb0163900500a,0x7e01602ea10f8,0x1602c05817,0x700e0000380b,0x801005c00007,0xb00002c0000b,0xb01600005800,0x1301002c04012,0x160000580b,0xb01002c05800,0xb00002d59008,0xb01600000016,0x22500040000b,0x900350c01009,0x100405001001,0x20140083e939,0xe80043e40107d,0x26f00000805802,0x100405c3d002,0xa01e0040a01c,0x1001404c00813,0x102a00008801,0xf00204400015,0xb55a006a200b,0x1000003c0080f,0x102200009801,0xa0280040a00a,0x100000400001,0xb55e0040a00b,0x20000b801,0xa0fa0283e814,0x1402c0507d,0xb0fa0283e80a,0x170f40007400b,0xb0000000b87d,0x587a]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_20 : List (List Nat) := [[w212,w253,w289,w310,w357,w380,w443],[w78,w212,w253,w289,w361,w380,w443],[w212,w253,w289,w361,w380,w443],[w78,w212,w253,w289,w355,w380,w443],[w212,w253,w266,w289,w380,w443],[w78,w212,w253,w289,w380,w443,w455],[w8,w78,w212,w253,w289,w380,w443],[w210,w212,w253,w289,w357,w380,w443],[w83,w212,w253,w289,w357,w380,w443],[w8,w212,w253,w289,w380,w455],[w210,w212,w253,w289,w380,w443,w455],[w157,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_20 : LevelN true n92_T 8 n92_d8_20 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x30063900180a,0x26006011d2804,0x401201013003,0x300a02401c5d,0x24000603c018c6,0xdc0060980e003,0x404c02801a95,0x2601402a70004,0xa9ba01008004,0x501439005010,0xa01e0287200a,0x1c008390050dc,0x400a0100281c,0x2601f4380200f,0xf00807007804,0x40220140e004,0x1100805402815,0x260260100780f,0x1203803c02013,0x401e03c08804,0xf00a2fc0280f,0x2600a0986e005,0x1c01e370078dc,0x861001c0e008,0x1c0114e80381c,0xb0420201080b,0x2603807004542,0x1b04c0700e008,0x1301004409012,0xb02404800013,0x704c01c00007,0x1500e06c03826,0x701002003807,0x1502601c0e000,0x1600005807,0xb00002c0000b,0xb5660200401e,0x1b00002c0000b,0x802406c0a815,0x4c04804026,0x803600009813,0x130260000d808,0x120000000901b,0x1302404809808,0x2608a08410845,0x1502a09a30177,0x2417220480a815,0x130269c00a812,0x450421140a815,0x2102a0840a821,0x1502408410812,0x1502a08409813,0x265be0480a815,0x1502604c0a812,0x1502405409812,0x1202204809813,0x802a04809812,0x4b01012c0381c,0xb02e0229d807,0x170160f40403d,0x804c07008808,0x150360441901c,0x120260200a812,0x701604809000,0x2600e0c803800,0x702401c0d807,0xe02004007,0x702604c0381c,0xb00002c0000b,0x1201600005800,0xb01605c04008,0x3203600005800,0x260100c80d832,0x1300004809008,0x801006c00032,0x1b0260480001b,0x802400000012,0x1702404809013,0x1102205c19833,0x1102204408811,0x1202404809011,0x1102604c09813,0x1102204408811,0x1202404808811,0x1302604c09812,0x1102204408811,0x1102204408811,0x1102204408813,0x1102204408811,0x1202404808811,0xc03807000012,0xa8007006000,0x2f0000bc00017,0x1c0220000b800,0x1103807000026,0x1200004c09813,0x1202404809012,0x2602e00000017,0x1e02409813026,0x130380000901e,0x1302600009813,0x1700005c09813,0x2100005c09000,23,0x2600009800,0x1204c09813012,0x1302604c00026,0x1302604c0e000,0x1302604800013,0x1302404c09012,0x1202404809812,0x1b6000700901b,0x360480d812,0x1b06406c09000,0x1b03606c0d832,0x1c00004c09012,0x1c01a00006891,0x3300005c00541,0x2e00019800,0x1c0000980e011,0x1202606c08832,0x2e04809000,0x261220c80b800,0x1203606c09032,0x1302604c0e000,0x2e00019000,0x1703600009012,0,0x120360980d832,0x6404c00012,0x1202606c09000,0x1302604c09012,0x1002e05c0b817,0x31502e0400b814,0x31701e09d8b017,0xf04f186a4b18,0x1302a04c04827,0xc01804c09815,0x548a8e03c14009,0x1301e0a118b19,0x1104e04409809,0xc02e05c0480c,0xc04e05c06017,0xc01809c0604b,0xc01804c09813,0x1301812c06028,0xc02604c0980c,0x2704e05c0b827,0x2702a04c09813,0x1305005c0b828,0x2704e04c09813,0x2702609c13815,0x1304e0a013ae1,0x1505009c09827,0x1304e0a009827,0x2802604c13813,0x23101004c14013,0x701202004807,0x1001605c0454a,0x802e02c08008,0x2e3010c6c0700f,0xe0220200780e,0x1201005409015,0x1301003c0900e,0x1101c04804012,0xb01e03808808,0x706401c10807,0x702406c03c64,0x1200e01c0a80e,0x1300e8d404008,0x702604c03a71,0xb06402c1080b,0x1203602c1080e,0x170100200900b,0x1301604c0580b,0xe0360380701b,0x1201c02171008,0xe0260c809832,0xe01004804012,0x1301c06c09012,0x801c0380901b,0x1101004807013,0x4b02204408811,0x1102204408811,0x1102204408811,0x1302204408811,0x1102e05c0b817,0x1202404408811,0x1302604c09012,0x1102204408813,0x1302404809012,0x1102204c09813,0x1102204408811,0x1202404809011,0x1702e04c09813,0x1702e0bc0b817,0x31d02ec700b82f,0x551640c7c08b1e,0x12a9c04591467,0x55246ec86a854f,0x1040269c809812,0x1102604c09813,0xc01803006011,0x1701805c0b80c,0x46a0185240b80c,0xc474031bc80c,0x1302603139013,0xc01804c09813,0xc02604c0980c,0x1702e05c0b80c,0x1302e05c0b817,0x1702604c09813,0x2cd02604c09813,0x1302749d7bae4,0x1302604c09813,0x1302754c09813,0x1302604c09813,0x13026c8c09813,0xc01803006013,0xc0180bc0600c,0xc0180300b80c,0x1101803006324,0xcaa80300600c,0xc0180480600c,0xc02604c0600c,0x1040260300600c,0x1701804c0600c,0xc0180300600c,0xc0180300600c,0xc0180300600c,0x130260300600c,0xc0180300600c,0x3702e04c0600c,0x1706e05c1b817,0x370260dc09837,0x2ce06e04c1b813,0x130274a17c2e5,0x1302604c09813,0x1302604c09813,0x1302604c09813,0x980d]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8_21 : List (List Nat) := [[w212,w253,w288,w289,w380,w443,w455],[w83,w212,w253,w289,w380,w443,w455]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l8_21 : LevelN true n92_T 8 n92_d8_21 :=
  levelStep_fast (nl := 560) (nx := n92_x7) (hintWords 2048 5 [0x605e0bc1782f,0x55502203008811,0x1102201806006,0x16d05c01a36811,0x1304c04c1723b,0x602604c09813,0x1102201809806,0x2f02205c0882f,0x602201aab011,0x605e04408811,0x1305c0bc1782e,0x602604c09813,0x1102201809806,0x6aae0b808806,0x1100c04817011,0x1102201809811,0x602604403013,0x2e0220197302e,0x1100c04c08806,0x602604403011,0x1305c04403011,0x600c0b80982e,0x32802204408813,0xc65203007237,0xe02e05ead00e,0x1701c0bc1082f,0x32d65803808b2b,0x1301c044072eb,0x1301c04c09813,0xe02403808812,0x2104205c09012,0x24d8d85b8a5817,0x23f47c5aca500e,0x130269cc0980e,0xe64604c09813,0x2102e04c0980e,0x2102e03810817,0x130260380b821,0x1301c04c09813,0x2e701c0840980e,0x13a520397d2e8,0xe02604c09813,0x130260380980e,0x1201c04c0980e,0x130240380980e,0x4809012]) n92_cfg n92_l7 n92_len7 rfl (by decide +kernel)
def n92_d8 : List (List Nat) := ((((n92_d8_0 ++ n92_d8_1) ++ (n92_d8_2 ++ (n92_d8_3 ++ n92_d8_4))) ++ ((n92_d8_5 ++ (n92_d8_6 ++ n92_d8_7)) ++ (n92_d8_8 ++ (n92_d8_9 ++ n92_d8_10)))) ++ (((n92_d8_11 ++ n92_d8_12) ++ (n92_d8_13 ++ (n92_d8_14 ++ n92_d8_15))) ++ ((n92_d8_16 ++ (n92_d8_17 ++ n92_d8_18)) ++ (n92_d8_19 ++ (n92_d8_20 ++ n92_d8_21)))))
theorem n92_l8 : LevelN true n92_T 8 n92_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n92_l8_0 n92_l8_1) (LevelN_append n92_l8_2 (LevelN_append n92_l8_3 n92_l8_4))) (LevelN_append (LevelN_append n92_l8_5 (LevelN_append n92_l8_6 n92_l8_7)) (LevelN_append n92_l8_8 (LevelN_append n92_l8_9 n92_l8_10)))) (LevelN_append (LevelN_append (LevelN_append n92_l8_11 n92_l8_12) (LevelN_append n92_l8_13 (LevelN_append n92_l8_14 n92_l8_15))) (LevelN_append (LevelN_append n92_l8_16 (LevelN_append n92_l8_17 n92_l8_18)) (LevelN_append n92_l8_19 (LevelN_append n92_l8_20 n92_l8_21)))))
def n92_x8 := toC16 n92_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len8 : 254 = n92_d8.length := by decide +kernel
def n92_d9_0 : List (List Nat) := [[w168,w212,w253,w289,w357,w380,w443],[w212,w253,w264,w289,w357,w380,w443],[w121,w212,w253,w289,w357,w380,w443],[w142,w212,w253,w289,w357,w380,w443],[w178,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w348,w357,w380,w443],[w43,w212,w253,w289,w357,w380,w443],[w151,w212,w253,w289,w357,w380,w443],[w191,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w368,w380,w443],[w86,w212,w253,w289,w357,w380,w443],[w153,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l9_0 : LevelN true n92_T 9 n92_d9_0 :=
  levelStep_fast (nl := 254) (nx := n92_x8) (hintWords 1024 6 [0x24090241405010,0x816044141004414,0x54100441704410,0x48160441005445,0x481041d0680c10,0x4c1704c1042508,0x40140240942810,0x824090500902414,0x58091140905c09,0x5c094300942c09,0x830144341005009,0x581005c1005c10,0x5c104381682c10,0x50450501005c10,0x50160510f05017,0x5c4505a0e05017,0x448174441705c16,0x25100581705817,0x24090240905009,0x24090240902409,0x24090240902409,0x24090240902409,0x40140241402409,0x50140401404014,0x40140401404017,0x40170501404014,0x240944c1102409,0x24098481402409,0x24094541102409,0x24094581502409,0x24098441202409,0x24094501602409,0x240945c1702409,0x24094601302409,0x50140501405014,0x50140501405014,0x5c170581605816,0x581605c1705c17,0x24fe0501005816,0x50140441002409,0x44100441405010,0x44140501005414,0x50100581404810,0x4c140501004814,0x501005c1404c10,0x50140240902409,0x5c0905c0905009,0x5c090580905809,0x50100500905c09,0x50100501005014,0x58140501005010,0x50100501005010,0x50140501405014,0x58140501405014,0x5c1705c1605816,0x58160581705c17,0x24090240902416,0x251902409024fe,0x24090241102409,0x24110240902415,0x24090261702409,0x24130240902412,0x24090251a02409,0x24090500902409,0x24090240902409,0x24090240902409,0x40140401402409,0x404b05c4b04017,0x40170401604016,0x114140411c05d1b,0x58144741405c14,0x114168701405c14,0x5d1f05c1705817,0x4781605c1605c4b,0x441103dfd04411,0x24140441103c14,0x44110440f02409,0x440f044110440f,0x480f0440f8780f,0x440f04c110440f,0x24140241487c11,0x24110441102409,0x3c090440904409,0x48c090980948809,0x50110441103c09,0x3c11044110440f,0x50140500f05014,0x3c1103c1103c14,0x3c0f0440f4900f,0x441103c1103c11,0x4411494110440f,0x242603d2603c11,0x44090240902409,0x24090240902409,0x24090240902409,0x24090240902409,0x24100501004409,0x24090240902527,0x8981012c1004414,0x4ac104a8104a410,0x4411025fd02410,0x8ac114b01104411,0x44098b4114b811,0x24090540902409,0x4c0090240904809,0x24094c40902409,0x12c110240904c09,0x453212c1112c11,0x4da334d23112c4b,0x59074dc1204812,0x4ea374e01405814,0x4fd3e4f53c4ec11,0x504155001104811,0x24090241104815,0x4d4504d4450d42,0x24160250b91546,0x24120254802522,0x2409048120244b,0x528095241202409,0x48165301652c09,0x594e0481253416,0x544165401253c16,0x481254d5204816,0x561570495655554,0x48120495b56959,0x578125755c04812,0x2561049600495f,0x24090240902409,0x24090240958814,0x24110240998414,0x25640440902409,0x26630440902409,0x25679900902409,0x26660480902409,0x256904c0902409,0x26699a00902409,0x24090240902409,0x24090440902409,0x24090240902409,0x400f0240902409,0x40110401104011,0x4014040140400f,0x440f0440f04014,0x440f03c0f03c0f,0x3c110440f0440f,0x44110456c04411,0x44110980f5b40f,0x50110441104415,0x5c11044110456e,0x4411044110456f,0x24090241104411,0x44110481104411,0x4c110441104811,0x241704c1104411,0x24110241102417,0x24110441102409,0x4c090480904809,0x44110440904c09,0x5c110441104411,0x4c120481204811,0x44110441304c13,0x44110441104411,0x44110441104411,0x44110441104811,0x48110441104c11,0x24090241204812,0x24090240902409,0x24090240904409,0x24090240902409,0x44090240902409,0x54100441011410,0x24090244502410,0x114100481402409,0x441004c1005410,0x24110241104411,0x466e0240902409,0x44130441204571,0x48110241502415,0x441504c1104811,0x24090480904c15,0x5409024095c009,0x240904c0902409,0x44110541204c12,0x54140541505411,0x54110444505414,0x2411044150544b,0x12c150481202409,0x54150481205415,0x541504c1304c13,0x24110241702445,0x2409044110244b,0x12c090481102409,0x440904c0905409,0x54450441111417,0x114170481105415,0x441504c1305412,0x444b0441105411,0x44130441204572,0x12c110541204415,0x54110541304412,0x24150481304813,0x50090240902409,0x240905c0902409,0x44090240904409,0x24090241102409,0x24120240902412,0x257304c0902409,0x257404c0902409,0x24090240902409,0x24090240902409,0x24090240904409,0x40110240902409,0x40110401104011,0x40130401204012,0x44110441104013,0x44110441104411,0x44110441104411,0x44110441304411,0x481204812]) n92_cfg n92_l8 n92_len8 rfl (by decide +kernel)
def n92_d9_1 : List (List Nat) := [[w204,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w380,w443,w451],[w3,w212,w253,w289,w357,w380,w443],[w156,w212,w253,w289,w357,w380,w443],[w212,w225,w253,w289,w357,w380,w443],[w212,w253,w289,w354,w357,w380,w443],[w54,w212,w253,w289,w357,w380,w443],[w127,w212,w253,w289,w357,w380,w443],[w212,w238,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w374,w380,w443],[w87,w212,w253,w289,w357,w380,w443],[w131,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l9_1 : LevelN true n92_T 9 n92_d9_1 :=
  levelStep_fast (nl := 254) (nx := n92_x8) (hintWords 1024 6 [0x5d090701304c13,0x5dc1405d7605175,0x98110717a5e578,0x4c1109a410717b,0x557d0557c05411,0x717f0457e04c15,0x79430727907812,0x250c0240902412,0x26470242602417,0x241e0241502413,0x4c130240902549,0x9f8170980902413,0x78130541504c17,0x4d8105c1760017,0x541504c1760813,0x701e0998309813,0x4e830701361013,0x6181304c1504c15,0x628136241362187,0x6141c04e8204c1c,0x24090240902409,0x24090240902409,0x24090240902409,0x24090240902413,0x40170401702409,0x40170401304013,0x40130401304017,0x24090240905c09,0x4c1304c1305009,0x4c13a2d8d6318b,0x24090440904c13,0x4c13a300902409,0x4c1304c1304c13,0x24090440904c13,0x4c1304c0902409,0x24090480904c13,0x4c096380902409,0x4c134001304c09,0x5c1304c1305013,0x4c1363c1304413,0x4c130441304413,0x48130441304c13,0x481304c13a3413,0x5c0905c0902409,0x4c099200948c09,0x528098840904c09,0x24090241304c09,0x5c1705c1704c09,0x5c1704c1304c13,0x4c1305c1305c17,0x4c1304c1304c13,0x4c13a419264590,0x4c13a441304c13,0x4c1304c1304c13,0x4c1304c1304d94,0x259304c1304c13,0x50090240902409,0x24096540902409,0x44090240965809,0x65c150240902409,0x660110240902409,0x2409a500902409,0x25000240904809,0x24090240902409,0x24090240902409,0x24090240902409,0x402604c0902409,0x40150401304297,0x4017041990401e,0x4c150541304013,0x4c1c0782666826,0x54130541307013,0x4c4b04d9b04c13,0x440f0701304c1c,0x240fa681102411,0x440f0501405014,0x441103e4c04411,0x3d4b4a00f04411,0x44110981705c26,0x440f0441103c14,0x440f6741104411,0x440fa701104411,0x480f0440fa740f,0x440f04c110440f,0x441105011a7811,0x44110441103c11,0x500f0501403c11,0x3c1103c1405014,0x3c0f03c1103c11,0x440f0441103c16,0x440f0441103e9f,0x3c110441168811,0x410d0402603c17,0x50100441005010,0x4009041a304010,0x5c100440904014,0x5c100581005810,0x44140441005c10,0x44100441005014,0x5c140501004411,0x50100501005010,0x501005c1405010,0x44110441105014,0x50110501105011,0x50100441105011,0x50140441005414,0x501405010a8812,0x5c140481069416,0x501004c1404c10,0x5c110581105811,0x581605c1704417,0x241641c1605816,0x48120581602416,0x58160581105012,0x581104811051a6,0x50110481505816,0x4c1669c1605014,0x438160581604c16,0x4a4140581605014,0x4845114120524a,0x494f0581605812,0x50146641705d80,0x58160501205014,0x501404812049a8,0x58140581205012,0x5045048146a416,0x50140581404812,0x49aa0501705012,0x6ac170481204812,0x5816048176b012,0x4011041ad05812,0x42ac0400904009,0x40110440f05011,0x44110401104411,0x401603c1104011,0x44110401203c11,0x40170441104013,0x441003c1004010,0x3c100441004410,0x5c1005c1005810,0x44110401103c10,0x40110401104414,0x4014040140400f,0x440f0440f04014,0x440f03c0f03c0f,0x3c110440f0440f,0x44110441704411,0x44110580f0580f,0x24111141102411,0x441105c1405017,0x44110441104411,0x48120481204445,0x441104c1304c13,0x44110441104415,0x44110441104411,0x44110481104411,0x4c110441104811,0x441104c1104411,0x44110501104411,0x48120481104411,0x441304c1304c12,0x44110441104411,0x44110441104411,0x4c110441104411,0x48120481104411,0x40100501004012,0x4410050100444b,0x41af0401005410,0x48090401404009,0x4c100541005810,0x50140501004410,0x50140441404410,0x48110441004410,0x50100581405010,0x50110441004c10,0x40110441404411,0x44140501104014,0x44130441204414,0x48110501505014,0x4c110481604416,0x481204c1504415,0x48100581405010,0x4c1304c1005414,0x581204c1205010,0x24150241505415,0x44110441105c15,0x44150541705411,0x48120501405011,0x48120541505c15,0x4c1304c1305415,0x50170501705415,0x464b12c1112c17,0x44150541505c11,0x4c150494d12c12,0x50170501105413,0x501404411046a6,0x5c140481105011,0x4c13054126a016,0x44110441104414,0x441304412045b0,0x44120441204415,0x48130541105413,0x40110401504813,0x404b0400904009,0x44110441005011,0x44110441104410,0x40120441104011,0x44110401204411,0x40130441104013,0x44100441004010,0x48100441004410,0x4c1004c1004810,0x44100441004410,0x44140441104011,0x40130401204012,0x44110441104013,0x44110441104411,0x44110441104411,0x44110441104412,0x48120441104413,0x4812]) n92_cfg n92_l8 n92_len8 rfl (by decide +kernel)
def n92_d9_2 : List (List Nat) := [[w212,w252,w253,w289,w357,w380,w443],[w212,w253,w289,w357,w380,w443,w453],[w4,w212,w253,w289,w357,w380,w443],[w134,w212,w253,w289,w357,w380,w443],[w212,w253,w265,w289,w357,w380,w443],[w212,w253,w289,w357,w376,w380,w443],[w90,w212,w253,w289,w357,w380,w443],[w75,w212,w253,w289,w357,w380,w443],[w212,w253,w267,w289,w357,w380,w443],[w212,w253,w289,w357,w380,w421,w443],[w59,w212,w253,w289,w357,w380,w443],[w212,w253,w285,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l9_2 : LevelN true n92_T 9 n92_d9_2 :=
  levelStep_fast (nl := 254) (nx := n92_x8) (hintWords 1024 6 [0x5c170241742417,0x5c140501702417,0x54130524e4a814,0x59508a01604c15,0x5c1704c1360417,0x5c110501304c13,0x4c11052a505c17,0x55b10541705411,0x59b20441704c15,0x59a705c1705c12,0x50140501405012,0x4c150501305014,0x50130501605016,0x4c140501304c13,0x51b30501305015,0x4c1704c1305016,0x5c1304c1604c15,0x4c130581305c13,0x40100501004017,0x4c10050100511b,0x58100581004c10,0x401004c1004c10,0x401304009041b4,0x50140501005009,0x501004c1004c10,0x4c100581405010,0x4c1004c1304c14,0x4c1304c1305010,0x4c140501405013,0x4c1104c1304c13,0x4c1104013041b5,0x4c1304eb404c14,0x4c1304c1304c13,0x40130401104c13,0x4c1304c1304c11,0x42b304c1204c13,0x4c1604c1204013,0x4c1304c1304db6,0x6dc130241302413,0x4c1104c1704c13,0x4c1104c1304db8,0x4c1304c1304c11,0x4eb604c1204c11,0x4c1304c1204c13,0x470170501705017,0x4c130524f4ac14,0x59518a41604c13,0x4c1304c1360813,0x52a70501705014,0x501604c1304c13,0x4c13051a905817,0x4c130501304c13,0x51b90501304c13,0x4c1304c1304c16,0x4c1304c1304c13,0x4c1304c1304c13,0x40090401404013,0x4c13041ba04009,0x50100501404410,0x50140441004414,0x5013050106ec15,0x5814048106f011,0x50140481405010,0x50100401004017,0x541004c1005010,0x5c100581005810,0x50100501004c10,0x50100501004c10,0x40140501005010,0x501304c1404c13,0x50140501404c14,0x58130501304c14,0x4c1704c1305813,0x581304c1604c17,0x440f0501405014,0x240f12c1102411,0x441103c110440f,0x3c120480f04411,0x440f04c1304c13,0x50116f41105011,0x440f0440faf011,0x44110441103c11,0x4c1303c120480f,0x44110440f04c13,0x480f0440f04411,0x440f0480f0440f,0x4c110440f04c11,0x441103c1104411,0x3c0f03c0f03c11,0x441103c1103c11,0x441104c110440f,0x1141203c1203c11,0x44110444505014,0x54110441104411,0x44090441104411,0x5484b0480904415,0x441504c1305412,0x50110441104411,0x44110441104411,0x48110441504414,0x4c130541211414,0x44110441104414,0x44110441104411,0x44110441104411,0x44110441104411,0x44150441104411,0x54110441104411,0x44110481104411,0x54110441104c11,0x440f0541204c12,0xaf4110240f02411,0x440f050110440f,0x44110440f05011,0xaf80f0440f04411,0x440f0480f0440f,0x54110440f04c11,0x440f0501405014,0x44110441103c11,0x4c1503d5312c0f,0x3c110440f05413,0x500f0441104411,0x501304c1403c14,0x4411044110440f,0x3c0f03c0f03c11,0x441103c1103c11,0x4411054110440f,0x441503c1303c11,0x44090440904411,0x4414044110444b,0x44110441704411,0x44110441104411,0x44120441104411,0x44110441304411,0x44170581605c13,0x44110441104411,0x48120481112c11,0x441304c1304c12,0x58110441104411,0x48120481104411,0x441304c1304c12,0x44110441104411,0x44110441104411,0x48110441104411,0x44110441304411,0x50140481204812,0x24110440f05014,0x440f0240f70411,0x44110441103c11,0x62c2603c120480f,0x50110440f09990,0x440f0440f05011,0x441103c1404411,0x48120480f04411,0x50140501403c14,0x441103c110440f,0x3c110441103c11,0x4c110440f04811,0x440f708110440f,0x70c120440f0440f,0x440f0440f0440f,0x3c110440f0440f,0x4411045c404411,0x510f0480f0480f,0x9492c4900f47414,0x45725c41103e53,0x3d555522a8880f,0x4f9c7025c67140f,0x66991631830240f,0x501103c140500f,0x3c160500f045b0,0x699c9050147200f,0x51b9051b30500f,0x440f0440f0440f,0x480f0440f70c12,0x72dca03c120480f,0x441203ecbb280f,0x44157381103c0f,0x741cf0441503c11,0x441103dd274411,0x735cc03ec9b200f,0x4c0f04dd474c0f,0x24110440f759d5,0x440fb54110240f,0x50110440f05011,0x441103c110440f,0x3c110441103c11,0x4c110440f40411,0x5014b58110440f,0x44110440f05014,0x44110441103e55,0x6342603d564b40f,0x3c110440f09992,0x500f0441104411,0x501403c1405014,0x440f0440f05014,0x440f0440f0440f,0x440f0441103c12,0x440f0441103dd9,0x3c110441176811,0x50140502603ddb,0x44090441103c14,0x441103c0903eda,0x3c11044110440f,0x4c130700f56133,0x44140441103c1c,0x3edc04414045dd,0x50110441103c11,0x3c11044110440f,0x4c130500f05014,0x440f0441103c14,0x440f77c1104411,0x440fb781104411,0x480f0440fb7c0f,0x3c1103e0004411,0x440f7280f03c11,0x440f04c110440f,0x3c110440f04411,0x4411045e204411,0x700f04c0f]) n92_cfg n92_l8 n92_len8 rfl (by decide +kernel)
def n92_d9_3 : List (List Nat) := [[w212,w253,w289,w357,w380,w443,w454],[w6,w212,w253,w289,w357,w380,w443],[w78,w212,w253,w289,w357,w380,w443],[w212,w253,w289,w356,w357,w380,w443],[w212,w253,w289,w357,w380,w443,w455],[w212,w253,w289,w380,w443,w455],[w8,w212,w253,w289,w357,w380,w443],[w8,w212,w253,w289,w380,w443],[w92,w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l9_3 : LevelN true n92_T 9 n92_d9_3 :=
  levelStep_fast (nl := 254) (nx := n92_x8) (hintWords 1024 6 [0x4b81105c1405017,0x441304c110465e,0x610139ad598ca24,0x78c1304c1304c13,0x241304c1302413,0x4c110441405011,0x50170501704413,0x5c1304c1304c13,0x501304c1304c13,0x72c110441104411,0x441304411b6411,0x4e0004c1304c11,0x4c1104c1104c11,0x441104c1304413,0x4c130441104c13,0x481304c1304c13,0x790130481304c13,0x441103c1104411,0x3ee30440903c09,0x441103c1404411,0x440f0441103c14,0x44110440f04411,0x79ee40440f0440f,0xb98120440f0440f,0x50140501304411,0x440f0441103c14,0x5693503c1104411,0x3c1304c1304c0f,0x44110440f04411,0x4c0f0501403c11,0x3c1103c1304c13,0x3c0f03c0f03c11,0x4c110441104411,0x441103c110440f,0x4c0f0441104413,0x25e950c1c04c0f,0x69c1cba5ea0241c,0xbadec0501605016,0x7581c7b8260441c,0x7bc150441204426,0x7c412054157c015,0x481304c13bc011,0x478160591004812,0x541209a594d826,0x49614bc1204815,0x719304c136141c,0x581205aa805826,0x58166841204815,0x581304c17049ad,0x730120481505412,0x4c1cb5c12099cd,0x48120481207013,0x4df4049f304c12,0x481204c1304812,0x441705c1705c13,0x44110441104411,0x44090441504409,0x48120481104411,0x441304c1304c12,0x44110441104411,0x44110441504414,0x48120481104411,0x441304c1304c12,0x44110441104411,0x44110441104411,0x44110441104411,0x45040441104411,0x44110441204411,0x441104c1104412,0x44130441104411,0x48120481104411,0x441705c1705c12,0x4c13044119684b,0x48130441504c15,0x4d8604c125704b,0x4df504c1304c13,0x440904c1304c09,0x4c130441105c17,0x48130441504c15,0x4c1304c1205c17,0x4c1304c1704c13,0x44130441404c13,0x44130441504415,0x441304412045cf,0x441304c1104413,0x4813046f404c11,0x44150481304415,0x7dc130441104c11,0x481304c1304c13,0x4c120481304813,0x45f604c1204813,0x47c1705d1104411,0x8c2235b25b4c925,0x4c13621879a95d,0x7e41304df866d94,0x5ea005ea905da2,0x5c1304c1705dab,0x741c405c1304c17,0xbc41304de2b61da,0x4ee0be41304dfa,0x7ec1304ef87cc13,0x4411045f741013,0x444b0440904409,0x44110441404411,0x44110441104417,0x44110441104411,0x44110481104411,0x5c130441104811,0x44110441705c17,0x44150441104411,0x48120481104415,0x441304c1304c12,0x44110441104411,0x48110441504415,0x4c1304c1204812,0x44110441104413,0x44110441104411,0x44110441104411,0x44110441204411,0x4c110441104412,0x481204c11045f7,0x12c1112c1104812,0x441105c1105c11,0x48110481104411,0x5c17449037dc13,0x48119704b0444b,0x4c13624125784b,0x4811aa8170444b,0x4c1305c126b017,0x4412045d104417,0x481304af204413,0x4c0904c1504df4,0x4c1504c1304c09,0x441304c1404c13,0x441504c1304c11,0x490304c1304c11,0x481504c1304c12,0x5c170441104412,0x465d12c1105c17,0x12c120441304c11,0x4c13628130495f,0x441705c1104c13,0x5c120441304c11,0x4c1304c1304817,0x748110441104411,0x4c1104c1104811,0x44110481104811,0x48130441104c13,0x1304813]) n92_cfg n92_l8 n92_len8 rfl (by decide +kernel)
def n92_d9 : List (List Nat) := ((n92_d9_0 ++ n92_d9_1) ++ (n92_d9_2 ++ n92_d9_3))
theorem n92_l9 : LevelN true n92_T 9 n92_d9 := (LevelN_append (LevelN_append n92_l9_0 n92_l9_1) (LevelN_append n92_l9_2 n92_l9_3))
def n92_x9 := toC16 n92_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len9 : 45 = n92_d9.length := by decide +kernel
def n92_d10_0 : List (List Nat) := [[w212,w253,w289,w357,w380,w443]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l10_0 : LevelN true n92_T 10 n92_d10_0 :=
  levelStep_fast (nl := 45) (nx := n92_x9) (hintWords 512 7 [0x4c6070280c01fefe,0x4c25f098441e0d05,0x43a1b0c85c2a6504,0x4562913894467b0f,0x4622f169f442793b,0x47e3d4a8e46e3519,0x51ea323914869b20,0x4a24f2692d263b48,0x24950a7d3a5529]) n92_cfg n92_l9 n92_len9 rfl (by decide +kernel)
def n92_d10 : List (List Nat) := n92_d10_0
theorem n92_l10 : LevelN true n92_T 10 n92_d10 := n92_l10_0
def n92_x10 := toC16 n92_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len10 : 1 = n92_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_L : LowN true n92_R n92_T 11 :=
  lowSearch n92_B n92_l10 (by decide +kernel)


def raw : Nat := 11574255460429639296
def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n92_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 15) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n92_B n92_L h hlt

end PEqualNP.Outside.V_meta_127168__k13

theorem PEqualNP.Outside.V_meta_127168__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574255460429639296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574255460429639296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127168__k13.upper, PEqualNP.Outside.V_meta_127168__k13.lower⟩
