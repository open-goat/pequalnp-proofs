import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129479__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17506321826814554866
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 13889313184910721216
def w7 : Nat := 868082074056920076
def w8 : Nat := 12731870419501494448
def w9 : Nat := 16927600444109941482
def w10 : Nat := 4919131752989213764
def w11 : Nat := 3472328296227680304
def w12 : Nat := 17207390840222969548
def w13 : Nat := 18082228416801733360
def w14 : Nat := 18374966859414961920
def w15 : Nat := 12249977906276641280
def w16 : Nat := 17149969068787297792
def w17 : Nat := 18158790778715962368
def w18 : Nat := 14916149568230969088
def w19 : Nat := 15924971278159633664
def w20 : Nat := 17072280789786094828
def w21 : Nat := 6845575888801652480
def w22 : Nat := 11574427654092267680
def w23 : Nat := 18229723555195321596
def w24 : Nat := 14902075604643794638
def w25 : Nat := 17654379923751630080
def w26 : Nat := 4957412933946328268
def w27 : Nat := 5832250510525092080
def w28 : Nat := 6124988953138320640
def w29 : Nat := 3674993371882992384
def w30 : Nat := 17294086455919964160
def w31 : Nat := 1080880403494997760
def w32 : Nat := 216176080698999552
def w33 : Nat := 17577817561837401072
def w34 : Nat := 18216212550151634124
def w35 : Nat := 14973571339666640844
def w36 : Nat := 13892690936171643084
def w37 : Nat := 2459565876494606882
def w38 : Nat := 9838263505978427528
def w39 : Nat := 16204198715729174752
def w40 : Nat := 15914838024376868060
def w41 : Nat := 5787213827046133840
def w42 : Nat := 14699973487531969536
def w43 : Nat := 71776119077928960
def w44 : Nat := 216454188421414896
def w45 : Nat := 57646071807790284
def w46 : Nat := 18229445395933298688
def w47 : Nat := 18442521884633399280
def w48 : Nat := 70931694147600384
def w49 : Nat := 144940844032650990
def w50 : Nat := 14757170082422194176
def w51 : Nat := 18229710309516177648
def w52 : Nat := 1009069022735560430
def w53 : Nat := 18446462603027742720
def w54 : Nat := 2521771846362145314
def w55 : Nat := 72056494543077120
def w56 : Nat := 17365863605790044400
def w57 : Nat := 17294087486712115440
def w58 : Nat := 2449995727284216354
def w59 : Nat := 18374686483949813760
def w60 : Nat := 18158513701785698304
def w61 : Nat := 287949932034195696
def w62 : Nat := 70932724939751664
def w63 : Nat := 2497847057451721386
def w64 : Nat := 3742548397101429744
def w65 : Nat := 18226345803934399728
def w66 : Nat := 12259548201515919906
def w67 : Nat := 17361657973812822000
def w68 : Nat := 1085086035472220160
def w69 : Nat := 18389041707765399552
def w70 : Nat := 18446727516610621680
def w71 : Nat := 2459715994191571626
def w72 : Nat := 18432387754677305088
def w73 : Nat := 18158778615368577264
def w74 : Nat := 18442240478376099840
def w75 : Nat := 17365598692207165440
def w76 : Nat := 18226349102469283824
def w77 : Nat := 14700029562624999168
def w78 : Nat := 14754017507706719424
def w79 : Nat := 17216398176918761196
def w80 : Nat := 17365880098464464880
def w81 : Nat := 14699974363705298124
def w82 : Nat := 17207390986251857646
def w83 : Nat := 2497846473336168994
def w84 : Nat := 17149970090989514478
def w85 : Nat := 18384256633160204288
def w86 : Nat := 18298404497500732912
def w87 : Nat := 2521734316937904128
def w88 : Nat := 18374723867345166848
def w89 : Nat := 71776265106817058
def w90 : Nat := 18302049378547658992
def w91 : Nat := 18437172829282500352
def w92 : Nat := 2450238573325123328
def w93 : Nat := 18378344610675883788
def w94 : Nat := 17510262536618963712
def w95 : Nat := 17578393774649966592
def w96 : Nat := 3746713415867891712
def w97 : Nat := 17365019232399323388
def w98 : Nat := 57421771435671756
def w99 : Nat := 3675217672255110912
def w100 : Nat := 18374967735588290508
def w101 : Nat := 18374742559042843392
def w102 : Nat := 15983518966682279376
def w103 : Nat := 4222124651642880
def w104 : Nat := 1080863910820577280
def w105 : Nat := 18374950366740541440
def w106 : Nat := 71777149870080240
def w107 : Nat := 18432332555757604044
def w108 : Nat := 18442505391958978800
def w109 : Nat := 18446742978492890880
def w110 : Nat := 280375465148160
def w111 : Nat := 287948901242044416
def w112 : Nat := 18375530908880142336
def w113 : Nat := 18445898553562562304
def w114 : Nat := 216453157629263616
def w115 : Nat := 71209853409623292
def w116 : Nat := 18158791861047721212
def w117 : Nat := 11719107999768421026
def w118 : Nat := 17581771474371280896
def w119 : Nat := 18378064183671128064
def w120 : Nat := 18443084903306428416
def w121 : Nat := 936467247734390784
def w122 : Nat := 18378077429350272012
def w123 : Nat := 936480493413534732
def w124 : Nat := 18446686903399861248
def w125 : Nat := 18226067696211984384
def w126 : Nat := 278107722415344
def w127 : Nat := 3526372316402430192
def w128 : Nat := 18226332609794863344
def w129 : Nat := 14699749187159851008
def w130 : Nat := 3732415143318664140
def w131 : Nat := 12295014589755599520
def w132 : Nat := 3746767223218188528
def w133 : Nat := 3746769490960921344
def w134 : Nat := 14771749606609898496
def w135 : Nat := 18432372086636605632
def w136 : Nat := 57702146900819916
def w137 : Nat := 18432388630850633676
def w138 : Nat := 18432108255385485516
def w139 : Nat := 18446463479201071308
def w140 : Nat := 17365019180859715824
def w141 : Nat := 18389305796714557488
def w142 : Nat := 17577549349719638016
def w143 : Nat := 14771525306237779968
def w144 : Nat := 18230554734446506224
def w145 : Nat := 3459029428208726256
def w146 : Nat := 14771737443262513392
def w147 : Nat := 14757382013288497344
def w148 : Nat := 18158777584576425984
def w149 : Nat := 3472540227093983472
def w150 : Nat := 3688729501932519408
def w151 : Nat := 18389322083230547712
def w152 : Nat := 14754073788958179312
def w153 : Nat := 3689292520605548544
def w154 : Nat := 3692670220326862848
def w155 : Nat := 4553983649262010368
def w156 : Nat := 12259398667934507554
def w157 : Nat := 12249978636421081770
def w158 : Nat := 18229723503655714032
def w159 : Nat := 14771750482783227084
def w160 : Nat := 18384537154654240546
def w161 : Nat := 18446500132451983906
def w162 : Nat := 15986934255957377024
def w163 : Nat := 225176545447116
def w164 : Nat := 70932776479359228
def w165 : Nat := 278159262022908
def w166 : Nat := 864704322795998208
def w167 : Nat := 3377751260921868
def w168 : Nat := 868068828377776128
def w169 : Nat := 1084258154755919628
def w170 : Nat := 18432107379212156928
def w171 : Nat := 57420895262343168
def w172 : Nat := 18374910784321932288
def w173 : Nat := 71776995251257548
def w174 : Nat := 12297679264776069666
def w175 : Nat := 17578658688232845552
def w176 : Nat := 3688504376926679856
def w177 : Nat := 14757394382794312704
def w178 : Nat := 14757170958595522764
def w179 : Nat := 18446687779573189836
def w180 : Nat := 187647121205930
def w181 : Nat := 1085350949055099120
def w182 : Nat := 14974465448778661116
def w183 : Nat := 18420003542893920160
def w184 : Nat := 18446743665687658400
def w185 : Nat := 26740122793738240
def w186 : Nat := 17289262675069488332
def w187 : Nat := 17216923606038006988
def w188 : Nat := 18446650250148948650
def w189 : Nat := 1012760212119882764
def w190 : Nat := 6149008514797120170
def w191 : Nat := 14974412466062085324
def w192 : Nat := 1012762419733073422
def w193 : Nat := 17216698429492559872
def w194 : Nat := 262705969688302
def w195 : Nat := 18446639212082995360
def w196 : Nat := 6872211557990727680
def w197 : Nat := 18084767257870336000
def w198 : Nat := 275951648832250
def w199 : Nat := 18446550907555369040
def w200 : Nat := 12659337080509235200
def w201 : Nat := 12297641735351828480
def w202 : Nat := 71776849222369450
def w203 : Nat := 14757432788391882478
def w204 : Nat := 6148820867675914240
def w205 : Nat := 12297791853048793224
def w206 : Nat := 9838301035402668714
def w207 : Nat := 17361376567555522560
def w208 : Nat := 14757448241684217084
def w209 : Nat := 18374967890207113200
def w210 : Nat := 264913582878960
def w211 : Nat := 12659524727630441130
def w212 : Nat := 11574438692158220970
def w213 : Nat := 18085043209519168250
def w214 : Nat := 18014673391583296000
def w215 : Nat := 70369817935872250
def w216 : Nat := 17721934948970067440
def w217 : Nat := 11596945995831746800
def w218 : Nat := 18062524867779689130
def w219 : Nat := 768438411859724970
def w220 : Nat := 6147507294877799760
def w221 : Nat := 67555025218437360
def w222 : Nat := 18422818335611355050
def w223 : Nat := 47851476196393130
def w224 : Nat := 18398892576032751360
def w225 : Nat := 18446727515178967200
def w226 : Nat := 18446744069414636748
def w227 : Nat := 6148914689804861440
def w228 : Nat := 18422818331322010760
def w229 : Nat := 18422818334753475720
def w230 : Nat := 18446462603011031040
def w231 : Nat := 281470695165132
def w232 : Nat := 18398892961728613512
def w233 : Nat := 18446744069414584320
def w234 : Nat := 6148909170771886080
def w235 : Nat := 18422818335600213896
def w236 : Nat := 23925738092625920
def w237 : Nat := 12297818344407081120
def w238 : Nat := 18446738553244920490
def w239 : Nat := 18446744070559910988
def w240 : Nat := 4919140583441976396
def w241 : Nat := 6148925727870812160
def w242 : Nat := 18446744009268330240
def w243 : Nat := 14757395255531719884
def w244 : Nat := 12297834900074352720
def w245 : Nat := 18422818331321958400
def w246 : Nat := 18446744072846101640
def w247 : Nat := 18374967589559402410
def w248 : Nat := 18422818332179837730
def w249 : Nat := 3435973836
def w250 : Nat := 18446556426571633920
def w251 : Nat := 23925742382022570
def w252 : Nat := 71777149864509600
def w253 : Nat := 18398892597507587840
def w254 : Nat := 18446744072837188812
def w255 : Nat := 18446744072850558156
def w256 : Nat := 1083695195960115200
def w257 : Nat := 1083695196212432650
def w258 : Nat := 1085102592318504960
def w259 : Nat := 18446462963805061120
def w260 : Nat := 18445336677098516720
def w261 : Nat := 23925741524143240
def w262 : Nat := 18446744073692839680
def w263 : Nat := 18446462603014373376
def w264 : Nat := 18422818331335327948
def w265 : Nat := 281105609588650
def w266 : Nat := 18422818331333099520
def w267 : Nat := 18422818335611289600
def w268 : Nat := 4289396650
def w269 : Nat := 18446727516605051040
def w270 : Nat := 18422818334744562824
def w271 : Nat := 18398892593229332480
def w272 : Nat := 18446744009279471520
def w273 : Nat := 14719114370068302984
def w274 : Nat := 18398892962585378730
def w275 : Nat := 3679778592517075746
def w276 : Nat := 724809124739156490
def w277 : Nat := 281105609588480
def w278 : Nat := 17723336826295808240
def w279 : Nat := 18422818335600213760
def w280 : Nat := 9838338562536295628
def w281 : Nat := 12297904438458240204
def w282 : Nat := 18085043209350738160
def w283 : Nat := 18445336677350178800
def w284 : Nat := 1083695196211777280
def w285 : Nat := 18446744073709486080
def w286 : Nat := 6148909175066849520
def w287 : Nat := 6148914692668172970
def w288 : Nat := 12297834898642698240
def w289 : Nat := 18446556426588323840
def w290 : Nat := 6149064807501843660
def w291 : Nat := 4919281869540871372
def w292 : Nat := 12297818345838735600
def w293 : Nat := 17723342345244569840
def w294 : Nat := 12297829379609775308
def w295 : Nat := 6148914689804878916
def w296 : Nat := 12297829379609757832
def w297 : Nat := 1085102592318508044
def w298 : Nat := 281470681795788
def w299 : Nat := 17361641481391042800
def w300 : Nat := 52428
def w301 : Nat := 18422818335602442018
def w302 : Nat := 18422818335602442154
def w303 : Nat := 18446727516408508656
def w304 : Nat := 18446738554609203962
def w305 : Nat := 11038200695306
def w306 : Nat := 18446738553531251386
def w307 : Nat := 18446744009271672624
def w308 : Nat := 18446727516357980400
def w309 : Nat := 18446738554592361210
def w310 : Nat := 11038234380810
def w311 : Nat := 18422818332177609506
def w312 : Nat := 18422818335600213930
def w313 : Nat := 18446727512315658240
def w314 : Nat := 18446744072277893280
def w315 : Nat := 4294901760
def w316 : Nat := 13249115114700
def w317 : Nat := 6148920208837839370
def w318 : Nat := 11040929262250
def w319 : Nat := 18446744052229144490
def w320 : Nat := 42960814250
def w321 : Nat := 12297818344412651760
def w322 : Nat := 6148914691230946560
def w323 : Nat := 18374966923839471370
def w324 : Nat := 281062659915680
def w325 : Nat := 18422818292661026720
def w326 : Nat := 18446744072277895850
def w327 : Nat := 3431517320
def w328 : Nat := 14738254668489084040
def w329 : Nat := 18422593451123684130
def w330 : Nat := 18446743708637331370
def w331 : Nat := 281470681743360
def w332 : Nat := 19140593910074572
def w333 : Nat := 14757170082422246604
def w334 : Nat := 1085102592486935050
def w335 : Nat := 71777214289019050
def w336 : Nat := 18446744073703980970
def w337 : Nat := 1085102592570822410
def w338 : Nat := 12297829379609722880
def w339 : Nat := 23925740955937450
def w340 : Nat := 18446743704342364160
def w341 : Nat := 47851476200849646
def w342 : Nat := 13369548
def w343 : Nat := 18445336677350834170
def w344 : Nat := 18446744069431296000
def w345 : Nat := 18446743705201357602
def w346 : Nat := 18422537230001831850
def w347 : Nat := 3722844263963833122
def w348 : Nat := 12297829382461893120
def w349 : Nat := 281470681808640
def w350 : Nat := 18446462968083251200
def w351 : Nat := 3684563667122271010
def w352 : Nat := 18446463333172183210
def w353 : Nat := 18398892597513093120
def w354 : Nat := 18446744070559943884
def w355 : Nat := 18085032171453214960
def w356 : Nat := 18446733035559383280
def w357 : Nat := 18445336634384776960
def w358 : Nat := 6149102336926023680
def w359 : Nat := 17723347864361761530
def w360 : Nat := 12297735556049141760
def w361 : Nat := 12297641736497188044
def w362 : Nat := 4919131755279862988
def w363 : Nat := 18446738554676574970
def w364 : Nat := 18446650247285637120
def w365 : Nat := 18446738554508144880
def w366 : Nat := 18446743708626190080
def w367 : Nat := 18446743708623961890
def w368 : Nat := 18446743708620619520
def w369 : Nat := 1085102592318507530
def w370 : Nat := 150121132903628
def w371 : Nat := 18446556422293422080
def w372 : Nat := 187650557144814
def w373 : Nat := 71777214277877760
def w374 : Nat := 12321755120565660330
def w375 : Nat := 14699973487545339084
def w376 : Nat := 15987178196928613580
def w377 : Nat := 9838263507123752140
def w378 : Nat := 361700864106168320
def w379 : Nat := 18446744073456906480
def w380 : Nat := 12297829383618359022
def w381 : Nat := 17361641481340517628
def w382 : Nat := 18374967589572771822
def w383 : Nat := 71776484133437440
def w384 : Nat := 14757395258954271880
def w385 : Nat := 1085102592570167050
def w386 : Nat := 14699974071660891340
def w387 : Nat := 18374779942438196480
def w388 : Nat := 1085091554252554240
def w389 : Nat := 1085091554420981760
def w390 : Nat := 17361652519204354810
def w391 : Nat := 9838338564826909900
def w392 : Nat := 18443929259501223680
def w393 : Nat := 18398892232440938240
def w394 : Nat := 12297923203170304000
def w395 : Nat := 6148820869966580940
def w396 : Nat := 75058848517324
def w397 : Nat := 18446743708637331200
def w398 : Nat := 18446650250148904960
def w399 : Nat := 18446738554676572400
def w400 : Nat := 6148909172203540560
def w401 : Nat := 17723336826464235760
def w402 : Nat := 6148820870539182080
def w403 : Nat := 17216961134889585868
def w404 : Nat := 18422801799976120320
def w405 : Nat := 23925716634501360
def w406 : Nat := 19365474975141068
def w407 : Nat := 18445320141726085360
def w408 : Nat := 18422537229990625280
def w409 : Nat := 17361658016762494960
def w410 : Nat := 16535624093440
def w411 : Nat := 14738254960537947340
def w412 : Nat := 17363048856022937840
def w413 : Nat := 17361641479790960800
def w414 : Nat := 17723342345412999930
def w415 : Nat := 361700864274598410
def w416 : Nat := 18398892597518729130
def w417 : Nat := 23925738103767210
def w418 : Nat := 18446556426588367530
def w419 : Nat := 93823560624810
def w420 : Nat := 6148914689804913868
def w421 : Nat := 18422818292650540800
def w422 : Nat := 6148914694099763200
def w423 : Nat := 12297829383904624640
def w424 : Nat := 18446468122060718080
def w425 : Nat := 16557098928650
def w426 : Nat := 64424509450
def w427 : Nat := 4222189075824650
def w428 : Nat := 2863311530
def w429 : Nat := 18446743343565111040
def w430 : Nat := 18446733035643597040
def w431 : Nat := 18443929280991789040
def w432 : Nat := 1082287799853387520
def w433 : Nat := 18085032171537428720
def w434 : Nat := 17361641477096128704
def w435 : Nat := 12297829381327709798
def w436 : Nat := 12297818345552404704
def w437 : Nat := 12297829380182385186
def w438 : Nat := 18085043209384424178
def w439 : Nat := 18445336677350309874
def w440 : Nat := 1083695196211908354
def w441 : Nat := 18446743708637331234
def w442 : Nat := 281105609588514
def w443 : Nat := 4280483618
def w444 : Nat := 6148909174494187728
def w445 : Nat := 18446727513174700272
def w446 : Nat := 3435921408
def w447 : Nat := 281474117664768
def w448 : Nat := 18446650249003641514
def w449 : Nat := 187649411820202
def w450 : Nat := 275955017382650
def w451 : Nat := 18446742978479521536
def w452 : Nat := 18446473637792516618
def w453 : Nat := 1085097073470802442
def w454 : Nat := 17361652519339096826
def w455 : Nat := 11040356600458
def w456 : Nat := 18446727513174650928
def w457 : Nat := 12297818345552407788
def w458 : Nat := 1145326668
def w459 : Nat := 18446650248717314730
def w460 : Nat := 1085097073453959690
def w461 : Nat := 17361652519372782330
def w462 : Nat := 187649984473770
def w463 : Nat := 18446742978476179200
def w464 : Nat := 281474976645120
def w465 : Nat := 9838254676670991564
def w466 : Nat := 9838267922350132428
def w467 : Nat := 18446744070846238800
def w468 : Nat := 1431654480
def w469 : Nat := 4919127340053482700
def w470 : Nat := 12321744061024870560
def w471 : Nat := 12297829339512220160
def w472 : Nat := 6148914669756110080
def w473 : Nat := 18422818335600213770
def w474 : Nat := 18085043209518512880
def w475 : Nat := 723401749855603210
def w476 : Nat := 71776484150149120
def w477 : Nat := 11059540789770
def w478 : Nat := 14738254668480171144
def w479 : Nat := 3684563667120042786
def w480 : Nat := 18377781652131741450
def w481 : Nat := 18446744069425725610
def w482 : Nat := 18446650245854003200
def w483 : Nat := 38281180957114504
def w484 : Nat := 18422818335615811566
def w485 : Nat := 14757394966909865096
def w486 : Nat := 14757395258963184776
def w487 : Nat := 281470681808810
def w488 : Nat := 14738254668493540556
def w489 : Nat := 71777214294589440
def w490 : Nat := 23925738098196480
def w491 : Nat := 12297923206033615530
def w492 : Nat := 12297641735351872170
def w493 : Nat := 18374967954631622400
def w494 : Nat := 730144440490
def w495 : Nat := 14719114078019439820
def w496 : Nat := 47851476185251840
def w497 : Nat := 18446462603027742890
def w498 : Nat := 38281184384175308
def w499 : Nat := 47851479623453934
def w500 : Nat := 1145359564
def w501 : Nat := 4919281870686178508
def w502 : Nat := 18085032167242465280
def w503 : Nat := 361711902172119040
def w504 : Nat := 18446744072277852160
def w505 : Nat := 9838113389426822348
def w506 : Nat := 18446556425156689920
def w507 : Nat := 18374966859426103210
def w508 : Nat := 4294945450
def w509 : Nat := 18446650246712992290
def w510 : Nat := 18446650250132236800
def w511 : Nat := 75062284438732
def w512 : Nat := 1085102592571148810
def w513 : Nat := 14757320200119176396
def w514 : Nat := 18446744069414628010
def w515 : Nat := 18446744073692839850
def w516 : Nat := 14757245141270711500
def w517 : Nat := 18374967589559402240
def w518 : Nat := 18374966859414962090
def w519 : Nat := 18446743343548399360
def w520 : Nat := 18446744071705251020
def w521 : Nat := 2290666700
def w522 : Nat := 17723336822169272320
def w523 : Nat := 723407247245312000
def w524 : Nat := 18446744070846218240
def w525 : Nat := 4919056696431398092
def w526 : Nat := 6124988955990490880
def w527 : Nat := 23925373037117440
def w528 : Nat := 12297818341543772160
def w529 : Nat := 14699973487540882568
def w530 : Nat := 18446727513747312720
def w531 : Nat := 150117696982220
def w532 : Nat := 12297641736783462400
def w533 : Nat := 18446518892869189632
def w534 : Nat := 72001514649996492
def w535 : Nat := 2290649224
def w536 : Nat := 187647121223406
def w537 : Nat := 17361641481205773556
def w538 : Nat := 1145324612
def w539 : Nat := 18446650250148913698
def w540 : Nat := 12297829382477490926
def w541 : Nat := 12297829382464121378
def w542 : Nat := 18446462603027742924
def w543 : Nat := 12297829383618341546
def w544 : Nat := 12297829380182420138
def w545 : Nat := 17361641481340514544
def w546 : Nat := 18446462603027795148
def w547 : Nat := 12297829382473051886
def w548 : Nat := 12297829382472999458
def w549 : Nat := 18446462599591821312
def w550 : Nat := 12321754755499010730
def w551 : Nat := 18374967950353367040
def w552 : Nat := 18446462598732840960
def w553 : Nat := 12297829382472990720
def w554 : Nat := 6148914691236495360
def w555 : Nat := 12297829383904668330
def w556 : Nat := 12297829379609766570
def w557 : Nat := 281474117717196
def w558 : Nat := 12249977906287782570
def w559 : Nat := 12297829383904688890
def w560 : Nat := 12297829379609725450
def w561 : Nat := 6148914691236517120
def w562 : Nat := 12297829747545254570
def w563 : Nat := 14757394382794312908
def w564 : Nat := 6148914689810432000
def w565 : Nat := 57420898684947660
def w566 : Nat := 18446556426588345600
def w567 : Nat := 6148821232748134400
def w568 : Nat := 12297818344238653600
def w569 : Nat := 6148909172119326800
def w570 : Nat := 4919131752989248716
def w571 : Nat := 18422818335611354880
def w572 : Nat := 9838263505978445004
def w573 : Nat := 18398892597513158400
def w574 : Nat := 18085043209603382010
def w575 : Nat := 723401728212339210
def w576 : Nat := 723407247413742090
def w577 : Nat := 47851841268613290
def w578 : Nat := 18422817605466914730
def w579 : Nat := 11141290
def w580 : Nat := 18446744073709529770
def w581 : Nat := 93823560581120
def w582 : Nat := 187647121162240
def w583 : Nat := 43690
def w584 : Nat := 281470681787050
def w585 : Nat := 18446462603027786410
def w586 : Nat := 12297904441321516782
def w587 : Nat := 18374966859428331468
def w588 : Nat := 4294963440
def w589 : Nat := 18446744073709551360
def w590 : Nat := 1095216660480
def w591 : Nat := 18446463698244403200
def w592 : Nat := 225179981368524

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w6,w0],[w5,w6],[w7,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w5,w8],[w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w2,w3],[w10,w5,w3],[w5,w6,w3],[w11,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1944458809204022012
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[(0,1,2)]),(0,[(2,0,2)]),(1,[(3,1,2)]),(2,[(3,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,9,11,12],[0,1,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,512,2048,4096]
def s5_QM : List Nat := [1,2,256,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1,7,4,6,10,11,13,14,5,12,16,19,20],[37,15,17,18,21,29,30,9,31,32,33,34,35,39,8,22],[23,24,25,26,27,28,36,38,40,41,42,43,44,45]]
def s5_d_3 : List (List Nat) := [[w12,w3,w13,w14],[w15,w16,w12,w3],[w15,w0,w3,w17],[w15,w0,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [4]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4_0 : List (List Nat) := [[w5,w0,w3,w1,w14],[w5,w0,w19,w3,w14],[w5,w0,w20,w3,w14],[w5,w20,w3,w14],[w21,w5,w0,w3,w14],[w22,w5,w0,w23,w14],[w5,w0,w24,w3,w14],[w5,w0,w3,w25,w14],[w4,w5,w0,w23,w14],[w4,w11,w5,w0,w14],[w5,w0,w12,w3,w14],[w5,w12,w3,w14],[w5,w0,w3,w13,w14],[w15,w0,w12,w3,w14],[w15,w12,w3,w14],[w26,w15,w3,w14],[w15,w0,w3,w13,w14],[w27,w15,w0,w3,w14],[w15,w0,w3,w23,w14],[w11,w15,w0,w3,w14],[w28,w0,w3,w23,w14],[w11,w28,w0,w3,w14],[w29,w5,w3,w23,w14],[w5,w0,w30,w23,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 53 [6967104022674285856,64198723586367553,2442116762588840993,1417634129980]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w31,w5,w0,w23,w14],[w5,w0,w3,w17,w14],[w32,w5,w0,w3,w14],[w5,w0,w18,w3,w14],[w31,w11,w5,w0,w14],[w5,w0,w3,w33,w14],[w5,w0,w3,w34,w14],[w31,w5,w35,w3,w14],[w5,w0,w35,w3,w14],[w5,w35,w3,w14],[w31,w5,w36,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 9 [62062569363]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ s5_d_4_1)
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 s5_l_4_1)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 35 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := [[w37,w5,w0,w3,w14],[w22,w5,w0,w3,w14],[w4,w5,w0,w3,w14],[w15,w5,w0,w3,w14],[w15,w0,w3,w14],[w28,w0,w3,w14],[w5,w0,w3,w23,w14],[w11,w5,w0,w3,w14],[w29,w5,w0,w3,w14],[w5,w0,w30,w3,w14],[w31,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 35) (nx := s5_x_4) (decHints s5_P 229 [16154888030606462467,14393333644395041,167389788188881170,153275292998379443,5520044256736772622,2314885414948844322,8965577520708640800,12340110009034771522,15837778766996970420,160769699911691211,4590104052105980674,5908764153715212483,4520405343902191843,14209173493036315445,2535865218604684733,5842589646167543840,12812986969017700833,5963259455575634645,225]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 11 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 11) (nx := s5_x_5) (decHints s5_P 26 [12686758487659317251,1246154804488796978,155]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 2893606913523066920
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,32]
def s6_QM : List Nat := [1,2,4,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,3,2]]
def s6_d_1 : List (List Nat) := [[w38,w22],[w4,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w38,w5,w3],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [4896]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3182967604875373612
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32]
def s7_QM : List Nat := [1,2,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w0,w39],[w40,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w2,w3],[w37,w0,w3],[w22,w0,w3],[w41,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7378697629483820646
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 5 15 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_1 : List (List Nat) := [[w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 2 := lowSearch s8_B s8_l_1 (by decide +kernel)

def s9_T : Nat := 3233633873789201632
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false),(14757395258967641292,2,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,1024,2048,8192]
def s9_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,6,1,4,9,11,10,8,3,7,5]]
def s9_d_3 : List (List Nat) := [[w5,w6,w42,w3],[w5,w0,w18,w3],[w11,w5,w42,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 3 [1186]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 3 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w5,w6,w0,w3,w14],[w11,w5,w0,w3,w14],[w5,w42,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 22 [4774521934178487043,105976450]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 16 [7023809049999049472,1505]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 201539158568338124
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,512]
def s10_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2784]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 767875453316237992
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,512,2048]
def s11_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2016]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 787579002338282222
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s12_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12306273760625339080
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 211109453807616750
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512]
def s14_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 623758066183571624
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 201798729211899616
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (14757395258967641292,4,[2,3,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(14757395258967641292,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[3,1,4],false),(12297641735351828480,4,[1,2,3],false),(1085086035472220160,4,[0,1,3],false),(17361641481138401520,4,[1,0,3,4],false),(71777214294589695,4,[1,2,0,4],false),(18374966859414961920,4,[0,1,2,4],false),(3689348814741910323,4,[0,3,2,4],false),(2459565876494606882,3,[3,2,4],false),(47851476196393130,3,[1,2,4],false),(1080880403494997760,3,[0,1,4],false)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(2,0,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,0,2)]),(0,[(0,0,2)]),(0,[(1,1,2),(0,0,2)]),(1,[(2,0,1),(0,1,3)]),(4,[(1,0,2)]),(0,[(0,0,3)]),(10,[(2,0,1)]),(4,[(1,0,1)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(5,[(1,0,1)]),(0,[(0,0,2),(1,4,1)]),(1,[(0,1,3)]),(6,[(1,0,1)]),(0,[(0,2,3),(1,1,2)]),(0,[(3,2,3),(1,1,2)]),(0,[(0,0,3),(1,4,1)]),(1,[(0,1,2)]),(5,[(1,0,2)]),(6,[(1,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,4,2)]),(5,[(2,0,1)]),(0,[(2,0,1),(3,4,3)]),(0,[(0,0,2),(3,4,3)]),(1,[(3,1,2)]),(0,[(2,0,2),(1,4,1)]),(0,[(2,0,2),(3,4,3)]),(0,[(3,1,3),(1,1,2)]),(0,[(3,1,2),(1,1,3)]),(0,[(3,1,3)]),(1,[(3,1,2),(3,4,3)]),(7,[(0,0,2)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(1,1,2)]),(0,[(3,1,2),(0,0,3)]),(9,[(3,1,2)]),(0,[(3,0,3)]),(0,[(3,0,3),(1,1,2)]),(0,[(3,1,2),(3,0,3)]),(10,[(0,0,2)]),(0,[(1,1,2),(0,4,3)]),(0,[(3,2,3),(2,4,1)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,2,3),(3,1,2)]),(0,[(0,2,3),(1,4,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,9,10,11,13,14,15,18,19,22,23,25],[0,1,2,3,4,8,12,16,17,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,262144,524288,4194304,8388608,33554432]
def s16_QM : List Nat := [1,2,4,8,16,256,4096,65536,131072,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 70 70 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,2,10,1,3,11,7,14,9,0,12,13,4,15,17,6],[8,30,33,40,39,16,41,24,35,31,71,84,98,104,28,34],[70,72,74,26,77,79,80,86,88,101,32,81,82,85,87,103],[47,48,50,73,75,76,78,29,83,89,91,92,99,100,27,111],[115,188,210,211,55,90,93,94,95,105,106,18,23,107,108,117],[121,128,173,179,180,195,197,199,25,102,116,118,122,123,124,125],[126,127,129,130,131,138,142,145,146,147,148,163,169,170,182,189],[190,191,192,198,201,212,216,20,42,96,97,109,110,112,113,114],[132,133,134,135,136,137,143,144,149,44,151,152,153,154,155,156],[157,158,159,160,161,162,164,165,167,168,171,174,175,176,177,181],[183,184,186,187,194,196,200,207,208,209,213,214,215,220,221,222],[57,223,225,37,251,252,19,22,60,119,120,139,140,141,150,45],[46,166,172,178,185,193,202,203,204,205,54,206,217,218,219,224],[227,228,229,230,232,233,235,236,237,238,240,241,242,64,243,245],[246,38,65,248,249,253,255,256,258,259,260,261,43,36,49,56],[58,226,59,231,234,62,63,239,244,51,66,247,67,52,68,250],[69,254,257,262,263,61,21,53]]
def s16_d_3 : List (List Nat) := [[w43,w44,w5,w0],[w45,w5,w46,w47],[w48,w44,w5,w0],[w49,w50,w51,w14],[w52,w50,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 5 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w45,w37,w3,w47,w53],[w54,w0,w3,w47,w53],[w45,w31,w37,w3,w53],[w31,w54,w0,w3,w53],[w55,w37,w0,w3,w14],[w54,w0,w56,w14,w53],[w54,w0,w57,w14,w53],[w58,w0,w56,w14,w53],[w44,w5,w0,w14,w53],[w5,w0,w46,w59,w47],[w43,w5,w0,w46,w47],[w5,w0,w60,w46,w47],[w48,w5,w0,w46,w47],[w44,w5,w0,w46,w14],[w45,w5,w23,w47,w53],[w61,w5,w0,w14,w53],[w45,w5,w3,w46,w14],[w62,w5,w0,w46,w14],[w63,w0,w56,w14,w53],[w64,w5,w0,w65,w53],[w66,w0,w67,w14,w53],[w68,w5,w0,w69,w47],[w31,w5,w0,w69,w70],[w71,w0,w56,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 11 [13169207212553468764,4031]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w2,w51,w14,w72,w53],[w50,w2,w46,w51,w14],[w5,w0,w73,w14,w53],[w50,w2,w3,w14,w74],[w50,w2,w3,w75,w14],[w43,w5,w0,w76,w53],[w5,w77,w0,w56,w53],[w78,w79,w3,w14,w53],[w55,w5,w0,w80,w14],[w81,w82,w3,w14,w53],[w0,w82,w56,w14,w53],[w83,w0,w56,w14,w53],[w0,w84,w57,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 3 [130603279]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := (s16_d_4_0 ++ s16_d_4_1)
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append s16_l_4_0 s16_l_4_1)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 37 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w37,w0,w3,w14,w85,w53],[w37,w0,w86,w14,w53],[w37,w87,w0,w3,w14,w53],[w37,w0,w3,w88,w14,w53],[w89,w37,w0,w3,w14,w53],[w37,w0,w90,w14,w53],[w37,w0,w3,w14,w91,w53],[w92,w37,w0,w3,w14,w53],[w37,w0,w3,w14,w93,w53],[w37,w0,w3,w94,w14,w53],[w37,w0,w3,w95,w14,w53],[w37,w0,w3,w65,w14,w53],[w37,w0,w65,w14,w53],[w37,w96,w0,w3,w14,w53],[w37,w42,w0,w3,w47,w53],[w31,w37,w42,w0,w3,w53],[w37,w0,w3,w97,w14,w53],[w37,w0,w3,w14,w69,w53],[w98,w37,w0,w3,w47,w53],[w98,w31,w37,w0,w3,w53],[w37,w0,w3,w51,w14,w53],[w37,w0,w51,w14,w53],[w37,w0,w3,w14,w72,w53],[w37,w99,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 35 [1957766982722610971,4571911074347705015,1953378598964126140,945628871007215531]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w37,w0,w3,w14,w100,w53],[w37,w0,w3,w101,w14,w53],[w0,w102,w3,w14,w47,w53],[w0,w102,w3,w14,w53],[w31,w37,w0,w14,w47,w53],[w68,w37,w0,w14,w47,w53],[w37,w0,w3,w59,w47,w53],[w43,w37,w0,w3,w47,w53],[w37,w0,w3,w14,w74,w53],[w103,w37,w0,w3,w14,w53],[w104,w37,w0,w3,w14,w53],[w37,w0,w3,w75,w14,w53],[w31,w37,w0,w14,w53,w70],[w31,w37,w0,w3,w59,w53],[w43,w31,w37,w0,w3,w53],[w37,w0,w3,w105,w14,w53],[w106,w37,w0,w3,w14,w53],[w37,w3,w59,w14,w107,w53],[w45,w37,w3,w59,w14,w53],[w45,w37,w3,w14,w53],[w37,w0,w3,w14,w108,w53],[w43,w37,w0,w3,w59,w14],[w37,w0,w3,w59,w14,w109],[w37,w0,w67,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 37 [18112502858433403207,7740353738772791990,6641527108082915014,512215404]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w110,w43,w37,w0,w3,w14],[w43,w54,w0,w3,w14,w53],[w54,w0,w3,w14,w53],[w43,w58,w0,w3,w14,w53],[w43,w37,w0,w56,w14,w53],[w37,w0,w3,w56,w14,w53],[w37,w0,w56,w14,w53],[w43,w37,w0,w57,w14,w53],[w5,w0,w46,w14,w47,w53],[w5,w0,w46,w14,w47],[w5,w0,w23,w59,w47,w53],[w43,w5,w0,w23,w47,w53],[w5,w0,w17,w14,w53,w70],[w106,w5,w0,w23,w14,w53],[w111,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w112,w53],[w5,w0,w46,w51,w14,w53],[w5,w0,w3,w46,w59,w14],[w43,w5,w0,w3,w46,w14],[w5,w0,w46,w51,w14],[w5,w0,w3,w60,w46,w14],[w5,w0,w3,w46,w14,w113],[w48,w5,w0,w3,w46,w14],[w114,w5,w0,w3,w46,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 83 [14031210627332691068,7740234989825727849,12880239740389608406,15947757370213905751,13486929428553141282,14681770291902962882,338848742139754696,2100089965144857792,37]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w45,w5,w3,w23,w14,w53],[w115,w5,w0,w3,w14,w53],[w5,w0,w3,w116,w14,w53],[w117,w0,w3,w14,w93,w53],[w117,w0,w3,w94,w14,w53],[w117,w0,w3,w95,w14,w53],[w117,w0,w3,w59,w14,w53],[w43,w117,w0,w3,w14,w53],[w5,w0,w3,w118,w14,w53],[w5,w0,w3,w14,w119,w53],[w5,w0,w3,w14,w120,w53],[w121,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w122,w53],[w123,w5,w0,w3,w14,w53],[w63,w0,w3,w65,w14,w53],[w63,w0,w65,w14,w53],[w63,w0,w3,w14,w53,w124],[w63,w96,w0,w3,w14,w53],[w63,w42,w0,w3,w47,w53],[w63,w0,w3,w14,w53,w109],[w43,w63,w0,w3,w14,w53],[w5,w42,w0,w65,w47,w53],[w5,w0,w65,w14,w53,w124],[w96,w5,w0,w65,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 29 [5288706691183004684,13176482158378961205,60727]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w5,w0,w3,w125,w14,w53],[w5,w0,w125,w65,w14,w53],[w126,w5,w0,w65,w14,w53],[w5,w0,w65,w14,w53,w109],[w43,w5,w0,w65,w14,w53],[w127,w96,w5,w0,w14,w53],[w5,w0,w128,w14,w53],[w5,w129,w0,w3,w47,w53],[w96,w5,w0,w3,w47,w53],[w31,w96,w5,w0,w3,w53],[w130,w5,w3,w14,w53],[w131,w42,w0,w3,w47,w53],[w64,w5,w42,w0,w3,w53],[w68,w5,w42,w0,w47,w53],[w31,w5,w42,w0,w53,w70],[w132,w5,w0,w3,w14,w53],[w133,w5,w0,w3,w14,w53],[w5,w0,w134,w3,w14,w53],[w5,w42,w0,w56,w14,w53],[w5,w0,w3,w14,w135,w53],[w136,w5,w0,w3,w14,w53],[w5,w0,w67,w14,w137,w53],[w5,w0,w3,w14,w138,w53],[w66,w0,w3,w14,w53,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 29 [13077093946636809545,6094270714352646008,39700147]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w66,w0,w3,w14,w69,w53],[w66,w0,w3,w59,w14,w53],[w110,w66,w0,w3,w14,w53],[w5,w0,w140,w14,w53],[w5,w0,w3,w69,w47,w53],[w31,w5,w0,w3,w69,w53],[w5,w0,w3,w14,w69,w70],[w68,w5,w0,w3,w14,w69],[w98,w68,w5,w0,w47,w53],[w98,w31,w5,w0,w53,w70],[w5,w0,w3,w14,w141,w53],[w98,w5,w0,w67,w14,w53],[w5,w0,w3,w142,w14,w53],[w5,w0,w143,w144,w14,w53],[w5,w0,w144,w14,w53],[w145,w5,w0,w143,w14,w53],[w5,w0,w146,w3,w14,w53],[w29,w5,w147,w3,w14,w53],[w29,w5,w0,w56,w14,w53],[w71,w0,w3,w51,w14,w53],[w71,w0,w51,w14,w53],[w71,w0,w3,w14,w72,w53],[w71,w99,w0,w3,w14,w53],[w71,w0,w3,w59,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 32 [15204416293470431759,4304666779424194527,12722938764429986956,7735500017266]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w43,w71,w0,w3,w14,w53],[w5,w0,w51,w14,w72,w53],[w99,w5,w0,w51,w14,w53],[w5,w50,w0,w46,w51,w14],[w5,w0,w148,w51,w14,w53],[w62,w5,w0,w51,w14,w53],[w5,w0,w51,w59,w14,w53],[w43,w5,w0,w51,w14,w53],[w149,w99,w5,w0,w14,w53],[w5,w0,w3,w59,w72,w53],[w99,w50,w2,w3,w14,w53],[w43,w99,w5,w0,w3,w53],[w150,w5,w0,w3,w14,w53],[w5,w50,w0,w3,w14,w74],[w5,w50,w0,w3,w75,w14],[w5,w50,w0,w56,w14,w53],[w5,w0,w3,w59,w151,w53],[w5,w0,w76,w14,w53],[w5,w77,w0,w3,w47,w53],[w43,w5,w77,w0,w3,w53],[w5,w152,w0,w3,w14,w53],[w153,w5,w78,w3,w14,w53],[w45,w153,w5,w3,w14,w53],[w153,w5,w81,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 45 [18139724972123288619,17706794170235141072,7887844663707619,12455465313040535403,16480097043252183311,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w153,w5,w0,w56,w14,w53],[w0,w79,w3,w14,w47,w53],[w131,w78,w0,w3,w14,w53],[w131,w0,w3,w59,w47,w53],[w131,w0,w3,w14,w74,w53],[w131,w0,w3,w59,w14,w53],[w154,w5,w0,w3,w14,w53],[w45,w5,w0,w3,w47,w53],[w5,w81,w0,w3,w47,w53],[w155,w5,w0,w3,w14,w53],[w45,w31,w5,w0,w3,w53],[w31,w5,w81,w0,w3,w53],[w156,w0,w3,w59,w14,w53],[w157,w0,w3,w59,w14,w53],[w5,w0,w56,w59,w14,w53],[w55,w5,w0,w3,w14],[w5,w0,w158,w14,w53],[w157,w81,w0,w3,w14,w53],[w157,w0,w56,w14,w53],[w43,w0,w82,w3,w14,w53],[w5,w0,w159,w56,w14,w53],[w5,w0,w159,w57,w14,w53],[w5,w81,w0,w56,w14,w53],[w5,w81,w0,w57,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 49 [13356299823946534667,9710618811002383429,15312892012479917599,14453407660948177604,6620562715316087650,6]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w43,w83,w0,w3,w14,w53],[w43,w0,w2,w57,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 37) (nx := s16_x_4) (decHints s16_P 7 [30382760633889835]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 194 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w37,w0,w3,w14,w160,w53],[w37,w0,w19,w3,w14,w53],[w37,w0,w3,w14,w53,w161],[w37,w0,w162,w3,w14,w53],[w7,w37,w0,w3,w14,w53],[w37,w42,w0,w3,w14,w53],[w98,w37,w0,w3,w14,w53],[w37,w50,w0,w3,w14,w53],[w163,w37,w0,w3,w14,w53],[w37,w0,w3,w14,w47,w53],[w31,w37,w0,w3,w14,w53],[w37,w0,w3,w14,w53,w70],[w68,w37,w0,w3,w14,w53],[w37,w0,w3,w59,w14,w53],[w37,w0,w3,w14,w53,w109],[w110,w37,w0,w3,w14,w53],[w43,w37,w0,w3,w14,w53],[w5,w0,w23,w14,w47,w53],[w5,w0,w23,w14,w53,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 488 [10439821898107732404,12982620280688896283,1964330586074262337,16644005382156161465,5051708814290760769,1986335617269514932,9345220450311814761,1953315087607694468,14031759250546320054,1016517954834424905,7053124961382988759,7041129643762982427,9831834858504179927,1977872716788341725,8192529844179530015,15884725537312816520,9345453128336022509,1114191756637730331,18239327260525662064,7510985722270169297,1983640042257039608,5063807288656542734,13248477865558664182,1222195555051379569,7227583481222664038,9421783430300022598,2048806698771472632,7329100359571279718,17733910582438282822,1511098754030167792,3199932543344731238,7354648331621780796,1088589853085959784,4969189153067463092,16956325834801607366,8265376937140588319,1049091582510348315,8192531817266473195,16788441294381726854,3168267762871567091,17379222853168416031,1119256945162923810,3424159799087501253,8897761930690547072,5976528820610145879,13990202865188427311,6161752095582480584,232268593661890786]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w5,w0,w3,w17,w14,w53],[w164,w5,w0,w3,w14,w53],[w5,w0,w3,w46,w14,w53],[w5,w0,w3,w46,w14],[w165,w5,w0,w3,w14],[w5,w0,w3,w23,w59,w14,w53],[w43,w5,w0,w3,w23,w14,w53],[w7,w117,w0,w3,w14,w53],[w117,w0,w3,w14,w53],[w166,w5,w0,w3,w14,w53],[w7,w5,w0,w3,w14,w93,w53],[w5,w0,w3,w14,w93,w53],[w167,w5,w0,w3,w14,w53],[w7,w5,w0,w3,w94,w14,w53],[w5,w0,w3,w94,w14,w53],[w168,w5,w0,w3,w14,w53],[w7,w5,w0,w3,w95,w14,w53],[w5,w0,w3,w95,w14,w53],[w7,w5,w0,w3,w59,w14,w53],[w43,w7,w5,w0,w3,w14,w53],[w63,w42,w0,w3,w14,w53],[w63,w0,w3,w14,w53],[w98,w5,w42,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 424 [13564540005653275,13271926293113653843,3676231718799515656,1973967590669899056,10716669019811864603,2530463421067990020,15798105427230177103,5702266244699982754,18303953660159307785,7130647208248955393,2950296499624304050,2174922076663582177,17344752661189473008,18180750268852121988,17658058405771300722,12807726427135997378,784915599533826049,5570737496552498846,6509044340323847829,5259131125312491281,5282246530959735381,3841623467937712377,16813075480632971312,6850345228901368912,5817858707086817136,4008256690960648885,16813087434150400048,6507901139497927760,10314683710266550130,3472962718884514757,6858844080752534048,5427034773045006943,122082396912714576,462363740373409952,9651389954984927136,11954416030523364426,40533155687410015,11042372059306]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w5,w42,w0,w3,w65,w14,w53],[w5,w42,w0,w65,w14,w53],[w5,w0,w3,w65,w14,w53],[w5,w0,w65,w14,w53],[w127,w5,w42,w0,w14,w53],[w5,w129,w0,w3,w14,w53],[w5,w42,w0,w3,w14,w53,w124],[w96,w5,w42,w0,w3,w14,w53],[w96,w5,w0,w3,w14,w53],[w5,w42,w3,w14,w137,w53],[w5,w42,w0,w3,w14,w47,w53],[w5,w42,w0,w3,w47,w53],[w31,w5,w42,w0,w3,w53],[w5,w42,w0,w3,w14,w53,w70],[w68,w5,w42,w0,w3,w14,w53],[w5,w42,w0,w3,w14,w53,w109],[w43,w5,w42,w0,w3,w14,w53],[w169,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w137,w53,w70],[w68,w5,w0,w3,w14,w137,w53],[w5,w0,w3,w59,w14,w137,w53],[w110,w5,w0,w3,w14,w137,w53],[w5,w0,w3,w14,w170,w53],[w98,w66,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 409 [14672797098771242828,8621402214093171616,12348604798858666682,12742031364013587551,3997883073629959511,399510528702698805,3119916423664169011,13450892689899239197,8627343643108684471,6728193905540955002,14594798574408195679,8482149860751354036,12102845796814826407,11779859255641412622,8211699199887374581,6707497716805951370,13013514715350300511,6749208160693874960,11550512684821608413,5406108501865963530,921977869226962229,795952960943213515,8211989080113349619,9365440621603958895,12307117326431617792,17397303836963122603,8389944024040704913,9363922999698625008,7999715921838970360,10674164048893535989,1248430251444273993,3725896721589017403,826113664826317045,10706212018571163759,4268096688046014720,833248394671231153,811756996663130976,796574940033824063,59]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w66,w0,w3,w14,w53],[w5,w0,w3,w97,w14,w53],[w171,w5,w0,w3,w14,w53],[w98,w5,w0,w3,w14,w53,w139],[w98,w5,w0,w3,w14,w69,w53],[w5,w0,w3,w14,w69,w53],[w98,w29,w5,w3,w14,w53],[w98,w5,w0,w3,w47,w53],[w98,w31,w5,w0,w3,w53],[w98,w5,w0,w3,w14,w53,w70],[w98,w68,w5,w0,w3,w14,w53],[w98,w5,w0,w3,w59,w14,w53],[w110,w98,w5,w0,w3,w14,w53],[w5,w0,w3,w33,w14,w53],[w5,w0,w143,w3,w14,w53],[w29,w5,w0,w3,w14,w47,w53],[w29,w5,w0,w3,w14,w53,w70],[w68,w29,w5,w0,w3,w14,w53],[w29,w5,w0,w3,w14,w53,w109],[w43,w29,w5,w0,w3,w14,w53],[w71,w50,w0,w3,w14,w53],[w71,w0,w3,w14,w53],[w5,w50,w0,w3,w51,w14,w53],[w5,w50,w0,w51,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 365 [4566203485917890884,5281811688297066678,3725896422874379641,796733288219915008,3509897255013780292,4576695948374237363,795753121593495732,8031913863367900541,122154020962017785,11664405665499974401,3678045875971602955,4313538019191370496,809375845218716735,16408934765148441344,12732204607736068769,3847679077228857328,2720732104354408177,7203652718560697170,12051495959523685903,669792333037837083,5997201329357860912,5281477832165366671,6669603312059287872,17296656711696735631,5406778839217967096,369308840492077139,7999715923977400117,1009290217767241437,17827067502181447176,1121660747825543040,6803215819997777481,3007964312774414191,13382212582316552997,12877895487104421746,13509461263930039842,58814591527]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w5,w0,w3,w51,w14,w53],[w5,w0,w51,w14,w53],[w149,w5,w50,w0,w14,w53],[w5,w50,w0,w3,w14,w72,w53],[w5,w0,w3,w14,w72,w53],[w99,w5,w50,w0,w3,w14,w53],[w99,w5,w0,w3,w14,w53],[w5,w50,w0,w3,w14,w47,w53],[w31,w5,w50,w0,w3,w14,w53],[w5,w50,w0,w3,w59,w14,w53],[w43,w5,w50,w0,w3,w14,w53],[w5,w0,w3,w172,w14,w53],[w173,w5,w0,w3,w14,w53],[w174,w0,w3,w14,w53],[w5,w0,w3,w14,w100,w53],[w5,w0,w3,w101,w14,w53],[w5,w0,w3,w175,w14,w53],[w5,w0,w3,w14,w151,w53],[w5,w77,w0,w3,w14,w53],[w153,w5,w0,w3,w14,w47,w53],[w31,w153,w5,w0,w3,w14,w53],[w153,w5,w0,w3,w59,w14,w53],[w43,w153,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 463 [6136516516514500507,15793601784701981458,3130056922851489186,13380956839814704027,8225106403991402930,11480414026207049659,2879448478616342355,8482000112713957154,13219401305635059291,8206249561773510178,13203173075740325247,1204594788737056672,821890098763477008,4560451249048846608,5985285320310671355,12081767652483181109,2248786076999464831,6484533062546059447,8932427421516643153,2485863228613311029,793960689645390602,9187483438204520960,669138251184802595,16810606866997650270,1963027525166711808,16470952744398741531,6778451931059723798,49663529675178232,5281895005657703202,6778166144502100137,1374442949416327963,12840647693250482688,12754491052736381361,9010447143457338288,1216001704660830993,1873554231096877825,13058925624590075345,5407344979084351984,13809078040030874527,2062376674684599563,16860807403552159184,145354930]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w131,w0,w3,w14,w47,w53],[w131,w0,w3,w14,w53],[w5,w78,w0,w3,w14,w47,w53],[w5,w78,w0,w3,w14,w53],[w176,w5,w0,w3,w14,w47,w53],[w31,w5,w0,w14,w47,w53],[w68,w5,w0,w14,w47,w53],[w5,w0,w3,w59,w14,w47,w53],[w5,w0,w3,w59,w47,w53],[w43,w5,w0,w3,w47,w53],[w5,w0,w3,w14,w74,w47,w53],[w5,w0,w3,w14,w74,w53],[w103,w5,w0,w3,w14,w53],[w5,w36,w0,w3,w14,w53],[w104,w5,w0,w3,w14,w53],[w5,w0,w3,w75,w14,w53],[w31,w5,w0,w14,w53,w70],[w31,w5,w0,w3,w59,w53],[w43,w31,w5,w0,w3,w53],[w5,w147,w0,w3,w14,w53],[w5,w0,w3,w105,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 474 [808104046800825535,7374176345322229663,12989835932427399343,17344399410005593665,14642658116045048618,8739034387138524419,249189291829408439,12733740469978230835,12717236618384875376,6421628647912770388,838567532471036731,3540133932589803042,4053101080283704307,3036895349536018979,17343230164032061195,11755321877607096199,12614031774502216354,12619283179248945973,2482310986404409030,4012455415954219531,5629353252476367445,16299145363274627401,5830283710685188880,13773452878967473476,3843674154066330847,11912248688245748565,12849018600183601482,13352626562174964426,3632698940312499347,1239301591085265842,2675757597606453843,17951331565374743822,1374488710358360769,11784506398815686947,4156556627889753635,17568279503529259579,8135915955341763121,838552005393846504,2048980473340959243,3490475843288793377,247609395569202]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w106,w5,w0,w3,w14,w53],[w5,w0,w3,w59,w14,w107,w53],[w45,w5,w0,w3,w59,w14,w53],[w45,w5,w0,w3,w14,w53],[w5,w0,w3,w59,w14,w108,w53],[w5,w0,w3,w14,w108,w53],[w43,w5,w0,w3,w59,w14,w53],[w43,w5,w0,w3,w59,w14],[w5,w0,w3,w59,w14,w109],[w5,w177,w0,w3,w14,w53],[w5,w178,w0,w3,w14,w53],[w5,w0,w67,w14,w53],[w110,w43,w5,w0,w3,w14],[w43,w157,w0,w3,w14,w53],[w157,w0,w3,w14,w53],[w43,w5,w0,w159,w3,w14,w53],[w43,w5,w81,w0,w3,w14,w53],[w5,w81,w0,w3,w14,w53],[w43,w5,w0,w56,w14,w53],[w5,w0,w3,w56,w14,w53],[w5,w0,w56,w14,w53],[w43,w5,w0,w57,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 194) (nx := s16_x_5) (decHints s16_P 448 [2788303450147604884,3425010572321677618,9730661352494276137,5120196173173294287,15064735367436778148,8838229551817602935,17375913381483707551,5796793841606741852,9381881013558650144,1233435571736017279,2270124323077009689,4731786885005883535,8291556885468236169,16213152929352412402,5136787762538656289,11532084922034884233,7963524256973365729,16260597778552332769,11592734866699001377,13368938758311817400,849759420018257920,2268962636337538571,4734488322514333877,12734079126527926478,5906729286587386628,864602115443240747,826292285125987576,13101281382866703115,12734402226703790256,849762718452201136,17343963748103142831,2355957903655922599,6136516516513984363,1377579377488842866,13164917943427084849,2789611292228564307,795842956066272946,5814761329901829487,12733377239911309883,13766355005560893669,3430883145785483440,237023780]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6)))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append (LevelN_append s16_l_6_3 s16_l_6_4) (LevelN_append s16_l_6_5 s16_l_6_6)))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 156 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w37,w0,w3,w14,w53],[w5,w0,w3,w23,w14,w53],[w7,w5,w0,w3,w14,w53],[w5,w42,w0,w3,w14,w53],[w5,w0,w3,w14,w137,w53],[w98,w5,w0,w3,w14,w53],[w29,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 156) (nx := s16_x_6) (decHints s16_P 425 [7804654987665359081,12473736334304569556,13576881849100901403,57470428521521366,290768057092124699,3701399117757636105,17077900321796379440,1153202781488738528,15056144947200717056,16424791365755292480,17370133430630872052,2387687690754508064,558477071652741361,12703252329147859427,146093239797026356,10715192845672773091,669651991948988703,21115777378685424,4681292821184577611,1100271730233155615,18018342728802966693,574207299364597569,8101980194075512327,10030354795601145760,7060064193130050607,290768590182816512,795795240318369289,3403440319346257979,816541323582698424,1009088922409547343,5210393514185192628,17560391543784700239,3389818551579446180,11524595831081210,12683456286762532895,8102104030161186820,12947972603063960591,14047778711177770224,53813448651124539,958988673104808196,17298344723289735950,3388393577869148216,429770980256783883,949575923883885]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w5,w50,w0,w3,w14,w53],[w5,w0,w3,w14,w53,w179],[w163,w5,w0,w3,w14,w53],[w153,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w47,w53],[w31,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 156) (nx := s16_x_6) (decHints s16_P 392 [6865161527309716288,11241845797840524469,21115778472652928,8500086015297630225,8303053465992951903,14265766976571044895,74035645555541647,15793665591709008097,12682768843210414865,1015865379133594369,16221439208378686985,16282187076566311218,2252108886324639986,16226716990091358487,9223619525501585136,5405639288999119824,3319276552249794817,10416896710882222608,220116107602747712,3526327918739549966,1264950403665080544,10516610956514957536,17705396095576645906,13131228906255992503,7591774801183005541,3700663353782277556,17343558080254763837,17028206327907700660,17574033048073078895,1023512483027956576,12175269434673591615,10787363690196838767,17559623161926150491,2390038463817773990,13530709893996344241,6585870533763931701,18069835558048211427,3329865528249361125,4556273617290017823,9]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w5,w0,w3,w14,w53,w70],[w68,w5,w0,w3,w14,w53],[w5,w0,w3,w59,w14,w53],[w5,w0,w3,w14,w53,w109],[w110,w5,w0,w3,w14,w53],[w43,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 156) (nx := s16_x_6) (decHints s16_P 366 [13130277929547630006,3715717706589231973,6900350460955255772,2246786238693453328,3322688121865322044,5086175155853344143,12822365180434326210,14941642717386633442,7329145919576415596,15202234050457852689,1433063818230047071,15995937670879584483,12215076759909943336,2458896069348068024,776572551702725114,5111886017245172986,17488033924587024178,16222267909855395667,1016194067095056624,16244062476289767183,820484037530456386,2318825420517170955,11813259791389876510,1014463412540716001,1260762786451885584,3251177689093059358,17507268158151333608,800303100767378970,11475629159743089540,2877812272080810162,5329587156047569791,1084825689320464139,10146256711954759927,2887238419341699970,6848580173650066703,2827991337021809651,1733728566533242683,1785614]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := (s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2))
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 19 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 19) (nx := s16_x_7) (decHints s16_P 29 [10175548778725360105,15257259568001817980,4452983662162681136,220]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 2170205185142300190
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16]
def s17_QM : List Nat := [1,32,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2,5]]
def s17_d_1 : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w5,w2,w3],[w2,w3],[w37,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 3 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 3) (nx := s17_x_2) (decHints s17_P 5 [274960]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 551699372617238440
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[3,0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,256,512,1024]
def s18_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,3,2]]
def s18_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 9 [33143745747936]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 287671815721845758
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s19_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2272]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 1079191527864536826
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s20_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 119910169762726314
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,256]
def s21_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2784]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 166072770328658510
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,64,512]
def s22_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,3,1,2]]
def s22_d_3 : List (List Nat) := [[w98,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 4 [12816]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12316407014408104684
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12172289627275438316
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s24_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 8917778037714604
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (1085102592571150095,5,[1,0,4,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,4,2,3],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_15 : SliceProp true s25_R s25_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_16 : SliceProp true s25_R s25_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_17 : SliceProp true s25_R s25_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,7,[0,1,4,2],false),(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,5,[1,0,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(6148914691236517205,5,[1,4,2,3],false),(2459565876494606882,4,[2,3,4],false),(67555025218437360,4,[0,1,4],false),(14355442858917939,4,[4,0,2],false),(3472328296227680304,4,[0,3,4],false),(217020518514230019,4,[0,4,3],false),(47851476196393130,4,[1,2,4],false),(723401728380766730,4,[1,3,4],false),(281470681808895,4,[0,1,3,2],false),(14757395258967641292,4,[4,2,3,0],true),(23925738098196565,3,[4,1,2],false),(361700864190383365,3,[1,4,3],false),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_17
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3)]),(5,[(2,1,3)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2)]),(0,[(2,0,2),(1,4,1)]),(0,[(1,1,3),(3,1,2)]),(0,[(3,1,3)]),(0,[(3,1,2)]),(0,[(0,2,3)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3)]),(12,[(1,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,7,9,10,11,13,15,16,17,18,19,20],[0,1,4,6,8,12,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,128,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576]
def s25_QM : List Nat := [1,2,16,64,256,4096,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 36 36 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[2,3,1,5,4,6,7,10,9,12,11,0,13,14,8,36],[15,17,19,37,34,18,38,42,44,45,46,47,33,68,39,40],[41,26,16,43,23,50,27,53,31,20,22,25,21,48,49,51],[52,54,55,56,59,60,61,62,63,64,65,66,30,70,73,24],[28,29,35,57,58,67,69,32,71,72,74,75,76]]
def s25_d_4 : List (List Nat) := [[w180,w39,w14,w53,w179],[w181,w5,w182,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 2 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w180,w2,w3,w14,w53,w179],[w180,w0,w39,w14,w53],[w5,w39,w14,w53,w179],[w5,w0,w3,w183,w53,w184],[w185,w5,w0,w3,w183,w53],[w5,w186,w3,w14,w53],[w187,w3,w14,w53,w188],[w189,w5,w187,w3,w14,w53],[w5,w187,w3,w14,w53,w70],[w190,w0,w3,w14,w53],[w180,w5,w191,w3,w14,w53],[w181,w5,w0,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 2) (nx := s25_x_4) (decHints s25_P 33 [13085676373590147915,1969215681590533748,36695257941]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 12 = s25_d_5.length := rfl
def s25_d_6_0 : List (List Nat) := [[w180,w0,w2,w3,w14,w53],[w5,w2,w3,w14,w53,w179],[w5,w0,w39,w14,w53],[w192,w5,w0,w14,w53],[w5,w0,w193,w3,w14,w53],[w194,w5,w0,w3,w14,w53],[w5,w20,w3,w14,w53],[w5,w0,w3,w183,w53],[w5,w0,w3,w14,w53,w195],[w196,w5,w0,w3,w14,w53],[w5,w0,w3,w197,w14,w53],[w198,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w53,w199],[w5,w200,w0,w3,w14,w53],[w180,w41,w0,w3,w14,w53],[w5,w0,w187,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 12) (nx := s25_x_5) (decHints s25_P 383 [6510238036805231395,2450444241704912203,16553953855397999959,9823250958033575616,6044121786510142507,3315188627891665726,136882971391953636,1959630643320783362,12773357883808625955,3683981924218485408,16181434262702081042,4481610624159245728,13105860231422873145,1014173162705108933,8174562249859621603,16389942319814926686,12754476818642255936,4913437368520847568,800351053795043186,5931871833499603729,2585078719010718017,4611886544834531925,5932716275397968096,16186141620034214482,6180375888342679988,6124908318182740517,360397114787998225,5922847289301273136,5959717316121546979,13169282535782462763,8704]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w5,w187,w3,w14,w53],[w201,w0,w3,w14,w53,w188],[w201,w5,w0,w3,w23,w14,w53],[w201,w5,w0,w3,w14,w53,w179],[w201,w5,w0,w3,w14,w53,w70],[w202,w5,w0,w3,w53],[w5,w0,w203,w3,w14,w53],[w180,w204,w0,w3,w14,w53],[w180,w5,w0,w3,w23,w14,w53],[w180,w5,w0,w3,w14,w53,w179],[w180,w153,w5,w0,w3,w14,w53],[w180,w5,w0,w3,w14,w53,w70],[w180,w68,w5,w0,w3,w14,w53],[w153,w5,w3,w23,w14,w53],[w11,w5,w3,w14,w53,w179],[w205,w5,w0,w3,w14,w53,w179],[w153,w5,w3,w14,w53,w179],[w153,w206,w5,w0,w3,w14,w53],[w5,w0,w207,w14,w53,w70],[w5,w208,w3,w14,w53],[w5,w0,w3,w209,w53],[w210,w68,w5,w0,w14,w53],[w211,w0,w3,w14,w53],[w212,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 12) (nx := s25_x_5) (decHints s25_P 290 [3137930852185193443,6581213826164468571,1953292143893904492,4220123313258322795,4914037435314930432,11665763436154135223,3606875229950435422,4707023758231287090,3602915663912045332,13372032444447854256,153879098094195746,10394326907436092195,1258779569451895043,8135785861276963192,8395913733053358677,8454191841954375748,3468484244360246967,16221527224658170213,16246603845103345297,16239577702409036229,14130529498896096881,16491620072547429904,2180273414322019921,7342026835781109219,30]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w5,w191,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 12) (nx := s25_x_5) (decHints s25_P 20 [18118247047283753448,16599777741732176923,1]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (s25_d_6_0 ++ (s25_d_6_1 ++ s25_d_6_2))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append s25_l_6_0 (LevelN_append s25_l_6_1 s25_l_6_2))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 41 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w5,w0,w2,w3,w14,w53],[w37,w5,w0,w3,w14,w53],[w22,w5,w0,w3,w14,w53],[w5,w0,w3,w213,w14,w53],[w4,w5,w0,w3,w14,w53],[w41,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 41) (nx := s25_x_6) (decHints s25_P 351 [2327127385417318882,16324192033032446466,12745253199099400192,6633244524028759552,13419468529568594688,3545516192544449187,1023740092585562891,238743776089083429,13223617311257461507,4688761447784151155,1216009412116156705,1202656682792718603,16155379702865976078,4108233045222362640,1681907918872633603,2080684883262948958,290171022999683396,1009000110845465665,16573259883255696134,4674772579052162577,1029369660839322635,3472329317639270457,6365370029466521648,2440984413217231896,16185949159694590032,2162801907315114160,2166420940592860677,2931731281810917]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w201,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w53,w188],[w180,w5,w0,w3,w14,w53],[w204,w5,w0,w3,w14,w53],[w5,w0,w3,w23,w14,w53],[w11,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w53,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 41) (nx := s25_x_6) (decHints s25_P 404 [3612418365994508771,1025627792994481201,3472328296227725323,14237405987420815584,15684274580015110747,23045882479516568,11408990923049819657,1161526189460873248,1008999877854249696,3611376936077533195,3545516192545257743,12695893687645418251,4228944647217677108,13084554893679670019,15684255936103144026,5774143225174093213,49558151248224480,11313321552793767434,2963965185512876517,6197203793966547214,2387492615367257430,4702111015139402338,16461794933460743233,2526537043570738288,16216070379799649825,6437365779536077184,16285287703378024793,10025594369512726032,6329100450797023458,16286479360353957309,13988962068596916466,8395123639128130482,12732722554015560833,3984319571015602]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w153,w5,w0,w3,w14,w53],[w5,w0,w207,w3,w14,w53],[w5,w0,w3,w14,w53,w70],[w210,w5,w0,w3,w14,w53],[w68,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 41) (nx := s25_x_6) (decHints s25_P 298 [8226989862152065819,13674811604379927681,4276263839256001985,16356267203787185605,9765839704549106375,63480819682601787,2386510438069240113,1695471700782686577,4688441695743839006,9346776144787076065,5322578361897468190,16725913011055640643,1468529824477626945,4662384924317262065,2391693993288403726,801097720450316049,1228087547369855761,1290678861689288580,16256606489037796894,1081396741690241270,2271012955270430799,1028580697681567297,12818955659273888011,1290314696344858001,136850650666439700]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := (s25_d_7_0 ++ (s25_d_7_1 ++ s25_d_7_2))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append s25_l_7_0 (LevelN_append s25_l_7_1 s25_l_7_2))
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 18 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 18) (nx := s25_x_7) (decHints s25_P 32 [818613055996343474,878117178431032094,12402362781030030859,129046961485]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 783638292533873376
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,2,[2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,64,128,512,2048]
def s26_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,17,9,10,11,12,13,14,15,16,3,4,5,6],[7,8,18,19,20]]
def s26_d_3 : List (List Nat) := [[w5,w0,w3,w214],[w215,w5,w0,w3],[w5,w0,w216,w14],[w217,w5,w0,w14],[w0,w3,w218,w14],[w219,w0,w3,w14],[w131,w0,w3,w14],[w220,w0,w3,w14],[w221,w31,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [34]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 9 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w22,w5,w0,w3,w14],[w5,w0,w3,w213,w14],[w4,w5,w0,w3,w14],[w41,w5,w0,w3,w14],[w15,w5,w0,w3,w14],[w5,w0,w3,w14,w222],[w223,w5,w0,w3,w14],[w28,w5,w0,w3,w14],[w5,w0,w30,w3,w14],[w5,w0,w3,w14,w47],[w221,w5,w0,w3,w14],[w31,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 9) (nx := s26_x_3) (decHints s26_P 42 [266468933299739393,6923915060258844689,85850970529044519,3]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 12 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 12) (nx := s26_x_4) (decHints s26_P 25 [52521979651948800,11208187547489403182]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 191405904785572520
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s17_B s17_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,512]
def s27_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2272]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 12948046500200494
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32]
def s28_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 13172973937544384
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (14757395258967641292,4,[2,3,4],false) := mkSlice (w := 2) s29_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s29_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s29_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,6,[1,0,4,3],false),(71777214294589695,6,[0,1,4,2],false),(6148914691236517205,5,[1,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(14757395258967641292,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(23925738098196565,4,[1,2,4],false),(67555025218437360,4,[0,1,4],false),(18446462603027742720,4,[0,1,2,3],false),(71776119077928960,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(2,[(0,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[6,7,10,11,14,15,17,18,19,21],[0,1,2,3,4,5,8,9,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [64,128,1024,2048,16384,32768,131072,262144,524288,2097152]
def s29_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 14 14 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[6,3,0,5,1,8,4,9,2,7,11,13,10,12,14,15],[16,17,18]]
def s29_d_5 : List (List Nat) := [[w0,w162,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 12 [2099453422068514]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 1 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w37,w0,w3,w14,w53],[w201,w0,w3,w14,w53],[w7,w5,w0,w14,w53],[w5,w50,w0,w3,w14,w53],[w163,w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 1) (nx := s29_x_5) (decHints s29_P 125 [6621201152469766370,1688307874556863861,16667355297253220878,22062484120944225,1972023986318344963,3317238817381490974,4469834774259056809,725361988080634634,16182330699720181348,11723627258847486098,43]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 5 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 5) (nx := s29_x_6) (decHints s29_P 28 [2172056807015690722,4646314801738658276,512025732]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 66127790405775072
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,1,2,3,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s30_QM : List Nat := [1,2,4,8,16,256,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [110560]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 16918030148870662856
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s31_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 12297899880066247368
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,21,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s32_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[2,3,0,1,4,5,6]]
def s32_d_3 : List (List Nat) := [[w5,w6,w137,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 1 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w41,w5,w0,w14,w53],[w223,w5,w0,w3,w53],[w5,w6,w0,w14,w53],[w5,w0,w3,w137,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 1) (nx := s32_x_3) (decHints s32_P 2 [17]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 4 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 4) (nx := s32_x_4) (decHints s32_P 14 [13512998813778706]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 3002388299033256
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s33_B s19_B s19_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,5,7,9,11,13,15,17,19],[0,1,2,4,6,8,10,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,32,128,512,2048,8192,32768,131072,524288]
def s33_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [8160]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 788126498999500
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s34_B s21_B s21_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,6,7,10,11,14,15,17],[0,1,4,5,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,131072]
def s34_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [40928]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 2287705740812456
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s35_B s22_B s22_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,7,13,19],[0,1,2,4,6,8,9,10,11,12,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,32,128,8192,524288]
def s35_QM : List Nat := [1,2,4,16,64,256,512,1024,2048,4096,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2528]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 4128588853848814
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,17,18,19],[0,4,8,10,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,32768,131072,262144,524288]
def s36_QM : List Nat := [1,16,256,1024,4096,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_4 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 3221225472750
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide +kernel)
def s37_PM : List Nat := [2,4,8,32,64,128,512]
def s37_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := []
def s37_d_4 : List (List Nat) := [[w5,w0,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def stop_T : Nat := 6148925706396519432
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,10,26),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,5,3,0,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,9,[5,3,4,2,0],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[1,5,4,2,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (868082074056920076,7,[5,3,0,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[5,1,3,0,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4222189076152335,6,[1,5,0,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1095216660735,6,[5,1,0,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (57421771435671756,6,[5,4,2,0],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,6,[5,3,1,2,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,3,2,4,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462603027742720,6,[1,5,2,3,0],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4294967295,6,[1,0,3,2,4],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (225176545447116,5,[3,5,0,2],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119077928960,5,[1,5,2,0],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446744069414584320,5,[3,2,4,0],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,5,3,0],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,2,4,0],false) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348813882916864,5,[3,2,4,0],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3435973836,5,[0,3,2,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14757170082422194176,5,[5,2,3,0],false) := mkSlice (w := 18) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (56294136361779,5,[5,3,0,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14355442858917939,5,[5,2,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (217020518514230019,5,[5,3,0,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (219043332147,4,[5,0,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4222124651642880,4,[1,5,0],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (876173328588,4,[5,0,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (57420895262343168,4,[5,2,0],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (14355442855575552,4,[2,4,0],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (868082073854803968,4,[3,0,4],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (57421771422302208,4,[2,4,0],false) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (868068828377776128,4,[5,3,0],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (56294136348672,4,[3,0,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (225176545394688,4,[3,0,2],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3377751260921868,4,[0,4,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (844437815230467,4,[5,0,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374966859414961920,5,[5,1,2,4,0],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (12297829382473034410,5,[1,5,3,4,2],false) := mkSlice (w := 1) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,4,2,5],true) := mkSlice (w := 10) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4919131752989213764,4,[5,3,2,4],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (361700864190383365,4,[5,3,1,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,3,4],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (47851476196393130,4,[1,5,4,2],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (93823560602965,4,[3,5,2,1],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1080880403494997760,4,[5,1,0,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (252645135,4,[1,0,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (65535,4,[1,3,0,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (52428,3,[3,0,2],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (2814792717434890,3,[1,5,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (289360691352306692,3,[5,3,4],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[1,5,3,0,4],false),(14757395258967641292,9,[5,3,4,2,0],false),(71777214294589695,8,[1,5,4,2,0],false),(868082074056920076,7,[5,3,0,4],false),(281470681808895,7,[5,1,3,0,2],false),(4222189076152335,6,[1,5,0,4],false),(1095216660735,6,[5,1,0,2],false),(57421771435671756,6,[5,4,2,0],false),(6148914691236517205,6,[5,3,1,2,4],false),(3689348814741910323,6,[5,3,2,4,0],false),(18446462603027742720,6,[1,5,2,3,0],false),(4294967295,6,[1,0,3,2,4],false),(225176545447116,5,[3,5,0,2],false),(71776119077928960,5,[1,5,2,0],false),(18446744069414584320,5,[3,2,4,0],false),(1085086035472220160,5,[1,5,3,0],false),(14757395255531667456,5,[3,2,4,0],false),(3689348813882916864,5,[3,2,4,0],false),(3435973836,5,[0,3,2,4],false),(14757170082422194176,5,[5,2,3,0],false),(56294136361779,5,[5,3,0,2],false),(14355442858917939,5,[5,2,4,0],false),(217020518514230019,5,[5,3,0,4],false),(219043332147,4,[5,0,2],false),(4222124651642880,4,[1,5,0],false),(876173328588,4,[5,0,2],false),(57420895262343168,4,[5,2,0],false),(14355442855575552,4,[2,4,0],false),(868082073854803968,4,[3,0,4],false),(57421771422302208,4,[2,4,0],false),(217020518463700992,4,[3,0,4],false),(868068828377776128,4,[5,3,0],false),(56294136348672,4,[3,0,2],false),(225176545394688,4,[3,0,2],false),(3377751260921868,4,[0,4,5],false),(844437815230467,4,[5,0,4],false),(18374966859414961920,5,[5,1,2,4,0],false),(12297829382473034410,5,[1,5,3,4,2],false),(14699973487531969536,4,[0,4,2,5],true),(4919131752989213764,4,[5,3,2,4],false),(361700864190383365,4,[5,3,1,4],false),(723401728380766730,4,[1,5,3,4],false),(47851476196393130,4,[1,5,4,2],false),(93823560602965,4,[3,5,2,1],false),(1080880403494997760,4,[5,1,0,4],false),(252645135,4,[1,0,3,4],false),(65535,4,[1,3,0,2],false),(202116108,3,[0,3,4],false),(52428,3,[3,0,2],false),(2814792717434890,3,[1,5,4],false),(289360691352306692,3,[5,3,4],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(1,[(1,1,4)]),(0,[(1,2,3)]),(1,[(1,1,4),(3,1,4)]),(0,[(1,2,3),(3,2,3)]),(32,[(1,0,1)]),(13,[(1,1,3)]),(0,[(3,2,3),(1,1,3)]),(8,[(0,1,2)]),(0,[(3,2,3)]),(1,[(3,1,4)]),(13,[(0,1,3)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(1,2,3),(3,2,3)]),(8,[(3,0,2)]),(0,[(2,0,1),(3,2,3)]),(0,[(1,3,4)]),(0,[(3,3,4),(1,5,3)]),(1,[(1,2,4)]),(0,[(2,0,1),(1,3,4)]),(6,[(0,0,2)]),(24,[(0,1,2)]),(24,[(0,0,2)]),(24,[(2,0,1)]),(0,[(2,3,4),(1,5,2)]),(1,[(3,2,4),(1,5,1)]),(0,[(2,3,4),(1,1,3)]),(0,[(2,3,4)]),(0,[(1,2,3),(0,5,0)]),(0,[(0,3,4),(3,5,3)]),(1,[(3,2,4)]),(1,[(1,1,4),(0,5,0)]),(0,[(2,0,1),(2,3,4)]),(0,[(1,2,3),(0,5,1)]),(6,[(1,0,2)]),(2,[(0,1,4)]),(6,[(2,0,2)]),(1,[(1,1,4),(0,0,4)]),(0,[(1,2,3),(0,1,3)]),(0,[(0,1,3),(1,5,2)]),(1,[(0,0,4),(1,5,1)]),(0,[(0,1,3)]),(0,[(2,1,3),(3,5,1)]),(1,[(0,0,4)]),(8,[(0,1,2),(1,5,0)]),(1,[(1,1,4),(2,0,4)]),(2,[(2,0,1),(0,1,4)]),(1,[(1,2,3)]),(2,[(1,2,3),(3,1,4)]),(6,[(3,0,2)]),(0,[(1,1,3)]),(13,[(0,1,3),(1,1,3)]),(1,[(1,0,4),(2,5,3)]),(0,[(1,1,3),(2,5,2)]),(1,[(1,0,4)]),(0,[(1,2,3),(1,1,3)]),(1,[(1,2,3),(1,0,4),(1,1,4)]),(26,[(1,0,2)]),(27,[(1,0,1)]),(0,[(1,2,3),(3,1,3)]),(0,[(3,1,3)]),(10,[(3,1,4)]),(1,[(3,0,4)]),(13,[(3,1,3)]),(1,[(3,0,4),(1,2,3),(1,1,4)]),(2,[(2,1,4)]),(13,[(2,1,3)]),(0,[(2,1,3),(1,5,2)]),(1,[(2,0,4),(1,5,1)]),(0,[(2,1,3)]),(0,[(3,2,4),(2,1,3)]),(13,[(2,1,3),(0,1,3)]),(1,[(2,0,4)]),(1,[(2,0,4),(1,0,1)]),(1,[(2,0,4),(1,0,1),(1,1,4)]),(2,[(0,0,4)]),(28,[(1,0,1)]),(5,[(0,1,2)]),(33,[(1,0,1)]),(36,[(2,1,3),(1,5,0)]),(0,[(3,2,4),(1,2,3)]),(1,[(3,1,2),(1,1,4)]),(0,[(3,2,4)]),(1,[(3,1,2)]),(0,[(1,1,2),(1,2,3)]),(1,[(1,0,1),(1,1,4)]),(0,[(1,2,3),(3,5,1)]),(0,[(2,0,4),(1,5,1)]),(1,[(3,0,2)]),(0,[(2,0,4)]),(24,[(2,1,2)]),(2,[(2,0,1),(3,5,4)]),(2,[(2,0,1)]),(13,[(2,0,1),(3,4,3)]),(13,[(2,0,1),(0,1,3)]),(0,[(2,0,1)]),(13,[(2,0,1),(3,1,3)]),(0,[(2,0,1),(1,2,3),(3,2,4)]),(0,[(2,0,1),(3,2,4)]),(2,[(2,0,1),(2,1,2)]),(5,[(2,0,1),(0,1,2)]),(2,[(2,1,2)]),(0,[(1,1,2),(2,5,3)]),(1,[(1,0,1),(2,5,4)]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(1,1,2),(0,5,4)]),(1,[(1,0,1),(0,5,2)]),(0,[(1,1,2),(2,5,4)]),(1,[(1,0,1),(2,5,2)]),(0,[(1,2,3),(2,5,1)]),(0,[(3,2,3),(0,5,1)]),(0,[(3,2,3),(3,5,1)]),(8,[(2,0,3)]),(1,[(3,1,4),(1,1,2)]),(0,[(3,1,3),(3,2,3)]),(1,[(3,1,4),(2,0,4)]),(0,[(3,2,3),(1,2,4)]),(0,[(2,0,1),(1,2,4)]),(0,[(2,0,1),(1,2,4),(3,2,3)]),(32,[(3,0,1)]),(0,[(1,2,4)]),(1,[(1,1,2)]),(1,[(0,2,4)]),(0,[(0,3,4),(3,5,0)]),(0,[(0,3,4)]),(1,[(0,2,4),(1,5,3)]),(0,[(2,0,1),(0,3,4)]),(6,[(0,0,3)]),(0,[(0,3,4),(1,1,3)]),(6,[(2,0,3)]),(0,[(0,3,4),(3,5,1)]),(1,[(1,2,4),(0,2,4)]),(0,[(1,3,4),(0,3,4)]),(0,[(2,0,1),(1,3,4),(0,3,4)]),(0,[(0,3,4),(2,1,3)]),(0,[(0,1,3),(3,5,0)]),(0,[(1,3,4),(0,1,3)]),(1,[(0,0,4),(1,2,4)]),(1,[(1,2,4),(2,0,4)]),(0,[(1,3,4),(3,1,3)]),(0,[(1,3,4),(0,5,1)]),(11,[(2,2,4)]),(0,[(1,1,4),(2,5,3)]),(1,[(3,2,4),(1,5,0)]),(0,[(2,3,4),(3,5,1)]),(1,[(3,2,4),(3,5,0)]),(0,[(3,3,4)]),(0,[(3,3,4),(2,3,4)]),(1,[(3,2,4),(2,2,4)]),(0,[(2,0,1),(3,3,4)]),(0,[(2,0,1),(3,3,4),(2,3,4)]),(0,[(2,1,3),(2,3,4)]),(1,[(3,2,4),(2,0,4)]),(0,[(2,1,3),(3,5,0)]),(0,[(2,0,1),(2,1,3)]),(0,[(2,0,1),(2,1,2)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(0,[(2,1,2),(1,5,3)]),(0,[(2,1,2),(3,5,0)]),(1,[(2,2,4)]),(0,[(3,3,4),(3,5,0)]),(30,[(1,0,1)]),(1,[(2,2,4),(1,5,3)]),(0,[(3,3,4),(3,5,1)]),(0,[(3,3,4),(1,5,2)]),(1,[(2,2,4),(1,5,1)]),(3,[(3,2,3),(1,4,1)]),(0,[(0,1,3),(3,3,4)]),(0,[(2,1,3),(1,5,4)]),(10,[(0,1,4),(3,5,0)]),(26,[(0,0,2)]),(0,[(0,1,3),(3,5,2)]),(0,[(0,1,3),(1,5,4)]),(0,[(0,1,3),(3,5,4)]),(25,[(2,0,1)]),(0,[(2,0,4),(2,1,3)]),(0,[(2,0,4),(2,1,3),(0,1,3)]),(1,[(2,0,4),(1,2,3)]),(1,[(0,0,4),(1,0,4)]),(0,[(1,1,3),(0,1,3)]),(1,[(3,0,2),(2,0,4)]),(1,[(1,2,3),(3,0,2)]),(1,[(1,0,2)]),(0,[(2,0,4),(0,1,3)]),(0,[(1,2,4),(0,1,3)]),(0,[(2,0,1),(0,1,3)]),(0,[(2,0,1),(1,1,4)]),(1,[(1,1,2),(2,0,4)]),(1,[(1,2,3),(0,0,4)]),(4,[(3,3,4)]),(0,[(1,1,4)]),(0,[(3,1,4),(3,5,0)]),(0,[(3,1,4)]),(1,[(1,1,2),(0,0,4)]),(0,[(0,1,3),(3,2,4)]),(1,[(0,0,4),(1,0,1)]),(1,[(3,0,2),(1,5,3)]),(6,[(1,0,2),(2,4,3)]),(0,[(1,2,4),(1,1,3)]),(0,[(3,1,3),(1,5,2)]),(1,[(3,0,4),(2,0,4)]),(0,[(2,1,3),(3,1,3)]),(10,[(3,1,4),(2,1,4)]),(0,[(1,2,4),(3,1,3)]),(10,[(2,1,4),(3,5,0)]),(26,[(2,0,2)]),(0,[(2,1,3),(3,5,4)]),(1,[(3,0,2),(1,5,4)]),(0,[(1,2,4),(2,1,3)]),(0,[(2,0,1),(1,5,3)]),(1,[(2,0,4),(1,2,3),(3,0,2)]),(18,[(2,1,3)]),(18,[(2,0,2)]),(0,[(2,0,1),(2,1,4)]),(10,[(2,0,1),(0,5,4)]),(0,[(2,0,1),(0,1,4)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(0,[(2,1,4)]),(19,[(3,0,3)]),(19,[(3,0,3),(2,0,3)]),(6,[(0,2,3)]),(0,[(0,1,4),(1,5,3)]),(10,[(2,1,4),(1,1,4)]),(32,[(1,0,2)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,5,2)]),(0,[(1,2,4),(1,1,2)]),(1,[(1,0,1),(0,5,4)]),(0,[(1,1,2),(0,5,3)]),(1,[(2,0,1),(1,0,1)]),(0,[(2,1,2),(3,5,3)]),(1,[(0,0,2),(1,5,4)]),(0,[(0,1,4),(3,5,3)]),(1,[(0,0,2),(3,5,4)]),(0,[(0,1,4),(3,5,0)]),(1,[(0,0,2),(1,5,3)]),(4,[(1,3,4)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(1,[(0,0,2),(1,5,1)]),(0,[(1,1,4),(0,5,3)]),(1,[(1,0,2),(0,5,4)]),(1,[(1,0,2),(2,5,4)]),(0,[(3,1,4),(1,5,3)]),(0,[(3,1,4),(3,5,3)]),(1,[(3,0,2),(3,5,4)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,1,4),(3,5,3)]),(0,[(2,1,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,10,11,14,19,33,35,36,38,40,41,43,44,48,50,52],[1,2,6,7,8,9,12,15,18,26,27,30,32,34,37,51])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,1024,2048,16384,524288,8589934592,34359738368,68719476736,274877906944,1099511627776,2199023255552,8796093022208,17592186044416,281474976710656,1125899906842624,4503599627370496]
def stop_QM : List Nat := [2,4,64,128,256,512,4096,32768,262144,67108864,134217728,1073741824,4294967296,17179869184,137438953472,2251799813685248]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 303 303 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,27,11,10,8,13,16,18,14,20,4,32,23,12,28,19],[9,15,17,43,7,2,26,46,21,24,30,5,25,36,3,1],[55,22,0,37,61,116,56,48,41,35,33,38,42,40,45,31],[44,108,86,29,64,73,85,89,49,126,70,107,47,142,115,303],[113,81,71,111,92,140,314,88,51,304,307,305,309,310,308,313],[90,119,306,315,322,101,311,318,319,96,109,122,312,257,316,350],[428,163,241,93,91,317,321,354,355,356,72,141,151,78,83,68],[100,333,337,338,357,361,370,371,427,429,232,60,66,320,331,332],[334,340,353,364,365,375,377,402,405,407,430,431,62,69,193,268],[52,328,341,343,344,366,368,372,378,379,386,397,403,415,419,434],[437,499,543,80,234,145,324,327,329,335,336,339,348,349,192,359],[362,367,374,376,389,406,408,414,416,417,426,433,435,439,58,84],[75,200,798,289,227,265,59,77,39,143,323,330,345,346,347,352],[358,363,369,373,380,381,383,385,387,390,391,392,398,420,421,422],[425,436,440,442,443,455,471,473,500,517,225,691,258,53,74,134],[204,137,210,110,242,325,326,342,351,213,382,388,393,394,395,396],[399,400,401,410,418,423,424,432,276,264,441]]
def stop_d_3 : List (List Nat) := [[w5,w224,w225,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w43,w227,w5,w3,w228],[w227,w5,w3,w229,w230],[w231,w227,w5,w3,w222],[w190,w5,w3,w232,w233],[w234,w5,w14,w225,w226],[w163,w5,w224,w225,w233],[w227,w5,w235,w70,w226],[w236,w5,w235,w70,w226],[w237,w14,w53,w238,w239],[w240,w241,w5,w53,w242],[w237,w243,w14,w238,w233],[w237,w5,w243,w242,w233],[w163,w5,w244,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 9 [4682089656009453791,6305030732319]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 13 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w223,w0,w222,w53,w225,w233],[w223,w5,w3,w228,w53,w233],[w3,w14,w245,w53,w188,w246],[w5,w3,w247,w248,w53,w233],[w249,w5,w3,w247,w245,w53],[w180,w3,w14,w245,w53,w246],[w0,w3,w245,w222,w53,w250],[w180,w251,w0,w3,w14,w53],[w5,w0,w14,w245,w53,w225],[w0,w14,w245,w222,w53,w225],[w252,w0,w222,w53,w225,w233],[w5,w3,w253,w222,w53,w226],[w43,w227,w5,w3,w222,w226],[w227,w5,w3,w14,w228,w53],[w227,w5,w3,w222,w53,w254],[w227,w5,w3,w222,w230,w255],[w256,w5,w3,w14,w53,w246],[w257,w258,w5,w14,w53,w246],[w5,w14,w245,w53,w70,w246],[w210,w5,w14,w245,w53,w246],[w5,w3,w14,w53,w259,w246],[w5,w3,w14,w260,w53,w246],[w261,w5,w3,w14,w245,w53],[w43,w5,w3,w228,w222,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 33 [13356633289264315580,15837505820075630427,17974111695860845254,10790853542516985664,103313415260]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w43,w5,w3,w228,w233],[w5,w3,w228,w222,w53,w262],[w236,w5,w3,w14,w228,w53],[w5,w3,w228,w235,w53,w233],[w5,w3,w248,w222,w263,w233],[w249,w5,w3,w245,w222,w263],[w249,w5,w3,w264,w222,w53],[w5,w56,w248,w222,w53,w233],[w265,w43,w5,w3,w248,w233],[w5,w3,w248,w222,w230,w233],[w249,w5,w56,w245,w222,w53],[w249,w5,w3,w266,w222,w53],[w249,w265,w43,w5,w3,w245],[w249,w43,w5,w3,w267,w222],[w249,w5,w3,w245,w222,w230],[w249,w268,w257,w5,w47,w53],[w251,w5,w0,w14,w53,w70],[w5,w0,w14,w245,w53,w269],[w5,w3,w270,w53,w233],[w5,w3,w229,w230,w233],[w231,w5,w3,w222,w233],[w223,w5,w3,w271,w109,w226],[w223,w0,w53,w225,w272,w233],[w223,w227,w5,w3,w109,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 68 [4679615067042126876,10884626017601195505,10369807578636058847,13477318686756813662,13964975361904938427,16208769643482778897,2021291331639122972,139922869117066094,524938352857517]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w190,w5,w273,w3,w274,w233],[w275,w190,w5,w3,w274,w233],[w190,w5,w3,w274,w233,w255],[w249,w190,w5,w3,w274,w233],[w276,w5,w0,w247,w53,w233],[w277,w5,w0,w278,w279,w233],[w280,w5,w279,w70,w233],[w5,w281,w3,w279,w70,w233],[w5,w281,w279,w70,w233],[w163,w5,w282,w279,w70,w233],[w5,w279,w70,w233,w226],[w163,w5,w213,w279,w70,w233],[w163,w5,w279,w283,w70,w233],[w163,w284,w5,w279,w70,w233],[w249,w5,w279,w70,w285],[w5,w243,w279,w70,w233],[w277,w5,w0,w283,w70,w233],[w286,w280,w5,w14,w70,w233],[w227,w5,w281,w3,w14,w70],[w227,w5,w281,w14,w70],[w163,w287,w5,w14,w70],[w5,w281,w282,w14,w70,w233],[w5,w281,w213,w14,w70,w233],[w286,w5,w243,w14,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 25 [10055354394314741535,6686661671170919371,4322325120105106635,203]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w5,w14,w225,w226],[w163,w234,w5,w14,w225,w233],[w5,w288,w0,w14,w53,w225],[w5,w0,w224,w53,w225,w233],[w287,w5,w0,w14,w289,w70],[w163,w227,w287,w5,w14,w70],[w290,w5,w3,w253,w109,w233],[w227,w5,w3,w253,w109,w226],[w5,w3,w253,w109,w226],[w291,w292,w5,w14,w70,w233],[w290,w5,w293,w14,w70,w233],[w290,w5,w213,w14,w70,w233],[w4,w290,w5,w14,w70,w233],[w227,w5,w293,w14,w70,w226],[w227,w294,w5,w3,w14,w70],[w227,w294,w5,w14,w70],[w227,w294,w5,w3,w14,w109],[w295,w294,w5,w3,w14,w53],[w227,w5,w213,w14,w70,w226],[w4,w227,w5,w14,w70,w226],[w227,w5,w3,w235,w53,w226],[w227,w296,w5,w14,w70,w226],[w297,w227,w295,w5,w14,w53],[w237,w5,w0,w224,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 40 [12820556147170692796,18141378843720533475,13978044024279932833,2178453573431566586,17560399110488027359,180907281]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w292,w5,w243,w14,w70,w233],[w231,w227,w5,w3,w14],[w298,w227,w5,w299,w14],[w296,w5,w235,w70,w233,w226],[w5,w235,w70,w233,w226],[w236,w5,w3,w235,w53,w226],[w295,w296,w5,w14,w70,w233],[w300,w5,w301,w70,w233],[w249,w5,w301,w70,w285],[w5,w3,w248,w302,w53,w233],[w249,w5,w3,w245,w302,w53],[w249,w5,w14,w303,w304,w285],[w249,w305,w5,w14,w303,w285],[w249,w237,w14,w53,w306,w233],[w249,w237,w5,w53,w307,w233],[w249,w237,w14,w53,w238,w233],[w249,w237,w5,w53,w242,w233],[w249,w5,w14,w308,w309,w285],[w249,w310,w5,w14,w308,w285],[w5,w3,w311,w312,w53,w233],[w249,w5,w3,w245,w312,w53],[w241,w5,w14,w53,w70,w239],[w237,w5,w14,w53,w313,w239],[w240,w241,w5,w14,w53,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 61 [12757355288084593580,13294909709903706240,14539239312472479414,13963905559583389129,4268060180887225801,13527406936782130203,2254960968592265148,1242299]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w240,w237,w14,w53,w238,w233],[w240,w237,w5,w53,w242,w233],[w237,w5,w0,w53,w242,w314],[w241,w237,w5,w0,w53,w242],[w237,w5,w243,w14,w313,w233],[w315,w237,w0,w14,w238,w233],[w315,w237,w5,w0,w242,w233],[w316,w237,w14,w53,w238,w233],[w237,w0,w53,w238,w242,w233],[w317,w0,w14,w53,w238,w233],[w318,w237,w0,w53,w242,w233],[w316,w237,w5,w53,w242,w233],[w237,w0,w53,w242,w319,w233],[w320,w237,w0,w53,w242,w233],[w5,w244,w0,w14,w53,w70],[w5,w243,w14,w70,w238,w233],[w5,w243,w70,w242,w233],[w321,w5,w0,w53,w242,w233],[w231,w322,w5,w3,w14],[w276,w5,w0,w323,w53,w233],[w324,w5,w0,w325,w308,w233],[w298,w5,w3,w312,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 13) (nx := stop_x_4) (decHints stop_P 65 [12399249531242478367,17298117240301035323,13547104481446771632,1106702113057214943,13524577668768432629,12734978782275888571,1211771437354890160,2048308870913014587,3520655644]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 142 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w249,w223,w3,w222,w53,w188,w233],[w223,w0,w222,w53,w70,w233,w326],[w265,w223,w0,w3,w53,w233,w326],[w327,w223,w5,w3,w222,w53,w233],[w223,w5,w328,w222,w53,w70,w233],[w265,w223,w5,w328,w3,w53,w233],[w223,w5,w328,w3,w245,w53,w233],[w223,w5,w3,w329,w222,w53,w233],[w223,w5,w3,w222,w53,w233,w226],[w223,w5,w3,w248,w222,w53,w233],[w249,w223,w5,w222,w53,w70,w233],[w249,w223,w5,w3,w53,w330,w233],[w249,w265,w223,w5,w3,w53,w233],[w249,w223,w5,w3,w245,w222,w53],[w249,w268,w223,w5,w3,w222,w53],[w249,w223,w5,w3,w222,w53,w285],[w249,w331,w223,w5,w3,w222,w53],[w332,w223,w5,w3,w222,w53,w233],[w223,w5,w333,w3,w222,w53,w233],[w0,w3,w279,w222,w53,w188,w233],[w5,w3,w14,w248,w53,w188,w233],[w249,w202,w5,w3,w222,w53,w233],[w249,w5,w3,w14,w245,w53,w188],[w3,w14,w222,w53,w188,w233,w246]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 58 [6583906156014255291,1854275486819793753,9083568426101354907,13482540689102975941,6583061005703741966,142246341707324443,284]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w328,w3,w14,w245,w53,w188,w233],[w3,w14,w248,w222,w53,w188,w233],[w249,w3,w14,w245,w222,w53,w188],[w249,w268,w3,w14,w222,w53,w188],[w0,w3,w245,w222,w53,w188,w262],[w5,w328,w3,w247,w53,w233],[w249,w5,w3,w247,w222,w53,w233],[w5,w0,w3,w247,w245,w53,w233],[w180,w334,w0,w14,w222,w53,w233],[w180,w335,w0,w3,w222,w53,w233],[w180,w0,w3,w14,w245,w53,w326],[w180,w0,w3,w253,w222,w53,w233],[w180,w5,w3,w14,w248,w53,w233],[w249,w180,w5,w3,w14,w245,w53],[w5,w0,w3,w222,w53,w250,w233],[w180,w3,w14,w222,w53,w233,w246],[w180,w328,w3,w14,w245,w53,w233],[w180,w236,w328,w3,w14,w53,w233],[w180,w3,w14,w248,w222,w53,w233],[w249,w180,w3,w14,w245,w222,w53],[w249,w268,w180,w3,w14,w222,w53],[w0,w3,w222,w53,w250,w233],[w180,w0,w3,w245,w222,w53,w262],[w180,w0,w3,w14,w245,w53,w336]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 95 [15114394473527779100,13956887471181641173,18138000226453142450,1166697224398265584,17362462270848807179,17712006473958053041,6643356737033542705,6608401037505796539,386956331417922485,2022662575553778160,8693]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w180,w337,w0,w14,w222,w53,w233],[w268,w180,w236,w0,w3,w14,w53],[w5,w328,w3,w279,w53,w233],[w163,w5,w3,w279,w222,w53,w233],[w249,w5,w3,w279,w222,w53,w233],[w5,w0,w279,w222,w53,w70,w233],[w265,w5,w0,w3,w279,w53,w233],[w338,w5,w3,w14,w222,w53,w246],[w338,w5,w3,w14,w53,w246],[w338,w5,w3,w222,w53,w255,w262],[w335,w5,w0,w222,w53,w70,w233],[w5,w0,w14,w245,w53,w70,w326],[w5,w0,w14,w222,w53,w225,w233],[w265,w334,w5,w0,w14,w53,w233],[w265,w335,w5,w0,w3,w53,w233],[w0,w14,w245,w222,w53,w70,w326],[w0,w14,w222,w53,w225,w233],[w265,w0,w3,w14,w245,w53,w326],[w339,w0,w3,w14,w245,w222,w53],[w163,w5,w3,w253,w222,w53,w233],[w249,w5,w3,w253,w222,w53,w233],[w5,w0,w253,w222,w53,w70,w233],[w265,w5,w0,w3,w253,w53,w233],[w227,w5,w3,w14,w222,w53,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 133 [6634186380293566641,14254668048549088604,14725665160765904341,1211760496883829660,1228671606033431432,830926275510067097,4304523132163844155,13529868485629442591,6644435057839832000,1367440217334333563,6629575461691199324,13572795926569794574,2239913821345268015,5509251217673165018,10020239548631264460,563437763271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w163,w43,w227,w5,w3,w222,w233],[w227,w5,w81,w3,w222,w53,w233],[w227,w5,w0,w56,w222,w53,w233],[w265,w43,w227,w5,w0,w3,w233],[w227,w5,w0,w3,w222,w230,w233],[w257,w5,w3,w14,w53,w233,w246],[w5,w14,w222,w53,w70,w233,w246],[w210,w5,w14,w222,w53,w233,w246],[w258,w5,w3,w14,w222,w53,w246],[w265,w5,w3,w14,w53,w233,w246],[w5,w3,w14,w245,w53,w246],[w5,w328,w14,w245,w53,w70,w233],[w236,w5,w328,w14,w53,w70,w233],[w5,w328,w56,w222,w53,w233],[w265,w43,w5,w328,w3,w233],[w5,w328,w3,w222,w230,w233],[w5,w328,w3,w14,w53,w340,w233],[w5,w328,w3,w14,w53,w259,w233],[w5,w328,w3,w245,w47,w53,w233],[w5,w328,w3,w14,w260,w53,w233],[w256,w5,w328,w3,w14,w53,w233],[w210,w5,w328,w14,w245,w53,w233],[w5,w328,w3,w245,w279,w53,w233],[w43,w5,w3,w329,w222,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 201 [2063481082791195932,1953466347554604315,17356530818163260447,14103918339270925348,14103338189633729473,7848714023475270593,14992285520413905487,1239035388842488240,15051471937674017647,1949525098907963600,13383392641426201692,2021583775853288371,13527601278788678939,13525090109597921713,13065419377155881905,12742325817321438129,1216448824935306705,1233453434931976973,7578446957929827867,15190001308883980123,3196319451321923509,15409382311107607839,6168694945644612880,18812257037291]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w43,w5,w3,w222,w233,w226],[w5,w3,w222,w53,w226,w262],[w236,w5,w3,w14,w222,w53,w226],[w236,w5,w3,w14,w53,w226],[w5,w3,w14,w228,w222,w53,w233],[w5,w3,w14,w228,w53,w233],[w163,w43,w5,w3,w245,w222,w233],[w163,w5,w3,w245,w222,w53,w262],[w249,w341,w5,w3,w222,w53,w233],[w249,w5,w3,w301,w222,w53,w233],[w249,w5,w3,w222,w263,w233],[w342,w5,w3,w248,w222,w53,w233],[w342,w249,w5,w3,w245,w222,w53],[w5,w3,w248,w222,w47,w53,w233],[w5,w3,w14,w248,w343,w53,w233],[w257,w5,w3,w14,w248,w53,w233],[w5,w14,w248,w222,w53,w70,w233],[w210,w5,w14,w248,w222,w53,w233],[w5,w3,w248,w301,w222,w53,w233],[w43,w5,w3,w248,w222,w53,w233],[w5,w3,w248,w222,w53,w233,w262],[w5,w3,w14,w248,w53,w330,w233],[w265,w5,w3,w14,w248,w53,w233],[w5,w3,w213,w14,w248,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 177 [16977334010539586277,1074983844822734315,14335463110499758364,13961693121253547036,2084017768260088081,1853714004774903637,8203009307112672015,14752316229900744369,13546281892371545274,2165981655285806687,11249037615232659214,2073611729863908380,14803066284516950465,13248266814666424657,2079496562861257081,1463456693292362988,17826357398973389595,17067354977408388420,2257798592872782681,8212866936636075863,268165510579]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w4,w5,w3,w14,w248,w53,w233],[w5,w3,w14,w248,w53,w70,w233],[w5,w14,w248,w53,w70,w233],[w210,w5,w14,w248,w53,w233],[w249,w5,w14,w245,w222,w53,w70],[w249,w5,w14,w245,w53,w70],[w249,w268,w5,w14,w222,w53,w70],[w249,w5,w56,w222,w53,w233],[w249,w5,w3,w222,w53,w344],[w249,w265,w43,w5,w3,w222,w233],[w249,w265,w43,w5,w3,w233],[w249,w43,w5,w3,w245,w222,w53],[w249,w43,w5,w3,w222,w285],[w249,w5,w3,w245,w222,w53,w262],[w249,w5,w3,w222,w230,w233],[w5,w3,w14,w222,w53,w345,w233],[w249,w5,w3,w14,w245,w53,w330],[w249,w268,w5,w3,w14,w53,w330],[w249,w5,w3,w14,w222,w53,w340],[w249,w265,w5,w3,w14,w245,w53],[w249,w268,w265,w5,w3,w14,w53],[w249,w5,w3,w245,w222,w47,w53],[w249,w5,w3,w14,w245,w343,w53],[w249,w257,w5,w3,w14,w245,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 166 [13601346880544027628,17013258246171802817,12745484973707631564,13491443337971568881,14752861010248392651,12957943205184335036,13064690907166587836,1998396589060987729,12805360192033897246,17717647858035964859,9204156864033831811,13020382494045976000,13507405659233825204,13527421414998261519,10439268187169823515,989495532369664725,15114328561774458354,12745663540629716702,1117538996198267764,12863600495336224815,1626045052399515076,451205479229]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w249,w210,w5,w14,w245,w222,w53],[w249,w5,w3,w245,w279,w222,w53],[w249,w5,w3,w213,w14,w245,w53],[w249,w4,w5,w3,w14,w245,w53],[w249,w5,w3,w14,w245,w53,w70],[w249,w210,w5,w14,w245,w53],[w249,w268,w5,w3,w222,w47,w53],[w249,w268,w5,w3,w14,w343,w53],[w249,w268,w257,w5,w3,w14,w53],[w249,w268,w210,w5,w14,w222,w53],[w249,w5,w3,w14,w267,w222,w53],[w249,w5,w3,w14,w267,w53],[w249,w5,w3,w14,w346,w222,w53],[w5,w0,w245,w222,w53,w70,w262],[w5,w0,w14,w245,w53,w70,w336],[w5,w0,w14,w222,w53,w269,w233],[w268,w236,w5,w0,w14,w53,w70],[w347,w5,w3,w222,w53,w233],[w5,w3,w222,w53,w233,w254],[w5,w81,w3,w245,w222,w53,w233],[w5,w0,w56,w245,w222,w53,w233],[w5,w0,w3,w266,w222,w53,w233],[w265,w43,w5,w0,w3,w245,w233],[w43,w5,w0,w3,w267,w222,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 116 [4399472529162439995,4318190403720170301,4452932830520130751,16983561789860368315,17698051482848050357,845616781777723297,6155852818423570364,16999700315454222785,17200744244574097893,13951901012996739520,6636929352852197825,1747147864076140444,2140625932584507840,1615]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w322,w348,w0,w3,w222,w53,w233],[w349,w348,w5,w0,w3,w222,w233],[w322,w5,w0,w3,w279,w53,w233],[w322,w5,w0,w3,w222,w230,w233],[w322,w0,w3,w222,w230,w233],[w5,w0,w3,w222,w53,w350,w233],[w5,w0,w3,w245,w222,w230,w233],[w332,w5,w3,w245,w222,w53,w262],[w5,w0,w3,w279,w230,w233],[w349,w5,w0,w3,w279,w233],[w5,w0,w3,w267,w222,w53,w262],[w5,w0,w3,w213,w222,w230,w233],[w351,w5,w3,w222,w230,w233],[w5,w3,w222,w230,w233,w255],[w268,w5,w0,w3,w14,w53,w259],[w265,w337,w5,w0,w14,w53,w233],[w332,w5,w3,w279,w222,w53,w233],[w251,w5,w0,w3,w14,w245,w53],[w251,w5,w0,w3,w14,w53],[w249,w223,w5,w3,w352,w109,w233],[w223,w5,w3,w14,w271,w53,w226],[w163,w223,w5,w3,w271,w109,w233],[w5,w3,w14,w271,w53,w226],[w223,w5,w0,w14,w53,w225,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 165 [66405062205595917,13911848916108514652,13912399639234332114,12344467784119730261,10055131260733430556,1779294349833593229,1953413847133311681,13957136650149633564,12807919382768804833,2220804358081200577,2029418917546499612,14302160769888001886,10164954319056612402,9651650653478523585,1231722524119320796,12451235172161386512,1087393985034570699,3012]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w223,w334,w5,w0,w53,w109,w233],[w223,w0,w14,w53,w225,w233],[w223,w258,w0,w3,w53,w109,w326],[w223,w227,w5,w3,w14,w53,w226],[w163,w223,w227,w5,w3,w109,w233],[w223,w5,w3,w109,w233,w226],[w249,w223,w5,w3,w109,w285],[w5,w0,w3,w353,w109,w233],[w227,w5,w3,w14,w53,w354],[w5,w0,w355,w14,w53,w356,w233],[w5,w0,w355,w357,w53,w233],[w249,w358,w5,w3,w213,w14,w53],[w249,w190,w5,w3,w14,w188,w233],[w190,w5,w0,w3,w359,w14,w233],[w190,w5,w0,w3,w274,w233],[w190,w360,w5,w0,w3,w14,w233],[w190,w5,w3,w14,w233,w255],[w249,w190,w5,w3,w14,w233],[w258,w190,w5,w0,w3,w14,w233],[w5,w0,w3,w14,w53,w356,w233],[w361,w5,w3,w213,w14,w53,w233],[w362,w3,w213,w14,w53,w188,w233],[w362,w5,w3,w14,w188,w70,w233],[w362,w5,w3,w14,w53,w363,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 136 [17432237954872439051,2881120441388199168,12398622451201477820,13741978985126020143,1539877792157708990,5890970759828090638,13526890980717763358,1536268096333601499,66405123829119889,12734069442892992904,15198719503431293059,15850618724797234866,10572824494034187423,12876285856695043919,3118955755941538706,1177]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w0,w3,w213,w279,w53,w188,w233],[w163,w5,w0,w3,w279,w188,w233],[w5,w3,w279,w53,w188,w233,w255],[w249,w5,w3,w279,w53,w188,w233],[w5,w0,w3,w279,w188,w70,w233],[w5,w0,w3,w279,w53,w363,w233],[w277,w5,w0,w3,w279,w188,w233],[w287,w0,w3,w14,w53,w188],[w5,w0,w3,w14,w364,w70,w233],[w5,w0,w3,w14,w53,w365,w233],[w5,w0,w3,w53,w366,w233],[w249,w5,w3,w301,w53,w188,w233],[w249,w5,w3,w53,w188,w367,w233],[w249,w5,w3,w53,w188,w368,w233],[w5,w0,w3,w213,w53,w368,w233],[w5,w0,w3,w230,w368,w233],[w277,w5,w0,w3,w368,w233],[w369,w5,w0,w247,w53,w233],[w370,w5,w3,w247,w53,w371,w233],[w370,w5,w3,w247,w53,w233],[w249,w5,w3,w247,w53,w371,w233],[w249,w372,w5,w3,w247,w53,w233],[w334,w5,w0,w14,w247,w53,w233],[w249,w373,w5,w3,w247,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 76 [12732454913096332333,940263398399065536,3183072469167475470,10055353852062731520,13741467329917333733,15471763296180679486,12913320641691039172,2046801251135108068,557509]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w322,w5,w0,w3,w247,w53,w233],[w5,w374,w0,w3,w247,w53,w233],[w5,w375,w3,w247,w53,w233],[w258,w5,w0,w3,w247,w53,w326],[w334,w5,w0,w3,w247,w53,w233],[w334,w5,w0,w247,w53,w233],[w227,w5,w376,w3,w247,w53,w233],[w227,w377,w5,w3,w247,w53,w233],[w377,w5,w3,w247,w53,w233],[w5,w0,w3,w293,w247,w53,w233],[w378,w5,w0,w3,w247,w53,w233],[w227,w5,w3,w247,w53,w233,w255],[w249,w227,w5,w3,w247,w53,w233],[w227,w5,w0,w3,w247,w53,w379],[w258,w227,w5,w0,w3,w247,w53],[w249,w5,w380,w3,w247,w53,w233],[w249,w5,w3,w381,w247,w53,w233],[w249,w5,w3,w247,w382,w53,w233],[w249,w5,w3,w213,w247,w53,w233],[w249,w258,w5,w3,w247,w53,w233],[w249,w383,w5,w3,w247,w53,w233],[w5,w384,w3,w247,w53,w233],[w385,w5,w0,w247,w53,w233],[w5,w386,w3,w247,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 92 [5425460083383152491,3705084924370030107,12398886849462984540,5411949387413935435,13050109624708799771,15784759746530423019,13956907150209344987,16938938473914678194,1960003854122356014,1953361275465190219]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w370,w5,w3,w387,w53,w371,w233],[w249,w5,w3,w387,w53,w371,w233],[w388,w369,w5,w0,w14,w53,w233],[w389,w334,w5,w0,w14,w53,w233],[w180,w378,w334,w0,w14,w53,w233],[w377,w5,w3,w390,w14,w53,w233],[w180,w377,w3,w213,w14,w53,w233],[w383,w5,w0,w3,w53,w250,w233],[w180,w276,w5,w0,w14,w53,w233],[w391,w5,w3,w279,w53,w233],[w249,w5,w278,w14,w53,w363,w233],[w5,w0,w278,w14,w53,w365,w233],[w5,w0,w278,w279,w53,w233],[w5,w0,w278,w14,w289,w233],[w5,w0,w278,w392,w53,w233],[w5,w0,w3,w282,w393,w53,w233],[w5,w0,w3,w393,w289,w233],[w249,w5,w3,w213,w393,w53,w233],[w249,w4,w5,w3,w393,w53,w233],[w249,w5,w394,w3,w213,w14,w53],[w249,w4,w5,w394,w3,w14,w53],[w5,w0,w3,w278,w279,w53,w233],[w204,w5,w0,w3,w279,w70,w233],[w277,w204,w5,w0,w3,w279,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 73 [827367895772056475,8614292278102178605,1004558622858644241,10073368792829692828,13165909387017947949,1070743236989653168,13527647930563694283,16936836493954714453,14857365334999875563,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w395,w5,w3,w213,w14,w53,w233],[w4,w395,w5,w3,w14,w53,w233],[w396,w5,w3,w279,w53,w233],[w362,w5,w3,w279,w47,w53,w233],[w362,w5,w3,w14,w283,w53,w233],[w284,w362,w5,w3,w14,w53,w233],[w362,w5,w14,w279,w53,w70,w233],[w210,w362,w5,w14,w279,w53,w233],[w362,w5,w3,w279,w53,w109,w233],[w362,w5,w3,w14,w53,w397,w233],[w277,w362,w5,w3,w14,w53,w233],[w362,w5,w3,w279,w283,w53,w233],[w284,w362,w5,w3,w279,w53,w233],[w362,w5,w3,w279,w53,w70,w233],[w362,w5,w279,w53,w70,w233],[w210,w362,w5,w279,w53,w233],[w362,w5,w3,w279,w53,w397,w233],[w277,w362,w5,w3,w279,w53,w233],[w362,w5,w3,w14,w398,w70,w233],[w362,w5,w14,w398,w70,w233],[w362,w5,w3,w14,w53,w399,w233],[w362,w5,w3,w14,w398,w109,w233],[w362,w286,w5,w14,w53,w70,w233],[w362,w400,w5,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 55 [15801082400705462759,14463506851667659204,13597162070485878972,10694980199934112472,7812772334205088659,235310695321]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w5,w281,w3,w14,w279,w53,w233],[w277,w5,w0,w3,w279,w53,w233],[w5,w0,w3,w279,w398,w70,w233],[w5,w0,w279,w398,w70,w233],[w5,w0,w3,w279,w53,w399,w233],[w277,w5,w0,w3,w279,w398,w233],[w280,w5,w3,w279,w53,w233],[w5,w0,w3,w401,w279,w53,w233],[w5,w0,w401,w279,w53,w233],[w402,w5,w0,w3,w279,w70,w233],[w402,w5,w0,w279,w70,w233],[w277,w402,w5,w0,w3,w279,w233],[w5,w281,w3,w279,w53,w233],[w163,w5,w3,w282,w279,w53,w233],[w163,w338,w5,w3,w279,w70,w233],[w163,w338,w5,w279,w70,w233],[w5,w403,w279,w53,w70,w233],[w286,w5,w0,w279,w53,w70,w233],[w277,w5,w403,w3,w279,w53,w233],[w163,w43,w5,w3,w279,w233],[w249,w5,w3,w279,w47,w53,w233],[w249,w5,w3,w14,w283,w53,w233],[w249,w284,w5,w3,w14,w53,w233],[w249,w5,w14,w279,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 127 [13311735274785246108,13599949246563477692,10082418166459052760,13599948095598672191,4597065310572114648,8700036081798795993,16108121633452302158,13286146166436264033,14720007396788302072,11245079027000253579,13311717706676422832,13972625345543727292,13597162070485878972,11244663142334257336,3373543567431372188,1931523193229979]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w249,w210,w5,w14,w279,w53,w233],[w249,w5,w3,w279,w53,w109,w233],[w5,w81,w3,w279,w53,w233],[w5,w0,w56,w279,w53,w233],[w5,w3,w279,w53,w326,w255],[w334,w5,w0,w279,w53,w233],[w5,w3,w279,w53,w233,w226],[w300,w5,w3,w279,w53,w233],[w163,w5,w3,w213,w279,w53,w233],[w163,w5,w3,w279,w283,w53,w233],[w163,w284,w5,w3,w279,w53,w233],[w163,w5,w3,w279,w70,w233],[w163,w5,w279,w70,w233],[w163,w68,w5,w3,w279,w233],[w249,w5,w3,w213,w279,w53,w233],[w249,w5,w3,w279,w283,w53,w233],[w249,w284,w5,w3,w279,w53,w233],[w249,w5,w3,w279,w53,w70,w233],[w249,w5,w279,w53,w70,w233],[w249,w210,w5,w279,w53,w233],[w249,w5,w3,w279,w53,w397,w233],[w249,w277,w5,w3,w279,w53,w233],[w249,w5,w3,w279,w53,w285],[w400,w5,w0,w279,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 209 [10055149795834740060,980811711324621909,10330285350704745419,8579677307982541357,14113947974327234769,6637770207215556037,16248069063766175089,14752040957924766065,5731699824390880441,13388875673113511368,17771046861047289848,13098100185022091120,14252984386555005116,11816544633457788364,10060069172115381452,11298277319784565660,6655418423635135262,14540078915704131531,17094992304924602073,14685055983777795019,17057752800349207900,14653655230671818993,8322576325006244669,2454722077568789790,156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w5,w50,w0,w279,w70,w233],[w163,w5,w0,w279,w70,w233],[w5,w279,w53,w70,w233,w255],[w5,w0,w404,w279,w53,w70,w233],[w405,w5,w0,w279,w53,w70,w233],[w5,w0,w279,w70,w233,w285],[w315,w5,w0,w279,w70,w233],[w406,w5,w3,w279,w53,w233],[w5,w0,w3,w279,w407,w53,w233],[w5,w0,w279,w407,w53,w233],[w5,w0,w3,w408,w279,w70,w233],[w5,w0,w3,w409,w279,w53,w233],[w410,w5,w0,w3,w279,w53,w233],[w277,w5,w3,w279,w53,w233,w255],[w277,w5,w0,w3,w283,w53,w233],[w277,w284,w5,w0,w3,w53,w233],[w277,w5,w0,w3,w279,w70,w233],[w277,w68,w5,w0,w3,w279,w233],[w5,w411,w3,w279,w53,w233],[w5,w0,w412,w279,w53,w233],[w5,w243,w3,w279,w53,w233],[w5,w0,w299,w279,w53,w233],[w280,w338,w5,w14,w70,w233],[w5,w0,w401,w14,w53,w399,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 176 [13311709278925278347,14461318725090458812,14252984404002851004,13100053003908203980,15266302016474631372,14755424852525640883,13099218474533440700,14757112444765389036,3299833182338981067,13309219618792681099,3354033763550458092,1048155411544997905,4750503673571893037,8574967982862008097,1012466088976026385,16684477818654625163,16252800062151245521,10574384552247220400,10020438474457527291,1006748068222681085,15614524959766842349,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w227,w5,w281,w3,w14,w53],[w163,w227,w338,w5,w14,w70],[w163,w227,w338,w5,w3,w14,w109],[w287,w5,w3,w14,w53,w255],[w249,w287,w5,w3,w14,w53],[w287,w5,w0,w413,w14,w53],[w334,w287,w5,w0,w14,w53],[w287,w5,w0,w3,w414,w14,w53],[w415,w287,w5,w0,w3,w14,w53],[w287,w5,w0,w3,w14,w416,w53],[w417,w287,w5,w0,w3,w14,w53],[w287,w5,w0,w3,w14,w53,w418],[w419,w287,w5,w0,w3,w14,w53],[w287,w5,w3,w14,w53,w179],[w163,w287,w5,w3,w14,w53],[w287,w5,w0,w3,w14,w53,w70],[w287,w5,w0,w14,w53,w70],[w210,w287,w5,w0,w14,w53],[w287,w5,w0,w3,w14,w53,w109],[w163,w338,w5,w14,w70,w326],[w5,w281,w3,w282,w14,w53,w233],[w338,w5,w281,w3,w14,w70,w233],[w338,w5,w281,w14,w70,w233],[w338,w5,w281,w3,w14,w109,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 156 [18209178951228095355,13820628888287502332,18103621661814928376,9804796950469118750,9274011397980162827,797483734873638702,8892276147812711182,13141698204635738427,12948096003050528944,13564573775513194087,12731873782680068031,796639896834912447,13816990672747182862,10071174327013979071,13311620131254636283,2031668478848293375,12808739510846200971,18209178955964529096,3318575936169573371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w5,w281,w3,w213,w14,w53,w233],[w5,w281,w3,w14,w70,w233],[w5,w281,w14,w70,w233],[w420,w5,w3,w14,w53,w233],[w338,w5,w14,w70,w233,w226],[w294,w5,w3,w14,w53,w233],[w249,w286,w5,w14,w53,w70,w233],[w249,w338,w5,w14,w70,w285],[w5,w0,w421,w53,w70,w233],[w315,w286,w5,w0,w14,w70,w233],[w422,w5,w0,w14,w70,w233],[w5,w423,w0,w14,w70,w233],[w338,w5,w243,w14,w70,w233],[w322,w338,w5,w3,w14,w53,w255],[w5,w14,w70,w226,w326],[w163,w5,w14,w225,w233],[w237,w5,w0,w14,w53,w225,w233],[w5,w288,w0,w14,w53,w70,w326],[w400,w5,w0,w14,w53,w225,w233],[w5,w0,w14,w53,w225,w238,w233],[w234,w5,w0,w14,w53,w225,w233],[w5,w0,w14,w53,w225,w272,w233],[w252,w5,w0,w14,w53,w225,w233],[w334,w5,w0,w14,w53,w424,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 273 [11528084247919179935,12876549867806253751,12817739193862177263,14969912109033896392,2029771803557868543,6582912441984482398,4256248250317355912,6182258818627188027,4308726841329071051,4308760926180228012,4283178837886907150,4335730664096373771,12804265615199080671,14635321976178407132,13309188790340766539,12885604186989313224,11507745146519013564,18103230131490446521,12950415445099056025,13429731387445850338,10049770150530386104,13550657532532039227,4260049262018968414,13425014693630295150,13109894622673056739,11886054620049421235,13294466382981446459,12952266679700927423,14966516765218029491,13597765627524807627,17344413080686902030,15941455960899878836,8891010406875659067]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w425,w378,w5,w0,w14,w53,w233],[w426,w334,w5,w0,w14,w53,w233],[w425,w427,w5,w0,w14,w53,w233],[w427,w334,w5,w0,w53,w109,w233],[w334,w5,w0,w14,w323,w53,w233],[w287,w5,w376,w3,w14,w53],[w287,w377,w5,w3,w14,w53],[w287,w5,w0,w3,w14,w53,w289],[w163,w227,w287,w5,w3,w14,w53],[w227,w287,w5,w0,w14,w53,w70],[w428,w227,w5,w0,w14,w289,w70],[w428,w163,w227,w5,w14,w70],[w377,w5,w14,w253,w53,w70,w233],[w377,w5,w3,w253,w53,w109,w233],[w377,w5,w3,w14,w53,w429,w233],[w377,w5,w3,w14,w289,w70,w233],[w377,w5,w14,w289,w70,w233],[w377,w5,w3,w14,w53,w430,w233],[w377,w5,w3,w14,w289,w109,w233],[w377,w292,w5,w14,w53,w70,w233],[w377,w237,w5,w14,w53,w70,w233],[w400,w377,w5,w14,w53,w70,w233],[w5,w0,w3,w253,w289,w109,w233],[w290,w5,w3,w14,w253,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 98 [12904747732303563531,18175241013370797535,18121204793316927228,6880203412408765435,13717696169536634830,11092910899577461232,17560590202475363391,12733579544775880461,13021229480986479404,11151538947065176252,12248314488683101292]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w227,w5,w3,w14,w253,w53,w226],[w163,w227,w5,w3,w253,w109,w233],[w5,w3,w14,w253,w53,w226],[w163,w5,w3,w253,w109,w233],[w249,w5,w3,w253,w47,w53,w233],[w249,w5,w3,w14,w431,w53,w233],[w249,w432,w5,w3,w14,w53,w233],[w249,w5,w14,w253,w53,w70,w233],[w249,w210,w5,w14,w253,w53,w233],[w249,w5,w3,w253,w53,w109,w233],[w291,w227,w5,w14,w70,w233],[w5,w0,w433,w14,w53,w430,w233],[w290,w5,w3,w293,w14,w53,w233],[w227,w290,w5,w3,w14,w70,w233],[w227,w290,w5,w14,w70,w233],[w227,w290,w5,w3,w14,w109,w233],[w290,w5,w3,w213,w14,w53,w233],[w4,w290,w5,w3,w14,w53,w233],[w290,w5,w3,w14,w70,w233],[w290,w5,w14,w70,w233],[w163,w297,w227,w5,w14,w53],[w227,w5,w14,w70,w233,w226],[w227,w5,w3,w293,w14,w53,w226],[w227,w294,w5,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 218 [17302758414454880967,16917409924289954224,16265307238058533105,13398516147795596081,12092404757668364305,14031266003352662986,13457810885757866687,2521084279442698163,17273767170735726539,18143817623862377920,13965591749246843963,14752328632075668666,14969050108845604815,8898935918725906367,11526399966425824671,13974584649312227261,16267761802285330881,16271452401175751361,13819211618015231941,7380110500605444039,3732178656537819921,4308709249136708524,4268229145596250926,17431196611513105355,14698056746482518935]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w294,w5,w3,w14,w53,w226],[w227,w5,w3,w213,w14,w53,w226],[w4,w227,w5,w3,w14,w53,w226],[w227,w296,w5,w3,w14,w53,w226],[w227,w295,w5,w3,w14,w53,w226],[w227,w5,w3,w14,w70,w226],[w227,w5,w14,w70,w226],[w68,w227,w5,w3,w14,w226],[w227,w5,w434,w14,w53,w226],[w297,w227,w5,w14,w53,w226],[w227,w5,w3,w14,w109,w226],[w43,w227,w5,w3,w14,w226],[w249,w292,w5,w14,w53,w70,w233],[w249,w227,w5,w14,w70,w285],[w5,w0,w224,w53,w70,w233],[w234,w237,w5,w0,w14,w53,w233],[w400,w292,w5,w0,w14,w53,w233],[w315,w292,w5,w0,w14,w70,w233],[w227,w5,w243,w14,w70,w233],[w227,w5,w3,w14,w53,w254],[w227,w5,w3,w14,w230,w255],[w227,w5,w299,w14,w53,w255],[w163,w5,w3,w235,w53,w233],[w296,w5,w3,w235,w53,w233,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 337 [17908338593171725147,1263324822684515082,12884634960563563371,13884463187821318021,13596595333738727162,4268172137145480883,7871074144155922895,1025603195398458171,12451166183714761931,15694657452851907500,4273056137128626886,4282268407743491131,7740469754970533179,12948887666793659147,9803839185312872118,12950325490233731947,4281633593666812608,10143996082307742475,13164321570402928376,2278596087699864566,1016141897771467505,16216912144456439051,3321438933276341936,13597407618304584620,13023479646527795683,13599394983165240052,13676812754353962188,14396533679503686844,12948464153720058586,13245255807650184083,12950300630429977356,14323843422807581624,4254523064508043542,13479620284797488008,13294820377507711931,14952146373141103536,823750474023024774,11249037569880587512,3464646217767964]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w5,w3,w235,w53,w233,w226],[w295,w296,w5,w3,w14,w53,w233],[w296,w5,w14,w70,w233,w226],[w295,w5,w14,w70,w233,w226],[w297,w295,w5,w14,w53,w233],[w322,w5,w3,w14,w53,w226],[w435,w5,w3,w14,w53,w233],[w300,w5,w380,w14,w70,w233],[w249,w436,w5,w14,w53,w70,w233],[w249,w5,w380,w14,w70,w285],[w300,w5,w3,w301,w53,w233],[w300,w437,w5,w14,w70,w233],[w249,w5,w438,w14,w53,w70,w233],[w249,w5,w3,w213,w301,w53,w233],[w249,w5,w3,w301,w439,w53,w233],[w249,w440,w5,w3,w301,w53,w233],[w249,w5,w3,w301,w53,w70,w233],[w249,w5,w301,w53,w70,w233],[w249,w210,w5,w301,w53,w233],[w249,w5,w3,w301,w53,w441,w233],[w249,w442,w5,w3,w301,w53,w233],[w249,w443,w5,w3,w301,w53],[w249,w5,w3,w301,w53,w285],[w249,w444,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 330 [17420417516616629489,717358627920396656,3158422491790126620,5891202470545519915,14919919462533773765,11248896943847031732,15344013196648135580,1020974867738725916,4300001082166329797,2029950200209191852,13641311042178690076,12876833374278369506,3115227271287518902,1044957344761113387,2019567462381198364,1636698386079008811,4256940770972959543,9814207289777433611,8690127150388046956,12950547138264931529,4308875168720821075,12953111396630612779,11082405135410986164,12951442908773293595,17040978311694759090,13388242306834530075,5886691243039938963,4263584192919715013,15554285476927728654,16054997177952289150,14707533665424687550,13713403810663849164,13745284090969518305,13510153585209118961,18136408024323447575,17121448926162415645,13750025930827128045,195750230255985905]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w249,w444,w5,w14,w53,w70,w233],[w249,w437,w5,w14,w70,w285],[w249,w5,w3,w302,w53,w233],[w249,w5,w14,w445,w70,w233],[w446,w249,w237,w5,w14,w70,w233],[w446,w249,w400,w5,w14,w70,w233],[w249,w447,w5,w3,w14],[w249,w3,w213,w14,w53,w448,w233],[w249,w449,w3,w213,w14,w53,w233],[w249,w5,w213,w14,w53,w303,w233],[w249,w5,w3,w14,w53,w304,w233],[w249,w450,w5,w3,w14,w53,w233],[w249,w5,w3,w213,w53,w451,w233],[w249,w5,w3,w14,w53,w452,w233],[w249,w4,w3,w14,w53,w448,w233],[w249,w4,w5,w14,w53,w303,w233],[w249,w4,w5,w3,w53,w451,w233],[w249,w453,w5,w3,w14,w53,w233],[w249,w5,w3,w454,w14,w53,w233],[w249,w5,w14,w53,w303,w304,w233],[w249,w305,w5,w14,w53,w303,w233],[w249,w5,w14,w303,w285],[w249,w5,w14,w53,w70,w306,w233],[w249,w455,w5,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 105 [14743881282463383183,2169579372414087657,12877114865588325324,1953678072481316275,4340373944085372699,14029474464512783545,12950606826842665923,12817451145327495996,14258873486731751907,10156658069803872947,1979098027595108831,1223732113089564446,17298077934084103739,2160041030983862557,160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w249,w237,w5,w14,w53,w456,w233],[w249,w5,w53,w70,w307,w233],[w237,w457,w5,w14,w53,w70,w233],[w457,w5,w14,w53,w70,w233],[w458,w237,w5,w14,w53,w70,w233],[w249,w400,w237,w5,w14,w53,w233],[w249,w237,w5,w14,w53,w70,w314],[w249,w241,w237,w5,w14,w53,w70],[w249,w241,w5,w14,w53,w70],[w249,w315,w237,w5,w14,w70,w233],[w249,w237,w5,w14,w53,w313,w233],[w249,w315,w400,w5,w14,w70,w233],[w249,w5,w14,w53,w70,w238,w233],[w249,w318,w5,w14,w53,w70,w233],[w249,w5,w53,w70,w242,w233],[w249,w3,w213,w14,w53,w459,w233],[w249,w4,w3,w14,w53,w459,w233],[w249,w5,w3,w14,w53,w309,w233],[w249,w460,w5,w3,w14,w53,w233],[w249,w5,w3,w461,w14,w53,w233],[w249,w462,w3,w213,w14,w53,w233],[w249,w5,w14,w53,w308,w309,w233],[w249,w310,w5,w14,w53,w308,w233],[w249,w5,w14,w308,w285]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 109 [2160762309194331321,13482575647445044185,13524797528003678687,4338035427439129019,12953213222868029244,13604456093319412916,13388132777299338428,4268087858226312116,18141822334919965823,12867029880334716871,16983759996860087132,11420706270543068339,18266385813157129003,2178438315328093671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w249,w5,w3,w213,w53,w463,w233],[w249,w4,w5,w3,w53,w463,w233],[w249,w464,w5,w3,w14],[w249,w5,w3,w312,w53,w233],[w237,w5,w14,w53,w70,w233,w239],[w240,w241,w5,w14,w53,w70,w233],[w240,w237,w5,w14,w53,w313,w233],[w237,w5,w288,w0,w14,w53,w233],[w237,w5,w0,w14,w53,w313,w314],[w465,w237,w5,w14,w53,w70,w233],[w241,w237,w5,w0,w14,w53,w313],[w315,w241,w5,w0,w14,w70],[w237,w5,w243,w14,w70,w233],[w315,w237,w5,w0,w14,w313,w233],[w237,w5,w0,w14,w53,w238,w233],[w237,w0,w14,w53,w313,w238,w233],[w237,w0,w14,w53,w238,w233],[w318,w237,w0,w14,w53,w313,w233],[w316,w237,w5,w14,w53,w313,w233],[w237,w5,w0,w53,w313,w242,w233],[w237,w5,w0,w53,w242,w233],[w400,w466,w5,w14,w53,w70,w233],[w400,w5,w0,w224,w53,w70,w233],[w234,w5,w0,w14,w53,w70,w467]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 174 [12818284543209909035,1989736584603480545,1953176231312301070,17963516361359667003,12947649885757852458,11262178568203881215,12624913141339212732,14703843539754154692,12878407398356368779,4290606130569916562,3714078036132088635,18101044375432706891,13599935069815123771,13599751503370055695,14770340918338503983,14685252126983831567,2159493322844652347,13021027478906376176,14978115517685953791,6608029403560478205,6554245780462263871,2187542907172773759,18068915861872340923,250666838]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w468,w5,w288,w0,w14,w53,w70],[w469,w400,w5,w14,w53,w70,w233],[w400,w5,w243,w14,w70,w233],[w5,w470,w0,w14,w53,w233],[w5,w243,w14,w313,w70,w233],[w315,w5,w0,w14,w70,w238,w233],[w315,w5,w0,w70,w242,w233],[w316,w5,w14,w53,w70,w238,w233],[w5,w0,w53,w70,w238,w242,w233],[w318,w316,w5,w14,w53,w70,w233],[w318,w5,w0,w53,w70,w242,w233],[w316,w5,w53,w70,w242,w233],[w471,w5,w0,w53,w70,w242,w233],[w5,w0,w53,w70,w242,w319,w233],[w320,w5,w0,w53,w70,w242,w233],[w472,w5,w0,w53,w70,w242,w233],[w5,w0,w473,w53,w70,w233],[w5,w0,w3,w474,w53,w109,w233],[w348,w0,w3,w213,w53,w109,w233],[w475,w5,w0,w14,w53,w233],[w349,w348,w5,w0,w3,w279,w233],[w322,w348,w5,w3,w14,w53,w255],[w236,w322,w5,w0,w3,w230,w233],[w322,w5,w3,w14,w230,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 199 [13351848233282106735,14648955095462482610,1030070578210093883,17854457844653145139,13176343731711687680,13023635840875306488,16378232007445131956,12734775187941819568,7718594389020554171,13532115918187984175,1061545762092208783,6916122749311957963,17874608592850582464,13500864859129325837,13597470860152585045,13536971388725545819,1110969704314107339,1005931955751464789,6655366471713786632,16963770290546683181,17077314766896844109,13294861464424520683,4289885057185813427,13294820374535540027,278142270735280]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w476,w322,w5,w0,w3,w53,w233],[w477,w276,w5,w0,w14,w53,w233],[w5,w0,w325,w53,w308,w233],[w163,w5,w0,w14,w308,w309,w233],[w5,w14,w53,w308,w309,w233,w255],[w5,w0,w14,w308,w309,w233,w285],[w310,w163,w5,w0,w14,w308,w233],[w310,w5,w14,w53,w308,w233,w255],[w310,w5,w0,w14,w308,w233,w285],[w5,w478,w3,w312,w53,w233],[w479,w5,w3,w312,w53,w233],[w5,w3,w312,w53,w233,w255],[w5,w0,w3,w245,w312,w53,w233],[w5,w0,w299,w480,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 142) (nx := stop_x_5) (decHints stop_P 88 [10020782643124312239,15614781150072618301,12887036805305120947,16713899372848032659,12740980330406337499,12804034876706832817,15632387992366211521,2024915317919137308,1275013138641706814,10055392190883476335,153429880860141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ ((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19))) ++ ((stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19))) (LevelN_append (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 638 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w5,w0,w3,w222,w53,w233,w481],[w223,w0,w3,w222,w53,w188,w233],[w223,w0,w3,w222,w53,w233,w326],[w223,w5,w328,w3,w222,w53,w233],[w163,w223,w5,w3,w222,w53,w233],[w249,w223,w5,w3,w222,w53,w233],[w223,w5,w0,w222,w53,w70,w233],[w223,w5,w0,w3,w53,w330,w233],[w265,w223,w5,w0,w3,w222,w53,w233],[w265,w223,w5,w0,w3,w53,w233],[w223,w5,w0,w3,w245,w222,w53,w233],[w268,w223,w5,w0,w3,w222,w53,w233],[w223,w5,w0,w3,w222,w53,w233,w285],[w331,w223,w5,w0,w3,w222,w53,w233],[w338,w0,w3,w14,w222,w53,w188,w233],[w428,w0,w3,w14,w222,w53,w188,w233],[w5,w328,w3,w14,w53,w188,w233],[w249,w5,w3,w14,w222,w53,w188,w233],[w202,w5,w0,w3,w222,w53,w233],[w5,w0,w3,w222,w53,w188,w233,w262],[w5,w0,w3,w14,w245,w53,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 494 [15108357452666585556,15122345223122720984,773125025705090333,14131519396603694656,6057266034900995000,12730357076233076960,1790410736046260234,926648394198014734,12328815221653160129,15896540771105658283,11230588903894194988,12759700003339627756,1142837273328703929,3337942613561101775,16999681609802822175,1288288888263035904,3418779595344728145,3521800674845766993,14898208497258314175,17590798036630092222,11741780888794428173,872320691394968607,1953308092074589196,17363837336386800652,360360519519240379,13740959311319843013,13740959319398686222,13498700958012284430,11194453383816547087,16911022492181549280,1949496675115118592,13309756343426214683,12690862620140286385,13046370691752636424,17460345307189596746,11201009402121498385,4980218318514868502,17993160625632164895,657273879254731442,15861274964020759388,13383459072251845772,13374346435886780059,7786331993465752473,13338425264269192379,4683620036453576891,11190208448164764603,6753904151156670251,6537739890246467253,10055445116689166769,2164946894915156780,12703159606989574917,12322493717099888664,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w5,w0,w3,w14,w222,w53,w482,w233],[w328,w3,w14,w222,w53,w188,w233],[w328,w3,w14,w53,w188,w233],[w249,w3,w14,w222,w53,w188,w233],[w0,w3,w222,w53,w188,w233,w262],[w0,w3,w14,w245,w222,w53,w188,w233],[w268,w0,w3,w14,w222,w53,w188,w233],[w5,w0,w3,w247,w222,w53,w233],[w5,w0,w3,w14,w222,w53,w371,w233],[w180,w0,w3,w14,w222,w53,w233,w326],[w180,w227,w0,w3,w14,w222,w53,w233],[w180,w5,w328,w3,w14,w222,w53,w233],[w180,w5,w328,w3,w14,w53,w233],[w249,w180,w5,w3,w14,w222,w53,w233],[w180,w5,w0,w3,w222,w53,w233,w262],[w180,w5,w0,w3,w14,w245,w53,w233],[w180,w236,w5,w0,w3,w14,w53,w233],[w180,w328,w3,w14,w222,w53,w233],[w180,w328,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 434 [3511315456142543680,5887641895166517506,14826340088056617883,2453882224294873288,11176697440978607035,12807025373939981499,8039410982809344923,16797225607191638204,16793390790762147887,6781047275825261491,17357350064722918297,1994281115973277029,12835504189693734317,11176697440973681083,11181236293690154171,12803909486158395833,360493974465655227,16941164231913093916,5831012579535619563,361574354826275755,8006023550338880830,13933014985167853308,13879825405982130616,6751148033564773397,13525630970577759259,13742371335567028228,17429020355675950774,13382176917421829204,12757327778801699773,1567380211256196784,12880489204378704668,6600354811503767993,13171831745577458587,11212585501203741625,10312839315460962747,13339129876600320755,17945493344324533147,13381952646117137394,6295768445212146129,1171007736180882356,10350193676205375234,1007607564200514244,1953325953882757922,17677122088155028411,1954266408433949643,1986568754161749774,2204897993617176859,13334626037118213819,17505968655783869339,1954159682602470939,125214]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w249,w180,w3,w14,w222,w53,w233],[w180,w0,w3,w222,w53,w233,w262],[w180,w0,w3,w14,w245,w222,w53,w233],[w180,w0,w3,w14,w222,w53,w233,w336],[w268,w180,w0,w3,w14,w222,w53,w233],[w180,w236,w0,w3,w14,w222,w53,w233],[w362,w5,w3,w14,w222,w53,w233],[w5,w0,w3,w279,w222,w53,w233],[w338,w5,w328,w3,w14,w222,w53,w233],[w338,w5,w328,w3,w14,w53,w233],[w163,w338,w5,w3,w14,w222,w53,w233],[w249,w338,w5,w3,w14,w222,w53,w233],[w338,w5,w0,w14,w222,w53,w70,w233],[w338,w5,w0,w3,w222,w53,w233,w262],[w338,w5,w0,w3,w14,w53,w330,w233],[w265,w338,w5,w0,w3,w14,w53,w233],[w5,w0,w14,w222,w53,w70,w233,w326],[w334,w5,w0,w14,w222,w53,w233],[w335,w5,w0,w3,w222,w53,w233],[w265,w5,w0,w3,w14,w53,w233,w326],[w5,w0,w3,w14,w245,w53,w326],[w0,w14,w222,w53,w70,w233,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 525 [13958152363683077083,11176733175215684529,13464550243615579035,13957141026989333201,12804753168058724789,9177225878776627393,14252691817849664961,18356302708584067505,1441433715980131367,5944474611459496732,18352662921253831408,2025217200201101275,10325053841259303232,4944835809319263252,16101976548371533531,1030977537319466832,7844122941015831771,2007272942146972908,6720045920724688305,13968999776320229604,15865914798867182834,6713789717850936048,14464078418402467375,14824074404063646706,17705822450721298866,18116955849469369144,12760755014609890555,12747360446873049529,13312895244571844543,12824980172873119664,1207793716791726000,13632140501378370460,16353047184984121113,13389132080724631308,5215695454684690880,8878299040590809995,10660500479890042950,4322150388707475504,4276163176388562108,15892172429390002956,2167730848671845825,1707394115882246540,10096534724385683067,6992829050342413761,12880818145770711830,14826153713521571434,13236496096906756376,17495862499572504791,13115722026429328532,14433873788292693178,13997822160790966021,15886191647367787512,6634384039096375282,13098099124921327839,6632883870624367025,13100050336458759180,14829734207521407180,2187737824378574277]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w265,w0,w3,w14,w222,w53,w233,w326],[w0,w3,w14,w245,w222,w53,w326],[w428,w5,w0,w14,w222,w53,w70,w233],[w428,w5,w0,w3,w14,w53,w330,w233],[w428,w265,w5,w0,w3,w14,w53,w233],[w428,w0,w14,w222,w53,w70,w233],[w428,w0,w3,w14,w222,w53,w330,w233],[w428,w265,w0,w3,w14,w222,w53,w233],[w377,w5,w3,w14,w222,w53,w233],[w5,w0,w3,w253,w222,w53,w233],[w227,w5,w328,w3,w14,w53,w233],[w163,w227,w5,w3,w14,w222,w53,w233],[w249,w227,w5,w3,w14,w222,w53,w233],[w227,w5,w0,w14,w222,w53,w70,w233],[w43,w227,w5,w0,w3,w222,w53,w233],[w227,w5,w0,w3,w222,w53,w233,w262],[w265,w227,w5,w0,w3,w14,w53,w233],[w268,w227,w5,w0,w3,w14,w53],[w483,w5,w328,w3,w222,w53,w233],[w5,w3,w14,w222,w53,w233,w246],[w327,w5,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 485 [13844042973801285841,1790412718060123640,10092036570012769294,874461357665808865,823380257654152331,11549054135616407567,17710603892078906115,11266893613908069248,2814170211820723285,16108121721024618076,14752865556936847968,13317527816357343733,10038793812263127224,8482419514726603612,15847301341880097691,17010407070582410459,15788243620931071195,14491206590089911180,13316511958327976488,12761019414970411802,15798360804462611901,14726731391755404272,14608181901320301357,11203683887231044082,18117026493098583990,11221766972190190843,795749533107518348,12824994425915472780,9222381728255426480,8813452143463448343,13383641562925293435,14263376957883921033,18161615474809048076,17906036191668210604,13645806748026123444,17594561949118671641,1966743156909911013,4939443148996741279,7354795351786011528,11185546278819203851,12762034824875338782,13380671379137810125,2169588147541619129,17360726604802485265,7786956720554426299,11466093913066925069,2166461290922184219,10132836210937032921,1497617891793246337,8507104923988597531,8213929922603899733,7844122734209208027,13195506342697921772,1765852721419325885]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w5,w328,w14,w222,w53,w70,w233],[w43,w5,w328,w3,w222,w53,w233],[w5,w328,w3,w222,w53,w233,w262],[w5,w328,w3,w14,w53,w330,w233],[w265,w5,w328,w3,w14,w222,w53,w233],[w265,w5,w328,w3,w14,w53,w233],[w5,w328,w3,w14,w245,w222,w53,w233],[w5,w328,w3,w14,w245,w53,w233],[w236,w5,w328,w3,w14,w53,w233],[w331,w5,w328,w3,w14,w222,w53,w233],[w5,w3,w14,w53,w233,w246]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 433 [14680524092987088411,1968552156883695045,1016671061761761109,1998221204067671227,11528084704929233339,15796641644821590461,3322263400040749909,17072050084758441772,13104238631241620379,13970647435877340509,14898383846408450482,12745531048671689150,14825200234158969065,3196478613836121554,1971466230155100385,13957140927389362673,14466373110937532621,15182128793842147765,14324743979318559152,18136472555877360061,14534693915819998201,3601671663879166386,11176697982137121580,14246233294522506041,5700356029586076406,13239370949418135988,1953257517863340791,13957143092230468383,9358228298462770629,1998221350110687664,1854271048410300222,1295262909170686734,17372026231591107372,17992297892403458321,11194560592257507270,16257039570409469455,14037557387281418736,500351788619087094,13515831742205376335,15883177244283292091,1353819577270430764,10806599700892670990,15914015929807196641,12884148541219476161,13356571145146514361,11362896005637060299,12815976272153348875,10643906647474157251,16761748797318738664,6594264040222287890,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w327,w5,w3,w14,w53,w233],[w5,w328,w14,w53,w70,w233],[w5,w3,w14,w329,w222,w53,w233],[w5,w3,w14,w329,w53,w233],[w5,w3,w14,w222,w53,w233,w226],[w163,w43,w5,w3,w222,w233],[w163,w5,w3,w222,w53,w233,w262],[w163,w5,w3,w14,w245,w222,w53,w233],[w163,w5,w3,w14,w245,w53,w233],[w163,w236,w5,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 347 [15789176653062848091,15811254125947119902,16816020896887335182,18089586117821194673,13036007329511312379,13517955162493898384,2446966145667543273,12818685910634796261,16076427786271923294,12808689906768302208,5903863699126531410,12818929068562852638,12821380776430621666,12746871762582197218,3134754606638482098,16226006697606114126,13742371334361217008,12823186433126588086,5892211134900793829,17833393504092107563,2029796450019405764,12706233015145868075,1032959653983216905,12745256127684761312,15068287197350523160,1515953583103610448,1779450631654627023,1062480097726688014,8165573419070892016,3430635762630116320,8265713999043972876,8105105432407137067,8342653585341876064,5906207903800150940,14373857926870603632,15764485395422429521,368]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w163,w236,w5,w3,w14,w53,w233],[w249,w5,w380,w3,w14,w222,w53,w233],[w249,w437,w5,w3,w14,w222,w53,w233],[w342,w249,w5,w3,w222,w53,w233],[w249,w5,w3,w14,w222,w484,w53,w233],[w249,w5,w3,w14,w248,w222,w53,w233],[w5,w3,w14,w248,w222,w53,w233],[w5,w3,w14,w248,w53,w233],[w249,w5,w14,w222,w53,w70,w233],[w249,w43,w5,w3,w222,w53,w233],[w249,w5,w3,w222,w53,w233,w262],[w249,w5,w3,w14,w222,w53,w330,w233],[w249,w5,w3,w14,w53,w330,w233],[w249,w265,w5,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 445 [8587057675579632475,14384765220318629745,12451234841695068531,17995741289509931979,6558358684005014500,11212705074549095863,9185051702659452635,16841652668946373499,16842813583337684400,14898384453561667264,12805730149290074558,1683190664085339569,13316867011502519823,17706389567803480957,18280181174302645088,11485851328333208338,2161376251374072081,16716657197290876121,18000610570033950783,13381696141220921142,14344371304703652281,4566929018041879294,1947806353963515312,1954137546792219623,9111274077294361551,16660844613201501147,1986617069148075200,13050124342528807353,1964116658004014417,12979122734611807022,5445610276261703905,13495963975603145659,12951859102392040767,12807036337390730416,6753656832530275761,1989762122105181659,1966681175513862367,428153794717087295,3322420244113005339,13097715700556681035,8317997954655948561,11212816199301634901,14253574859393948764,3396038128624790805,1970026986832269869,12817204042010311089,17488798671577346486,12912296984659341096,5425558506960172213,13020386823312707355,12805058329261159364,9821086498788849092,7203984470891935058,5462013260636826523,805758873371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w249,w265,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w245,w222,w53,w233],[w249,w5,w3,w14,w245,w222,w53],[w249,w5,w3,w14,w245,w53],[w249,w268,w5,w3,w14,w222,w53],[w249,w268,w5,w3,w14,w53],[w249,w236,w5,w3,w14,w222,w53,w233],[w249,w5,w3,w14,w222,w53,w285],[w249,w331,w5,w3,w14,w222,w53,w233],[w249,w331,w5,w3,w14,w222,w53],[w5,w0,w222,w53,w70,w233,w262],[w5,w0,w14,w245,w222,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 430 [12804212265930044251,3142275650712964660,10311918901898464572,5440947466557240501,1967258623347372680,10325376580873559627,13191274088732145088,10241021698517175833,15049782970543051281,17766946172275463952,15488127479057674721,2158312874573689503,12817196155379072475,17523473156680719871,10361581781694836705,15125100943073053426,1086443665240104435,7276339027612131830,16086046572158251467,3221412798027461569,1019135320725254462,6986175393327848347,16258822719651167154,17559917705805367792,13970135234947804189,11166586264413155096,12740657286256297995,1288225073860906628,1025425689178674097,6987550263622037985,11176557104475282194,16265910155444333979,15256739447968611250,2000144561836506042,13021228941844778782,13513826798548033010,1034834079181945736,10499510179071046299,1953466144290013771,1949701413797394462,845583796911418290,13627640803138280379,13462309129523221217,13083202225035145441,3119670434683072737,6668525426748427276,14196754206653422684,5765084375096736689,18209685779421007440,5767999291118148834,14582475333855157765,16356299364365627825,17999955684388626188,13360157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w5,w0,w14,w245,w53,w70,w233],[w5,w0,w14,w222,w53,w70,w233,w336],[w268,w5,w0,w14,w222,w53,w70,w233],[w236,w5,w0,w14,w222,w53,w70,w233],[w236,w5,w0,w14,w53,w70,w233],[w5,w81,w3,w222,w53,w233],[w5,w0,w56,w222,w53,w233],[w5,w0,w3,w222,w53,w233,w344],[w265,w43,w5,w0,w3,w222,w233],[w265,w43,w5,w0,w3,w233],[w43,w5,w0,w3,w245,w222,w53,w233],[w43,w5,w0,w3,w222,w233,w285],[w348,w5,w0,w3,w222,w53,w233,w262]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 390 [14644312679545294028,4367590867619643148,14757112065197423819,14208799429830089931,13387157359896082880,4375999863679852780,13901683872308705731,11813436309756688345,17657685866595728395,12736674186156960797,16426549511222267064,13617792305813457756,14761093496116812572,14753724071228001196,9064507772409531291,12408485332747435194,14757394155161045963,15861338880659475403,7927442216934165468,59073935156646283,2227890185241056542,1356110420228617184,16508819766096298689,5731776703332671683,12808714256884899419,1998221762042867211,16504579929054236495,14034291619608735233,2165878137698648773,6850462880044396868,1060012681867451824,5767627537967291888,5971862170011324640,9163729032564129285,14770598121175102649,14034854573427649387,6173885209528959685,13098915120592238048,12722420780326704632,6039853960149460660,5115332008781501680,5971866762047774469,13482575587104960831,18356304731990192411,4672127220847045917,147971979]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w348,w0,w3,w222,w53,w233,w262],[w322,w5,w0,w3,w222,w53,w233,w262],[w322,w0,w3,w222,w53,w233,w262],[w5,w0,w3,w53,w330,w233,w262],[w265,w5,w0,w3,w222,w53,w233,w262],[w265,w5,w0,w3,w53,w233,w262],[w5,w0,w3,w245,w222,w53,w233,w262],[w5,w0,w3,w245,w222,w53,w262],[w268,w5,w0,w3,w222,w53,w262],[w5,w0,w3,w279,w53,w233,w262],[w5,w0,w3,w222,w53,w262,w285],[w331,w5,w0,w3,w222,w53,w262],[w5,w0,w3,w222,w230,w233,w262],[w5,w0,w3,w222,w230,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 465 [15623299022185368588,15403949830636899864,4803966506306376389,14614708328510921647,10165111396903858368,6655524331966226829,6655213230337937757,200603705546710513,13099768130788085840,5827745942825075121,13090572145013368101,13527507459465221465,12369986898544148565,5917824380781156789,6681935071467129614,364438283071331099,15469598024454374686,17372026286337106449,17992119873140064052,15744317305688681757,2113614694674461376,11212583946009977388,13913261759243047617,1015797618762978757,12817627360087792940,8176770818513128122,6727354387455418578,2381877684270338349,2157606928817975691,13478730392494871054,16977261856829414144,2157820975809627627,12324862363835622686,1010315211801579691,5767898248624794603,1062480139481362864,10024456236534989349,7042818316106068193,1953454828675950806,1251156671650863900,15122826693354192989,2025212529911972127,15614791207510285084,13960700423853442517,2025244248541086129,16275758481670398431,6713789922921607604,15122874307091747808,1040367901]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w349,w5,w0,w3,w222,w233,w262],[w5,w485,w3,w14,w222,w53,w233],[w5,w0,w3,w14,w245,w53,w330,w233],[w268,w5,w0,w3,w14,w53,w330,w233],[w5,w0,w3,w14,w222,w53,w340,w233],[w5,w485,w3,w14,w53,w233],[w5,w0,w3,w14,w222,w53,w259,w233],[w265,w5,w0,w3,w14,w245,w53,w233],[w265,w5,w0,w3,w14,w53,w233,w336],[w268,w265,w5,w0,w3,w14,w53,w233],[w265,w236,w5,w0,w3,w14,w53,w233],[w332,w5,w3,w14,w245,w222,w53,w233],[w332,w5,w3,w14,w222,w53,w233],[w5,w0,w3,w245,w279,w222,w53,w233],[w5,w0,w3,w14,w245,w53,w336],[w332,w5,w3,w14,w53,w233],[w5,w486,w3,w14,w222,w53,w233],[w337,w5,w0,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 443 [15122807086995342053,12757883790280760856,13898438703351775515,13672277562391387922,13669851134607843006,6109613062018939317,16963911267804625845,8869051481699041509,14019548527073165691,7475046020491709186,13382439664590440367,6927604044536806653,3595313322944832202,9432142349873347358,7727667772520730203,788149601953768222,2451834732048923063,2423784687913001439,10662774247179138544,13597148456624659952,5705055902944183473,255302965145907977,1124481407446795899,17416742226997134789,13118829150836895881,13750017271145558301,6590382217798464023,13749148511857238263,1232608673636089277,1953414815962422252,12806507884648222683,17861802844722016913,2504777283158275846,10167106559138120161,16225363197792482017,6562199983499386352,14246228901434340286,17127719478791877094,13670080864877428369,12749042716877180621,7618320071209849265,15847282073473234523,3232206964313091180,7356941271710112731,4263848764032010433,2143585939723772245,10189629982434753310,16081240537814974945,6007338721]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w487,w5,w0,w3,w14,w222,w233],[w5,w486,w3,w14,w53,w233],[w337,w5,w0,w14,w53,w233],[w487,w5,w0,w3,w14,w233],[w268,w236,w5,w0,w3,w14,w53],[w5,w488,w3,w14,w222,w53,w233],[w5,w488,w3,w14,w53,w233],[w489,w5,w0,w3,w222,w53,w233],[w5,w0,w3,w14,w267,w222,w53,w233],[w5,w0,w3,w14,w267,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 348 [6827100500013692389,8869764377479107269,13165687589949892534,6563540508203726526,2189287212613266462,15784654361737789019,16797973512766319835,4259861977586425441,801101862298432315,16242346467190760990,2191879043188743777,9683272592632209893,16509750993315255942,10194810462367853585,11496612456445753265,15923635304139378964,14825215343797842625,13672278733320416690,13066290208259553717,13746902265845696953,13392317423362617777,2861951230629679537,2443518199282277979,14246225813094423326,2202790451125007796,3813192489491580386,13740959307736462403,844345428057071118,15824323862882950064,15122888217602161585,13090640011418541558,5502197326688204106,16984574777758534843,6825151049079316240,6129651201872751390,348607652666]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w490,w5,w0,w3,w14,w53,w233],[w491,w0,w3,w14,w222,w53,w233],[w492,w0,w3,w14,w222,w53,w233],[w5,w333,w3,w14,w222,w53,w233],[w5,w0,w3,w493,w222,w53,w233],[w5,w0,w3,w14,w346,w222,w53,w233],[w249,w223,w5,w3,w14,w53,w352,w233],[w223,w5,w0,w3,w352,w109,w233],[w249,w5,w3,w14,w53,w352,w233],[w249,w494,w5,w3,w14,w53,w233],[w5,w495,w3,w14,w53,w233],[w163,w496,w5,w3,w14,w53,w233],[w496,w5,w0,w14,w53,w70,w233],[w223,w5,w0,w14,w53,w70,w233,w481],[w223,w5,w0,w3,w53,w109,w233,w481]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 416 [14246487671231437653,11719274782562107063,13068237829803064106,868328157685568795,12370045366852455564,1034626941649771187,4091737878522322107,12369994050860884789,6682028735329289556,16999922952658175061,13095822376860069717,11212649687114544573,3390751708433266155,12855000339420878171,8272467231091543742,13108673098704518071,12347375131342933694,15828816036842766350,6650334241122618267,16112502582547258195,1953155669166193377,12804211761110641643,18137644464839986878,12746113926835187229,13020386685968151985,12952828499591804089,13381524565716685764,12864569601701491889,15258671508813732725,5425527971239937204,16550781287393863810,15806311272190729015,6583736990379010334,1362105084119529259,3721414851750727484,1264257624880979578,13373633585848355723,13450194778489412040,13599965687630644024,15194226748963995880,14464633709112376498,1014084736074367179,20907]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w5,w0,w3,w14,w497,w233],[w498,w223,w5,w3,w14,w53,w233],[w223,w5,w3,w14,w271,w53,w179,w233],[w163,w223,w5,w3,w14,w271,w53,w233],[w223,w5,w3,w14,w271,w53,w233,w255],[w249,w223,w5,w3,w14,w271,w53,w233],[w223,w5,w0,w14,w271,w53,w70,w233],[w223,w5,w0,w3,w271,w53,w109,w233],[w498,w5,w3,w14,w53,w233],[w163,w5,w3,w14,w271,w53,w233],[w5,w0,w14,w271,w53,w70,w233],[w249,w223,w5,w3,w14,w53,w188,w233],[w249,w223,w3,w14,w53,w188,w233],[w249,w180,w223,w3,w14,w53,w233],[w223,w5,w0,w14,w53,w70,w233,w326],[w223,w334,w5,w0,w14,w53,w233],[w223,w5,w0,w3,w53,w109,w233,w326],[w223,w0,w14,w53,w70,w233,w326],[w223,w0,w3,w53,w109,w233,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 425 [7053514778503819236,3595756941526599302,15813747268557858078,17036233226690713051,12867261022177422572,15842288944615794615,10193575660229827355,13699375142601985281,1336691540202885494,12797841629828159921,13957157381856606387,13311146451672043610,12951889658855158201,12819150769558438629,4508646050233225709,3130764483763278306,16005220330825430875,4355393684926586999,14685021000743242255,8620798368210227313,921844615735987404,14750355080629422859,14752891590201166739,13248658576065215674,14068324586863446956,17419004939301599418,13669930903910685504,3106147814159270333,2368627441286191915,12806473421629275058,6186779425115323313,1007595414552648731,12762000243944037154,12807026441755155163,16121914564426326450,8867901281513856737,820483960769117030,1783673211336857185,2157472217508803025,2157436533686186494,17786927956385206270,13957137724921003080,5259023342458948555,13532121650432949333,15066741807286180024,2157713215815626264,23976022508637215,17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w428,w223,w0,w14,w53,w70,w233],[w428,w223,w0,w3,w53,w109,w233],[w223,w377,w5,w3,w14,w53,w233],[w163,w223,w227,w5,w3,w14,w53,w233],[w249,w223,w227,w5,w3,w14,w53,w233],[w223,w227,w5,w0,w14,w53,w70,w233],[w223,w227,w5,w0,w3,w53,w109,w233],[w223,w5,w3,w14,w53,w233,w226],[w163,w223,w5,w3,w109,w233],[w249,w223,w499,w5,w3,w14,w53,w233],[w249,w223,w5,w380,w3,w14,w53,w233],[w249,w223,w5,w14,w53,w70,w233],[w249,w223,w5,w3,w53,w109,w233],[w249,w223,w5,w3,w14,w53,w285],[w249,w331,w223,w5,w3,w14,w53,w233],[w249,w331,w223,w5,w3,w14,w53],[w223,w5,w0,w3,w109,w233,w285]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 436 [10019413076103531659,13531264158801398923,13175483830433789384,13173823688265492184,383017958210452152,1788363436077420561,13093782373479975726,11365052251204144573,13068810267614845723,13672287237575723449,16091869103155909041,13915436096101094129,12757319782763711435,16999799232983486905,16723883240034344811,3106602063270649328,1289632538094672939,16942068740855553806,6132827772480199710,9102537163645754267,16937476235808035296,16275746328571584574,7417958049413066428,13670636115834352096,5900200514878814645,12979122454354679067,13021238798845260465,1964116705281293499,13478740891572878110,1070617678139079451,16112205949530627509,3110610402270165408,16266666232861801231,11176556660533211376,8654541204260723611,4259028227745258360,13020664894217498029,17418475146037670580,1998220609751751617,2435234506990542622,2975645332512223755,8654822389815579272,1954205084671679352,12807427256488901390,12514820231407123378,25066631222599451,2158663850171034521,6129681581089692527,16562936636788947739,11796933951153]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w5,w0,w3,w14,w353,w53,w233],[w223,w491,w0,w3,w14,w53,w233],[w223,w5,w333,w3,w14,w53,w233],[w5,w3,w14,w53,w233,w354],[w500,w5,w3,w14,w53,w233],[w501,w227,w5,w3,w14,w53,w233],[w227,w5,w0,w355,w14,w53,w233],[w249,w5,w355,w14,w53,w233],[w5,w0,w502,w355,w14,w53,w233],[w503,w5,w0,w355,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 376 [12347380592140991419,1564098947875673427,13244725596842708059,1034338810729270878,5378603324999659999,13672279908058664529,4997512004849680590,13067934151545346996,16963752989609057982,1949554149027703787,6827102707579758891,16544988445737376559,12808745000069478081,16336792114170028733,2198850347529784755,13026629700299554347,3111524718259520178,16729633651278159468,12819543749620264369,6594035299758815634,12982570936194300971,13238470871355194215,13403012026301377607,811909365010572468,1021187453315939323,206243031927200011,796656009318812541,16806077060384244747,18001418459999343289,12817721387697117965,10570477954510535058,13371945822245341500,3263300730734371250,18170776210145203892,17496587954402933035,11530009829529561869,15753792429085387565,5526955640659108018,49743626995154889,3289517488034066655,805438495739227915,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w249,w5,w3,w14,w53,w504],[w505,w5,w3,w14,w53,w233],[w249,w358,w5,w3,w14,w53],[w190,w5,w0,w3,w14,w188,w233],[w190,w5,w0,w3,w14,w233],[w249,w201,w5,w3,w14,w188,w233],[w5,w0,w3,w14,w53,w506,w233],[w361,w5,w3,w14,w53,w233],[w249,w180,w5,w3,w14,w188,w233],[w362,w5,w3,w14,w53,w188,w233],[w5,w0,w3,w14,w279,w53,w188,w233],[w5,w0,w3,w279,w53,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 376 [14448885584502110696,9419721388315501492,2198515183119112990,9419422321261386027,5502075131746051506,3141589626592848987,16297153291969475042,11417235757366612657,17568791236795135787,11036948414148226845,10570706890400865067,10046241364907041465,17428731731863346848,3509301495729436347,14924356015329350122,10019961553425558411,4746897700406889227,17490043624915430174,12817291819267784477,13371715128734953654,1051784987310076594,3110748193679995359,12731870642637652148,13026011791708112069,849909432341479904,11833834934394203083,1021010291933701962,11326603576206477132,2194020008183574799,3107046901378915867,16480689132996602777,13496528647888784784,12877862151845624251,17962921856289746420,10046510619286366698,2244589508955413467,13452273676702191689,2182309884289047616,207037538169828491,207042634975746232,206933648378703354,3209888055296570076,8877523649]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w338,w0,w3,w14,w53,w188,w326],[w249,w338,w5,w3,w14,w53,w188,w233],[w334,w5,w0,w14,w53,w188,w233],[w5,w0,w3,w14,w53,w482,w326],[w5,w0,w3,w14,w507,w53,w188,w233],[w5,w0,w3,w14,w53,w364,w233],[w428,w227,w0,w3,w14,w53,w188],[w377,w5,w3,w14,w53,w188,w233],[w249,w227,w5,w3,w14,w53,w188,w233],[w508,w227,w5,w0,w3,w14,w53],[w249,w5,w380,w3,w14,w53,w188,w233],[w249,w437,w5,w3,w14,w53,w188,w233],[w249,w5,w3,w14,w53,w509,w188,w233],[w249,w202,w5,w3,w14,w53,w233],[w249,w373,w5,w3,w14,w53,w188,w233],[w249,w5,w3,w14,w53,w482,w188,w233],[w5,w0,w3,w14,w53,w510,w233],[w373,w5,w375,w3,w14,w53,w188,w233],[w5,w375,w3,w14,w53,w188,w233],[w511,w5,w3,w14,w53,w188,w233],[w5,w0,w3,w53,w188,w368,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 452 [206896480372710468,12732875579506864318,12806551650857513504,14113208902556483760,12815204604844753853,13149217572190208176,6969532293313204400,802215840297795766,802540274586934283,12982939847325038852,14245414161294691904,12733019409236676548,1359942012260855280,1237918919385724864,4225302557841132459,18197995909741934788,854591063599057931,6573338909564767246,1953397358509913527,1053209752989437081,2007228690033577068,2975695239570139337,16589929022182438952,809376226189981617,6590372338363611963,13227549374690326827,8482348870031977972,12955082313352039219,13021236608411880155,2035146664023590953,1963901441477489180,16540573454147724472,14245138215456755888,9001304020139427252,12333304028504751339,13453112268587842085,13464304663569509178,13212210069656670641,13168782302294227317,13515788129691948747,3131610718234108569,10440673362224958795,13669784641602133579,12861008546387571892,13081565316947819451,4696686751253204571,6392119379193934053,2797404865931]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w511,w5,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w368,w233],[w5,w0,w3,w53,w368,w233],[w512,w5,w0,w14,w53,w233],[w5,w513,w3,w14,w53,w233],[w5,w0,w3,w247,w53,w233,w514],[w5,w0,w3,w247,w53,w371,w233],[w249,w180,w5,w3,w247,w53,w233],[w5,w0,w3,w14,w247,w53,w233,w326],[w227,w5,w0,w3,w14,w247,w53,w233],[w249,w5,w3,w14,w247,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 377 [13026016246409444955,2975555068938544837,10512124891780537118,6300784897643072331,16534252793520008236,16999771536329328048,16293564645413208293,12370036143133699235,13742933355591835251,2175188879076275544,16951024424462472167,2172387254830281189,8155444071009279883,16623880368984339938,2184780311611907681,3595313097059230691,2175772013805591326,6578684124996153826,2175768851749624652,3842700788222538210,16623686607437882547,3697543622240892357,5828788235918389296,1359965239023809333,7724601010222654650,4903910027209756734,12913320628896063307,13021266295762563300,12767129580127697329,5448593910148058445,13149125850663992078,12348918568586391030,840768790904654636,13212248154305886978,15438088057847502197,5597160265156891065,1954082555874327579,1359835694894893899,13511409908665596350,78951048]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w5,w0,w3,w247,w53,w233,w262],[w373,w5,w0,w3,w247,w53,w233],[w5,w0,w3,w247,w53,w233,w326],[w227,w5,w0,w3,w247,w53,w233],[w249,w5,w3,w247,w53,w233],[w5,w0,w3,w247,w53,w233,w515],[w383,w5,w0,w3,w247,w53,w233],[w5,w0,w3,w387,w53,w371,w233],[w249,w180,w5,w3,w387,w53,w233],[w5,w516,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 415 [11212651832642153387,12809868722126719413,16963652828179575985,6076521539182848875,4809882744278834690,2512756993128381211,4903951906100917937,13836600731596076000,7277848751295413169,14251012495538913509,16556553519754241483,7736176304594234864,198231148768469727,3310625509468024876,3310627461981424466,7751308452418251634,5026267886486995648,3312998817572078684,15145038348628569266,3310631511583285019,1946449994702461938,16479149647113336251,4592349582061335760,14252153069846454710,1998276268242644469,3665733680528825931,13099770313052565938,1966748242472205243,6221563467842800459,16081258860950502190,6824285720123061298,3236799416067910414,383585711826481887,157045810783072300,17416194797629190188,372791530176078637,17360163689364082739,12983405764197167917,3678948589469779636,13200858973597309771,6146150349815462333,13090572594815110195,1966740490006040154,5569575112378895323,1217297425539747147,12804214041844309835,4748115283954218164,13025225631390696190,16365557554284442821,31661601]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w5,w0,w3,w517,w53,w233],[w180,w369,w5,w0,w14,w53,w233],[w369,w5,w0,w14,w53,w233],[w5,w0,w3,w518,w53,w233],[w370,w180,w5,w3,w14,w53,w371,w233],[w370,w180,w5,w3,w14,w53,w233],[w249,w180,w5,w3,w14,w53,w371,w233],[w370,w5,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w519,w233],[w249,w180,w204,w5,w3,w14,w233],[w180,w334,w5,w0,w14,w53,w233],[w180,w335,w5,w0,w3,w14,w53,w233],[w180,w227,w377,w5,w3,w14,w53,w233],[w180,w377,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 379 [2585943948152287204,16293515349648860478,13344974297503571505,16963770599248146614,1038957909137429215,13744621938950583990,13164220520120497846,4317564369289470902,16603482538055742315,6968958343632199345,13742319201142336366,13165828668748904118,4482177972970913350,2191914027669022822,3311468103113527779,13212236565770854289,15328298522743878517,11614204772486661300,13236725043978521419,13351848100064218407,12864588271915496676,5502075200465528244,13022473723975588699,2962888694986564244,1019981626361559326,14245137916442782839,1035460865089127860,3216100467570174844,2203574869731654202,3110580165090814763,10715384825203245279,1004497029172354878,12731880874232724420,16127722275965744743,12734140247418532898,4265717830213744224,13312840815361437875,17793742755574384352,6560349561878142731,14545556831680944999,1953280405049826742,12914514373943024603,14491206590661522610,41082206616]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w180,w5,w0,w3,w14,w253,w53,w233],[w249,w180,w227,w5,w3,w14,w53,w233],[w249,w180,w372,w5,w3,w14,w53,w233],[w249,w180,w5,w380,w3,w14,w53,w233],[w249,w180,w373,w5,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w250,w233],[w180,w322,w5,w0,w3,w14,w53,w233],[w180,w5,w374,w0,w3,w14,w53,w233],[w180,w373,w5,w375,w3,w14,w53,w233],[w180,w5,w375,w3,w14,w53,w233],[w5,w3,w14,w53,w233,w520],[w521,w5,w3,w14,w53,w233],[w391,w338,w5,w3,w14,w53,w233],[w227,w391,w5,w3,w14,w53,w233],[w5,w0,w278,w14,w53,w363,w233],[w338,w5,w0,w278,w14,w53,w233],[w227,w5,w0,w278,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 400 [17555176418612785452,5407558830649183192,10906341439121503415,5409417012699082233,16999887632888573426,7667953471676438367,16984417474922472891,9001424681390813360,3310896875995616747,4676207809071724003,18209075250605632427,1365485649708253741,8482971638654223035,13527043941913249207,13518569247203274225,13515779372808824361,4281848561911018393,2174072158926105659,13670326808160154088,9091393820275487410,14029474572692210408,7794374549526917812,12819544276163549982,16758651679994458605,9419326030687605425,3124226398021757787,13170697638447053691,1226155513994465215,795865603149969920,6628167305489288827,14391170926361240246,5425606171087060918,795879822649178314,8934010314694753164,1039009263348771835,3680617324998996665,16099079950139681756,10426034007459018432,4818688431369366524,12917132961304660146,16192915022926579896,18199240380084435141,15883031007273356843,4912854042055066064,832090658296171371,3691723646]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w249,w5,w278,w14,w53,w233],[w5,w0,w522,w278,w14,w53,w233],[w523,w5,w0,w278,w14,w53,w233],[w338,w5,w0,w3,w393,w53,w233],[w227,w5,w0,w3,w393,w53,w233],[w249,w5,w3,w393,w53,w233],[w227,w5,w0,w3,w14,w53,w524],[w249,w5,w3,w14,w53,w524],[w525,w5,w3,w14,w53,w233],[w249,w5,w394,w3,w14,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 359 [17429694415367223785,16264344785182187368,2169360678825923249,3106933073260038443,11037083722269272985,795972598975204459,16191207069708174009,994667983733120007,11580640583037476000,13166494227978304970,795898031922478232,14585870156519116272,15856623969750995133,16338999172728126987,16972769769385726128,39173474059733168,9082507409071318362,14829994654071701449,4818667751003131576,832090658296171351,16336127680773217438,10677463257669504497,3107082085626204383,12876329181026917899,10570477958149091808,12950019893434618553,7208867785052168467,7184280116527609444,9565894890630015035,13371945826526672072,1050386732947283586,12819544276163529003,3340329406353815682,2223404291774503756,10570491148674767147,6783188028474141470,3132019750501818855,15799436339007705570,2917807789008085427,10570706890400865038,697]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w204,w5,w0,w3,w279,w53,w233],[w204,w5,w0,w3,w14,w289,w233],[w395,w5,w3,w14,w53,w233],[w396,w338,w5,w3,w14,w53,w233],[w362,w5,w3,w14,w279,w53,w233],[w362,w5,w3,w279,w53,w233],[w362,w526,w5,w3,w53,w233],[w362,w5,w3,w14,w53,w398,w233],[w362,w338,w5,w14,w53,w70,w233],[w362,w338,w5,w3,w14,w53,w109,w233],[w362,w5,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 380 [4818597274387682443,12917132714929861328,1359854588484835512,4760626189336883905,14684984720602383499,3739164107639440095,13165221138051828555,2463668382560374966,16378196612712385355,8266892640129168560,1113734137336519539,1950322877386730993,12817721620900162334,8266799883800485522,8625157977201388318,1681733801337387912,8897199117918360287,4692680141266990878,6792027984546345703,3312046975619035458,16092819370863979573,16324166919031899730,2173432319855222673,4891596746030739940,13055357914324086238,16081744237893443373,18398013216361332306,8206717912636655149,16440868294060504382,2585552050496859569,3869932821448374110,17343752351479113563,14079061040248333869,5971732472385108150,4394399697931386296,795901334431403771,3311644221065919483,17345817490894851029,15050901969127024173,18089565021337942205,8443670524931574779,13007853627214323675,14500551294459285137,15928660900083276691,10430266027708440459,16860238321700182814,3217010864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w5,w0,w3,w14,w279,w53,w398,w233],[w163,w338,w5,w3,w14,w279,w53,w233],[w338,w5,w0,w14,w279,w53,w70,w233],[w338,w5,w0,w3,w279,w53,w109,w233],[w338,w5,w0,w3,w14,w53,w397,w233],[w277,w338,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w279,w53,w398,w233],[w402,w5,w0,w3,w279,w53,w233],[w163,w338,w5,w3,w279,w53,w233],[w338,w5,w0,w279,w53,w70,w233],[w338,w5,w0,w3,w279,w53,w397,w233],[w277,w338,w5,w0,w3,w279,w53,w233],[w163,w5,w3,w14,w279,w53,w233],[w249,w5,w3,w14,w279,w53,w233],[w5,w0,w14,w279,w53,w70,w233],[w5,w0,w3,w279,w53,w109,w233],[w43,w5,w0,w3,w279,w53,w233],[w277,w5,w0,w3,w14,w279,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 472 [1372238970532633623,13841656325003520691,13065751678189684921,944014131060132024,5426789362701914847,13018412562692723423,5752038330763390452,12891425352567639623,10058277335839616504,13127415501480944351,1353538820868115245,8697267947579786284,16133633261277373151,3182950728548794210,2489099111536673981,1047956824507052767,3976106503498265311,8277459153133428593,8614111439675133812,8277487846679439243,10055261632432695478,16767123276707323852,12786527545623719408,10073298404252367304,16108192923787168716,15617554226530268786,16087347494533803504,16124626046240553330,8587057356282401394,16214655967529464033,17566025622341251312,1268908402057059440,8805565389950082955,1328974874696541952,17375621328150322479,4379519687583446829,3419041251129651935,17442690718589181714,11172905885073847009,13704325419910638001,13899727771665480136,16847917592275109324,13900569650471439857,13098100155780479433,13892683198670451628,1202777595672124592,11245718724906140356,14254667438901522801,3216350592897308121,1273300035226610250,1041106956455256338,16095069211187867948,14034145332179419778,15108357533469852722,13311709050876955408,3215926436161139400,181036]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w5,w0,w3,w279,w53,w233,w326],[w163,w5,w3,w279,w53,w233],[w249,w5,w3,w279,w53,w233],[w5,w0,w279,w53,w70,w233],[w5,w0,w3,w408,w279,w53,w233],[w5,w0,w3,w279,w53,w397,w233],[w277,w5,w0,w3,w279,w53,w233],[w527,w5,w0,w3,w279,w53,w233],[w5,w0,w3,w279,w53,w233,w285],[w315,w5,w0,w3,w279,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 468 [8233176353730712647,14249924830134399601,3310687861804814869,1264140593567437384,14707843286312240220,1550046489765223617,17921937138773295839,1257041618392812400,9430380357386989815,9430428390876891321,8149202150522210763,8149106396690685067,3311221540103839726,18208366858774355416,3311220923056365613,661452861592255976,16342200950184841951,3221361120911424689,1019382377382551326,14465051328760237195,10045610990118299833,10073528499320884060,9884834700802364127,14252984386650824604,10583402607617559740,12190673243199814833,13098100197272034460,14496520645948266956,13098100202283392907,12682497966763379532,16802359225907353784,17955274319268985015,17923438879543844747,14035576949129812525,10028428451109767970,4811019280865504395,8174486382818627069,15409565109039849229,5900499131957428930,2005264096026832373,11736145530786510612,12831075033341801171,14253403399712012472,17623393801546090949,11275375154393209389,6391384988539084700,3176212613847529461,15186922594811166951,3228286175645674997,10019960515151956750,2417041209496947469,6426058815329580052,16126243983987774183,2067454397574331538,12975400568951479474,15067816058858402840,1351586956643544574,16108229222893429437,2341440372114]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w163,w526,w338,w5,w3,w53,w233],[w526,w338,w5,w0,w53,w70,w233],[w338,w5,w0,w14,w398,w70,w233],[w338,w5,w0,w3,w14,w398,w109,w233],[w249,w5,w3,w14,w53,w398,w233],[w280,w338,w5,w3,w14,w53,w233],[w338,w5,w0,w401,w14,w53,w233],[w402,w338,w5,w0,w14,w70,w233],[w163,w227,w338,w5,w3,w14,w53],[w227,w338,w5,w0,w14,w53,w70],[w227,w338,w5,w0,w3,w14,w53,w109],[w287,w5,w0,w3,w14,w53,w233],[w249,w338,w5,w3,w14,w53,w326],[w334,w338,w5,w0,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 463 [2265643169554919877,383064864919220501,10055302716467343735,2056767940984671132,10020043734338210574,14739098005983824640,14671755394868300683,10019958915983027659,10039195229473148491,12733181071884214172,795953559642540960,10086809702912166795,16089969742622477212,8482264053656626274,13279720190338358067,12953709208394214276,13381524608666358724,9388630991119235883,6591962721753084130,14410243063660656171,837677765802006278,11736112328526509991,3169567326322278333,17923942647984622350,10055401270461116666,10033469714152339968,12736095680997314059,4268054600792014768,689245230914407179,12684591422765006219,10033469715667007944,16715723510054849291,5624417487128344497,12732484885932798183,8938250577531238584,10019114487892347659,16108193391925988158,4907566773715521714,8960839774412620354,11761901469211310907,1446846542268098276,13123740144073654452,12829614469216675367,9396235494614246320,796613457824217218,795748705252407330,16406816308986579746,17400615611930468532,13970361625240007010,7548285910577647208,11962491]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w287,w5,w0,w3,w14,w53,w326],[w287,w5,w0,w3,w14,w53],[w163,w338,w5,w3,w14,w53,w326],[w338,w5,w0,w14,w53,w70,w326],[w334,w338,w5,w0,w14,w53,w326],[w338,w5,w0,w3,w14,w53,w109,w326],[w287,w0,w3,w14,w53,w233],[w338,w5,w281,w3,w14,w53,w233],[w5,w281,w3,w14,w53,w233],[w338,w5,w3,w14,w53,w233,w226],[w300,w338,w5,w3,w14,w53,w233],[w163,w338,w5,w14,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 436 [7080796901812683332,12889130281972393595,12782928450333947492,4286132149347726944,3310492601332183775,18064746294105268107,16492232395316771629,7473296317041305520,15931161722346058463,13813349208279986491,12762125957356858867,18095014391715973040,854327096295656443,18098891514527069963,4268140840368176123,16072092574806641660,12736092578511896498,795794884491342015,7131364137355644475,10091171876294779633,2189061877516368742,7224374001196408379,12948888934588775326,2755677272754152368,13203478747952347918,14371957139955382143,11736230182661566913,14042092205560545231,14042220323972972484,10050959044608442310,13819215321809951995,14030058515857596279,2169656791052378804,11253917919226047275,2029763850243874347,9808324831642848811,8467575540742044523,9796446785977365847,3310343324921676511,8680707035852651452,2199881711594039416,8539633134779972459,4283460299936413015,13818164133129591819,11258921840071683570,14969912109133119427,13816990604527128511,10024726472230186495,13511607694903867840,10032271508727982536,10064431559407684035,18130519704360225692,805577745235100383,18143819806913797788,52219]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w163,w338,w5,w3,w14,w109,w233],[w163,w43,w338,w5,w3,w14,w233],[w249,w338,w5,w14,w53,w70,w233],[w249,w338,w5,w3,w14,w53,w109,w233],[w249,w338,w5,w3,w14,w53,w285],[w528,w5,w0,w14,w53,w70,w233],[w286,w338,w5,w0,w14,w53,w70,w233],[w286,w5,w0,w14,w53,w70,w233],[w400,w338,w5,w0,w14,w53,w70,w233],[w338,w5,w0,w14,w70,w233,w285],[w315,w338,w5,w0,w14,w70,w233],[w338,w5,w81,w3,w14,w53,w233],[w338,w5,w0,w56,w14,w53,w233],[w322,w338,w5,w0,w3,w14,w53,w233],[w338,w5,w0,w3,w14,w230,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 489 [1347441726308872883,7741959405043586913,12759175890218254608,15690946760125910552,1381474973286206239,13387443253735920307,484338236790804704,12793319242295275915,13105720978813165080,12731880383875952867,10583431834043003827,16482245212530064561,14042024952074514608,13599942559096945853,4317876667406332848,13380338387741892363,9405804153347027604,3310464838491341374,9379630996306731609,4268264753919671480,16413572850937659617,18171454711864596656,12747377971687099275,14463517704877292200,13597162070485878972,6209899634265623352,10055406543773922015,906283218275351452,14539812777893862556,10073201940856809415,18216147802748149643,3310965746017758477,7362810037196802829,4268177089386418911,12752962359714296761,14627915665813404108,15194929411838942259,17018524527328748465,14644522687064186427,17429971601617264187,12950415443259768109,10583456422947696866,949682521242122429,8897770615725767563,7807934963053755483,1261816142749301755,8870041470134231041,1206877531755940622,13371381781589723915,2895237079242233176,796671740180466476,1012055970627161002,809256001069779851,16096369708464646942,13237903455485322450,18238999645469782974,10020061370373505041,13296797133192605873,3054547888]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w349,w338,w5,w0,w3,w14,w233],[w422,w5,w0,w3,w14,w53,w233],[w5,w423,w0,w3,w14,w53,w233],[w338,w5,w243,w3,w14,w53,w233],[w338,w5,w0,w299,w14,w53,w233],[w334,w227,w5,w0,w14,w53,w233],[w5,w3,w14,w53,w226,w326],[w163,w5,w14,w70,w233,w326],[w163,w334,w5,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 373 [4281651556092609283,1228952670181550907,1421030264966184704,13094128938229932858,12299641433890207685,2484687536462121523,1325100291705473851,5505001997592052257,8951814089623698190,13135492288713789867,4268054747198763559,13236328577687233041,11736124471830607285,7430490403433875323,12948925209028298875,13237903455485321491,1281887559382786998,7544627288247548416,13034456043261495419,801103856239797168,7548227250012195870,16190969655337712430,12746226952717684353,9706638313432886768,3812322271298775147,13109899743565742984,3311200929535996851,12876832636508257117,14042218684905945907,16992005261205159858,18103080443173912497,13813582118146519099,12948758693729516495,16699276721852727231,4322184085104168553,18101022157376142331,12817661694557500411,7384564285569479136,2070313851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w249,w334,w5,w14,w53,w233],[w237,w5,w0,w14,w53,w70,w233,w326],[w400,w5,w0,w14,w53,w70,w233,w326],[w335,w5,w0,w14,w53,w70,w233],[w5,w0,w14,w53,w225,w70,w233],[w5,w0,w14,w53,w225,w233],[w378,w334,w5,w0,w14,w53,w233],[w427,w334,w5,w0,w14,w53,w233],[w425,w334,w5,w0,w14,w53,w233],[w334,w5,w0,w14,w53,w109,w233],[w335,w5,w0,w3,w53,w109,w233],[w5,w529,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 425 [12817559254273670120,16221547719967421363,823738585734832305,4022523418907573051,14682644342142852923,10433920873300569595,4308312771721247804,13592972823658286019,2165030805524123387,16126048602601307707,863456574395107282,834238795803790331,13884795287119049673,13243534693418191808,12948887637459678179,9181146184863170480,16193749030217326070,3313464957902597617,18103339152802778045,863559779241163579,13816977409917244127,16191479371137082288,13678241020266806209,14101816897258632112,12948887626565529783,18090506393791740096,15194875868730194811,10123544352803305678,12911249278220836411,10127712728127372091,18289312955783085021,16229808770346847789,15857488945659057072,1014122313753538785,7131670789528435467,16347853539424036475,16085568396943309584,4274959159506943954,4268061400549679839,1025426381476674411,4268248112171842555,17562333063334997489,14280912347969818157,8867052001755423480,7269103439901190070,12254755013442382614,1015792115937028710,13142032625190402939,8871688766044422629,6594366838482369382,12963909337949657886,8897818167780816487,31590]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w5,w0,w14,w507,w53,w70,w233],[w428,w249,w227,w5,w3,w14,w53],[w227,w287,w5,w0,w3,w14,w53],[w428,w227,w377,w5,w3,w14,w53],[w428,w227,w5,w0,w3,w14,w53,w289],[w428,w163,w227,w5,w3,w14,w53],[w428,w227,w5,w0,w14,w53,w70],[w428,w227,w5,w0,w3,w14,w53,w109],[w428,w163,w5,w14,w70,w233],[w5,w0,w14,w53,w530,w70,w233],[w428,w400,w5,w0,w14,w53,w70,w233],[w377,w5,w3,w14,w253,w53,w233],[w377,w5,w3,w14,w53,w289,w233],[w531,w227,w5,w3,w14,w53,w233],[w227,w377,w5,w14,w53,w70,w233],[w227,w377,w5,w3,w14,w53,w109,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 463 [13401581147462045323,12736095976151399568,12732718142966911167,11579796657124281840,887476543506574650,13772262877036297019,2916224279542739488,1011921487367549224,2471963780632953915,2099718509882957691,14141936914993639954,17862084763767590349,2476467364583738925,8895184387598089211,13178341729004944379,8907607654923668512,13221402121555074830,863559861579794367,2287752619294980875,12736094944459878577,837157092770165688,13812750857343655694,1279830689623977456,18104385511920481083,13813585553926102267,1151570977843002127,12749606654575621048,17787167762175472099,18122758369957328397,18427290276972936187,13814461320024372749,5836581226692981683,13814994938233402639,18103507095783522224,5832378185862024187,3725518396632901578,6565817314914876219,15811489082193180086,17426342130415903355,2458088944627990061,3523818395384294905,2835919440848467726,17441071896124766402,13884808632308854317,3310721644389936630,3223941690383076127,17579936899470424926,6275039852080719800,863299677023867703,13889032082442419116,2002903563834998707,11027921298867141817,14640971476912693195,841060403261668107,16112523747620801291,16347830386270518498,72493]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w377,w5,w14,w53,w70,w233],[w5,w0,w3,w14,w253,w53,w289,w233],[w163,w227,w5,w3,w14,w253,w53,w233],[w227,w5,w0,w14,w253,w53,w70,w233],[w227,w5,w0,w3,w253,w53,w109,w233],[w227,w5,w0,w3,w14,w53,w429,w233],[w163,w5,w3,w14,w253,w53,w233],[w249,w5,w3,w14,w253,w53,w233],[w5,w0,w14,w253,w53,w70,w233],[w5,w0,w3,w253,w53,w109,w233],[w227,w5,w0,w14,w289,w70,w233],[w227,w5,w0,w3,w14,w289,w109,w233],[w249,w5,w3,w14,w53,w289,w233],[w291,w227,w5,w3,w14,w53,w233],[w227,w5,w0,w433,w14,w53,w233],[w227,w532,w5,w0,w14,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 459 [4365048969724246249,2158335686545105337,18089639386982506240,10865380372593052667,1660697943257030585,12903669641321308076,8581594654954413994,3310760823670831808,15108589027823700926,2870467379992604144,1215459478427610610,3310452982536123825,17372548014425444767,15765430198636626336,17500844216733391559,12891272983223955738,9921926900127079289,3311203177901205659,16136166558616468687,12876390569528668146,15479455328757789876,7857387422630135286,9042450232273325165,14695014627338386797,4236703615097339339,10019397339899473059,3218854450293464413,17500844188174455180,9033424807125899130,3072196885031496797,14631644480535182010,12420895744914558539,14676162235360916939,13394513483497409483,12748770033731944368,6193257762595844323,12913890996918555434,5441105589951748917,4344632567447358248,13381524608666193229,1020105662023798315,7112793177516878683,18118236082464652155,8626547279629715143,13812825788635614843,16338999022390966207,13820175332121612464,13310963793217158401,3511879403182797024,689245230914407179,10023883274871425917,12755284838958496523,16192886733186252224,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w227,w290,w5,w3,w14,w53,w233],[w290,w5,w3,w14,w53,w233],[w163,w227,w5,w3,w14,w53,w226],[w227,w5,w3,w14,w53,w233,w226],[w227,w5,w3,w14,w53,w226],[w300,w227,w5,w3,w14,w53,w233],[w163,w227,w5,w3,w14,w53,w533],[w163,w227,w5,w14,w70,w233],[w163,w227,w5,w3,w14,w109,w233],[w163,w43,w227,w5,w3,w14,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 486 [3476206597122521979,18170648418762850231,8615174498941366967,4467504876288212091,3169514057016212560,12876651338706668734,13259687401078370997,14374218364747899343,16081105490195689953,12877897429611100675,16336661943414862274,8896218630174782897,8879827410338216956,7740393065103628209,863419592579232529,16103741400373001132,1543454525921237763,14042091177779604311,4305509347782486140,9761700701699344187,9008289332253456504,8787331560278289211,16126276697576643663,17299416042186866179,1365117868311253309,17906896917073013771,18069480999601910077,13457799208474788157,13296618274329542128,12795076163533880819,9275311971893329392,13298918080021016055,3112879420464657334,4268194236099102599,8626002652391215480,1636697514411260795,12747358965813719863,18091372843563139263,13403802451714424771,14969912053031218239,14969912109133975487,1432074578960564159,914494309984292789,14613248944726846636,805577787565132602,14636325494768565660,18135483262304301791,14698618661044595837,6934965855255788491,4463374411393864476,484717093903786385,1009117421935063775,3311956695238701107,1087578360196948251,1381474973286206234,6510535595544089267,17775955179673005067,11885433728294177696,3407747249]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w249,w227,w5,w14,w53,w70,w233],[w249,w227,w5,w3,w14,w53,w109,w233],[w249,w227,w5,w3,w14,w53,w285],[w234,w5,w0,w14,w53,w70,w233],[w227,w292,w5,w0,w14,w53,w70,w233],[w292,w5,w0,w14,w53,w70,w233],[w227,w237,w5,w0,w14,w53,w70,w233],[w400,w227,w5,w0,w14,w53,w70,w233],[w227,w5,w0,w14,w70,w233,w285],[w315,w227,w5,w0,w14,w70,w233],[w227,w5,w81,w3,w14,w53,w233],[w227,w5,w0,w56,w14,w53,w233],[w227,w5,w0,w3,w14,w230,w233],[w349,w227,w5,w0,w3,w14,w233],[w227,w5,w243,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 465 [12731926495671339787,17416461755432485043,1030140325794672429,12771633175390137099,796639103524998091,18208247579459968827,2975642404149878541,4262696527317807691,9379630996307125170,4268217543639152843,4380766366012085176,1432053194616851214,1043933104932961469,14379936210855111371,14752871867862531258,3399639578430979533,4234422399324503980,14609898451741391627,8970234209245065418,4466107050614373562,1431901628948164593,13604190309892418251,18174152649311706955,5461471289804565515,14921515418516779743,18098642176573682618,13457666841538006969,4268054747249685436,13971217262571305931,12818296444578214842,12764291089831898620,18090444288044544979,2584841658318704793,2158037553845090480,18184263692056410976,18157225462306901547,9186089407248142444,16107044584868776728,863420071731233315,11027923694630514865,13406138758472750429,5696503273151467100,12745392300205062107,13149119115394408627,837688285533028023,12731871747723660197,13151394779792875112,217029718472090544,7726834918502151398,1036812039000883472,16336345192974072712,8144416034337961904,9690372452687236000,4256532701835071295,1980855867]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w227,w5,w0,w299,w14,w53,w233],[w163,w296,w5,w3,w14,w53,w233],[w163,w295,w5,w3,w14,w53,w233],[w163,w297,w5,w14,w53,w233],[w296,w5,w3,w14,w53,w233,w226],[w295,w5,w3,w14,w53,w233,w226],[w5,w14,w70,w233,w226],[w297,w5,w14,w53,w233,w226],[w5,w3,w14,w109,w233,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 399 [4281651556025283046,16612554954221096974,9521699805875562672,16336157520083267766,13236844225141126576,4394382097270931938,7912438900050096,8902224874504430394,7384543478159309819,3106405309282515851,3133145774574938971,12953111981852424990,13417243757456379839,12808747237546243511,14029481134815339186,12877676871310041777,18103339291544565426,4335625222378941243,8871575727762205483,12876559909914372022,12962124671577285302,17421651650668639158,3112879411986985533,18392562425067680648,3106388883700154941,16072831541905057835,3110740762391984163,2025637632397195323,12948894224454528555,4463827211045837910,4465419479151802417,3110610875207854978,16336847089797296616,4263549448060318640,2067783291522691768,3595327714379286571,4277625745922252574,13340752061226812383,3120521629935727282,2025752447492699435,12891601430102354923,13740977031589835446,17501753497403425250,16721349866456592957,7722423090569982402,17501302843593843998,7734118906811158845,7722313739301433573,16380351284709077788,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w43,w5,w3,w14,w233,w226],[w5,w3,w14,w53,w226,w262],[w373,w5,w3,w14,w53,w226],[w163,w348,w5,w3,w14,w53,w233],[w163,w322,w5,w3,w14,w53,w233],[w534,w5,w3,w14,w53,w233],[w535,w5,w380,w3,w14,w53,w233],[w300,w5,w380,w3,w14,w53,w233],[w249,w341,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 377 [16334805567188323883,13744624021464594869,1431913856629536086,7776427289399648954,3738748437842881387,16739412313469020942,10284222548019396086,6162429170848131918,6139872299024340379,16963777512193750363,2185181565281550007,11408119790802640619,6465450652440465131,7531815959350589877,5904653434946040774,13814703929217490967,18130379374263670975,12877395202965287419,8902530006366185399,4181328633148423270,7354936723991722915,12763130677809885691,3112236608501632482,8206317068646820699,5959717146087357307,13054575738046848555,6574739846608539874,6599381821167728055,11366441999389800539,6591186866592921737,17896026967602846668,6248400797686258675,14448313050239557047,13230341750878625686,11194642022048415353,5425477967221156924,14374854832848220715,32008422834683326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w249,w536,w5,w3,w14,w53,w233],[w249,w5,w380,w14,w53,w70,w233],[w249,w5,w380,w3,w14,w53,w285],[w249,w5,w537,w14,w53,w233],[w538,w437,w5,w3,w14,w53,w233],[w300,w437,w5,w3,w14,w53,w233],[w249,w5,w3,w438,w14,w53,w233],[w249,w5,w3,w14,w301,w53,w233],[w249,w5,w3,w301,w53,w233],[w249,w5,w3,w14,w53,w539,w233],[w249,w437,w5,w3,w213,w14,w53,w233],[w249,w437,w5,w3,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 428 [4005803672233947995,15258958279509862158,2844503315078956212,8740239913389860907,2205859795759589195,12950541330354676703,13023500522027606451,850137219224957620,3737771734544890940,8337544410234259856,3119713297649219387,13371244329012069048,7819064488993982353,2223404384348199710,16725966494214212505,16552799913964428182,8558446470298836400,11086696166426441998,13093579056068729224,8558727933950916029,13067037311451755883,17972756167532917554,8605385521488274237,7815834938501220156,7848779351712357277,13749148502217405407,12843206357112107705,15824275183152864883,15816601724172270007,14823450519925013945,12807889683103989454,3107045852476979057,11212583950221003595,3737810051935400370,16053595666004057713,15137406608291379193,18358136492877836729,9456986594706416445,16076476768616439788,4463602811858188851,6165964259310233539,16670977490532372023,2182886115497429904,5448111678602654665,3135084184950217627,4354114713306973890,1977992778667471839,4282047201003927883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w249,w437,w5,w14,w53,w70,w233],[w249,w210,w437,w5,w14,w53,w233],[w249,w437,w5,w3,w14,w53,w285],[w249,w5,w540,w3,w14,w53,w233],[w249,w541,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w542,w233],[w249,w5,w3,w14,w263,w233],[w249,w5,w543,w3,w14,w53,w233],[w249,w544,w5,w3,w14,w53,w233],[w249,w5,w545,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 384 [16077447908782021833,16076667713732973107,10440677380545689651,861100074971482411,4293840550975192124,10452732754005083103,14107178128038763278,4463543384137438918,4263584258454330259,16751271412768652348,15221588085804841845,13295390583424752503,8726736946459130754,6599385019137242552,10213520494782953563,13382298630795740104,13169259350989255858,12818856104536148381,14322508624241056669,3142346020241388486,7812665331115838283,16553404745387006877,2192271041690819418,13668962069431000795,2200372680873326285,11233583543224677561,16130727414067834459,2198523607794956689,3107064493564960475,10965007436540457449,14246489489764073051,14107669536937195206,12878533232004679366,10956860705690793140,14246489489764073051,4466930750096590531,5425478123432696596,3160360822248079915,16553471205988468779,13371945878066479794,4365053650890595970,3107064526473914411,9972616]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w446,w5,w3,w14,w546,w233],[w446,w249,w5,w14,w70,w233],[w446,w249,w331,w5,w3,w14],[w249,w5,w3,w213,w14,w53,w546,w233],[w249,w4,w5,w3,w14,w53,w546,w233],[w249,w5,w3,w14,w546,w285],[w315,w5,w3,w14,w546,w233],[w249,w5,w547,w3,w14,w53,w233],[w249,w548,w5,w3,w14,w53,w233],[w300,w249,w5,w14,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 325 [14437233591584149083,17127726075324772838,12876328027086659185,3139775485385685122,10512723434764407481,17429406520718347118,16407813968737547325,13020947630127362481,13270793352094057651,3136805004309441410,16409401385254302136,10860086747081335217,17823969369756252535,14902296239741365228,9740871746635154355,16653778288719595310,8207971842222923393,9419326460984723758,4050234378620011192,5902000511315241758,16365608131822215966,13172118401633543601,9562467700901108533,13672288225551893448,5434763016060498617,3340488241371121995,13094316363870002124,13672288225551893445,5425468350349669049,7947605279444257672,16085533280586058556,16072957997035198944,1030005901904679475,2182871546480768179,2182871546212326971]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w300,w249,w331,w5,w3,w14],[w249,w5,w3,w213,w14,w549,w53,w233],[w249,w4,w5,w3,w14,w549,w53,w233],[w249,w5,w3,w14,w53,w448,w233],[w249,w449,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w53,w303,w233],[w249,w5,w14,w53,w303,w233],[w249,w5,w3,w53,w451,w233],[w249,w5,w3,w14,w549,w285],[w249,w5,w14,w53,w456,w70,w233],[w249,w237,w5,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 385 [16751281453765784296,2178509052537137267,8376121653350587931,16110569879618733023,5565583498400676419,17490252811935116091,4464138446564086845,6598027695982701812,4464830706365461943,4366652285168327636,1989189424055403487,9401628552590990235,13970932534531808040,1953325548031000051,16080245798143220635,10912981323332835139,3110707267181602574,1111514162863005548,13958556367893839345,13339223265396306358,14245947413418326449,6805568215967840147,12745945501838534443,6043567859636023777,16801556305771052530,14495713300088795568,4989416190833889971,2194019440188516139,17599499187771936299,12819247966377815020,10570483916906110610,9504613466864587449,16263030111017809854,3106950610788250289,16749651674395538359,8279994019037803185,4488844064175963640,16126375682490228684,9601107889464063827,11036981605631204891,4344649367663037244,10754029426444028732,16126435150242927583,13210147646083904323,14106032402743800292,6043772751246652083,16126234944974402493,14212783063267262291,17631702351361063755,4920893]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w249,w400,w5,w14,w53,w70,w233],[w249,w373,w5,w14,w53,w70,w233],[w249,w5,w14,w70,w233,w285],[w249,w5,w14,w70,w285],[w249,w315,w5,w14,w70,w233],[w249,w5,w14,w53,w313,w70,w233],[w249,w5,w3,w14,w109,w285],[w249,w5,w550,w3,w14,w53,w233],[w249,w157,w5,w3,w14,w53,w233],[w249,w5,w56,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 381 [3696105385309805769,4335589559386185291,12951425349364689724,14212785056132086963,13961638998098009675,2025523984754336177,13486903451150151115,13021238826601483851,12807024448786981307,1987135526099073979,3797857522998882745,12818565859269260467,13552421093354778099,12804221630405522916,12953677112520522683,4465604070224925876,13482473586141804804,12941422296082095035,13351848458549671092,17359454147848147426,7196503831382568989,1954064323759617200,5421009294019218251,16479709957784384315,18209289003704646833,7196694734038570557,14173886563661623733,5420977477144261299,1986572643413674811,5425460488787694009,1954084080835671223,12805392567410745118,16479149206815225041,13067013404904803218,14029471166114746850,13380674677572819891,6565846420265678009,13523531356337173943,12805059266771393340,15767814958084307385,71655940253923801,16983604938310785323,11036930825037918641,10649090202198215467,12876329181037407036,1050108078077424097]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w249,w5,w3,w14,w53,w344],[w249,w5,w3,w14,w551,w53],[w249,w43,w5,w3,w14,w285],[w249,w348,w5,w3,w14,w53,w233],[w249,w322,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w230,w233],[w249,w349,w5,w3,w14,w233],[w249,w5,w3,w14,w53,w459,w233],[w249,w462,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 362 [14448885584502110696,1016412676528661428,10570477954635897131,16729498856196680478,2500234957800637105,12959911481019852587,2169375582362411489,10570478475239666146,10570478843593431822,13351812986614262679,10573250955887324050,15389045923544713998,1952576184010857172,13483244825629932302,11176609686209907531,12948907655494011320,12878519283832435651,15254732744226419892,9804630211986722329,14044487595022916363,12878520501621994419,1419674688944256180,11421331218740000897,1954064289090803755,9419721384020766491,2198515183119112990,3136804550505261355,12732996336578717848,9346301511484093364,9345270157497460811,1958644841247218462,2501568679201632744,3106106562661737439,4361241406423032363,12876276982605243359,16671047856808047284,11359835227211049873,5425478121272613692,1953328269444112939,141350284075]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w249,w5,w14,w53,w308,w233],[w249,w5,w3,w53,w463,w233],[w249,w5,w3,w14,w552,w285],[w249,w553,w5,w3,w14,w53,w233],[w249,w554,w5,w3,w14,w53,w233],[w249,w331,w5,w3,w14,w285],[w249,w553,w5,w3,w14,w53,w285],[w249,w554,w5,w3,w14,w53,w285],[w249,w5,w555,w3,w14,w53,w233],[w249,w556,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 386 [8265995886596896231,3141589623371903518,16302421787866816317,16293490373824516785,17479072450699104945,6293546688978282045,17743606190901946155,16263265244121428959,2441428950202392097,16326148678355594014,16409008946335096452,2441428083507585457,2443235982441391026,8349535316309057970,3524167338289759665,1268673945129459331,14639810965930126235,13495964043839845554,9635551993986239368,12953394537881416462,12747476893754306841,12948104888529398962,16728661189558777012,3326949434469523471,2198244507948016568,2198234803100957467,13527601283325290539,9562471091556102833,13527488623020854030,12804265598899684536,13315784159867812795,13275237634320151732,9635551520673739955,3106106309210942345,1989249885508765739,4262800141468211995,13299385179408269545,13391932620077777378,12870050900863303153,1953219988663968948,655410866987]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w249,w5,w299,w14,w53,w233],[w249,w315,w331,w5,w3,w14],[w331,w557,w5,w3,w14,w53],[w240,w237,w5,w14,w53,w70,w233],[w240,w5,w14,w53,w70,w233],[w400,w237,w5,w0,w14,w53,w233],[w237,w5,w0,w14,w53,w70,w233,w314],[w241,w237,w5,w0,w14,w53,w70,w233],[w241,w5,w0,w14,w53,w70,w233],[w315,w237,w5,w0,w14,w70,w233],[w237,w5,w0,w14,w53,w313,w233],[w234,w400,w5,w0,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 390 [4259890162458343912,12819544276163500830,2198517244996268513,9419422321261386027,9379628803409085113,9419325999468937886,13270850447526823979,3108150163403415073,3324151463439108898,2025523749365087787,3106107275041712923,16083264988351515518,13482452697999078259,18125664186163469243,12890634448301973499,6286454093514519736,14173888732623089227,4475186669474210995,7947459144301895243,12733000754458734107,8715368335426138596,3842477255829124063,10032986288377705651,6043756806017907515,17830841140824110269,12936376575841238317,10055208924594010360,12940880192826761132,14527680990429130931,12443696234140318400,14752862092482788538,4466652517970398396,10073298086690270453,13442025309095583691,13203978756663062760,13308386164633428875,16409068323595440276,12746125547176507568,4356070812277404856,3509629518900579086,17838541567661256179,3844231159546083133,17815675474577669619,17632123929423283167,6102768779732391997,17357811088861856735,12746250439253804861,6162014216543058883,9502446775720440563,707766]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w400,w5,w0,w14,w53,w70,w233,w467],[w468,w400,w5,w0,w14,w53,w70,w233],[w400,w5,w288,w0,w14,w53,w70,w233],[w5,w288,w0,w14,w53,w70,w233],[w315,w400,w5,w0,w14,w70,w233],[w348,w5,w0,w14,w53,w70,w233],[w322,w5,w0,w14,w53,w70,w233],[w5,w374,w0,w14,w53,w70,w233],[w558,w5,w0,w14,w53,w70,w233],[w373,w5,w375,w14,w53,w70,w233],[w5,w375,w14,w53,w70,w233],[w5,w243,w14,w70,w233],[w315,w5,w0,w14,w313,w70,w233],[w5,w0,w14,w53,w313,w70,w238,w233],[w5,w0,w14,w53,w70,w238,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 463 [12451187417631065055,4304447551336731359,16090086301339382751,17526655949311260803,14671804901900445501,922002126661160508,11255493459396410554,4452876530880356043,8285060885187054397,10970193334954052366,5785765611232442159,13068517803268737797,10643046486424358456,13311754054583008316,4087756293384413384,13816956454990559683,12736095855706683848,4365082816971129023,14570166020591372604,13812734399058985786,13812750835680532447,14752862070838966976,12738779252019477451,4466382095939322035,14101809247427478440,68094698832591808,13010825505278815597,14100964811642542264,4254864753517278112,13598822151114132539,15191434182971021496,13957155371460901046,1953360591180644275,13065423203606641561,12745679186856886721,1954159480870252987,13816956460005976350,14500568886645313168,12747839626213539475,10570714817031478203,9502396527343956448,82154663712730617,3797426819900291358,5421009831156113451,13241492766972394254,18210512367849774643,13020668152310384445,338808893289999263,16373769178391116981,18144567353756300210,14953040383163227904,14054480705069382603,14948537590330817483,14492227363169680331,13550265018499415187,16121824790567500812,3725334155193531523,867414972]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w318,w5,w0,w14,w53,w313,w70,w233],[w318,w5,w0,w14,w53,w70,w233],[w316,w5,w14,w53,w313,w70,w233],[w316,w5,w14,w53,w70,w233],[w5,w0,w53,w313,w70,w242,w233],[w5,w0,w53,w70,w242,w233],[w5,w559,w0,w14,w53,w70,w233],[w560,w5,w0,w14,w53,w70,w233],[w348,w5,w0,w3,w53,w109,w233],[w561,w5,w0,w3,w14,w53,w233],[w5,w562,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 386 [1083183866022411196,17302249861335227896,9293380207001048031,13046660474300107659,4265105881868509384,13310405790705709883,2159493113162807484,10052301355611316208,13813600762455176187,12723759560817161188,16126188616628583932,12890634405473792659,3336036252754267039,5421291153526443003,4344632641215806539,18089656004984392523,7947479070320299003,10655508188498224313,13483315168016202929,13500590683632683822,15581888131060452110,2184457912466584549,6017898917133006283,10655315773810269982,14689895153488444917,13070536141525900213,4268196788531334747,14107872435200916475,14099093732501228691,807001725602669370,4254507106544847867,16112906452959742270,16396375618234136467,12912024379792728240,13813582092593774512,13387443232598704048,9889334758221066723,1926045342159121035,1202708553095790065,6578717110263950859,4227566870232525692,3698980777975874723,3698895883740918630,8970162597681453858,6536916120608935019,16390657621997365941,35861024]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w5,w563,w3,w14,w53,w233],[w5,w3,w14,w53,w233,w254],[w564,w5,w0,w3,w14,w53,w233],[w565,w5,w3,w14,w53,w233],[w348,w5,w0,w3,w279,w53,w233,w262],[w322,w348,w5,w0,w3,w14,w53,w233],[w348,w5,w0,w3,w14,w230,w233],[w349,w348,w5,w0,w3,w14,w233],[w236,w322,w5,w0,w3,w53,w233,w262],[w322,w5,w0,w3,w14,w230,w233],[w349,w322,w5,w0,w3,w14,w233],[w322,w5,w0,w3,w14,w53,w566,w233],[w276,w5,w0,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 353 [16293515362000641627,5502075131745789361,16293515349648860507,16092888604001181233,4463885396946604497,7819342631726361378,5529904939253543400,14293111362540022571,14897546677173334244,7253691735601404599,6623499107847005526,14246228901434340286,5900326106604392934,6137032051584740126,12741828809225265707,12667207685322128888,16961315619486645755,2292858982448708411,4255444279566770177,8867131028337167163,217029718472067976,4268122987518036747,1228952672350892139,10168551486765006944,1924832799062122721,3102537675174693622,17365913920304231979,16573363523674036541,13627313773327135664,4465433048599169809,16577947799819872489,7727720322600808624,1035834515935411003,3508651041712323387,2146186008718466842,3504890391498383198,3665803236465041884,105422348228815]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w5,w375,w3,w14,w53,w285],[w331,w5,w375,w3,w14,w53],[w567,w5,w0,w3,w14,w53,w233],[w568,w5,w0,w14,w53,w308,w233],[w5,w0,w14,w53,w308,w309,w233],[w310,w5,w0,w14,w53,w308,w233],[w569,w5,w0,w14,w53,w308,w233],[w5,w0,w14,w308,w233,w285],[w464,w5,w0,w3,w14,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 397 [2169393598946811515,16696643614883164649,13371716956407110498,2204431099103919003,13239424534114428539,16266925828304516983,8626499365361098385,16797893861135842171,12758218680923558327,6398128284730115509,5416320323814140686,16362900385101329227,1021063228579714736,11808175568412776843,134944761273956529,4290562483752056507,13308438023911467787,4412836114787251160,10033194365147537291,10033243214397147949,16107397360593505085,11808204657166709411,17303425671712095731,13984203655586259485,17628179145806212013,12842923808460935048,12907843237492529336,2454989062784072200,17922272426959452987,15437766281386482237,17920624121497116555,4462221498170178109,2440679604077335007,12865530308660429780,10034615854112384691,4427866233072618301,18286636772978274109,15123213660611034482,2171816544148536819,13194988041526293051,8279373076486040434,3305689867043123895,16878202136797520818,7744892518745104560,12877513865116203835,2171263246529162082,17465770923418594155,16144883642144003901,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w570,w5,w3,w14,w53,w233],[w5,w0,w3,w14,w571,w53,w233],[w554,w572,w5,w3,w14,w53,w233],[w572,w5,w3,w14,w53,w233],[w5,w0,w3,w14,w573,w53,w233],[w5,w0,w3,w312,w53,w233],[w5,w0,w299,w574,w14,w53,w233],[w575,w5,w0,w299,w14,w53,w233],[w576,w5,w0,w14,w53,w233],[w577,w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 403 [6569395450764702180,13339182236448973838,13143677770546001511,5382053047720896439,14246228931270231467,13244725614824109396,11878733142312286,13172958226815436386,13143677770546393373,18115249338924099511,12951890714039110475,17127724574028509925,17129360264330627985,7384664300678040465,8897818169762429307,12338373332867709798,5502075325027259731,16968696415422364501,20885915099644133,13957149689982617316,16076754579198177713,13448838224067561891,6713789716760051185,11808189796974777312,4290588195093135643,4322113325328202510,17447471638484323086,7400463583229780509,12877959243966135099,17519529813603825586,12012993567561337405,12746234452342388283,4290588156437443519,5551649075333204766,7713518124928797517,16936715817805625011,3317778995598794124,1038936568322805227,5552387816124410635,858793261839117291,6605430089797298955,827795828165528652,13483305320122561445,363417527028606395]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w5,w0,w3,w14,w578,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 638) (nx := stop_x_6) (decHints stop_P 43 [13095259652341018852,13066292396180161968,6191179463596617915,28721664553080132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24))))) ++ ((((stop_d_7_25 ++ (stop_d_7_26 ++ stop_d_7_27)) ++ (stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30))) ++ ((stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33)) ++ ((stop_d_7_34 ++ stop_d_7_35) ++ (stop_d_7_36 ++ stop_d_7_37)))) ++ (((stop_d_7_38 ++ (stop_d_7_39 ++ stop_d_7_40)) ++ (stop_d_7_41 ++ (stop_d_7_42 ++ stop_d_7_43))) ++ ((stop_d_7_44 ++ (stop_d_7_45 ++ stop_d_7_46)) ++ ((stop_d_7_47 ++ stop_d_7_48) ++ (stop_d_7_49 ++ stop_d_7_50))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_25 (LevelN_append stop_l_7_26 stop_l_7_27)) (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30))) (LevelN_append (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33)) (LevelN_append (LevelN_append stop_l_7_34 stop_l_7_35) (LevelN_append stop_l_7_36 stop_l_7_37)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_38 (LevelN_append stop_l_7_39 stop_l_7_40)) (LevelN_append stop_l_7_41 (LevelN_append stop_l_7_42 stop_l_7_43))) (LevelN_append (LevelN_append stop_l_7_44 (LevelN_append stop_l_7_45 stop_l_7_46)) (LevelN_append (LevelN_append stop_l_7_47 stop_l_7_48) (LevelN_append stop_l_7_49 stop_l_7_50))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 660 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w223,w5,w0,w3,w222,w53,w233],[w5,w0,w3,w14,w222,w53,w188,w233],[w0,w3,w14,w222,w53,w188,w233],[w180,w5,w0,w3,w14,w222,w53,w233],[w180,w0,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 464 [877063501615730347,8939270379552312820,11181949757163586560,868143646710166683,2252930446901907115,15042639442307976768,11169700699021472240,17992653532698505919,877089888127860523,16072240919258008796,1004520630106457648,17299165229815611491,3388992816453463105,4612229940362985907,11741130863878922480,15130064753294843788,13668512850328598827,16963668580425767769,1058562567997614955,12895224861945409540,13451023954120542495,13803438345804254730,12805164991020318896,13804008650576933310,3317941027789913082,13524804125780037637,17199494276851746545,13045895732003885059,1011819944237597166,5767472877699879083,8043616953852145824,16509638783894419661,16937153760004670737,12369981028872925380,12978323333362761952,4746864651117325121,11218560080405594192,341062705172905583,13168163231458655152,18014574998009941518,15804350752812108551,1010225442651918532,13066091784904420267,10498096469170568881,842675723579422559,128457162087996222,17200337962694217392,16186465470426136577,16147642853889253280,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w338,w5,w0,w3,w14,w222,w53,w233],[w5,w0,w3,w14,w222,w53,w233,w326],[w0,w3,w14,w222,w53,w233,w326],[w428,w5,w0,w3,w14,w222,w53,w233],[w428,w0,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 397 [14015161637245567300,4913194417789386992,5243320608100104884,4945780602521259841,18284468754823500865,5827507632069916233,15857107180464338167,1140250798035366843,4542933431666390092,14826379003250301433,13898392060736097736,10092025893471123653,15460127129279639777,12816290007104556568,14826373650038634691,5215695162352667664,1273140670043872276,17477356726381492799,13141973318794352233,16232187262051068778,15785639503539017946,1008188153846940385,16239019343227670422,869489469166063090,12325818602920997345,3053186325282577425,2426052250854040033,13380445242051875809,12370052016120057273,4631120830614146625,3336920273592074561,1446012118567436609,10189629982434753294,2250658467766464737,797571528364353535,2140377925449022303,1924176221114260244,17155694310911486740,6638008960618926477,16239120434442010399,14726704766879075905,129151930901]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w227,w5,w0,w3,w14,w222,w53,w233],[w5,w328,w3,w14,w222,w53,w233],[w5,w328,w3,w14,w53,w233],[w163,w5,w3,w14,w222,w53,w233],[w249,w5,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 484 [18282574797370929377,3210128704799509641,12370027782955255679,6127915545685403158,13898461705987494976,13785763775365010680,1006427418814380231,14829034111967461365,1070966097294443453,10091191937288576324,18155853301009136287,14902060327075954098,11229459562170863048,12391867348879351596,10096540121247907439,13672101206134877403,13050265465213663741,11518809396634917725,2592312802033834780,18286530670663331052,12844245203359308579,18262341869661920961,17418148461032741745,2121441281521589209,2015922269627533595,17494146419681856249,13623207715130121004,17993782937647499705,13546017999369068496,5727306908785442671,13095827486115546554,5546101273204594105,7792351922604765019,4570057349625167771,11176698404660800658,5816319449400588729,3121933202810536062,698177745240937909,17428999737202691925,38265072488341744,12952614984351801579,139244215473278654,103302162391560432,2111987143360252446,15789073078890770811,15823711741390061531,18283965842304326636,16070810081689312140,16103906756074896273,1971931343114206609,17011768561760997019,12907071313873443820,6878118610216268521,17049419765308912056,6862619511334289759,1951731404881270257,2216247517184979295,17992759042376668657,9158559670856260384,3961425571897997758,3084766703536239279,15276068673208982479,1103351060995445170]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w5,w0,w14,w222,w53,w70,w233],[w43,w5,w0,w3,w222,w53,w233],[w5,w0,w3,w222,w53,w233,w262],[w5,w0,w3,w14,w222,w53,w330,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 402 [13838465558252362523,17574521302964838144,6896126481986256850,17724227549985112269,13491689995806818735,2025245787726995516,869740093406911419,887222320932850688,364240310228485616,10361926580897208835,8028493931141089008,16149434238142308549,14317470122232832068,54046009404026880,12610095085245386590,868099183311785479,66059486597644511,13380421402673056574,16112502448038457537,886931503650308992,11229709949135199003,3377752821214220,14928872567300971532,199779929968652047,13950914767503433200,16911228552031760576,17336035291810045696,2158591043205796322,13889628995419640299,12797993245989411248,9286311408747542969,8650845035182518039,16076084572702867679,13891836289727707008,5472089873434037234,17081045904803283039,3171870443934839052,270742833192878559,2157525883336049119,2079166880060419180,17708307795046181953,13555266164032052253,1949684581862326273,17925980371416771355,1966832731165536451,2158872410920303435,13389126493095173084,14198724736320236302,12895228510320987824,13970061453870358572,15122894227872019150,20816]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w5,w0,w3,w14,w53,w330,w233],[w265,w5,w0,w3,w14,w222,w53,w233],[w265,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w245,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 356 [16150455683612622411,137000022302299125,16083958457675303710,13025338340810699217,3954278121837359588,3882153916825133948,2530463536761659136,12369992556295184611,12740043128167927376,13452255724888067166,1958254351432917002,364240847650941723,11464962938219327493,21316554508204542,16963911266461724603,17428951427690923269,17356926084087668732,16095053580622314781,4182349452620924625,6572094098923271603,3506905259868633027,6981427191823219696,17428964003879264483,17689956752422920210,16162044681263947641,16171019210115376308,12636539694786555954,6706200557328920584,12375235647851576669,1783882672932303124,11230676705717525087,13317671567324984847,17825519003774267161,17631326875761631072,17348779511205019564,18216836140051152179,13667091147224034099,17494707454888105131,6994877290200910877,18357199619851289936,13955843741966875933,546]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w5,w0,w3,w14,w245,w53,w233],[w5,w0,w3,w14,w222,w53,w233,w336],[w5,w0,w3,w14,w53,w233,w336],[w268,w5,w0,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 351 [1086444203534439399,2468723745620106198,11466950836451527595,5486723942811381286,17430984633849161138,3742820934037153748,15143285800423924029,16342212795113092083,1450910238969244338,2533906098279985661,3175474089083939363,3526753988554309857,10189629982434753297,13671165753437303009,18285655465615203097,17427817924114832454,11813470876979027229,16074121902886431755,360571724743711441,2178368247241498389,12565904077178843617,2159013567272117883,1246481999974418173,6981618133214748987,7185066656828652590,11810147852381905375,16581723821340767910,18280474528178705424,1004528914471689161,12341008307909083402,6727566473855918321,16229267298133413649,10189313321743751361,12757024243337533654,1797113131949493747,16073729816348631263,15123083279255803585,207692329566408885]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w268,w5,w0,w3,w14,w53,w233],[w236,w5,w0,w3,w14,w222,w53,w233],[w236,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w222,w53,w233,w285],[w331,w5,w0,w3,w14,w222,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 448 [8024154799172400710,8963771072168479840,7233179808531637174,16407992943966070443,16644163918038244881,1256363036308826041,6981618133214748987,12745501823174041886,4476012548858688205,1693120552609045516,14826155702699249761,1231726530404292808,8270604722507951117,15914644472011063053,15186927146684394540,7862707485429383873,2513535338692095020,2471390723008999954,9803758578864086875,3617131781836751074,10150142537754534562,2938123273026847425,14033566254929536830,16130863590648306706,16297421772191217792,16177475282611057079,13524463978782474514,12684031195960015639,11194186934682500017,16963911266462183653,16937001147526284549,16073570399557812720,17657119537724655809,16275769783373946397,5963668826202693462,14213365943249723871,6173905074417180152,16937121334653423259,12322075208467525829,16092297200978318251,13740959311319842273,8915721067892502542,34817924182094799,17002494040232106757,1062480139347998384,2158843665033724719,2765952363207385244,80]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w223,w5,w0,w3,w14,w53,w352,w233],[w5,w0,w3,w14,w53,w352,w233],[w494,w5,w0,w3,w14,w53,w233],[w496,w5,w0,w3,w14,w53,w233],[w223,w5,w0,w3,w14,w53,w233,w481]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 344 [318434734118319104,4743448511427904542,771245963150799899,12704659071592082190,16167608063348136381,1144440975365263552,4614695017250097840,13021115209288616784,770120338166278980,2191877812223257354,3869520298361501408,4468891283135286092,16623767050061557251,314700778762358274,16433075621022806830,5094833717282358464,1026891341218479118,6773946326091697734,16077370724329107940,5323288206576497137,2158829803838131278,8939154469573608495,4945203305607183684,18007377314887183938,16081530472084940646,2932301712802378144,5048049070033256734,2108827105084167291,4743438440589050036,1246002740560253198,13384048150399595691,1210854623546309053,12802341857440816396,1146114074]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w5,w0,w3,w14,w53,w233,w481],[w579,w5,w0,w3,w14,w53,w233],[w223,w5,w0,w3,w14,w271,w53,w233],[w5,w0,w3,w14,w271,w53,w233],[w223,w5,w0,w3,w14,w53,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 407 [4904160764001281124,12998591682558604305,1038002637274564202,5505006558770522216,3341921271577555425,12759742813204629051,12325906560393285136,14331640001708877334,1027863585808993348,5184170061757236348,13395399631807228446,12948888935297715815,6980873065552995248,15284445089497146462,16433885854584561985,12326715779398620177,11230585769256897204,17994398251739749149,16122638154646658845,16077272123891043569,17428698196647546589,8578865074050089438,12976028594930009972,4743454426079176234,6567909765947737117,3454787742167999682,15077531484207310668,8944888690216408029,4400067356045294882,16296853535376711903,1716191051427818161,2531913724437930699,13012072777289698890,810894910894140238,1059730479766061524,15280155001713725188,13381773232785333569,12737600375442386427,770303698613743630,85297984]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w223,w0,w3,w14,w53,w188,w233],[w180,w223,w0,w3,w14,w53,w233],[w223,w5,w0,w3,w14,w53,w233,w326],[w223,w0,w3,w14,w53,w233,w326],[w428,w223,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 329 [16955699329844386964,1011636502425301227,16207078380609028564,13482681201675534422,3316124877915873051,13033451317631471813,2184773884978070794,16474355499492048977,4659819067904642482,5286734772960932064,1009943212628790964,13249848608865066570,16148852929917071809,5166861208057409207,5062244018906444829,2108199283289289026,16437366594096722244,13671166711255864338,13910511825215941369,12785769876738219472,4702055175551036186,2108199266291930141,1790428452199940388,1008193759085714302,16110235675936350099,13910521046734084400,6780453871288369424,4487011660005577131,4667096243169962923,4991302502343511054,10195607008606830894,15709364028095781601,12695071074658422258,2273]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w223,w227,w5,w0,w3,w14,w53,w233],[w163,w223,w5,w3,w14,w53,w233],[w249,w223,w5,w3,w14,w53,w233],[w223,w5,w0,w14,w53,w70,w233],[w223,w5,w0,w3,w53,w109,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 437 [4269927547645346068,1446295674053019844,207125025727913435,12881080744748634316,1217129964546053386,207000716047369245,17306768231346343421,13068128697857281757,698867725353966418,14893650319808585557,16185953617931595443,2159389688562944930,1084808883932946351,16199498376546053647,16077289844457361491,8291935449562087954,4696688977688484827,11235596980725865435,1971931343111314395,1004655519424331419,2374468757966789908,16135867470665806623,3015471245962105073,16135531242742317441,2376134507578904896,206914460969448223,15110705809172999666,13749148530337848857,18358100205369160121,12772453811291362317,12804313850592489913,17417410833162541849,10498137885610311981,80793330893208604,10039989428419748000,16072092576158449071,2025523735459397105,13838455477694634779,207142461773266432,58268479667435704,13957188529922375872,3408834709273521,54056392889991180,16911549924129115660,17712878454860124592,720795434132208141,152851950655758815,12880496084227238414,1989354201149283824,13891554952189053979,207037068883226112,3313245110003576311,1005112009464417281,17992358662020919370,56776662487616013,1004513874688344256,17294080643501591674,81830189]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w223,w5,w0,w3,w14,w53,w233,w285],[w331,w223,w5,w0,w3,w14,w53,w233],[w501,w5,w3,w14,w53,w233],[w5,w0,w355,w14,w53,w233],[w5,w0,w3,w14,w53,w233,w504]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 356 [16999799395189488384,6063642387803545451,13480082177218851668,1233432277430481329,13524784677874044500,16544916327430807313,14198983119747439024,770643994122129072,2113387793770209451,1359837845754434315,16130575455057364316,12322036650102279442,16963787846764408325,12249844149606378475,3670693091311560290,17418711354600133088,1062480115123847469,6569414871903977246,5524260889910490548,17707611534581802186,2163633180533599094,11664325431288087018,2162267661943925822,17652437033541124586,16087056050064258061,10658364465171108130,194256077530914603,12908125393746962974,16869923359820738736,11664388196864895809,2757441315783722014,3127255856226984630,3124199296625247848,5488611379938379852,16608259145853739488,16189119055645075392,4003465904]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w358,w5,w0,w3,w14,w53,w233],[w201,w5,w0,w3,w14,w188,w233],[w227,w201,w5,w0,w3,w14,w53,w233],[w249,w201,w5,w3,w14,w53,w233],[w180,w5,w0,w3,w14,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 354 [14177936024493253188,8945876052520094756,12334808182526189746,15301839502493567210,3130639613491289603,16079871726336213687,16288150129714669346,16090979245024616096,16104493695621834416,16167432188037298210,16153165801860632225,10858424079828071601,7724635562509476575,10042472675326757739,10667816052807381171,12745023775541439484,5346793978455309497,17600105687005034046,10444890152653265677,4662391526339463124,13597740239722439691,17968126811918800306,3114583476810492790,1006998456221276446,4340360164094959387,10572685639927044907,10964948075161395897,11320657455033278249,11106685448698835167,10570477954510957326,1957826873489304350,3332921667836521246,11817696114703549515,1028707772119940110,2191878907798766912,15145027086456128848,216707908782870603,506791171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w338,w5,w0,w3,w14,w53,w188,w233],[w5,w0,w3,w14,w53,w188,w233,w326],[w428,w5,w0,w3,w14,w53,w188,w233],[w227,w5,w0,w3,w14,w53,w188,w233],[w249,w5,w3,w14,w53,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 409 [5630308312067256804,18384502096650809567,12732982615502750509,11742215797009058880,1382025316746179044,7473931049472068420,1004921603622827643,12951139626248997819,803437630063197976,810845971937004555,13312838492975313934,3139203238078165728,14103237397562901177,14317144085507195069,12690326543066329277,3509328445366869248,13413514876097000076,3111498212958233504,3665655995810313364,5058351120829882437,16483725401541096459,8299554330844545201,16071952235272805899,4317560008060485296,12855002081013395851,17981795014036721840,13965780697213535021,7683891432758233608,13884795883935183411,4674934373652942280,14821592059461284875,16098036035356397050,15914785246582537648,2096637896109558843,3040738339522251844,2736432850834501113,3797462000051393753,15217088872472861593,1967261760600728759,3471696981930734159,15145030200043895067,3665660764165632745,2735014400630321593,6866648358903680587,5551615791080916146,17634321225336197727,12807730326794881846,3312519897924104624,4818652914299222482,2523305364256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w202,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w188,w233,w262],[w373,w5,w0,w3,w14,w53,w188,w233],[w5,w0,w3,w14,w53,w482,w188,w233],[w5,w0,w3,w14,w53,w482,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 419 [5500502266115394224,14261508415134848197,16511791823059944199,1953237649344636256,5623640238559325035,7717845309858717067,16076649226079065824,16963911268329373234,17334916535704206304,13313778771683303525,12810970294420573707,1059112459165547451,13742380979397070341,12329762818117078710,11530623177052785328,16072030289539408032,14123346939176366402,3310907355817396424,7776568027254749476,3684847353853943819,2165878141211378001,13086188403672423941,368436648359997897,48144035143289870,5425472309732368395,13423612985370569579,12877111724830657584,3696095491016667364,3739871029651961015,5787218077593962163,3904816466691248949,12745023386407865134,3678131082728224959,3665686702000849419,8599471117912706596,2648763255638683875,13059916386744005211,17472883199757211326,12849672702889491213,12333181105757937450,3685134318072375986,11826]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w5,w0,w3,w14,w53,w233,w580],[w508,w5,w0,w3,w14,w53,w188,w233],[w508,w5,w0,w3,w14,w53,w233],[w581,w5,w0,w3,w14,w53,w233],[w180,w5,w0,w3,w247,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 369 [2189280750680322534,7197629966579873267,14076903073930184326,14086191899989974612,4126105634657275447,3835572524535637278,5416470579217970782,2525292585175490155,16360263991203416883,4012957181598707888,12913709852371143523,7233875063378096982,13135985016232503914,13077445504804570805,11979825313784160618,1543392423690789091,3665699614560924958,7053592931608192698,12928522532384434190,3847963503309295155,3508835599952209235,17704552573526881115,4017460917251056685,4499709807307215787,16623316318915206763,3595348201385958993,3594468647901012542,4949707001492987934,4948064037496974094,4818585842716970563,16164233161944542796,4490623955174163522,5464042764854369840,229717025937883621,50528741]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w5,w0,w3,w14,w247,w53,w233],[w5,w0,w3,w247,w53,w233],[w180,w5,w0,w3,w387,w53,w233],[w582,w5,w0,w3,w14,w53,w233],[w180,w5,w0,w3,w14,w53,w233,w514]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 350 [7732315638756323764,770292421290684640,16090872045291744010,5408267562829397826,6581097046807153584,13525630967020803269,7714297689110031857,4469074712803656960,16108817319147072363,16189035840466190674,12978813436729383602,3815792723005640516,3311330097507872992,13495974627692473157,17694444306319683669,390664541749567320,3475642789317509603,3491747618083435779,5425065804196536368,13764127189617033412,9596591243322983427,5107097674273043172,16480887782636404960,137001211673259505,6576465214110491806,8939160051370316511,12330375649093241524,13683187892044907691,3595348201380401638,16437630537187844670,16092565109209543776,12973531610150619970,11836337528547619872,13021226696432628900,3310345728570864818,19204320059740357]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w5,w0,w3,w14,w53,w233,w514],[w583,w5,w0,w3,w14,w53,w233],[w180,w5,w0,w3,w14,w53,w371,w233],[w5,w0,w3,w14,w53,w371,w233],[w180,w204,w5,w0,w3,w14,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 409 [5854983441488307300,5073945189739967540,16385615341870821994,12747023319089815137,6250632672565415013,4280309048130265963,4280608457566354539,13070964901572586998,11976024918067992170,12991834646079841843,5383063855372205125,4948236762248044372,5901607652582253635,16365613231691260702,16437630550072747699,16092565109209347184,811571878628183106,4991875913114914374,12877114257134887710,12875900048682905828,4497745050447245540,5147865123842052176,4922230657654846583,4909667287353213765,3987785099485324354,2716317246021117726,13897870003348333279,12818206984737463844,2172918908417375270,3076612982783066335,11687866751397356255,16115182268609409587,13897902372770720034,5377830178904870470,7786147925939212266,13164272447842549988,10934985273479539602,7713376563440673503,503759071]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w180,w5,w0,w3,w14,w53,w233,w326],[w180,w227,w5,w0,w3,w14,w53,w233],[w249,w180,w5,w3,w14,w53,w233],[w180,w5,w0,w3,w14,w53,w233,w262],[w180,w373,w5,w0,w3,w14,w53,w233],[w391,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 465 [4272861474192646372,1244177868716695364,5414134941502292148,801155021394730763,10572532226093868043,12733571983242824491,7124426072199180470,16445521199828568837,1005564157627510960,5971760109125350572,802877187162051652,3310907355817893780,18068687357916084598,454747211438992397,17630481968659735354,14609927928171062356,18071478980786785786,3311751815193668621,11268815058531751862,13338418381738342813,1049590197281573777,1005624677223971915,4818776401966288165,2158549488950914557,5413601326453955359,5440544386196513503,16079273389744074232,4547313070304252496,13371666693074290167,13391812130241654260,1967418946494525616,5827461153782097081,3310621478458444690,13042507308854458838,408433792039500217,6206060044379837151,3310345035255727426,6847793515911125990,17739102836438142473,10502600745843482811,7776426889705601323,723390737402749163,6076500850308560138,6823173035964825634,13452254641907936012,7273439701419565146,10480684659882310548,51438172079551199,16207306185672531978,18139287362552782928,6565686066426992173,16153104730265705259,3310908487825148577,1006205647041026871,17575893510187441997,2163542975173056301,8897824436389994410,2105037417211]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w5,w0,w278,w14,w53,w233],[w5,w0,w3,w393,w53,w233],[w5,w0,w3,w14,w53,w233,w524],[w5,w394,w0,w3,w14,w53,w233],[w204,w338,w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 332 [8587787524419793593,4513134987577770207,13373208130280256223,12020352796829166482,13435046477241985946,8277519128247016962,2162267437304688827,2201431156676334058,17343570466073125344,3360213274744973101,11083604061330198751,1005404556449772255,16149530928845884301,16149410608888290977,3910822319859572385,11664370737853363782,12791031660051916350,17896008355720944482,11797920158573086509,7476228803358025262,770362562633132603,3130885888800911008,15551175241508312875,6565721256198020611,3311748971949214754,12324030982404948520,16153130621192549088,9430299223974686369,11592840632512667683,7146636512839589918,16103477431225529355,8277542507700794738,18433428717107720376,7360091052235806509,1005597134871535170,4920233169699386557,4662363886771780096,13533562337818315534,224]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w204,w227,w5,w0,w3,w14,w53,w233],[w249,w204,w5,w3,w14,w53,w233],[w428,w338,w0,w3,w14,w53,w233],[w362,w338,w5,w3,w14,w53,w233],[w362,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 355 [3619322030584805930,17847965941384317963,13362989180535924525,3310656662153703600,6967706550488730599,14486684867215000287,13316518173503185599,6354002434604145926,12973534279254057139,13970374697384414016,6599606200790528701,4119560656263785977,10647270654302104377,4327557621438441721,13795333918223444796,2502192361444675218,16080551255359748249,16801555936658912130,12817721593212317169,12817448134075912082,10572642892922403218,16441485978037390921,1432821679585223706,1288608090135673630,5166161263835079198,8609606742582998907,16086369558960725883,9812765126477892272,5369099837978018527,16439344865554390798,18095387096617444395,12745182307665227999,2355901771921891514,8482348984270812254,14390609625604274011,5099388754509219252,13012273910389621375,12745078878960988743,12869793358815964666,2861952478578550711,2602930]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w338,w5,w0,w3,w14,w279,w53,w233],[w338,w5,w0,w3,w279,w53,w233],[w5,w0,w3,w14,w279,w53,w233],[w5,w0,w3,w279,w53,w233],[w526,w338,w5,w0,w3,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 387 [9430383984966385988,12775534902075772232,16461823208325308234,16102193203006358566,15257020008519311506,10035371377717728188,16071972855500411615,5639036746544837522,1029497886030975479,1029841985303798989,2613938120449954527,16113441741581087460,15912023231509460882,16324366869793209554,2934819596230588593,4926178041119839326,12334309058340466476,1512452061060051268,2240395479121731905,1497265545926088565,5906233112612917751,3228285698470129143,14036825894066835917,6762486879416538583,3223751480260623821,3428047649626821343,3660015972835307282,12802346338070078175,14791262942079815210,229108249795710164,14781968661611032052,8439593004685032663,2265999606377739551,11736168204737896309,6498116803089198292,2928148423594386143,11736268676077968047,15068606630739039274,5639037295606705435,5369099396324826011,4629912506667496460,2874548786355506757,15267901626201829860,1005108258957757938,98733053]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w338,w5,w0,w3,w14,w53,w398,w233],[w5,w0,w3,w14,w53,w398,w233],[w402,w338,w5,w0,w3,w14,w53,w233],[w227,w338,w5,w0,w3,w14,w53],[w338,w5,w0,w3,w14,w53,w233,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 373 [17633894880995144164,16138699791863647757,11579892903955416466,13308391178742559780,2479094016520189799,10055370484015489247,16874416829477478203,4477783855518839179,5094815021296546996,3767881501760570693,5418363745512721226,16382746082892166371,16514597439210464448,12933227862565805617,16405264540157831974,16366941148853648048,12818427662118920994,4254544814826485367,4254506484345319179,16437615551741500431,12632508209815532209,11817520640754177039,8377273956077289658,3111407623650544398,5171298000776792843,18323193662568129090,15192625035918329600,15326558295537341149,12814344986095751410,12987052798610120264,810951680041358403,7234024746613096628,810845931258463156,1004973948926042596,12732210679732184686,7185049068869150243,7359275495309488863,18265563314]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w338,w5,w0,w3,w14,w53,w326],[w338,w0,w3,w14,w53,w233,w326],[w163,w338,w5,w3,w14,w53,w233],[w249,w338,w5,w3,w14,w53,w233],[w338,w5,w0,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 439 [11181871508128397540,3333001135782539999,7473296317041305522,1361981743430033631,12889159256945802205,16203734904847856572,16946466896536122983,2468173122208403633,4675370978560328228,8907679927028146754,809305558412049958,2171264153415716411,12746346246829122022,14041955554650211767,8875314450668042161,8933870605866662908,3183472879939819441,16085857209027846011,18139951706791607264,16102952453919409980,3310540412844637074,17843459032487493818,18125790092616281867,12734131015422538993,17369248029461917175,11294480282074348400,13694866722747892447,12780140393286580151,13238181260618903024,8680837299991376503,8341475232778319992,3305887471170019954,16125470458881653774,16072821570554176418,16203734916306710434,16071968128675068381,3325823521232900658,16000712993656409585,16288356628820378335,16281042665208995601,10511596017612091618,12956789898491256828,904071434379734512,18271912418469843679,14568575031422175789,12915658387372421132,3312602733879429944,3313456214845922476,795837462761950156,14464769852416195836,17922576853436510393,12745394421890800685,863578405697433084,1084787765858595039,13889031641013346204,14041954322450788543,12819989718473158839,13551261982894633148,13817851849026171056,54503980208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w338,w5,w0,w3,w14,w53,w109,w233],[w43,w338,w5,w0,w3,w14,w53,w233],[w338,w5,w0,w3,w14,w53,w233,w262],[w338,w5,w0,w3,w14,w53,w233,w285],[w315,w338,w5,w0,w3,w14,w53,w233],[w428,w5,w0,w3,w14,w53,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 440 [9430272205214578961,14847801589255379869,16802352702290897676,16422989545805184300,4842375510833672144,12760903033399868739,2212076645940938936,11248233797513850353,6849401618181767903,11285173827723117279,12757325363724476219,10041419847891292896,8881301535059479461,4255107764779906571,795761842414739211,1325783560836878139,16072389442947251345,3310929380226152176,3835020329186176249,831911461504395787,13169333499002456849,12836984143439663584,12325265522378023145,2316269380321324818,1019535554572776974,17467124182426711140,4254515927772725005,6981250266439575099,16096065608078024882,13124160781394781394,3000205570296920871,6714293160177278978,2861698115858473190,16106693499439411810,12952003841586062274,7355047878741701219,7867210644492520993,15194879503557224628,1097583690742216295,12876396213722767724,17375005163457831458,16582996247437290029,3310343303869107744,13178696214184147964,16604280886787485251,12732718148075022266,103774483800291]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w227,w5,w0,w3,w14,w53,w233,w326],[w227,w0,w3,w14,w53,w233,w326],[w163,w5,w3,w14,w53,w233,w326],[w249,w5,w3,w14,w53,w233,w326],[w5,w0,w14,w53,w70,w233,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 379 [2572183378927445538,12818949060384465185,7080261275633979875,4262159016293181366,7033828728604365046,2422409813387774742,16590740389659920030,2453963766387908115,2189279512689511974,1038615958528090594,16697213072402003579,12948613869716858288,16103497926228295615,1706916066739338162,13534125072766941982,13814711023119167411,13237141963029328839,13143671819895437247,7384522060425725879,12933113508596972411,13035682171811509815,16221468107682106501,16323340498605564083,9371492794028989970,4327541187981586958,2918928621930251192,12830335430617369016,12952265564007336320,16134981634402013107,13613587765491648514,849823466723139516,12952265349593434939,13816956467858617279,4322114217617206768,14103368832864946958,2214678150363452339,809253799615740683,12746225858839776315,11795837410358715312,3310340011977650955,809297401446599454,12142865593099]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w334,w5,w0,w14,w53,w233,w326],[w334,w5,w0,w14,w53,w233],[w5,w0,w3,w14,w53,w109,w233,w326],[w335,w5,w0,w3,w14,w53,w233],[w584,w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 392 [801142784053878331,2190937701222692411,4498448275302560737,9691999815909102303,16578566147148748518,4275025342125465778,4258072529214890719,6786347648431743711,1708667130190476211,3310340752763544031,7389050125489987379,16098036034196591327,1004556485817513568,1649125702864074342,16073641077962596619,17925606662050092802,16252679717887535917,17994584833585276848,12614006071538855693,869417863966134075,16243971422019252417,12329362278163615920,7078033665290329873,16226804122176720934,14293153817062939312,16072810239362813028,1374470971166824288,13143679307964918554,16259104146828940215,1612582675060740272,7473642748112254587,1591478098748561019,4255389238417111838,3310393554600681695,4193244951768850814,3801966303961473803,8948149654147314523,7179269604822563507,16509751461731345219,2191858176545730099,820981576517759461,2176703060857003606,907948517]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w5,w0,w3,w14,w507,w53,w233],[w5,w0,w3,w14,w53,w585,w233],[w428,w227,w5,w0,w3,w14,w53,w233],[w428,w227,w5,w0,w3,w14,w53],[w428,w227,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 412 [4916606916115280996,17630207477306102849,8892270904557720365,1564920037002164150,1496984511268315871,1590023658021485388,16075530570239439126,18154255542719880176,7354584834707791405,11606310674105437761,1923351959459410225,6083033462670246246,4945871807040476485,12906843633339360419,7260747306425339447,3942025293288137910,16380487307708392316,3522991745397570226,16079156206150825502,4878589469358180018,7071814976172409153,1302168266767819302,4878634663654662322,2442089270468678715,16079767178380999526,2765815324498143970,12334791906264622690,17736417664207550180,3297424574013165325,805549356330635835,8299561151168902116,13149217570490396900,1652308655341625191,16348030423394237405,1093795317810066367,7234557481083871409,2748961890196932166,2772984134561046958,2369932114787426622,63723167554789986]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w428,w163,w5,w3,w14,w53,w233],[w428,w249,w5,w3,w14,w53,w233],[w428,w5,w0,w14,w53,w70,w233],[w428,w5,w0,w3,w14,w53,w109,w233],[w227,w377,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 418 [8888833715815822774,13238044661415161723,11963732927842378695,1039178910722646907,4322324500286178939,8897819527461516257,18157171323107730143,7471735336871321355,7384631694088607670,16310776471264540795,9923747811947986048,9875972530175151745,4472606266787299838,1346063858319629835,2918911155243793182,801895966641824225,4340128892480728846,4295921606339049787,12914969932827724555,16071996539279195040,12948904119220024050,11542154903126800575,10052307811153633503,17343559736463979231,18103339362179350061,17500719853861551099,12731926559070335921,1091575292192075955,12948887645310029304,12731871738056467376,907961008357684147,1016329935500865759,3761367725888940811,5405127799954538516,1093795350052817759,1254171660879712737,17356656407526502623,797331615365591999,8872738263591691233,16072826730005131490,6858402664683545842,8897837119630905570,8626499365361121207,10158781723554215863,16108262138476362716,15072671501081687906,18122253959073308605,16073595954617431487,25267214578]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w377,w5,w3,w14,w53,w233],[w227,w5,w0,w3,w14,w253,w53,w233],[w5,w0,w3,w14,w253,w53,w233],[w227,w5,w0,w3,w14,w53,w289,w233],[w5,w0,w3,w14,w53,w289,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 417 [13212283362195388251,5511099120027655029,13170143087017741403,3665822052530489853,14822045092537576952,7827025210898233038,11363066915069269439,2383010822753859506,2662436011093581682,16080860175814480605,7245320343839910642,7473296383266662596,15941368141615934967,1021716631520222523,17234695996879794911,6706272236118084381,17378396946621652253,3526840444570480944,2441269690561928573,5509504844210205041,16075160024926418353,279071929077497842,3526648735615598880,15547205952207617053,4464598710253719025,16289845124850998544,2504862387796913169,3184558600174575890,2454783037681635882,2734493605102559755,5958031351237890271,14371595588174295522,3306450415918663880,17500930408129739959,3476212375288226406,18209105323673504715,3310650677871693069,13219389492737913327,3310958395433333940,12732298417022411608,14076931036480957216,5436491324103806004,3942306768202251767,2370778427423777660,6028928171444986731,11791306608307545426,67]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w227,w532,w5,w0,w3,w14,w53,w233],[w163,w227,w5,w3,w14,w53,w233],[w249,w227,w5,w3,w14,w53,w233],[w227,w5,w0,w14,w53,w70,w233],[w227,w5,w0,w3,w14,w53,w109,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 486 [8224332347654418610,11674030630552846121,8536489980765020346,13766161970530594998,1805726894221442545,13314734940418542461,800499581113643552,2453192002195948511,4465604762565106555,12877822076246522784,13814721177899745223,279077470373772055,4465245379897605627,4355235647257017312,521568291275733391,136506564088165087,3390075414103968679,17906065525286961080,13794731038614868013,11597186778358933424,1432052979570029051,11022480480514265008,12759047353900005243,13238181260613991920,8680837302138860151,9080347046643791992,3296880271915278962,1017817772797869070,16325797483482505883,1422505125021086640,10605397344288373583,3090277683540157151,15856597805580422641,2453296374514652127,12772558123733729503,2164839598291631648,4394453566380441545,14752089096569675531,6268079411590802928,3688516250478775421,16126170358501913547,16100718260122207763,12734261421307377683,16129070116187918272,4463272610703597314,3313728020357622929,13884808632308992843,12397105813234106559,792983156664885003,16203682130403523595,9042395769528512693,795953700864294155,12771628759965568971,12731883613832077067,3310402736438087964,134897011181861263,278991038980993220,3748085239272428226,3742260324228300046,1296292520611271474,3312613632580444029,9011897128878731611,16098036032745633745,16704978976207929312,134964207276651440,16225918673783627252,157217]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w43,w227,w5,w0,w3,w14,w53,w233],[w227,w5,w0,w3,w14,w53,w233,w262],[w227,w5,w0,w3,w14,w53,w233,w285],[w315,w227,w5,w0,w3,w14,w53,w233],[w163,w5,w586,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 406 [14132957586714745386,17847965941384298680,8716841182044082493,2384604020959021835,11027924175666877030,14036225581967793932,13311128340712368818,12758892957011407120,2067962234358663952,2371622555620520203,1926047555862448054,7770413738297569506,16612730376391072246,12818971558965045168,809352962273643283,1431969525773001249,2748919960999868015,482513151827534514,7867214664784125985,2861628846693032550,16106693498182169186,12950967002121072131,7355047878741701219,5031329089670242849,1314471538789336716,10444892493427194726,3110617772571366934,11538511082866325026,2772918169266956851,4305790822759149375,12924023758902076987,12876736000682571189,3113590307442504501,3595313322676400987,3115413405637016638,5828414567510403854,14031585602428350507,16365609023450440383,3595327354930901685,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w163,w174,w5,w3,w14,w53,w233],[w163,w5,w3,w14,w53,w233,w226],[w5,w3,w14,w53,w233,w226],[w300,w5,w3,w14,w53,w233],[w163,w5,w3,w14,w53,w533,w233],[w163,w5,w14,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 404 [3870195938196400947,3653363998859309915,12746791363554794254,194711288867369922,5491228950533420331,7781109836100283299,18193271442998682910,12890180004102418917,3869352073063767634,12876694801209471667,6561237452406829877,3112879107473781595,7473296001284251243,3112618405195407227,12877448428935962414,13898869048839680998,12890236984483033779,3831156881626971730,12746793072693361230,3312344022294424566,17882718740793177361,18231661733292322093,16958062363295834685,4045322316537836907,4281665865690903219,10537846651944877931,12843688565665559339,13101602372816461701,3653319467958649522,3869536621414263628,13780510954245960539,4336387973996209846,13165678805253349256,6565741266656999558,3869536791041881523,6569403536021334846,16335087042812097371,17503154957454587824,4335606749838307389,4497736117552638763,3099238689917809379,3802062058220152107,14105330116121746238,382821602609274419,3313473807358751203,3820463170314821407,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w163,w5,w3,w14,w109,w233],[w163,w43,w5,w3,w14,w233],[w163,w5,w3,w14,w53,w233,w262],[w163,w373,w5,w3,w14,w53,w233],[w535,w249,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 299 [3801043320532108771,2162262943522242035,17372005401456939743,12745242884907733309,3114973229011083750,17488354774954488499,4514107566234776125,5692668590007459488,2395335656891944460,16509649462033297888,16105124097278627845,13068129682617949219,7472844070835056306,8892277072084842422,373251968449372027,13131506383436062213,12684313450210081895,6175893084728610311,3121933202629718315,4463364445064529381,2184088685470934482,274366324462533745,2227889877549711483,361763546930574816,7928506744206505758,16552634856353771099,12746802908544480192,9634810449145947577,6562657207533986015,7819064487333059502,2223439568722385694,2654779031323625]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w249,w5,w380,w3,w14,w53,w233],[w538,w249,w5,w3,w14,w53,w233],[w249,w437,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w587,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 363 [3347781670703946587,13212282582724212571,8679056466301639541,134914603468514743,11363728511836468933,8207944212964651743,13203556858441135047,16687977863338462841,5513751887452782064,5773045018179459879,9833979350964581343,4465450458581506967,6574230105092487267,14105808082913160283,13380447095878170035,16106479448774906085,6582999582440271984,2192271041792727916,16798104721652530907,6561315222658293379,8482586932555773787,8482377852081518427,1034551963586262455,13203444125562532807,2196687754127865721,1044047721732902811,4464969887416877689,13391895357607943651,13195133053136199581,4467346390891548365,13364580952200670212,9386591821305978289,11202061251598834551,8600519158181632859,14902066753167678299,12891513774292187574,13671159940635106205,13392425189266717117,1034553063072252337,8613618663986813851,14432926966709161593,513277457012]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w342,w249,w5,w3,w14,w53,w233],[w446,w249,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w53,w546,w233],[w5,w3,w14,w53,w546,w233],[w300,w249,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 394 [16551647680814321307,6587740669723557360,16109909917755456526,16840722484103066947,13381801677090579889,2205372229044517301,13384056870497099372,13670339916367142557,11077053747879124409,3523426030456441273,4463319806004629083,4890746859976153988,13094697175244465593,6582984703697020349,6603471096481814264,11036949238258608958,17972901505823533099,13342791895506072637,9417282092725250973,8744714586462347145,6176325792641234359,4890792328013896567,17782313794592421306,12807593912329819197,8732050289379220913,2183011852651181960,10919110834624347257,11173001555084620985,17891542440393344919,5497901327831331901,2184780983191434440,13250467887850419683,16090853379839177190,4493243066631467091,6567723736444785631,11194607331120536380,13212254653340441435,4463319819912971701,13899719457385634595,16554582305942857142,13094597838814206800,10715392955597614213,16090073165537849832,13022473373772723027,4989416965325558973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w249,w5,w3,w14,w549,w53,w233],[w249,w5,w14,w53,w70,w233],[w249,w5,w3,w14,w53,w109,w233],[w249,w43,w5,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 407 [13212283362195388251,10787730198623362677,7295256711989562923,16102387212739140460,11037041447808235347,3160238430432560939,14385972718275000124,9739912234605952115,8886692169236818808,15784715059380418459,14376100301184206635,9419998970224227524,4465731908903624585,17950100963641391443,3689923590889387069,12746257130500869017,5425590382989616881,18398294417227464185,5445718223104998445,12732164006353156427,17632921911850057201,12926421175317239357,13351777938198885556,11365285677357407121,10609834979319585209,16840959410497172921,13031342403750851792,13022610639203393977,2158547412000119700,4463375930946689823,13380678968971860801,1005626261426293649,16073713323878402954,12892006500926077088,10442072587917898169,13020391777762364235,12876437305120465332,6815964206657263509,13058630880608360859,3127255133372606898,1006998456203730841,4340360164199882569,16107566255893584793,17052385151251822947,1989443458925105375,12878485901464943999,10572676977111642384,11068610981026016030,10570433973391563675,16023371898649]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w249,w5,w3,w14,w53,w233,w262],[w249,w373,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w552,w53,w233],[w249,w5,w3,w14,w53,w233,w285],[w249,w5,w3,w14,w53,w285]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 440 [6363842026135991784,16407959637812636088,12732152901342796209,3354165634102993328,1952786780834849759,14422920860123466555,12732161803094331011,4479315481162619673,16782169199354781928,9765186900269695154,6307775645379692423,2381877597507794776,1216677939414962748,18356917525903282402,16076613794750262285,1851509531011317554,12710248778308893105,12806462600093896179,1020550965431480761,8680820740569173537,3114383694472016498,12690575310458659506,17439976186810604347,12817855426303498045,4463823823342150113,12819825240324686375,2554630749472632354,12803990112079770267,16080430738409274914,4504588349916193907,5513309434500401243,10715392939323498043,9589253368331382258,1276334946801513439,12782305681617949105,9489680915802854580,5410152717643475004,1047570776301089305,12864610666972059803,4463603853189963556,13275349153509931107,16111896213853838209,1005345915147947091,16092190172852051950,9745219270485325586,10498940566253068168,5415083723343322955,13347411711620938059,1996851625705487860,33563668583791496]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w249,w315,w5,w3,w14,w53,w233],[w249,w331,w5,w3,w14,w53,w233],[w249,w331,w5,w3,w14,w53],[w237,w5,w0,w14,w53,w70,w233],[w400,w5,w0,w14,w53,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 399 [12913430145339513643,377725709941900482,12051061414651505464,13295684635286538283,12953409056647101939,9287156390732466610,10570477954561306382,4292688977758528185,12864577602814623225,9803817980104612754,14996408909264974482,4001580727731255416,796610132471608200,12869919671474398146,10320858536591691296,9308375551837972730,801835220875917595,10512730956806036258,5425457811211464930,2644424537360360081,16104155244852114399,8753160915248872705,4464395184112236921,2653267933296011077,15667872736627241659,16137789123838585076,15767587503442344210,13083202766242550196,2182854083861148852,13795615597793066044,11748816452340694516,12905132848859330499,13308333178342878712,5901039890240912880,15195016604006605630,16378239331916970174,6260931354933978296,9502370192864633646,5421290772757171766,4018234565256594763,8664348543574844284,9502326418558030815,16481912257916039353,17501859231272484433,16086626970768497709,2182994801385691667,5634536801591841759,775717855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w5,w0,w14,w53,w70,w233,w262],[w373,w5,w0,w14,w53,w70,w233],[w5,w0,w14,w70,w233,w285],[w315,w5,w0,w14,w70,w233],[w5,w0,w14,w53,w313,w70,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 384 [13836729364950817819,12732718142986726912,795794678595730928,4467782739756483551,13524804193627735301,4331497134269444539,13835269164798953755,868069656030659840,6128837108203258032,16516077524336288480,4464999827680136240,1948156444166573048,17416477230519529929,11529408737248352573,6004158510640672848,54520116241555653,12731883618815574208,5787934816406995148,1998396589073964624,13838436587181990879,868080926037380096,2184773950163181760,17018524524251979339,382839207411792699,7196495184902009315,6125743237682115762,4018116615601325392,4513613840194075626,16182192919718203871,3313668420500209137,5412777081635027964,4465774288258542387,3725401847232473910,14042165493711052363,8736409967136423418,4464018574515147743,2187817792121725800,4344632297619600563,5451956966045731659,7196539221911581500,4464563413153264820,16381004770280988601,16114860470609059409,3788617376023684243,3507744869134]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w588,w5,w0,w14,w53,w70,w233],[w5,w0,w3,w53,w109,w233,w262],[w5,w0,w3,w14,w109,w233,w285],[w5,w0,w3,w14,w53,w233,w589]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 283 [12732729014306409275,4344632297629761008,11795785242076597067,3509328289706769466,4254597841371941662,16481172748461476667,7940661354501025971,11212585582468326203,896530747817397275,12758892220931503072,867799525022888112,698585788892060571,1989195871200942862,3377753870154169,13910493402478014476,1287760164804411568,795463721068587703,16911590548540761312,1359838606003397808,16149463091227209226,6214388310692725937,3666047745735832395,3314906741185360096,12322796372573085867,12818949482778462896,3750992928569164262,7522838774199395295,21451142424015720,13899089428761469035,89847555673844535,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w590,w5,w0,w3,w14,w53,w233],[w5,w550,w0,w3,w14,w53,w233],[w157,w5,w0,w3,w14,w53,w233],[w5,w81,w3,w14,w53,w233],[w5,w0,w56,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 333 [3869507848983409475,11808257023868716227,13647199371230258,16311476990721334787,2306755634432960177,3665971741188415550,16976647736601256160,10091172082733015102,14221053443585521077,12889490183407996503,6200984286438009770,12273129349153631122,2162491311160799929,5666056228379210730,13005346464615153892,269938946622623310,6981893539252316958,64434974444757220,13342918730504659008,4465806301354139138,16870179908412779382,14245645064770035203,16171051803747466934,4465239525641100960,14601197943729642449,6573634718740925604,13238250582241575605,10570714816607960750,2206777022540202469,5959802657046647519,11122293394922015787,3425555285916459,4513140810421414412,16104684568588]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w5,w0,w3,w14,w53,w233,w344],[w5,w0,w3,w14,w551,w53,w233],[w43,w5,w0,w3,w14,w233,w285],[w348,w5,w0,w3,w14,w53,w233,w262]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 329 [553661411987993270,17672377022827063822,4513134778546276925,5960905393485392742,3122502336296790875,8961797010476884044,12343807936174735589,12748190049406464224,16149604191654325930,2171273928227103777,2648779731900265143,16882910488858833484,190908145728662098,4513213494701048350,770362561339255586,16873487674233593504,16885664758499031730,12878346555284974083,12816963528039295890,10571836407320481292,16076051536795525163,195120494068022115,3885457952289286942,6983405923401392211,12737221742961597198,12370001326907211258,7468057981724263760,17427556115569599247,11808234001130449693,16611546877287665255,809352962622821298,4464768224169354769,28880038536111754]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w348,w5,w0,w3,w14,w53,w233],[w322,w5,w0,w3,w14,w53,w233,w262],[w322,w5,w0,w3,w14,w53,w233],[w373,w5,w0,w3,w53,w233,w262]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 384 [17617032483042542564,13638213896251937053,5336276594840429773,4934588678970583822,16458374864693694943,7473296317041305520,17358810569523073503,4304621859534962973,17563339118050407345,18433580060067467549,6967462320575478077,12948067300313817270,2497877051506888899,11808203729327706283,17436563314824340583,7955507446658698269,1419450311090603643,16578044053073640203,7402297064493377040,7329523622874052107,18286799997199763020,1712415215696251149,11581764180366007723,7101227405468869599,7473640212782560939,15891248122240153526,17425288477527281887,16072210372509086000,8892276631014367954,16103633177842247606,7196586800499814179,3526665443039105389,16085705846944751419,12789400190879578256,16290118769830880784,2360495032304871857,14117289642323657249,55085192286280551,7615800163975564043,3006629972441411596,7617392066022740447,865729895080184246,2451682647161446594,63005132384]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w5,w0,w3,w14,w53,w262,w285],[w331,w5,w0,w3,w14,w53,w262],[w5,w0,w3,w14,w230,w233,w262],[w5,w0,w3,w14,w230,w233],[w349,w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 349 [16180340477897126374,4496809174048775780,16933705084849986389,16567386652122567392,363297198945222145,13450850210982922762,11192893290448597002,16189038942611944091,16968268700019133104,7353056620426756126,10808734627501865739,16964697923482839398,11532040801119813302,12402332839753934416,16081906372419937504,9288232253549079459,12746923273639268575,3342712051196997634,1438440510861205563,1005349119964197088,13555254352294240201,4464865837922033888,4513134778956610545,3163283918687171254,282103236930740704,12916573368558545438,7725858482272029749,219184209892720867,8891930444284211360,7352971023657999979,16154464867034491659,4469453220219237984,4386539481972355075,12512]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w349,w5,w0,w3,w14,w233,w262],[w349,w5,w0,w3,w14,w233],[w5,w374,w0,w3,w14,w53,w233],[w558,w5,w0,w3,w14,w53,w233],[w373,w5,w375,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 425 [16960192693815431349,16619373775666500880,14708177003508645553,16081907471931564289,17878833185565863075,16950400041703897357,267518937471837712,3509163953867849824,3820938606947820299,1006193560815404592,1436999054307418089,7399453630170738160,17946270984388504443,13731721464379751926,1180008434841501446,1787305413175611618,2489372588057595710,6563089688191640081,16077021577303850001,12325813534062288547,2600295189363896737,10192051775606976939,16130801028379911953,17424673098447057360,1306572902541365832,8954761673760302113,1489362995572186612,12342693410934272228,1341581749677778020,8246399704776513303,16118697470076199281,2383120745660338323,16290049890389664225,13898689964143450896,16841507816662872614,13240437767721678768,16079027085845273023,11202624337521783154,6320089291619284859,1989203018337413559,2429621609170859967,2493757361548401438,970945895323]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w5,w375,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w591,w233],[w373,w5,w0,w3,w14,w53,w285],[w331,w373,w5,w0,w3,w14,w53],[w5,w0,w3,w14,w53,w459,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 371 [7817113979760375643,3759935708592213915,13212197601749922527,3869565945319496565,12830514294961531319,2971803731424104137,1989227330342993772,4465233447806941595,5437897586729188346,16083495786651852395,5412765892487487923,3869520294340932832,233626529743129614,2788708994779389443,770362562633165675,11577350763242717470,3149840371612823712,3368326359170920827,1011636502416911339,2185899617562617467,6146859001962804859,5788216902666532251,770127299660894688,3029427950725366286,770183885091478350,4465193824199314946,2350881208317714955,16671764995270746336,11025091186271919617,13984204114051541803,2481100629546704381,11664370944060820235,5488581290751024942,8940172111700473273,8997135020550288351,2161103061271043980,16189035390595805729,819851025274768048,804]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w462,w5,w0,w3,w14,w53,w233],[w592,w5,w3,w14,w53,w233],[w5,w0,w14,w53,w308,w233],[w5,w0,w3,w53,w463,w233],[w5,w0,w3,w14,w552,w233,w285],[w553,w5,w0,w3,w14,w53,w233,w285]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 364 [14148978264194826474,770251937144758087,4759818883293686574,4467822417153378606,2162494367878497258,8349530849391879146,16870678483731341345,12877395202979536385,14577213139762655925,17780858233815784356,16869928740604342557,8873193105461574433,12878393474413404795,4463827951550587026,12732339418186374971,11141942720558391328,16100405910234642731,8983095803818680947,2443883661580991658,6998023359813520139,13339856375325518366,16188842099119631250,2554631107821644577,210016275900793834,4281624390444909034,7089195909650606907,4513134778546304563,1024114023394861794,12961258274570644278,7724635494384017062,17774083380656119978,3126261628487236413,3720066758862157435,7149010719188625962,17899665831356534326,2191878861966706493,2176985963548601139,54]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w553,w5,w0,w3,w14,w53,w233],[w554,w5,w0,w3,w14,w53,w233,w285],[w554,w5,w0,w3,w14,w53,w233],[w489,w5,w0,w3,w14,w53,w233],[w331,w5,w0,w3,w14,w233,w285]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 416 [16094532787700548836,13899342230767552691,5382052910118251335,4776711780012278602,12746421577695132462,2177408486444071782,6221509538921443558,13144717714921974763,3904815861284950966,7744898001451836942,14639692360658014238,7522669215324792387,7718666452191362552,3906084457155343134,9375920872023275038,6605441412568075340,10103260373550085087,12961110874344829791,16402315131819522252,8884681130977829041,7772241450195707515,7831955340702898373,6320334474100575262,16098154109938557819,3887568923661788787,7725351676151247075,3508680508631637819,13062002553504744758,6150603502432601429,12321901891208406396,13452428698880488160,17295721145281525351,8891989566284652061,1638015374801887339,458820389945703942,231143793485275982,382839413746942954,16286511719031648738,5782118561967108706,369328364750316037,1005827850274]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w5,w555,w0,w3,w14,w53,w233],[w556,w5,w0,w3,w14,w53,w233],[w5,w243,w3,w14,w53,w233],[w5,w0,w299,w14,w53,w233],[w315,w331,w5,w0,w3,w14,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 329 [13238246110335054058,13340189709685356739,8902523998448532995,4277147838192560987,10528850544160640124,13108477879651433531,13236844232282879560,7134228662184451586,2440856568929612767,2162266836953673385,14148978264194827498,770251937095475015,16909797371459919620,4934588677956701765,4917548025842901471,11664370842900041286,13203980927387219518,16878196433140965419,14245645064770035201,2163632110303120886,12764291400177938922,14577213139762655925,16153063547502025636,16877589223556643489,2161985152555050689,4464113633784738282,17431778309140897771,12877957526630862125,17356639197038772919,8983025403844353896,2162266836953704394,10279060050448164330,2531641067030395552,3110686526808400699,12817840503583389366,16079590242602672822,4467819741454544243]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w5,w491,w0,w3,w14,w53,w233],[w492,w5,w0,w3,w14,w53,w233],[w331,w5,w333,w3,w14,w53,w233],[w5,w333,w3,w14,w53,w233],[w5,w0,w3,w14,w493,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 660) (nx := stop_x_7) (decHints stop_P 439 [13675398730804670691,13920047941371792470,2453066662876688565,7735789207943600907,18168047691924012043,17357078252525128765,11579286396412959805,13031002391434365858,3508553747370063702,13072801080984778535,16079733792527031862,806748013051730977,5171358623037406787,16089871063643398623,11593449222607618755,12546456698247996580,6247855438266905316,13189761767154867127,2788259694475392288,3613306530437425931,14353828592934314763,3823053267041717812,16624958274179839246,16509751061148540497,3066712950386686769,3832812232656171493,8600507371495957022,7773808884122086235,10608612732892487157,8482166747311880114,14390609625600079195,16387287046200542644,8873555069886998193,13164504884751053349,5827884545793769150,12831074060742232916,6175857887243082614,8214656843630622028,8957906958763997115,7776348627999153845,10098000502206466,723584289829085355,246634370478251]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))) ++ (((stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14)) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))) ++ ((stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))))) ++ ((((stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27)) ++ (stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30))) ++ ((stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)) ++ ((stop_d_8_34 ++ stop_d_8_35) ++ (stop_d_8_36 ++ stop_d_8_37)))) ++ (((stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40)) ++ (stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43))) ++ ((stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46)) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ stop_d_8_50))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14)) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))) (LevelN_append (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30))) (LevelN_append (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)) (LevelN_append (LevelN_append stop_l_8_34 stop_l_8_35) (LevelN_append stop_l_8_36 stop_l_8_37)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43))) (LevelN_append (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46)) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 stop_l_8_50))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 251 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w5,w0,w3,w14,w222,w53,w233],[w223,w5,w0,w3,w14,w53,w233],[w201,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w188,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 251) (nx := stop_x_8) (decHints stop_P 412 [15059209890005318927,12325239843534605324,143568743324454686,2445770371995072287,15058261185471380255,1139686395634166540,1139679852939423997,15058260673059670461,18234964737931803919,12346049633392930768,8938613872780905486,919285587537950047,12346038683999929695,12370211642753159083,17951263426549035599,14338264584019472376,310525107390314079,12704444450643838527,13889188133515932873,13240806720777730295,17651575544915640570,17610464873390841971,11212561145535446901,885959033612464207,6845729492670786316,1725898180143618553,916757061770881012,15848253971504307883,13015126878298244336,17349923745199942329,13455505596504654008,16352802176536134394,11874387257331584938,16116831282861313530,12369074537270738848,1055108119839959562,18018326601397723615,3362570036281871860,2162494367934136500,13159409950464381930,795998099924983298,4548250657650352351,7729289938181243892,6846032249070149967,16898899614338390521,13167222835734615282,3764904539783083220,3801957228805897998,17599868624028611647,17555150004630822723,5708249517562848020,7716063302994590769,12723218338231132495,10321228952228282202,17543764236205458684,235242689953700]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w180,w5,w0,w3,w14,w53,w233],[w204,w5,w0,w3,w14,w53,w233],[w338,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w233,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 251) (nx := stop_x_8) (decHints stop_P 434 [5425787262773182698,13587162779667417199,12247996471628728262,9580189587501773812,5521140593048109391,4951830114449620831,10325786138912421999,11541024835888940732,17647905623656386362,843493005129903097,9725645765484355130,11665343845184614575,17338870423625699179,11623696330327388188,4399447996686421022,5545550583047168975,500087212869140970,1054316471468601834,16083495533069178319,2162643574134273472,14919030753283535594,1005123081472650135,14193442830750951997,17503904116838096939,2208383256490619917,3407183223411614176,2159278404590382968,3428074691141054281,12104185396418129737,15582254126597668431,18127515873490734331,17486793318233065757,3423567463781375943,13637778508142423880,9212098123192898804,10590145239482199886,17883644790586702807,2553391658921742210,10591357731329355709,10588687272847143599,17459043792060230671,7472134769319525804,2239332723329316790,11957251727098323441,17791467575506419359,3414288440940642295,7473296317041305525,1004556583691641055,5505757057081734790,1420110615967829494,12733153044195524411,17853312631010836323,6049380786928778323,7354573109745745103,12794474437079902993,839539759716021856,1065030215343]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w428,w5,w0,w3,w14,w53,w233],[w227,w5,w0,w3,w14,w53,w233],[w163,w5,w3,w14,w53,w233],[w249,w5,w3,w14,w53,w233],[w5,w0,w14,w53,w70,w233],[w5,w0,w3,w14,w53,w109,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 251) (nx := stop_x_8) (decHints stop_P 520 [5503522848954586868,13779744101083604164,6264976881363763016,7718590019290625524,7229402749564876276,3436796526121142196,8016605695288966977,8934288092475391841,1006127252137273270,6949299478011542279,10084598859921713583,7366494311212167647,12782922948409159995,17461569766013580896,16101708200704931586,2268740753285119665,12333047172482359798,1100270411560567263,2576585842407123635,10591480243310951775,1081690947173150767,4752159147084964345,18419641066974147631,17478279926498456188,3528396548985573242,17307055152938025719,7790654522529373213,10444709076081283314,2747022020056905247,3528041619303560735,16080597108846543327,2160533610349787841,14898434498656940748,17514019578005173939,17424953834045701149,13262533008595627293,14961866217771692092,16950524381311788025,15122871498419978300,9286207717867402179,347303883414827979,13470386460819267066,15123029243755182650,4370455844076985850,2377286937470693903,17357400717085561311,5489357920256597533,17442226569693051918,12644408592132513698,2159950962891932912,8015317668258069612,4370455844068662778,5628921258322414191,7934764266314134031,2159724371334001167,16275936614312697758,17565095593491963388,11761721415969019405,17487475282691416543,14678287451147067141,1589193647144886179,17564949265505918451,1589191641896064525,361143392983572959,11594449010261291487,17571624519749017075,17348351446809272093,17431939696314792461,17334901288274144194,18280637858302591091,2209873354860301341,14559559117598138591,1004386340089699824,2002428350399037642,13406647345638334943,558668458364636843,1004513856435495135,12367987093268270266,4515825225920330411,10312665768452546314,2669539552]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w43,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w53,w233,w262],[w373,w5,w0,w3,w14,w53,w233],[w5,w0,w3,w14,w552,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 251) (nx := stop_x_8) (decHints stop_P 400 [13771428126319833322,9286328202819846634,5192081543997103605,13450981584604623327,16072976473984508394,5192070694117810161,12380952530354733279,13969896712256481806,17503836621728493769,16112641816573663245,11667341975486436736,16912284196151168062,1053845472462941088,18055176150834715515,16911667149457369357,16097744065360838400,6873059138393209537,14124096779409907558,1057055887610853808,491419556838767024,7750940944601037238,13515548126919188959,13453599794289140937,10439075718417157626,867665165876665850,14596412029016453318,16117164434047350720,12658400203308185329,8083381546518443534,2159071598479597472,12695077814866256015,16075668280508678879,16081794476528315650,11190403819558780864,3314579918807758668,1004880020394216449,1876521856458820621,16913842284978574047,16072517972846680848,3241570293636972752,2209873346634584352,2288074467697475807,16139790530802486191,16913754074986282944,17348413179906879681,17648113854695083277,17438521456388385770,18086983399653323053,16190473598800974109,11894815461623140001,16153165812309471806,12466491142399856289,14996409422335840991,10240613600938078890,16115306493905608194,12732343171279529746,12369157128255617568,6858597268665051834,2106969684644]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w5,w0,w3,w14,w53,w233,w285],[w315,w5,w0,w3,w14,w53,w233],[w331,w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 251) (nx := stop_x_8) (decHints stop_P 325 [7754065783985759867,7768607351962035184,12767135477635227126,3313544178951234803,4181510919005039569,17973700565090134558,14093723022819040797,14275599325881125940,2158240117111384836,7754062125487239983,8951395980653739835,16114019233300070251,1359823617763180546,16094370347091208962,8571382056334568978,11539030655466685939,14577109788327599886,8980778950922730148,13973035966834728874,3362694591033354183,1005349119964199279,17431778308960345935,13236844276129687130,7674379142492200450,17356778534780789215,12266510414177005476,3756810499277196960,852855238740196255,14178562480287392479,3311376570026249268,2158315065738511234,4117098589971049440,12209107903743390175,18303156011457252110,4183333145731129373,483247915145409187,11765074460497546167,16275804506673333746,16402228499992944124,2157905781783048865,17343539456960101088,8014897788307402797,1110309543]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w5,w0,w3,w14,w53,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 42 [16209598186438532684,2247858130835742635,5484957817148219889,8956728316199706462,12336197984210919230,2665321377027504687,66833218351]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6148925706396519432
def wit : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [11]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 10) (p1 := 26) (p2 := 58) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129479__k13

theorem PEqualNP.Outside.V_meta_129479__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925706396519432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925706396519432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129479__k13.upper, PEqualNP.Outside.V_meta_129479__k13.lower⟩
