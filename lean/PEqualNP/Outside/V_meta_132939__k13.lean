import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132939__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 18229723555195321596
def w18 : Nat := 868082074056920076
def w19 : Nat := 16927600444109941482
def w20 : Nat := 4919131752989213764
def w21 : Nat := 13889313184910721216
def w22 : Nat := 6147507294877799760
def w23 : Nat := 18158790778715962368
def w24 : Nat := 70932776479359228
def w25 : Nat := 18374966859414961920
def w26 : Nat := 18422818335611355050
def w27 : Nat := 6076574518398440532
def w28 : Nat := 18445336677350834170
def w29 : Nat := 70369817935872250
def w30 : Nat := 17721934948970067440
def w31 : Nat := 12295014589755599520
def w32 : Nat := 18442521884633399280
def w33 : Nat := 18350759642045021866
def w34 : Nat := 6148633211964773716
def w35 : Nat := 216176080698999552
def w36 : Nat := 1083695196212432650
def w37 : Nat := 6124988953138320640
def w38 : Nat := 18374403900871474942
def w39 : Nat := 18445899635894321148
def w40 : Nat := 12658122850304700330
def w41 : Nat := 1080880403494997760
def w42 : Nat := 18446462603027742720
def w43 : Nat := 11719107999768421026
def w44 : Nat := 262705969688302
def w45 : Nat := 18446612720724707464
def w46 : Nat := 1085086035472220160
def w47 : Nat := 18446649520004508160
def w48 : Nat := 18446687779573189836
def w49 : Nat := 3689330050029789730
def w50 : Nat := 18374873400926579200
def w51 : Nat := 187647121205930
def w52 : Nat := 18446500132451983906
def w53 : Nat := 18446650250148948650
def w54 : Nat := 12249977906276641280
def w55 : Nat := 18446518678120772352
def w56 : Nat := 3674993371882992384
def w57 : Nat := 12297791853048793224
def w58 : Nat := 18374910784321932288
def w59 : Nat := 71776849222369450
def w60 : Nat := 14757432788391882478
def w61 : Nat := 14757245141270676548
def w62 : Nat := 280375465148160
def w63 : Nat := 48038393173158570
def w64 : Nat := 12297828652328593920
def w65 : Nat := 17361640450346250240
def w66 : Nat := 18374686483949813760
def w67 : Nat := 18446742978492890880
def w68 : Nat := 71776119077928960
def w69 : Nat := 18216212550151634124
def w70 : Nat := 15982393049595305420
def w71 : Nat := 17294086455919964160
def w72 : Nat := 66992070667988718
def w73 : Nat := 18229670572478693376
def w74 : Nat := 12153149038211693820
def w75 : Nat := 18422254655468470272
def w76 : Nat := 17216775695954215426
def w77 : Nat := 18374966855136706560
def w78 : Nat := 18445898553512165376
def w79 : Nat := 1157703263765724412
def w80 : Nat := 1225259474395135744
def w81 : Nat := 18446687779573137408
def w82 : Nat := 14757395255531667456
def w83 : Nat := 18229445395933298688
def w84 : Nat := 3472328299663654140
def w85 : Nat := 3435973836
def w86 : Nat := 17216923606037954560
def w87 : Nat := 17216397163272863744
def w88 : Nat := 14766965408748404736
def w89 : Nat := 66991924639039488
def w90 : Nat := 18446558634201513984
def w91 : Nat := 18446744073658957824
def w92 : Nat := 217298677725659136
def w93 : Nat := 17216699451694776558
def w94 : Nat := 18229723550950883328
def w95 : Nat := 4244438268
def w96 : Nat := 18446744073709486080
def w97 : Nat := 281470681743360
def w98 : Nat := 18229723555195256832
def w99 : Nat := 18229445395933363452
def w100 : Nat := 17216961131453612032
def w101 : Nat := 18229722541582979088
def w102 : Nat := 217021532075982848
def w103 : Nat := 2459528350506287104
def w104 : Nat := 2459565879930580718
def w105 : Nat := 66991048465711104
def w106 : Nat := 18301878288508518400
def w107 : Nat := 18388759202818424832
def w108 : Nat := 6077138198530031358
def w109 : Nat := 18446744069414584320
def w110 : Nat := 14757958354983644910
def w111 : Nat := 564040908865278
def w112 : Nat := 6148632851170721792
def w113 : Nat := 15987178197214887936
def w114 : Nat := 17216961135462187008
def w115 : Nat := 12152963598703656960
def w116 : Nat := 185439508036860
def w117 : Nat := 18229723551220371472
def w118 : Nat := 6148914689804861440
def w119 : Nat := 5063812097520042498
def w120 : Nat := 12153149037942205676
def w121 : Nat := 6293592827884666880
def w122 : Nat := 18446556426588323840
def w123 : Nat := 18229538115687284736
def w124 : Nat := 217018310901039104
def w125 : Nat := 17216698429492559872
def w126 : Nat := 144940844032650990
def w127 : Nat := 216453157629263616
def w128 : Nat := 9570299245686510
def w129 : Nat := 17149969065364693504
def w130 : Nat := 17216961132026274338
def w131 : Nat := 18229723551759347760
def w132 : Nat := 18373822267776565248
def w133 : Nat := 17149969068802895598
def w134 : Nat := 5063812098665367110
def w135 : Nat := 18446744072244209832
def w136 : Nat := 66992067849373422
def w137 : Nat := 6293595035447328768
def w138 : Nat := 12152963598467858432
def w139 : Nat := 12153149037975891694
def w140 : Nat := 185439508033262
def w141 : Nat := 4008636142
def w142 : Nat := 18446742978492825600
def w143 : Nat := 71776123356119040
def w144 : Nat := 1022202277614
def w145 : Nat := 278159262022908
def w146 : Nat := 6293595036912648192
def w147 : Nat := 66992070667927790
def w148 : Nat := 66992066674950382
def w149 : Nat := 217017207094444032
def w150 : Nat := 17072020291429597184
def w151 : Nat := 17149969064794259456
def w152 : Nat := 12297829383618359022
def w153 : Nat := 17149969064827814400
def w154 : Nat := 17216961131487298050
def w155 : Nat := 17216700637105750530
def w156 : Nat := 17072584263585366254
def w157 : Nat := 18441958925804695278
def w158 : Nat := 18445899635843988732
def w159 : Nat := 70932780707282172
def w160 : Nat := 563972189384430
def w161 : Nat := 144680349651103470
def w162 : Nat := 562962551992046
def w163 : Nat := 187647121223406
def w164 : Nat := 66992070634433774
def w165 : Nat := 12297266423895992488
def w166 : Nat := 18163295456716717308
def w167 : Nat := 66991057055646210
def w168 : Nat := 66992070667927552
def w169 : Nat := 18163294443104374800
def w170 : Nat := 3544633147237859328
def w171 : Nat := 17072095350278062080
def w172 : Nat := 12152963598754185216
def w173 : Nat := 18398611115372467284
def w174 : Nat := 18422818334185269930
def w175 : Nat := 57421774858276044
def w176 : Nat := 23644260235760724
def w177 : Nat := 47851479048563370
def w178 : Nat := 18432388629994982604
def w179 : Nat := 18446462233643756202
def w180 : Nat := 563680131590826
def w181 : Nat := 17216961134316923562
def w182 : Nat := 3688504170717904896
def w183 : Nat := 17216398039446244556
def w184 : Nat := 6076575239952989436
def w185 : Nat := 12297265702341443584
def w186 : Nat := 12153149397574155516
def w187 : Nat := 17940362863843014904
def w188 : Nat := 28710887429138022
def w189 : Nat := 7378697629483820646
def w190 : Nat := 6148820867675914240
def w191 : Nat := 15987178193492639744
def w192 : Nat := 18446725308997369856
def w193 : Nat := 18446744069987246626
def w194 : Nat := 64177277782779108
def w195 : Nat := 12297641735351828480
def w196 : Nat := 6076574521228066044
def w197 : Nat := 6076759956491664636
def w198 : Nat := 12297641736783462400
def w199 : Nat := 4294901760
def w200 : Nat := 18446648042535779580
def w201 : Nat := 6293499004324085760
def w202 : Nat := 17149969068787297792
def w203 : Nat := 18441957903887695616
def w204 : Nat := 3675217672255110912
def w205 : Nat := 3689292524041469952
def w206 : Nat := 18374966855992357632
def w207 : Nat := 17216735958916801058
def w208 : Nat := 225176545447116
def w209 : Nat := 6076574517253115920
def w210 : Nat := 18229463056838823952
def w211 : Nat := 9570295809712674
def w212 : Nat := 1012762419733073422
def w213 : Nat := 3940710039293454
def w214 : Nat := 66429112090946796
def w215 : Nat := 71777214277877760
def w216 : Nat := 18374966857988876800
def w217 : Nat := 6293499005738876928
def w218 : Nat := 18374966857955321856
def w219 : Nat := 71777214288887976
def w220 : Nat := 18379752002755231744
def w221 : Nat := 18374966855421923584
def w222 : Nat := 18446744069414649600
def w223 : Nat := 18446463693949501440
def w224 : Nat := 18374966859414896640
def w225 : Nat := 18374966855136771840
def w226 : Nat := 18445898553562562304
def w227 : Nat := 17216960113260031488
def w228 : Nat := 18374311181117467306
def w229 : Nat := 144376871876881920
def w230 : Nat := 18446462602741415936
def w231 : Nat := 66992066659352576
def w232 : Nat := 18230009368089067758
def w233 : Nat := 66992070903921918
def w234 : Nat := 12297829383887847166
def w235 : Nat := 17072205730937612456
def w236 : Nat := 17216886076613765802
def w237 : Nat := 1157442769384176892
def w238 : Nat := 12176793295623334140
def w239 : Nat := 75058848482372
def w240 : Nat := 17216397163306479104
def w241 : Nat := 144680345676153346
def w242 : Nat := 562958577041922
def w243 : Nat := 16348879061405328098
def w244 : Nat := 63614319205737186
def w245 : Nat := 18374403897435501106
def w246 : Nat := 17362204439715443442
def w247 : Nat := 17149970086996537070
def w248 : Nat := 8608480566299468322
def w249 : Nat := 18374161063420502562
def w250 : Nat := 2459528350775771136
def w251 : Nat := 2459565880200068862
def w252 : Nat := 12297641736766619648
def w253 : Nat := 13310591802206107832
def w254 : Nat := 5136152270307590144
def w255 : Nat := 3616953455026831360
def w256 : Nat := 14829735428352901120
def w257 : Nat := 3617008645272435450
def w258 : Nat := 17072280788506026144
def w259 : Nat := 3544614386012192768
def w260 : Nat := 14902075601174134784
def w261 : Nat := 14902075604643794638
def w262 : Nat := 18374401691843428352
def w263 : Nat := 17149969067646429696
def w264 : Nat := 13455272149027585790
def w265 : Nat := 12297641736497135616
def w266 : Nat := 18374403899726150330
def w267 : Nat := 14902110926454845166
def w268 : Nat := 144865785184168618
def w269 : Nat := 14973624116224786380
def w270 : Nat := 14757170958595522764
def w271 : Nat := 17072280788640770216
def w272 : Nat := 12297265702375041536
def w273 : Nat := 6148632851187520768
def w274 : Nat := 8608480565726806016
def w275 : Nat := 7349986743765984768
def w276 : Nat := 28710885717835878
def w277 : Nat := 7378697627765833728
def w278 : Nat := 1717986918
def w279 : Nat := 18413248038375557256
def w280 : Nat := 9871759539308103816
def w281 : Nat := 8391460049216894068
def w282 : Nat := 15986934255957377024
def w283 : Nat := 2459528350792613888
def w284 : Nat := 18446706544285253632
def w285 : Nat := 1229764177543757824
def w286 : Nat := 17651002172490708212
def w287 : Nat := 6149102336926023680
def w288 : Nat := 12153241756550888700
def w289 : Nat := 4919131755279862988
def w290 : Nat := 12297829379609722880
def w291 : Nat := 18446744072277895850
def w292 : Nat := 18229723553780508840
def w293 : Nat := 18229710309516177648
def w294 : Nat := 18302063728016555260
def w295 : Nat := 17940362863910386940
def w296 : Nat := 17072280790055582972
def w297 : Nat := 3689292520605548544
def w298 : Nat := 6076574516983627776
def w299 : Nat := 8463800220892803120
def w300 : Nat := 2459791053040053998
def w301 : Nat := 8608443037161553920
def w302 : Nat := 14757170082422194176
def w303 : Nat := 2459715994191571626
def w304 : Nat := 2459565878785256106
def w305 : Nat := 6269106340270987008
def w306 : Nat := 18446648042535757992
def w307 : Nat := 4278255360
def w308 : Nat := 18446462598732840960
def w309 : Nat := 17072280785811144704
def w310 : Nat := 1296775004620324864
def w311 : Nat := 1229764173535182848
def w312 : Nat := 18446744073423220462
def w313 : Nat := 1229782937960972288
def w314 : Nat := 17216979896165728256
def w315 : Nat := 18441958926089912302
def w316 : Nat := 17216698429778886656
def w317 : Nat := 18374403899456662186
def w318 : Nat := 217017211338817536
def w319 : Nat := 66992066661580834
def w320 : Nat := 18374123533996261376
def w321 : Nat := 18374403896593350656
def w322 : Nat := 17216961134889585868
def w323 : Nat := 17433981653959635184
def w324 : Nat := 71495739284324094
def w325 : Nat := 17365582191177694974
def w326 : Nat := 18302063724580581424
def w327 : Nat := 15987178196928613580
def w328 : Nat := 11574427655439708400
def w329 : Nat := 18374403897166012962
def w330 : Nat := 18384537150946419234
def w331 : Nat := 18446744072513697976
def w332 : Nat := 9838263507123752140
def w333 : Nat := 18446688883379732480
def w334 : Nat := 18446689987186327552
def w335 : Nat := 14902075601342564874
def w336 : Nat := 17216923606038006988
def w337 : Nat := 13310591799915458608
def w338 : Nat := 17650732843816189952
def w339 : Nat := 17651002172625452284
def w340 : Nat := 18422255377067868072
def w341 : Nat := 70932776473854120
def w342 : Nat := 8391460048071569456
def w343 : Nat := 18302063726601742504
def w344 : Nat := 12369980805798100992
def w345 : Nat := 6052930259571987456
def w346 : Nat := 14699973487531969536
def w347 : Nat := 13527593556008217258
def w348 : Nat := 12153149034506231840
def w349 : Nat := 144680347966802570
def w350 : Nat := 3616990980998308386
def w351 : Nat := 92719754007636
def w352 : Nat := 18302908164439321088
def w353 : Nat := 71495735017341098
def w354 : Nat := 14902075605182770926
def w355 : Nat := 2459565876764095026
def w356 : Nat := 48977396202647214
def w357 : Nat := 12153149036662136992
def w358 : Nat := 18229723554993205488
def w359 : Nat := 6076574518331068496
def w360 : Nat := 18374403900804102906
def w361 : Nat := 1012762419665701386
def w362 : Nat := 2314885532974358688
def w363 : Nat := 17506321826949298938
def w364 : Nat := 18413248040372076424
def w365 : Nat := 8574984534393648896
def w366 : Nat := 18446744071705233544
def w367 : Nat := 8102099357864587376
def w368 : Nat := 15987178195783288968
def w369 : Nat := 14468034567615334600
def w370 : Nat := 17723342341202247680
def w371 : Nat := 15987159432502824140
def w372 : Nat := 9838338564826909900
def w373 : Nat := 14757395257822316680
def w374 : Nat := 17723342345244569840
def w375 : Nat := 3689348813882916864
def w376 : Nat := 17361376567808163840
def w377 : Nat := 4919281870686178508
def w378 : Nat := 18301784464964780032
def w379 : Nat := 18302063723772116992
def w380 : Nat := 15987215722916872192
def w381 : Nat := 18302063727814439152
def w382 : Nat := 2314885534321799408
def w383 : Nat := 18446744070256734770
def w384 : Nat := 3469659854
def w385 : Nat := 723401731681996494
def w386 : Nat := 6076759957906455804
def w387 : Nat := 17216923604892647424
def w388 : Nat := 18374403900837788924
def w389 : Nat := 12731870417345589296
def w390 : Nat := 8102099356786634800
def w391 : Nat := 3544668469048913968
def w392 : Nat := 12587190073825341102
def w393 : Nat := 6076481798644432896
def w394 : Nat := 1414812756
def w395 : Nat := 18229670572478745804
def w396 : Nat := 144680348505778858
def w397 : Nat := 18229723554386857164
def w398 : Nat := 12538212680541974016
def w399 : Nat := 48977393283367086
def w400 : Nat := 18446744072143151778
def w401 : Nat := 6727636072374730752
def w402 : Nat := 15987028075795709952
def w403 : Nat := 3472328299461538032
def w404 : Nat := 66992066670493866
def w405 : Nat := 17216698428347252736
def w406 : Nat := 144680345810897418
def w407 : Nat := 15046755948164042832
def w408 : Nat := 18085043209586540286
def w409 : Nat := 723401728448138766
def w410 : Nat := 1085102592318504960
def w411 : Nat := 2459528347070365696
def w412 : Nat := 2459565875921944576
def w413 : Nat := 4919131751843889152
def w414 : Nat := 14178673876263027908
def w415 : Nat := 9838301035402668714
def w416 : Nat := 14757451549668016128
def w417 : Nat := 13527612320434006698
def w418 : Nat := 9838263506551089834

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 434041037028460038
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w15,w17],[w11,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w2,w17],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12306]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w3,w6],[w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w1,w2],[w20,w3,w2],[w3,w21,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 120473128306213292
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[1,0,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(1,1,2),(2,3,0)]),(1,[(1,1,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(2,3,1)]),(0,[(3,0,2)]),(2,[(3,1,2)]),(2,[(1,0,1)]),(0,[(2,0,1)]),(1,[(1,0,2),(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,256]
def s4_QM : List Nat := [1,2,16,64,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,1,3,6,18,5,19,20,14,21,11,7,23,22,26],[16,8,24,25,27,28,29,31,4,30,15,10,9,12,13,32],[33,34,35,36,37,38,17]]
def s4_d_2 : List (List Nat) := [[w22,w23,w17],[w24,w22,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [9]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w15,w17,w25,w26],[w27,w15,w17,w25],[w3,w17,w25,w28],[w29,w3,w17,w25],[w3,w30,w17,w25],[w31,w17,w25,w32],[w22,w3,w17,w25],[w22,w17,w25,w32],[w22,w17,w25],[w3,w23,w17,w32],[w24,w3,w17,w32],[w2,w17,w33,w25],[w34,w2,w17,w25],[w24,w35,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 11 [2068686311063780]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 14 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w4,w2,w15,w25,w26],[w3,w15,w17,w25],[w3,w4,w15,w25,w32],[w3,w4,w2,w25,w28],[w29,w3,w4,w2,w25],[w3,w2,w17,w25,w26],[w36,w3,w4,w2,w25],[w3,w4,w2,w30,w25],[w37,w3,w2,w17,w25],[w3,w2,w17,w38,w25],[w27,w3,w2,w17,w25],[w3,w17,w25,w32],[w3,w2,w23,w17,w25],[w3,w2,w17,w25,w39],[w24,w3,w2,w17,w25],[w35,w3,w2,w17,w25],[w31,w4,w2,w25,w32],[w22,w3,w4,w2,w25],[w22,w4,w2,w25,w32],[w22,w4,w2,w25],[w3,w40,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 72 [4763585823544577541,13884662776875484584,13310309721114215362,11169326954532485556,5527531627687689910,12977979443492532267,279728]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w15,w25],[w3,w4,w2,w25,w26],[w37,w3,w4,w2,w25],[w3,w2,w17,w25],[w3,w4,w2,w25,w32],[w41,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 133 [12754318231234281698,2788638165674679069,12784336923986697765,85780749566544390,14173429600601899915,3128513669623738368,13740729556871812278,11703766578683561164,12754399777979418562,4233946806660127509,1012117006223407890,3]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 6 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 19 [16258302686106296801,45103876]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 8987605616029230
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,7,[3,0,1,4],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,7,[3,0,1,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,9,10,11,13,14,15,16,17,18,19,20],[0,4,6,7,8,12,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576]
def s5_QM : List Nat := [1,16,64,128,256,4096,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_7 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [110560]) s5_cfg (LevelN_nil true s5_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 2120889210996976
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,6,7,11,15,16,17,18],[0,1,2,3,8,9,10,12,13,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,32,64,128,2048,32768,65536,131072,262144]
def s6_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_7 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [122848]) s6_cfg (LevelN_nil true s6_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,3]]
def s7_d_1 : List (List Nat) := [[w43,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w14,w3,w4],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12801]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 503847896420845310
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s9_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,4,3]]
def s9_d_4 : List (List Nat) := [[w3,w4,w1,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [2]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 14 [2167322265482445362,480]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 30962719891783790
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64]
def s10_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2016]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 264027556895392682
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512]
def s11_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 16918030148870662856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 4335297039918830
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (281470681808895,4,[0,1,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(281470681808895,4,[0,1,3],false),(264913582878960,4,[0,1,3],false),(16557098929935,4,[0,1,3],false),(17294086455919964160,4,[0,1,4],false),(1080880403494997760,4,[0,1,4],false),(6148914691236517205,4,[1,2,3,4],false),(71777214294589695,4,[0,1,4,2],false),(14757395258967641292,4,[3,4,2,0],true),(3689348814741910323,4,[0,2,3,4],false),(12297829382473034410,4,[3,4,2,1],true),(361700864190383365,3,[1,4,3],false),(23925738098196565,3,[1,4,2],false),(217020518514230019,3,[0,4,3],false),(14355442858917939,3,[0,4,2],false)]
set_option maxRecDepth 16384 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(1,0,1)]),(3,[(0,0,2)]),(5,[(1,0,2)]),(5,[(1,1,2)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(3,[(2,0,2)]),(5,[(2,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2,3,5,6,7,9,10,13,14,16,17,18,19],[0,4,8,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,1024,8192,16384,65536,131072,262144,524288]
def s14_QM : List Nat := [1,16,256,2048,4096,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 24 24 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,5,7,1,0,9,2,8,13,11,4,17,12,15,10,25],[18,24,20,26,27,28,19,35,22,6,42,29,30,31,33,38],[39,21,53,16,32,37,40,41,43,44,34,23,14,55,61,36],[68,72,46,47,75,69,49,50,66,62]]
def s14_d_3 : List (List Nat) := [[w44,w2,w25,w45],[w44,w46,w0,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w1,w2,w25,w42,w45],[w44,w0,w2,w25,w42],[w46,w0,w1,w25,w42],[w44,w46,w3,w4,w25],[w3,w2,w25,w47,w48],[w49,w4,w2,w50,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 7 [194496364551019]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 6 = s14_d_4.length := rfl
def s14_d_5_0 : List (List Nat) := [[w3,w4,w2,w25,w42,w45],[w0,w1,w2,w25,w42],[w0,w3,w2,w25,w42,w48],[w46,w0,w3,w4,w25,w42],[w51,w4,w1,w2,w25,w42],[w44,w3,w4,w2,w25,w42],[w3,w4,w1,w25,w32,w42],[w46,w3,w4,w1,w25,w42],[w3,w4,w2,w25,w42,w52],[w13,w4,w2,w25,w42,w53],[w51,w20,w4,w2,w25,w42],[w46,w13,w3,w4,w25,w42],[w3,w4,w2,w25,w42,w47],[w54,w4,w2,w25,w42,w53],[w54,w3,w2,w25,w42,w48],[w54,w3,w4,w32,w42],[w3,w4,w2,w25,w42,w55],[w56,w4,w2,w25,w42,w53],[w51,w4,w2,w25,w53],[w3,w4,w2,w50,w42],[w57,w3,w2,w25,w42,w48],[w49,w4,w2,w25,w42,w53],[w3,w2,w58,w25,w42,w48],[w3,w2,w58,w42,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 6) (nx := s14_x_4) (decHints s14_P 128 [2675546379601511019,13081579347632268984,9419449428462469160,181059123066342167,12366902967930194859,12877773853395325104,4636474176032583857,8651010994279680515,887403428541675671,13597910421270723488,372492228607063751]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w59,w4,w2,w42,w53],[w51,w4,w60,w2,w25,w42],[w51,w61,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 6) (nx := s14_x_4) (decHints s14_P 11 [11365279721781276251,2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 27 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w3,w4,w2,w25,w42],[w3,w4,w1,w2,w25,w42],[w13,w3,w4,w2,w25,w42],[w54,w3,w4,w2,w25,w42],[w56,w3,w4,w2,w25,w42],[w3,w4,w2,w25,w42,w53],[w3,w2,w25,w42,w48],[w51,w3,w4,w2,w25,w42],[w51,w4,w2,w25,w42],[w3,w4,w25,w32,w42],[w46,w3,w4,w25,w42],[w62,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 27) (nx := s14_x_5) (decHints s14_P 376 [7712151734071832802,9491532460904370690,13059122027952806683,4842545344609434002,14468026833512198423,11242973841930391074,13275857696395944450,16362768376799211953,1309142646436155056,1250893674161291790,1022670137987265003,10144446653085992171,14518513044607536663,12691154038973128851,11846332151227952655,112996657904235572,14114384293061729794,6980685018993972574,710360759423852704,11593114517854227152,16211879702660452932,7395720906771277857,12718871933715557330,47253164974943759,13919361769815805446,2170120659712286229,16385008042854187491,14640246974195109903,10555982196645159405,309075124885608231,1126902915088]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 12 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 12) (nx := s14_x_6) (decHints s14_P 38 [13914348117832715115,6637813940304415755,4904083276500609809,13954613371964]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 550010496986777506
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,32,128,256,512,1024]
def s15_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [45024]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 1799778463527868666
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,4096]
def s16_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [36832]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 540440201747498880
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,256,512,1024]
def s17_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [49120]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12465028069888666876
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,256,512,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 9262356915991249034
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,128,32768]
def s19_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 243092125353222912
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,6,[3,0,4,2],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (13889313184910721216,5,[0,3,4],false) := mkSlice (w := 6) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (6148914691236517205,4,[4,1,2,3],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (281470681808895,4,[3,0,2,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (280375465148160,3,[1,2,0],true) := mkSlice (w := 8) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (723401728380766730,3,[4,3,1],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (361700864190383365,3,[4,3,1],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[3,1,2,4],false),(3689348814741910323,6,[3,0,4,2],false),(14757395258967641292,6,[0,2,3,4],false),(13889313184910721216,5,[0,3,4],false),(6148914691236517205,4,[4,1,2,3],false),(18374966859414961920,4,[4,1,2,0],true),(281470681808895,4,[3,0,2,1],false),(18446462603027742720,4,[2,3,1,0],true),(280375465148160,3,[1,2,0],true),(12249977906276641280,3,[4,1,2],true),(723401728380766730,3,[4,3,1],false),(361700864190383365,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[8,9,13,15,16,17,18,19,20,22,24,25],[0,1,2,3,4,5,6,7,10,11,12,14,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [256,512,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s20_QM : List Nat := [1,2,4,8,16,32,64,128,1024,2048,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 16 16 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,0,1,3,6,2,4,8,10,9,7,11,12,14,15,13],[16,17,18,19]]
def s20_d_5 : List (List Nat) := [[w63,w4,w2,w25,w42],[w64,w4,w2,w25,w42],[w3,w4,w65,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 19 [795894964659358598,8951808]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 3 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w3,w4,w2,w66,w25,w42],[w3,w4,w2,w25,w42,w67],[w62,w3,w4,w2,w25,w42],[w68,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 3) (nx := s20_x_5) (decHints s20_P 124 [12804115572133862171,1011695297416733985,99478343104376900,8432186697227482289,11664393610601148554,308271871804445024,2743083600406766256,12974316591672987216,1009848654547883155,4]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 4 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 4) (nx := s20_x_6) (decHints s20_P 19 [16309190468109939425,153362198388273]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 2234937772601514
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,7,[2,0,3,4],false) := mkSlice (w := 2) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,7,[2,0,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,12,13,14,15,16,17,18],[0,2,4,6,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,4096,8192,16384,32768,65536,131072,262144]
def s21_QM : List Nat := [1,4,16,64,256,512,1024,2048,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 273312176679878650
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,22,23,24,25],[0,2,16,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,4194304,8388608,16777216,33554432]
def s22_QM : List Nat := [1,4,65536,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [118752]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 623758066183571624
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,32,128,2048]
def s23_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 9845019008500271264
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [32,128,2048,32768]
def s24_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12316407014408104684
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12306273760625339080
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide +kernel)
def s26_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s26_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12306359522532325576
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,4,[3,0,2,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (281470681808895,4,[1,2,3,0],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[2,1,3,4],false),(3689348814741910323,4,[3,0,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,2,1,4],false),(281470681808895,4,[1,2,3,0],false),(18446462603027742720,4,[0,1,2,3],false),(5787213827046133840,3,[1,3,4],false),(3674993371882992384,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,9,10,16,17,18,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,4,16,32,256,512,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 8 8 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[4,1,3,0,2,8,5,10,9,7,6,11,12,13]]
def s27_d_3 : List (List Nat) := [[w3,w2,w69,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w3,w70,w2,w25,w42],[w3,w2,w69,w25,w42],[w3,w4,w71,w2,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 2 [85]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 3 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w3,w4,w1,w2,w25,w42],[w37,w3,w4,w2,w25,w42],[w16,w3,w4,w2,w25,w42],[w3,w4,w71,w2,w25,w42],[w3,w4,w2,w66,w25],[w62,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 3) (nx := s27_x_4) (decHints s27_P 17 [144801322523629589,2]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 6 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 6) (nx := s27_x_5) (decHints s27_P 42 [244182993894314835,2597171128667566401,610650313483268]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 273034893591184330
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,64,128,256,512]
def s28_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [45024]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 571965880182769648
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,256,512,1024]
def s29_QM : List Nat := [1,2,4,8,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2784]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 538086327740508842
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,24,28),(3,20,28),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,5,[2,3,0,4],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,5,[2,3,0,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,18,20,21,22,24,25,26],[0,2,4,6,8,10,12,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s30_QM : List Nat := [1,4,16,64,256,1024,4096,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2784]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 9867537350239750384
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,64,128,2048,32768]
def s31_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 9852733525679927536
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,4,[4,0,1,3],false) := mkSlice (w := 0) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,4,3],false),(6148914691236517205,4,[2,1,3,4],false),(1085102592571150095,4,[4,0,1,3],false),(17361641481138401520,4,[4,3,1,0],true),(71777214294589695,4,[0,2,4,1],false),(18374966859414961920,4,[0,1,2,4],false),(17361376567555522560,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s32_QM : List Nat := [1,2,4,8,256,512,1024,2048,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 7 7 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,5,4,6,3,2]]
def s32_d_5 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 12 [38917842800656]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 552262331160725418
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,256,512,1024]
def s33_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 17215832976402345184
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s34_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,1048576,16777216,268435456]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_4 : List (List Nat) := [[w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 3381691970726276846
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s35_B s8_B s8_L (by decide +kernel)
def s35_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s35_QM : List Nat := [1,16,256,4096,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def stop_T : Nat := 6057997022795071230
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,33,41),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,1,4,5,0],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,8,[3,5,2,1,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[0,2,5,4,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,4,5,1,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,4,3,1,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374686483949813760,7,[5,2,1,0],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462598732840960,7,[3,2,1,0],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681808895,7,[2,3,1,0,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,4,1,5,3],true) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294967295,6,[0,2,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,6,[3,5,1,0],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (16557098929935,6,[1,3,0,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1080880403494997760,6,[1,4,5,0],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16711935,6,[0,2,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (281470681743360,6,[2,3,1,0],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,5,[1,3,0],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080863910820577280,5,[1,5,0],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16557098926080,5,[1,3,0],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085086035219578880,5,[1,3,0],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,4,3,5,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,5,2,4,1],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3674993371882992384,5,[2,4,5,0],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,5,2,0],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71777214277877760,5,[0,2,4,1],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,4,3,0],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71776119061217280,4,[0,2,1],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (14355442855575552,4,[0,2,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4278190080,4,[0,2,1],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16711680,4,[0,2,1],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3689292519746568192,4,[2,3,0],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3674937296789962752,4,[2,5,0],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12297829382473034410,5,[4,5,1,3,2],true) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1095216660735,4,[0,2,1,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (14757395258967641292,4,[0,4,5,3],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (361700864190383365,4,[1,3,5,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,3,4],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,4,5,3],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (23925738098196565,4,[2,4,5,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (47851476196393130,4,[1,4,2,5],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (6124988953138320640,4,[5,2,1,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (93823560602965,4,[3,2,1,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (6148820867675914240,4,[3,5,2,1],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (868082074056920076,4,[0,4,5,3],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,4,3],true) := mkSlice (w := 36) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (280375465148160,4,[1,2,0,5],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (264913582878960,4,[5,0,1,3],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,4,1,5],true) := mkSlice (w := 12) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (67555025218437360,4,[1,4,0,5],true) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,4,5,3],true) := mkSlice (w := 6) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (56294136361779,4,[2,0,3,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (56294136348672,3,[2,0,3],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (264913582817280,3,[0,1,3],true) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (983055,3,[0,1,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (16492674420480,3,[1,0,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (64424509455,3,[0,1,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (6124895494649937920,3,[5,2,1],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (289360691352306692,3,[4,5,3],true) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (4629771061636907072,3,[4,5,3],true) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62 : SliceProp true stop_R stop_T (365072220245,3,[2,1,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63 : SliceProp true stop_R stop_T (56075093029632,3,[2,0,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64 : SliceProp true stop_R stop_T (13835269164735971328,3,[0,4,5],true) := mkSlice (w := 14) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65 : SliceProp true stop_R stop_T (864704322795998208,3,[0,4,5],true) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66 : SliceProp true stop_R stop_T (6148820866244280320,3,[3,2,1],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67 : SliceProp true stop_R stop_T (93823560581120,3,[3,2,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68 : SliceProp true stop_R stop_T (1426085120,3,[2,1,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69 : SliceProp true stop_R stop_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,8,[2,1,4,5,0],false),(18446462603027742720,8,[3,5,2,1,0],false),(71777214294589695,8,[0,2,5,4,1],false),(1085102592571150095,8,[3,4,5,1,0],false),(18446744069414584320,8,[2,4,3,1,0],false),(18374686483949813760,7,[5,2,1,0],false),(18446462598732840960,7,[3,2,1,0],false),(281470681808895,7,[2,3,1,0,5],false),(17361641481138401520,7,[0,4,1,5,3],true),(4294967295,6,[0,2,1,4],false),(1085086035472220160,6,[3,5,1,0],false),(16557098929935,6,[1,3,0,5],false),(1080880403494997760,6,[1,4,5,0],false),(16711935,6,[0,2,1,4],false),(4278255360,6,[0,2,1,4],false),(281470681743360,6,[2,3,1,0],false),(1085102592318504960,5,[1,3,0],false),(1080863910820577280,5,[1,5,0],false),(16557098926080,5,[1,3,0],false),(1085086035219578880,5,[1,3,0],false),(3689348814741910323,6,[2,4,3,5,0],false),(6148914691236517205,6,[3,5,2,4,1],false),(3674993371882992384,5,[2,4,5,0],false),(3689292520605548544,5,[3,5,2,0],false),(71777214277877760,5,[0,2,4,1],false),(3689348813882916864,5,[2,4,3,0],false),(71776119061217280,4,[0,2,1],false),(14355442855575552,4,[0,2,4],false),(4278190080,4,[0,2,1],false),(16711680,4,[0,2,1],false),(3689292519746568192,4,[2,3,0],false),(3674937296789962752,4,[2,5,0],false),(3342387,4,[0,2,4],false),(855651072,4,[0,2,4],false),(12297829382473034410,5,[4,5,1,3,2],true),(1095216660735,4,[0,2,1,5],false),(14757395258967641292,4,[0,4,5,3],true),(361700864190383365,4,[1,3,5,4],false),(723401728380766730,4,[1,5,3,4],true),(5787213827046133840,4,[1,4,5,3],true),(23925738098196565,4,[2,4,5,1],false),(47851476196393130,4,[1,4,2,5],true),(6124988953138320640,4,[5,2,1,4],false),(93823560602965,4,[3,2,1,5],false),(6148820867675914240,4,[3,5,2,1],false),(868082074056920076,4,[0,4,5,3],true),(17361641477096079360,4,[0,1,4,3],true),(280375465148160,4,[1,2,0,5],false),(264913582878960,4,[5,0,1,3],true),(17294086455919964160,4,[0,4,1,5],true),(67555025218437360,4,[1,4,0,5],true),(13889313184910721216,4,[0,4,5,3],true),(56294136361779,4,[2,0,3,5],false),(56294136348672,3,[2,0,3],false),(264913582817280,3,[0,1,3],true),(251662080,3,[0,1,4],false),(983055,3,[0,1,4],false),(16492674420480,3,[1,0,5],false),(64424509455,3,[0,1,5],false),(6124895494649937920,3,[5,2,1],false),(289360691352306692,3,[4,5,3],true),(4629771061636907072,3,[4,5,3],true),(365072220245,3,[2,1,5],false),(56075093029632,3,[2,0,5],false),(13835269164735971328,3,[0,4,5],true),(864704322795998208,3,[0,4,5],true),(6148820866244280320,3,[3,2,1],false),(93823560581120,3,[3,2,1],false),(1426085120,3,[2,1,4],false),(5570645,3,[2,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_59
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_60
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_61
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_62
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_63
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_64
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_65
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_66
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_67
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_68
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_69
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(64,[]),(65,[]),(66,[]),(67,[]),(68,[]),(69,[]),(3,[(3,3,4)]),(0,[(3,1,4)]),(2,[(2,0,4)]),(0,[(1,1,4)]),(2,[(2,0,4),(1,0,4)]),(1,[(3,3,4)]),(0,[(1,0,1)]),(0,[(1,0,1),(1,1,4)]),(4,[(3,3,4)]),(8,[(3,0,2)]),(3,[(0,3,4)]),(8,[(1,0,2)]),(41,[(1,0,2)]),(4,[(0,3,4),(1,5,0)]),(3,[(1,2,4),(0,3,4)]),(3,[(0,0,2),(0,3,4)]),(3,[(3,0,2),(0,3,4)]),(3,[(0,3,4),(3,5,0)]),(3,[(0,3,4),(3,5,2)]),(9,[(1,0,1)]),(11,[(0,0,2),(3,4,3)]),(3,[(1,3,4)]),(2,[(1,0,4)]),(4,[(1,3,4)]),(1,[(1,2,3)]),(2,[(1,1,4)]),(4,[(1,0,3)]),(5,[(1,1,2)]),(6,[(1,1,2)]),(2,[(1,0,4),(1,1,4)]),(4,[(1,3,4),(1,0,3)]),(1,[(1,3,4)]),(5,[(1,2,3)]),(6,[(1,2,3)]),(2,[(2,1,4)]),(2,[(1,0,4),(0,5,3)]),(7,[(1,2,3)]),(15,[(1,2,3),(2,4,1)]),(15,[(1,2,3)]),(8,[(1,0,2),(0,3,4)]),(4,[(0,3,4)]),(4,[(1,3,4),(2,5,2)]),(6,[(1,2,3),(2,4,0)]),(2,[(1,0,1)]),(13,[(1,0,1)]),(11,[(0,0,2)]),(3,[(0,0,2),(3,3,4)]),(2,[(3,0,3)]),(8,[(1,0,3)]),(0,[(1,3,4)]),(2,[(1,0,2)]),(18,[(0,0,2)]),(8,[(3,0,3)]),(3,[(2,2,4)]),(3,[(2,3,4)]),(2,[(1,1,4),(0,5,3)]),(10,[(0,2,3)]),(2,[(3,1,3)]),(8,[(0,3,4)]),(18,[(0,0,2),(1,3,1)]),(12,[(0,0,3)]),(8,[(2,3,4)]),(11,[(3,0,2),(3,4,3)]),(11,[(1,0,2)]),(1,[(1,3,4),(1,2,3)]),(5,[(1,2,3),(1,1,2)]),(5,[(3,2,3)]),(7,[(3,2,3)]),(11,[(3,0,2)]),(11,[(3,2,3),(1,0,2)]),(11,[(3,0,2),(3,2,3)]),(1,[(3,3,4),(2,1,4)]),(4,[(3,3,4),(1,0,3)]),(6,[(3,2,3),(1,1,2)]),(4,[(2,0,3),(1,3,4)]),(0,[(3,1,4),(2,0,1)]),(1,[(3,3,4),(2,2,3)]),(4,[(3,3,4),(2,0,3)]),(6,[(3,2,3),(2,1,2)]),(10,[(3,2,3)]),(18,[(3,0,2)]),(19,[(3,0,2)]),(6,[(3,2,3)]),(1,[(3,3,4),(1,3,4)]),(4,[(3,3,4),(1,3,4)]),(30,[(3,1,2)]),(5,[(3,2,3),(1,2,3)]),(45,[(0,2,3),(1,1,2)]),(66,[(3,0,2)]),(14,[(1,0,2)]),(45,[(1,1,2)]),(45,[(2,1,2)]),(67,[(3,0,2)]),(6,[(3,2,3),(1,2,3)]),(0,[(1,0,4),(2,5,1)]),(4,[(1,3,4),(1,0,4)]),(3,[(1,3,4),(0,5,2)]),(10,[(3,2,3),(1,2,3)]),(17,[(3,0,2),(1,0,2)]),(11,[(3,0,2),(1,0,2)]),(1,[(1,3,4),(1,2,4)]),(18,[(1,0,2),(2,3,1)]),(3,[(1,3,4),(0,0,2)]),(5,[(1,2,3),(1,1,3)]),(2,[(3,2,4)]),(3,[(3,2,3),(2,3,4)]),(2,[(2,0,1)]),(3,[(0,0,2),(2,3,4)]),(4,[(3,0,4)]),(1,[(3,2,4),(1,3,4)]),(2,[(1,0,4),(2,0,1)]),(4,[(3,0,4),(1,3,4)]),(5,[(3,1,3),(1,2,3)]),(6,[(1,2,3),(1,1,2)]),(2,[(0,0,3)]),(2,[(0,0,3),(1,0,4)]),(18,[(1,0,2)]),(27,[(0,0,2)]),(2,[(3,0,3),(1,1,4)]),(8,[(1,0,2),(1,0,1)]),(44,[(1,2,3)]),(8,[(3,0,1),(3,0,2)]),(14,[(3,0,3),(1,1,2)]),(6,[(1,2,3),(0,0,3)]),(4,[(2,3,4)]),(15,[(2,2,3)]),(8,[(1,0,2),(3,0,3)]),(18,[(2,0,2),(1,0,2)]),(28,[(1,0,2),(1,1,2)]),(33,[(0,0,2)]),(0,[(1,0,1),(1,3,4)]),(34,[(1,2,4),(0,5,0)]),(38,[(0,0,3),(0,1,2)]),(8,[(3,0,3),(1,5,1)]),(41,[(1,0,2),(0,4,1)]),(3,[(2,2,4),(3,5,3)]),(66,[(1,1,2)]),(8,[(1,0,2),(0,3,4),(3,0,3)]),(54,[(3,0,1)]),(32,[(0,1,2)]),(8,[(3,0,3),(0,3,4)]),(10,[(1,2,3)]),(19,[(1,0,2)]),(33,[(0,1,2)]),(8,[(2,2,3),(1,5,0)]),(2,[(3,2,4),(1,5,0)]),(17,[(1,0,2)]),(22,[(3,0,3)]),(19,[(0,0,2),(1,0,2)]),(64,[(3,0,2)]),(5,[(2,0,3),(1,2,3),(1,1,2)]),(5,[(2,0,3),(1,2,3)]),(1,[(1,2,3),(0,5,4)]),(4,[(1,0,3),(0,5,4)]),(6,[(1,1,2),(0,4,3)]),(3,[(0,2,3)]),(8,[(0,2,3)]),(17,[(1,0,2),(2,3,1)]),(43,[(1,1,2)]),(8,[(0,2,3),(1,5,1)]),(10,[(2,2,3),(3,4,2)]),(20,[(0,0,4)]),(23,[(0,2,3)]),(8,[(2,2,3)]),(18,[(3,0,2),(2,0,2)]),(10,[(2,2,3)]),(10,[(1,2,3),(2,4,3)]),(11,[(2,0,2),(0,0,3)]),(15,[(1,0,2),(2,4,3)]),(17,[(2,0,2)]),(18,[(2,0,2)]),(19,[(2,0,2)]),(23,[(2,2,3)]),(38,[(0,1,2)]),(22,[(2,0,3)]),(25,[(2,0,3)]),(41,[(2,0,3)]),(0,[(1,0,1),(2,5,4)]),(1,[(1,2,3),(2,5,4)]),(2,[(1,1,4),(2,5,0)]),(4,[(1,0,3),(2,5,4)]),(5,[(1,1,2),(2,4,3)]),(6,[(1,1,2),(2,4,3)]),(8,[(3,1,4)]),(27,[(3,0,1)]),(33,[(3,0,1)]),(2,[(2,3,4),(1,1,4)]),(12,[(0,0,2)]),(15,[(1,2,3),(0,4,1)]),(36,[(0,2,3),(1,4,1)]),(18,[(1,0,2),(0,3,1)]),(4,[(1,3,4),(0,5,2)]),(26,[(1,1,2)]),(32,[(0,0,2)]),(28,[(1,1,2)]),(1,[(1,2,3),(3,5,4)]),(64,[(1,0,1)]),(6,[(1,1,2),(3,4,3)]),(3,[(1,3,4),(0,5,0)]),(19,[(1,0,2),(2,3,1)]),(2,[(1,0,4),(1,1,4),(0,0,1)]),(42,[(1,1,2)]),(8,[(0,3,4),(3,0,2)]),(8,[(2,3,4),(3,0,2)]),(23,[(3,2,3)]),(27,[(0,0,1)]),(57,[(0,0,1)]),(8,[(3,1,4),(1,0,2)]),(8,[(0,3,4),(1,5,1)]),(33,[(0,0,1)]),(62,[(1,0,1)]),(39,[(1,1,3)]),(27,[(3,0,1),(0,1,2)]),(47,[(1,0,1),(2,4,2)]),(19,[(2,0,2),(1,0,2)]),(29,[(1,0,2),(1,1,2)]),(26,[(1,0,2),(1,1,2)]),(12,[(2,0,2)]),(15,[(1,2,3),(1,4,1)]),(19,[(1,0,2),(1,0,1)]),(0,[(1,1,4),(2,5,3)]),(12,[(3,0,3)]),(2,[(3,2,4),(2,1,4)]),(19,[(1,0,2),(0,3,1)]),(28,[(2,1,2)]),(2,[(2,3,4)]),(8,[(0,2,3),(0,3,4)]),(2,[(3,2,4),(1,0,4)]),(14,[(1,0,2),(0,4,3)]),(28,[(1,0,2)]),(4,[(1,3,4),(2,5,0)]),(2,[(1,0,4),(0,0,1)]),(27,[(2,0,2)]),(8,[(3,0,3),(3,5,1)]),(0,[(3,1,4),(1,5,3)]),(3,[(3,3,4),(3,5,2)]),(51,[(1,1,2)]),(51,[(2,1,2)]),(2,[(1,0,1),(2,0,4)]),(0,[(3,1,4),(1,3,4)]),(3,[(3,3,4),(2,2,4)]),(10,[(3,2,3),(2,2,3)]),(8,[(0,2,3),(1,5,0)]),(19,[(3,0,2),(1,0,1)]),(4,[(2,3,4),(1,5,0)]),(0,[(2,1,4)]),(8,[(3,0,2),(1,1,4)]),(19,[(2,0,2),(1,0,1)]),(8,[(3,0,3),(3,5,2)]),(18,[(3,0,2),(0,0,2)]),(20,[(1,0,4)]),(2,[(1,0,1),(2,5,4)]),(14,[(1,0,1)]),(23,[(1,2,3)]),(2,[(3,2,4),(1,0,1)]),(38,[(2,0,1)]),(2,[(2,0,1),(1,5,4)]),(2,[(3,2,4),(2,0,1)]),(0,[(2,0,1),(1,3,4)]),(67,[(1,1,2)]),(4,[(3,0,4),(1,5,3)]),(32,[(2,1,2)]),(12,[(2,2,3)]),(8,[(1,0,4),(1,0,3)]),(8,[(2,3,4),(3,0,3)]),(22,[(0,0,3)]),(0,[(1,0,1),(0,5,4)]),(2,[(1,1,4),(0,5,0)]),(8,[(1,0,1)]),(15,[(2,1,2),(1,4,2)]),(18,[(1,0,1)]),(6,[(1,1,2),(1,4,0)]),(30,[(1,0,1)]),(3,[(0,2,3),(1,5,4)]),(15,[(2,1,2),(2,0,2)]),(8,[(1,0,1),(1,1,4)]),(60,[(1,0,2)]),(8,[(1,1,4)]),(15,[(2,1,2),(1,0,2)]),(0,[(1,0,1),(2,5,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,6,17,20,25,28,33,37,42,49,52,58,62],[0,8,16,18,19,21,22,24,26,29,30,34,38,41,45,53])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,16,64,131072,1048576,33554432,268435456,8589934592,137438953472,4398046511104,562949953421312,4503599627370496,288230376151711744,4611686018427387904]
def stop_QM : List Nat := [1,256,65536,262144,524288,2097152,4194304,16777216,67108864,536870912,1073741824,17179869184,274877906944,2199023255552,35184372088832,9007199254740992]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 350 350 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[32,20,23,22,18,25,27,30,38,21,13,36,45,34,64,31],[39,11,60,6,41,15,8,33,51,12,19,4,37,10,7,28],[14,3,43,82,66,17,46,54,1,186,48,40,55,103,52,68],[9,5,183,44,133,171,155,0,53,204,42,67,2,24,26,93],[81,108,197,102,65,107,62,101,61,150,73,209,238,134,78,190],[199,114,91,106,135,92,70,100,35,112,122,206,128,226,240,198],[99,96,212,72,79,223,139,138,121,50,63,77,98,71,187,58],[131,29,75,109,242,312,94,149,97,95,59,225,118,271,196,123],[105,260,111,258,132,224,201,151,233,228,172,125,116,124,47,217],[57,89,231,214,76,211,239,248,74,241,350,353,251,137,56,358],[458,320,49,247,355,372,378,261,154,352,356,357,380,426,435,448],[293,153,296,250,249,396,166,195,354,366,410,425,436,161,235,80],[113,259,360,361,362,364,365,377,379,381,393,264,395,416,418,280],[429,446,476,141,136,222,343,351,370,373,374,376,383,400,404,417],[422,428,167,440,443,457,459,460,462,504,527,205,557,329,337,104],[219,359,368,382,208,388,391,398,399,405,406,409,419,420,421,430],[432,434,437,438,441,442,447,452,455,467,468]]
def stop_d_2 : List (List Nat) := [[w72,w27,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w74,w1,w17,w75],[w74,w76,w17,w77],[w74,w1,w17,w78],[w79,w80,w74,w1],[w72,w9,w17,w81],[w27,w1,w73,w77],[w72,w27,w17,w81],[w72,w27,w82,w83],[w27,w82,w1,w78],[w72,w84,w27,w42],[w85,w72,w27,w83],[w72,w3,w86,w17],[w72,w3,w73,w17],[w3,w82,w87,w17],[w72,w3,w88,w17],[w89,w72,w3,w17],[w72,w9,w17,w90],[w72,w27,w83,w91],[w72,w92,w27,w83],[w27,w93,w83,w94],[w72,w27,w83,w94],[w95,w72,w27,w83],[w72,w27,w83,w96],[w97,w72,w27,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 9 [17721716949717675871,814926329487]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w72,w27,w98,w42],[w72,w27,w99,w42],[w3,w87,w100,w17],[w27,w1,w94,w78],[w72,w3,w101,w94],[w72,w102,w3,w101],[w72,w103,w104,w17],[w105,w72,w104,w17],[w3,w17,w106,w107],[w108,w4,w78,w109],[w27,w110,w78,w109],[w111,w112,w4,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [932242511439]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ stop_d_3_1)
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 stop_l_3_1)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 36 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w105,w72,w13,w17,w109],[w105,w72,w13,w16,w109],[w105,w72,w13,w82,w2],[w72,w113,w1,w2,w42],[w72,w13,w114,w2,w42],[w115,w74,w1,w17,w77],[w74,w76,w17,w25,w109],[w116,w74,w1,w17,w77],[w74,w1,w117,w25,w42],[w74,w1,w98,w25,w42],[w1,w17,w106,w77],[w118,w1,w17,w78],[w119,w120,w17,w25,w42],[w121,w1,w17,w25,w122],[w74,w1,w123,w25,w122],[w124,w74,w1,w25,w122],[w74,w1,w123,w25,w42],[w74,w76,w17,w25,w42],[w44,w74,w125,w17,w25],[w79,w74,w125,w1,w25],[w62,w74,w1,w83,w17],[w79,w80,w118,w1,w17],[w72,w9,w17,w42,w109],[w9,w1,w17,w77,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 38 [18203538647972417759,2228697827468176841,17024976505330760135,15771269921250480109,13764967161932890622,226428661]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w72,w9,w82,w17,w42],[w85,w72,w9,w17,w42],[w27,w1,w73,w25,w109],[w27,w1,w17,w77,w81],[w27,w82,w1,w83,w77],[w72,w27,w82,w17,w42],[w85,w72,w27,w17,w42],[w126,w127,w27,w4,w109],[w126,w27,w4,w77,w109],[w72,w27,w4,w83,w109],[w27,w4,w1,w78,w109],[w72,w104,w3,w17,w42],[w72,w3,w82,w125,w17],[w72,w3,w82,w83,w17],[w3,w82,w1,w17,w78],[w72,w3,w1,w17,w81],[w128,w72,w3,w17,w42],[w105,w72,w3,w82,w17],[w72,w3,w17,w81],[w3,w129,w125,w130,w17],[w3,w4,w87,w17,w109],[w72,w3,w130,w17,w42],[w72,w3,w131,w17,w42],[w3,w100,w1,w2,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 55 [8040895039455939967,576301786779813881,4269965566627254156,2265579373056290943,14833044112119151972,13657442267784103678,13670947606421662678,18147694218564795775,4181274333929320]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w72,w27,w2,w83,w109],[w95,w72,w27,w2,w42],[w27,w9,w133,w42,w109],[w72,w134,w17,w42,w109],[w72,w9,w17,w42,w135],[w136,w9,w17,w42,w109],[w136,w9,w17,w42,w135],[w9,w1,w17,w77,w90],[w72,w137,w9,w17,w42],[w138,w139,w1,w17,w25],[w140,w139,w1,w17,w25],[w9,w125,w93,w17,w109],[w141,w72,w9,w17,w42],[w72,w9,w125,w17,w109],[w44,w72,w9,w17,w109],[w72,w9,w100,w17,w42],[w9,w93,w100,w17,w42],[w9,w93,w83,w17,w109],[w9,w93,w94,w17,w42],[w72,w9,w17,w142,w109],[w72,w143,w9,w17,w109],[w105,w72,w9,w17,w109],[w144,w72,w9,w17,w109],[w72,w9,w83,w17,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 11 [2256862739117375103,261603286074101]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w145,w72,w9,w17,w109],[w72,w9,w94,w17,w42],[w95,w72,w9,w17,w42],[w72,w9,w17,w42,w96],[w97,w72,w9,w17,w42],[w146,w1,w17,w77,w42],[w147,w9,w17,w42,w109],[w27,w3,w133,w83,w109],[w141,w148,w27,w83,w109],[w141,w148,w27,w83,w42],[w141,w148,w27,w83],[w141,w126,w27,w25],[w27,w93,w83,w109],[w72,w27,w83,w109],[w27,w1,w78,w109],[w27,w133,w83,w109],[w27,w93,w83,w17,w109],[w27,w93,w94,w17,w42],[w72,w27,w83,w17,w109],[w72,w27,w83,w42,w109],[w145,w72,w27,w17,w109],[w72,w149,w27,w42,w109],[w72,w27,w94,w17,w42],[w95,w72,w27,w17,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 54 [12952031297844205501,1115693669688390903,4255599539554153399,13898035598515183341,17112552004953837050,14343908657584854799,1665764590884429308,18045850852268047775,15514098866187753]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w72,w27,w17,w42,w96],[w97,w72,w27,w17,w42],[w27,w1,w98,w77,w42],[w27,w133,w83,w42,w109],[w3,w150,w151,w100,w17],[w3,w1,w17,w132,w109],[w72,w3,w117,w17,w42],[w148,w152,w117,w17,w42],[w141,w148,w120,w17,w42],[w79,w80,w3,w100,w17],[w79,w3,w151,w100,w17],[w3,w151,w125,w114,w17],[w72,w3,w125,w94,w17],[w3,w153,w125,w154,w17],[w72,w3,w100,w83,w17],[w3,w100,w1,w17,w78],[w145,w72,w3,w100,w17],[w3,w100,w1,w17,w132],[w3,w151,w155,w100,w17],[w3,w156,w100,w83,w17],[w120,w1,w117,w25,w42],[w72,w126,w3,w17,w109],[w3,w17,w157,w78,w109],[w72,w3,w17,w78,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 33 [16859068936870326205,215854844190850975,15991511501165604236,12638506687245823469,14997513558051078896,41214]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w72,w3,w83,w158,w109],[w72,w159,w3,w83,w109],[w160,w72,w3,w17,w109],[w72,w3,w83,w94,w17],[w3,w1,w78,w158,w109],[w159,w3,w1,w78,w109],[w9,w1,w17,w78,w109],[w27,w1,w17,w78,w109],[w3,w87,w1,w17,w109],[w3,w1,w94,w17,w78],[w72,w161,w3,w17,w42],[w44,w72,w3,w94,w17],[w162,w72,w3,w17,w42],[w105,w72,w3,w94,w17],[w144,w72,w3,w94,w17],[w145,w72,w3,w94,w17],[w163,w161,w1,w17,w25],[w164,w3,w154,w17,w42],[w72,w3,w155,w17,w109],[w145,w72,w118,w1,w17],[w72,w3,w154,w17,w42],[w72,w3,w114,w17,w42],[w72,w165,w17,w42,w109],[w72,w3,w166,w17,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 33 [15969744134952840685,14996829524113350366,17080744769800358142,7999226972228934799,2112388793083]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w72,w3,w101,w17,w109],[w72,w3,w101,w109],[w167,w72,w3,w17,w109],[w145,w72,w118,w3,w17],[w168,w72,w3,w17,w42],[w72,w3,w98,w17,w42],[w72,w3,w4,w88,w2],[w103,w104,w1,w17,w77],[w72,w104,w17,w42],[w82,w1,w17,w78],[w105,w72,w82,w1,w17],[w72,w1,w17,w81],[w72,w4,w169,w83,w109],[w72,w103,w104,w4,w2],[w105,w72,w104,w4,w2],[w13,w27,w4,w78,w109],[w74,w3,w4,w17,w75],[w170,w3,w17,w106,w77],[w74,w3,w4,w17,w78],[w137,w7,w38,w25,w90],[w137,w3,w171,w17,w25],[w137,w172,w7,w38,w25],[w27,w3,w82,w4,w78],[w4,w83,w173,w174,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 68 [16055592013979676653,15843556899776166875,10310981977659477499,2214952927195479342,16053887735321934651,1005480302288529658,17118427816723230681,18311563349851237328,18214544711284219671,18244054571536953333,1191105627]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w175,w3,w83,w173,w109],[w3,w4,w173,w78,w109],[w176,w177,w4,w83,w109],[w176,w3,w83,w178,w109],[w176,w3,w4,w78,w109],[w27,w83,w174,w178,w109],[w27,w4,w174,w78,w109],[w177,w175,w27,w83,w109],[w177,w27,w4,w78,w109],[w27,w3,w178,w78,w109],[w175,w27,w3,w78,w109],[w27,w4,w78,w179,w109],[w180,w27,w4,w78,w109],[w3,w4,w181,w17,w78],[w3,w82,w4,w38,w78],[w182,w3,w82,w17,w78],[w3,w183,w17,w78,w109],[w184,w3,w4,w78,w109],[w185,w4,w38,w78,w109],[w3,w110,w17,w78,w109],[w186,w3,w4,w78,w109],[w112,w4,w38,w78,w109],[w182,w3,w94,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 36) (nx := stop_x_3) (decHints stop_P 36 [14766720217634286573,2157699132638031325,16132173986998897672,12658212244180386897,17609107459900186097,62290363844354077]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ stop_d_4_7)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 stop_l_4_7)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 191 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w148,w3,w125,w187,w109],[w72,w3,w187,w42,w109],[w188,w189,w3,w2,w42,w109],[w188,w3,w2,w42,w109],[w72,w3,w2,w187,w42,w109],[w190,w191,w1,w17,w25,w42],[w72,w13,w3,w17,w42,w109],[w72,w13,w16,w3,w42,w109],[w72,w3,w2,w5,w42,w109],[w72,w13,w17,w42,w109],[w72,w13,w16,w42,w109],[w72,w13,w82,w2,w42],[w105,w72,w13,w4,w2,w109],[w72,w13,w191,w2,w42],[w72,w13,w125,w2,w109],[w72,w13,w100,w2,w42],[w13,w151,w1,w2,w42,w192],[w44,w72,w13,w2,w109],[w72,w13,w1,w2,w42,w96],[w97,w72,w13,w1,w2,w42],[w105,w72,w13,w2,w109],[w144,w72,w13,w2,w109],[w72,w13,w2,w42,w193],[w72,w10,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 101 [7407014462224304162,4268111440855303680,459432288198212541,17320953790315965599,18203538642448399846,12817357690644402150,4295197225747913513,12950398952168719606,13479186783974485859,10439078668783235321,13381884283639935230,255834960825]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w72,w11,w3,w17,w42,w109],[w194,w72,w4,w2,w42,w109],[w195,w4,w151,w1,w2,w192],[w190,w137,w1,w17,w25,w42],[w196,w1,w83,w25,w109],[w197,w3,w1,w17,w25,w109],[w9,w198,w1,w17,w25,w109],[w9,w1,w17,w25,w122,w109],[w3,w1,w17,w106,w25,w109],[w120,w1,w17,w25,w42,w109],[w119,w1,w17,w25,w42,w109],[w115,w74,w1,w17,w25,w109],[w116,w74,w1,w17,w25,w109],[w74,w125,w1,w17,w25,w109],[w44,w74,w1,w17,w25,w109],[w141,w74,w1,w17,w25,w42],[w74,w1,w17,w77,w42],[w74,w1,w17,w25,w42,w96],[w199,w74,w1,w17,w25,w42],[w1,w17,w106,w25,w109],[w126,w118,w1,w17,w25,w109],[w118,w1,w83,w17,w77],[w120,w1,w17,w25,w42],[w74,w1,w17,w25,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 161 [8872668179875260687,17360451941821037614,15189322045616819824,3398187741069738030,17302819844550425780,2256857265442160450,8024161380355221701,574093435196720900,18162446413362626679,7779317446188450015,15794102043804890544,17006143945371156163,15987007868773345730,5749813520121195757,14904614897198019324,67571508967143678,17211313906032558303,17144337954628355953,614952658549706733,616061545276452638,193964272]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w74,w198,w1,w17,w25,w42],[w74,w198,w1,w17,w25],[w74,w1,w17,w25,w42,w122],[w120,w74,w1,w17,w25,w42],[w119,w74,w1,w17,w25,w42],[w119,w1,w17,w25,w42],[w115,w74,w1,w17,w25,w42],[w74,w1,w17,w25,w42,w200],[w116,w74,w1,w17,w25,w42],[w201,w74,w1,w17,w25,w42],[w74,w202,w1,w17,w42],[w148,w74,w1,w17,w42],[w74,w125,w1,w17,w25,w42],[w74,w125,w1,w17,w25],[w44,w74,w1,w17,w25,w42],[w44,w74,w1,w17,w25],[w74,w1,w17,w42,w67],[w62,w74,w1,w17,w42],[w118,w202,w1,w83,w17,w42],[w79,w118,w125,w1,w17,w25],[w118,w125,w1,w17,w203],[w118,w1,w17,w106,w25,w42],[w126,w118,w1,w17,w25,w42],[w72,w9,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 158 [9763183438297575287,12685712365475889160,17927677759914226428,9925685671888424600,9236615328791545336,9800660497672921567,13312649844406137056,15050849205142685836,17431336684363910330,9855493465578125435,9781690860046371592,19685859095752588,13096189495911575599,14749442908931162876,17307291555551250632,10103577211863791195,13763264410813156236,1048409581820883701,4430616755830758471,2937225586342703]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w72,w3,w82,w2,w17,w42],[w204,w9,w1,w17,w42,w109],[w9,w1,w17,w25,w81,w109],[w205,w9,w1,w17,w25,w109],[w9,w82,w1,w17,w77,w42],[w9,w1,w17,w206,w42,w109],[w85,w9,w1,w17,w77,w42],[w72,w9,w4,w17,w42,w109],[w27,w207,w17,w25,w42,w109],[w208,w27,w1,w83,w25,w109],[w104,w27,w17,w25,w42,w109],[w27,w1,w17,w25,w81,w109],[w205,w27,w1,w17,w25,w109],[w27,w82,w1,w83,w25,w109],[w27,w82,w1,w17,w77,w42],[w84,w27,w1,w25,w42],[w85,w27,w1,w17,w77,w42],[w126,w27,w4,w25,w42,w109],[w126,w27,w4,w83,w25,w109],[w126,w27,w4,w25,w109],[w127,w27,w4,w1,w83,w109],[w27,w4,w1,w83,w77,w109],[w72,w27,w4,w17,w42,w109],[w104,w3,w1,w17,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 94 [45304143422748943,16108267146696658591,12715665056631863153,14479265263253409829,17343272065034815247,18271043176703422320,2164861502476718518,17705637055662853947,13190774320168111984,4753284474274048243,4290794714301168443,10085547168967331643,9212381000932127151,1996841754499825]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w3,w82,w125,w1,w17,w77],[w3,w82,w1,w83,w17,w77],[w72,w3,w82,w1,w17,w42],[w72,w3,w82,w17,w42],[w103,w104,w3,w1,w17,w25],[w84,w3,w202,w1,w42],[w3,w82,w202,w125,w17],[w3,w129,w130,w1,w17,w42],[w3,w125,w130,w17,w25],[w209,w1,w131,w17,w25,w42],[w3,w4,w202,w210,w109],[w72,w3,w4,w125,w17,w109],[w3,w125,w100,w17,w25],[w3,w4,w100,w210,w25],[w126,w127,w3,w4,w17,w109],[w72,w3,w4,w83,w17,w109],[w3,w4,w1,w17,w78,w109],[w85,w72,w3,w1,w17,w42],[w211,w72,w3,w17,w42,w109],[w105,w72,w3,w4,w17,w109],[w85,w72,w3,w17,w42],[w3,w151,w125,w100,w2,w17],[w72,w3,w100,w2,w17,w42],[w3,w151,w100,w1,w2,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 185 [13197831638591836663,17546551135775471347,17690666745814972075,13792306779322656797,13679964926744513499,17755584328863766205,13136801256636758045,2464396207452808439,5641748869899307787,3613662659914435339,4887725768549005555,12890622335065520372,4268020756894495920,12731872029478912479,805705300547225795,10334613169770269175,15109360958780340702,15954276625197571578,14609585940054794220,140772295272882942,17728065534353264084,7550502733784793077,18139931596375621390,13667789063987884511,1129292974217295439,14163450]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w72,w212,w3,w17,w42,w109],[w213,w72,w3,w17,w42,w109],[w214,w72,w3,w2,w42,w109],[w72,w9,w2,w17,w42,w109],[w72,w27,w2,w17,w42,w109],[w72,w3,w2,w94,w17,w42],[w215,w27,w9,w1,w42,w109],[w9,w1,w17,w216,w42,w109],[w72,w9,w3,w17,w42,w109],[w9,w3,w133,w17,w42,w109],[w134,w125,w17,w25,w109],[w134,w1,w17,w77,w42,w109],[w217,w137,w1,w17,w25,w42],[w137,w1,w17,w25,w42,w135],[w9,w1,w17,w77,w42,w135],[w9,w1,w17,w218,w42,w109],[w9,w1,w17,w218,w42,w135],[w219,w9,w1,w17,w42,w135],[w9,w1,w17,w25,w90,w109],[w172,w9,w1,w17,w25,w109],[w137,w9,w1,w17,w77,w42],[w137,w9,w1,w17,w25,w90],[w137,w172,w9,w1,w17,w25],[w139,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 68 [17946757614463219983,3097026355909148560,802250897810809020,4295291311449127691,14132028147626483184,257231855867072011,4317809358833316783,16107124462423370736,13596590478192408465,13304295]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w137,w125,w1,w17,w25,w42],[w137,w125,w1,w17,w25],[w44,w137,w1,w17,w25],[w9,w151,w1,w17,w42,w109],[w9,w1,w17,w220,w42,w109],[w148,w9,w125,w17,w42,w109],[w148,w9,w125,w17,w109],[w141,w148,w9,w17,w42,w109],[w141,w148,w9,w17,w42],[w80,w9,w1,w17,w42,w109],[w44,w9,w125,w17,w25,w109],[w62,w9,w125,w1,w17,w109],[w80,w9,w125,w1,w17,w109],[w9,w125,w1,w17,w77,w109],[w44,w9,w1,w17,w77,w109],[w141,w9,w100,w17,w25,w42],[w9,w100,w1,w17,w77,w42],[w9,w151,w100,w1,w17,w42],[w62,w9,w100,w1,w17,w42],[w9,w1,w17,w221,w42,w109],[w141,w9,w1,w17,w77,w42],[w141,w139,w1,w17,w25,w42],[w141,w9,w1,w17,w221,w42],[w9,w93,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 111 [2265343551196033227,16696021981803008501,13238051690387296752,18209213340420293367,13296794540862851905,4269969276547303351,829986915201534795,12729126038537178747,557522474984505091,17343564182292282171,11236708956728139841,8078887905524122079,16087697422856354239,2157462944118148241,17865963271745560537,64937742087936]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w9,w1,w17,w25,w42,w222],[w9,w1,w17,w25,w42,w223],[w9,w93,w1,w17,w42,w109],[w9,w93,w17,w42,w109],[w72,w9,w17,w25,w42,w109],[w9,w1,w17,w25,w142,w109],[w143,w9,w1,w17,w25,w109],[w9,w17,w77,w157,w42,w109],[w72,w9,w1,w17,w42,w109],[w72,w9,w17,w77,w42,w109],[w72,w9,w17,w42,w109],[w9,w1,w17,w77,w142,w109],[w143,w9,w1,w17,w77,w109],[w9,w1,w17,w77,w42,w96],[w97,w9,w1,w17,w77,w42],[w9,w133,w17,w42,w109],[w146,w1,w17,w25,w42,w109],[w9,w1,w17,w224,w42,w109],[w9,w1,w17,w225,w42,w109],[w27,w3,w1,w83,w226,w109],[w215,w27,w3,w1,w83,w109],[w27,w3,w227,w17,w42,w109],[w27,w3,w133,w17,w42,w109],[w27,w150,w1,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 99 [2158384261846081008,4752457629370953705,16069674778008161520,16406616683587960721,2157251838056795648,1116849955425869753,4264048819567195311,10511133094168809343,8799459379942325234,337491241710690783,2879780363572310943,2157263476169618095,14001533962857414842,12649622599293159935,824431064869630898,16731207785451323]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w27,w202,w1,w83,w42,w109],[w27,w202,w1,w83,w109],[w148,w27,w125,w17,w42,w109],[w148,w27,w125,w17,w109],[w141,w148,w27,w17,w42,w109],[w141,w148,w27,w17,w42],[w148,w27,w1,w83,w42,w109],[w148,w27,w1,w83,w109],[w44,w27,w125,w17,w25,w109],[w44,w27,w1,w83,w25,w109],[w44,w27,w1,w210,w25,w109],[w27,w1,w210,w25,w109],[w141,w27,w100,w17,w25,w42],[w27,w100,w1,w83,w25,w109],[w27,w100,w1,w83,w25,w42],[w27,w100,w1,w83,w25],[w141,w27,w1,w83,w25],[w126,w27,w1,w25,w42,w109],[w62,w27,w1,w83,w109],[w126,w27,w1,w83,w25,w109],[w126,w27,w1,w25,w109],[w27,w1,w83,w226,w109],[w127,w27,w1,w83,w109],[w27,w1,w83,w77,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 206 [4254559468369300299,14560664459115490797,4290817400316933048,12762629258217228411,4290889139652136459,17345749254201915515,13024076629785180701,15038574282683784692,17501186840350405566,17504685730171309900,1102831583556133442,8139046550408065975,15524962171359063484,16191494888960784318,12733663449280598961,2159211099343778035,8139048853242252059,17433104439102082827,1147697686461168492,14766531282589515479,1112661459333859087,12949008962597868471,13749966710569689271,13601684199992008179,15253945990511656131,17144375234757115614,1129292963164655564,18144672491923927287,16649553830220905584,242609]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w215,w27,w1,w83,w109],[w27,w93,w17,w42,w109],[w72,w27,w17,w42,w109],[w27,w1,w17,w77,w42,w96],[w97,w27,w1,w17,w77,w42],[w27,w133,w17,w42,w109],[w27,w1,w98,w25,w42,w109],[w3,w150,w100,w17,w25],[w3,w7,w151,w17,w42,w109],[w3,w7,w100,w17,w77,w42],[w3,w7,w151,w100,w17,w42],[w72,w3,w7,w17,w42,w109],[w3,w202,w125,w100,w17,w42],[w3,w202,w125,w100,w17],[w3,w202,w125,w94,w17,w42],[w3,w202,w1,w210,w109],[w141,w148,w3,w17,w42],[w202,w1,w83,w17,w228,w109],[w229,w3,w1,w83,w17,w109],[w3,w151,w1,w83,w17,w109],[w145,w3,w151,w1,w17,w109],[w3,w125,w17,w220,w109],[w3,w1,w83,w17,w220,w109],[w95,w3,w1,w17,w220,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 191 [4556300804395310651,14685046221134083960,4255492667129741816,17784660012913626252,16103497864535068173,12031587147349281809,11310982916266036413,16126015848961602431,17771077118015962545,17802655621321097072,9003190294602070826,12733856222567676731,2160268489023078087,17748453163665210156,8891807548857435814,14660268696396333287,17632920159000411020,17560859563609783220,7275089169800228161,14698565058671030502,4895607098064964603,18073207897776763967,5443934144915520541,12499961525687848076,15327080856368745645,17927157772174675678,691403155725]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w148,w3,w125,w100,w17],[w141,w148,w3,w125,w17],[w148,w3,w125,w94,w17],[w95,w148,w3,w125,w17],[w148,w3,w125,w100,w17,w42],[w148,w3,w17,w230,w109],[w141,w44,w148,w3,w17],[w141,w231,w3,w17,w42],[w141,w72,w3,w17,w42],[w141,w148,w152,w17,w42],[w141,w148,w3,w117,w17,w42],[w141,w148,w3,w83,w17],[w141,w145,w148,w3,w17],[w3,w1,w83,w17,w232,w109],[w148,w1,w83,w17,w228,w109],[w148,w161,w3,w17,w42],[w148,w3,w125,w94,w17,w42],[w95,w233,w3,w1,w17,w42],[w95,w148,w234,w1,w17,w42],[w3,w151,w125,w100,w17,w42],[w231,w3,w125,w100,w17,w42],[w235,w125,w1,w17,w25,w109],[w125,w236,w100,w17,w25],[w125,w236,w1,w94,w17,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 249 [5425565946603616140,8867107745451729080,16192613831032900363,4825756223814989777,9848593574540413707,795865744117837179,12733487865648382183,6970106327316389760,12731878116955798412,13621994175527369919,4268282129030712843,7550502505352510909,18126139180783030030,13131329776298545023,13969998600612505804,18143872377165335397,13667789064097939935,13464311557804391631,13599424719722363603,12731878159619767475,13635700154913583287,1012111162798230395,12487168896894020845,819670786208714571,15459866892859354894,1041509549830727882,12653976060743340534,14143325847444852215,21999604216]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w79,w80,w3,w1,w17,w109],[w79,w3,w125,w100,w17,w25],[w79,w3,w100,w17,w25],[w3,w125,w100,w17,w203],[w80,w3,w125,w100,w17],[w80,w3,w125,w1,w94,w17],[w3,w125,w100,w17,w77],[w215,w3,w125,w100,w17],[w3,w125,w100,w114,w17,w25],[w3,w151,w125,w100,w17],[w231,w3,w125,w100,w17],[w3,w125,w1,w94,w17,w77],[w3,w125,w154,w17,w25],[w72,w3,w125,w17,w109],[w3,w100,w1,w210,w25],[w3,w100,w1,w83,w17,w77],[w72,w3,w100,w17,w42],[w3,w133,w100,w17,w42],[w237,w3,w151,w1,w17,w42],[w3,w151,w1,w17,w42,w192],[w3,w151,w100,w1,w83,w17],[w145,w3,w151,w100,w1,w17],[w100,w1,w83,w17,w228,w25],[w127,w3,w100,w1,w83,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 198 [8286006948824741807,2157426191253753836,9026405026901998476,4430792120759202743,10108549078285544523,14899930584869468359,14466885509244535016,4268136844743655112,16772583191575571191,12649639639406901200,2273224840387187194,3409779912376935669,8896814262832575412,13471478987761956642,1048295530729475131,15053504786962964413,13462789452830088698,809501655479094903,14627351698200083211,7389290747017413087,13667593469849080287,4824397221949590256,1037229623105270831,18208033422454604847,15122854580931525661,15122937872550675184,248437937]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w3,w155,w100,w17,w25],[w209,w1,w117,w17,w25,w42],[w126,w1,w17,w25,w53,w109],[w3,w1,w17,w228,w226,w109],[w126,w1,w17,w228,w25,w109],[w238,w3,w1,w83,w25,w109],[w126,w127,w3,w1,w17,w109],[w239,w126,w1,w17,w25,w109],[w126,w3,w1,w17,w77,w109],[w3,w240,w83,w17,w109],[w3,w156,w1,w83,w17,w109],[w3,w156,w83,w17,w109],[w72,w3,w83,w17,w25,w109],[w3,w1,w17,w25,w78,w109],[w159,w3,w1,w83,w25,w109],[w3,w83,w17,w77,w157,w109],[w72,w3,w1,w83,w17,w109],[w72,w3,w83,w17,w77,w109],[w72,w3,w83,w17,w109],[w3,w1,w17,w77,w78,w109],[w3,w1,w17,w78,w109],[w159,w3,w1,w83,w77,w109],[w3,w133,w83,w17,w109],[w161,w3,w1,w17,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 179 [12741210140942251901,7740453682859023859,15285108493725906079,15285072271046003166,17627024065237941982,5425463453313612611,2282268175036566475,17126535298528496340,14694662434825649836,1008488367412072671,18433213405422686045,16059515025360749085,11599826437337378042,7862716320714845677,15122996545348686303,12483117158529687256,12532864297521950701,11599533073891179965,15123084245324140461,15925005161201475061,10366474897773273053,16052105599829069505,4896573071757008714,16117571579202617823,1143330318600499489,4304629769051303280,139646209973657403,16084693185238612795,12906721]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w72,w3,w1,w94,w17,w42],[w72,w3,w94,w17,w42],[w161,w152,w1,w17,w25,w42],[w161,w1,w17,w25,w42,w53],[w3,w153,w154,w1,w17,w42],[w72,w241,w3,w17,w42,w109],[w44,w72,w3,w17,w109],[w145,w72,w3,w1,w17,w109],[w95,w72,w3,w1,w17,w42],[w72,w3,w1,w17,w42,w96],[w97,w72,w3,w1,w17,w42],[w214,w72,w3,w17,w42,w109],[w242,w72,w3,w17,w42,w109],[w105,w72,w3,w17,w109],[w144,w72,w3,w17,w109],[w231,w72,w3,w17,w42],[w145,w72,w3,w17,w109],[w95,w72,w3,w17,w42],[w72,w3,w17,w42,w96],[w97,w72,w3,w17,w42],[w72,w43,w2,w42,w109],[w72,w3,w243,w2,w42,w109],[w244,w72,w3,w2,w42,w109],[w16,w3,w129,w130,w1,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 227 [2170160452789465094,5628923260720520688,15902737474803206336,2159988252207377371,4826820635778741342,12519346139071127030,12470112830400400390,14740808848751050157,13672117157728144344,15974160254922973663,1134253355734886603,7773740437571681642,13667788996645727488,13865136144542305376,16005224468591463384,2087639177323392429,15768195068492295564,16275989390703712459,13658341216940186591,7549840387399945868,10104735663766885296,16992347337323658173,14941531600563460816,16275935519684942810,7768725200379276245,13680561246772903341,7129725690860907965,7358527393674333966,434103812099856012,13667693338127024301,1134253711610933887,1322969387264987]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w211,w72,w16,w3,w42,w109],[w72,w104,w3,w4,w2,w42],[w72,w3,w82,w4,w125,w2],[w105,w72,w3,w82,w4,w2],[w103,w104,w3,w4,w202,w2],[w3,w4,w129,w125,w130,w2],[w148,w3,w125,w130,w2],[w148,w3,w2,w245,w42],[w3,w4,w151,w125,w2,w192],[w3,w4,w151,w125,w114,w2],[w72,w3,w2,w246,w42,w109],[w214,w72,w4,w2,w42,w109],[w103,w104,w1,w17,w25,w109],[w104,w1,w17,w77,w42],[w82,w125,w1,w17,w77],[w82,w1,w83,w17,w77],[w72,w82,w1,w17,w42],[w103,w104,w1,w17,w25],[w72,w4,w83,w17,w109],[w4,w1,w17,w78,w109],[w105,w72,w4,w1,w17,w109],[w214,w72,w4,w17,w42,w109],[w72,w4,w169,w17,w42,w109],[w103,w104,w4,w1,w2,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 187 [17559959220663008614,18333959598089822177,13462583863512353723,15788335024459067827,2950463221586189083,4268061555481190219,4280173620962390495,8337959405885529590,8336417524477813286,15984189721892714299,4556292557721357517,15253946552118885235,17302791796584342461,17753224073080307485,13145758769888350954,15196190133823978851,2467210832408460251,12866750042201453199,4304662442143887844,4300301283484220731,15985122109449441038,17068041700837809626,143499596469276589,2440703457627283935,8859107485272765950,53794651129191927]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w72,w104,w4,w2,w42],[w105,w72,w82,w4,w1,w2],[w103,w104,w4,w202,w2],[w4,w129,w125,w130,w2],[w4,w151,w125,w1,w2,w192],[w72,w4,w125,w100,w2],[w4,w151,w125,w114,w1,w2],[w105,w72,w4,w100,w2],[w72,w4,w247,w2,w109],[w248,w198,w4,w2,w5,w25],[w13,w209,w17,w25,w42,w109],[w27,w4,w83,w249,w25,w109],[w127,w13,w27,w4,w83,w109],[w13,w27,w4,w83,w77,w109],[w13,w3,w4,w17,w78,w109],[w250,w251,w3,w4,w17,w25],[w13,w252,w234,w4,w17,w25],[w13,w4,w17,w78,w109],[w215,w27,w3,w253,w42,w109],[w145,w254,w3,w253,w25],[w20,w3,w17,w228,w226,w109],[w20,w3,w17,w78,w109],[w255,w10,w3,w256,w17,w25],[w257,w4,w258,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 123 [2287580064120631775,17428714427114453982,2160357691557279334,5413972491489931215,11203182631733371454,1095494079412941751,18018797628561512442,18076923198583844177,16117734483248001565,13583972548040784673,17302624035108942303,18289153129892450152,15988049774920661032,17138043615130275871,2223935960786076145,15471748079470673199,5608177657943285453,16069405174315013341,2097299870841961777,225070]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w257,w82,w7,w25,w42],[w259,w3,w260,w261,w17,w25],[w11,w4,w181,w17,w77,w42],[w3,w4,w17,w262,w67],[w115,w74,w3,w4,w17,w77],[w27,w3,w4,w106,w25,w109],[w170,w3,w17,w106,w25,w109],[w3,w4,w17,w106,w77],[w118,w3,w4,w17,w78],[w74,w236,w17,w25,w42],[w137,w3,w7,w17,w77,w42],[w137,w3,w7,w17,w25,w90],[w137,w172,w3,w7,w17,w25],[w9,w4,w181,w17,w77,w42],[w9,w4,w263,w181,w17,w42],[w9,w264,w4,w25,w42],[w9,w265,w152,w4,w17,w25],[w9,w4,w266,w25,w42],[w27,w4,w181,w83,w25,w109],[w27,w3,w82,w4,w83,w77],[w27,w267,w83,w25,w109],[w268,w27,w4,w226,w109],[w127,w27,w3,w269,w83,w109],[w127,w27,w3,w270,w83,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 148 [1017210008641461211,5906241335312233327,16071652469789290980,17648961514252992241,14996838256890216221,16069393501669945582,14612433392483041265,143504199702675961,16069107417706516511,2272330031919329282,140912319097007824,1004491887538602143,131170496219574524,5192167168069010143,14446289920283834500,15342932136160693452,5623659125770532606,14971005192257813436,18216149200431424767,14001450408569957170,3979738316]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w176,w3,w4,w83,w25,w109],[w27,w4,w83,w25,w174,w109],[w175,w27,w3,w83,w25,w109],[w27,w3,w4,w25,w78,w109],[w3,w4,w83,w77,w173,w109],[w176,w3,w4,w83,w77,w109],[w27,w4,w83,w77,w174,w109],[w177,w27,w4,w83,w77,w109],[w27,w3,w83,w77,w178,w109],[w175,w27,w3,w83,w77,w109],[w27,w3,w4,w77,w78,w109],[w27,w3,w4,w78,w109],[w3,w4,w181,w83,w17,w77],[w3,w82,w4,w17,w78],[w3,w4,w271,w263,w17,w42],[w120,w265,w3,w4,w17,w25],[w120,w152,w7,w17,w25,w42],[w120,w265,w152,w4,w17,w25],[w272,w4,w17,w228,w226,w109],[w273,w4,w17,w228,w226,w109],[w185,w3,w4,w17,w78,w109],[w3,w4,w17,w78,w179,w109],[w180,w3,w4,w17,w78,w109],[w112,w3,w4,w17,w78,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 141 [16135814359539207947,13187348263075763458,17943150076548217530,206885160197529645,16122022161013407451,16153845627220981762,18365357135849128671,15925536930282860026,11542153011723841022,17140750742175346091,17141542609562238895,15420852155761062132,584903742017428158,17371192925464949135,18364765722836279597,13916065949619101513,15209464293901004156,15985511346173898989,15946758109691719165,9332092429541905119,16085568433679770638,2253790891317515794,15929563866061680112,16069113958369522847,2253297210596645138,3405844813271084528,276058479865342]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w182,w3,w4,w17,w78,w109],[w182,w3,w17,w78,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 191) (nx := stop_x_4) (decHints stop_P 33 [3314040814559317551,4917730672679968593,4917893260514686015,4896608094180884238,18292516536599335391,3650183087389]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)))) ++ (((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ (stop_d_5_12 ++ stop_d_5_13))) ++ ((stop_d_5_14 ++ stop_d_5_15) ++ (stop_d_5_16 ++ (stop_d_5_17 ++ stop_d_5_18)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 (LevelN_append stop_l_5_12 stop_l_5_13))) (LevelN_append (LevelN_append stop_l_5_14 stop_l_5_15) (LevelN_append stop_l_5_16 (LevelN_append stop_l_5_17 stop_l_5_18)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 434 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w3,w4,w125,w187,w25,w109],[w3,w202,w1,w187,w42,w109],[w148,w3,w1,w187,w42,w109],[w3,w125,w1,w187,w25,w109],[w44,w3,w1,w187,w25,w109],[w3,w100,w1,w187,w25,w42],[w141,w3,w1,w187,w25,w42],[w3,w1,w187,w77,w42,w109],[w215,w3,w1,w187,w42,w109],[w274,w3,w1,w17,w25,w42],[w274,w3,w4,w125,w2,w25],[w274,w4,w125,w1,w2,w25],[w274,w3,w4,w2,w83,w25],[w274,w3,w4,w83,w17,w25],[w189,w3,w17,w25,w42,w109],[w16,w189,w3,w25,w42,w109],[w3,w253,w1,w25,w42,w109],[w189,w3,w202,w2,w42,w109],[w148,w189,w3,w2,w42,w109],[w189,w3,w125,w2,w25,w109],[w44,w189,w3,w2,w25,w109],[w189,w3,w100,w2,w25,w42],[w141,w189,w3,w2,w25,w42],[w215,w189,w3,w1,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 432 [9288475544066469416,3696063470034662012,1036432864837859196,3675187037059571848,5425700607515016376,14066925440353076939,13479142799697267591,10212037650300151843,12745220279016850616,9664250159482472588,17765686802592986744,7070904364125851593,12913283746482058547,3841586222669385843,8878314893151525649,8843582244529746146,2644940949484107554,8872790952000562354,12957758491488690919,16310663952321523943,1034717730179495344,6582870835393406844,12957106039783367634,4641921721086055604,2536936555048295237,1059449136285336403,1202957337324704852,16321576527395405905,231481639580001537,3523541555821371919,7833084333602517558,13022075557392856699,17994610838206592951,8884365261091824128,12706062435526162315,2184545232032235804,504670765034465206,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w275,w189,w3,w2,w42,w109],[w276,w189,w3,w2,w42,w109],[w277,w189,w3,w2,w25,w42],[w278,w189,w3,w2,w25,w42],[w189,w3,w2,w77,w42,w109],[w215,w189,w3,w2,w42,w109],[w148,w0,w3,w125,w2,w109],[w3,w1,w2,w279,w42,w109],[w72,w0,w3,w2,w42,w109],[w280,w3,w1,w2,w42,w109],[w189,w4,w125,w2,w25,w109],[w3,w4,w2,w15,w279,w42,w109],[w280,w3,w4,w2,w15,w42,w109],[w281,w3,w4,w83,w25,w109],[w190,w4,w191,w1,w2,w25,w42],[w3,w191,w1,w17,w25,w42],[w3,w4,w191,w125,w2,w25],[w13,w190,w1,w17,w25,w42,w109],[w13,w190,w4,w100,w2,w25,w42],[w13,w118,w1,w17,w25,w42],[w13,w118,w4,w125,w2,w25],[w13,w3,w1,w17,w77,w42,w109],[w13,w16,w3,w1,w77,w42,w109],[w72,w13,w3,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 330 [2375122068890068531,13171704320723411718,914477089414683495,16606596351057219703,363754455590954737,1108135600845889766,2442271258298364706,17891453269728998578,12877115945768602613,5798859987777643314,11170887073038427662,7827212132544468635,2375101453584502542,16294292973648088883,8842730889746166193,15048624030841168555,3183125039300721599,8345700467844295852,7833322670145811634,2164917633234053487,73492935456022534,17346933426199989006,14387729891968355220,1948664095711939255,17472977113379012415,16725901496580190870,1175917753621938273,17927424690251739360,8629656317453715469,11207128266297227042,17003041351402224795,17323577580245253893,80773110]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w13,w198,w1,w2,w25,w109],[w148,w13,w3,w125,w2,w109],[w72,w13,w3,w2,w42,w109],[w13,w3,w133,w2,w42,w109],[w191,w1,w17,w25,w42],[w13,w1,w17,w77,w42,w109],[w13,w16,w1,w77,w42,w109],[w13,w205,w1,w2,w25,w109],[w13,w82,w1,w2,w77,w42],[w72,w13,w4,w2,w42,w109],[w282,w191,w1,w2,w25,w42],[w283,w13,w1,w2,w25,w109],[w13,w191,w1,w2,w77,w42],[w13,w191,w1,w2,w25,w284],[w283,w13,w191,w1,w2,w25],[w13,w1,w2,w220,w42,w109],[w148,w13,w125,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 480 [558503301347310711,12876042787273510064,9820973422609021364,13780763190255816475,3167141835789612210,11172692700849717035,17352602939186453350,15686267122373496240,7353544421737028016,16128431644644847629,18245038807094129663,8016208651485969723,6968440886536770846,16168451183873558016,435454394885696688,3677021377467452256,7184279689663822651,1031340204817867702,13209961653359557478,6941845499046736819,2184279301624390582,3637788171547402790,4255393557585650190,3691605301178642659,7185039367295955766,11186486417879709839,11184179689396172301,3344502423144293302,8715510256303279712,209005024658809782,2997083729009071501,1953291808894822855,8936052822923251068,5899887090162190192,376911542325426974,16175963250942337083,16157702681847071664,1048505343256495984,15033261619264282658,8938715689754093512,14640650160949489888,13383958162934086451,5418677116884071945,13150400185975413518,13381523027692067620,1953300775005436340,16118655861668438456,13266340754809221792,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w141,w148,w13,w2,w42,w109],[w80,w13,w125,w1,w2,w109],[w13,w125,w1,w2,w77,w109],[w13,w100,w1,w2,w77,w42],[w13,w151,w100,w1,w2,w42],[w285,w13,w100,w1,w2,w25,w42],[w72,w13,w1,w2,w42,w109],[w72,w13,w2,w42,w109],[w13,w133,w2,w42,w109],[w3,w4,w125,w286,w25,w109],[w20,w3,w125,w17,w25,w109],[w20,w1,w2,w83,w25,w109],[w253,w1,w17,w25,w42,w109],[w20,w125,w1,w17,w25,w109],[w20,w1,w83,w17,w25,w109],[w10,w1,w2,w77,w42,w109],[w72,w4,w2,w15,w42,w109],[w72,w11,w3,w4,w2,w42,w109],[w72,w11,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 438 [12751526950272892086,14656625678363380582,13150245496495389878,11173004732794990825,13479123811753228046,12173768257390571753,3521848251428581019,16184700904498987127,10347879965839263600,13380449538284129803,4157556009472101561,11185704584927404187,16122213333913505691,476092447705382753,1109744838718126015,15689872259281041849,4255064234925694459,6967333447183186701,17562648446722140783,3918243827710365584,17632929357239664595,6801478550462260979,12876327120204378594,8690596303394354870,3324984400639209998,15573012880901059111,12830324002651420595,1016418284689674789,3798633130142145355,383405273847919571,2356792227172911877,12829385609775821648,15218983313741389344,796698089144508595,824733923443155175,4399511825751427886,16839490841027758923,17992928411401316851,1006731397346270074,4268175950193007498,12951965067429657014,702033345197095641,15015237075825512550,8583287202294852016,12949708868795698678,11597822506762476387,1004553062019654576,11382249]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w287,w3,w1,w17,w25,w42],[w118,w195,w1,w17,w25,w42],[w195,w4,w151,w100,w1,w2,w42],[w231,w195,w4,w100,w1,w2,w42],[w190,w3,w4,w100,w17,w25,w42],[w288,w3,w1,w17,w25,w42,w109],[w190,w9,w1,w17,w25,w42,w109],[w190,w3,w1,w94,w17,w25,w42],[w288,w4,w1,w17,w25,w42,w109],[w190,w4,w202,w1,w17,w42,w109],[w190,w4,w100,w1,w17,w25,w42],[w190,w4,w1,w94,w17,w25,w42],[w231,w190,w4,w100,w1,w2,w42],[w289,w125,w1,w2,w25,w109],[w118,w1,w17,w25,w42],[w196,w1,w2,w25,w42,w109],[w196,w1,w17,w25,w42,w109],[w290,w125,w1,w17,w25,w109],[w290,w1,w83,w17,w25,w109],[w9,w1,w17,w25,w42,w291],[w3,w1,w292,w17,w25,w42],[w198,w3,w1,w17,w25,w109],[w74,w3,w1,w17,w25,w42,w109],[w118,w9,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 420 [16166530690272256087,14629581338629748593,14659317235294366587,8684541967541106439,457976053682529719,8703062762583340008,5726129061212778598,13988381425797481656,13668670736274524207,12990572650683122163,12961293559854614540,14651629797343710000,2795604317694910246,9579187253616369612,4409951190452948027,5860000580869230203,432454756489838596,9712872440798906119,6590933349318559608,13237681158412003190,12745322187460430597,2307340410018465207,8920229773433310722,8030188275630801019,16198040875845399995,8135888495298355697,16699009579363055543,8635601603612590832,8898369280071286471,17039166554110647163,6590371745225248459,3816900802127583191,17895966318539578459,6559502045635185729,6090008558496892136,3732315283697141621,12745328239136147920,801086375813908150,13261020648783137733,6559985506061949957,5771361337829231500,147441669]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w118,w3,w1,w83,w17,w25,w109],[w118,w3,w4,w125,w17,w25],[w74,w3,w1,w17,w25,w42],[w118,w9,w1,w17,w25,w42],[w118,w3,w1,w83,w17,w25,w42],[w118,w3,w1,w293,w25,w42],[w118,w1,w2,w17,w77,w42],[w74,w1,w17,w25,w42,w109],[w118,w7,w1,w17,w25,w42,w109],[w118,w125,w1,w17,w25,w109],[w118,w1,w83,w17,w25,w109],[w118,w1,w17,w77,w42],[w118,w1,w294,w25,w42],[w118,w1,w295,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 449 [5758979057410162500,2901705038441592251,8867173910220616322,5902067661641825864,13296229050755366747,9635551513022566021,71139194952738907,9634580982686297947,8600587471158150584,6557514578670816047,16454846496394675640,16148424684696571056,14372593898581505361,10107264473996512007,8727817958556824800,10127479282789968064,17005730145109018197,17327330252487195407,17444726073257484058,1009737993723979805,774399362375654556,11255885275150138376,1009737993957262159,13543133767240114379,11959805905451123167,8703707332931291116,8900100083903793166,17927911744226716791,2273207918372289970,16773577474249268869,10370666191512676307,5692813877100596943,3453319861068215731,5175764027038433787,5759116476314020983,16056941261237207795,14123364527474809335,506092448391319048,2163450257650192887,471906506054066316,8538118419054581278,9790997115980248688,11249433214398357534,5859430277698002011,8102081309565849093,8613253794280630272,8603484355083372168,118]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w152,w1,w17,w25,w42],[w118,w296,w1,w25,w42],[w118,w1,w17,w25,w122],[w118,w198,w1,w17,w25,w42],[w118,w198,w1,w17,w25],[w74,w4,w1,w2,w25,w42],[w74,w4,w1,w17,w25,w42],[w297,w118,w1,w17,w25,w42],[w118,w4,w125,w1,w17,w25,w42],[w118,w4,w125,w1,w17,w25],[w44,w118,w4,w1,w17,w25],[w118,w4,w1,w83,w17,w25,w42],[w298,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 391 [2891842156060704993,2892687013547886622,3594468656919814907,16752832063083655710,2163902413278223873,8246338080202457291,9033672754000167424,614592368718250472,4676714917770263838,9729981918378778756,14655891156797421400,3395305864685423792,507982071616493531,16202813329501093134,4826503390386142849,914758620948777728,5728720427859083566,9225778526492798979,8867878465912487183,12716808584800821371,12686359205683857543,8680040059642055863,1537811051350285176,8627964532310802756,16094554129346783099,8560071295624215680,4774985975254362126,8897843459037573352,5906321071828156648,9809454032344901772,8624649451950027303,68724457681418360,535004455497598341,2199973460963307009,12920578858076123616,247162488960245]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w118,w74,w1,w17,w25,w42],[w118,w74,w1,w25,w42],[w74,w1,w17,w25,w42],[w118,w7,w1,w17,w25,w42],[w118,w202,w1,w17,w42],[w148,w118,w1,w17,w42],[w118,w125,w1,w17,w25,w42],[w118,w125,w1,w17,w25],[w44,w118,w1,w17,w25],[w118,w1,w83,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 383 [16186772692769179056,15572869921527940529,432492387080388352,14628228920029949792,12686530869170659464,13970199638810824204,14627760312583848425,2159628299811025120,17351185319144316713,9779445507049832250,935830323493537883,18199573359721707504,6572142514315778333,16072944510501761871,12103344868489478033,16743126101785871432,16752114849463126880,7349989796568008112,617520150162048611,16719445417204829022,14629869519824955895,916424747945943243,17055188739230055603,12739499175294257920,4825533131039607996,17866034964210939259,7435261959214690792,14703831020812942127,13488148768759529704,14379005668005230551,10057065246059563208,14172682323572063534,13314865972523956424,8682111631913105607,14373457528289197435,5660940050032718456,8902626407827214815,17532428618724025410,12896954172711112448,16080660126787710200,14678065128624291024,3401613779269267214,9040931940596151732]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w299,w4,w1,w25,w42],[w300,w118,w1,w2,w25,w42],[w118,w1,w293,w25,w42],[w118,w301,w1,w2,w25,w42],[w297,w118,w202,w1,w2,w42],[w118,w4,w125,w1,w2,w203],[w9,w4,w1,w2,w77,w42,w109],[w85,w27,w1,w2,w25,w42],[w3,w82,w1,w2,w17,w77,w42],[w3,w4,w100,w2,w83,w25],[w126,w3,w4,w2,w25,w109],[w161,w3,w4,w2,w25,w42],[w72,w3,w4,w2,w17,w42,w109],[w9,w302,w1,w17,w25,w42,w109],[w208,w9,w1,w17,w25,w42,w109],[w9,w82,w1,w17,w25,w42,w109],[w9,w82,w1,w17,w25,w42],[w85,w9,w1,w17,w25,w42,w109],[w85,w9,w1,w17,w25,w42],[w9,w4,w1,w17,w77,w42,w109],[w27,w302,w1,w17,w25,w42,w109],[w208,w27,w1,w17,w25,w42,w109],[w27,w82,w1,w17,w25,w42,w109],[w27,w82,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 447 [576494295463133664,5827881119726488478,11013990266824930640,14630840260051865681,1546841943684138511,432455378399136437,7858600324690347783,14400108142424535264,8536403457366949991,34636826768254720,1041940601241563255,12683456164077226757,17514277265699034996,8863338108391803696,5448118923270245243,2268859405183986603,3409780960757534677,12752804031222462971,8136234380364985871,17802583353871318787,12760684815722421104,10444816152964489661,2236334030399159099,8867054819569497161,12731692755682293263,13670636240388603312,8939237757874979761,1985469293471272589,11320654230435081869,868983192820620315,13835534899743866894,4292201178360450252,7393568751187726139,17730143559267757997,17704065879231191973,16069670668296979172,13213415151099246753,7148914081598738823,825830777059877437,16203734984529672031,795907739306629880,6880245135875372719,13238154336878850231,232783051441092528,3208170007236899455,1102526151252296624,17317754204086726695,4032638231730655068,12731991467960140175,4405150881839545104,10662218291456555327,4556248178095077695,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w85,w27,w1,w17,w25,w42,w109],[w85,w27,w1,w17,w25,w42],[w27,w4,w1,w83,w25,w42,w109],[w27,w4,w1,w83,w25,w109],[w27,w4,w1,w17,w77,w42,w109],[w303,w1,w17,w25,w42,w109],[w300,w3,w1,w17,w25,w42,w109],[w297,w3,w100,w17,w25,w42],[w304,w1,w17,w25,w42,w109],[w104,w3,w1,w17,w25,w42,w109],[w205,w3,w1,w17,w25,w109],[w3,w82,w125,w1,w17,w25,w109],[w3,w82,w1,w83,w17,w25,w109],[w3,w82,w1,w17,w77,w42],[w104,w3,w1,w17,w25,w42],[w84,w3,w1,w17,w25,w42],[w84,w3,w1,w25,w42],[w3,w82,w202,w1,w17,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 432 [8138210961187387483,834283624352942287,827274283698927935,2453217096884490062,4542999655632801547,827417648603033849,5414095358168619822,2157425496748160843,12934069003050748922,836817061791101168,12915086758424329262,12817170378053848755,5788570671819889404,4641846411366151856,13912555084555901765,18122397727094481762,19159355428487088,2475672548791487239,1019981073132572757,1392495420367375952,5774565065424710097,11323942644833169887,6255228238904299058,5784099898901857541,2256856981756907061,12989823108075149778,17832908656427624944,17812944725550823437,17560575631890629564,14112906787320620568,4843937453901942270,5088817018963490404,7932565622606947444,16190688199794690827,801131525333720625,8902165721198506466,12961561702184992948,4903045750222287031,16375726009924980235,8912039738058415649,2171267098306391532,3729507380369436897,4049617749283881502,806341275989969806,5408272443682046431,78953679]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w3,w82,w125,w1,w17,w25],[w3,w82,w125,w17,w25],[w3,w130,w1,w17,w25,w42],[w3,w1,w131,w17,w25,w42],[w85,w3,w202,w1,w17,w42],[w85,w3,w125,w1,w17,w25],[w3,w4,w202,w125,w17,w42,w109],[w3,w4,w202,w125,w17,w109],[w44,w3,w4,w202,w17,w109],[w148,w3,w4,w125,w17,w109],[w141,w148,w3,w4,w17,w42],[w3,w4,w125,w100,w17,w25,w42],[w4,w125,w236,w1,w17,w25,w109],[w80,w3,w4,w125,w1,w17,w109],[w3,w4,w125,w100,w17,w25],[w3,w4,w125,w1,w17,w77,w109],[w3,w125,w1,w17,w25,w109],[w3,w4,w125,w94,w17,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 426 [1018346443393000066,811726219610468875,2462989389868872715,13236273607885467176,13250749143131111908,795748498293002724,16078047542611657183,15922625677152626369,12988579285779396536,18157158758619482944,805643519227212561,802219285911122099,16071955262346251022,12835453216053995201,3508837032288048319,2504928330813322059,13020820540011634866,809253235498909872,13605150125338966303,2164889140190130356,796656865486052939,12734071865119130079,2157475669107324084,12892466850306931552,12732996336662563630,17908476716190576820,5407498289464167249,841236393895856910,3523560271881758219,13816118743267172534,12733377506435624892,2164930380873317328,14630925304604964213,5905542095125030774,17632669894037451300,8439608128381939741,17040278533704208882,9025411917330218251,4255351046131093003,4274466107162610635,17527917929398060859,8866192446842019754,13313541757409042920,833716445823153846,16191488228165250941,12731879336320452528,532417222690739]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w3,w4,w1,w210,w25,w109],[w44,w3,w4,w100,w17,w25],[w3,w100,w1,w17,w25,w42],[w3,w4,w100,w83,w17,w25,w42],[w3,w4,w100,w83,w17,w25],[w145,w3,w4,w100,w17,w25],[w4,w1,w17,w228,w25,w42,w109],[w4,w1,w83,w17,w228,w25,w109],[w126,w3,w4,w83,w17,w25,w109],[w126,w3,w4,w17,w25,w109],[w127,w3,w4,w1,w83,w17,w109],[w3,w4,w1,w83,w17,w77,w109],[w3,w4,w155,w17,w25,w109],[w145,w3,w4,w202,w17,w109],[w161,w3,w4,w17,w25,w42],[w234,w4,w1,w17,w25,w42],[w3,w4,w154,w17,w25,w42],[w72,w3,w4,w1,w17,w42,w109],[w72,w3,w4,w17,w42,w109],[w3,w202,w1,w2,w83,w109],[w3,w1,w2,w17,w220,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 468 [8907411076055960354,2355957795307539357,805144268605010443,13459220651177618589,5137392698549521092,13239158722969553780,863327124393604988,12727168127620593659,6158403158752432387,9010518683309572272,17008776889757644143,2268422279722218507,2165084067689335664,17360448264107728876,827730713959402241,12770812097813590759,7713304763197469648,3173678881483906830,11352153931828374715,809961966464351133,12979141221229997213,12733840950732698558,836837250266347440,3403507586267397199,11361723913625400062,8337290969461075819,5177960538561949499,13970134135915348447,13178107725444547069,802215909013107168,13222215230987641419,5407428195612029412,3407829686171667246,12746313618474402750,12739781746481630720,1249891080598499328,6221820018045305876,1041585542976198486,8577962101439353014,8337927029615050932,2158490819989224294,2159691414132928508,12694729446815299085,7779676945107053422,15902737204713746662,15473641363683041771,3251019377136236139,1980183473731411446,1081417754035035099,809291895547998651,13668914943346219787,1129650335614275825,41210]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w148,w3,w125,w2,w17,w109],[w141,w148,w3,w2,w17,w42],[w148,w3,w1,w2,w83,w109],[w3,w125,w100,w2,w17,w25],[w3,w100,w1,w2,w17,w77,w42],[w3,w151,w100,w1,w2,w17,w42],[w3,w100,w1,w2,w83,w25],[w126,w3,w1,w2,w25,w109],[w72,w3,w1,w2,w17,w42,w109],[w72,w3,w2,w17,w42,w109],[w3,w133,w2,w17,w42,w109],[w137,w3,w1,w17,w25,w42],[w27,w9,w1,w25,w42,w109],[w37,w9,w1,w17,w25,w42,w109],[w9,w1,w17,w25,w42,w53,w109],[w9,w1,w17,w25,w42,w109,w291],[w9,w3,w1,w17,w77,w42,w109],[w215,w9,w3,w1,w17,w42,w109],[w134,w1,w17,w25,w42,w109],[w305,w9,w1,w17,w25,w42,w109],[w9,w1,w17,w25,w42,w306,w109],[w217,w9,w1,w17,w25,w42,w109],[w9,w1,w17,w25,w42,w109,w135],[w9,w1,w17,w25,w42,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 453 [17632921077003527519,1958645517453405525,14078126806056598408,13320386234640612042,1024634532142309821,13671997945651508939,16725112256210914188,13670918039195386289,11597644093285527985,2007280847118644147,795919566511782415,1993999163454106796,8899602922635661070,12806227276348975144,12473643702051324849,13670918019071339764,18226579904819835825,15442839793912123372,141781826295099857,69724495255640955,12732720484502461211,12948338974756299184,10195160603864136892,11245080469063652110,11253962880422972187,15621033752994257883,12469813761896478922,11599601030194332127,17926527599839634735,15257353172793789725,17928724068141431514,12474391361205767568,13667692632053169597,11599882501033602493,12496312349746856415,13334942515412523734,4322677176157664179,5445119345818661862,13280994301986618187,13033505291384189875,12817277916191133191,14628190478325727989,914331174187027579,13190862463475691696,13313800739836822965,3395754742171433155,16108262871482175428,1048218315626102225,17370911515967672799,34658878735760505,12745714281322950779,16085486906610267616,4253001476113412577,1005462955680023282,2158384404348997627,5628931914485973054,17358482329801449951,13530990051243081245,2662787647781437669,541668598239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w137,w9,w1,w17,w25,w42,w109],[w137,w9,w1,w17,w25,w42],[w137,w1,w17,w25,w42],[w9,w202,w1,w17,w42,w109],[w148,w9,w1,w17,w42,w109],[w9,w125,w1,w17,w25,w42,w109],[w9,w125,w1,w17,w25,w109],[w44,w9,w1,w17,w25,w42,w109],[w44,w9,w1,w17,w25,w109],[w9,w100,w1,w17,w25,w42,w109],[w9,w100,w1,w17,w25,w42],[w141,w9,w1,w17,w25,w42,w109],[w141,w9,w1,w17,w25,w42],[w9,w1,w17,w66,w25,w42,w109],[w9,w1,w17,w42,w67,w109],[w62,w9,w1,w17,w25,w42,w109],[w62,w9,w1,w17,w42,w109],[w9,w1,w17,w77,w25,w42,w109],[w9,w1,w17,w77,w42,w109],[w307,w9,w1,w17,w25,w42,w109],[w215,w9,w1,w17,w42,w109],[w9,w1,w17,w25,w308,w42,w109],[w9,w1,w17,w25,w42,w109,w96],[w199,w9,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 420 [17338328570201619467,18077976380948823581,9777367277591281181,8888924917721063259,12983696360995838811,13788714870598671861,2158596806959645173,13094136615191896286,16135867434952165301,554208695370104801,3815480562461921054,13261828896714711131,809241088388019376,4260156705051982651,12948377463370493451,12894332460355154864,556106916431626423,814902991149534155,2164946220352659246,16085712306468142882,2158278306328082417,9286949147018141599,12681606539347131147,841924575790948542,2157752764243852046,4823957407390645183,16194573871741124271,12733940569537724912,17501182704841060583,2162779993083153154,16131645322764083132,827255486897438449,16072797173040246968,3311187736197840881,17294107201870248704,17428652338295288093,12899117727778468029,855435372931194359,828864315206351630,16192395451327974263,17315015909180683185,2250464953756498753,4308542000806773236,12979125893283433518,16072004579073393395,505211712399717634,207025042685697851,4751349345158411193,4752457629371077087,13835866479694831360,16087408801062060796,16113929978500019473,1287763668241349378,2157355667040378352,16077602111547891534,85005098835377410,14911945921854697951,3310682561530834427,12948432628737122065,18211628986326396403,16406737816023850883,9508140824510148081,33560917194117599,4268212588505730619,3403485514516443255,3311855326491443952,4277085885634371377,2626271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w97,w9,w1,w17,w25,w42,w109],[w27,w3,w1,w83,w25,w42,w109],[w27,w3,w1,w83,w25,w109],[w27,w3,w1,w17,w42,w67,w109],[w215,w27,w3,w1,w17,w42,w109],[w27,w7,w1,w25,w42,w109],[w27,w202,w1,w17,w42,w109],[w148,w27,w1,w17,w42,w109],[w27,w125,w1,w17,w25,w42,w109],[w27,w125,w1,w17,w25,w109],[w44,w27,w1,w17,w25,w42,w109],[w44,w27,w1,w17,w25,w109],[w27,w100,w1,w17,w25,w42,w109],[w27,w100,w1,w17,w25,w42],[w141,w27,w1,w17,w25,w42,w109],[w141,w27,w1,w17,w25,w42],[w27,w1,w83,w25,w42,w109],[w27,w1,w83,w25,w109],[w27,w1,w17,w42,w67,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 441 [17590782741694909218,6608171422670012717,13749753318852327183,5414928421383155888,17706833614267447115,8139617851049466736,16699285569816711003,17144518983153073088,2268892624624161503,14469186953651549108,3311195840789103096,18143700232846619585,1011918487281180973,13190918014996707087,830408049947100083,12948046499333819211,1005675679314065603,860519573066025967,10092069288455912222,12721737131428460595,16190760476583260384,3310342688471133682,7747794312630558530,2512881302318938146,13313679223720914416,3312311661137801863,851512316436351842,16085501121213119243,17343946799204839714,16096478561925041264,7074576846564669218,10533339777139150347,8871669844300151692,1421097547776085515,16114492941485719557,13260013566359554850,4290819988105590640,795760528891792907,5243237093169969979,2512989960433766144,10119853044941186546,16193293751580866619,3317876441854034864,16100633515718270779,12950315905034796578,3120754534957911589,2512851323518776754,824427162430942719,1133994708758373087,8138198826943052743,12696455975915687739,1106490277389824243,13497106849822012855,17705637346582836149,16074242007002963824,4254759452645831218,12808151775646655199,17346685038920530880,3314319142397361008,4274811043771256643,12979149152170784527,14630164468119506419,8141597441903538316,1008789683121708603,16040189902]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w62,w27,w1,w17,w42,w109],[w27,w1,w17,w77,w42,w109],[w215,w27,w1,w17,w42,w109],[w27,w1,w17,w25,w308,w42,w109],[w27,w1,w17,w25,w42,w109,w96],[w199,w27,w1,w17,w25,w42,w109],[w97,w27,w1,w17,w25,w42,w109],[w3,w150,w1,w17,w25,w109],[w3,w309,w1,w17,w25,w42],[w3,w7,w202,w17,w42,w109],[w3,w7,w100,w17,w25,w42,w109],[w3,w7,w100,w17,w25,w42],[w3,w7,w1,w17,w77,w42,w109],[w310,w3,w1,w17,w42,w109],[w3,w202,w125,w1,w17,w42,w109],[w3,w202,w125,w1,w17,w109],[w3,w202,w125,w17,w42,w109],[w44,w3,w202,w1,w17,w109],[w311,w3,w202,w17,w42,w109],[w3,w202,w100,w1,w17,w42],[w141,w3,w202,w1,w17,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 470 [12950321486381391500,2273231224253245635,10145535239535986884,17308141994179157964,1287837207592160781,10088217610253026613,13550922823843965120,16100641619674184844,14763045371420865842,3665810447274326216,13610124034576606138,33560917186233267,1097678450836909627,17343493261286911479,215906669223677925,3310352652800423352,17305296764743158931,13314627366686499440,15722875325194374915,3310347696429324217,4254666946201287633,13885372466283008227,15217098819675799738,72356918577663499,792827577867743408,6974739590837743684,4895659854540996787,3187206081347980811,17501185781440396076,13705262085064901988,831002349663023294,3665908166766627656,4818645906901479613,2122026319480927152,13314056585942415423,16117328921932017150,12948383437879988018,17560049202412602099,13131154140178365284,833713645461994372,9777561873972085471,14492314474775264030,17798752659919991736,3798298060078658605,17513975854135555256,4568044474620502595,17599898066411654644,10517100732644253585,1012063014736776011,813826982590593311,12950317008861821707,12733367055338566368,16576417555308209328,4549273308255006896,7161708698975028212,8578425868425146550,3310782202119915104,13115016720322267956,3310346367673611872,17726694997159736932,185294877]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w3,w202,w1,w83,w17,w42,w109],[w3,w202,w1,w83,w17,w109],[w145,w3,w202,w1,w17,w109],[w3,w202,w1,w94,w17,w42],[w95,w3,w202,w1,w17,w42],[w3,w1,w17,w220,w42,w109],[w148,w3,w125,w1,w17,w109],[w148,w3,w125,w17,w109],[w148,w3,w100,w1,w17,w42],[w148,w3,w17,w42,w109,w312],[w141,w148,w3,w1,w17,w42,w109],[w141,w148,w3,w1,w17,w42],[w141,w148,w3,w17,w42,w109],[w141,w148,w3,w17,w42],[w148,w3,w1,w83,w17,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 491 [3024089221375588280,2236956341014832699,13238123155416646905,2268672016925569200,4288603257798964144,4895610403223976715,5695658875270688267,10516099415770707128,12731874834728427275,13421535354005036535,16177042424520171699,8984817394684833968,12989189526697062407,6944749527623426224,6968893680202592438,5695658681906017910,5425584310091722936,17333342229289109696,10127667771595525202,657459772198915168,3797857405091267295,16481077021581714316,813826752168112304,12469073067956838222,8884340585138176735,5428511330371198795,14175300963391982347,16481238969035795960,3312409669130909616,5906620137873570578,12433609473648149855,3311587930333173087,2161922790635932421,12731679458809657291,13598129650634816384,16194454836239790560,12733372073414474929,12733378975672728448,5971603093570940080,13115388964009614947,13171830089321244867,12731936391051851980,9273112189667685984,12735971799677668219,18209757584887249872,6194170661656651346,3312058858297084774,2512831699395241557,15477577568277486546,7833568159627787226,7301144010609057676,17783530987254525432,134972946292404509,849885709322337633,14685107592104721355,9273112782708641019,15617775136746447583,13426039442181008890,12914981583532897200,16090037399667848112,3310347695624272978,13459782323476069202,16193478339111602880,1084042923310185168,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w148,w3,w1,w94,w17,w42],[w95,w148,w3,w1,w17,w42,w109],[w95,w148,w3,w1,w17,w42],[w3,w125,w100,w1,w17,w25,w42],[w3,w125,w100,w17,w25,w42],[w3,w125,w1,w94,w17,w25,w42],[w125,w236,w1,w17,w25,w109],[w79,w3,w125,w1,w17,w25,w109],[w79,w3,w1,w17,w25,w109],[w3,w125,w1,w17,w203,w109],[w80,w3,w125,w1,w17,w109],[w3,w125,w100,w1,w17,w25,w109],[w3,w125,w100,w1,w17,w25],[w3,w125,w100,w17,w25,w109],[w3,w125,w100,w17,w25],[w141,w3,w125,w1,w17,w25],[w313,w3,w125,w17,w25,w109],[w3,w125,w1,w94,w17,w25,w109],[w3,w125,w1,w94,w17,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 509 [12735248234383963904,16125995860650312432,5971743616394116434,7473785982071910576,16793356473093775339,4320409981008438957,2157424861150995167,13143604246898325233,3313190139458212016,13269575626186754837,803098627082751159,2474455112550648701,17031522559104612475,3311342753883801391,14900115243922546454,10123374774743191742,4668961217765947351,15254956261082677983,3904042715806772775,2255041966040123352,6209892708691967369,11958946762609101949,7738923560688988027,14388855081979662559,827311081525029922,14033417853442329467,13459782344679538866,8282314020713624304,10154556384642571579,14101813546427870348,2644658302163399608,2178499969055699531,17925838714556005356,4412943738300501025,14542660646585692639,17045116798710446552,17056871185256178399,17798752649198678651,13238396577329777489,1012040040550924935,10092016448844843835,12732594098044537659,12864388350633440176,17037960450043050887,17633034296924929294,815697649341516625,14104256845041109885,3312533685755433912,12864453753662438214,16135420791377408183,852075326800911970,4290952076959342347,2280560807768580831,17739108031939676997,12732723708206988091,6264709218705506483,795745670072568587,10145426040031017847,3350470174322854724,5407533885079383035,8671390608238360863,10091172086967634824,5906106225484397371,7124438621722031391,13281670037761406901,843912504843686064,3311184630134344516,752901]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w95,w3,w125,w1,w17,w25],[w3,w125,w1,w17,w77,w109],[w215,w3,w125,w1,w17,w109],[w3,w1,w210,w17,w25,w109],[w3,w1,w210,w25,w109],[w44,w3,w100,w1,w17,w25],[w44,w3,w1,w94,w17,w25],[w3,w1,w314,w17,w25,w42],[w311,w3,w100,w17,w25,w42],[w3,w100,w1,w83,w17,w25,w109],[w3,w100,w1,w17,w77,w42],[w215,w3,w100,w1,w17,w42],[w237,w3,w100,w1,w17,w25,w42],[w237,w3,w1,w17,w25,w42],[w3,w151,w100,w1,w17,w42],[w231,w3,w100,w1,w17,w42],[w285,w3,w100,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 486 [17345561947255400573,16680626287399479085,16191653162806980784,16684775638286857136,8583452410674879984,5676735553643950060,16104182011168680132,4286607906426113122,13022474137044249659,15254730871466935219,17857815150325102551,8897878259148772909,15544493930211642891,12881069758202691767,2469110868981498080,15038843739706549051,11347679232660649847,2254979032726469533,15040289752613377977,2254978863349346489,5176684667725140153,8578967288274459915,8615936630963380125,17345561947217529725,2819952430588315437,10091172564715637623,9010308112982084411,17501190749738742247,12736109081138278429,536122636122463856,7740293351185232980,8575047960485718795,2697512338541190768,8336357196208293746,141787671732532151,9073692856857317556,13851760933720755147,6303015216734352696,16083162922307611653,17859242519008165889,15380600870874695213,16085562645981198087,6301577875959543666,13646715549841701701,292184978924208611,6087475272541041375,16192604562693030068,1011973684198883008,14100975890518510404,10127750166143732750,1010621470844257327,10893636245930795127,17393710503733505520,3313086780345742893,16174527625970114743,16085455095117099953,16079590044256679250,914430266152562802,968663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w3,w100,w1,w83,w17,w25,w42],[w3,w100,w1,w83,w17,w25],[w145,w3,w100,w1,w17,w25],[w3,w1,w117,w17,w25,w42],[w141,w3,w17,w25,w315,w42],[w141,w148,w3,w17,w25,w42],[w141,w3,w1,w83,w17,w25],[w3,w316,w1,w17,w25,w109],[w1,w17,w228,w25,w42,w109],[w268,w1,w17,w25,w42,w109],[w126,w3,w1,w17,w25,w42,w109],[w3,w1,w83,w17,w228,w25,w109],[w1,w83,w17,w228,w25,w109],[w268,w1,w83,w17,w25,w109],[w37,w3,w1,w83,w17,w25,w109],[w126,w3,w1,w83,w17,w25,w109],[w126,w3,w1,w17,w25,w109],[w3,w1,w83,w17,w226,w109],[w127,w3,w1,w83,w17,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 505 [14616353271759993730,8898405932212338878,827473956678643743,13884799762664487691,3665908154692480510,17360448235186282685,9010308086204454701,13599939278509629195,13507103934816915063,17811165363066495155,810845876978235320,1161350158356843332,827912447243057931,792886471048443511,14654907475807462923,14698565451213325023,16581521614184053755,14698565476586141009,10118669953658518523,14656467163737274045,827953686726272715,827514954498931979,13898317507045587723,1011973668964670974,12951424229006565179,49734104294407884,233255553664224776,12682330112179333995,7714251308301751990,15784546950021822571,14465564762878882015,2475610195936662974,12809845582251536475,13238250529839179702,11317243073303270117,17450868779333632347,5736914316799541983,14318838015887884796,17777600890872016370,11343333385900337197,5971619371677805419,13668670738444791292,17506253655653873077,12958459142042672943,13746589284072892885,13166191831995102903,11379643140525380071,2665795412899606363,12924122513635478429,17561860275111144485,14544886487997687853,15385104997635978174,3755893287455236281,16072074995454128955,11321499329941189170,11244274537494162955,3312912873481994975,10461285462693793560,13165075930981523259,13165063708100060086,4270524841177596915,17062797159982384052,4318070085262232477,3403575571151826092,62207]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w127,w3,w1,w83,w17,w109],[w3,w1,w83,w17,w77,w25,w109],[w3,w1,w83,w17,w77,w109],[w215,w3,w1,w83,w17,w109],[w3,w155,w1,w17,w25,w109],[w161,w3,w1,w17,w25,w42,w109],[w3,w1,w94,w17,w77,w42],[w3,w1,w94,w17,w317,w25,w42],[w161,w3,w1,w94,w17,w25,w42],[w161,w3,w1,w17,w25,w42],[w318,w3,w1,w94,w17,w25,w42],[w234,w1,w17,w25,w42],[w3,w154,w1,w17,w25,w42],[w95,w24,w3,w1,w25,w42],[w72,w3,w1,w17,w42,w109],[w72,w3,w17,w42,w109],[w3,w133,w1,w17,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 482 [17907120628751155935,14929418416241219629,17121930547419143886,11379730131736400351,13391971047163748203,15645396592143838710,16116181778562997725,10519426724108295042,9511266819088035855,15552392823767488575,7506925448781618903,17961164196645434540,16138699835822823469,17039166692500828306,9073887010853327583,4573474936411668460,17026190391771139960,12952016934475341371,15552674297530101235,14101820238257111991,16294570902387639226,3508499993913766065,833716445823164595,1420833664986701693,3310340086216908880,9509419942701716825,16068918261187543159,15282734401849329298,9509419884425008455,16198044933415634800,9884832742616268978,17343555682087862497,14631011075625818413,135043052686103263,915433264448205755,17876270717491443664,16751007321534031924,8595267354496133184,8575126191363286152,1259754961216999259,17343456134778541333,8277472276840687917,15904122602989334706,13598129741433081453,4262870954099389363,10127716149969160387,13925938790318784701,8277525459298233848,10127690861385402563,455672153416084976,17767509603802579679,10090928490781075757,3039358834089879180,3313480285623922060,5971604168420396106,16108251264257744646,13658482548831472530,12468427124606274574,12495850675840783071,6919678432858680816,4265922794147586783,12818970993511582523,13339463339337708259,4268038501521384371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w3,w133,w17,w42,w109],[w43,w1,w2,w77,w42,w109],[w3,w243,w1,w2,w77,w42,w109],[w148,w18,w3,w125,w2,w109],[w141,w148,w18,w3,w2,w42],[w18,w3,w125,w100,w2,w25],[w72,w18,w3,w1,w2,w42,w109],[w72,w18,w3,w2,w42,w109],[w16,w3,w130,w1,w25,w42],[w85,w16,w3,w202,w1,w42],[w16,w3,w4,w202,w125,w109],[w44,w16,w3,w4,w202,w109],[w148,w16,w3,w4,w125,w109],[w141,w148,w16,w3,w4,w42],[w16,w3,w4,w125,w100,w25],[w44,w16,w3,w4,w100,w25],[w72,w16,w3,w4,w1,w42,w109],[w72,w16,w3,w4,w42,w109],[w303,w202,w1,w2,w42,w109],[w303,w100,w1,w2,w25,w42],[w300,w3,w202,w1,w2,w42,w109],[w300,w3,w100,w1,w2,w25,w42],[w3,w202,w1,w293,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 448 [4274248098112287590,13339577631378693947,16109921293164475572,3883857226715411602,1128765193627000915,8445201619687985275,12836583529469107973,5412001958714456788,16752132833905709560,18143872374714601056,13293234694924501222,10210141320748315057,17560977421471810087,854224227851755408,16576583467947712358,7291137541106692305,7772044242837728015,1234582318575805958,2170930609096860383,16191253457690211107,17631788405433348916,5441676963824421732,5407498532761926536,12949044313171751743,12732996330070393828,9562462198919640240,6336816123307405496,12487125737798519611,13020100831868554763,1047004126538674356,821426767725792075,14698565448662836070,13287417899167648763,9401297256188076215,12948054348575258663,13035452869800410291,13189766823004911484,17801462349219133216,572066797926965789,16042630281651137965,15257833708058301130,1035939168625808314,136830637516480639,2752550613415279974,16505989916840889954,3893204078545276417,13020810387070038256,15784661660184479332,119639269595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w3,w100,w1,w293,w25,w42],[w297,w3,w151,w100,w1,w2,w42],[w104,w3,w4,w1,w2,w77,w42],[w3,w82,w4,w125,w1,w2,w77],[w72,w3,w82,w4,w1,w2,w42],[w72,w3,w82,w4,w2,w42],[w103,w104,w3,w4,w1,w2,w25],[w104,w3,w4,w202,w2,w42],[w104,w3,w4,w125,w2,w25],[w103,w104,w3,w4,w2,w25],[w3,w82,w4,w202,w125,w2],[w3,w4,w129,w130,w1,w2,w42],[w3,w4,w202,w130,w2,w42],[w3,w4,w125,w130,w2,w25],[w3,w4,w129,w130,w2,w42],[w85,w3,w4,w202,w125,w2],[w3,w129,w130,w1,w2,w42],[w319,w3,w130,w1,w2,w42],[w3,w202,w130,w1,w2,w42],[w148,w3,w130,w1,w2,w42],[w3,w125,w130,w1,w2,w25],[w3,w1,w2,w245,w25,w42],[w85,w148,w3,w2,w38,w42],[w85,w148,w212,w3,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 396 [14631638112561877264,5501137081174003419,2158134001938178294,17561628485878675163,3744943884190879488,3312977223670084319,17344170615101071354,3311507068043716321,5561498832033778459,16284488010132588790,17703384526360802022,14605422772426775581,16378231946209255209,16264155541304900260,12370013928105829553,12817728198643755698,4416692183180124644,5452639973736688418,13695337481933808203,12804216308957848036,5462006206521521124,16094772093051937355,3581288846236204450,7053958499308616302,13700426026922417059,12806744319923527195,12847400209758663210,7941204363029902292,13334942148688323386,1090484887722615268,1972096335616880883,2182868453564304971,3684611026099523355,4266267220955820255,1024486124177009775,5562422397977551693,3311466109489848755,6986124132782656331,13020154684712738594,15788243135033636017,16262799184387694459,3453150524942971824,4282657153912517047,2007334042884500539,7273792466151480237,15789087562378460077,8912020147647879963,3727522254336760795,7477506483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w85,w3,w202,w125,w1,w2],[w85,w44,w3,w202,w1,w2],[w85,w148,w3,w125,w1,w2],[w3,w4,w202,w2,w320,w109],[w148,w3,w4,w2,w320,w109],[w3,w4,w125,w2,w321,w25],[w3,w4,w100,w2,w320,w25],[w212,w3,w4,w2,w220,w42,w109],[w212,w3,w4,w100,w2,w77,w42],[w212,w3,w4,w151,w100,w2,w42],[w72,w212,w3,w4,w2,w42,w109],[w310,w3,w4,w125,w2,w109],[w3,w4,w202,w125,w100,w2,w42],[w3,w4,w202,w125,w100,w2],[w141,w3,w4,w202,w125,w2],[w4,w202,w125,w236,w2,w109],[w3,w4,w125,w2,w220,w109],[w148,w3,w4,w125,w100,w2],[w141,w148,w3,w4,w125,w2],[w148,w3,w4,w125,w100,w2,w42],[w3,w4,w151,w125,w100,w2,w42],[w231,w3,w4,w125,w100,w2,w42],[w4,w125,w236,w100,w2,w25],[w3,w4,w125,w100,w2,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 420 [5723808991821623519,16479274344996778424,5411970277327974641,2169396137810403915,2644937561513602635,12876268187233137842,15131284593313968817,3373750614299970315,17536961543057124155,3113661589940312885,16263447180401670926,13270977989046956785,12731880323730424498,13381819364034591418,12879682174276779209,4295038811516875194,13158209364233575483,13381233353449431993,2267346064903052793,4288820198065820157,17849519298590228283,11181060373382374445,13270783719354628907,17873525732638243257,11226193750407001133,4272591664403327803,3133145911209438107,13598471399654668728,12907937432786432434,9418351402701419698,13381524574390914859,13464315116244521465,11203283840534886841,13022644006295762843,14534735482366114228,1957705858718317429,5438988782990469915,1093111062079437611,17873556518963818938,16479431596617294893,14662798663998551984,17873427407968514743,5484108210165576749,2679066470498088880,1598209565686610447,5906104633757496791,3109223162211431895,17893346744606763803,13599945152298239533,5906956563518288569,5431610282106174267,12950861469028570639,12950490914391523578,8275849971735315907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w80,w3,w4,w125,w100,w2],[w3,w4,w125,w100,w2,w77],[w215,w3,w4,w125,w100,w2],[w4,w125,w100,w181,w2,w25],[w3,w125,w100,w322,w2,w25],[w3,w4,w125,w100,w114,w2,w25],[w3,w4,w151,w125,w100,w2],[w231,w3,w4,w125,w100,w2],[w3,w4,w125,w100,w2,w25],[w3,w4,w125,w323,w25,w109],[w72,w3,w4,w125,w2,w109],[w3,w4,w133,w125,w2,w109],[w72,w3,w4,w100,w2,w42],[w3,w4,w133,w100,w2,w42],[w3,w4,w151,w1,w2,w42,w192],[w211,w72,w3,w4,w2,w42,w109],[w211,w72,w3,w2,w42,w109],[w213,w72,w3,w4,w2,w42,w109],[w105,w72,w3,w4,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 451 [13380996834537451163,11190281359528622515,134827590640708411,4295287170772369095,13381243115520243611,18358113545112181433,8651304503199188525,13382926451601946127,13383887813601194467,67804370291577779,12836300988925033275,14271751853666595250,5905549213587584453,12885847128206224203,1108155738073908423,16085501188578079152,16133633234431015457,17359603848841902002,13382924853483123229,2248410153352804787,17663106940979335669,13381243125141183313,8273644357513063929,2297386799422217115,17560583945873760501,2822379463969015597,12806752667626579755,13380397176585912570,12876839966852105145,3110750578808963761,1953325953602759628,3358502915833355516,10320894215572892082,11214237645379008954,3313200924007796494,3359949973065936183,5425495301949176651,4548137868266110767,4310500861868749283,13102762462076600379,13326321747541734601,12950585677797432070,27137863059218681,2279086258043879375,16408555435120977422,461706201004999921,1097486771666500454,12675370484097938898,18311470552010414064,16575043296809675565,16874408163013613776,1084537976688600653,6849301090216665307,936988075935512173,12742603221821009933,15122977164759145973,1130678451412115703,11184112335307383035,13407105786693914414,15249997222840758505,257350601407194]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w82,w1,w2,w17,w77,w42],[w72,w4,w2,w17,w42,w109],[w104,w1,w17,w25,w42,w109],[w82,w125,w1,w17,w25,w109],[w82,w1,w83,w17,w25,w109],[w82,w1,w17,w77,w42],[w104,w1,w17,w25,w42],[w84,w1,w17,w25,w42],[w82,w202,w1,w17,w42],[w82,w125,w1,w17,w25],[w80,w4,w125,w1,w17,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 357 [4116135261198234547,7149248232921752499,7455163222813959966,10444889568208184866,4259958518175085279,17562084913823594157,13407111584227408784,16574939593697260467,2173746441192411395,16385047486962601552,815202455032570034,13487706059027010818,796611701656920547,15218983313741390002,12746507324501750739,5407546666905977968,16071982900287581687,8217677484783382400,1023638896082890251,5407449264185136957,4301746006239423991,16407145133546290883,12889150876377099873,2197108866018582140,3738182172845416678,3738183279152329246,16293518647327253259,2175486276612005425,802171845903167970,5634599291979706850,7089297375051330315,13106141542006595083,3335792982902223392,12861800097693698877,4457986378328856052,15945906239099845947,15293095119922481995,14498637]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w4,w125,w1,w17,w77,w109],[w4,w1,w210,w25,w109],[w127,w4,w1,w83,w17,w109],[w4,w1,w83,w17,w77,w109],[w4,w155,w17,w25,w109],[w72,w4,w1,w17,w42,w109],[w72,w4,w17,w42,w109],[w72,w16,w4,w1,w42,w109],[w72,w16,w4,w42,w109],[w103,w104,w4,w1,w2,w25,w109],[w104,w4,w1,w2,w77,w42],[w82,w4,w125,w1,w2,w77],[w72,w82,w4,w1,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 372 [14640630040018778077,15986991417507303911,4266018132965772759,2482810759490548852,5412776420257243659,3335793418455370507,12919503462885484445,4268633158718452468,5425673298010561853,17830797100740763101,17302616720220347181,16069404019109071917,12690928097438847426,805617332881399411,12819248172308854498,13628669687129600484,4268118043384832770,13631898435315429606,2188855228604693307,4336387986479397691,4495133202127469371,877634402819860141,7351816356175396155,16408367396293431981,13534361861079392353,208861045825721267,7055964027979935035,17180058007199198510,17486120498008408608,14041987206451514163,8485590277337363253,7150505505221489438,3311899577654949683,2370633372817143404,17559789488317720418,4283969832375515104,4601850284404945631,3742741690374282707,3311944210309517115,14042007096139051644,17559788805423042150,16406867340273366664,236970483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w103,w104,w4,w1,w2,w25],[w104,w4,w202,w2,w42],[w104,w4,w125,w2,w25],[w103,w104,w4,w2,w25],[w4,w129,w130,w1,w2,w42],[w4,w202,w130,w2,w42],[w4,w125,w130,w2,w25],[w4,w129,w130,w2,w42],[w72,w4,w2,w38,w42,w109],[w324,w4,w1,w2,w42,w109],[w72,w212,w4,w2,w77,w42,w109],[w72,w212,w4,w2,w42,w109],[w44,w4,w151,w1,w2,w109],[w4,w125,w1,w2,w220,w109],[w148,w4,w125,w100,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 310 [11250622211693990114,16080369221970997474,1092389609405558706,3667259143695837438,16481137100656089950,2442277172868988465,16265843098915838846,4417505550650238129,16211201511130024734,2182977128427818908,12912423639994052835,5448280178207995060,1973247606787138350,12817719871619877662,11253920088701784804,7089297346544229963,11195468809625647375,17992934528985742110,11212732693133081488,7617276488078982687,16840818721599368454,13381236397117184800,14754049367891096035,13163367757220276668,15640785330373618889,12949708870335292346,10444895435878013795,3088019153202382432,17946628579231642267,13380726354617925463,4295197347578372601,8771243090019826587,1966748394548427279,13203196877309942683,13266368143078044601,11596971466769008097,9807462910759335199,531227]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w148,w4,w125,w100,w2,w42],[w4,w151,w125,w100,w1,w2,w42],[w80,w4,w125,w100,w1,w2],[w4,w125,w100,w1,w2,w77],[w4,w125,w100,w114,w1,w2,w25],[w4,w151,w125,w100,w1,w2],[w72,w4,w125,w1,w2,w109],[w4,w133,w125,w2,w109],[w44,w4,w151,w100,w1,w2],[w72,w4,w100,w1,w2,w42],[w72,w4,w100,w2,w42],[w4,w133,w100,w2,w42],[w4,w151,w1,w2,w42,w192],[w105,w72,w4,w1,w2,w109],[w211,w72,w4,w2,w42,w109],[w72,w4,w2,w325,w42,w109],[w213,w72,w4,w2,w42,w109],[w3,w4,w191,w2,w5,w77,w42],[w3,w4,w191,w2,w5,w25,w284],[w283,w3,w4,w191,w2,w5,w25],[w13,w118,w4,w2,w5,w77,w42],[w118,w248,w4,w2,w5,w25,w42],[w13,w118,w4,w2,w5,w25,w122],[w13,w118,w198,w4,w2,w5,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 447 [11202487991999532656,7444201810564946715,11600744745576377131,17322948698276856248,4295222511364189229,5417001987606165943,15687743099069217611,12950579803982510525,8578965180848242931,2205421980696157083,17830229047930241759,1025503447391652909,13382929174213901211,16112643324375579059,3745230319290285250,1052480785006435227,16409586089160579915,13407111629017686257,13383504983395776947,5472705549876573369,12948892037527420719,2644241845876732852,4319782995060734795,2178392015865380655,2440766234977597879,4295042318625651131,13384169895776459579,11203181149471594489,16282307105574815335,16114154042711192496,7619562674975259586,11185705146415842816,16284488056892684815,434034826505750171,10444895435113766734,17302332093330613819,16280609368634941671,9199778671235042847,17297641034893620837,1147342555664325536,17994623994964975866,16117587217469119384,18018791727067887554,16408473157370633261,6944601658462298610,12747031433581389467,13381801635830019683,12949708631069288883,13407111610027923891,6920266528661305785,13155282495409776283,17563509937665696691,11212620960824189088,14192264348028444219,16071027716757954783,16091392786505457600,9870815028613779394]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w3,w4,w282,w191,w17,w25,w42],[w13,w118,w4,w282,w17,w25,w42],[w13,w190,w4,w191,w17,w25,w42],[w190,w3,w4,w191,w17,w25,w42],[w297,w3,w191,w17,w25,w42],[w3,w4,w191,w83,w17,w25,w42],[w3,w4,w326,w25,w42],[w189,w3,w286,w25,w42,w109],[w189,w3,w6,w25,w42,w109],[w13,w261,w2,w77,w42,w109],[w13,w190,w118,w4,w17,w25,w42],[w13,w288,w4,w17,w25,w42,w109],[w13,w190,w4,w94,w17,w25,w42],[w248,w198,w3,w4,w2,w25],[w13,w248,w198,w4,w2,w25],[w248,w327,w2,w25,w42],[w248,w328,w4,w25,w42],[w248,w198,w4,w2,w25],[w13,w74,w4,w2,w25,w42],[w13,w74,w4,w17,w25,w42],[w13,w297,w118,w17,w25,w42],[w13,w118,w4,w83,w17,w25,w42],[w13,w299,w4,w25,w42],[w13,w27,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 365 [6570600995792573707,6254104917563979704,18122397728120425227,308307823789391792,12733095628554045248,15117389621227866944,1144138728602344961,1012377580978556096,3697460937898336822,4677901589830972722,3833182329499298629,4255071770981043509,15049076376131687349,9835650428401934552,4437437663263508171,8698553940025478092,2194877853453690763,195954420719775947,14042090782696961822,14628509061325293519,2189840138703958219,13899927462787047911,16843686210983020993,13249761750416129537,611607192581639692,600419144613891248,915840082426026843,8867688113580825429,6557504973265636865,13979862067886715083,8624524887976119921,14662344142021128238,2030569312923425910,704985440496393372,13599760422455516254,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w3,w4,w2,w329,w25,w42],[w13,w9,w4,w17,w77,w42,w109],[w13,w27,w302,w17,w25,w42,w109],[w85,w13,w27,w17,w25,w42,w109],[w13,w27,w4,w83,w25,w42,w109],[w13,w27,w4,w83,w25,w109],[w13,w27,w4,w17,w77,w42,w109],[w13,w236,w17,w25,w42,w109],[w3,w4,w17,w249,w25,w42,w109],[w13,w4,w17,w228,w25,w42,w109],[w3,w4,w83,w17,w249,w25,w109],[w13,w4,w83,w17,w228,w25,w109],[w127,w13,w3,w4,w83,w17,w109],[w13,w3,w4,w83,w17,w77,w109],[w3,w4,w17,w329,w25,w42],[w251,w3,w4,w17,w25,w42],[w13,w234,w4,w17,w25,w42],[w13,w265,w152,w4,w2,w25],[w4,w2,w5,w77,w330,w42,w109],[w175,w13,w2,w5,w77,w42,w109],[w13,w4,w326,w25,w42],[w13,w207,w17,w25,w42,w109],[w127,w13,w4,w83,w17,w109],[w13,w4,w83,w17,w77,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 366 [12745373886958329947,13596368106925591749,14916972874693602060,17712502431902072004,18077694442121989421,13092167797583907664,13529008799868842160,1004504428779282656,4268618542760278958,1242199582041750668,7719850488778180715,5921177720868324437,13885533486791705333,16190875726368654770,805030717488494000,2157420396778666811,4268123804576910240,12690937851411616479,5561365131833504691,14245976384337739959,12701288944805088012,17358011255935536316,795823266248219949,5213010447662364023,6299741962601436446,2498243850299107160,1102057207455302187,12836018268009648675,966320503590626484,16149357411387373115,16844834846772682929,16365530263789023233,2453066538167901729,17461391590923832149,15993114277645598194,4255406022517930973,13203390675087474141,13248872909600060339,9020129648340530099,16661913392761003485,29873]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w13,w4,w130,w2,w77,w42],[w13,w4,w129,w130,w2,w42],[w103,w13,w104,w4,w2,w25],[w297,w118,w3,w286,w25,w42],[w215,w10,w20,w3,w2,w42,w109],[w20,w288,w3,w17,w25,w42,w109],[w20,w190,w3,w94,w17,w25,w42],[w3,w253,w17,w25,w42,w291],[w20,w9,w17,w25,w42,w291],[w20,w3,w292,w17,w25,w42],[w118,w3,w253,w17,w25,w42],[w20,w74,w3,w17,w25,w42],[w20,w118,w3,w83,w17,w25,w42],[w3,w253,w4,w83,w25,w109],[w20,w3,w253,w83,w25,w109],[w27,w3,w253,w25,w42,w109],[w3,w253,w17,w25,w42,w331],[w254,w3,w253,w17,w25,w42],[w145,w3,w253,w25,w109],[w3,w253,w17,w77,w42,w109],[w215,w3,w253,w17,w42,w109],[w20,w9,w3,w17,w77,w42,w109],[w215,w20,w9,w3,w17,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 448 [3595876233259311931,16606851785954550587,16479202877571293728,2644934748379231073,11252738603109989694,3009000812282760719,16534719909027165362,13563436794536281089,15601074611299511148,2169684009796963907,14142785033097143944,13282635987264435809,13599940588173640133,6379564509836983765,6163176383646536728,4900016647735104871,1157960567543372828,386395165177118843,12894029324879923328,8875517854364004580,12406339639843336418,8235715752870197164,6568414806738351282,5414025470920667709,8592039283675752267,16268556022928445896,17924821089949698176,14143786485220666893,5835534159121764801,6226056151032101734,366286924167453701,11893428020739948545,8577618822531873536,2531905259046657568,16653831465250544430,4501861158532277425,7364235753683741675,5773189414864045380,3684476062678525470,4094580275843874485,4605868633354083907,1233409873438883928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w20,w27,w3,w83,w25,w109],[w215,w20,w27,w3,w17,w42,w109],[w20,w3,w83,w17,w228,w25,w109],[w20,w3,w83,w17,w226,w109],[w127,w20,w3,w83,w17,w109],[w20,w3,w83,w17,w77,w109],[w215,w20,w3,w83,w17,w109],[w10,w332,w3,w2,w25,w42,w109],[w10,w3,w4,w256,w2,w77,w42],[w10,w3,w4,w256,w2,w25,w333],[w255,w10,w3,w4,w256,w2,w25],[w10,w4,w181,w2,w25,w42,w109],[w10,w3,w82,w4,w2,w77,w42],[w10,w152,w4,w2,w25,w42],[w3,w4,w181,w2,w15,w25,w81],[w205,w3,w4,w181,w2,w15,w25],[w257,w4,w181,w2,w25,w42],[w4,w181,w2,w15,w25,w81],[w205,w4,w181,w2,w15,w25],[w257,w14,w82,w4,w25,w42],[w3,w82,w4,w261,w2,w77,w42],[w3,w4,w260,w261,w2,w77,w42],[w3,w4,w260,w261,w2,w25,w334],[w259,w3,w4,w260,w261,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 344 [14974403955780180859,17831075501896481739,17144415387388959668,15217536894410601263,15195062635130697401,3798424216643773882,13020875052003584843,17569192701544617028,13020984820223689501,12749079992880848348,17506814787462190580,16086131553981029853,15984599709319971696,8575413545746317181,17109209077811958900,15987142257234926967,5437166256073604567,3419432472249941463,1233549993933927501,54214664010838714,10019470647736471355,16203886579755388400,14784747270111800069,14059225361731527953,1693288570603649867,17620254671500390724,13454706998760125216,9924166149745390562,2242033185223408911,6637878871156192470,2158947487186625116,17734933568779418404,15336567726421782374,2602506773191860132,14252330376743439684,1594252424911142309,15150636233360987345,12814906779498824916,15937660539802598845,15122452936688078365,12929568574986379505,266970181463227443,16070198562449227708,3313734863773283808,44029]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w3,w4,w335,w2,w77,w42],[w11,w4,w181,w2,w77,w42],[w304,w4,w335,w2,w25,w42],[w3,w4,w335,w2,w25,w81],[w205,w3,w4,w335,w2,w25],[w11,w4,w181,w2,w25,w81],[w11,w205,w4,w181,w2,w25],[w118,w3,w336,w17,w25,w42],[w3,w336,w94,w17,w25,w42],[w3,w4,w17,w262,w25,w42],[w118,w288,w3,w4,w17,w25,w42],[w190,w74,w3,w4,w17,w25,w42],[w27,w288,w3,w4,w25,w42,w109],[w190,w137,w3,w4,w17,w25,w42],[w3,w322,w83,w17,w25,w109],[w3,w337,w17,w25,w42,w109],[w289,w3,w83,w17,w25,w109],[w289,w3,w338,w339,w25,w109],[w196,w3,w4,w83,w25,w109],[w27,w9,w4,w25,w42,w291],[w9,w4,w17,w25,w26,w42,w291],[w9,w7,w17,w25,w42,w291],[w9,w4,w17,w25,w340,w42,w291],[w27,w3,w4,w292,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 402 [14375221781777440093,13899470568338679006,14178151526877682121,11212993972577119732,1115620647720692379,11878892123355465661,8283476326674979357,12271549715775982475,11907762938914253739,5614939769977230554,15118950580130438221,2467310439791457489,2469131813695807293,15403935938230689041,4748164842149645812,15400557784952732452,12983696698592702535,5175899702699966021,818348690561764100,14703760991965625099,13237684882605017924,17706153015874946485,9819249357557199953,13818952976107104260,13587092605615639478,3182922060541922080,8593066061432883979,13189700856075701051,1177346896508751728,2716568242466764465,12835454879551131216,5413990149599733430,2716267011854553315,12836866090972937230,13524845466541166132,13459782516562118075,13572542743409179579,13101217317735156827,2043373881498136812,14757317124803586076,17704468620815638408,2201359450428886994,16466302135197363503,14757320005697343104,577119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w298,w3,w4,w292,w17,w25,w42],[w3,w4,w292,w17,w25,w26,w42],[w341,w3,w4,w292,w17,w25,w42],[w3,w327,w83,w17,w25,w109],[w342,w3,w17,w25,w42,w109],[w27,w332,w3,w17,w25,w42,w109],[w332,w3,w83,w17,w25,w109],[w16,w332,w3,w77,w42],[w197,w3,w4,w17,w25,w109],[w9,w198,w3,w4,w17,w25,w109],[w27,w198,w3,w4,w17,w25,w109],[w74,w3,w4,w2,w77,w42],[w115,w74,w3,w4,w17,w25,w109],[w27,w74,w3,w4,w25,w42,w109],[w74,w3,w4,w17,w77,w42],[w118,w9,w3,w4,w17,w77,w42],[w27,w118,w3,w4,w83,w25,w109],[w3,w4,w17,w106,w25,w109],[w118,w3,w4,w83,w17,w77],[w299,w3,w4,w77,w42],[w74,w3,w327,w17,w25,w42],[w332,w74,w3,w17,w25,w42],[w118,w152,w295,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 440 [5188296340009529172,3204164948158006117,14644429748005702414,17874214572361912078,7806638571683678267,3617268255245153029,17871119296057445941,2535287681346060843,12836032870140232718,2194577602939522612,7867539865877074675,8207350958799316798,13742372247908378142,13165218989877483774,8993619732162065478,54264182352068715,15692469378335186269,15195317336812406486,705305977668293361,16069402780949545116,487201159746089345,213842372046052104,3310673754483344524,16071318242598038574,18243816046391723649,1093545609178177746,211670225372774640,13315109221276892160,16347833515385731771,2273190639452492275,18140744498464946416,3192539695192227373,12322406861266234524,5035832799860091819,16086892435384432414,16069107417705891298,143792813182612176,139645737414816159,141013741172027876,2179776312901034719,5323288023722275808,397131484894584862,8901276753041875077,8863350014463196680,16186772723979746204,2464313789597485184,432455378191567752,470477039898361975,2084084502744160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w74,w3,w4,w2,w25,w122],[w74,w3,w4,w17,w25,w122],[w118,w9,w3,w4,w17,w25,w122],[w299,w3,w4,w25,w122],[w74,w198,w3,w4,w17,w25,w42],[w74,w198,w3,w4,w2,w25],[w74,w198,w3,w4,w17,w25],[w118,w9,w198,w3,w4,w17,w25],[w299,w198,w3,w4,w25],[w297,w298,w3,w17,w25,w42],[w115,w74,w3,w4,w17,w25,w42],[w201,w74,w3,w4,w17,w25,w42],[w27,w74,w3,w4,w25,w42],[w74,w3,w302,w17,w25,w42],[w297,w74,w3,w17,w25,w42],[w118,w3,w4,w17,w343,w25,w42],[w27,w118,w3,w302,w17,w25,w42],[w27,w118,w3,w4,w83,w25,w42],[w118,w236,w17,w25,w42],[w118,w301,w3,w17,w25,w42],[w118,w3,w4,w17,w106,w25,w42],[w9,w4,w181,w2,w25,w42],[w9,w152,w4,w2,w25,w42],[w27,w3,w82,w4,w2,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 378 [624781719964912523,18130506979265775630,16071302038387819044,17296724214790753665,13425142657038999460,13814194804885850239,12961636784176759887,13766572359451150575,12258388942361001164,1011072103381490688,16174472431886524552,990519293640641009,5224260010028566656,2314900651756609630,13838647737912701416,12727032774952422604,6557377174544469772,826899200602315,13284366268036919528,13848422807968099973,9092187655280460872,13601118041482972160,1066243163488921612,14392600953243059200,8920448495925378252,9857447327198195759,13270978695989822596,16495976643936702394,2181431515695500803,16456159765505008104,13019909752707923979,4932698395090609156,18087739997276454959,6655336288226056321,9334776521051110178,2374664609454981348,2200774471469633331,13112708902653905019]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w3,w4,w181,w2,w17,w77,w42],[w120,w152,w4,w2,w25,w42],[w305,w3,w7,w17,w25,w42,w109],[w137,w3,w7,w17,w25,w42,w109],[w137,w3,w7,w17,w25,w42],[w9,w3,w7,w17,w77,w42,w109],[w215,w9,w3,w7,w17,w42,w109],[w27,w9,w4,w25,w42,w109,w291],[w27,w9,w3,w4,w77,w42,w109],[w215,w27,w9,w3,w4,w42,w109],[w217,w137,w3,w4,w17,w25,w42],[w3,w4,w17,w25,w340,w42,w135],[w172,w9,w3,w4,w17,w25,w109],[w137,w9,w3,w4,w17,w77,w42],[w215,w137,w9,w3,w4,w17,w42],[w137,w9,w3,w4,w17,w25,w90],[w137,w172,w9,w3,w4,w17,w25],[w297,w137,w3,w17,w25,w42],[w9,w4,w236,w17,w25,w42,w109],[w9,w236,w17,w25,w42,w109],[w9,w4,w181,w17,w25,w42,w109],[w205,w9,w3,w4,w17,w25,w109],[w9,w3,w82,w4,w17,w77,w42],[w3,w4,w271,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 265 [1100264360742104563,11259422262317270214,13452831749179736289,9826588888025184440,4281564921898491678,3814666723727754251,3312896411276000559,12695573157022347150,3312928449850268551,3816156028312465582,14734595434997373787,14059466128470399835,15201970378237992776,2273113138913850867,10141188180792822735,13869392916071115534,16087417257887468732,290120914001771841,18036842070731776479,4814593940578668077,2157398141911843295,3310796414933589950,2319109578238587054,4747018084765432608,13596592451590299140,6848572199929581580,2789473543384976311,14681750518847243954,1079862384270700491,6610006554707086540,13875313472639786875,17473894183784893647,16467431316061499255,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w9,w4,w181,w17,w25,w42],[w84,w9,w3,w4,w25,w42],[w120,w3,w4,w17,w25,w42],[w9,w152,w4,w17,w25,w42],[w9,w3,w4,w131,w25,w42],[w27,w3,w344,w4,w17,w25,w109],[w298,w27,w3,w4,w83,w25,w109],[w298,w27,w3,w302,w17,w25,w42],[w298,w27,w3,w4,w83,w25,w42],[w27,w4,w236,w17,w25,w42,w109],[w27,w236,w17,w25,w42,w109],[w27,w4,w181,w17,w25,w42,w109],[w205,w27,w3,w4,w17,w25,w109],[w27,w3,w82,w4,w83,w25,w109],[w27,w3,w82,w4,w17,w77,w42],[w27,w4,w181,w17,w25,w42],[w84,w27,w3,w4,w25,w42],[w209,w3,w4,w17,w25,w42],[w27,w152,w4,w17,w25,w42],[w27,w3,w4,w131,w25,w42],[w268,w27,w4,w25,w42,w109],[w345,w27,w3,w4,w83,w25,w109],[w27,w3,w4,w83,w228,w25,w109],[w27,w4,w83,w228,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 464 [2537923935644780465,14856804007545872002,5251442966727180767,16009725835250767793,1707115475985545144,12733845465758839649,13899381672447768496,8910362726956038939,6880108849263525000,5166117763445618615,18157183509284853774,8901546078132706948,12757302524264298335,15568459790915669575,12733845465758839649,8902437661751150512,9513484837092570975,17491835527984445692,14190134018060656581,13039535874985962492,174539459485596507,13296509699707105460,606616419432856710,2304994993934190656,2075245664408825793,17500860304727953516,18189181304620316864,4032323598561264844,3761054203724455868,17500731910708066500,9377400112765473153,17850367998418304798,1006470056522321043,5166773892664753146,17345531484186227553,3401053034228943740,9778133358126108291,18329504373400976414,1262283641851968273,13813775042703606916,2298515557839136847,1459459898481178545,5746509987750691869,16571346104566418187,12731875981836795487,14389534857254843365,2665224693115504575,8573379112801006623,17495276993540914271,5727423095098789812,13527506353940133563,14764190120325151996,13599764702062926796,1175839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w268,w27,w4,w83,w25,w109],[w27,w37,w3,w4,w83,w25,w109],[w27,w3,w346,w4,w83,w25,w109],[w27,w3,w4,w83,w226,w109],[w127,w27,w3,w4,w83,w25,w109],[w127,w27,w3,w4,w83,w109],[w27,w3,w4,w83,w77,w25,w109],[w27,w3,w4,w83,w77,w109],[w215,w27,w3,w4,w83,w109],[w4,w235,w236,w17,w25,w42,w109],[w3,w236,w94,w17,w25,w42],[w235,w236,w17,w25,w42,w109],[w236,w94,w17,w25,w42],[w3,w347,w94,w17,w25,w42],[w3,w4,w181,w83,w17,w25,w109],[w3,w4,w181,w17,w77,w42],[w4,w271,w181,w17,w25,w42,w109],[w4,w181,w83,w17,w25,w109],[w304,w4,w83,w17,w25,w109],[w3,w82,w4,w83,w17,w77],[w3,w4,w271,w181,w17,w25,w42],[w3,w4,w263,w181,w17,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 460 [12894613922996050779,7735877648252253616,18193412726437145435,17578357645337677004,1293183646059675153,13899152658533108559,1654711189956132815,18066958235136364204,3671475152312045869,17500726409391370527,1657258364680064195,1292936691078447471,12442537538174802718,5705483893200744429,14970212685024981727,13460484591969550047,3311327562285636282,18216158970238725421,13458711577575083260,16103725869824868058,8003443130930952434,14968495180080729025,15762277582024683002,17668430144921582270,17500726404305468717,15834972661116513788,18443049642397322446,16073905351941693229,1653350061754413059,8003443129302054207,8141033886222914289,17562370448751791788,13915861109765268269,12784342529349569483,5747274228965549558,16456159768561453060,9871041827845419009,14412715536375571254,1066278875874168783,454377579868045792,4938335830530974816,18357303510009180082,12457788604342013741,17501986723333108491,3695419511358144045,14611520411913107180,14197072701649974890,17631627373016059438,12958893584004818689,2717272436425782452,4399511820305805885,17358878739146427211,3312256203709347772,14789618058723860255,16477778168212688378,278943853619642865,1765828319112197187,9508257647160150088,3703283499431490787,278979305620901432,4934532]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w3,w264,w4,w17,w25,w42],[w120,w3,w152,w4,w17,w25,w42],[w265,w3,w152,w4,w17,w25],[w120,w152,w4,w17,w25,w42],[w209,w152,w4,w17,w25,w42],[w265,w152,w4,w17,w25],[w3,w4,w17,w266,w25,w42],[w209,w3,w4,w131,w17,w25,w42],[w348,w3,w4,w131,w25,w42],[w3,w4,w131,w266,w25,w42],[w349,w3,w4,w131,w25,w42],[w209,w3,w4,w131,w25,w42],[w3,w4,w17,w228,w25,w67,w109],[w350,w3,w83,w17,w25,w109],[w3,w4,w17,w228,w25,w226,w109],[w3,w4,w17,w228,w226,w109],[w351,w3,w4,w83,w228,w25,w109],[w3,w267,w83,w17,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 437 [16009724622294542404,18104893917489546376,4464729781363520996,2892407153166536528,16481147750426025512,5425576427771537441,5045121318060706628,18157183509284853774,9654530711473847172,2159628095114311868,4688502427689115636,18123719886272730184,10070585856999311374,17374858768106163230,2512533277853507461,16481147716619931176,9359800411552353857,9548825897639853070,14756119516241759355,17652882333747693707,15113161715290458332,7148933469175615041,2142794293105901492,16989748708863340318,12973542921139372496,7767527157999456720,14755195335805746230,7767517534043102156,14683907098014336563,14754304600501372859,3702471065396300748,17960148730572905798,1017119433966755219,13742236374054064415,13884793238636904629,13236273591241425602,17346791671610458864,17562564917962017778,1742318828058831842,18073754133381906911,4464956987643237661,16499718672915619712,5328812031622265772,13456697205415232671,18167043914587637242,847788109905746795,805913370186264754,805030576006105900,11321551434324947982,13748874756978613740,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w268,w3,w4,w17,w226,w109],[w3,w4,w17,w78,w109],[w3,w4,w17,w317,w77,w42],[w3,w4,w17,w352,w317,w42],[w353,w3,w4,w17,w317,w42],[w3,w4,w17,w317,w42,w67],[w62,w3,w4,w17,w317,w42],[w3,w354,w94,w17,w25,w42],[w332,w3,w234,w17,w25,w42],[w355,w3,w234,w17,w25,w42],[w252,w3,w234,w4,w17,w25],[w356,w4,w2,w42,w109],[w16,w3,w4,w181,w77,w42],[w357,w4,w181,w358,w25,w42],[w359,w4,w181,w358,w25,w42],[w3,w4,w181,w2,w360,w25,w81],[w205,w3,w4,w181,w2,w360,w25],[w4,w258,w181,w358,w25,w42],[w4,w181,w2,w360,w25,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 458 [2661877734756346731,12404320541468462764,17430063049510629292,1287798754804621092,7740321007696555513,12672473678561473103,5561366934142397949,1287956023681209055,1287997564940968694,12699581418788896246,3310960259114992607,5899527624179377262,16091084253692820949,17320812213908161283,2158599664685768989,10101093179987768417,16162228000254577600,846689699673427137,16180237742460939436,14629500011558600834,13838643222522134732,9479144867281734844,10127690375264681139,14751311657708604619,13599970108024081484,3444284000224199756,14703703906954562319,16198546555597245636,14725363454047191120,4975545958805801728,213169214181627150,4992159313296361336,8901286028369610068,16072926940596422520,2440800979690424018,7342470370044541071,17019365525569821662,7161927881199937260,1594954637184536054,15335268080638824221,17569144517085143505,1287201644640804150,6655372272026374394,8057205645592634330,15335723329976914387,2157739711175717332,1953186874039585316,14563829553233516383,4547876123676878277,17541271084944445914,15336567726421782374,17456479242410906833,2266145345053248626,15734552508316895910,250403]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w361,w4,w181,w2,w25,w81],[w304,w4,w258,w2,w25,w42],[w304,w82,w7,w2,w25,w42],[w362,w82,w4,w363,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 434) (nx := stop_x_5) (decHints stop_P 79 [7058497215086293745,17608860285314385354,14703774621657537906,4547927133654752027,16273671290220564954,15815264319714309873,2124324761203711246,15788956127633567517,8871472019600645390,966595729628701]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ stop_d_6_6) ++ (stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)))) ++ (((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14))) ++ ((stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)) ++ (stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20))))) ++ ((((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25))) ++ ((stop_d_6_26 ++ stop_d_6_27) ++ (stop_d_6_28 ++ (stop_d_6_29 ++ stop_d_6_30)))) ++ (((stop_d_6_31 ++ stop_d_6_32) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35))) ++ ((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 stop_l_6_6) (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14))) (LevelN_append (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)) (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25))) (LevelN_append (LevelN_append stop_l_6_26 stop_l_6_27) (LevelN_append stop_l_6_28 (LevelN_append stop_l_6_29 stop_l_6_30)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_31 stop_l_6_32) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35))) (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 831 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w13,w4,w187,w25,w42,w109],[w13,w274,w4,w2,w25,w42],[w13,w1,w2,w25,w42,w109],[w13,w118,w4,w2,w25,w42],[w13,w3,w4,w17,w25,w42,w109],[w13,w4,w191,w2,w25,w42],[w13,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 326 [3594258298095702417,5828540701609157150,1867051093827920355,16293518990286656782,3684757163699584529,7113483010707460321,12804333763754144539,14281864747298396930,3522434347393462817,11035269597191036771,73480367887681941,5766015380839466558,2044641332376724736,17368995111382702967,4521248355514018819,360539025711049835,2441828455844352177,1518294376856544542,10419417702623879345,22519441268533593,449805084475674629,8582840568754761824,2164842398401132123,16216073587409166819,2355978754650595622,3823048307671106846,123422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w20,w3,w187,w25,w42,w109],[w20,w3,w17,w25,w42,w109],[w3,w4,w2,w187,w364,w42,w109],[w365,w3,w4,w2,w187,w42,w109],[w3,w4,w2,w187,w25,w42,w366],[w274,w3,w4,w2,w187,w25,w42],[w3,w4,w187,w364,w42,w109],[w365,w3,w4,w187,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 287 [3463242953897416977,5828540701609157150,10588262061980918243,1243241347068375777,16509670545071561492,16502629571802292994,10511997693456428593,3321860721514287329,2171266213712146923,14009974016363540965,17514766008994612565,9120037268296360720,2171268412949485281,4821400379332698362,3594243318355171657,13311147237671297566,10615867457384766136,1816457367816049945,14564115505919420686,16253793572038550981,16279124979361054354,16365608127522005336,16221563308190544673,1806258138772565553,5900311540272982318,123422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w3,w4,w187,w25,w42,w366],[w274,w3,w4,w187,w25,w42],[w3,w4,w1,w187,w25,w42,w109],[w3,w1,w187,w25,w42,w109],[w4,w1,w187,w25,w42,w109],[w190,w3,w4,w187,w25,w42,w109],[w3,w4,w187,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 318 [1243292632651536657,16509670543332838932,10511997693456428593,16380469606697984318,13698236125822393889,1806281150484586979,2970468220000611865,17703959168183277865,16222283827926274307,3899197789704347984,361100466112376374,1146463056304485093,8012970220897141184,8000882172949920878,2433689137651322457,7147461318924371378,10453508345115783295,3905110922996232161,2175771905140568606,16379841583725302242,14680522853403143713,6159119337767783265,1050070213213131415,2171229968711993751,10851780703438862155,1031727098131178862,7450675970649777489,517390]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w118,w3,w4,w187,w25,w42],[w3,w4,w187,w77,w42,w109],[w215,w3,w4,w187,w42,w109],[w367,w365,w3,w4,w42,w109],[w367,w274,w3,w4,w25,w42],[w3,w4,w2,w364,w42,w366],[w365,w3,w4,w2,w42,w366]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 280 [449798134005061977,6766940915835629664,29087950928348416,17667751593354162630,1004544338160575751,3770360496120915541,5995756982062366389,16581780931650868021,16012317925086471712,14975281604827885106,3683471599510355931,2193502967975064555,5900346708455208421,3184819968198961438,5627222712220078307,4472612221387677205,5828102758739091939,16806890522260353505,13732004348574260757,16293513484075571548,16380498613462310481,4086140480220896801,16797883327346434955,2171000977083767207,482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w274,w3,w4,w1,w2,w25,w42],[w274,w4,w1,w2,w25,w42],[w274,w3,w4,w2,w15,w25,w42],[w190,w274,w3,w4,w2,w25,w42],[w274,w3,w4,w2,w17,w25,w42],[w274,w3,w4,w17,w25,w42],[w16,w274,w3,w4,w25,w42],[w46,w274,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 383 [6488013696957765977,8903864478631927386,6564298352619657145,14246488443326633663,17472741448118741601,16502664661484888696,13538261460846523701,3594586026065408487,12876991117361537566,13141334343410694599,13425476306428767895,11939545714987307461,15627444193046715484,12808556306698186712,11979309323414259125,13989520303709276570,2996241362849440964,2184550471048553113,6561205566177958410,1004797365528672542,11664919180948390277,3687930839653047388,5900085915477628210,13767818666744946256,1233460607296679446,2157820373408174303,13848097379199345334,2171266188944806369,3833092495363036245,1233460607828746782,13377197443849080339,16556580377802675637,5487839221075567600,5486047743063247906,20483021900]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w189,w3,w4,w2,w25,w42,w109],[w0,w3,w1,w17,w25,w42,w109],[w16,w0,w3,w1,w25,w42,w109],[w0,w3,w4,w125,w2,w25,w109],[w189,w3,w1,w2,w25,w42,w109],[w189,w3,w2,w25,w42,w109],[w0,w3,w202,w1,w2,w42,w109],[w148,w0,w3,w1,w2,w42,w109],[w0,w3,w125,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 455 [14680528349878655457,18220671070140174182,5821641651593690128,15821393506273463308,10761793942817313209,10312136664145793113,1014732761817355035,17848058940442747701,5977139839111365032,7779143456090300705,14244973947951733521,169745147954180961,16271082218004357941,1376851895490646097,2890807406425870862,13241204344143892510,18429410531262841377,2886608497370931957,10336340222946899122,16666497845639914167,3796783297861239473,4159217059489085379,10454397726686167931,17734601572928893385,8205413571958354611,2157271688850582305,11183039352438699319,7045236967144529567,13990368982355623839,10379892195981307655,5790259251233816830,6032279450050311685,3342148893862779123,17358783882603913003,16582925837405382320,3618130138191016624,9474433092172853262,3106987533688258159,5425456515835410635,1043739087227500235,14447670233461284651,2484997438000130487,5416593622271404843,70283749752785707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w44,w0,w3,w1,w2,w25,w109],[w0,w3,w100,w1,w2,w25,w42],[w141,w0,w3,w1,w2,w25,w42],[w0,w3,w1,w2,w77,w42,w109],[w215,w0,w3,w1,w2,w42,w109],[w189,w4,w1,w2,w25,w42,w109],[w189,w4,w2,w25,w42,w109],[w0,w4,w125,w1,w2,w25,w109],[w0,w3,w4,w2,w15,w77,w42,w109],[w215,w0,w3,w4,w2,w15,w42,w109],[w248,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 348 [1957697096490594530,5408310228197962418,12876556781339439330,3111426259531231924,6986455860969173471,8082602107359847697,1957674201142912263,6200998669524071093,6226058444972316430,17888116779844984589,2186231943406871815,548185670941017395,17525567966900281573,4322669711149163290,1023565315546540531,1229008190538921271,3906452327087610137,2168784370884796974,2157817056755850779,5990687888545866248,16384970500391779859,16357916149373279777,3823048307671113249,2157701672151081502,12835742872827011592,8225580992693412788,12957758500078626959,13563485768590340321,7346667420031999979,18355479930084646669,14236090533329368208,10740693571907986832,7774749977084768110,989828605726]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w3,w4,w368,w2,w25,w42],[w0,w3,w4,w2,w83,w25,w109],[w281,w3,w4,w17,w25,w42,w109],[w281,w3,w4,w25,w42,w109],[w0,w3,w4,w83,w17,w25,w109],[w3,w253,w4,w25,w42,w109],[w3,w4,w2,w279,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 371 [55624915106186729,7306246314159770704,6951031148615071093,2339188335218640384,1061480384650419035,13989239009306657474,2371904005871444202,8225180065778604279,8939140272918671586,7818496810237521015,14035103114591265132,12745614948949100210,3536752976932133765,361099650791529246,7787038780084663013,1289442495287203521,2801523626277462846,3823048307670864097,7751524130875433502,2465753737082907709,4764913182203264940,6561223193856537102,16378200032058528347,1233454265078690768,208606088636800639,2441814578901364497,4472688039356982558,2441884359438048789,16072593966336267038,2194350434447053185,6140186767398208229,8351456237966283603,14796255989810193694,7895707083605]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w280,w3,w4,w2,w42,w109],[w3,w4,w191,w1,w2,w25,w42],[w13,w20,w1,w2,w25,w42,w109],[w13,w190,w4,w1,w2,w25,w42,w109],[w13,w118,w4,w1,w2,w25,w42],[w13,w3,w1,w17,w25,w42,w109],[w13,w16,w3,w1,w25,w42,w109],[w13,w3,w82,w1,w2,w25,w42],[w85,w13,w3,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 419 [3328458315016293859,2161678219012681999,1089361977972620584,16361311579433480674,690626699252867313,10923076901783967120,2158825767839996607,1227882641085358168,6677151346198692320,7502424965696478411,1015974566688463692,9302494634547188632,2387243364461056475,3106980727943680225,17808168762179125730,13790886417195913643,9358242276604584587,10923076931303070072,365162177714259471,584343120968024336,6929776151711747374,9358335076648143616,13970578547961965434,707664058368778422,1549764940934542603,13542928493932830897,14047537301065061760,3612764360028786187,3705369650451952031,16191857990830890251,5890851394171396374,1805366255032992197,815347867842556427,17373498935430292021,12763820485432316224,12762675653360963090,1274838797168352785,12737834627672224433,2169343115479888353,9888677322695139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w13,w3,w4,w125,w2,w25,w109],[w13,w3,w4,w100,w2,w25,w42],[w13,w3,w4,w1,w2,w77,w42,w109],[w13,w190,w1,w2,w25,w42,w109],[w13,w118,w1,w2,w25,w42,w109],[w13,w118,w1,w2,w25,w42],[w13,w3,w202,w1,w2,w42,w109],[w148,w13,w3,w1,w2,w42,w109],[w13,w3,w125,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 442 [13165079974575287074,14780615291070494657,9358199614792710087,2866473178238757670,17632920483701831618,2157240900867816624,3404469577566682280,3122467547908356034,9345453066156048800,6201259101677536714,1951489107658125355,1765938233169937950,17308829060405911568,18267127208958656281,16335146915741370288,7112183485491325824,8266126403369474445,9625774874116694683,16505949099520531609,2017853976028033024,8935818899742733851,5958309774101159103,8574885026758732587,13371324239467622624,12755900168412924306,3099235962806010546,12699635289819373611,13596435629481966770,11171421526342245388,15600767515168171723,3125734291415085296,15181866032311625229,12741439996228731568,6981339944376738002,3652658661342197291,18269077418130002482,16428565694483783487,12877115970526129024,3135275766511743676,8956865999819194155,11212705489270766635,13241340363875028860,13380961620116340962,13240832183342643138,15850894851331798978,1000024875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w44,w13,w3,w1,w2,w25,w109],[w13,w3,w100,w1,w2,w25,w42],[w141,w13,w3,w1,w2,w25,w42],[w13,w3,w1,w2,w77,w42,w109],[w215,w13,w3,w1,w2,w42,w109],[w4,w191,w1,w2,w25,w42],[w13,w1,w17,w25,w42,w109],[w13,w16,w1,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 460 [10172361128960757133,5425580655077696296,13270842437501376397,13218831071400212914,4583383176590360802,11529526486844420111,3110586629590076296,14628457036623446395,12878538703675830475,6681569145200489401,11275629242652628251,13382587863000628011,13126729265927799225,8618533076126624178,1089323020403729819,11172679766309294299,11202437307579144973,11172601209961140432,16201026006355717901,8016394141788328480,1809870590158714422,16128442300187348258,4322677176019579903,17578587649931704317,16789442500939199803,5827748704284246096,16164849645194860118,31648755115491600,8192530180393541147,7041221568921448887,7148969675698763383,794053347537707531,12912020509262683632,63246297620745056,12733421485200303371,6920718758129480224,3833568096450306611,3702206550289753915,16190529398727909558,5815555258871853924,10439115997549650096,10439098405346806625,3702047614385717426,2826911687207235810,37]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w13,w302,w1,w2,w25,w42,w109],[w13,w82,w1,w2,w25,w42,w109],[w13,w82,w1,w2,w25,w42],[w85,w13,w1,w2,w25,w42],[w13,w4,w125,w2,w25,w109],[w13,w4,w100,w2,w25,w42],[w13,w4,w1,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 390 [1175533022028554620,1232609786036162957,13048355412736283571,1031357470773305777,1013787462081917564,11248602285386898203,3544644189089913617,3914168976068309521,3617240766912725531,16220578145772748627,1274822031412814257,2428036347913444318,12759579428617577246,16365547791282450705,12834750633426492961,12907847725577608737,13240832222887919841,12818572481941455281,12806750438319421377,12804433197280205601,5420963636435426080,8942877942568068898,8946113752545311563,8582483525081226615,12698826552548986651,7053113166485589505,94577042656441856,528986409949003856,13114588179222890014,16406621581597587313,13065030678874627681,6220508179696524787,15489345849677797206,8727402386687124405,3337255484495197110,503373242598]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w13,w282,w1,w2,w25,w42,w109],[w13,w1,w2,w25,w42,w193],[w13,w191,w1,w2,w25,w42,w109],[w13,w191,w1,w2,w25,w42],[w13,w202,w1,w2,w42,w109],[w148,w13,w1,w2,w42,w109],[w13,w125,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 444 [9880327773051496745,14275385365736794913,382974800936799543,2049620634396007195,9003816126133763356,13092471471565281677,13242302532016628165,5840695590480099185,2043357819725788699,6732722938886642517,11032509952929774437,4030370852215196,1953437280496557083,14950827508428202806,1968548142614514064,535930304230704411,17983010257895390990,10511294404026735062,12689908014852976904,2159707881293483445,6582886930448892089,1980459846267416604,2021197798964956557,14667389305360161883,973008108225876182,11176533614896287003,2574668552962710331,4255458954374221606,1953202258815189688,9347227739882631211,11185167989513543707,2644519226665810843,2160799606684037683,13024367228978521049,9348557833865310644,14487500428477475611,12804492080252359135,14697811779316265404,14684973657406878904,2457132049967931211,14275385365729787516,194425951390743351,1005624006430273621,8192811329282780105,12876065902383826715,8951943262562625971,16236559]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w13,w125,w1,w2,w25,w109],[w44,w13,w1,w2,w25,w109],[w13,w100,w1,w2,w25,w42,w109],[w13,w100,w1,w2,w25,w42],[w141,w13,w1,w2,w25,w42],[w13,w1,w2,w77,w42,w109],[w215,w13,w1,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 475 [11207139193989570172,1980487741004807195,17994268768740998926,17853007361854356400,13380959939842767872,16797850129812009649,13270730530478562091,13019795590194174849,17417903062486596019,12835742919376903015,13262581001725616692,13226398428350351569,1957802162832218993,1953202259622566811,9922754582099898599,13022003982348524407,16501665880562277267,12899389010287287040,1953378124515385443,36503843744363819,7999432939743010935,9286440084406589181,17501464016269613851,12682645658947034070,9419328030923157507,1953156773526482987,13262182467522730795,11591988075029339009,1953178069562604723,7294535643820047727,9345453073504886127,9419308819019837878,1953262313590076971,1979198452917803895,940781403508259702,8578619315274321211,12952210716398783247,11229155837663097785,5402929107377189839,1032343603615162231,6886282415709379951,8504292192355553133,12949773052818107743,3908157866079876467,8799457211629058870,15416866482287764323,17834205870255231203,4268136181025558771,4284958464117986224,1968637264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w3,w4,w1,w286,w25,w42,w109],[w20,w3,w1,w17,w25,w42,w109],[w20,w3,w4,w125,w2,w25,w109],[w4,w1,w286,w25,w42,w109],[w20,w1,w2,w17,w25,w42,w109],[w20,w1,w17,w25,w42,w109],[w20,w4,w125,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 366 [3135270661370489617,1346863273552519651,9286793109110326264,17450091991549066171,3819867243649600029,1374475844152677155,12733845543500780050,8864494624624993152,2346138109826467256,2536936693174390830,13996409334119736147,7740318361169962675,12370027740702385330,8409548899267818023,5413899563964705566,1258645265478199074,3905386323857367515,2175771905140568606,5828540701609054690,12761937874129920483,10955992047661687089,16509670543118575670,3595282224710267697,11664060268540023587,3905149422284193307,16365606408532193822,3328693409746886433,4405598928132967986,2429730325142946482,2428128661172695627,16317144747488543275,1029964780245562546,190251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w3,w369,w1,w2,w25,w42,w109],[w10,w3,w1,w2,w25,w42,w109],[w85,w3,w1,w2,w15,w25,w42],[w3,w4,w100,w2,w15,w25,w42],[w10,w1,w2,w25,w42,w109],[w4,w1,w2,w15,w77,w42,w109],[w85,w11,w3,w1,w2,w25,w42],[w11,w3,w4,w100,w2,w25,w42],[w11,w3,w4,w1,w2,w77,w42,w109],[w4,w1,w2,w370,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 473 [3103070039894989073,13524681376373021073,3678966035969598315,10456279901099799858,14067287627339512763,1020940887889397697,2029956971090352924,2029747028542299179,13487079247337761579,17357634516878560811,13668930373344313283,8888432154865415097,12815863268311933151,1980417783997789111,1950535671459224539,2467237258130570971,8867072112034855899,3133131138885233451,1968835607364849076,15817407407429755578,11181114391253075402,1275278152617925435,1953467172413770524,1953466145899846428,13270730534505094171,12876276986766013105,12804211691851264433,14533610441721098674,13957162883273044401,4286012533526606257,17560583553531484987,13235967214645910029,12948864444509960627,16977228347502972153,11185180875856518123,12991125302080871403,13785253044287150921,6127630519113587555,11592048899799054768,8907235066704956917,1953326642690251676,3705826699131214811,13668914940739726774,13283518574559605175,14567785431036758609,3106226229290444229,13510661111240424328,5588325965996340359,961816615269899579,9507637233974358239,5596925192508775324,16748325164099309204,16158494123190918657,15447787314823]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w11,w4,w1,w2,w77,w42,w109],[w287,w3,w4,w1,w2,w25,w42],[w118,w195,w4,w1,w2,w25,w42],[w195,w3,w1,w17,w25,w42,w109],[w195,w3,w4,w100,w2,w25,w42],[w287,w4,w1,w2,w25,w42],[w195,w4,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 433 [17769967433419043763,4255294158400080653,16072849047370611541,13743219966607602864,12804260729040462782,14105079480490112067,13020152321781992953,10923112419585553331,13442016325459349648,8905753014453701416,12725269943286798265,13093572392064675061,14391917112834435590,13187604829552817091,13308737999727063164,5830327090174200616,475635310979025273,13382590876492599993,13270837596326971321,13308902926509585602,818316106185669048,17751835404253158155,17319538081634748498,9825590121881870956,13164276465761746813,2445988635964061367,15140980965940273650,2648861066688513225,16556580840242981413,14013930232573748208,10028159901294601412,5570473414185749324,628013652780731468,8136034684919359664,13188633662002824960,8611432040595587559,505484475637972269,1306239867269119159,16378298478439420449,8345422409382650832,13093573106670394144,3180319631349168839,2172840739048028972,7501643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w195,w4,w202,w1,w2,w42,w109],[w195,w4,w100,w1,w2,w25,w42],[w3,w371,w1,w2,w25,w42,w109],[w372,w3,w1,w2,w25,w42,w109],[w190,w3,w4,w1,w17,w25,w42,w109],[w190,w3,w1,w17,w25,w42,w109],[w190,w3,w4,w100,w2,w25,w42],[w371,w1,w2,w25,w42,w109],[w190,w4,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 477 [12853891516094067123,8863843523650880692,12819409275223257318,11172851106193002980,12902547381114482911,1115539173123502327,17439374936236851443,7555874174631301696,2462108928122473339,1093667661456817787,14390343071365654454,1501718980560471988,3135270747503122722,10172262173058485147,10650117274690352939,12974686725704594312,12876849836873397942,17580286795272860346,3536750129817686241,5828268708084144401,2577117487564238862,1312010063947935804,17740460353305774859,13460327858706830011,2788127352805978822,12816975208680983403,6594729353886513255,9018502821328323920,13288832835554296296,14400769028326196358,13063900808922841640,9419326607321617073,5488667917101155530,9417673660765953835,10037550563025701964,15182217352600670028,11190120830400518296,10167851542029083277,1966748244216873656,1953202258931555115,13021234920328755895,4261726548951507593,5437921700651249890,16222541056202712891,795797018663592640,2582361185161276111,18191132371006420311,14112815328615051260,17455186125485190178,131164243745565]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w190,w4,w202,w1,w2,w42,w109],[w190,w4,w100,w1,w2,w25,w42],[w289,w3,w1,w2,w25,w42,w109],[w290,w3,w1,w17,w25,w42,w109],[w289,w1,w2,w25,w42,w109],[w118,w4,w1,w2,w25,w42],[w290,w1,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 400 [16479571204545557171,17488800130904797872,8875331218173916720,16481093203673417312,3135905816510052049,3527078335915029176,3110609771134390059,13856497934033663829,3102640580596564660,17489871948249508614,13270817248223218461,14030052820816934082,12795176370895813044,10583829801793048821,6454382378509384059,14602390020491576729,3327174033327021109,3338103159575698080,707663701936373936,8600573492789466496,5169200278653982845,409928013693846651,16694896464510378103,5787656297291593265,3615882410947896094,364230071061198094,4467783087636107601,22774186232537094,6270529540884613112,3129070318877061847,9761657771935889195,12745331944980965238,13238331251541941749,4646443552532313525,411929514502083707,5790322217946820693,3765896539]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w290,w1,w17,w25,w42,w109],[w290,w4,w125,w1,w2,w25,w109],[w3,w4,w1,w17,w25,w42,w291],[w3,w1,w17,w25,w42,w291],[w3,w373,w1,w2,w25,w42],[w3,w4,w181,w2,w25,w42],[w3,w327,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 410 [432454149040111845,6582990829263005479,4331890918502041211,342824723366509943,412034821984706566,6919612633863812432,1953290272262612304,9360498794484789883,16337287811566197723,8880005515043792832,1138226948169797422,13051240340264897734,9606972792011995831,6363674747226010341,1519143639301117528,10091993377781692485,4706630770422924422,2159526970197234753,17431313777434945628,5225897979573454919,6586586285547489399,6251523523168687756,9679790911943829637,16369320081305466199,3594642028359654945,16293515349329044267,2173847342157012529,869489482598884024,2207294546002224353,6677182528540781148,9419372117945028842,5958310099182159403,11277172508720762373,9419297333947937536,3145137397802115115,13087508123834076316,964069858386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w332,w3,w1,w2,w25,w42,w109],[w3,w4,w1,w374,w25,w42,w109],[w198,w3,w4,w1,w2,w25,w109],[w118,w3,w1,w17,w25,w42,w109],[w332,w3,w1,w2,w25,w42],[w118,w3,w4,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 390 [1014734338490208481,16501791435273670163,3876093135112635648,3340158262379699292,16400793943069249696,13262553002939522593,13623155574230231938,11277060943549311746,13527608886396039904,4808257105790020098,3119481956286513076,8265180504564173380,5515586329260030983,17306049150486563618,3111427382586697675,15411560882617049207,14750918944869234354,12157663700561470917,12683407604707578336,7149073584108865984,5768494970984067584,8635089783094815477,309656939439120519,7999598297164040395,1010899838735943637,13105769721162293388,2171266214079364626,2171493813115362859,1226477878537757155,1009105401164140768,5787399232999710843,9761470830218020789,13293353998110195840,12630464661536399429,131122130030523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w118,w3,w1,w17,w25,w42],[w118,w3,w302,w1,w2,w25,w42],[w297,w118,w3,w1,w2,w25,w42],[w118,w3,w4,w125,w2,w25],[w327,w1,w2,w25,w42,w109],[w4,w1,w374,w25,w42,w109],[w198,w4,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 416 [65303191104848104,1011199438721167240,38338806136184312,9786577317357690571,10141182788494446350,12613664121563924608,13312778809434953149,6421571817522070876,3421806594057670800,8630973828203675755,5624927624658210940,14178682603569990780,14023126739173169335,10055299332763647015,13803778922836768953,13623152171535499388,8898122738288034039,14757306931610434736,8902345755570424955,3102606083598306187,12370134370929926834,2158880845764183179,12818003083311917992,12964087498798285290,16181680117173340138,9224868336738107491,1953274370329851947,6940522998351469431,8103670421116126720,33028256983023734,2162493268064985307,197522534059323595,2165590248768199454,15264669994047970824,12684455978912412338,13771452602294218812,536051983875244156,8133724256786197383,8133632035348731787,57456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w118,w1,w2,w17,w25,w42,w109],[w118,w1,w17,w25,w42,w109],[w118,w4,w125,w1,w2,w25,w109],[w118,w4,w1,w2,w77,w42],[w118,w327,w1,w2,w25,w42],[w118,w332,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 431 [5696492469227914305,10585726326456582963,456275903438687408,10096885706872289376,17858477869332750469,8071593320491888640,18167290002891804167,16162327522536673473,2242916172152249844,9461925180032811634,9040955326174268934,432429261669289992,5766815168433454432,533403189968329759,27109927287717984,12876362814238881031,3110595851000656305,3146656780146322749,1982343313904839595,16145258616365730603,13051300796502766256,17831917856274317559,17497282864814476128,3121550554857745248,12819544353482189611,6004148285958444009,16169013431935696908,12817375935280383536,386498063174139993,12886864539346298126,8771241902035984873,3276137152335428023,16154960218503409782,12539940970329837663,16334779178213881359,1530674873438313987,506092437086724181,6328084692367777287,1113919973438673120,3110699474564014774,8540927572147121015,1895]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w152,w4,w1,w2,w25,w42],[w118,w4,w1,w374,w25,w42],[w118,w328,w4,w1,w25,w42],[w118,w4,w1,w2,w25,w122],[w118,w198,w4,w1,w2,w25,w42],[w118,w198,w4,w1,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 289 [2441828593770344929,2159491494767092267,3134754604096086413,3109141244013652788,12333310654880590763,328203266923831779,13393846040845560590,70615503436516866,16158399846575775275,5035168285390282369,2164491851780719616,16153004619522383403,17498782079910134,8246661624420688075,12875318516449419,8133635968847578923,16149392786312949872,16153052279319760049,8574869566709593985,8083244314444663691,3110674590183982336,16167936615726049397,17853923400636433073,13186573252144443488,12684591623457081100,4479680919569478328,9286469908419314152,914758619514144671,46]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w118,w4,w1,w2,w17,w25,w42],[w118,w4,w1,w17,w25,w42],[w118,w1,w2,w17,w25,w42],[w118,w1,w17,w25,w42],[w18,w118,w1,w2,w25,w42],[w16,w118,w4,w1,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 403 [13249661864323711248,16163425113719250423,3352842490700368000,6919311923511212331,13219770661298304888,5859470216610731895,499088071276432900,6341341993073930336,17799771023590051936,14631639419358805277,2159319761271266806,8896647887295899694,37295743920727926,3816941483970789512,13598628540551037664,9223913764842012812,917802165503294734,436668282840349487,17871551112936455627,3815923132331581282,7934768468954894815,779649939247981023,5731078875769459167,16275951653731823747,17859250950512959242,17158134913426841117,13245224814984002941,6088725993579937884,311124473660069462,31648755115491648,9833478311792108008,1010890400144580614,9547358728976719624,5827681589401749022,432455601294218512,8462358628674701063,9833478311792110383,485238]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w118,w302,w1,w2,w25,w42],[w297,w118,w4,w1,w2,w25,w42],[w297,w118,w1,w2,w25,w42],[w118,w4,w202,w1,w2,w42],[w148,w118,w4,w1,w2,w42],[w118,w4,w125,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 410 [1778931426646101509,16077295446506103776,369046659130216689,16946813431012418830,15525613792480256097,8604064930351572930,13229168264416985206,6298003597774518386,10022964041447641461,18239006433280984832,6271069450169973623,2157910329239784199,8631034072339020847,8103681607752711213,1083317019795684535,1115485400634239152,16696549695699758592,15928665344482336513,13596503809749743552,8275306524301556748,27872679951121591,15050795818859586406,17870391829491785223,2157329800631852573,533401703820230719,14627915662470184491,916424747945943243,917805252948839171,14684845014521203659,13596414686287150256,13596383540255252364,2199976247874800396,12370018942777995954,14508258772627143346,16275869285940427927,12886969036371458187,13118811890616694727,1021051451640230124,12819543813508246427,2737473023998393]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w118,w4,w125,w1,w2,w25],[w44,w118,w4,w1,w2,w25],[w46,w118,w4,w1,w2,w25,w42],[w9,w4,w1,w2,w25,w42,w109],[w27,w4,w1,w2,w25,w42,w109],[w3,w82,w1,w2,w17,w25,w42,w109],[w3,w82,w1,w2,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 377 [12876440231781511723,17862044348904026810,3125770488890396512,17878760523889803743,12885557101130731037,16840350849335762562,3130761190536897200,3111190391855871787,8770612628235431303,3137727400074338994,3137312268085267243,16752794538977910663,9231965694004271984,6201310844748651272,1066175493788840632,10055168561225166095,3817030449295689906,9766285537949023368,11032571557824000727,7582139348915133329,835699864486795561,12732152994074005339,15113442378799689963,12770905750790265055,12879082253261582770,10570195900973259698,13042472062431224630,830086751748206674,16100634619590712219,16337858449544230641,4255509378231929796,6125372396690059611,652450293101366768,6201181053576139295,15784583766205788639,8867055344218266395,3319629143324442139,4661701376899935259,2612566188499419572,158227634065387796]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w85,w3,w1,w2,w17,w25,w42],[w3,w4,w100,w2,w17,w25,w42],[w3,w4,w1,w2,w83,w25,w109],[w3,w4,w1,w2,w94,w25,w42],[w3,w4,w1,w2,w17,w77,w42,w109],[w9,w4,w1,w17,w25,w42,w109],[w27,w4,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 445 [2166709575633213569,1980206267626098203,811130557849893646,12974337555830147867,3539758607574441521,16177547658707198494,13236569402246254608,9187431545441530290,4656903029857650699,12517598715804209156,13028543602936667228,6567849656765957313,15788250473644628763,15544208461227875099,6987184960603207603,13093388375352367963,1115909682851598768,12686388778511872443,12881069750334042817,17428791958015558593,13959681512764978121,12387984269787658954,8409543058339375899,5781321165449343927,193687885530116187,410087564005869102,12745204606632791899,16069319189704981313,11945178667830782705,8432141458269226011,16109643820333749175,18397016502990124529,13743802776631082781,12415282739713989054,12889497139284414272,15434786689988931863,792769141483491875,13614908387845946142,18370709593557769712,3310148883103612701,13573298484836764432,13321893143258082827,12889496851163655667,8893513809843171605,5766926540116014603,17344400875763839064,17343560089428766765,3310340021896040493,12734966644368138096,10389224604666215355,10661062319476966111,16022429499]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w3,w302,w1,w17,w25,w42,w109],[w297,w3,w1,w17,w25,w42,w109],[w3,w82,w1,w17,w25,w42,w109],[w3,w82,w1,w17,w25,w42],[w85,w3,w1,w17,w25,w42],[w375,w3,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 399 [16267052368701550977,1019980665548905968,1900269465943167061,1518299316808073009,14099753809434624709,12881071380272855754,2536936839841056006,13164270247913501523,12880906722497733312,8147260431134755616,8223767194117492962,13884794256832296887,14611008424924635314,13164798156793908074,801842250551320432,6564015502777180727,795992671069010673,16502598480250077919,2198001814315533571,2243095062010453996,17538218788520927506,17313055571204907309,17668504453596197165,16249234975086559533,16103497929466967991,5849596567318574594,13249996020916608785,4040537230371652848,16330384252253106718,1014191600435323713,1274850695006985720,12755002816961712863,2171266635035816112,16415952639530939403,18157144784879410980,5766070003185098290,361506247662719006,2164874714188952421,4901325854436975414,8121208406162848950,1429349200]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w4,w202,w1,w17,w42,w109],[w148,w3,w4,w1,w17,w42,w109],[w3,w4,w125,w1,w17,w25,w42,w109],[w3,w4,w125,w1,w17,w25,w109],[w3,w4,w125,w17,w25,w109],[w44,w3,w4,w1,w17,w25,w109],[w3,w4,w100,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 426 [12818104784413657910,136967214476014048,819855292164662790,7859589917755760483,16081803475790785331,16089966510498250514,49736296914006306,806989733780942390,9231898878564774067,5418027212570938214,13744054655238681779,12403526852692324528,823227219096415307,12735252517260242422,16275794795603038752,2237055100506934032,5472205557668651186,12860910836924771106,2675946583491772640,8879773877851261726,836858219776149368,2356421315891606047,17857348190646440671,4254506557159235885,13164216009590234931,16089966510498247600,5125904868924502562,2573845528450909195,12722423621895773963,16480843335992849382,12857332436906030065,3311311533013897716,12747072345482650785,16087056557169567422,1019696665176459810,2355984189022723851,2193785946136306187,5413522512998948728,12732457960128521394,5452753237426877120,18141112788071460012,50947963114995639,816582087392907275,2067679408203761182,3314842887036866576,16190441417474093067,3310346709324793345,13992111245925474114,124784139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w3,w4,w100,w17,w25,w42],[w141,w3,w4,w1,w17,w25,w42],[w3,w4,w1,w83,w17,w25,w42,w109],[w3,w4,w1,w83,w17,w25,w109],[w145,w3,w4,w1,w17,w25,w109],[w3,w4,w1,w94,w17,w25,w42],[w95,w3,w4,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 471 [16501485924534828805,8890112789965404944,9159763433784659831,1009614961973286491,6919226056761173038,3665780503740293855,5842664084306616496,815157103366837585,7052833713269289445,6221248673768138526,17729297773104940887,18157246734830809645,3311221097452957876,2583099018263231251,11316156842135909330,17344138560640322461,13456860332310695965,2753073959270531782,2710929141337840423,3317813149568988114,13021234432174918523,836837247666321331,12948046539344884255,7713271418488696304,4840792574309108587,3182931194539633452,4588054953846517515,814908398782951613,5993711537840327492,6783465793363856203,8299554336349012524,12889877318543290546,801836577501524448,13527454775792837810,14175862897922214700,5134159510452353738,5787137618835728379,8890112390535710725,72340216000667511,2161921383200763905,5457149663099351051,3311284187474624608,8598850806584441762,1031625467627436117,6571560046039421969,2164874970051321424,10439074902532059622,7258601139520034384,12988582351783463710,1704751523429247]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w3,w4,w1,w17,w77,w42,w109],[w215,w3,w4,w1,w17,w42,w109],[w3,w202,w1,w2,w17,w42,w109],[w148,w3,w1,w2,w17,w42,w109],[w3,w125,w1,w2,w17,w25,w109],[w44,w3,w1,w2,w17,w25,w109],[w3,w100,w1,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 442 [3698391604983340853,16622836749339591391,17661416815565545073,1359897376435037684,7979195209036550996,16099580178093760286,361690588309112866,7279896371726206036,4518213641070392866,4265950313122784235,4265442241019097827,14685874675066024883,336833715424706235,9684912330785444869,9801997624930107832,4268035337884285824,828865207256169250,16771437936351649272,10211927996527821808,16370016262858105051,9489995288878124571,3311186079104122291,13295104284938482675,9277055196960961716,17936586890730531595,4818760541541687125,13320464465599890225,17501465627227910588,3351155209803354016,9844057928753014811,1980600811306671067,7713400309071819579,6192705036153698411,1045753067993055967,2007353884020684827,2575710235764071227,13389678571747969490,3351162466815125969,12881113500474902555,3207340049631546240,13022196788194423016,13194222322488675764,288260132683197809,15119627590389432411,1972841128134835905,254546932751]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w3,w100,w1,w2,w17,w25,w42],[w141,w3,w1,w2,w17,w25,w42],[w3,w1,w2,w83,w25,w109],[w3,w1,w2,w17,w77,w42,w109],[w215,w3,w1,w2,w17,w42,w109],[w9,w3,w1,w17,w25,w42,w109],[w9,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 528 [1958645517374259584,15783078163821349768,4818829730979191680,13310379952004694965,9814520060162127857,14689490431226196192,1953265011959733195,2268425429343615947,1969215547188819340,1958645517464117051,4903154132178153704,9314252424095237192,8676425910573840635,13118705277655432631,9192682140665622961,6601533076553446834,1106615031064698748,6557511603274708411,13093388375625363471,3312431728936077777,4259247659234065524,13133305070830633695,13241069670544505521,17704131412570624245,12686458848385243984,14087817153321042161,17852285950327721783,17562647919565934336,17928636125762508128,4543432669543763075,17333383029500891896,10125209954115587357,18352413392369609707,3311605345754099538,2252999240342367380,9173662219906733388,4562978954781164535,9510212097566290168,5976880540357607925,7366538317587757883,12835512058585997115,4292198421033603827,8340617855757782843,13744617604984844295,12987048436994850483,267815809043413827,6031364501535961173,3929552267483590837,6638118592806280035,12734063580185227355,17704694380303965056,10013118540952622125,9634820145447565403,12808739112078932655,14392316660696465639,12979165166154474939,10590128018272103923,13046862347190293215,5971591914879038389,3310246147518520100,16106330175726346085,17560063512953162066,17346830983446115629,17667041613469177133,7124437522090844895,14151118402944221362,1103646563260149947,1103646569142481077,6209884121650491573,16102108053953788731,7124578259629750370,18186343692828013498,16138136885332530733,114]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w27,w3,w1,w17,w25,w42,w109],[w27,w1,w17,w25,w42,w109],[w3,w7,w1,w17,w25,w42,w109],[w3,w202,w1,w17,w42,w109],[w148,w3,w1,w17,w42,w109],[w3,w125,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 497 [13289009247818353419,6365847260802462565,13261909229397141512,9635552032640946416,9394327534368254043,1670261223602060334,3976101991426454239,12732103250464750476,9588097833369616256,614093197156923483,16071945985277092319,16085462936347260274,16072070734447425138,18046731897701005426,15505326662405044013,13616402569250192395,5833585433237994251,17658344862420861663,1103646551253650256,10099372689093869749,5201086664099988191,7506926096336260155,13367492419968795359,827273309137727669,13238998882646538254,16192940808861513863,12873590085810271073,6594077998481284896,815416174224471307,13583664870790556683,14318826338431971518,15577371353618235570,11258448505348195039,4321254367289097019,843631047066680198,8904171147183912971,16275736402451269919,7184942763518194617,7291155945179200315,848979041537154830,10583205334636158734,5273144650448317938,1037678250724351755,10583328479743808223,16069048610436804793,3487475825504578450,3509239726458239800,284653815994200891,17848015845188219851,8896630132254164269,10139776000649076299,12745396611717390283,10583338171915801086,18210620702803145919,3039351005373991469,13088268976783598303,10517229726326559228,9956879022688291595,5445402515924951775,16078432183084767323,12835021974043229522,16275865603514965799,4167700958353674795,5767716198730772543,17407221164639283973,2255056518599860035,802188436257326073,13415651383414057835,17343959249704536020,10097618177115408941,2448226601720816114,139165]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w3,w125,w1,w17,w25,w109],[w44,w3,w1,w17,w25,w109],[w311,w3,w1,w17,w25,w42,w109],[w3,w100,w1,w17,w25,w42,w109],[w3,w100,w1,w17,w25,w42],[w141,w3,w1,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 478 [17906909685180397691,795981744753258248,16103614119010577912,16275988130513322945,12734634793267765756,17562015045379567088,15110385493037222701,12745387815689902041,17562102354703938486,16072213671050209581,3311468297864475314,3310346605487262555,17920631106588851067,13887609073895709485,12889086132041231864,16078398361713148460,2446054865279854882,12839396262204535327,8867067765412012596,13507103976250696415,15602588407061329079,3174487071148350967,833716463001067323,13814747857161478013,3312345525498654911,5437953115514828556,4553339463424420127,2512899789058083632,14041942943807638281,7718756010481988129,6426060794939247371,13164216019944409931,12982802368183798566,4290869563185040192,17393710267377221856,5827793711269398317,3473734780909039685,15577370611115122751,12889158282966249501,873518142301132756,8073862364204876511,14041975168962596359,556336256795811589,12732347808511557889,9777538863985778560,3310161952377764733,559254959467531192,9007370975855559391,16194525204556033520,16126206543332947952,16085501048581456034,12889158146285501346,16072428635019931839,14042079652788173762,13598566838577070269,8869150201043089500,17657420022516083743,2262427651719487425,12998197194159249244,8892278778074464432,3311905909815083495,4192274833085500281,3312351733760447199,13117855397207586667,13247181979440210864,65126576404320]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w313,w3,w1,w17,w25,w42,w109],[w3,w1,w83,w17,w25,w42,w109],[w3,w1,w83,w17,w25,w109],[w145,w3,w1,w17,w25,w109],[w3,w1,w94,w17,w25,w42,w109],[w3,w1,w94,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 473 [2236882310119047909,2307302474270060647,13763050136732181023,796583012139578705,827305498934816779,8073547515943407627,4408454317902794247,5833585955476315483,17703794030840738527,9051428150879318561,3214987521492365181,14322221652151044908,10518318416947663090,13164217557209279389,4167556197085097462,5767716198730772543,2446106548117392133,13389218687617404683,10518108216727052067,17955705625204891549,6592475967663332185,1084049151627940575,3311569761950085301,17706415266733972248,16113313172866956748,15195054080594983554,815416199993278651,12734370908834929931,3311204414272450035,17344520148179225548,15194929214625292112,3314036756901281596,1084026022753312237,67753070633808821,3314599706172126479,17447475879813659406,17508881691737530913,17446752485575228449,16317230067207156304,13046746748508239280,9040832609213789365,16085498932912458621,16104040564050410130,13020945236903624130,8635967894566531252,16166656988373185719,13555568828599980272,13852560063120219653,5175914901384741899,3703454524824109232,815420977337672198,17357003809023676661,4470983447935995437,5628919543364969183,12704924688039874395,14951206932472073404,7939278523322261257,16191864575397192415,11736323229796397120,15038815677511294727,18167328430923460087,14630192837049901136,14627890665918361803,213373053]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w95,w3,w1,w17,w25,w42],[w3,w1,w17,w77,w42,w109],[w215,w3,w1,w17,w42,w109],[w3,w4,w1,w17,w25,w42,w109],[w43,w1,w2,w25,w42,w109],[w3,w243,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 430 [13283898025662464501,13975884312546230773,7300612207400379103,12746723468967828511,4279843904587256053,16191579192313624155,11736164075756713536,827949069218315625,17779698903643261796,7455147267028160336,11974491222968259511,14467330215258898316,399782465472265576,10110443584321613964,5978745312846071871,7918136642393792396,327774824215797629,3413812214989374175,17858866967075447269,8506208247440339075,285506839396099375,3907188742346338367,18366487860462239542,17753808083498565165,3310518319063576323,6354003423498288070,12683631925665888543,12889181181633085107,6642229199100671820,16347945633509930309,8455232667566339953,16365530388387400465,797331769109323297,5828028320647819569,16951186392337857388,3182957273508000747,3819627890530603115,9349490320059093795,2429628344113521096,3892547201245675954,2537221282754337891,10444783285463036686,3585359952921306407,3718022209296138787,16084667762539330588,2546883187888522017,15870385970]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w1,w17,w25,w42,w109],[w18,w3,w202,w1,w2,w42,w109],[w148,w18,w3,w1,w2,w42,w109],[w18,w3,w125,w1,w2,w25,w109],[w44,w18,w3,w1,w2,w25,w109],[w18,w3,w100,w1,w2,w25,w42],[w141,w18,w3,w1,w2,w25,w42],[w18,w3,w1,w2,w77,w42,w109],[w215,w18,w3,w1,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 436 [5834425460489302241,397724699940578102,7404164862918819592,10533349801074046255,5890434193596293739,1103652609225138004,1104878275501552165,6004131952379246085,16580988179048760307,1022570120749221504,2477877410575109000,3523513122550612198,3582629103132620334,14648855262294842872,14631271619771269347,5425482050523687915,13266346932285376203,10533347900513568705,5442615718314760987,13390102957268695883,14424798660578215606,9431166456752451070,4576250411726549218,13294875080512370732,9563442378485232820,123864415123519483,1225455050209888270,9799926758756603157,8577251669000883376,1982398596990963280,7531521976244864389,13276380763351435126,17352621592504171391,3410057382136713005,7570428872879461733,16097813312716494710,4631757358159062514,7269783087056217669,4267459701449765670,4268020694589371315,6054091599802750327,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w85,w16,w3,w1,w25,w42],[w16,w3,w4,w202,w1,w42,w109],[w148,w16,w3,w4,w1,w42,w109],[w16,w3,w4,w125,w1,w25,w109],[w44,w16,w3,w4,w1,w25,w109],[w16,w3,w4,w100,w1,w25,w42],[w16,w3,w4,w100,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 419 [17500810130178960401,17040226725390941719,2442054955153754891,17500763723247182110,2174889173765447480,16191900137003622883,2177036370398371937,1035933598010264443,3715238753098315275,3311340942742660843,52621386518842271,63933742018913798,858793257955700235,5408313748063767307,16072006425226149918,5407431431457288592,13022944218791539423,796278275351956236,16192323809093803838,8871572558976168576,13389457292248238923,13992344095765541344,17500781378173875122,795939963260679353,17008763233037901804,16191323734407569979,824355272511332130,16653830996112837410,2471113960392394625,13459837477200793127,13759305486731758276,13763810461608573823,5814159557664637105,8626082571430744080,5814393456801415559,823227217833156677,17234702977746526188,13254235231298744331,8121679394096279776,1031341928832415735,4972050436748345441,2163545817985606912,8139086788358]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w141,w16,w3,w4,w1,w25,w42],[w16,w3,w4,w1,w77,w42,w109],[w215,w16,w3,w4,w1,w42,w109],[w303,w4,w1,w2,w25,w42,w109],[w300,w3,w4,w1,w2,w25,w42,w109],[w3,w4,w1,w293,w25,w42,w109],[w303,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 429 [5859488029182321931,4662564773018948864,8207263110726898955,17729297787236955422,18157246734830849837,18396988926078642020,17653742408708584948,1023354343559333222,12102585079325159910,2188908707752146262,4966450058832638687,6072330386175346604,16951183836974375462,17523008428659064499,4265759026957773571,3725354653883184051,336833715424703319,10583900651610461189,10779692440118462939,1279072827434668121,5827975819237104924,3906427766910439649,361345572537137966,16227932028446356907,178755908093723025,17537317909584216799,12889824494722810497,1175472839778513389,1377451744385765723,12881717792756339219,4236413544664583099,270993066817240283,2536330722889018117,13092456766309798739,14487502968164671941,16071032044636993478,3702147326625403395,16299477394668003782,5941953479576609584,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w300,w3,w1,w2,w25,w42,w109],[w3,w1,w293,w25,w42,w109],[w3,w302,w202,w1,w2,w42,w109],[w3,w302,w100,w1,w2,w25,w42],[w297,w3,w4,w100,w2,w25,w42],[w297,w3,w202,w1,w2,w42,w109],[w297,w3,w100,w1,w2,w25,w42],[w304,w4,w1,w2,w25,w42,w109],[w104,w3,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 473 [10176118334393784717,15171798204540623059,15695310641614606376,2268831245564657145,1970823191659530456,1013326682036249485,558976710905044571,2157501427026890576,5782048918604602143,2446061663311961907,13118803974603796604,5832765215839827466,17740538901535477851,965500021178061664,5439023967489768950,15808483374091231334,7868745240338039775,18090789237221646886,7137927298186481456,16071007336750232335,8626499216607347203,6934977934654304480,13901745763468293344,5489127500141612212,8266105359821380428,12156561972967132236,4543670558354274443,12778050310538353318,9080065107748762824,5509279780221273287,12876057473563954508,12902561354489990433,7371104440808792497,12966390026415917899,1130668362892235956,12902561354453463995,13218546917880574193,1967030816667217191,14697794237955251020,8087888679677332999,13957993220782632251,4286499689404150980,9933692701580008631,1178137262587197753,1518294927059933977,3876093070027725838,11542213537623071836,14496545498346430042,11242480081854169584,382841218030113503,525279]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w3,w4,w1,w358,w25,w42,w109],[w205,w3,w4,w1,w2,w25,w109],[w3,w82,w4,w125,w1,w2,w25,w109],[w3,w82,w4,w1,w2,w77,w42],[w104,w3,w4,w1,w2,w25,w42],[w104,w3,w4,w2,w25,w42],[w3,w82,w4,w202,w1,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 364 [16365758949585148689,6563346667043888673,12974330743843000383,13428709575014894523,6100694125524268109,2386383692532877892,10027462244931477308,16279370793225167075,13908525107769371088,1518048498801417495,3876093412041845518,12157666805544541276,8609504969964523061,12686501594909439263,17632506832890290061,11184975406328163153,13334892688620967139,1095252608929559475,8301879252811505460,16104623723307218959,8644517953542501394,4464932268571188580,8699470934016220592,13249979472149187467,1950388508766768657,2171266213812769201,1238794543300284849,1958569974791594418,873155387520466418,868650198724514060,278978961228946203,12821099091012427311,2442004424166355377,3581737378347344670,17524039077722383131,3702490852207211462,3796784629834429211,89496616745182659,1326282427380495]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w3,w82,w4,w125,w1,w2,w25],[w3,w82,w4,w125,w2,w25],[w3,w4,w130,w1,w2,w25,w42],[w3,w4,w130,w2,w25,w42],[w85,w3,w4,w202,w1,w2,w42],[w85,w3,w4,w125,w1,w2,w25],[w3,w130,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 345 [1967547136053486258,17415668442515524382,17416012540510658621,15328195817725137197,89496611685342019,4893927226617245259,4677747076486810398,4774975225213281316,12745832505321067231,12543001167012972522,1275329164033072667,17415731001884872987,869512629502181165,2395337956181218271,2535002208511046371,12799759722823610593,16311529539646632369,2008060906058091541,2441867157292440539,12746068629735465758,2175823418931163826,2182871547552838427,15072969279814198115,3797461618768419635,5854104139779417539,12836581715739980559,4477444303492096690,2182871547551789595,3310623058885812658,2471109171426829025,5411991608704715659,5566721487143244767,15219828894211355617,15842285861465106356,8159945513452391707,16085483596154031437,16081540155033466899,13669323933278677523,53748105589281]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w85,w3,w1,w2,w38,w25,w42],[w85,w212,w3,w1,w2,w25,w42],[w85,w3,w202,w1,w2,w42],[w85,w148,w3,w1,w2,w42],[w85,w3,w125,w1,w2,w25],[w3,w4,w202,w2,w38,w42,w109],[w148,w3,w4,w2,w38,w42,w109],[w3,w4,w125,w2,w38,w25,w109],[w44,w3,w4,w2,w38,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 453 [2012013761408039916,12804217245546517471,4282390459733620669,1977923290743444447,3581366786070403854,1955155038510586723,17040474040725269563,1950581921278581531,1980206297683015214,16266179278626757595,8002320308842462912,7189704594572393583,14338814156288879727,3726248431422206387,5425565535680797486,13122202567964029151,17357354889738135076,12902614888219168612,1953208683897896436,16397955870301571915,13668904132187244285,13924551368395502013,161554205873790747,2510671223641497163,12871637323130065469,5414123563778777821,15842285999126166829,1019767207477607195,13118786965386025755,4464107238634550004,12804208883707628513,9419756571899835572,11212571277180939035,17429412484042394379,1052500478772616036,16127938639245260859,3112254588987699491,11677588585536530987,16842338764479765291,9417504806524647152,3133113545678269211,13462562066478598923,8035187825290432993,15183554245236748983,17738383457378285270,3169455633449311348,18195301920899017724,3155945384331382315,3106088510598925355,14033163422264957851,18239344481720188866,14029478165037665108,3146796968692563452,15626256073448213659,12878522219708723897,1948663625406972593,13290965554698141483,15479635886835036850,10028262155082215670,1000033419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w3,w4,w100,w2,w38,w25,w42,w109],[w3,w4,w100,w2,w38,w25,w42],[w141,w3,w4,w2,w38,w25,w42],[w3,w4,w1,w2,w320,w25,w109],[w3,w4,w1,w2,w321,w25,w42],[w212,w3,w4,w202,w2,w42,w109],[w148,w212,w3,w4,w2,w42,w109],[w212,w3,w4,w125,w2,w25,w109],[w44,w212,w3,w4,w2,w25,w109],[w212,w3,w4,w100,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 515 [17993266704984775467,11215469731126823542,3110715392966470459,13898586427075244472,13745477281125544126,12262135764929452866,16096131950449535836,13380956200044381219,13957143161604782515,3106124315888186043,12732446671005462968,13531112950960665008,2160798444741927154,12878248445490630434,12878528829932091576,13270842438109475505,13380961620108424146,13092213421677655986,11203966361909821618,13504994491761564571,9363594112964193211,3103611250570640604,6985842450180840235,12878811361218667487,1946311519024821043,13177579800365859040,364651017057841847,13527548502410792976,6677160444270649387,3620330887291100363,914477200924486476,1221334782524680320,17514448316177387320,1984434809827303216,13293248973272310520,1973975335350416050,3403563501996101406,9713574834456473838,16676683148323043183,13742749900550061552,15479820983227645326,3110722596453637254,9345734178379379128,8574031116986358701,7746896913628883848,12876849630812817515,13456699745897271794,13299069211482004362,9779701948922526850,12806015788754938828,17277901625964474803,8902980708776856704,17561627845906373915,10196926670806985846,3528243560072293164,3110722596187638604,17009563086487728568,14248073892358633263,13572577260226324160,4466928096598604780,15202]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w212,w3,w4,w100,w2,w25,w42],[w141,w212,w3,w4,w2,w25,w42],[w212,w3,w4,w1,w2,w77,w42,w109],[w310,w3,w4,w1,w2,w42,w109],[w3,w4,w202,w125,w1,w2,w42,w109],[w3,w4,w202,w125,w1,w2,w109],[w3,w4,w202,w125,w2,w42,w109],[w3,w4,w202,w125,w2,w109],[w44,w3,w4,w202,w1,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 499 [11928436415245123720,5498010750146980651,3110723693209918344,14419378177292349880,17357918753518367166,3135270604099042162,6362402961600748476,2374156440203184142,9995942484939623371,1985181131044206619,17533552305225576888,9507355771586794896,14736409092639398892,3878697400872597295,2459236017967861709,17429969485739307494,4264460587153850244,15448385648853906358,2584930893329314737,15004640404005662969,13101550900216919509,12877958161546045361,5700344304965193058,13262866916850315816,12876269314308718066,13236846432066122161,13236844751780755378,12752427989245342386,13270188320386390811,13384156993320706480,1097641912325223203,16080994734892446392,17527775741423253249,17635285917133161021,13669351967671055920,13262902420543623677,2292880570536161970,4899655672111766333,2004651861716734687,9580484958037866511,17571956194985242895,18239335300980350929,13317705054450896849,15839716383845753522,9294619844825567736,12879484779130203003,2584832891853978035,15820497570096019389,3744658699070438187,1097564331431635755,10168988259374322168,18010703607906885403,1431920319661334323,2288096604312433077,17929390580253400877,2584850484056903633,3746185156027470329,3119828568616795423,1095108255758908235,12877113741582594744,3135038271897514417,12745951873542369976,9552943503453043129,17383320063789714187,3135270856753498955,3527078336867483435,6550287]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w44,w3,w4,w202,w2,w109],[w311,w3,w4,w202,w2,w42,w109],[w3,w4,w202,w100,w1,w2,w42],[w141,w3,w4,w202,w1,w2,w42],[w141,w3,w4,w202,w2,w42],[w3,w4,w1,w2,w220,w42,w109],[w148,w3,w4,w125,w1,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 385 [17571935449671983887,1101990043675495984,4552630092348228579,12764009602240884982,3528076837692563332,5425460048858645502,6124085340030905197,1957845564919968442,12876552972882627371,10583319199114982071,15129930132150225797,12694345784716238626,7365133625787942497,12238850678817464,10583318571724505859,8576486125443157510,16080994734891398752,7202019138808445475,3919084620446086719,13126698376523639919,8875322917470621281,16607355645736314411,3136307883917664688,3529735650866803384,12745766573591170859,11592845098487713266,1098433977793962511,1089361978900317154,5629765491728737250,3526898092470308747,17357956111430004766,13262819868320439184,698586148511528116,9291736204602979039,5926167282203951875,15717291902119565035,15687970597646694837,5722305313660057302,12746509864676492759,3142144314468578482,12804495370280482127,13270843546228208817,9291175309870282674,10583319201788402459,4465898795746134926,3110723696248703746,18018668101880378655,2818877]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w148,w3,w4,w125,w2,w109],[w148,w3,w4,w100,w1,w2,w42],[w141,w148,w3,w4,w1,w2,w42],[w141,w148,w3,w4,w2,w42],[w3,w4,w125,w100,w1,w2,w25,w42],[w3,w4,w125,w100,w2,w25,w42],[w4,w125,w236,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 471 [5440622904440990539,14793000096139359071,11190208315982090139,16112555223103617099,13770630157514882595,17488426557648007613,1957802162831379328,17488242281163333499,3887086628709026641,16070019888355154763,13775939716714381202,11598093651596233547,18018679974306625563,917817025731628853,13243816268022987952,4376569750944951052,8875322917470601264,10138373191559328555,17491050426243523295,17380480763459450996,11181114389905076797,3720251139601643067,13142274151630549787,3133581523802286521,3135270662511375030,17873426941843549051,9419308998692715053,3110583532352645931,13147407773016915487,14642947815823013116,7524871058900764363,2458387864003504655,13315908021255975398,7618046288436247740,12878090531679116075,7115159078224181169,11736121341536034587,1976221378314166117,6271176434545033654,3310738374556563378,16116989661959032746,4263551135265978915,6290405873183038363,13237121357284799186,12805171157499607922,18357836322258465498,2160076216913934893,6057237813231226786,17358498109329234826,4463687214272588384,10212018751098195763,4264198231211875291,8942788880620485756,2922170814128381739,12914088622265671695,13021236599880122921,3128738087332967122,1102022138472037663,3146682697994384056,8863120862123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w3,w4,w125,w1,w2,w203,w109],[w80,w3,w4,w125,w1,w2,w109],[w3,w4,w125,w100,w1,w2,w25,w109],[w3,w4,w125,w100,w1,w2,w25],[w3,w4,w125,w100,w2,w25,w109],[w3,w4,w125,w100,w2,w25],[w141,w3,w4,w125,w1,w2,w25],[w313,w3,w4,w125,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 518 [4466809123194555260,5417332540514039823,17995783613174463307,15550880824570273632,4254544797697034191,1102039730100047675,11185599440105464048,4281794031816264603,13627651345640127775,13453301799307927795,2250478867424801722,13551220897326150189,11473935164558602473,1084975538490300850,15968527744580696505,15430141130380676763,14992269431694634489,12902702435626057971,3737812841369946550,13236564991466388150,68031971434410610,13383207991519654623,12876585959964024307,12876268190672532409,2860545215380828855,13380959939887018539,3252076236598589874,13275254869967182637,13597410448278927792,3135553977093118396,3110775946881446584,8273589371725406107,15792636989153291179,8625192818118966235,1129045803347421997,14899230142060689344,17497276265584808446,1090939900558781696,17497282863827371462,15129033071887412064,15129859764323136847,16081681211687709483,9456981783715493683,16081082319306959739,17488242281165599795,15792859640263054141,12950579783681621432,13453693663420571890,13266247340578258417,6570174899945614833,13384120709437120283,17994732503774141937,15842399956338204512,6646007187706722744,17994374047054684059,9925146187658937149,1115528274516752603,16374510670032088352,15956730335885761339,12878521113516304171,17873426941567103673,13310241062157577005,11181109850635287731,233617301591303135,13166475209574770475,13165907041445994370,18239344619159859890,12804505820564630356,12877887801382153074,1989354134237798272,13382927628704419598,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w3,w4,w125,w1,w2,w77,w109],[w215,w3,w4,w125,w1,w2,w109],[w3,w4,w125,w1,w2,w25,w109],[w4,w125,w1,w2,w25,w109],[w44,w3,w4,w100,w1,w2,w25],[w44,w3,w4,w100,w2,w25],[w3,w4,w1,w314,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 438 [8772404366104180635,12885618441984741150,16112488244966963065,11235615459057256482,14992251166740701083,1093546345030408050,13064891914435468102,17499225768037576937,2205545196067451709,13118719887381580603,4268087790802285747,16408584839909950431,3251100983057440112,14640625023376633207,14757247970098220603,12338644184279995316,4404997291596528555,13022636301592158763,16699596695821333172,11172174083494294192,13673529695652655771,2246007048329868083,12878059949989254397,12370028818755089106,12834725819590613803,8224894855226597553,5448090774531876642,15524986878359286587,12806463491772459917,12353850633947820260,8690622693629407671,3131044865951510967,16374510670044051383,1957784617885595867,13292135874388539163,2428051094557633410,10354584237124989485,13275375349914114827,3119978551133809538,14249529841555557452,14343431736678270148,14031012476926829764,8414070665913086692,5543700211574169371,2309908660344586494,4403960475642131056,16104889928695950199,12347386526830559682,13099458849775467020,3119934870988899788,8181379779660]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w311,w3,w4,w100,w2,w25,w42],[w3,w4,w100,w1,w2,w77,w42],[w215,w3,w4,w100,w1,w2,w42],[w4,w100,w181,w1,w2,w25,w42],[w3,w100,w322,w1,w2,w25,w42],[w3,w4,w151,w100,w1,w2,w42],[w231,w3,w4,w100,w1,w2,w42],[w285,w3,w4,w100,w1,w2,w25,w42],[w3,w4,w100,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 488 [9419326498644110199,17497252710203114170,9417715880070734653,12686546810655185707,4255509171652452224,376596593725110171,4295186052967256219,217188143208597147,14042017127265403919,8588610832968789508,6727544096251943709,17499217741811222960,16184613577792713533,6703151612193408880,8589558506248299984,16407146707054246736,17559599878480818897,12812957903109512237,5513318481974645683,3099889490081893435,3472284307706523675,14627797329692349730,3135270787425856688,3254877424666921632,194997024419558367,34670960316702839,16148530635878636289,12250602090501049842,4463860779021290332,914260738864532643,12709165165594654222,10347930108151719433,434035082796071345,14042034719451450479,16112487515140591112,16078121563887370819,13382204261041767491,14534466420590460409,8305727584143520964,17429973858009722887,4255345981672791932,4252436951907300272,4464107178465285967,13025751203566575411,14030055459049879379,17569340458164751540,6986712544288156717,5859201058243039308,8626082560271418705,2015363788455285431,13270841467776119520,15184550647251642882,3119952390718176754,1904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w4,w100,w1,w2,w25,w42],[w46,w3,w4,w100,w2,w25,w42],[w3,w4,w1,w323,w25,w42,w109],[w3,w4,w316,w1,w2,w25,w109],[w3,w4,w1,w376,w2,w25,w109],[w72,w3,w4,w1,w2,w42,w109],[w72,w3,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 479 [22523611894075413,440790799047026021,16168688109191890462,444479186595966128,12684220156914137184,5522850322289177277,4543670558315039308,2649455902478600870,13669771447763800027,5497834315150779597,3135270660900662016,16153007476495069664,17428960442470367923,6677152402861769245,17527446536611192011,3101467401222105932,3130811853639392752,13270843556840174000,3100660038284029442,3115414924031090560,233269922916748348,6686539957088562027,768896365448792668,9364057744464000782,9011471965209484559,364610183690395143,5538103988384902494,14600719176745892940,13670881868021877941,11169057921584310456,3004199359804565147,4295142876867310235,17992929140749001679,11197807989650070432,3310901759951370672,17500933373819019203,279118697790909941,13463317163809939706,4465899141494619641,11212804178837216004,5694607569279270384,16618838677763383799,7223199049235276274,18018791557690931926,15916281970902664253,526752712652353691,9358376644580734669,12494774235536763645,12817065317521922989,16283250504022809009,64910081431411470,16128285250661867675,12497258029289175362,11598706354455315423,5722403228828527119,1144475192126775543,1017539140222215690]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w3,w4,w133,w1,w2,w42,w109],[w3,w4,w133,w2,w42,w109],[w82,w1,w2,w17,w25,w42,w109],[w82,w1,w2,w17,w25,w42],[w4,w1,w2,w83,w25,w109],[w4,w1,w2,w94,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 350 [16407144945581177654,4273467511318216945,1040018012370997727,16407147954633401915,1097524746978820338,1095568737122857203,2157758816642535266,16361050726381516313,1121664260444754160,17442216927840579833,4818682491497935648,1094641952583724538,3607138055417433907,16289480411477041679,16361314602326102256,16278276184844673265,16222513488427293570,3898739636931599184,135704134850773531,2477245992915952901,10681963491175181904,1276736525750378979,1948666773080251262,16221439956729574206,2176331664331005488,800269306356964146,12847399436684472754,1948666774815117092,2169410432582486811,16479146999910636407,4272575858175226289,15524989972207848243,1945620234335482813,7306247413939851269,432822615340184949,122080363856448270,7041221568921396494,130255091598848]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w4,w1,w2,w17,w77,w42,w109],[w82,w1,w17,w25,w42,w109],[w82,w1,w17,w25,w42],[w375,w1,w17,w25,w42,w109],[w4,w202,w1,w17,w42,w109],[w148,w4,w1,w17,w42,w109],[w4,w125,w1,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 369 [7184918108093887413,3331348245530359157,11834886130784484251,2184781411950855995,5787176605771346406,4890646915418564142,2244166918366301691,17446441594331151890,2175289542526026813,3471800675377364466,2658219159835259438,377723060353962334,2175612313076283361,3594468652191399410,5995105854578569758,3703680776656985637,7054050400576173771,7054050400576173619,5932706587275747891,13128193440185988658,7148924814364993072,16192101086782688822,801183752116286643,3883798373157522187,3509201784500270654,2165047857511608499,796693688306305867,13145075056542173958,2381009065622260480,796610136237978145,7052832897809653538,8455262793142166347,4661422298569051659,4477905187572419399,656467787]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w4,w125,w1,w17,w25,w109],[w44,w4,w1,w17,w25,w109],[w4,w100,w1,w17,w25,w42],[w141,w4,w1,w17,w25,w42],[w4,w1,w83,w17,w25,w42,w109],[w4,w1,w83,w17,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 334 [5414699707637215410,8238174177336632498,5421557743626532642,4410499576297206587,5407431494451584375,5407428150169112075,16085462637953813323,16288215984764318803,2531639689186504884,2164958057638005582,5412887733935475531,94593276676454174,825677591343008542,7052743337841678085,13171636954611779440,12733365411718328496,5766691129255835504,16504336181988765265,796670109244805305,7054619944355554846,2442763981550565150,2355981980871106827,16192461709319998222,13124176168316089524,13210590475246702132,2644148490861421748,12830204651108780846,12847399610949247152,5462315984402767652,15051605048496622411,4467341258766136499,801160298050829669,8607854379639367435,15179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w145,w4,w1,w17,w25,w109],[w4,w1,w94,w17,w25,w42],[w95,w4,w1,w17,w25,w42],[w4,w1,w17,w77,w42,w109],[w215,w4,w1,w17,w42,w109],[w4,w1,w17,w25,w42,w109],[w16,w4,w202,w1,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 334 [2453092377698548450,8566421682058568483,8121993760646831627,94769140163562270,13210841461519553793,440801911141068880,5814348813564300046,819661761201309198,1361517583894186871,6128165785829060177,2189277944247215371,7198791119584065035,5716538102849267318,16092264526089893183,17502710242003344963,6043679677035746621,4465106145736203892,2747448790566954869,4482891662373217126,8301175572805266994,368859449814373859,797522314886083045,2164921769874492177,2184335850565919587,16365606408525914595,6968790604298904354,208866850731068206,3905574578898756451,819200355515556707,425033859336981259]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w148,w16,w4,w1,w42,w109],[w16,w4,w125,w1,w25,w109],[w44,w16,w4,w1,w25,w109],[w16,w4,w100,w1,w25,w42],[w141,w16,w4,w1,w25,w42],[w16,w4,w1,w77,w42,w109],[w215,w16,w4,w1,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 327 [3509156107230865379,14629392947012640267,813882909019540275,5406020559285796427,795812547844066150,2164859994943221943,15051718417030259890,4439971934409831603,5407431493059075447,17022211589157621259,2525992423738002295,2182871477533270578,16296572054048649959,569436461681652919,440801968297926667,1009175842824588128,16168174954903594251,12733588257527787617,5766691129255835504,16502685531501383861,6133464975685669048,8122072651195081995,4278225384202364446,12634007512739472926,7292263709634016563,14369952730075881262,7089244577051516542,3617352450826374710,16509758506765333806,5901751214201844482,24144]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w300,w4,w1,w2,w25,w42,w109],[w4,w1,w293,w25,w42,w109],[w104,w4,w1,w2,w25,w42,w109],[w4,w1,w358,w25,w42,w109],[w205,w4,w1,w2,w25,w109],[w82,w4,w125,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 313 [7501619844669869329,15068572536288764771,7161253051042500120,5787176271026959075,12759352310831913774,13668914931516481053,16502629591179736625,3328693517381934641,1274819832389635634,4463598851872787993,5777653240887898837,16263692262617914128,3906342828608131360,16502599583028878126,16092261088238765315,18310986350324498003,2441904394256243458,2171266214705357531,2176661603589678341,5635659556464759266,3596649739827877090,3595313077169757750,4405295538952617525,3292608713476220959,2428128816169884546,16316790782444024347,16263579571840038067,13454411164627821744,9174922558174622129,29879]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w82,w4,w1,w2,w77,w42],[w104,w4,w1,w2,w25,w42],[w104,w4,w2,w25,w42],[w82,w4,w202,w1,w2,w42],[w82,w4,w125,w1,w2,w25],[w4,w130,w1,w2,w25,w42],[w4,w130,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 225 [3917624937941955299,17357994413728528190,6788681925455221821,8529927504446743479,16581818310216078303,1958522343641196064,1233460060775113502,3090019366237954331,6787597398663454235,2441898929057374642,15842285930189808414,16221442919199007515,1981075991356907067,12746061061467300831,16577245238495886833,16479151187614377507,2003577796078308901,16295498934974028578,12817723732834509240,1950370067097366964,2176755805169237729,7367311863641649634,3882795837173736931,12686606280697176606,2177600230097010097,14106948431393250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w85,w4,w202,w1,w2,w42],[w85,w4,w125,w1,w2,w25],[w4,w125,w2,w38,w25,w109],[w4,w1,w2,w320,w25,w109],[w4,w1,w2,w321,w25,w42],[w4,w1,w2,w38,w77,w42,w109],[w212,w4,w125,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 319 [3584270906722203875,13020436170144999086,2838357499078632625,16479200704298942718,13106796205191574482,16262700680724840929,1982113498686142896,17278536882530614286,9347250831582284208,5416453329838520475,12804211719191337883,14756522168971016882,800375065811929532,12804219389237835803,12804211719664820665,1989231057981612466,13270730530478562091,1982068289055497089,9365713975536201627,13679138080290626877,5875906106880761,16163947015090761217,3106106239954390194,16198231807175132640,4273064684597916593,4464731613485046587,11185567754009484182,17359606803779358478,8770585442722948669,17991974636896238007,13266457626697177978,1983872683038441697,13454534143500400654,1981832016938371761,9150218786991880302,1953312925575512504,16076]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w212,w4,w1,w2,w77,w42,w109],[w310,w4,w1,w2,w42,w109],[w4,w202,w125,w1,w2,w42,w109],[w4,w202,w125,w1,w2,w109],[w44,w4,w202,w1,w2,w109],[w4,w202,w100,w1,w2,w42],[w141,w4,w202,w1,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 350 [17769967433419043763,12706077142876044176,1025682667787105507,14757235801615721439,10444895435116760123,14101824623078995759,4495263673038565070,4259948296857708091,12731924305948304926,2747824026363748784,2493624458079521586,1953300775039225659,12876268180812772024,4543598947724472756,3744760153824041859,9575138455608473615,13381287066967149339,9346017831166783715,4295091905780816667,17877913389730044731,1957808336777985924,17357350915122835896,12839282169192393523,1981849615919788979,9292247336276925259,16265230204559429451,5425442840625919152,12806001256171260699,12950579829486361481,12804492067333483395,3892005500213756593,6944656204297777376,8072146008355505664,3135271004484796534,9347268422027385627,13539515815956985371,3135040205377740385,9417503676851925688,112667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w4,w1,w2,w220,w42,w109],[w148,w4,w125,w1,w2,w109],[w148,w4,w100,w1,w2,w42],[w141,w148,w4,w1,w2,w42],[w4,w125,w100,w1,w2,w25,w42],[w4,w125,w1,w2,w203,w109],[w80,w4,w125,w1,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 468 [3472278612270505728,12949594279729384240,11669004687191421881,9292250660984553712,1102826058079928475,2326954070615831737,16480442762335879755,13382923707271322420,11185617132928151987,13020386727517199179,5407445790435963361,12805058315855114424,18018887781553242340,16263263699673419762,12804211750675108336,16198263693012337074,13598424234426416304,2002917673044855676,14631263678751358128,14631263675557616398,17326437498937377464,13266244522769905213,7186819718898391937,17763915883311468131,14636255396774344352,14684964861498674075,830363393513863607,1957802162832236982,3162087822724901646,1955155225976996280,8449016913040444187,17360448260047747086,12786809469953312352,12889783784809783539,3111267949097729523,8769554366053712312,4268650739620592429,5420991770772851486,4399537299810671934,6124665949690608443,4308780726293839163,1029932590581939259,12951748612175672498,15984317091175183290,4272751987309917117,4268272201007837083,17536906564931793563,5736445704854805440,1149261434877836757,12957594067544433622,4412856087648484851,12957111282778848733,4313672038520779731,4464773243210562715,17994895440372013863,1004395920]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w4,w125,w100,w1,w2,w25,w109],[w4,w125,w100,w1,w2,w25],[w141,w4,w125,w1,w2,w25],[w4,w125,w1,w2,w77,w109],[w215,w4,w125,w1,w2,w109],[w44,w4,w100,w1,w2,w25],[w4,w1,w314,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 455 [2169339787618230706,18211628593660563261,12355450698749841248,5428238007201280440,3322296616403815227,12886798663446503227,3980604662468844418,12804347384305523515,829138083757562657,5133529697159420827,9345453128630873389,16112695549521247131,13266227371214746227,12878213619893353977,11176574297817422721,13266340885875866395,15113473270626546297,11201494299027665330,8120472943063054125,12806001456353865912,11226310361092955009,12876276986874136079,15554722519650054585,6043614597307495357,4465208476870392692,18290171220906047477,18290612739486227344,18291138430061484884,11212780254476843872,17758783613890573647,15540641880674769748,17946656445864458930,5436376602362485588,15255018017427601227,4463317595925492925,15505064739934522231,4283965269358665085,9066799191947536187,16410206357735849431,13219106945722985328,8192841238184799859,8632058493534722843,13195013813015387083,1043066117196116145,16408992646548271544,12876276986874137008,8192058408527114681,8102098905013950209,9419413540511473694,1979080364243673131,123699653865168939,59143]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w4,w100,w1,w2,w77,w42],[w215,w4,w100,w1,w2,w42],[w4,w151,w100,w1,w2,w42],[w231,w4,w100,w1,w2,w42],[w285,w4,w100,w1,w2,w25,w42],[w4,w1,w323,w25,w42,w109],[w4,w316,w1,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 350 [360379912789643317,7052652784752416336,4295091548984849120,8349402627437364891,7616386810702146922,7424012150404768224,16169618521597562887,435569191582828128,6030566536694887942,8277631883396777216,4284909219032742663,6919249698383856614,4465727908170040832,33337218330265255,4255352389717852390,6286446134854106011,1124641232235126683,4464112729842578361,11386143158975062199,6301943648237248571,916075420196074167,16153550357598175435,6988654266003883889,121843991692316461,914758676814234366,12817291934916352795,915603033008123393,31533010172446654,3106106537849325319,3475846561284194935,12817292379929669856,8349861843656183308,7802375]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w4,w1,w376,w2,w25,w109],[w72,w4,w1,w2,w42,w109],[w72,w4,w2,w42,w109],[w4,w133,w1,w2,w42,w109],[w3,w4,w2,w5,w25,w42,w193],[w3,w4,w191,w2,w5,w25,w42,w109],[w3,w4,w191,w2,w5,w25,w42],[w13,w118,w4,w2,w5,w25,w42,w109],[w13,w118,w4,w2,w5,w25,w42],[w13,w3,w4,w2,w5,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 430 [504526333750532864,12817384020446217991,539796097648233996,8349804611208690864,16590024489093357598,4465899139885666545,12725815886535105495,8727399590276326963,13156490003378533327,4464821380037557747,16112662562496013830,1129730357285075299,3378255773022240250,8349402627436056475,17562084716315610730,17322901765546326928,16117660085381101281,16283344638553489267,11834885903050931743,2264276932812755935,2297392227777384302,17322901765546352894,4008730588073911265,1024065571739034470,9292583780833698790,4278670011267511263,13021230003591265782,4677300743059365475,13550940718384815177,13550798137046867035,13596947108977122457,872761043635085564,1049826672076443660,13964459311322217999,18038517174273552582,11389338001558018109,16265119016700943422,14245384092354197952,4052661887901148577,5484440715152530585,11248791857683848012,8917967561007570011,9502477032878330012,13603435561798437013,2019021956648126391,13050406392206623711,7835337954155895890,15048848032053032732,940472872495468208,79431008727989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w3,w4,w282,w191,w2,w25,w42],[w13,w118,w4,w282,w2,w25,w42],[w13,w3,w4,w282,w17,w25,w42,w109],[w13,w3,w4,w17,w25,w42,w193],[w13,w16,w3,w4,w25,w42,w193],[w283,w13,w3,w4,w2,w25,w109],[w13,w3,w4,w191,w2,w77,w42],[w13,w190,w4,w191,w2,w25,w42],[w13,w3,w4,w191,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 427 [12819903062128587193,11059045455562979706,16112942256205093077,14580644022098131075,8939184000736802225,8752601348477589930,17580307442107289495,6308701524674058137,16081044568397421724,6565259305187932547,10405497586990849115,9817271209783056249,12797046452293542155,814060064147386544,5787213205950325771,16653856089805206795,5859593281638243921,13066080561944491275,5746509692110167888,13045609485318533200,6940080362896647504,14178393027014628725,8936052844319458499,14585889241738758000,14387312967694329285,5727667195559857927,60051891139915273,15118814313395850325,15398076251865731077,4255090216421785344,12751784934355046157,2163867432167277315,10734531587104804983,10161665080761816265,17057319938783124597,4465814481482573760,6302727041247170472,2164900279435067573,817548328165924870,440802037037596848,4532753319549792,33495569708134411]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w13,w16,w3,w4,w191,w25,w42],[w13,w3,w4,w191,w2,w25,w284],[w283,w13,w3,w4,w191,w2,w25],[w3,w4,w191,w2,w15,w25,w42],[w190,w3,w4,w191,w2,w25,w42],[w3,w4,w191,w2,w17,w25,w42],[w3,w4,w191,w17,w25,w42],[w16,w3,w4,w191,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 428 [6919294087591173643,13838157444230903563,2162261087230840841,16145432493214687238,10049510791118192816,6655372301963616141,2157379771615725786,2530452145945079993,2489777616983969677,16700692966175917280,14605309964305091330,11945175814657031671,16175819408757688256,11387720527635150786,14491491324494039323,5892319942627905425,2241848828748744027,11945176079340757494,6434673605867228188,6582886776613207181,11072772520141965852,14525508172913547967,17638546714796542356,1947160209118967869,6599384369012429824,86095179333043204,4902742457793490972,14581379178000962816,393883875677087173,5787128346706280927,457971930509477189,5764989619958930272,8094752286974090756,432455850607763317,8635720412260468487,2020739691500238347,17299203514048912880,17829951037518178365,7209705829746738580,4972050494725932544,6919347024488850688,8140942766192]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w297,w3,w4,w191,w2,w25,w42],[w46,w3,w4,w191,w2,w25,w42],[w13,w3,w4,w286,w25,w42,w109],[w13,w20,w3,w17,w25,w42,w109],[w13,w16,w20,w3,w25,w42,w109],[w20,w189,w3,w2,w25,w42,w109],[w13,w20,w3,w286,w25,w42,w109],[w13,w20,w3,w6,w25,w42,w109],[w13,w20,w2,w15,w25,w42,w109],[w13,w20,w2,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 437 [10037551209294429305,5523484012250303308,1979267554379501148,14462404999025888119,6108226332223544180,13094581282818803020,5522755416363218325,2065573265400973900,6596449970853452620,5538120551094848347,1246455013938306110,5900311690825400619,16551042752332189742,1013398076030852657,3833182651826643228,16382788709460275547,1202655735589445153,2464413867792474396,14074631971042689253,2184847463050842337,3508498745226170816,3467299074222657825,9502455683569898275,2391746792874164511,7530547789433987361,10561946839567966435,16074951614623487321,1161456065133485955,9417331463159929643,3833182651567907379,3682849454777299228,1376995045240071458,16510815379968315666,3139775528357266689,3110715405859647737,10203842986116848793,6815703898313658011,16509758516676680087,542523160161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w13,w20,w3,w2,w77,w42,w109],[w215,w13,w20,w3,w2,w42,w109],[w13,w189,w4,w2,w25,w42,w109],[w13,w4,w286,w25,w42,w109],[w13,w20,w2,w17,w25,w42,w109],[w13,w4,w2,w15,w25,w42,w291],[w13,w118,w4,w2,w15,w25,w42,w109],[w13,w118,w4,w2,w15,w25,w42],[w13,w3,w4,w2,w15,w77,w42,w109],[w13,w4,w2,w15,w77,w42,w109],[w13,w261,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 425 [6976095473139905805,7304098681448191862,2186346302453134645,3620391980982472288,15065067642307214675,4266372554747631487,1986572427963234301,403447757935294777,3899091824267071889,6562277941724720694,5990685673618805521,5900311661464640275,2171266213725737006,2176661603589678341,385949864440476130,16235794536087011553,5773093223959503665,3140208203412943646,13065709173242876127,8988255437011870391,1964742803733676727,14050174551663074204,3139775965690895483,8867072288128013385,5892310175151303467,14684942824237024555,17356514217392828870,940578988923049229,12744833662150359311,4270603506105430974,12984404646175159070,1087042825823568099,9067508695679021307,1120707759270333911,10461472775464006590,939876286407115518,6348698374270390232,2043258033588738843,1953677522736192603,18270274166814739803,13821793347622079997,37980002243]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w13,w4,w2,w370,w25,w42],[w11,w13,w4,w2,w77,w42,w109],[w13,w336,w2,w25,w42,w109],[w13,w377,w2,w25,w42,w109],[w13,w287,w4,w2,w25,w42],[w13,w195,w4,w17,w25,w42,w109],[w13,w190,w118,w4,w2,w25,w42],[w13,w190,w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 356 [1215994851711946905,9080859686311309280,16047428689177141451,3517541742011944240,15958238514082364173,16047364304664875216,15047723520786084048,15690791450316092336,15051268346190475472,10500583635617313791,14246488475698834398,12835742451812839633,13958092811337316289,8198154554818475185,15326351733553411511,1091906629980451039,16213238559692451710,16365608127522005342,12747753351145382690,1009224032197389210,504526333761421575,2026064610895884400,1297168408331180919,14246489100482915372,6561260164034079434,12731875918961386929,8585468812527356773,2482294955066110181,10891802531176231515,10055294186237294487,3135267489262817968,2995002264226280988,8658519867696229163,17739873732666542119,177133171387]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w13,w190,w4,w17,w25,w42,w109],[w13,w322,w2,w25,w42,w109],[w13,w289,w2,w25,w42,w109],[w13,w3,w4,w17,w25,w42,w291],[w13,w16,w3,w4,w25,w42,w291],[w13,w198,w3,w4,w2,w25,w109],[w13,w118,w3,w4,w2,w77,w42],[w118,w248,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 403 [3219138036225523490,4404848656416393004,7175323869857517746,8455268290700305227,4463697398809662706,16794742658987599689,535935081678503951,8582840568764228894,432475789616042075,71654698009429589,2184775913565150945,6133377002723549923,18157178779942275160,8603664585972843780,8456442135617228880,16596263066876527958,6128866950781860673,6940178305988543772,13309198298932122997,7745342995707687880,12250046862524270026,13188721362467257468,5727667195560640258,949794292516990473,6701458778523492160,16154415529863121835,698072581531463728,8130686631202631893,5789757272973248951,11248866641427162524,1050908675929960934,12272520939770527941,13428709712453781588,10779694846935873722,8455393498438482219,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w13,w118,w3,w4,w2,w25,w122],[w13,w118,w198,w3,w4,w2,w25],[w13,w118,w3,w4,w17,w25,w42],[w13,w16,w118,w3,w4,w25,w42],[w13,w332,w2,w25,w42,w109],[w13,w4,w374,w25,w42,w109],[w13,w198,w4,w2,w25,w109],[w13,w118,w4,w2,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 388 [11945175999471334119,3315248454582373291,3135271082500732796,16071024913195520480,193666572466435475,3100658686688381060,12685716297245770720,6043878540363967234,5044143413810169902,6561182806994910203,440890216860910848,12690020684155804512,6925461265772726135,43912041919628800,2040131731068038684,12684519314242818176,2441829078760781575,3594242075467638046,5828540701609157150,16149445428144644579,18306481633261106609,986816478497725195,13765102486083914526,8277779907110468620,8072421456110730767,273312842198372220,504526334286302723,8587809267974697072,698073682768064736,2163663995960286989,3481529033164288214,11094343930221716448,6940158077794844791,1114554003909670261,124192619]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w13,w118,w248,w4,w2,w25,w42],[w13,w248,w4,w2,w25,w42],[w118,w248,w4,w2,w25,w42],[w13,w118,w327,w2,w25,w42],[w13,w118,w332,w2,w25,w42],[w13,w118,w4,w2,w374,w25,w42],[w13,w118,w4,w374,w25,w42],[w13,w118,w328,w4,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 309 [7595753258626919257,6557274428357835129,8083523616452116636,2017864606148891615,8463894710713669045,3399819254576869605,16506507464601594269,10441162948966506671,16149441606415570190,281262120612385524,16504655523821993463,64869407504883919,13238334061627175068,18305381761157292167,16198041382295762961,471129496912662096,432458679111359584,5793043436433068151,7455318270321649495,6450761843201825543,6043861528162459785,9655829443566166096,9235476130881559415,11266770807957248859,6594879586705197024,14453140862162488064,13963905162367664609,2061553554376212489,60342919324]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w13,w118,w4,w2,w25,w122],[w13,w118,w198,w4,w2,w25,w42],[w13,w118,w198,w4,w2,w25],[w13,w118,w4,w2,w17,w25,w42],[w13,w118,w4,w17,w25,w42],[w13,w16,w118,w4,w25,w42],[w13,w297,w118,w4,w2,w25,w42],[w46,w13,w118,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 411 [9860213430125527271,175643103501799904,8102098905014509502,8103955535474319390,16653884823141075214,362267775963525120,14631269522327936080,13186676640155829760,11042246196183697164,8968986793314623100,1006560005830163976,600647863584193736,72081479082042808,13857664059779799934,456406184700878321,8609862168046173024,13006131355739060059,10970196352281108965,13348094113779605525,7142130530340855814,488990167072597349,8536403457464328032,14267509722622058944,446383032535742321,434089248708006879,1009189500082396256,454871289111273733,8603851424439686661,8275219545561993334,13194552018215575676,1657700105023551093,8104167322462652160,11243618393526269301,6176049513566523483,2019401602021681008,11299797939264190236,13623207985969481138,11491795855512237045,31864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w13,w27,w4,w2,w25,w42,w109],[w13,w3,w4,w2,w83,w25,w109],[w13,w3,w4,w2,w94,w25,w42],[w13,w3,w4,w2,w17,w77,w42,w109],[w13,w9,w4,w17,w25,w42,w109],[w13,w27,w4,w17,w25,w42,w109],[w13,w3,w302,w17,w25,w42,w109],[w13,w297,w3,w17,w25,w42,w109],[w13,w3,w4,w83,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 475 [13478071966479637339,6563351813167012795,7149066045424898332,12705416511097610876,6565032256721760432,4321553434432977723,16984678129129446178,17565647973042537904,18066952679035022545,1034461984532574720,8960892614321527771,69653765523458907,5425471614195796747,6141697094989347959,4463167993806536795,13813848225815855114,12690681199585506639,1013159675518397954,13613065521430794256,4252782391827622844,15253930597345366261,5799245532081241584,795760204956021003,18140693572963317007,6563347610563447714,6174502306896360971,2165075768289265077,4752339642225831983,12733277807285886779,845475014119215344,2164847894504964028,13092566469611402673,11808168889951145989,11808169092764000434,4556300448240909812,2183983291181167545,12442375738643104287,5768624411376797363,5696516571260669712,2171266265936605374,1337815121984291301,5990690215309693454,7740292540064510547,7695180805782055953,5149504093942891115,12732206971214039822,803063643735460640,8625896807939126814,3522438379490546655,831545211280642679,17612219337050733356,15400520580470659133,16086051219520221363,2820995801395436947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w13,w3,w4,w83,w17,w25,w109],[w145,w13,w3,w4,w17,w25,w109],[w13,w3,w4,w94,w17,w25,w42],[w95,w13,w3,w4,w17,w25,w42],[w13,w3,w4,w17,w77,w42,w109],[w215,w13,w3,w4,w17,w42,w109],[w13,w16,w3,w4,w77,w42,w109],[w215,w13,w16,w3,w4,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 433 [12267227888201960226,7713274983311239947,17600276455733594987,11808256965428163073,4463267010602849723,2267381247628761946,12839622758426723056,17831075546962791987,819130399589128765,13527454631907238451,12858981226394700588,16653831064470555424,13067038680221158177,16206834310236671744,13813771536135076673,3316250558456706383,10655366477718625803,5149110465997049876,6561274431077740725,2184335228117496799,4748566126664938763,16191936773789907963,16674143361865031265,14685874649739244384,1028321190525134411,17533518162616594512,2190618447929088573,6152303364510994919,7280027282329384247,2658226859674908194,14685869220398576947,4266391352468328123,3595313352025519027,6851662471039906619,14610836513054998193,12780999160176596298,12102022560684643827,136548838247054069,7174479755374712325,2658226859674908194,3725390258301220147,5993793387202529988,8206999376090053424,851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w13,w4,w236,w2,w25,w42,w109],[w13,w3,w4,w293,w25,w42,w109],[w13,w4,w181,w2,w25,w42,w109],[w13,w3,w4,w358,w25,w42,w109],[w13,w205,w3,w4,w2,w25,w109],[w13,w3,w82,w4,w2,w77,w42],[w13,w3,w4,w130,w2,w25,w42],[w13,w3,w4,w181,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 393 [2177129572899807531,1175455631775900220,1703451112434143921,14246488439096680753,2184969923690503729,3193317509238698547,3187487278803762107,6561832681013066796,5900311661464591793,3685546574060998686,9573033780695479602,12250324944879470026,6565137840929843985,360818133272239195,2453957336684124505,6655375475554212625,1918549133543340874,16293515364461818203,3819357109134306897,13912684369493054243,11945176149677337367,2369770997349780314,14048909900404736270,16214368116983549820,5566716652243194192,12348138304092733251,17531737341971630987,16614046978599236603,16400411318104039025,17373495475735257953,2171266213811589440,2175768270573605297,16222868358748115426,6655372367353483952,2537825935624838698,38700639660818]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w13,w104,w3,w4,w2,w25,w42],[w13,w3,w152,w4,w2,w25,w42],[w13,w152,w4,w2,w25,w42],[w13,w3,w4,w376,w2,w25,w109],[w13,w4,w2,w5,w77,w42,w109],[w13,w4,w2,w378,w25,w109],[w13,w4,w2,w379,w25,w42],[w241,w13,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 353 [16365547858706893841,12765946900568415777,16293515347277978385,5225322058502779153,3102446573980398051,2441843263398613681,16222829123416011038,9653387046521672369,12865421508354630472,3654718930144661018,16410573755001991710,4325064722276884001,14568225307212139596,13234391454462944709,6592244544231758597,16414334245200388126,6862093005273200384,14716403752397680849,16085515587318332364,17559764580780192691,15461125486741753744,10200025267562207101,13375145402172685839,2043239341882408593,18301799289305529355,2043257760851565325,15806258494830222427,18245082633398328092,17354858421685899475,18343329765207703008,13848533742271127552,15051253696794052017,15436946549807231200,18289347777526587600,4255057279009738976,15906961073723084301,13899147285946937552,976451610424168665,1047959436558]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w13,w4,w380,w2,w25,w42],[w13,w4,w282,w191,w2,w25,w42],[w13,w4,w282,w17,w25,w42,w109],[w13,w4,w17,w25,w42,w193],[w13,w16,w4,w25,w42,w193],[w13,w4,w381,w25,w42,w109],[w283,w13,w4,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 350 [1719982229931593881,506373964256253696,14114404905232922375,10378400991837271921,10500907342895374107,12861252310289456959,6399752015711018017,1066082496173945287,8609911738413418108,2356707175993238027,801958634451781390,802329075701035531,8217774357484975646,16666430406867859285,16591508091121480992,16504300997599720563,2193787746536199542,13251013315865235637,5133651724578196288,16653859571408126183,2186267092440526417,9102028243096112721,13670027820093083056,6618897263130316213,16198073477396192219,10734267039917524939,8133553964240686972,14048908724418933359,12370228153737105276,8102098905013947063,8102222532117464944,224]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w13,w4,w191,w2,w77,w42],[w13,w191,w327,w2,w25,w42],[w13,w4,w191,w17,w25,w42],[w13,w16,w4,w191,w25,w42],[w13,w4,w191,w381,w25,w42],[w382,w13,w4,w191,w25,w42],[w13,w4,w191,w2,w25,w284]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 325 [4255122150195787760,15112750562156038,6940158077794844725,506145748432221557,12751412406072613367,1949503827785486199,12817277640837706224,14627724691314180577,796664970556256736,5923580430779934,8462358628550172693,506380081794703371,8536397959690322016,6919233614446190768,17296934189962852107,13218265019090750269,6198367402834526544,31648755118788791,6561093804983019382,18306487886732714014,413686567293426438,122969509770169520,12682611656134171694,16148531791628469249,16648560834973053071,2165192988036036816,8072423537808078733,10439271376648341248,536144922878615048]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w283,w13,w4,w191,w2,w25,w42],[w283,w13,w4,w191,w2,w25],[w13,w4,w2,w83,w25,w109],[w13,w4,w2,w94,w25,w42],[w13,w4,w2,w17,w77,w42,w109],[w13,w302,w17,w25,w42,w109],[w13,w297,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 381 [13092464897073698761,13898214057687343557,12539999514958460679,14540372501278035447,3315185614433513479,10734269580081402079,1081085041018194688,16182831776052062990,13092445383704031535,13021515957431284149,12829448163864981940,2644258565352267953,16346759862485459383,6565810331940336048,8048200038418697084,13222022808853772226,121599275952702388,5766045097365865998,8459278526112077056,8582559094010863733,533524855188883035,7183474162045007163,7184672917000892502,5901719248135599957,5777693976793572894,4463477569251323472,2171266213544587611,16224514509619921637,3183800720651784485,3823048307671106846,2752652514533986846,16288148449131957038,7072127100792222258,8598791647285421619,16317477642022298418,593]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w13,w4,w83,w17,w25,w42,w109],[w13,w4,w83,w17,w25,w109],[w145,w13,w4,w17,w25,w109],[w13,w4,w94,w17,w25,w42],[w95,w13,w4,w17,w25,w42],[w13,w4,w17,w77,w42,w109],[w215,w13,w4,w17,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 330 [2381120738420634123,14047326136783544609,1023643255941673442,2644940458786776637,5417307748277357358,813827437273489639,16191016542262753035,9286176927628020514,3797435762007401087,854970609946197807,17559730552998403659,2358727574155655997,5412776037230719538,16296572054048728862,49678623534277235,13114589732570925838,801079226849605488,436374962270725477,826141563691692128,16506507421100238710,7052836077699093777,4496684045871212318,6021839715327960039,6125710362133536315,3986623782673789279,8880525887604471123,7360606813706801639,3832056262928781539,12912353525570450235,16662035368043294259,24145]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w13,w16,w4,w77,w42,w109],[w215,w13,w16,w4,w42,w109],[w13,w4,w207,w2,w25,w42,w109],[w13,w4,w293,w25,w42,w109],[w13,w4,w130,w2,w25,w42,w109],[w13,w4,w358,w25,w42,w109],[w13,w205,w4,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 316 [5901754441194085947,16509760717031690286,3698923500006167298,7065696161112601429,16369990303170311778,2184781503485852498,16389496444432102323,13240830827670070098,3324134246128400321,1949523709350183653,1517169989517685727,12861187834982543809,5990687437998953105,16293515364474229331,2441828502502125137,5828540701609157339,3594348458487456227,1226390755694731806,6582886195864148251,10737990957484357148,17668504453596383577,6565598574751746877,6836748892401427230,16365606408527163873,17001473567940993826,16509696297545168833,16234954264598929666,4482543864241054042]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w13,w82,w4,w2,w77,w42],[w13,w4,w130,w2,w25,w42],[w13,w104,w4,w2,w25,w42],[w13,w4,w376,w2,w25,w109],[w195,w3,w4,w286,w25,w42,w109],[w190,w3,w4,w286,w25,w42,w109],[w3,w4,w286,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 310 [12969227012232920563,4482926824078074339,16662866599214291447,12817555797426966113,16220573970059900385,16293523946579550654,12817581119740452401,12745571937256610577,12961115511941959185,2175768714478165546,6592244544225259570,8102098908688343070,31648825616631552,217083933780981703,536174777054820110,5433799364422275616,12746725311314768099,1019138108223004789,2823232236293318443,2482177509146722946,16378299625371275809,3108175709944046256,14029248362133632184,5408303642473013954,8351395731230418295,6300065653875606846,2186587672177612113,33907697510]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w118,w3,w4,w286,w25,w42],[w3,w302,w286,w25,w42,w109],[w297,w3,w286,w25,w42,w109],[w3,w4,w286,w77,w42,w109],[w215,w3,w4,w286,w42,w109],[w10,w20,w3,w2,w25,w42,w109],[w85,w20,w3,w2,w15,w25,w42],[w215,w20,w3,w4,w2,w15,w42,w109],[w85,w11,w20,w3,w2,w25,w42],[w11,w20,w3,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 396 [7513094964065079781,3121522651064370688,5766062688746604062,13492212011796620608,16215042742147375110,1165959385146585027,16235778326898217665,3595285504733617712,4243044088629047854,17276412069316469298,4465133587240727393,8599056629593487035,16317477642022298418,13531541371670049361,6000255054041792105,3707928500237652971,16502629892703466325,8279039116732141153,13570458259871182307,4518009711311011772,2193502965076999859,4115324417938146789,3110610815456625091,8875358099896740635,13623138451166341931,13597456953792208377,17400731347557769719,13672281059066622416,18018322562084968375,3949921751203262075,13563606897610866019,16120058441627397099,13236532426909364497,11285030903723182535,4423438763563973499,1052802706774375714,11235280657079680847,171528611803348]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w215,w11,w20,w3,w4,w2,w42,w109],[w20,w195,w3,w17,w25,w42,w109],[w20,w3,w371,w2,w25,w42,w109],[w20,w190,w3,w17,w25,w42,w109],[w20,w3,w17,w25,w42,w291],[w20,w118,w3,w17,w25,w42],[w297,w20,w118,w3,w2,w25,w42],[w20,w3,w4,w2,w83,w25,w109],[w3,w253,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 456 [6916943796403779855,2716270864396000763,6566884059692577308,8586225230848243230,2644938673127534821,2172805562790475790,7745102510552151883,12333866501288979234,2193856327085400353,16309070876613249067,13164604913324881072,13164627212892055590,15798056139794687014,9751826489737622710,2193502078125453535,8408469538112218072,6065890974265345367,14114146272836408334,2190162559576186496,7450675970058441191,17874228459322533134,8382982669870235719,449302184770557045,9655825250150019168,6590820408683948151,8760066915835537270,8696885279199389531,5510078544019402108,137086011674692428,13983319650992239026,12442359189916074690,12862042708310143563,12837844281263356709,5414648898252845815,16378315635129741938,8869500502115054544,2052264915019374065,3666330783239439739,4996377386241223659,2387243364477063182,16080016584422281441,3617285848186103235,53]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w20,w3,w4,w83,w17,w25,w109],[w20,w3,w253,w2,w25,w42,w109],[w20,w3,w2,w83,w25,w109],[w20,w3,w2,w17,w77,w42,w109],[w215,w20,w3,w2,w17,w42,w109],[w20,w3,w253,w17,w25,w42,w109],[w20,w3,w253,w25,w42,w109],[w3,w253,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 441 [2788506446174662834,4777101685124489083,8897746950790034036,2644231970648564690,12957106039784895051,2022428570246083764,11029686100478007599,1031925974641745436,3833182438161522224,12867617231561981819,5414648898252845815,13343984669380750194,6592244544227702197,8935413745724640075,6565768298643402587,12954591923287484283,1143201258236743476,3832383509712324603,7300580593987040747,16108279713943008325,7147307582457692177,9183736180780427038,3986589616452208508,12746289977673069150,18113229513660776126,18301984507695141149,8971015628954658611,1374472693331203415,6594876301441372690,5900311654794297800,7799656740276949038,1392495411285263074,2513344051283093489,16293515347563205601,3471802394360163921,13961688939192267310,10589565566043932353,2433689169401174812,17320760463595081202,2788227568290049085,5243279927678537202,10589684793706672197,13457845479489284399,3702056952337608453,16083827356676075746,38960323]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w20,w9,w3,w17,w25,w42,w109],[w20,w27,w3,w17,w25,w42,w109],[w20,w3,w83,w17,w25,w42,w109],[w20,w3,w83,w17,w25,w109],[w145,w20,w3,w17,w25,w109],[w20,w3,w94,w17,w25,w42],[w95,w20,w3,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 374 [13962583105319230331,9634813448660438977,16526807458676880232,17907923106358363568,3340410542872277277,16079244984707075996,1119263842736405955,10072578226651093893,37632058435459886,9633455080728450437,10096608553540464475,5832739027084166031,10588643781763315377,4774496662509237938,2475628465995757659,1023643273744217917,2644940458792019517,12889947677742029614,2670452024439606900,7799662493748575595,13205195280339380527,3412421461743058421,5425531315027293625,12957104626019446815,16137227919128608244,2183000063330210771,4463101706937904987,7723152002901571405,1102857592563234274,2611571854679405093,16479206628820671268,4706263075437706865,5140653801464852704,6584269382662096896,8097478788800307063,8603484394274948615,16538714629234511990,3339752642149213442,7054640747113614932,989828736830]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w20,w3,w17,w77,w42,w109],[w215,w20,w3,w17,w42,w109],[w303,w20,w2,w25,w42,w109],[w20,w3,w293,w25,w42,w109],[w3,w322,w2,w15,w25,w42,w109],[w289,w3,w2,w15,w25,w42,w109],[w10,w3,w4,w2,w25,w42,w291],[w3,w373,w4,w2,w15,w25,w42],[w3,w327,w2,w15,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 370 [3914679475410120533,6067269209504957269,16612654353702831071,15267048693537513075,7089244577051516532,5972667985731849782,16376157236494352179,2161380234605376320,5901700396380970769,10474899837453989662,1923347922984959633,1022930857198756323,13754363733283577397,2171266214886289690,16509678566395544293,10511997693456428593,17127687852529359886,6655376532356520770,16130299185571611082,14247554391207827672,2203521665546148625,6565155990949447964,11914935966229710282,5288904229552754173,11858480588210776980,12878809187965623388,12809049535766651074,11176839251508048562,17420172637464656795,12890069309437193168,5639267882064011959,3104241811689917711,2374296469703968689,3106123941937908651,13236610058409916872,9573330858468740530,14179506857653942315,12747917830525395636,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w332,w3,w4,w2,w15,w25,w42,w109],[w332,w3,w2,w15,w25,w42,w109],[w10,w118,w3,w4,w2,w25,w42,w109],[w332,w3,w4,w2,w15,w25,w42],[w10,w118,w3,w4,w2,w25,w42],[w10,w3,w4,w2,w25,w42,w383],[w10,w3,w4,w256,w2,w25,w42,w109],[w10,w3,w4,w256,w2,w25,w42],[w10,w3,w82,w4,w2,w25,w42,w109],[w10,w3,w82,w4,w2,w25,w42],[w85,w10,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 474 [13740975919171681172,3105481660956264777,13426822264728141297,11284915320013832889,9503360661150006171,12836343453162522667,14537876581314614690,16076620044717106518,17490907571421951699,3142352519689087968,3105461683871002852,3133145432057116593,8875322860165134379,14614453656661076760,14599434326123587013,3119184516429821265,11858480588210776980,16337573701786164316,17420682785204647858,2052281455180735261,14193016957883764511,14147245259804708636,800589648255276097,12830504903683382300,12811299419101640890,14754040601295045041,13886341338664972977,1088528722276701425,13668932507557487038,1125913117055770867,13599493310622314958,18176278214349009455,63542983639949250,13835252454345415452,5484440715146674353,12808731784154533708,2025243364741144818,2020956182989590286,14191321476576166447,2061872343321353435,868249956011424731,13527717183973309946,16208932452087643932,1951214504842613727,1964707548499342959,13311156554500938507,2169375454517181112,18306986369853823867,821614939110841312,17416459556425445147,2008882851044072388,12879401989840106031,13695229982683160823,4903042422438314257,13455168389682760475,12745670395059419320,2005493475470787005,1013094253420296971]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w10,w3,w4,w2,w77,w42,w109],[w215,w10,w3,w4,w2,w42,w109],[w4,w181,w2,w15,w25,w42,w109],[w304,w4,w2,w15,w25,w42,w109],[w257,w3,w4,w2,w25,w42,w109],[w3,w82,w4,w2,w15,w77,w42],[w3,w82,w4,w181,w2,w15,w25,w42],[w82,w4,w181,w2,w15,w25,w42],[w4,w181,w2,w15,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 483 [17994611609039492411,18352398484498017045,12758438388198137616,1012431362792543962,5544979756851123167,1364977238199475003,14754146280613476623,18140833258843781564,18306873129118588693,1134028578251595744,14191175672111502078,16209497112726207551,12948429252339752463,12912859579175126003,16999746900238185406,12352649938113215420,12961111492908551261,14754834411601760508,1097536614243746748,11815522632218692558,17849489002058558232,7794442791936547341,3110698902298740426,16783933638594751339,11723628647055908001,13747724545514714411,16094191569101780457,14514095104221902240,12762176158551448726,6565291252336237589,11914935966229710282,2046312497845997053,14680521793787948202,17783503042105491904,14829724381962161424,2079442690399542435,12808743944012566286,16208960592592482759,6853741951730916380,11197630610209990134,17752923944842967867,6730055510767297637,9169587019305629279,17753116329893163847,7347008046506497125,5745107378210461279,16077091238619872014,4465242252239762848,17630953567308472285,8897804504810863457,7060816987786535416,7060003343696886696,13123315564473999227,17357963073664541177,1953188115011477345,5577410874976959039,17590398374415453508,2158584129527078753,15142186462376247092,3107063603650327283,8929545812960260785,13414863902231476015,13097227160700815842,13380953341176231362,245068537]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w304,w82,w4,w2,w15,w25,w42],[w257,w3,w82,w4,w2,w25,w42],[w3,w82,w4,w2,w15,w25,w81],[w205,w3,w82,w4,w2,w15,w25],[w152,w4,w2,w15,w25,w42],[w3,w82,w4,w261,w2,w25,w42,w109],[w3,w82,w4,w261,w2,w25,w42],[w85,w3,w4,w261,w2,w25,w42],[w85,w3,w261,w2,w25,w42],[w3,w4,w260,w261,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 474 [12990547026939092859,15057704124539542855,13123315555799988859,14614446768234633143,7060605439796159941,12740047528567024251,12517682298674528689,8911369719679141322,15842391886665741855,17848283961573186939,12839722276470792160,2517766961096685501,16096425629626530895,16078728037568475363,13812791080725230129,7060063096443892815,16203704850324603918,6678767555982028565,18090484407986010716,18362265358195534660,2158947576901263201,17502198775520812851,6869667422415070305,5568260131433768693,4805873095613466058,16437623261208920260,12766313272707010481,4749534900207161570,12910448983627017022,10036470417235847986,14682210992280980148,11883911973229792187,5041848218812025868,12975346897949014139,17072155643816385297,2007432193502080027,3394318955203392607,811139155612447154,12368509424158579483,1048994768902392715,13669039615994752123,12774375550579819441,14707379635974419473,12807479892879743948,13601349925441814960,4903042422289840577,4299683701251753418,1075370462388468892,14898395539174437423,14757115991587472315,13957072076389465291,8879827344298923259,12807331041153204703,4259063757862065393,1998502140042791963,11257816801833917372,18143790895816494094,11359759117371317026,16693051782786176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w3,w4,w260,w261,w2,w25,w42],[w384,w3,w4,w261,w2,w25,w42],[w3,w4,w261,w2,w77,w42,w109],[w215,w3,w4,w261,w2,w42,w109],[w11,w3,w373,w4,w2,w25,w42],[w11,w118,w3,w4,w2,w77,w42],[w11,w332,w3,w4,w2,w25,w42],[w3,w4,w335,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 471 [578861778636746984,14898155749797429384,12803936200944222654,4465559877518999235,3245805685432158,12950184621775373770,13959971036884333299,17022355048975413694,16742208053384949992,832408920396631233,4663618925190986523,10055318751050998004,953370295794351019,13741955115883159355,5733363040728452915,14757388065209327103,18140832507128385022,4746622612272036882,13613462749148138694,17002491336910171116,17744709627908526059,15340350683122346768,1366227588497851861,17045435689623736143,1138631409358617403,4291241305488555218,4518152487655428399,13334942147124572987,13563713969260892403,13532134685194044735,15762245425002431422,14100987955467957974,1045191977881424064,3103410812112214139,13310593972615454964,13238474808753685178,6793597372449696578,962997179121602037,11188255990127222029,16919952051337403406,4670466188483861312,16499852994178518516,1045266402483930128,15734553051978078331,1093015142088081955,3135270292236835981,15819397029018712107,14766210858556754540,15574287198150771432,9713629753865129396,14829527800083954619,14459514473570091279,9380888659584909504,16090601833241517326,14899267472985405411,1246]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w11,w4,w181,w2,w25,w42,w109],[w11,w3,w82,w4,w2,w77,w42],[w3,w82,w4,w335,w2,w25,w42],[w3,w4,w335,w2,w25,w42],[w11,w82,w4,w181,w2,w25,w42],[w11,w4,w181,w2,w25,w42],[w11,w304,w82,w4,w2,w25,w42],[w11,w3,w82,w4,w2,w25,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 442 [6655373237830110593,12287324296157733850,13092209837440909209,13166421698845783751,6561174871730563974,17643328564151570664,12744921196962614845,5570210862064143861,16083996754304295903,15336117738908472291,4464432526617262773,15295583585325239694,14969611893023327444,5743231149879017706,11402539038861196046,2135221502852578744,17072105964756094285,5610116233876265947,17811470776142613896,14691832615414902333,5594701391113273776,12368509383998299099,4505078330079021963,1045055569069123722,17067301025625309743,4674460429579661275,4283755854558327733,12288704135247530619,7058497215086282225,16090584260937106890,11816617822953911728,15687397433606987023,14183203997761074388,5040758452970733054,16090592142464177364,1020925687986488640,13295332048836779144,8906728674981479090,3136677080057289549,9419422349623736363,13199854362547107883,11660961434775155449,1920705775116701051,15734553073536826235,12977997008566735395,15545598512326395831,5594677768088958164,6852971017110019917,18133116950267368660,15916811031171271563,18108891450602550484,6864696729343444219,4020]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w11,w205,w3,w82,w4,w2,w25],[w385,w3,w4,w2,w25,w42],[w11,w152,w4,w2,w25,w42],[w118,w3,w4,w336,w2,w25,w42],[w3,w4,w336,w17,w25,w42,w109],[w3,w336,w17,w25,w42,w109],[w377,w3,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 385 [4464427164551038123,15081787631380286910,15298640955281099332,15303035055664657620,6193961611701800260,9529832367537931359,16437717408909233802,16725885292289662593,4313106000750009921,9826588861310952667,1117881727147322177,3137518600730225474,3135270661991449272,11172947298651976164,12369981893661450107,2934811637806909362,1051513182864871307,10745382662182517131,18249973539874217643,6674867547894885373,15760548899853089372,12732251374678629055,797748540133739296,13236330454854617867,7719423425072800230,13526212815968711199,2504255066134505163,803526275922357036,6587374576835128100,16192042709516566283,4497849120969831857,1039043349853369572,2246850960356490604,13020948740520195762,4464310924167524532,2447341044852974846,1039001889555095147,2166485072423940321,2175772655785098859,2442835436459269739,3344827306549183595,31896548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w287,w3,w4,w17,w25,w42],[w118,w195,w3,w4,w17,w25,w42],[w386,w3,w4,w17,w25,w42,w109],[w195,w3,w4,w94,w17,w25,w42],[w3,w4,w387,w2,w25,w42],[w195,w3,w4,w181,w2,w25,w42],[w118,w3,w4,w371,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 374 [5382932832197018340,8135388150346173108,2162261842085309680,13164072748018257515,64934129294843398,2616508899165719403,4565414563454922619,4966975573127574593,4957279309300872197,13094316212517094406,6576516932019376629,13525913611855151423,14318844162345190843,13165969956839798470,4631308709244812214,7736054129691941678,4888296420265013476,14264126436436503310,812050113867550315,4466379236039451615,12989995115073258511,16552898741202603196,16454846071037082816,4701576887037478840,4488433145945014591,12874572405517108799,2615096918404023274,2182752814204068068,12874572405565343295,12333866511736127722,11666590370171511326,12889913095233625163,2934291634307484802,12342992338107968286,3137649441976267435,1021097942820681099,4939209476142607245,12325868069093874475,13311156554500793515,60088]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w3,w4,w371,w17,w25,w42,w109],[w190,w118,w3,w4,w17,w25,w42],[w288,w3,w4,w17,w25,w42,w109],[w190,w9,w3,w4,w17,w25,w42,w109],[w27,w190,w3,w4,w17,w25,w42,w109],[w190,w3,w4,w94,w17,w25,w42],[w3,w322,w2,w17,w25,w42,w109],[w3,w322,w17,w25,w42,w109],[w16,w3,w322,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 459 [3175620667741614603,12746430953934228235,14680528354216896183,13164798819485608806,16623420309624471616,8867112355067596352,12988930940585922788,16728763882308652220,2971796209568529904,14678608342315224200,16629179591604363983,13165911685046920880,12816996353665908683,18220224833824730359,16072860771137347358,1038939823502963187,1039110991138024444,2252362556557614916,5709988374188838852,14678018121266088111,16121629135719902255,1295062560349287411,5459577588648136628,4957279312009739072,10655476165173527558,18229600202861002228,16454820482092417247,411438743915180426,488300176634414784,4629818093418343434,382906535445005909,13026115999003690442,4680747829922415813,13092339067190802186,565049702809448624,7404164542093443573,30118335404335584,17572902122394223941,6972123422104475509,6156532086498354951,12685426296993464503,1005722012212396139,8582840570175423753,13740498612285427885,6935636136785543278,6156532086498354951,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w3,w322,w2,w388,w25,w42,w109],[w289,w3,w2,w17,w25,w42,w109],[w289,w3,w17,w25,w42,w109],[w16,w289,w3,w25,w42,w109],[w289,w3,w2,w339,w25,w42,w109],[w289,w3,w339,w25,w42,w109],[w289,w3,w389,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 327 [1010417494419419227,12805387522838478876,13428710217414741509,6578717110688610245,16198051758878710432,1641211188636162065,13339199482146548508,16509670543113673621,3327174024737086625,1014245751852522144,7723135647665229887,16551081659954802913,17446434981980282417,2513886347322883901,13921454509875482851,6777968368413454817,2175591650730881515,3823048307642356194,3670930543946621470,6598307477799965121,2184775913551451577,207948376546067914,17357212928593487274,5827982141458473296,3337697418172281313,5787656100995276336,2171266431916892958,6782053712030528993,5900311661398540564,3328211053847654446,2070681030194]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w118,w3,w4,w17,w25,w42],[w196,w3,w4,w2,w25,w42,w109],[w196,w3,w4,w17,w25,w42,w109],[w290,w3,w4,w83,w17,w25,w109],[w9,w4,w2,w25,w42,w291],[w27,w4,w2,w25,w42,w291],[w3,w4,w2,w292,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 374 [2255741584580628708,9245977656540135535,469984437195524080,4928456548088263776,5746509974063086587,11532799157827923892,66340600227677898,15869577865169276780,11583475604701330652,16144941770199658587,6591930704071946691,1174238510132801760,13742171410791773889,13524556431900830574,12417817132121013,918790354816208475,6583030368719297342,12845425077009101024,4463730285078245557,1061542585375681407,18071473857228659547,2187567408295992290,5742622217314087140,5383402578313006027,16815479811719080875,17421525687941780212,10195039040983352589,2043258172835986573,14539902574608981083,18270274166799043009,9834967682561945357,4479775595657309069,11173009904147423930,13604463183087324190,13381288169017606626,13296172198275003129,13440343156607699029,16456984150649891461,16457671756229787841,9099045568757654259]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w9,w3,w4,w17,w25,w42,w291],[w9,w4,w17,w25,w42,w291],[w27,w3,w4,w17,w25,w42,w291],[w27,w4,w17,w25,w42,w291],[w3,w4,w292,w17,w25,w42],[w3,w327,w2,w17,w25,w42,w109],[w3,w327,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 482 [7531522770169322331,11742490597783948235,9634820143423274783,9633568332343140219,6611070903616003931,6614762716755333599,8901290776131127855,11742044496661808568,8888926154601642543,12776623348523254751,1287971613574118901,17436301462075667891,17604816431071345199,14755959593447928093,16990445100861814716,13602473203931084721,13388016168384969925,11743751532055952581,13599969975106256060,7329701062922791116,9511748630793866187,17704187087953442884,6594872183750176573,9780917628235908536,10300822538098384654,13094362915736970744,13315837334196796917,5696631890482267580,14390673026973437569,17356816669312793804,14245254350967086725,18140868029714207228,6910207110460180615,14449939647128008910,2159394436420503544,5745567401474612076,1510313021853791665,12683508118213057371,16482255535987471461,14280439153220277844,6585665611753344507,4751214386510848335,3133128596854095956,7786168227563318043,7740399174885493356,15814138715771846720,17298075092555269456,6530249474195540992,6076778697324086555,6919353164868829408,16721290438431963003,28924716765806821,4635417906131725062,8215937876709736544,9286234415350418935,456277536304821774,30039]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w16,w3,w327,w25,w42,w109],[w332,w3,w2,w17,w25,w42,w109],[w332,w3,w17,w25,w42,w109],[w16,w332,w3,w25,w42,w109],[w332,w3,w4,w2,w77,w42],[w332,w3,w2,w295,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 345 [7760230726708017163,16091441792929543680,6919233274506138512,12709159134218975099,4635418841470921486,8098967878266980192,7786185824238049109,3392408348930441580,3142618569035161085,5773089031462398876,2310114816532269630,16380475001932521518,5616517880738615840,4675135596441952560,17307301610731278657,16357888714143383629,3595285504553443105,3392303701146087982,1165959385146583069,3536474070586616686,2175852354443797022,13898986010187943413,15268062955167297728,3950621364722677205,15688792576597662478,18243886614911415269,15051958162575679565,6710616157642847205,1737597274709328158,13385457759535043086,14564168276573753426,6498166561676699077,892482469]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w332,w3,w295,w25,w42,w109],[w390,w332,w3,w25,w42,w109],[w391,w3,w4,w25,w42,w109],[w198,w3,w4,w17,w25,w109],[w74,w3,w4,w2,w25,w42,w109],[w118,w3,w4,w2,w17,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 306 [15200740785289543905,3596618950900787425,68150136648360478,16379841583725302242,2441828965903572513,7934975218195490078,3471802394360222740,9273441727099580974,836555854276442123,9780376536269979663,13694514561481181307,13740736136842554987,5616112846412740582,16437585606491307136,136238316957625092,12736403720290698270,488289432175946251,15911515915203689403,15896822935984017660,868240405066431708,3388960823071247008,1012396028593046973,13860687679542583452,721947160441118857,18859047861918766,17496729768397964756,14127419279102681165,15050902686215036680,4991114952981548354,15124323418316734510,10086809359855505413,3841698699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w74,w3,w4,w17,w25,w42,w109],[w74,w3,w4,w25,w42,w109],[w118,w9,w3,w4,w17,w25,w42,w109],[w27,w118,w3,w4,w17,w25,w42,w109],[w118,w3,w4,w83,w17,w25,w109],[w118,w3,w4,w17,w77,w42],[w299,w3,w4,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 352 [7841601210275284155,12704081617008722284,482662284249557867,17357079379778975152,2277695636598983709,11741063383457069519,16198336458798456923,18383462825222775536,1124946570026946304,12817510594472775168,18027678466838568460,14537738404569399458,14042395163005562374,11741055752882384393,915603585386531552,13475605420995288286,306337684702011292,6558076386445228719,314043314519465884,16121549994715758660,10313112325728893956,17457233019323055995,17438483879531842305,4617560984459628621,17360162771160184500,18071483156053040896,2304981126700358626,16455009881311609328,2242314037851015096,17582604560431841791,217595564435706189,13001523652213399374,13857658309512768527,16162838864188268296,12997916740117651340,18105702300346372031,12760069136491889915,4679153131086675903,4470861374917975616,16429945689185977060,18105601779283807746,16429945222293881828,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w16,w118,w3,w4,w77,w42],[w332,w3,w327,w2,w25,w42],[w118,w3,w327,w2,w17,w25,w42],[w118,w3,w327,w17,w25,w42],[w16,w118,w3,w327,w25,w42],[w118,w3,w4,w294,w25,w42],[w332,w3,w4,w2,w374,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 333 [306383596944294116,6939469803883288548,12442596141851273990,5052482780682013380,3337083642354623774,5830488083060142085,6108304574829823232,2207529264367017559,13843682487777905787,12470269784693015748,11574431226958620106,9417845133439256496,4656903040071122987,6678010920985419790,16198176052390984284,11254862670801145328,611231372480104416,4818927332426808094,9286276385333068000,16184820154737100735,9223909071109758593,3318231397700755424,15122815548595363996,9633727942850452998,11249439668992739419,1027349352506170459,4616261364951026336,9419326453162157508,12105958379439916421,15056875818529899722,11391278940650]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w332,w3,w4,w374,w25,w42],[w332,w198,w3,w4,w2,w25],[w118,w3,w4,w295,w25,w42],[w118,w332,w3,w2,w17,w25,w42],[w118,w332,w3,w17,w25,w42],[w16,w118,w332,w3,w25,w42],[w118,w332,w152,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 453 [16861547558536917216,16887559915930780672,13271548110608026624,3119953102156475266,2206797129243591904,8136417565518120136,10055131076408150860,12249914162060200119,8414778254155958876,5493631253582203980,508346764771351722,11531185860165468856,17645121279580300638,577868610108655345,7519750995128603103,9513025204800304640,6919218939818239333,5827788172997128207,13765826249278107141,4634279886691902256,5960561585612130308,6678330133289762917,535945176024152668,3486934960810550542,7131450354195433008,6288439397062926405,3413735665169346375,2159320712622802800,593921057206269667,16505138993801748968,22525724889974368,7446508883470077957,17429060813149668864,536033935583405361,16164849387674348302,13454318805092468304,27786251025277410,508809475974]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w118,w332,w3,w2,w295,w25,w42],[w118,w332,w3,w295,w25,w42],[w118,w390,w332,w3,w25,w42],[w391,w118,w3,w4,w25,w42],[w118,w3,w4,w296,w25,w42],[w118,w3,w4,w2,w17,w25,w122],[w118,w3,w4,w17,w25,w122],[w16,w118,w3,w4,w25,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 405 [38281286743250176,3354267892945782021,11274627528403367979,8618847678809621962,8576542969334485216,6354021971024937040,14455600932161873158,14267518482443667081,1033541438919001977,440931100897861638,28429316337924192,9761657773182223877,289443172072253302,576494299764498048,4674960292707830526,9286510053186985998,611231372486188528,12988909221104825374,12992814230305787839,791227238141805039,27388816408906250,3138930392573675588,18105872721732678328,6674879666145179406,176185437096753756,4566094858427433584,16070814538826547313,1437176646948849684,12713785378427436027,13812890930224529343,1134823610854151167,18108890603118466271,5743491744561577998,1027911569907918606,575329647400001031,1593507952]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w118,w198,w3,w4,w17,w25,w42],[w118,w198,w3,w4,w2,w17,w25],[w118,w198,w3,w4,w17,w25],[w16,w118,w198,w3,w4,w25],[w118,w74,w3,w4,w2,w25,w42],[w74,w3,w4,w2,w25,w42],[w298,w3,w4,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 367 [1503936223799993595,9512729684085836234,17607743095641624500,17331048065556038665,13019589982076189,915361302540710372,11575377217141930820,4614805195243516064,4613946675716991774,280353761408025736,4701477247986041860,5207252715012022286,4656511592446312767,17429064631801892016,16437585525926842701,13712920863414967808,857018744453148224,16184826610657025006,5618737379123698820,868239342128857185,368743904562162185,9995942485078858922,702711273051652224,902321688908777502,17706078439809069256,9231987864675410161,16720339154094595576,12739499175021441520,862455955987127173,17870825039105340128,706132759759313664,85006548098665372,16162889031621865968,9635551587306538417,2242246246799378432,63273597186209215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w118,w74,w3,w4,w17,w25,w42],[w118,w74,w3,w4,w25,w42],[w74,w3,w4,w17,w25,w42],[w118,w9,w3,w4,w17,w25,w42],[w27,w118,w3,w4,w17,w25,w42],[w118,w3,w302,w17,w25,w42],[w297,w118,w3,w4,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 386 [5616235725917717936,14245413667434717233,16068968050183855625,5790301304837241364,13813771535943747584,11279757873222977615,11241250615028910088,11241156254073098140,9928694317602179631,137855532150950344,11279764309436919936,17703897297686654472,1503927073951330289,14636136941724859156,16115280583886500043,16135586011051393316,4340890294254155745,2471901931440659291,4464679455600458928,5616799015015250735,17055204691487521586,17707906735563284225,16126164244197322752,1510317961430545700,13386305267968211835,6176050361355292149,14657106103868816219,13970020380220016331,13963511739429979581,9225696353424499953,9602947297778861128,9822280093957666395,5617590622758011215,16107224253940820002,17356692035401659940,5617360987048790220,9389429645446743602,7360253761734111716,5044144716308694528,5743343467028031390,8206814457406715131,8895866765521125393,5172733780158127607,5136201740248445044,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_108 : List (List Nat) := [[w297,w118,w3,w17,w25,w42],[w118,w3,w4,w83,w17,w25,w42],[w118,w392,w4,w2,w25,w42],[w118,w43,w4,w2,w25,w42],[w118,w299,w3,w4,w25,w42],[w299,w3,w4,w25,w42],[w118,w4,w236,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_108 : LevelN true stop_T 7 stop_d_7_108 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 384 [6793748493531738340,11298670882217410879,4908365200297307120,12716983151420653887,2179966292417842364,2586214028117164351,17584908236328006335,4539908933014261745,18366206213277724481,2253409794052315453,18121093218198244863,14684906855307129828,6583433619677906500,3471243908215524,28112383375316236,16336122516446054150,372522422579028065,12895871738686275664,6415209952989175814,6919286051602039129,26433362952482928,14267517244318044165,16158423390605391729,5620405453217204674,4963333974789979025,16163348369317036168,5746509828012636999,38773762396647348,2159481501622782923,917802000733674750,16072293596217196468,4751214386510826561,12325415031407697941,12348876836527410347,308783548367286443,16912800360362561012,12333985725883489857,132821476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_109 : List (List Nat) := [[w303,w118,w4,w2,w25,w42],[w118,w3,w4,w293,w25,w42],[w118,w301,w3,w4,w2,w25,w42],[w9,w3,w82,w4,w2,w25,w42],[w85,w9,w3,w4,w2,w25,w42],[w9,w3,w4,w2,w77,w42,w109],[w215,w9,w3,w4,w2,w42,w109],[w27,w3,w82,w4,w2,w25,w42,w109],[w27,w3,w82,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_109 : LevelN true stop_T 7 stop_d_7_109 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 457 [16797936129136987819,306531807347731121,1056950334582186212,16437764141924368452,306531807348320945,1056950334582186212,5765154938355310341,4630860038242967104,16911548896128623886,4955125917631859755,3077307310796760220,13309485634777001643,12368509423525209288,2159366807470639948,14178537949582386991,12356387310353955508,1920800942301322155,8867050778598106235,9995942485078858916,1953290686285799245,13386876990386830203,11275741663994826999,900931854119210140,13386871562053393531,12761824328538640631,8867050778493914695,13454706998899399844,13606777209392050615,12741542122874474107,12741621289030045934,15481881347241087230,15407043988960959158,3439639665997377749,3390381294297997521,11293986683991952881,976451660493426108,15136543320458657038,940686680279294204,16951497246284971517,13174958272715744253,15408467788335928794,18301876801442403263,13599856085375647164,13406104079160745116,10343567416170313138,1953386095629513459,12976068600110819883,13455168389689052695,3133145880198822072,12911779981704239899,8897868187521765623,18329598770779381983,229]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_110 : List (List Nat) := [[w85,w27,w3,w4,w2,w25,w42],[w27,w3,w4,w2,w77,w42,w109],[w215,w27,w3,w4,w2,w42,w109],[w3,w4,w181,w2,w17,w25,w42,w109],[w4,w181,w2,w17,w25,w42,w109],[w304,w4,w2,w17,w25,w42,w109],[w3,w82,w4,w2,w17,w77,w42],[w3,w4,w181,w2,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_110 : LevelN true stop_T 7 stop_d_7_110 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 426 [12876687490232888076,17848661953764602610,8870713796678613968,5165876692086404113,8911369719679141322,13530985579364343579,4574524784324885447,3401058911551420345,6466803940795726259,1223212943935249205,890971224466615723,13804623141194697883,11221895615073730793,14757341169462407471,11212762624427893983,13177778366816825567,1138766372035358953,7930260512084917458,16950365689803628767,16984746428855137259,6704747541695393195,4592638060924975931,14757393689277615045,18032391009011366859,5189601756053367971,5457153752588577816,6170601024785747638,1261549421815025146,5560623843677716460,16509670543118579243,2742462144759768322,16380475002200956974,10788687758769893920,1279551098094421339,11665763540666291474,11542213537589517404,16306957364177280602,3716663708506517731,17642710035135952884,16942052725483819597,7125874266463861739,7376085051878084163,13310599498821186653,4552720178362601402,9419326665457645706,9333760893376410411,4054413404910315553,16331677095608574737,561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_111 : List (List Nat) := [[w3,w152,w4,w2,w17,w25,w42],[w152,w4,w2,w17,w25,w42],[w3,w4,w2,w317,w25,w42],[w9,w3,w7,w17,w25,w42,w109],[w27,w9,w3,w4,w25,w42,w109],[w217,w9,w3,w4,w17,w25,w42,w109],[w9,w3,w4,w17,w25,w42,w135],[w137,w9,w3,w4,w17,w25,w42,w109],[w137,w9,w3,w4,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_111 : LevelN true stop_T 7 stop_d_7_111 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 434 [6865753308045345092,2656978098691896456,13270848043418878652,9549954581474319922,18105235948998541179,3761650160521593156,4948202047584219620,9652487171026589713,18141265599831498564,3337081442222127237,16435293164259069505,5383031040169272368,3110584248290555019,3119952391284318896,865448419370553216,2174055873201170987,13428641897095397866,796756473822889154,6567925792305273611,12881076344336673771,17380762444104054198,13092163192985690957,18243901062091174069,18193166027810656061,3340470788254596219,4316434154324442012,7835061874486097119,14437275699712102075,6595563400119511993,13565650749210603807,9636282493213472901,4751947430896320079,8308567594510906399,7781166772953873452,17885165510705880893,6176040512684578093,16097472233537070171,3412408827447195956,17430539499371977482,14246487952272022292,13530990071998366145,5711114219231494885,3421534759290905330,5618861620332186544,2271272120492163091,17997985203835609855,17607846372237620045,17849935440074726306,3809864536884476674,17849366604582964733,12707850830646813517,9461488572719369404,17433968216649988955,13094143688586320731,650094640571637]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_112 : List (List Nat) := [[w137,w3,w4,w17,w25,w42],[w9,w3,w302,w4,w17,w25,w42,w109],[w9,w3,w302,w17,w25,w42,w109],[w297,w9,w3,w17,w25,w42,w109],[w9,w3,w82,w4,w17,w25,w42,w109],[w9,w3,w82,w4,w17,w25,w42],[w85,w9,w3,w4,w17,w25,w42],[w9,w3,w4,w17,w77,w42,w109],[w215,w9,w3,w4,w17,w42,w109],[w393,w27,w3,w4,w17,w25,w42,w109],[w298,w27,w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_112 : LevelN true stop_T 7 stop_d_7_112 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 467 [17645124093636264160,11902434046866219249,13425049198653714912,7928676062698880501,6625357035952092383,2165299998520114975,7715443247621614699,14924354877594207276,5899688084140707407,17780158309097815024,14866219006507756772,482662268806147183,18432757190133605580,17432535097130357837,13974615152943496420,1079924913729424331,3241514380804541644,11744195887814920114,14611643646446664892,1030409981296143210,8866193472450588795,18175345223360257740,4908854242188446367,16094497610500669761,11516544042932567793,4921862346813754874,4991359984793094923,1707995590600745339,13041293424910120881,17343616935029339639,12839493687629840157,5618160680892037040,13213415601918664564,5618163772440945911,5618163773262509188,8908955391924861844,1202665814268462303,3704131189770085499,1165852550364920646,16695051965855136523,4308749537611838961,6042772964179653855,7187529458372719839,5616240123798276804,16077901179918418099,1368465224775891554,17563866258355597244,351206704153243451,13779877212563246590,14569070321119055043,3430632490711061243,16649243158200515009,5738418526241027007,1287802023217688250,16092470127949585907,2161288978140885777,12985249073530482437,17813107840256962798,17358178016723387475,3311185120534250317,4592638073684048838,5827583960415075269,4592753307799588342,9390532080743240693,13329696090383924728,14128347269476824502,14266283076505958331,10313102983508477151,154774749609851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_113 : List (List Nat) := [[w298,w27,w3,w4,w17,w25,w42],[w394,w27,w3,w4,w17,w25,w42],[w27,w3,w302,w4,w17,w25,w42,w109],[w27,w3,w302,w17,w25,w42,w109],[w297,w27,w3,w17,w25,w42,w109],[w27,w3,w82,w4,w17,w25,w42,w109],[w27,w3,w82,w4,w17,w25,w42],[w85,w27,w3,w4,w17,w25,w42],[w27,w3,w4,w83,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_113 : LevelN true stop_T 7 stop_d_7_113 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 435 [6595434690138113160,65402250935280863,9635552011492197816,15298156762346576654,10146343834599350139,6595434693845876872,9602945806848947167,1046238070095328859,1296135954384414811,1635583773448757083,17603994828067122220,14770727323426807643,4610684335409263503,9423420175953957369,12442442802404207660,59758417019061942,18160006833409117380,2656876166945498360,1296983691909918662,14754056008399527676,18196838424146379468,863772520778887112,3200769379331242763,5531811559367207724,8871752667811773188,18429769743425600764,1459724894743624901,3311748079077834817,17523431791563779920,17533885075779018693,4938110233257657677,8897727786940176305,16110493313436771126,13115290305266431316,8904725559976114096,10662623297108687167,4574412538699021179,16107475119471105017,17850163693012383572,4581653922279553939,5166773892664759289,5746509987756866324,13238243934047505275,8933468168432695216,16570908104493349183,14343731935681691231,1295570793247458738,5617592659936750683,1670266716566825956,17628178592682279647,6115626565928704818,14704799375327360442,14446417797585879327,8918806977195020799,18212873331578839036,18185273593228762897,5625554895470616376]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_114 : List (List Nat) := [[w27,w3,w4,w83,w25,w109],[w27,w3,w4,w17,w77,w42,w109],[w215,w27,w3,w4,w17,w42,w109],[w3,w4,w236,w17,w25,w42,w109],[w4,w236,w17,w25,w42,w109],[w303,w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_114 : LevelN true stop_T 7 stop_d_7_114 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 390 [13165639933676424891,12967465450314937079,12419719743843519583,12347678642480529775,2823184901241221407,11808256907397432031,18182403181768472501,6562305772533568845,17374706996551725423,17374870104967174929,7268548079314238225,17848703067018950576,7268553548470357521,2249070767387906545,1294051378058883553,14685049146513486111,7155643577556288824,12442397489057718575,3312608926574315716,16108366781525188528,10948584653933233716,16108457259428268415,14757337176820871600,17379316779276588255,1366108971218317207,8041163456155057950,7977822273824314360,3424692363123091567,6911674185097661377,14146922660956651195,17560787149199002314,8308561680342407213,6898595798117072828,17672050981900932091,1014786920890556177,16247366714829971224,16140052260007098032,7721054386169724740,285999197214474980,12903682331479314732,14680523956169216486,3180316383970585394,4676622351179310187,13232665450390691348,5036910106291081446,18433171035907834177,3595116195897009061,7718677483739835166,3188103501379449707,13527421488164237659,7722596300159365932,2018420867272540900,3333198850924894990,4622576561141755968,71362227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_115 : List (List Nat) := [[w303,w4,w17,w25,w42,w109],[w3,w236,w17,w25,w42,w109],[w236,w17,w25,w42,w109],[w3,w302,w94,w17,w25,w42],[w297,w3,w4,w94,w17,w25,w42],[w3,w347,w17,w25,w42,w109],[w297,w3,w94,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_115 : LevelN true stop_T 7 stop_d_7_115 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 311 [16365618349507534609,2166485065129911985,2191878851864575595,16623748757367834290,1463105070536801858,2177033387523502024,9389429654036573030,13128945954084539983,2242347738333070310,7740313680845162162,7268561769554175667,2191954730010267593,7719717209491333604,4486120355557428724,7268607921678982763,7057071212840623690,7630499844737353216,8392709006675559936,13493475319422930868,825363127736747963,8103915323029942455,5136201748570250816,12818573834151061172,7736661407142134758,12834813765906457662,12856487339117305670,7268603221038220006,7948790554114604619,12736125959774727360,4746880047452458944,13971305948557233348,532249339170383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_116 : List (List Nat) := [[w3,w4,w181,w17,w25,w42,w109],[w4,w181,w17,w25,w42,w109],[w304,w3,w4,w17,w25,w42,w109],[w304,w4,w17,w25,w42,w109],[w205,w3,w4,w17,w25,w109],[w3,w82,w4,w83,w17,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_116 : LevelN true stop_T 7 stop_d_7_116 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 317 [11815825997519184257,280632622461310175,2414232951445787653,13129765033198097681,482662268759960382,199932948199523589,16417395207145992277,7268737362977431073,16293520145182073854,3415099754091008081,3823048307671106846,1226088897811046974,7727823687893364964,12755602500282428460,2441828799661190933,1518295545087714590,12614922520966997425,16509670543337401887,1517170388630442242,368767905822794526,16293518836960735717,9109633118447134385,14070616524760211217,12695156843443257295,296731680136106214,7268577135351314404,2527327671400998335,12922198572017730527,1005089139414736455,5452922506110003969,5412837696978705986,8421525353879221323,1089]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_117 : List (List Nat) := [[w3,w82,w4,w17,w77,w42],[w3,w4,w181,w17,w25,w42],[w84,w3,w4,w17,w25,w42],[w84,w3,w4,w25,w42],[w3,w152,w4,w17,w25,w42],[w152,w4,w17,w25,w42],[w3,w4,w131,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_117 : LevelN true stop_T 7 stop_d_7_117 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 316 [3752306966683508531,8643609309906617311,18157180978958563199,12411837279446971876,3905480984041078079,16087955477857256462,17273269692445733236,4962820958446294592,4477672410056260486,16079787467519131873,16083629395005010548,3594468652190937972,4714781128656171550,4463455555647038484,3389931022743363845,2177020788700541106,14980201837504632036,16437631633796755728,15122832522593181201,13285488354666429976,12990038861898352119,8421482916870373871,3987057344138989045,2180582226789266462,4747710929952445201,2157527819784354811,9653570767282037133,18129044535877596383,17272445945927058171,2232453889335092033,18142666306563731732,8452688555032749901,5695880284122439547,18157178768392583101,18104718102949531156,16379521150091387934,296950664107373637]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_118 : List (List Nat) := [[w3,w4,w131,w25,w42],[w375,w3,w4,w83,w17,w25,w109],[w3,w4,w17,w228,w25,w42,w109],[w268,w3,w4,w17,w25,w42,w109],[w3,w4,w83,w17,w228,w25,w109],[w268,w3,w4,w83,w17,w25,w109],[w3,w4,w83,w395,w17,w25,w109],[w3,w4,w83,w17,w226,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_118 : LevelN true stop_T 7 stop_d_7_118 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 422 [5619776414498550753,5746509691554684903,5746509622090482705,12979087449832243683,3200726916185656176,12397120509442964395,8866311182428153772,4842771606706997172,4948236952877184180,11114307542431510008,12819129454062542328,3234977367641835189,7740476090372271115,17779000541922255933,7980015985704772893,16481816031396608875,7740355213282266609,16340661123530054444,16961333301144696240,13526195080464676587,15194999298616667723,7735895142660564404,4888296420265014379,2160237619342699278,7867215363686951824,18132582253458502367,5899552077267017021,2674571195179146738,12969890992487224543,4906757548663319563,5617877381471657835,13525425370480041768,3190886041186882015,14857282447551455163,12882184667895364298,12966526381437350069,6582871478183422811,12818620006174931775,6587459328728233909,13168055677741656939,17777315989414131638,6587436630519635748,12957384667874112351,14318834034829996213,13744623992206280162,3390696407547377334,12370451522414889678,16410222998445573291,9574387186296288432,5899552145934251699,18109501853096869835,16488798409667319373,13035311534236165809,4489313997810357236,16626515129922251627,18167147573759863616,5387620231624829764]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_119 : List (List Nat) := [[w127,w3,w4,w83,w17,w109],[w3,w4,w83,w17,w77,w109],[w215,w3,w4,w83,w17,w109],[w3,w4,w17,w317,w25,w42,w109],[w396,w3,w4,w17,w25,w42,w109],[w3,w4,w94,w17,w77,w42],[w3,w4,w94,w17,w317,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_119 : LevelN true stop_T 7 stop_d_7_119 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 426 [18316125383079165487,17775812448636395506,18173713132355808211,5993714770492390959,18204639744686478047,17430817130348899133,1008751275988016909,16460211465809616863,12341022327368496819,17357681530905250484,17832915309088961853,13920551762779196733,16167890730870575867,8566991417650766577,16090850221307064415,16070515711601951092,3388391157644806020,12991394068611991038,12453573117886089914,15273866687594286399,14789747149380535468,17561590206228821754,16455376744786632237,16092482718121350129,16916615583163631204,13550777445756124736,16166656079839748284,16198322235894137985,13599546736438676416,13600508448336097468,13524427518461570750,2165299838136829067,4674943929622758623,5457149866795987035,13504936476893167286,12745287807312913499,13898208560479733173,409833844022234113,1010181663929273520,13920360402977230341,18157183417439157195,4927026388378059604,13001523652043537403,3406443180526123727,17271580840777727921,1010410368137031744,13550782402369993916,341354404588338176,13559781784686477316,14627797947245120448,223543379127472]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_120 : List (List Nat) := [[w3,w4,w17,w317,w25,w42],[w396,w3,w4,w94,w17,w25,w42],[w3,w94,w397,w17,w25,w42],[w318,w3,w4,w94,w17,w25,w42],[w3,w234,w4,w17,w25,w42],[w3,w392,w4,w2,w77,w42,w109],[w215,w3,w392,w4,w2,w42,w109],[w398,w392,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_120 : LevelN true stop_T 7 stop_d_7_120 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 438 [9635474448346101888,6594870875657208143,14042359445149778408,5225916905546319804,6614762884645564507,757976703692197360,17345699712506579148,9574377603478571085,13527477713391079437,16166602972160067163,920335237436671409,13898332041981745966,13884804088261783051,4746897703860182539,18157181218345778171,2232453889335091268,1031237334521126724,14628900828005858117,13550778099305809476,48183074743205696,5973122484696793156,16094631613646954376,2271424936427409587,17673527894311549039,17392766381312829517,5083585449848414193,5900863400915801311,2259509931737892438,17272618829880145007,13531550030381507393,6823041526619643497,17370224040613953205,15481881348555519504,6153418820947401398,3986589615051322679,3607211559687015710,18143816591097541411,16999738303359084432,6749608784348036284,7362881199764474892,9448098325298564707,2189511057090983979,7148957960459662947,405433267384]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_121 : List (List Nat) := [[w399,w392,w4,w2,w42,w109],[w392,w4,w2,w77,w42,w109],[w215,w392,w4,w2,w42,w109],[w43,w3,w4,w2,w77,w42,w109],[w215,w43,w3,w4,w2,w42,w109],[w43,w4,w2,w25,w42,w400],[w401,w43,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_121 : LevelN true stop_T 7 stop_d_7_121 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 319 [13276101932666992179,16010330074012920706,6002003400816860747,12891162217760748318,5989314608665780069,3833499325167785269,7065692502077204051,16384908476935976546,13599904351917368103,5901894958198978831,13902243597566817118,15758393502192283867,15406829771377260246,13894542799052016949,136548838253064411,7070904660526519557,5994940077142013235,15834918733341387571,13890749104517725887,14974718972715152848,3833441044948647899,10851776147720065257,5899251082829867806,7358408894259220750,5827681650060103271,10378271588656341008,7306246314174353422,8528541283109991797,1895]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_122 : List (List Nat) := [[w43,w4,w2,w77,w42,w109],[w215,w43,w4,w2,w42,w109],[w16,w3,w4,w181,w25,w42,w109],[w16,w4,w181,w25,w42,w109],[w304,w16,w3,w4,w25,w42,w109],[w304,w16,w4,w25,w42,w109],[w16,w3,w82,w4,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_122 : LevelN true stop_T 7 stop_d_7_122 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 326 [13550578174780432211,3471802416375598861,3834029290072396629,2184781549425341779,3976204458616299750,15196148941921858270,16365608150922943439,13920210717353501529,2441863662831955078,16226822676872581150,4521248899492602192,4991202593359015019,2175965256867787600,2171266215537545698,16293520082462638821,16379841583725301841,1446055823354379811,7722596300159365953,1175771675598316629,1370504844680487710,16221433922636157265,2165967736916811315,9084623577467986403,2441884359438048789,5063229357115565086,4892754393081787214,12464631429775176542,4485835244079596716,189691]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_123 : List (List Nat) := [[w16,w3,w4,w181,w25,w42],[w16,w3,w152,w4,w25,w42],[w16,w152,w4,w25,w42],[w303,w4,w402,w2,w25,w42],[w3,w4,w181,w2,w77,w42],[w4,w181,w2,w360,w25,w42,w109],[w361,w4,w181,w2,w25,w42,w109],[w304,w4,w2,w363,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_123 : LevelN true stop_T 7 stop_d_7_123 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 329 [1288625651667440616,1014454787978290030,2441828553864728083,16455649331328966211,2167633428045053461,2180273412979826148,2202276263314199803,1521841871882817195,7306261639660049664,12348876836527414955,3710591289426358443,16077458205754760091,12818592213895854307,2656905736530627641,6712982476175068670,12890940310149186366,13174373427185047001,16560532721342080473,12793107352297299232,14423882137148317458,14423763942952395454,11945167672714639502,11912783706821698109,7061299377869679771,6655373237830110593,13305137820533400538,14423670123772027893,10097597361859577998,2183433641193165272,14491617967304560108,16695337890523494815,14581631560240961984,15625485035994722849,106915327]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_124 : List (List Nat) := [[w304,w3,w4,w181,w2,w25,w42],[w304,w4,w181,w2,w25,w42],[w3,w4,w181,w2,w358,w25,w42],[w3,w4,w181,w358,w25,w42],[w403,w3,w4,w181,w25,w42],[w3,w4,w181,w2,w25,w81],[w205,w3,w4,w181,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_124 : LevelN true stop_T 7 stop_d_7_124 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 307 [12140433013592940970,11666487879299883550,16259619501569597982,11815116929247153827,16221589692710382203,6637927331246700465,16887559749127249450,1133202713013263888,11816618387516150013,1092999751805295887,11723383002398521277,15056744520668537374,8875262589319904527,2443798887406543915,16127655155005545502,18032361206245815188,2167887691764785104,17316143883807772180,3052348340294193104,9289339067124804126,16221440197789999422,2207116846877011619,6677182564813152737,16101200795925352682,18222654039315578323,1264128182402363250,5617345400049820043,16332968422775147865,1432741312089467570,14601200554119733790,15267005987083587237,12595974281036185086,15125988166434599230,11944367462371905012,191068]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_125 : List (List Nat) := [[w3,w82,w4,w181,w2,w360,w25,w42],[w3,w4,w263,w181,w2,w42],[w404,w3,w4,w181,w2,w42],[w3,w4,w405,w181,w2,w25,w42],[w46,w3,w4,w181,w2,w25,w42],[w4,w181,w2,w358,w25,w42],[w4,w181,w358,w25,w42],[w4,w181,w2,w25,w81],[w82,w4,w181,w2,w360,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_125 : LevelN true stop_T 7 stop_d_7_125 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 342 [15059687323821325583,13030766258840008632,3110636440606089037,4551779685242432051,3112879266537320934,12926443121787854723,3326768839741786788,17882440579584947775,16555489577616686947,4481334251666280097,2183202569602642154,14178656202975470411,3030399958080611508,16306492475020283434,16734860246695154353,12838542745687313313,16297135227384673474,1670698919957922993,6650587568149332258,14177868386887417102,5497503722327552548,2206781277717014604,1127022575758725601,1133202706830042109,3052348327950536957,12267281924512868894,16077307418057435740,13973185278331058068,11946538954102268581,16101197566987198734,6637926723668015252,7057679506205187626,4598445836055941100,4465951670464925946,17912187302720184317,1616691101454180193,5600773508044888639,14757209790088154653,11970466599751601485,15142186462375835082,102724339]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_126 : List (List Nat) := [[w361,w82,w4,w181,w2,w25,w42],[w304,w14,w82,w4,w2,w25,w42],[w304,w12,w82,w4,w2,w25,w42],[w362,w304,w82,w4,w2,w25,w42],[w304,w82,w4,w2,w363,w25,w42],[w406,w304,w82,w4,w2,w25,w42],[w304,w82,w4,w407,w2,w25,w42],[w357,w3,w82,w4,w2,w25,w42],[w359,w3,w82,w4,w2,w25,w42],[w357,w3,w82,w4,w358,w25,w42],[w359,w3,w82,w4,w358,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_126 : LevelN true stop_T 7 stop_d_7_126 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 498 [12267609469837028623,7058497215086282225,17027332983430170058,1127022573944634639,15337453693414008029,15335271711834488244,1005671388844184020,15544978387865574740,2151351720103489969,12257986373766730202,1233174554683617745,4405151167719021853,8006588127158041373,12813217792231856051,2124320361589618621,12257969549569282513,8871560730575184445,8871307253413518621,16103496892597345565,6674846818617121684,12804252382915713628,8867057466772412337,17848731919038750237,5616507420239609697,13123433015963122633,7059316347644924151,17431096024997803551,5709757550745209552,16419927957580898812,6655378756745263897,15826762722782094298,11298629992163515867,14391169960531267451,16273671155277609417,16274352809536772016,2134954539891129106,2106877848921640540,4745346891954380047,1233157548822633742,13428710048843866580,13668673185736341690,8871279668011841469,13669391464838929949,15281911608931689149,13455168389682892449,12876304470815455416,1089268375549500861,15928982419707600269,12519359828982821329,12813209457455471901,6674846818617263357,16077235995400686172,15839438880635999124,2170120332489110063,11663687188320427387,15118950849419792858,15056936510909340833,15978122567753195293,15122259744696368561,15056045776647822721,225053]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_127 : List (List Nat) := [[w265,w3,w152,w4,w2,w25],[w152,w4,w2,w408,w25,w42],[w409,w152,w4,w2,w25,w42],[w265,w152,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_127 : LevelN true stop_T 7 stop_d_7_127 := levelStep_fast (nl := 831) (nx := stop_x_6) (decHints stop_P 175 [3108062686201220747,11181134138003676942,2462109047041236555,5617187967051411940,3106996325487535207,16437623167636333598,12766313272707010481,4749534900207161570,12910448983627017022,10037040002913741618,9333398702082539444,9371854670899207950,10036470417235870595,16441250544366619316,17358274971179690880,5310975211723613317,17488249944925733118,3119670296483863357,5414648426437861188,484]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15)))) ++ ((((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19)) ++ ((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ stop_d_7_23))) ++ (((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ stop_d_7_27)) ++ ((stop_d_7_28 ++ stop_d_7_29) ++ (stop_d_7_30 ++ stop_d_7_31))))) ++ (((((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ stop_d_7_35)) ++ ((stop_d_7_36 ++ stop_d_7_37) ++ (stop_d_7_38 ++ stop_d_7_39))) ++ (((stop_d_7_40 ++ stop_d_7_41) ++ (stop_d_7_42 ++ stop_d_7_43)) ++ ((stop_d_7_44 ++ stop_d_7_45) ++ (stop_d_7_46 ++ stop_d_7_47)))) ++ ((((stop_d_7_48 ++ stop_d_7_49) ++ (stop_d_7_50 ++ stop_d_7_51)) ++ ((stop_d_7_52 ++ stop_d_7_53) ++ (stop_d_7_54 ++ stop_d_7_55))) ++ (((stop_d_7_56 ++ stop_d_7_57) ++ (stop_d_7_58 ++ stop_d_7_59)) ++ ((stop_d_7_60 ++ stop_d_7_61) ++ (stop_d_7_62 ++ stop_d_7_63)))))) ++ ((((((stop_d_7_64 ++ stop_d_7_65) ++ (stop_d_7_66 ++ stop_d_7_67)) ++ ((stop_d_7_68 ++ stop_d_7_69) ++ (stop_d_7_70 ++ stop_d_7_71))) ++ (((stop_d_7_72 ++ stop_d_7_73) ++ (stop_d_7_74 ++ stop_d_7_75)) ++ ((stop_d_7_76 ++ stop_d_7_77) ++ (stop_d_7_78 ++ stop_d_7_79)))) ++ ((((stop_d_7_80 ++ stop_d_7_81) ++ (stop_d_7_82 ++ stop_d_7_83)) ++ ((stop_d_7_84 ++ stop_d_7_85) ++ (stop_d_7_86 ++ stop_d_7_87))) ++ (((stop_d_7_88 ++ stop_d_7_89) ++ (stop_d_7_90 ++ stop_d_7_91)) ++ ((stop_d_7_92 ++ stop_d_7_93) ++ (stop_d_7_94 ++ stop_d_7_95))))) ++ (((((stop_d_7_96 ++ stop_d_7_97) ++ (stop_d_7_98 ++ stop_d_7_99)) ++ ((stop_d_7_100 ++ stop_d_7_101) ++ (stop_d_7_102 ++ stop_d_7_103))) ++ (((stop_d_7_104 ++ stop_d_7_105) ++ (stop_d_7_106 ++ stop_d_7_107)) ++ ((stop_d_7_108 ++ stop_d_7_109) ++ (stop_d_7_110 ++ stop_d_7_111)))) ++ ((((stop_d_7_112 ++ stop_d_7_113) ++ (stop_d_7_114 ++ stop_d_7_115)) ++ ((stop_d_7_116 ++ stop_d_7_117) ++ (stop_d_7_118 ++ stop_d_7_119))) ++ (((stop_d_7_120 ++ stop_d_7_121) ++ (stop_d_7_122 ++ stop_d_7_123)) ++ ((stop_d_7_124 ++ stop_d_7_125) ++ (stop_d_7_126 ++ stop_d_7_127)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 stop_l_7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 stop_l_7_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_24 stop_l_7_25) (LevelN_append stop_l_7_26 stop_l_7_27)) (LevelN_append (LevelN_append stop_l_7_28 stop_l_7_29) (LevelN_append stop_l_7_30 stop_l_7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 stop_l_7_35)) (LevelN_append (LevelN_append stop_l_7_36 stop_l_7_37) (LevelN_append stop_l_7_38 stop_l_7_39))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_40 stop_l_7_41) (LevelN_append stop_l_7_42 stop_l_7_43)) (LevelN_append (LevelN_append stop_l_7_44 stop_l_7_45) (LevelN_append stop_l_7_46 stop_l_7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_48 stop_l_7_49) (LevelN_append stop_l_7_50 stop_l_7_51)) (LevelN_append (LevelN_append stop_l_7_52 stop_l_7_53) (LevelN_append stop_l_7_54 stop_l_7_55))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_56 stop_l_7_57) (LevelN_append stop_l_7_58 stop_l_7_59)) (LevelN_append (LevelN_append stop_l_7_60 stop_l_7_61) (LevelN_append stop_l_7_62 stop_l_7_63)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_64 stop_l_7_65) (LevelN_append stop_l_7_66 stop_l_7_67)) (LevelN_append (LevelN_append stop_l_7_68 stop_l_7_69) (LevelN_append stop_l_7_70 stop_l_7_71))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_72 stop_l_7_73) (LevelN_append stop_l_7_74 stop_l_7_75)) (LevelN_append (LevelN_append stop_l_7_76 stop_l_7_77) (LevelN_append stop_l_7_78 stop_l_7_79)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_80 stop_l_7_81) (LevelN_append stop_l_7_82 stop_l_7_83)) (LevelN_append (LevelN_append stop_l_7_84 stop_l_7_85) (LevelN_append stop_l_7_86 stop_l_7_87))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_88 stop_l_7_89) (LevelN_append stop_l_7_90 stop_l_7_91)) (LevelN_append (LevelN_append stop_l_7_92 stop_l_7_93) (LevelN_append stop_l_7_94 stop_l_7_95))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_96 stop_l_7_97) (LevelN_append stop_l_7_98 stop_l_7_99)) (LevelN_append (LevelN_append stop_l_7_100 stop_l_7_101) (LevelN_append stop_l_7_102 stop_l_7_103))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_104 stop_l_7_105) (LevelN_append stop_l_7_106 stop_l_7_107)) (LevelN_append (LevelN_append stop_l_7_108 stop_l_7_109) (LevelN_append stop_l_7_110 stop_l_7_111)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_112 stop_l_7_113) (LevelN_append stop_l_7_114 stop_l_7_115)) (LevelN_append (LevelN_append stop_l_7_116 stop_l_7_117) (LevelN_append stop_l_7_118 stop_l_7_119))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_120 stop_l_7_121) (LevelN_append stop_l_7_122 stop_l_7_123)) (LevelN_append (LevelN_append stop_l_7_124 stop_l_7_125) (LevelN_append stop_l_7_126 stop_l_7_127)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 973 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w13,w0,w4,w2,w25,w42,w109],[w13,w3,w4,w2,w25,w42,w109],[w13,w4,w2,w25,w42,w109],[w20,w0,w3,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 302 [5625013428408865169,2169361846838976475,1301003933336019955,16269804638404743694,16365608127522005342,10439658542118003490,7826052992826208505,14488354662745968889,907942877702249619,17418112577532119308,10498147858452156902,4543729665408144142,17703939238545137303,2387243366991643095,2045538414876017937,3678916660532632354,1956012648522023670,7582121760358727279,10876354862953789737,3544810033348276657,5989524935688659233,3892606355031941942,2590506032609562147,6836905262274651431,5625136203669017569,1146480655921737235,16366893715180101168,505537360]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w20,w3,w4,w2,w25,w42,w109],[w0,w3,w4,w2,w187,w25,w42,w109],[w0,w3,w4,w187,w25,w42,w109],[w3,w4,w187,w25,w42,w109],[w367,w0,w3,w4,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 354 [12760599770355928849,1220876185403857851,15858230991422037201,13911832185125215681,3139775408029438144,16214530243592534329,1323516497845261040,3595313008419411214,13335688590987768366,2025418830101279005,1255364177306588303,1263529149396515059,1544198011966036213,16293515361995842334,17724216728666447441,2168136389370573025,1016282110328446451,5900200349743058450,17154228474829414015,3328693517183819285,7052375204352560690,9160145245380246527,11357957960670243760,14680532396403006965,1302124214971251638,13057358023692967761,4512434413253126635,13480556893483015989,1289469999206765033,2211808287875866513,3175813352948621105,789556281686759089,3594251704206549393,530094343729710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w3,w4,w2,w364,w42,w109],[w365,w0,w3,w4,w2,w42,w109],[w0,w3,w4,w2,w25,w42,w366],[w274,w0,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 251 [7778031780780833041,17515039820875522527,1567570897719582992,16253874080868765521,2175767892614774418,2176702215540855266,16365537791776592354,1742771086829871910,8434663628639539022,1878579465275535839,16253959576442839281,16509670535762919058,9867690378047594017,2057918398311832463,1779356274555024158,71656141593317803,2184775913565150945,5845146626571838179,2184775031744008385,16269808980767925075,17893046639996672244,11607396217043132682,16802394825102069274,3684757163699584537]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w274,w3,w4,w2,w25,w42],[w0,w3,w4,w1,w2,w25,w42,w109],[w0,w3,w1,w2,w25,w42,w109],[w0,w4,w1,w2,w25,w42,w109],[w0,w3,w4,w2,w15,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 398 [6714481522252582058,17949093630847901098,2209104538593366473,1189477083417147689,1302079156589711583,2890732790811139746,12745498730533601514,2261334619896421879,2247611839143157633,10327057476554461722,10633484547911684509,1806041948563346067,1549765058440721841,14199309825322652435,2860598729315300785,3687973450164896223,18140387041234990386,16796103689806907421,10491435400370821392,1013566188528670751,17939574006004846569,17447401788121669427,14695498300487904167,382906170389771781,17533599624748475190,16075913273872295722,2166638102009746065,3594418904590917403,1521673575739562527,1946397372591895838,2171739832854995742,16365608127522006277,15823711896639431458,10864592216191845049,10348023923804413724,17946362476711036597,2058641913864425313,1563061725412396537,3916755747002546972,10231339771140119651,1013405711757]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w190,w0,w3,w4,w2,w25,w42,w109],[w0,w3,w4,w2,w25,w42,w291],[w118,w0,w3,w4,w2,w25,w42],[w0,w3,w4,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 334 [6565142292199635324,11053658735883197531,18199822999020467543,10441272010461519263,4385622288868700943,11036506245309565849,8578955527282979039,3357280358880043673,2203229845657851029,6671925477606271300,13369950040404916889,7968444423138290584,16544384351481385183,16509758518070404381,2159767934428673633,4467857863038556537,500155746733809670,2205198052616343705,10793259534754858228,11149095840598694569,6221247917670131977,8603484362442303319,7789308781033885814,14321934702313451884,17514761395128720150,1217116951297158115,6598307476932336373,2023399483522438585,2184775913565147425,5777599978942083555,228475481680]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w3,w4,w17,w25,w42,w109],[w16,w0,w3,w4,w25,w42,w109],[w46,w0,w3,w4,w2,w25,w42,w109],[w0,w3,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 367 [1244947200316636945,12796413956196921551,3175813353062740254,17658967507154638513,3595476559847295005,16233489908655841822,2157820371046293798,16366893715153871545,2157585896917033808,16293514691225722057,5628127008443608657,7716002279281781739,4702916993692209857,16237761377813263633,16226768723520921138,1022930857135169826,13991624197888155189,6583016638700594114,2454781647660407577,6157014866508788918,2372185806251711271,16082620413114477676,2577116780864720752,2716376321312745650,12837244817995684622,8408750980243506356,6823891560200074583,17532144898044531445,1084896752218559760,12346287895109374193,6725295022079825363,4247128854601921885,3337703054032035597,3834062351927301424,5901754441600946997,3337417351747397150,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w215,w0,w3,w4,w2,w42,w109],[w13,w3,w4,w1,w2,w25,w42,w109],[w13,w3,w1,w2,w25,w42,w109],[w13,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 414 [15261923508461911251,2590472683191860796,18011371776958673471,7869710131322073571,3513665380820007603,13834264425574815187,16365608150185672670,13334619620493026137,6455944780287547537,1842429171432264719,7582121760343855775,14095995896819546409,14923815751154774193,14472554625944768722,13091854241634405655,4048562006183489985,8799461658308375323,11664043448746320306,644896762036034392,10740972746091718971,1084971820741758766,11362838226250842356,11339798414233246478,8006998261914566414,3106475471963889309,13028802857500988088,13100845061063440322,14960003771170419922,12809840177774246342,15048129192577577413,17356837611218984927,14472248751748414775,3931890659616331991,2241430466015421331,121695325463990424,1787677311602726863,4258067544491629339,1957006528648778163,6543621342790576113,7413406138910052635,7079431775050724891,1021386787495457206,16069318575905829403,3891165006838783409,2537221281680595811,5941289504273216270,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w13,w1,w2,w25,w42,w109],[w20,w3,w4,w1,w2,w25,w42,w109],[w20,w4,w1,w2,w25,w42,w109],[w3,w4,w1,w2,w15,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 354 [13338414949185822491,15490620172694797203,1957972862176302207,14768342988687883038,9159033143121010459,1993679296620387574,1953209793608348447,2007228686802820059,7490528231185652699,13474030368166772063,17555277410255855419,16105181305003405159,1302405707273936321,11464209810041671186,3337697418186075010,1238804012134371408,3906357567224157458,361100492605106990,16073116255642661605,1954017781915262492,1300998293526812447,3022220043890856462,4472868136128737505,9419329288610668051,368783686652617515,2513886354037682661,1989950149436330211,13670842830582328283,13236846432066056418,16336720661100804018,14928052349620304272,13381832624232403647,15122905089673378265,14680523929639371446,13482576285708763830,13082846053339507643,14318828546045162174,16096413409695941298,7906237556955236305,13380287962984986163,61925811]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w4,w1,w2,w15,w25,w42,w109],[w11,w3,w4,w1,w2,w25,w42,w109],[w11,w4,w1,w2,w25,w42,w109],[w195,w3,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 486 [15817131937310169883,1953175417812529627,13672279454994522075,13672279472055630259,3128995531145985457,13170440327745682872,15824360579638931890,7740522118946462507,3160360816874347307,13320396168856591323,10212153891084509065,15808395121175993307,990143974341785631,12746235536681579819,15122976752439791097,6489117325759460281,10993728391737302941,10850177251169308942,10965869309671872658,10995704651937712536,10212361346776406168,17129379403354637583,1061489882936768960,16936646151731178539,3207344372723924664,4937279027864431404,13231573014652227000,15842398508362203539,15822979010454732216,9625749352990910760,13668908716962995976,1962403796761697153,15788454652789070811,7844013652436327387,15842411960195603308,15842374370723392363,10212153556795768248,16410473963357845723,13750016389555097074,12745078347444900323,2490788087951075731,2263515175470013881,2157392725787880346,13365443140666976765,11061390275591540628,6592030765497899415,14393469051658691039,3286545475619750391,1005164163533331244,14389862197041524107,14390071518081958851,5515655531377597940,1117159750715372285,732]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w195,w4,w1,w2,w25,w42,w109],[w190,w3,w4,w1,w2,w25,w42,w109],[w190,w4,w1,w2,w25,w42,w109],[w290,w3,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 477 [13334631975413824793,5433904644178687921,7502982632382085135,3274288519517035039,16275736511290884341,15542571154625662611,13903219113870904105,14393442525964824802,13174354791687583679,2891097086121312500,16081577863215641308,13238252707938793185,8609542329924121780,12838653319633485071,9292253635051225332,1957678126145998631,14475095948746285535,14106034679196695571,17522213311301403325,10400229472038204400,13270842435798609810,2891097186101410226,16111924721740361001,14535852178949507553,9417804011313833927,3129253033516411692,13673988134622162285,13699374758608358850,11178667978147965835,16076586179015217051,13984266314927226081,13676323606707776301,7111668538067878322,2277472031764647755,197049534513815400,2879840077827888983,2644349116617718226,14482498361115271755,5435083811383259839,14015751601689909263,18311058646899625773,13021234919793064119,1091193648235487881,13218867240839613996,1083420932890394868,11365209215667739028,16801532926173287320,8748534177575033170,16094468207579337433,12988647271794868721,11945178667830756789,12361126964988980091,536105105501506208,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w290,w4,w1,w2,w25,w42,w109],[w3,w4,w1,w2,w25,w42,w291],[w118,w3,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 377 [5976803441661501465,3488349075834669326,1009598141651576377,5700976607830995423,8094752285606146527,2196437225762532725,8606130341751229958,13890243990294395693,6128571673766528512,8098967878266980192,3110741482447411029,8617245991386033033,9587763323758062457,13137255606409228767,12777511862226295641,12982517979154423282,9731709434088620258,7453702970252418091,12877915018723766970,12618506587547547832,7531886306855571653,13215661560026597240,1033388590678485865,14924349725684396033,14028934983764199962,7430798707565494272,2158016059114784307,1034598518717737455,3132021956303094456,690193518547873801,17500989195118648824,14750918944276299840,10028262564697974213,14028924781846375307,1010899823188639936,4463560679579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w118,w3,w4,w1,w2,w25,w42],[w118,w4,w1,w2,w25,w42,w109],[w118,w4,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 362 [16074103545628986923,14031528425372123138,194411433381905072,11027506458750823214,10570714216361816991,57311754502451896,12876593064034835961,207025957221961362,16069013936367790082,4806469861176226562,14752282407322783275,12876558818561146037,10028156871997664762,137373793192192907,16072785617895828939,16163635756891375106,3314000476650926272,3472387952274956400,3242635441354506342,25792202802725599,7281763833028870879,360376286919984485,1010543006824349936,3111274516151719627,55185934941074688,4680647583000297568,17295511927655891077,1103505079862149165,937556867842051924,3098690609127370224,9223704055020236556,149427122794992351,500919085860852447,16096197073805706927,17911147704011847442,17306683753961136429,195954468697653549,17361708602011554527,3310940334306820653,16105672766647184162,3574306911748898]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w4,w1,w2,w17,w25,w42,w109],[w3,w4,w1,w17,w25,w42,w109],[w3,w1,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 468 [2098098540759069019,2007438971609422609,3117104408308882395,3310623677354679067,6161097061667386962,8212337790681276168,4289803955226080689,1275115847959657243,13974981295918686943,12733583531649278687,13170426072831998907,13527577136196929217,2011952304712608811,13957436683142491115,1966141053525734082,986888334777323588,2512869992239947861,3310175532132473642,16082955719637317042,12812471674395147298,16225657957083352304,2512862486061643696,2657650976212530798,17654354759620091678,16069128102250643229,8210257626935637522,3476515301014574879,2238886252065527087,16074242008397569826,3665861863005966898,13524510619766808403,4568113332120239024,7593046307975195454,3312037104614321654,12966648596993852051,14064161863708470027,3891218881702655301,16078680998529916771,3311642448651923522,4818679187914317860,3423389326046606643,9736531095706213881,10786603928533304591,4289033298473878799,2447057821002906459,16107224708291622328,17900807930755545346,1976073573261965392,4281948371918702367,11350833437377643231,9524535004176532191,17620970020071667384,1103652080591232961,6558358178272583557,8212402936779605263,17893071486399614811,4319222194833939313,16105423188585201423,5833767969715764290,12974660454857005838,2257132579217691381,17563267648751645618,2288384818680904530,8700]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w3,w1,w17,w25,w42,w109],[w18,w3,w4,w1,w2,w25,w42,w109],[w18,w3,w1,w2,w25,w42,w109],[w16,w3,w4,w1,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 446 [17594986302414454191,1526145294879707871,3387815499477963487,12546450090411040245,16932443192390971871,3310711837151853599,1111321679605456800,5971582850772717813,17667433518990296052,2243345356637037869,3312038341566082546,16123437254945464229,17311646740606045266,18398013603173437187,3311569620215930704,3313557858362253078,2234893994871295798,5976345991700239090,16069957477666677471,16222524546093667682,1949515175469101745,1374466925183834911,16220582333212070418,5773141803946598834,8212337076206656272,5828028320647819569,16951186392337857388,3182957273508066283,3833182669877825643,8515736366314797201,17658433295798181659,17361922965383602000,4680673909700628243,1949638316208247025,6363595199049244214,7786309001757454464,11343268797246483958,13318883466050036447,5720380030167736070,3892605805283128160,17533365668268936739,8212326063005964077,3312150184971471627,13524510619853840230,2453163507524351680,16075351503169455903,8871511491758200193,16329343502439047905,16071096256050535809,1005167825086626322,15137334004842099085,652442574490915097,5473623067661071071,15451497053785374387,16078627386284256761,8277341996113380978,5292538065467924231,8277443701734858756,653640115107130]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w3,w302,w4,w1,w2,w25,w42,w109],[w3,w302,w1,w2,w25,w42,w109],[w297,w3,w4,w1,w2,w25,w42,w109],[w297,w3,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 508 [14352393240069714145,15788263602229068513,3325942580161747931,4600196056972853733,8212333605116817687,5846131856653742865,1293146593986855249,2385798537833192861,14970744775606409247,2249221267479814863,5781738859855594440,3617271989322602672,2276512503545537845,15549196416193080824,13902861097528341353,216980945395255234,589398978391118559,1261816384470352369,1117159992521258255,13904898106689785631,18202878253257199441,3950545476010245277,15863964306574333967,4048156059148009714,17854014262501791925,3702052385675223681,540699493853769954,2428198733789397586,4385430456070049321,2747673569602059307,2172157956228784931,7053113182610204609,3312251657955190323,2450853138319000257,2891066092417096987,1953203732094263585,5435125798263528236,3297694588865572205,13007204191766895836,2842631334571772792,14021897114790041541,1092067710983743437,1148684144403871685,8939506656953300159,14042858018785464098,12751015146314780087,17811018372415087228,2004433830118874880,3313258563729357851,13174955320120527704,14829244362235443137,10028804674346152663,8944849091214121755,3174795511003313947,1102105571948213426,149648634488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w3,w82,w4,w1,w2,w25,w42,w109],[w3,w82,w4,w1,w2,w25,w42],[w85,w3,w4,w1,w2,w25,w42],[w85,w3,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 355 [8659843276713668833,15788228422688625377,4490176918836157403,2272116526208323664,8212333265814401299,3310728196463341873,3311872917499892136,3405250531832303891,11945168389433205490,10055175375496643295,54259851065991339,9430347619806564522,17933662530595593788,17127666239715209532,1084828622229975473,18311217032851222804,3312154392363519744,17416575508454564131,17883217158845963042,16080724542979687338,12837706559034929298,2441828553867339960,10583316323891879443,17391476999477341682,12804276563037446554,17429312024401305137,16135304632768365101,1300998293526811250,15344253552885346830,4512852724556968987,13083765239808013148,4229596429750577850,1099143506635645470,4679637133867355924,1445428160451515407,2161376944340418803,3716065622695731053,3314300583574839775,16109971797181652857,15646032498175195538,3741415062317379058,16299849566958199263,48]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w375,w3,w4,w1,w2,w25,w42,w109],[w3,w4,w1,w2,w38,w25,w42,w109],[w212,w3,w4,w1,w2,w25,w42,w109],[w3,w4,w202,w1,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 481 [4679492440952819861,887431271097092762,5828029721647403088,3702488518482416049,13050112650272776822,5859593603843829233,14653774634484974607,10049987879485725788,4182731695056792459,12804211691868214050,16338417518716355042,8875358102255447536,3133145431516347179,12734016972659579662,1989917701952107185,13195409158173617182,17992644400852482994,13660226477305350445,6857623138100822706,17339666891844169210,12872096684249389613,3114836601230338946,2567860486770454771,5345192400966971947,1052500474895225525,10957681972974688315,7820528895786948635,6127185618695236395,13270734269358545792,9779702413567470477,6595569463758141563,13390241523167101368,13525075530268721633,6498129317449401019,16139925154208116616,17908742999684712354,3313462448624736813,17562454404891523258,6481162519162112557,11185581509027421979,13670917647074780731,13262867110859092402,3125514504669724919,2262743450219380966,13139806269037547370,4984910030132424177,3311895246562274806,3311931530329594664,18189837881735313144,7845006603558754605,4268047006644471515,2159715912174182902,13088269261944597440,18027344858926030322,17514264871602008799,12948657279966830464,17774119132234198514,8876016588653721120,459374175061915808]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w148,w3,w4,w1,w2,w42,w109],[w3,w4,w125,w1,w2,w25,w42,w109],[w3,w4,w125,w1,w2,w25,w109],[w3,w4,w125,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 474 [17577823893879466803,11673065918619923440,2536172224786411791,10028949794374873931,14923606391207239155,3160275362155867708,9291684577117436699,8428406778301762507,2590061348499696587,7218696476096672975,8277487896898130655,12914088747166338868,14675311400972416252,7651044953634815672,17874676067794414379,15481140535716719405,14252682120005743286,5749739889481806517,13021235131331587575,13262902766294908093,15647125644351645636,1308789355546657011,13262850058717176338,2501783941929825460,9364059755383340047,1162737038910761773,8970211447656943484,11357345083437822687,1982137749913794575,17438204397199932431,17766064706711334144,3144065052885185408,16099239454023438379,9292246213477924514,1135173376117575499,16946468994976321324,15761106498525257517,13551089084440042370,1093672064943656745,4115711301764838108,3128908765255032603,12736988074114268879,18166943344493314295,12879653760810061519,3115254245689194929,3254742911949452623,3313245108386344315,17418814069581291282,13328998996566285185,8443676742979366385,13381728172259860251,13271538245855576305,6426059230602629855,15856823482484711213,3585673700446158264,15192927617544729403,17935917511450583282,18420531284509686317,16112613871699812180,6121160120966642098,17708962203055669983,13241391241660951597,11208817959800847034,12950596469128924600,3311977373643961273,12817097333732990908,5710119292607667708,3311529690461536501,13344974298303839312,12345758457521303782,14759672300805657311,282237929129233619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w44,w3,w4,w1,w2,w25,w109],[w311,w3,w4,w1,w2,w25,w42,w109],[w3,w4,w100,w1,w2,w25,w42,w109],[w3,w4,w100,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 518 [2504273737433426722,14682542989640870927,5414101874176416547,12873524633219576355,12806036314711088369,13262989968631631282,8266125649529450980,17416021050925984526,3313016409698979699,16108640152767881092,2645881445809858162,3111010070706662770,12881060893907981023,5420977098425314809,3527082492048657261,13253018332891897645,13022242072450248056,5437865222498388404,2873823345018546191,17362268714849975746,14042154311901733555,14041945140666641163,3134753946697671359,12836335036504060600,12877973739462113202,8978940755944071040,9418912277368779388,3119669827776490347,3108543408805252939,13452483942933053682,13382923659870124722,12684767415159280899,12805230525267840770,204758571523620285,16159185372724931342,5551039415583703056,3255550931690073584,888620963950817504,17362224982595734960,17339666830979834374,14252966802595093037,5502323365698002853,1099147874870774829,8575009480419577684,3255524050523255008,12742968062342283504,3106932540122537457,1157496536852258603,12879653760810057952,7934770453815275521,1144441156868451627,292523904714596097,17415449574581067547,17344820092774363949,10439062973140493869,1961368146796404495,54293950351929776,15194864067974037723,13510666746889162758,9163604981228121586,18209685770358415115,18352977311325535021,3128926417356540973,17018527731477851468,15816865964077801259,13597159120096136632,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w3,w4,w100,w2,w25,w42],[w141,w3,w4,w1,w2,w25,w42],[w313,w3,w4,w1,w2,w25,w42,w109],[w46,w3,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 438 [9952385435647684080,3362766014718521823,13257420685902216063,16275811468415201770,2512738802643635371,12138009926828240377,15198039254732423198,17637445788867353253,3122435613906349357,4681405320515466255,17389540920020517109,9645402589351907136,17687172033438551909,3338696862347670987,7357522638214967736,16658106275730242347,1969989700436546225,6652625564538319583,2159011421282591455,15516920889091159330,13415651725049771138,12889056902492677163,18208862100797649591,17497064466114617885,10028804675478453293,15814256559747967883,4032681015196534,15195004408570835423,6935278651736817675,3310937563721632287,1946317038479671501,8626082560271417573,17871041848419222199,9515857530302027053,6655417948196485163,5488564735831102138,8088734497310255948,11957828583186697735,17391676878575315931,15797524747536505680,3187470173710527548,15798362775562104027,13092627145103548918,13623141324219624881,2581605699772445169,2512777176966820818,15806316333566899635,14992251929155615707,13170440320044611266,15482732164757270781,15914555859520925942,13311183505155898588,8251303378958203069,1041047228195767]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w410,w3,w4,w1,w2,w25,w42,w109],[w3,w4,w1,w2,w77,w42,w109],[w215,w3,w4,w1,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 398 [138646083762585744,3119781488050048704,7148995250730240948,996103852015022592,13668900845314749710,9236170150170878397,5833762797720518901,13526214100061631200,13469118371646277323,484340084929640125,397735188963724458,4030879299301073015,13785506308477875871,11235669594731257337,7647001812279914319,13042474665118978774,647395603398004313,4818783628953122863,8277427423769013747,17699698878877529328,9430347229571143329,13785325924844310364,11174271401917086142,2277432664101353195,18243512680577890746,8843585064914456822,16071862415164364653,882974960293106130,8587627722642411532,2244527778903183405,4680787094165430778,17525304085202866037,7845006450103366640,17357681246511903247,17753808083498507821,12794510155257094128,16409163832525834995,2195521864951894257,17559537030185154575,3311345152562401059,17559942725093220324,6017080919925700397,4556494088061269007,3312415028918088629,15481140722184989612,6185081466390229942,10445483660919502092,129016611748727]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w4,w1,w2,w17,w25,w42,w109],[w4,w1,w17,w25,w42,w109],[w18,w4,w1,w2,w25,w42,w109],[w16,w4,w1,w25,w42,w109],[w302,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 416 [1948681024050368027,1385720771126605599,17501796366595068338,1948684366441168429,7040025301842856718,13065417624444345115,1953267143342612737,7349907921044615650,16347928047446811107,12689766890556034596,4680677136105922305,7939272417265006080,14985429458800063315,17443306771768799416,16104359830938054945,2164997966103927010,16099210741238607350,13754801552792354018,6921801684190682880,17447774946501457459,16092855902197727021,3311890711790880242,16223416659857331055,1797744508628234674,1300997194015183630,1963025939840242958,3594353599413359377,3595285504497688118,5828540701609157150,10317174034078245347,513166314848001547,16118929210625847797,1247798440597067697,15469633767713464165,53184335796186617,3702221874367689439,16083831956586049762,17366969977039646723,12817561465094529395,17518473750639636977,17371806621244723617,7142176131899842954,3595285504605495779,3615882410947883550,2071551948046]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w297,w4,w1,w2,w25,w42,w109],[w82,w4,w1,w2,w25,w42,w109],[w82,w4,w1,w2,w25,w42],[w85,w4,w1,w2,w25,w42],[w375,w4,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 340 [2427688804981780962,16299410111240215310,1275611965090303505,2383003518640464162,1973106288415007249,6132620533527104307,3686008767643858551,2674618338220650978,15789078368281817825,1015314442324542431,2441444619130703379,1016070864230482911,1237048979719643871,16078382159535750677,2441798605621569027,5900598295186965790,16081815381105640415,12461477630396200963,12545026210489299169,17446445794783781298,2175768714310496317,2090760668796084530,17518470103806443774,2174961401924411453,5773143177344983523,3895138750124937230,6133363183960778014,1031779709810463003,1248923653296435505,2429530040957002165,8225652328503465842,3834062127194399205,152149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w4,w1,w2,w38,w25,w42,w109],[w212,w4,w1,w2,w25,w42,w109],[w4,w202,w1,w2,w42,w109],[w148,w4,w1,w2,w42,w109],[w4,w125,w1,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 491 [1948793859663728155,13380671379122282254,3106224935670613985,11181060852866034459,12687730849112337179,12804491173979861426,13302368552097645233,11176669531199996337,1094860363610060315,1242421884706579135,16263267977564107307,17661740405652446976,11959784777578457920,13381235815785118523,13263592151818294195,6981063323966079201,2428158943516891960,16262644606921978296,13266352028433390464,1982060711078730625,13276961345140537371,13295102979043197361,10210144258505579393,17357922306776308507,17050043923855790397,1973634227437154790,1975376951630291679,16158341973267145142,7041056337495651254,7646940315741469499,8159944051589897998,13336248666478351327,12732025750104039169,3487475399761444273,1962922520953699102,14695513088148523827,14767935516540009651,12623011084881490355,2002751407128261811,13022175713904037662,16230406499570778356,8430478877921857307,2007422201645177803,12804055588540238795,2720701008251564321,2644348671262646043,1957956575402521163,17127666231138199330,1096643325736366513,1991143548466967743,1953170073844727054,13192133178463886332,1955046089086267620,17496961448577601314,1953343075215934013,1958417242477251403,2886609292136012763,5458629658893414971,15528680583916425019,212146377723682]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w4,w125,w1,w2,w25,w109],[w44,w4,w1,w2,w25,w109],[w311,w4,w1,w2,w25,w42,w109],[w4,w100,w1,w2,w25,w42,w109],[w4,w100,w1,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 456 [12816992870534854687,13682743925422169596,1962192006074462641,16081540288177636319,15842285864386412291,3725341374056582939,17497285130517869903,4463542305094835040,9291409901731126081,2584814951949655867,2584834924053937651,12807588343599708853,15255420229874725309,1135173060978930610,17416194904854113788,8246736546381374144,17162639505492492059,2471109170941522354,13336248366575350311,8657008293564183732,8195905585052496599,13262902402866019767,9345726664914366689,1966774177714875163,13411545665537569011,13187310204057874865,2584786573899075409,12829490947706380729,1957807045065460516,12803985192590160312,2427688805200527604,13270888861488585499,12805836123390194868,8275843378913098532,94577045793911991,6219476584445894430,1031412620543350614,11670522197646880992,2821224133700026416,14631638965746008784,13050074335203422934,6919218156493927761,7702856356034331,11690764116291907702,17656276843218994437,1945836582841939264,18315561000670966239,1946033192887513520,2584786570234094607,4463116712274685964,14685008297365216226,4773235216939357151,14684832900359073051,3299954411656032688,213693136]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w141,w4,w1,w2,w25,w42],[w313,w4,w1,w2,w25,w42,w109],[w46,w4,w1,w2,w25,w42,w109],[w410,w4,w1,w2,w25,w42,w109],[w4,w1,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 483 [15194935084740306197,1109364309893700441,1969602672343865172,6223678775122522847,13480363721141737302,2161468195651853809,1958352608086382114,4284853400096587190,6197761288499869543,12817510887358324750,446121289584112113,11189669823816182,707873342676524845,6293312430978126256,16168688109268324439,12133622368398512,123699868594188517,7300440580877148245,13668743597269669232,13176140724421386685,17788052172820135348,987824820849613729,15788263159910619931,12805741946564453554,13021226957569899953,13668914917015400893,13668957795888510845,15789182353379566001,4268087682256843339,16146855088458790701,15798874065614012753,504515515421953620,86658202219299058,8459278527102311214,1010528269051954549,5765097593797195467,61773979358465461,432475789621047525,12646941868338644565,17651136557754802011,16093427821759689439,1432132540721092355,17431779870623481331,17498229743477007165,11690764284550668861,8274835046305894229,17465700388741382871,1105617211808685985,8451924]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w215,w4,w1,w2,w42,w109],[w0,w3,w4,w2,w25,w42,w109],[w3,w4,w1,w2,w25,w42,w109],[w13,w3,w4,w2,w5,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 384 [7152628760887489251,13411703156332716899,4031530061964190707,13057403404798910267,9293027352059638243,1082006671212802107,10454919000914900857,12807035648860887839,15911517714980978971,1423437584751775004,868088212371653084,1146498265498325185,16509670543332863504,1288625656601652785,12806317723652692249,4121753649394982322,11245254250244143462,4548055266281990992,16091632373105103081,17362246412587178338,2021871230827884785,14435179477226229585,11670634419463107254,15915456362064179471,14108584523938729836,4335801906962291747,14127599365984693744,5826288502717415616,6026368475539387909,5832637507818746099,17972771625442718185,14528552766468716918,4464813116027518459,2021713506945702259,10489405920941031657,17997502570179402524,16105784834714999234,16262992326295927091,2433689160507824576,18435723530425664946,3908413]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w13,w3,w4,w282,w2,w25,w42,w109],[w13,w3,w4,w2,w25,w42,w193],[w13,w3,w4,w191,w2,w25,w42,w109],[w13,w3,w4,w191,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 429 [14320816348727472361,4340516899843042207,12915753948298292882,10531976771296762777,5445337777254136862,8761683707584705529,17852705550142250137,14023127083365946173,4094753245580603849,15114573295897859708,11013499286217282095,5998224371745034030,17359409665807040745,11073112031499041056,10779726286485562143,16806042453364300558,5902496111959009632,3737806616761856489,6293312496188988510,2043338576994521431,8603482025975312838,6283073800929475958,7151145614762371445,11081472583980065241,2026039490214058410,15821147592627163481,5902420961525797305,13842306040229434143,14245132582002638345,4548642441531605001,14245053864871444519,3315005426013532161,17987255824486005901,17359532948548291633,16837090480304493341,1954169935413286080,16803477667886318047,10498147858452082433,9875814441426733838,13909860099670536425,4463560036311216137,704162963523821636,13858770092224977948,6565136361352084983,57294489474063132]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w3,w4,w191,w2,w25,w42],[w13,w20,w3,w4,w2,w25,w42,w109],[w13,w20,w3,w2,w25,w42,w109],[w13,w20,w4,w2,w25,w42,w109],[w13,w3,w4,w2,w15,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 417 [12252446959058099705,16111420819426634252,12124780451933888817,17961444975623334412,12340952677124973629,3452787834711490590,12485068110787976688,10453841955255133642,11036397687603297169,17704179118683560277,1374472131707003965,1805403650849116690,10561947805211660959,4464669289388267922,1374460263689622004,5990690263931949586,1015704511106120083,11276835978194005913,17954148472769606926,6043580089996640742,1268978333066138387,16803749643274524060,3899718514811070754,2537221282754337891,4464003349950640910,2157652197572421493,10633483723249152297,15802586118363452051,1016440342231733215,3319731346033806867,4474981397225086485,2441846091735510547,2176661603589678366,11220374088953270754,13743095941201443771,1029519684347017662,11363067394162385401,12810801670134161371,11254385790697421713,14212790444573581561,12808618947108492255,14281870657587888365,15625484993034564129,1004879359]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w13,w4,w2,w15,w25,w42,w109],[w11,w13,w4,w2,w25,w42,w109],[w13,w195,w4,w2,w25,w42,w109],[w13,w190,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 432 [11032812400844462875,15825009019574840348,11366444907450185401,15788595391338699739,15788243798178771228,15788453831364041499,1049829160037063643,14248016052764826396,7045232654740731313,6568202940802253659,2041731644068143554,17357924368360605109,3441871819542099261,14490732670778721276,2202370027676047766,1051043587805788561,17302430776942333586,7795333798741743165,14116932217371552108,16127634021210240433,13672286117026054367,12809840160728477105,14822949211209052613,15049024307232881089,1008003939076923352,13972854884982864893,11079129487144230349,11367623591350954492,1218658662230452700,4463382324085463961,3596435527021160774,10898598411013886527,2694242201398015262,5416756249769533275,8134191360781526194,14246210196930831004,18240904190249775649,9083494354968015858,2481333032835478711,10577262466487456297,10650394934475976045,2965694980964804793,14275385365729102033,382974800936799543,17997221016085245849,2202839244866894228,17898395043039398295,1152115552318767810,62459]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w13,w190,w4,w2,w25,w42,w109],[w13,w290,w4,w2,w25,w42,w109],[w13,w3,w4,w2,w25,w42,w291],[w13,w118,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 423 [14049472660309209314,7896732890174573052,1115059669732335423,2469062884179097790,15111759425225996497,5433524475183746488,3416218719370867597,17440424257367314072,12881132002625183682,17842173879089515300,17852875625938504624,1019853267631306644,17633701471851224907,14524320737342728089,16792956320315183504,16073885445275031824,1049814706603072355,10551668472425090707,6221247917669248777,14267514671531579223,533403191191385969,3111590785773293664,10793344078223571273,12364836786193148252,16092462599927701401,2158044136102008147,5795906164817586515,6729467581123780443,3104435146499511894,5892317386767096677,7301213986113418885,17582309499074867999,10055319321511086577,10430557790578321835,702843686862820778,446817068911281584,16854226789770673952,11264592926637940481,5902420961525800463,702572274457154335,7196486154668066224,2089627151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w13,w118,w3,w4,w2,w25,w42],[w13,w118,w4,w2,w25,w42,w109],[w13,w118,w4,w2,w25,w42],[w13,w3,w4,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 450 [10570768543672164249,14509642060172042132,11149095840598694549,9230620059382092575,8349547463039893660,17554783486871567361,1053090105361733994,16789676469169566175,17703780143600339440,15195223474122536765,2043257696973519880,64681576266248283,16211132635891343839,14060055078719023369,2237727507971936448,15789063338829303811,462497588063925215,177680118855394051,5766030941564643056,17295235946025149696,1107892127715558705,3599838405489391472,4463073829781009920,5989594471493600647,18047013972475933471,10660547443409532733,705822907562537951,4463085661468592633,16662738205629415623,593901419938935775,9502315404677739232,9502393169635458546,17501102767294504709,16072428636296048777,12720485285545768497,1971188827794999804,13527605702360610063,7812785234046073776,14323060604871097179,482662268810292070,6564352557021455451,6583036965792979739,6618984527431424795,13338355170299943771,13128953353824066453,16070450224983896613,2067699513847190659,16721286090060476188,382906170372994577,6569208002360599350,13094284019113882610,13583946307508313941,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w13,w3,w4,w17,w25,w42,w109],[w18,w13,w3,w4,w2,w25,w42,w109],[w13,w16,w3,w4,w25,w42,w109],[w13,w3,w302,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 458 [3311943286380343521,845282253040520086,7713371947357398636,5766504403379692226,4890632488555000799,800779477205638915,9502413928615844047,16386039647046852797,4463597634454926945,6657410209031643014,817471434295996430,17887718488574917407,16721290445014823442,10655344328546770705,50546607391325681,3702057016342385631,16083821652959506658,2168236221612062611,9176944168681937755,12760128286581003037,16948958254741131029,1028323415695995883,2187357513171275856,13898395430739124707,13885533486725796369,16243370854001537206,12964515768848674992,14047503682605463150,17313320154002948203,2020721726566974525,2237077291797625631,801396690999760891,3238282862122086901,7354470409136365323,14047258039653130723,17297865902306364463,10439116785053615933,1337814422987530001,1241038518522908895,17740538901540606175,2677276994849442109,3224842851312565265,4358418835681606908,16768400930969410620,11138491596530582784,13240891519742894481,16295978916583159757,10655335428062715474,1235097980155052315,16123714947495592691,13913042094591647619,159806272295]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w13,w297,w3,w4,w2,w25,w42,w109],[w13,w3,w82,w4,w2,w25,w42,w109],[w13,w3,w82,w4,w2,w25,w42],[w85,w13,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 349 [14829731098424230857,12883689297417585607,14055573277786687425,13207998037647875107,2995672472533582056,6566743215483616286,5828345185099199074,13958837920530698466,8959198005097095607,2452559580370583031,3522432933225960011,4705488590796313207,10064320061210153519,13890521872893782923,11282606771990014464,12804043592789254545,16502598480249863613,10655335374572815619,17442776921291211037,5828029455002636659,4464530831835464161,738011863134102521,1964045787813457393,6645681491293614639,12865421508354913731,1427498221128584730,1954240197789883087,2175519963432215323,17484063443330675170,11808220785714260013,4734425694078696980,4194007754391506715,10027461018557727580,2168957203221715634,2730055602412395291,3611378798437327198]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w13,w375,w3,w4,w2,w25,w42,w109],[w46,w13,w3,w4,w2,w25,w42,w109],[w410,w13,w3,w4,w2,w25,w42,w109],[w13,w3,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 451 [12250002956170844841,6655374785675336465,63267731817413306,14220561126140777898,2167676682417538313,8517258942258197787,3824986893206837026,3196196999238341410,13372791245646879548,11050667296111719861,14119166756470764977,9436830340568430114,7843963377672002588,15208493679293414235,5493508483945920214,3261696074184559451,13668677423277480795,13479074996776202469,69163085481886245,13385502031867315167,12876063404122555572,13023173943711726627,6559932976718723909,63314284437704207,8354740684839051505,411322926128659458,7759348915903380332,12250038126288538507,6919251255048734133,374350015443728219,17358295763881411966,3737964659524992776,17792338878477964026,1222308319808392464,773228723843869453,16069060125992809821,17545752523058827587,6849225526529994601,4463312782055783921,15577684368203800358,1089446762984669936,16069095473184563451,18195632490501050211,17751100517636204861,10655331276007077250,16730702862232165471,8504292192355553121,2591402650400860207,2708600488555071]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w215,w13,w3,w4,w2,w42,w109],[w4,w1,w2,w25,w42,w109],[w13,w4,w2,w5,w25,w42,w109],[w241,w13,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 382 [3684215856357666003,2590469457694831462,3396829445580088163,17005012688301657656,18296783143083261755,6704381274434754475,1797977719956066501,1152137913043824443,15640879407450796985,5767316667908987391,17560512679036256286,6468185372067338557,13210588592398104847,1797744508841996785,5841751539786915611,17362284894903973137,1999864508614426870,7148905922404625904,1018717337175138843,2677373431365891635,12810941172941393435,1986572438706696641,12806296820863056155,1279499231798079937,16212080912196377435,12809840177774127387,12809840212199982513,12810026459391025605,6557748712689116593,4306552728426598853,4594500530195390222,7196500616565211900,2203965092411849104,10926822479291315186,10998879914269209886,18189646502899388857,15038017993520038889,13243073125448409040,14245384463599649761,12812096290069530033,15623225563392562609,18234509305198993375,607680035899]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w411,w13,w4,w2,w25,w42,w109],[w13,w4,w282,w2,w25,w42,w109],[w412,w13,w4,w2,w25,w42,w109],[w13,w4,w2,w25,w42,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 393 [10498147150577382121,17734773182749547278,16803481196431382914,10500584232540430081,11149422740915178286,12829378890307901867,13190517407567989540,2043309641915023905,3445899521104304930,13222022108764906043,17416025553239176116,18203481219405455292,2999185470702008603,12365401052365269394,13916607532071378844,3394355826488189367,2428040198109678380,13317627641057156210,10181345464329025485,10966098898137588723,5411929090107145230,1980487769440181067,4272524217969007479,8032626556874586895,11978994666772047650,16803186512137138409,17336931056684689760,5766048526413896086,361701347112084736,382906535461783120,6270793015425921142,13338335264716561269,224609348221122881,8012460906281151382,17417067093508305401,17660150660876069437,1973066702541231409,13215662315939814263,528455109967028067]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w13,w4,w191,w2,w25,w42,w109],[w13,w4,w191,w2,w25,w42],[w13,w4,w2,w17,w25,w42,w109],[w13,w4,w17,w25,w42,w109],[w18,w13,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 462 [1986572381771800048,5989604546471094537,1527266593876841247,7306246314159780336,17295284850932413813,2166130127638758705,8072248246751928091,12961121064870952736,61773979358465680,33337699362102709,8072144901598212102,2157699704980447056,1986572381266104108,11808324495982238905,14057267768787211,338859704102149915,410918122739997486,17911061106826403611,699148156305177405,14631546192684698571,16266078886512070879,13092163891628127664,7040737393415787953,12705135042677290547,12822223891326939409,12831532629500169755,16239559001897652497,12817837293941175904,7053593592086924725,1020826036565291446,16069318576979571227,3891165006838782899,12921895222840069667,13326960043769352819,14573070191550489056,809308660615602000,15798048261475007263,16721290448806474258,12961187337760464657,50036433994137087,3702025130505061343,16083819660094681314,16245031073720989123,16226717057481634226,12776959880340758816,208606088635767569,2167654267967615969,1022930857198756323,31596085]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w13,w16,w4,w25,w42,w109],[w13,w302,w4,w2,w25,w42,w109],[w13,w297,w4,w2,w25,w42,w109],[w13,w82,w4,w2,w25,w42,w109],[w13,w82,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 354 [7149026767152295435,426221237420630539,3706303828387476447,17319471223426654390,3571599771042787761,1234708535616528161,3914631788856151541,17533476787662818851,17405354765799881789,3582545023566803392,13033701979663217182,16263045475708190205,1301965747979960113,4466496667973981454,16236850096500892123,3328693517180608049,16326360441493458482,13241066423752700560,13211123806164628321,3895087771313446433,3325663001081754162,2444115331063553573,2383003518879084814,8206230555173417489,3834642673628817237,4679710869853380135,5900311661397515505,15789078367708393040,1016440342231892959,2441359956735364627,3738372388004086751,3615880526299259422,17392379372022658334,12802873717402233917,16361575324021830113,13453434401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w85,w13,w4,w2,w25,w42],[w13,w375,w4,w2,w25,w42,w109],[w46,w13,w4,w2,w25,w42,w109],[w410,w13,w4,w2,w25,w42,w109],[w13,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 427 [3450197385500942097,1288625642970127088,6436525551789401022,3702488536638839054,5989521766963683958,8134941519431863888,1375094687518773730,7148990610493542931,5994539814343766567,15806391910304920885,17419274308200160091,1021260612280998851,15795445777783109211,8096094559995623131,6583097014430315893,15801806575453821915,15842394340673200731,5414649306129741234,5412042587527410658,1955038198425738014,12836299330024747495,8337490562226647988,5278465387615814258,16208742035215147029,2337375228927566053,59636578414393151,8481967368664308510,22523497267137975,5766020418921391461,12746594713182363654,456277536304821841,1583613106836174167,3414115108592722911,2256550766889099752,16126051013663518803,3415254905728750787,15870110546753236824,9436821462648697333,6941469860246713886,4568954061426164471,43337607816881138]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w215,w13,w4,w2,w42,w109],[w20,w3,w4,w2,w286,w25,w42,w109],[w20,w3,w4,w286,w25,w42,w109],[w3,w4,w286,w25,w42,w109],[w20,w3,w6,w4,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 364 [7143820831073985379,13271866168000537443,11094462529539132147,17560480793199052112,2248175082267704381,6156514165066895187,6881988118474242071,1013892739245721618,10572247960468655637,4474659936140441899,3320580165316219640,135704138420724195,2157526944280929541,1639977865771605980,1300997194015183630,1320644504766518574,208606088636629688,6778830121614897377,368769479105383954,16293518836960735717,4890642142810201873,17740631022067072510,4464477714612624701,13171827920498263357,2725767472506915771,1887535258213277473,16299490136492809713,15266979775703376688,17372388661841252984,12768244935671528229,1243804297100078102,4463877757670543684,17370434691988861237,5900311661390524709,16235724209478766638,135704151994805810]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w413,w3,w4,w2,w25,w42],[w20,w3,w4,w2,w15,w25,w42,w109],[w11,w20,w3,w4,w2,w25,w42,w109],[w20,w195,w3,w4,w2,w25,w42,w109],[w20,w190,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 414 [4475991004934168490,11808752828953625272,11946538954102268190,13486992917153917710,12877698718562528014,3128994776204647355,3128642935434505195,18282692092851565582,8867072624007136573,1347007928375905835,11212728586659672363,11156506111826703151,194257136823111561,15266937321647878229,1218647083816450203,10761800539937411769,1061590337668612105,3200667267096823496,10931435538681129772,17905073557868134040,1043564614945441938,15627447624105451420,17955521722815741912,16094495942640636608,1111664679094198739,2579944398355446819,1229083338131802894,11039335927377890962,11036360716995602790,2996988223765657979,9155295440215990107,13939334961982541356,4336348248745452483,16105484256309064252,1111664679094198995,1018873178956243907,17450061130372788875,13151276356985818685,2987390244185902644,2193977135867636521,2172056778926162475,2001419815]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w20,w3,w4,w2,w25,w42,w291],[w20,w118,w3,w4,w2,w25,w42],[w20,w3,w4,w2,w17,w25,w42,w109],[w20,w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 406 [15267067858990476117,11915493021485112915,12255890358449953461,10761796958642327749,3110741289106399065,16502727902029583977,6295564154789158785,16509758518070694225,867683510836950625,17428696364632247317,382029678762069651,11987550619818062862,1289625403241757365,8097478993387737312,13342917307829649520,16104877952261853330,8094662904929866723,7527632638423850869,14321694321572607607,7812649946535672598,3200720948915926961,17402283074374429484,2196530928734117149,1323922917459464889,1014732761817355032,12818122301461377301,3337255483015946023,3311943286183506483,2058672169263751567,1351479093051386638,1518066104328958252,4890648412948377358,208606088635775775,1014169816091746065,2176696663405628946,16365606408533458418,33130896483106]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w20,w3,w2,w17,w25,w42,w109],[w20,w3,w17,w25,w42,w109],[w18,w20,w3,w2,w25,w42,w109],[w16,w20,w3,w4,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 343 [3424636862853881336,4465238520341954841,12831436018000932750,3423403692682137878,10788537500705566601,9248230354713981800,16295703944187240673,16384097527442634161,11402547456428814177,16542548895263698722,16299477218712982256,16419901293463561008,3310939435451961979,16420087124233281430,5843053358735364894,10590548767746113812,2521239494030586847,16070301688979907551,17572798622006993891,17572774369552101922,3522434347564922196,8643497529502326627,1639558118717330002,16226773401831807310,16243381110960361765,1015193248230938306,16509670543339897108,3615882410947896066,9156485522810352910,2441873424502562447,16245037043703538974,13919525498597875379,16235832972574550802,3337697418157571570,3666300499589673232,530094343729710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w20,w3,w302,w2,w25,w42,w109],[w297,w20,w3,w2,w25,w42,w109],[w85,w20,w3,w2,w25,w42],[w46,w20,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 300 [2144237735292702481,15090786189858307118,1264154825748913686,17852707894082134411,16341295984523836466,11474601406104612433,16361037659644179681,3615882410948591393,10440071685471089934,2464352054912676322,2457856118785712353,1644676852152000508,10025314982104798061,3704131286944877329,3913133258763083302,3594491696625345123,11736702915341268835,18018334629054935009,4584910493264303071,3611378798436672030,14105903143137296700,6566550152955898898,7192498517819101938,7792032039608611462,17786635141458750386,2932092108449528880,1139677178956123019,2172056810257328253,16318527341024972327,488625]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w20,w3,w4,w2,w77,w42,w109],[w215,w20,w3,w4,w2,w42,w109],[w290,w3,w4,w2,w15,w25,w42,w109],[w3,w4,w2,w15,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 308 [6191100746066960213,3813157261245542703,15396453693020066063,888851604675325238,4463600725071236147,13678522350521152869,16092821818979073641,3914488252626500323,17668559442602709845,16581780931650857997,14787338826441696800,3832055312785658083,4554242163341258995,12339509700277911029,3513754640978884307,6861044775340331788,16696531379491257851,17572973444266663505,16509757405642845751,8906342418886530117,1028733571986879455,10858955810319285945,6599432139942900404,11838026388794071892,912744978042215516,16110135325473356300,12878375501017824083,5696563923359865746,16081035829088816705,5617078550028467443,14030334318998341950,12342313289155650229,3910567928578276]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w118,w3,w4,w2,w15,w25,w42,w109],[w118,w3,w4,w2,w15,w25,w42],[w3,w369,w4,w2,w25,w42,w109],[w10,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 402 [12880000127106493252,12877691311682960882,12738087168768753899,3128994643060695243,12974357034854771691,10440686706007250614,17666307361429820132,16470925175875899469,13454706998899399843,11723081778293656226,5310950900621004730,1020982329223293790,12736947390209737396,3139770881098334690,4968759204878612779,13813739320119583897,3099242117021044303,12978981807896834062,1029151990018035647,3124419916357353247,5383081367116163914,1807844970272661243,13487752908232203039,2214366824859034398,1229226266197932908,1220773543124196561,13952499219074651073,16226717185687489552,3330952548639301922,10498385383290900018,1280924113321446175,14117578421850545851,4309132086248272326,15860794721858339087,4633638934726036527,5617401466241944588,17417057890088036960,13390291836931443997,12809059479118918139,14122214329170129347,4467024496602918684,13488366581538823375,4272242528268001118,17023355640576516319,17417676916563767728,12807691502746472416,12951278712333136619,17384421482113713139,12704078121506938957,215487900548143]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w3,w82,w4,w2,w15,w25,w42,w109],[w3,w82,w4,w2,w15,w25,w42],[w85,w3,w4,w2,w15,w25,w42],[w375,w3,w4,w2,w15,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 343 [17735065402349843129,4958714822660968525,2264200406995598126,2279325453447654326,17421647099697281974,18116745363600433229,4769115977553284652,5598788457770066673,13311156554500924493,13890240397649099448,16088580865155313072,1504056239199637252,17848351221523280560,12821105692381229389,16438980523541417799,18157181510232553394,8864479188594045924,4705689567584517562,5620409192775136799,2521369696410073937,15790462183839954139,15797461166534294961,12980201301807710132,8872919077999663949,13453568983113780666,4751214779652094143,4633991016601299742,15815408517392895054,12483406081415369183,17848811727170630372,2139461426310562845,13332026929080782780,9101017550995832243,13018716609383746171,3140104789517699914,14586239706792347947,5892322102198646177,7722596301722610587,5598225141890086107,5598450541670398782,10064320061210155806,208568150613732235]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w3,w4,w2,w15,w77,w42,w109],[w215,w3,w4,w2,w15,w42,w109],[w3,w4,w261,w2,w25,w42,w109],[w3,w414,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 393 [18326237174606443439,1365803125954049341,6411355172934201067,5672764099892364443,1367323054906753327,6411360074623808923,17315764744376064798,4966160823045256676,5671416537294750955,13082846248983138203,5105611770583847161,14149536815031637163,4678875261847130042,13609014660040010924,12884432129957351662,13636321207207805166,4893938275590287083,3724739354064317214,14629062935105060796,17200724634308067818,14328988067899030210,882921431929374426,1988650988133336532,17419658955273036767,8211165693244525040,15607397787373084603,4283478411903076505,1985258351169167131,5618752608511171997,5620156716434120577,13171816952242367649,9299717092405277675,14428580002407463885,16123253850405381629,14849740076263058708,11365803402815242432,2158266218868325179,5617042908194856804,1087269582062525698,1823419919130103583,6166152002357291953,7788108825800454233,1220982497644441964,12254642159555974081,1579560675439612097,13487741084203094798,2171266431916893086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w3,w4,w2,w370,w25,w42],[w11,w3,w4,w2,w25,w42,w291],[w11,w118,w3,w4,w2,w25,w42,w109],[w11,w118,w3,w4,w2,w25,w42],[w11,w3,w82,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 385 [13475161372145868681,18105009317119568414,16866801136310138107,7979149198542764867,10956854252611684330,12203793783628317966,17623899570562615988,10512686739361405252,4705995843633736073,5616802434031357198,6675625030176465938,14171309295638592092,13295834089816604864,1061590338407795149,18116589232947906244,5280897820913831468,12890513035662084398,15052432142386335303,16833980230218866496,10793343986685766016,5242111624893213020,16107171408612746411,9419326467311420196,4904024829381545908,16500057929791345817,1008240126101233536,17272118778725908404,2656927567700495937,9317368918890044340,10064320061210153293,882917477877263243,10746960134927961356,8876107596606179661,4678031472406580548,18116589232939953260,4769115977553284652,12746360184241445694,4270646433604767311,740]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w11,w3,w82,w4,w2,w25,w42],[w85,w11,w3,w4,w2,w25,w42],[w11,w375,w3,w4,w2,w25,w42,w109],[w11,w3,w4,w2,w77,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 377 [16101017346653401316,2142209622021093412,12815875637740101595,15806574409336955645,10086809703453178716,5618562552546441908,15815380593192958882,4633995314897124126,16500057930578213755,4273077071139503539,17652916804667067707,357151213800968781,12992814233480321851,4666927611617008461,3332879281383858052,2297967155430444536,16114246692070169536,4691994192379628308,13099781385579416911,8911296227950900387,4465232090649190363,12950013750398739661,12746546997930237431,13455349403924807091,12773521960155698571,13455168389695345073,11145759132230531256,14127435632192932232,14035099759475218118,15799104338595264178,5742904105403659236,1503941644260404014,15281545115140813023,1364820145168257264,7902812034503347981,4666868360688782004,15122940149020086575,13744374593177383134,17352603471361158990,14141532288018352909,3408857839401061066,945205126297348929,12962593714429676228,14896445991291006798,3241373534273162938,5389335472457919660,44204]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w215,w11,w3,w4,w2,w42,w109],[w3,w4,w336,w2,w25,w42,w109],[w377,w3,w4,w2,w25,w42,w109],[w287,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 339 [215869098111520235,15055168580514278188,4275041740741622591,7902880205299252915,14126742910869990828,16085728924935216448,12402609169581915859,1075045289644123198,1075027628557344428,16076611636535303852,1088728656001966947,5425592795121507487,16090986802432767161,1391039124439547956,1102011808538222443,4377766997387644712,13165929040998214460,5409091256254707387,14043280333706447821,4443711689430463437,12325240211654880170,14105809159605839546,4515736297653126067,17374255204356799548,1025937653089898480,13526204945663749227,15117758280656930486,14826920626572300060,12369994732936016835,7196498415367949324,12330359046256093972,12913191682613620782,1924131883368649190,2191878887203098283,16412219521114520636,12157661570092034225,6746645930141526862,15122968539070881194,16622881048799092223,3809881917596835489,2200919411112601268,260357955179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w118,w195,w3,w4,w2,w25,w42],[w195,w3,w4,w17,w25,w42,w109],[w195,w3,w82,w4,w2,w25,w42],[w3,w4,w371,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 373 [14538967356585823883,16767434404797367337,238111246101559986,12974495871804640939,12347932691523152810,16275896403497822891,10020109814436466320,4543645167449844542,2201041458066408646,16623035584954806756,1289914283438853617,13526204899313005791,13357653535687396854,13127787196633276902,16275862973776347622,16079649330533637617,13096403668863139795,16342225134610934469,16340524956679321264,3182934890637995040,14789608155683142463,12966640435877755594,17493865397312418923,5095456578119609523,7740353805768477380,16080870730376317740,12331113867041749044,12300472610946986254,12370082692561939371,2969243393809157034,13132248351878931598,2370059165104780264,16289029764942826270,11424258148181653681,16275757806822470315,15861995525648791772,16626666242767034578,12339367047474755795,17358756306142682958,4344606613230564173,13165929036703247166,5409091256254707387,13899165147543194573,13448833377877476301,7758207650180542666,4268352648184216606,33244098276924]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w372,w3,w4,w2,w25,w42,w109],[w190,w118,w3,w4,w2,w25,w42],[w190,w3,w4,w17,w25,w42,w109],[w190,w3,w82,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 352 [12824301051004699105,13527600980675989052,1229226266288634806,14826100391625413069,12325415029854948803,12889739867761322764,16912074460819763686,4331920673599286018,16411652177525844798,12334862622439630513,903829406821006398,16913889483171769995,13450916088859503360,12302345214353590970,3110620382881298618,5480391138528144204,16110135327568333598,5518251812047730531,5617188202570364479,13132298929413612739,7714152133743755752,1038944921231613742,16626503533511535547,7774327992286052017,16113349443086365758,4465428843693210337,17279806953156899478,15272245978652167665,5639293155102452587,5452922506082792671,16439382647855934315,3200770693149807603,2179817945402392364,5095454516535307371,12882180350644341444,12367142629864550632,16912158628569068046,14606798440952933184,12837716040388098741,4548156665868095010,2370059186579617974,16289029764942826270,139135973189809]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w3,w4,w322,w2,w25,w42,w109],[w3,w322,w2,w25,w42,w109],[w289,w3,w4,w2,w25,w42,w109],[w289,w3,w2,w25,w42,w109],[w118,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 377 [6513294718275743897,5821448910978157712,15658050439132068117,5616235394937977506,5620141454690410260,15513868020401695284,12712547547913141922,11605513433482574603,13835356765372664525,13897224463348712387,12964187723187105443,15198061385506669761,10417968957391441573,15658050442638324703,2210915866683383458,13900972698336496220,5497818923401482144,15053947159370328621,2238272457985302181,13479673979598539806,11605678137330610619,2144060941580163789,868097467800076764,3395134741336351146,8905790273871540625,2166489095760679402,3670962992204563679,2369211031301342431,14189186715584435434,17374506729145708197,3174467172128722717,17523252458720349681,868809976622785613,11758788623818427418,11727619354265200926,11944930256175791950,1012217713774976302,17490189748271715562,16882072232169914141,4662437272371718321,16767440304581026895,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w290,w3,w4,w2,w17,w25,w42,w109],[w290,w3,w4,w17,w25,w42,w109],[w16,w290,w3,w4,w25,w42,w109],[w3,w4,w2,w17,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 361 [5616270297514639684,13524516092940567636,13455553963498433611,16999800261500931003,6625344836444800694,13350276455113629168,4633717224985877397,11945176092924462366,772570469671549620,6189348455761317034,16073435040760925697,4962698168065984068,18116651367256491629,4962700736341015340,26773039938924635,5746509974060555013,7306261638534161140,6053088610469280580,4610555601522810886,18090876166826360897,5098888443699004430,1009192124952112142,7441317745477764319,4811088252187503366,5899808211212874796,16456241433266118662,6176834010085712898,10787318816113102408,13300733581951103311,10091995432631604466,16497233972858773339,6791795777054499922,12024125082164989509,13018580948739906651,6115678627803990856,4472865047186497]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w3,w4,w17,w25,w42,w291],[w18,w3,w4,w2,w25,w42,w291],[w16,w3,w4,w25,w42,w291],[w3,w373,w4,w2,w25,w42],[w3,w4,w327,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 314 [17709910748756385269,5707553805963308605,17750179218141943025,7130601166666107917,5068327372495471839,7296128545067089844,17652979444824797519,5057369707851865954,5057371159165935355,4980498563784348958,12342772034908608047,14126681845173799092,4892631309262083136,5639040057896484910,16106488851007471169,16456408408032435555,2158776860615656690,16073631836100511364,1016109131324529393,12818160591057141236,12889654944711361000,4749242487588078056,860714196372337475,1514671759159591647,12803945611092054213,11262460859825372605,6115622235217797034,5619945937901538807,17819711029615389333,486575891380693504,18044916557360642992,14105292702302919184,11584078735200275908,15802088872434778304,11948307497349399786,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w3,w327,w2,w25,w42,w109],[w332,w3,w4,w2,w25,w42,w109],[w332,w3,w2,w25,w42,w109],[w3,w4,w374,w25,w42,w109],[w198,w3,w4,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 331 [16112757001124182464,14180078116293693171,11284897971167734212,12233118817272318400,68374282462956558,15198061385277721676,868101890470907557,1639607867471368385,18044916630376135601,1128940798932797968,4331831567568670961,1290857489311207914,8349420551373184782,12479365712537305365,2169228298865992222,15200178386165716191,2369211031301674207,2732025699332920042,4514228513302178334,2371810677541363549,17996918533648394794,2257675489167628093,1218888534477110575,11586087173580562962,2210475339175295434,5669575494662365852,3361309206219202575,16077270259204155997,16983187710695375583,12745092729977183905,2207156202112749218,12261909747410649012,16887705467150319291,14811842326348867024,17310762243251293500,16133650850510794525,11882943235907848051,2207017471282473835,12099116003316251275,139]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w118,w3,w4,w2,w17,w25,w42,w109],[w118,w3,w4,w17,w25,w42,w109],[w16,w118,w3,w4,w25,w42,w109],[w118,w3,w4,w2,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 398 [5616270714126467396,13524516092940567717,13455553963498433611,13742231021588253627,483771982966123374,2301889167819141252,5640000145867323727,4629214708837137984,14252208670254588660,13310599498821186725,11532606218040551946,307481584583200698,5766952639837328868,12734978109033733904,461166922240487435,17492257390868738283,172508336471473075,721384149908129038,16136959450439086160,4613088974964025444,7286338415986951727,17583184639004722277,17609081163223401570,17582124688320730701,1079473801460380770,433476576453068292,7800311723460608064,16459608548818415684,6115622217794446341,16935342560548769801,4810635725785951920,5899807889814144044,362070158327701510,4490005542063844934,895723943487659840,15412968656338836750,13174947457821103580,18159322504422274776,5618719958518199869,7268600791305671714,16563224439586967028,421342424511670451]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w118,w3,w4,w327,w2,w25,w42],[w118,w3,w327,w2,w25,w42],[w118,w332,w3,w4,w2,w25,w42],[w118,w332,w3,w2,w25,w42],[w332,w3,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 355 [12310112325970632618,15000910001551043088,867239849891924416,9419291816647786688,1054604020015032875,2166060858592850400,136445020361674232,104954921543270415,10037585711395566622,17637442074727975756,16116749135882529488,16112808485241924964,14538158544726264947,16905528511362675908,5497912089757109249,16886985874989555727,17470834383486508803,11685128045213661005,13889111509153299742,311005689956797520,5710810985143464432,14606649848231628452,17305926382727682228,9249676611467403309,3119952875273500715,393869213336276485,14177426092743063566,5497912087151070292,12494356657675608079,8421497158391696890,18047294855652023305,11946550579519600461,11725169500570828814,5512944890562780190,13898406030273941324,14573104041711898816,3319156083483368469,861072494496182463,14252272217305236938,14564124821142233509,6040117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w118,w3,w4,w2,w374,w25,w42],[w118,w3,w4,w374,w25,w42],[w118,w328,w3,w4,w25,w42],[w118,w3,w4,w2,w25,w122],[w118,w198,w3,w4,w2,w25,w42],[w118,w198,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 337 [17604186616284226730,4465462725088422468,16441314590827495655,13813699632862691520,17870428461000557647,11888371901900783857,16861745613283558542,12300610394757245765,16090977399183680970,16080955597217506164,13270842526362353682,17996431717675310754,13843693022061008717,11262460889007191236,16043134985710492842,17647159376572072628,1359852899611353156,13813699629734033857,11946542363712809551,12158006104739973902,17398495119060152459,12820335828243847229,37400950184325608,16870074217851576315,12158006218097158321,12361126488237182603,12974495919652949006,12964276344315330794,16103800440984996776,10064290755970859651,16865490792998021934,10024637505958754481,11955010319890156459,13396598441680453259,13027423654898087114,17487493458311818058,4627516728658575661,5616979254679586859,104064991838280]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w118,w3,w4,w2,w17,w25,w42],[w118,w3,w4,w17,w25,w42],[w18,w118,w3,w4,w2,w25,w42],[w16,w118,w3,w4,w25,w42],[w118,w3,w302,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 475 [5616004561731911908,310537333009039719,18383589165019886074,4746926283636566093,253573012647108603,16094582135537721224,2274070989971653763,13300733580363976527,4631103373386173186,2161978805944906752,13596438607005743940,17587669546800565068,6686540101409960979,12342325579020416160,16069125934069968820,9574372944733278052,17979740809718657528,17383663713682171981,325630437276780621,17731480012213781215,17318660482883617069,18383678270812929597,17668992483879606349,64263994934902547,17892220863278014254,1823378182229759199,90013783377047871,673851438016540991,5618537425452004016,6576627586074469433,10086844126449720426,5827681068944493563,1131634985330934800,5767161546946184443,16500057937874815040,18157181524955381760,9530161838107656420,5712135389117805647,17604365301569572612,17298412206801859661,4746820897485096781,397688200489132027,7511428532034153976,17295225525552007936,18157177533734372381,12369893840027319108,381680161494117040,16768674153487402049,12351489192175463090,16070439598304393913,2179830228138787586,12343957197563413702,4968630010988327966,13099482327274928811,17583258811961617082,13135967423887108173,139135973766120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w297,w118,w3,w4,w2,w25,w42],[w46,w118,w3,w4,w2,w25,w42],[w9,w3,w4,w2,w25,w42,w109],[w27,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 404 [16911748110927706795,10056796021111569057,13450916088859503374,12302345214353590970,67576817476352186,13899235399034795852,207019874800153060,4465263036508220916,5504509132444399480,17892225458527158092,2183229809931931124,10024523387905816127,11595290999335398302,1057214577981984427,13450860706447404027,12302345214353590970,18234833831498266810,68752466112367616,9636211065199313124,17602468943274123999,13132298929413612785,5504508035679404520,1028162402303491916,1805586846664338315,7834884112156224665,15694359772596358843,14545674384129986460,12292870473733741203,10802923746574069993,16983612905280581534,10195039040983353586,14539795070553259149,11285663855821803001,18270274166814739899,18433479413310885373,1061597703265114445,13480882007009767723,1221239394909731692,14029011201194446171,12876853178389087667,12736393818929478306,4464673766985391013,13093349168015682456,13092726845876647346,3672034949758907058,17850494719935327019,12938695713217289141,8933257091680776951,8877422406410629935,4105512559239442107,8049607707104704623,13112717807203514808,10318577492619863263,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w3,w82,w4,w2,w17,w25,w42,w109],[w3,w82,w4,w2,w17,w25,w42],[w85,w3,w4,w2,w17,w25,w42],[w375,w3,w4,w2,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 379 [17391576084641369585,3327581103676545613,15145409018524267537,14321978996934921716,7812702723093805846,16343482456624271588,4728288188268505920,4991206921932587841,13311156933685004804,4665945448559196351,16087718029493799948,8812965109274265252,16230460622115828961,4769271473740205889,12839511476628074575,12978881084765446897,16221474663336660927,1446008704128383809,18157181218597373172,4774065472842817860,5347394933453111874,18107483765110209451,5306612046055466014,1721506387734708542,5570686944494628337,5700353497886903631,2175419899782164925,6791675838994847204,14097214900694879809,5238965419513175093,7812652735366685867,12017508966266026933,14680531974184791148,14035105313618052800,15800124705984485042,1459245107784430811,11953789485749376228,10086809359855803484,13406103663192091531,11855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w3,w4,w2,w83,w25,w109],[w3,w4,w2,w94,w25,w42],[w3,w4,w2,w17,w77,w42,w109],[w215,w3,w4,w2,w17,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 307 [18177336933669704159,16117043837639020077,4353624848132339171,2209866616856928030,14609781774657203899,2214432070253086202,14775814203103951723,17311462301455170765,16120702992455283245,12296198804381305779,11551502951260337230,5746509830626011660,16887511958117031611,16348018466346950480,16419944694039461366,17648220404280741562,3439645088082616082,7056647354746606321,5671268740751870660,7282016370779968747,16477734546549202495,4559027476942704112,14189517260584144574,1222180080015698762,4688086957786283964,15483299407160064692,4666957768194042694,14037643916078006468,14171891522310783690,15055178206421105354,4678873663716585148,4463927306048369587,16957177076380527550,14213286590506418155,2210188031447487483,4516071298407772644,16981964698440086500,12412183030144936974,15481909624462555828,15279658847884196550,125637]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w9,w3,w4,w17,w25,w42,w109],[w27,w3,w4,w17,w25,w42,w109],[w3,w302,w4,w17,w25,w42,w109],[w3,w302,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 402 [7834660227992194747,8007369211475942252,2159013933481851828,7735886460877531909,7771609812075465375,13127797908841885787,5616001164960390981,16076723957511445275,16419978935098781778,5899534961328057279,5617601303807784368,18027668850227502051,16102143254641456461,17848820559303654532,4273338480101885213,13033218644874272635,16114717498526092789,13518925078273914804,1056639822030566335,5617043188959171039,5616078756284870539,13522614438778785691,14246133639881390862,18136377695626721206,8064640066409712205,14246779757238009528,18137367251511985650,9796555730418977613,8888704569581614303,12849578849367839455,18136263840603061749,17706024372692306509,6625725194614823831,6146842291937867903,13656285738020929371,8901074089628345851,13573704121193510111,3192473538733559287,9796390078798921595,6651241351092288379,14265274445198233275,7804168055423528718,16103832096989509743,1039141810125274352,16099133151631688927,16243194937547864772,16077714188837989872,16140052427510455731,14035106171559100084,2191931594579929890,16626796357855305707,16915820241518226243,1449713838673019665,14318829619475964948,3658807340169896642,5387620464101887532,17777594681961245547,17430828061043706957,12425348771053583181,16081869052972545708,1039004294686363268,4552062163240012486,3200685283836118715,12414951130791994051,11923539636]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w297,w3,w4,w17,w25,w42,w109],[w297,w3,w17,w25,w42,w109],[w3,w82,w4,w17,w25,w42,w109],[w3,w82,w4,w17,w25,w42],[w85,w3,w4,w17,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 382 [7790712925218541163,2191964853607578412,12845645689914831595,17447000890364019174,827292250792921405,3183037143056808715,2381890697896846443,1216748045961731756,13163085360221393964,18180456011746428598,12881071379319271908,4811731903973705398,12742054898190543723,13170415039246680294,5426259099252640230,12442552901566463228,16081869052972547391,7740558203130474644,4743661802410159148,3221185113252195102,7731207954496187180,15338994329653261356,16074707024567656210,16347804082567517652,17451205519780814359,4635606973031849037,16942173330209789253,14968627245239153713,1028247251081146690,1459463489926218209,13814744437330480660,12969030286921716783,4848359054464205039,5616290286096499171,10245109860734919069,16078679905143747041,15339029510190150340,2801525914481806842,16073702357885395427,15339082299552431316,1289174364557495806,5727257056687369713,13813699164747322621,4751214104441593423,296950899156926947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w375,w3,w4,w17,w25,w42,w109],[w3,w4,w83,w17,w25,w42,w109],[w3,w4,w83,w17,w25,w109],[w145,w3,w4,w17,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 356 [13494687619396723973,6191111052972546997,16243149940867446452,1538510196541939538,18106215872328677301,3544630051172799739,7210513766243105604,6088795987703186995,5999058259951309888,16132788808084436037,4463511292210970194,16491916213702488827,3367403254472111793,13636808054991537375,13167187396777920182,14322263415372852806,3148803075297689826,14645473022392904876,14678326454310908914,2192010564784798642,16623927977502827510,4552082299132230464,14318838475941866427,12966649749337584626,7740362593130539883,18127515453037655084,16082123368993649453,4465288102683734675,7732203320153959215,18248310768256626363,7268604070950100947,13167187609815267001,15275434806041033654,1030745853394808927,16492133417119072187,5616094200057953974,13636651986395097982,5252568282211988203,4590279394162889716,14645462769574605515,12406497455195766562,18099117171793407211,4552559105780493810,4557064601081189343,4599295393409212091,14031858246008946609,17720458502509738698,59666990184349651]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w3,w4,w94,w17,w25,w42,w109],[w3,w4,w94,w17,w25,w42],[w95,w3,w4,w17,w25,w42],[w3,w4,w17,w77,w42,w109],[w215,w3,w4,w17,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 391 [16077293277470187269,7055926806336965348,5057331296711951872,3334564144225453615,13813743293771856748,3404798487047459919,16937669203862466646,7728968277417178214,13023208781146816187,14865801853648435983,3406462121150907396,16079590033805213766,16069621784185271538,16135920267776951539,14628232242411802596,16074456749835153611,7129480736817610820,17027532813181975472,13483018620332081471,17644823235927979567,12771928441746746289,3414559951508877132,13502631371851764806,16091894057261215588,4464741646108324418,16984749710206295897,18106393676670426977,18105707889544639739,13528058874425984251,16092521432993217211,4465023121353470786,5617945725716651881,4568555334388494219,5057331617823220206,17718276186299583984,15339071557342611171,7056647370337881672,17312188794078645748,16429047904326700621,6887682664047639340,16964704925779162185,7978512937866182326,7692938380804273899,7124488099679435103,6646740839550627317,4563265402695532019,306327009401523701,2180662152992657131,347897345115217733,46249295940]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w3,w392,w4,w2,w25,w42,w109],[w392,w4,w2,w25,w42,w109],[w43,w3,w4,w2,w25,w42,w109],[w43,w4,w2,w25,w42,w109],[w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 413 [1232679095260745403,3014516057137635003,12686168137702124318,13767270329063104258,7404739907684843925,14797487877875896155,15865550626777790157,13519819622418758699,15137334002795880238,7632394019027046681,3833676948101456435,13767252351401653471,3887977989986693617,6125372860961607155,2387243365917977520,1018717996091249937,10326177060574066227,17364075594223658279,3367404698623316377,1223234847348160876,11072447807261283273,13371498084220603404,10802923370081299953,3390808160801297166,13490899852465610396,5841751539787177774,16299487937469092252,17644880388098581296,17363455598721651322,7582125239148065273,17337720430613690665,1374472132020129613,13105740027056427538,17644930926665492971,16074000725266347325,15562455554489972322,16999788883412459375,316083233475446454,12964714410140189919,1027127163956151990,16343196664433718593,6911704632145131184,11923539641]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w18,w3,w4,w2,w77,w42,w109],[w215,w18,w3,w4,w2,w42,w109],[w16,w3,w82,w4,w25,w42,w109],[w16,w3,w82,w4,w25,w42],[w85,w16,w3,w4,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 326 [6016613337370922579,1075198462057045774,17677584085845013588,12341792376464520208,16092308426273342932,16639469025751879794,6119242920666901571,14610879315579942123,4966173975630777930,14145442403928747243,4678875261847130042,17202869570495622316,12884432121924336848,17644909061250171118,17000892858592337464,7902880203867599646,14126742910869990828,16946536817282473280,16947307845599013918,16917190031683005454,16275517865337110081,6769192118406565360,16437634930975830288,12820356234242876418,3189325683472679710,4675071850498976580,423130824900362654,1175228737931914819,3751585487733592143,4098627908104479796,18104999497309336606,18157177658606178225,16482415912555576132,4701272052056743408,3319842177720140254,2221232013328867]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w16,w375,w3,w4,w25,w42,w109],[w16,w3,w4,w77,w42,w109],[w215,w16,w3,w4,w42,w109],[w3,w4,w236,w2,w25,w42,w109],[w4,w236,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 316 [4989508675452159684,3914160604900033982,3189327451136111595,7148921134031914676,16434448906885072612,4543655613020655540,13460894586389876414,8277427337139501774,7799663443677490682,4488622923432902501,5065411912512857311,12420438514834123948,14127487759147609339,16946164601683987146,16975742576991595308,4463071490109993854,13971325669028913049,1092986158003929578,7714169258283759564,13903706915808175710,12877738242317487932,13974936540538293754,17778175992903997389,1087636013648170061,14318045689141935160,1109792867720345270,14043280335065828657,13450910944171455437,4332018272431681738,12890361221938572062,17433711299206038506,11262929507807373629,14056598544677396331,3899672244252226019,12820256978271878243,3730038112964035046,33244098276924]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w303,w3,w4,w2,w25,w42,w109],[w303,w4,w2,w25,w42,w109],[w3,w4,w293,w25,w42,w109],[w3,w347,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 293 [10491681761820479036,13505093977655467228,18000215741776358507,4340586294826384400,12739188838052313771,3313649730509187738,6803689158281894391,7974571178606538985,14186175460581178041,1923568942841915066,2191878887203094187,16412219521114520636,11461651353562177297,14308940861189069599,7740403933376066019,16411982430379689183,2178649765702212273,16911829978398334571,1742328400184468419,1856573458107991007,14316006852070601695,13527556873618371043,4340004123026635628,16411657675083983646,4338026103738452913,16623879475200699182,2500318801485227185,13165929024943479841,14781112111224043195,14109145292050738386,868257581967328205,7721059523882585259,1019135274366588127,13972052714564820540,3331577148026040803,507264683]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w415,w3,w4,w2,w25,w42,w109],[w3,w4,w416,w2,w25,w42],[w3,w4,w181,w2,w25,w42,w109],[w4,w181,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 340 [11369861574292999740,13167324340593388313,14812637789652694715,14109145292050767065,868257581967328205,2202839225171905707,10586471664880000619,2178649446398716779,4332017808480842690,4333520830423001886,1025883090330757918,16870039102353482722,13308349004510324913,14461597226111514296,15712614513716095155,2191911814254942885,17641742317964271243,16081206932883491133,6822604568776379396,3107099818743442765,12736494911166353322,4201279648866365682,1291124953534616799,4682084054534627858,7794529788767946922,14797892528219688874,15865550626542910157,1126111849300507691,1084983583745941700,6770550618343778468,11821845730666211968,2290429994833547034,18357020961165074203,11609895087901376605,16928081424849166316,4679778967382500801,16879766980601762538,3073094224777749955,234]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w304,w3,w4,w2,w25,w42,w109],[w304,w4,w2,w25,w42,w109],[w3,w4,w358,w25,w42,w109],[w205,w3,w4,w2,w25,w109],[w3,w82,w4,w2,w77,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 300 [10430787472216297706,11605678150123239788,11369685328004438733,909939094495414748,10455554598269686250,6822407040951181070,18055189157963702505,2023476188367022641,1362938263364503007,16887459176297645034,9430275843018368466,11170580267611582711,2281883521957932559,1573127748806839971,11678416480988167695,16924793679296504110,2208400897299359172,15653936177283083761,18105009394715182047,14680521931073692923,5746509693288430518,11943804316699726570,2178650017263934766,4381224864979885707,16116181780665371452,7718259227864462595,16099079640398817822,16769869126132217556,6727686971641161395,18195350854227723743,4889851463324364861,12963000621136282847,15410427207983612392,13175481743616554460,4867632493980763608,16560273164170626527,98101427]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w3,w82,w4,w181,w2,w25,w42],[w3,w4,w181,w2,w25,w42],[w82,w4,w181,w2,w25,w42],[w304,w3,w82,w4,w2,w25,w42],[w304,w82,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 299 [16920127131581542890,1504125261693214225,13400782707706908144,11821696846640622495,16131997158848093690,3020228003211685637,13916507618028885471,15123402721480936976,17451251893586485060,12333852818058159289,11664919703331743922,1271104895911372234,5618277153813040801,2969243940781960098,11808170022403123998,16105326700646424337,3135088195031311365,6770535060792648376,14252251397429787217,3037056111987533989,17359916815708432988,6769665231130952029,11465621400703855265,16913827046444064251,14601200088104740289,1941578844299284133,12839616610495029516,10028023639850033911,18068544994321049778,1576114038560706653,13485148904455272381,11649226903094648311,16293638490126803422,16261660285354756769,1323477910978387443,16868973346818237919,2171273910239772189,15359146]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w3,w82,w4,w2,w358,w25,w42],[w3,w82,w4,w358,w25,w42],[w403,w3,w82,w4,w25,w42],[w3,w82,w4,w2,w25,w81],[w205,w3,w82,w4,w2,w25],[w46,w3,w82,w4,w2,w25,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 322 [2209039667666739114,3448388412662301665,3448405318752554818,2207931357515152818,356996739608068020,1207268363256898730,11888371901896330305,12341527794824782990,11946548653973015547,2209321142660226862,16078679904725365729,5740429957622834725,2207292814102986400,17583447188909498850,2207067356877093380,4472894671524897252,5470266769857528298,1576029684207254523,18425318022321659809,10024643043180630349,12745744997684996686,6812572542070549023,5382271246076129963,11679486600098260139,15154038890677133614,4675099157802458788,18090585847965114017,1057115467647990443,13450860706447404027,12302345214353590970,16316926219586812090,5497879131383329864,2170985864818636351,12817823167232552587,10064290685689020904,43950]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w3,w152,w4,w2,w25,w42],[w152,w4,w2,w25,w42],[w3,w82,w4,w2,w25,w42],[w3,w417,w4,w2,w25,w42,w109],[w418,w3,w4,w2,w25,w42,w109],[w3,w4,w376,w2,w25,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 973) (nx := stop_x_7) (decHints stop_P 348 [4196791555586067980,8164448555492484063,4021960325211508216,12760360995405114142,4158092068280483314,17590650517874848435,5791053100536007245,16769632823434490161,2728971686333361943,16083336193161453048,17590650724033279952,6943974609437825613,9011126934126145841,16226094463278808715,2200886532706946883,1014614936466886156,9118415551284242964,17489776650806513898,1055941026150345266,14201270541026143909,15713334443197709142,14257362626206682540,11586086238400691293,11902628870620439838,3361309208162387774,10432897837360540253,7826052992826153228,12307683421153005818,11369861261565161743,2206985970510785084,8280218303442359705,2184784847634600170,5667582547315020522,138025056081209948,17700236234233598687,2207304441651006781,12011922305413951115,15911467931242498846,16983611528572621772,649393]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13))) ++ ((stop_d_8_14 ++ stop_d_8_15) ++ (stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18))))) ++ ((((stop_d_8_19 ++ stop_d_8_20) ++ (stop_d_8_21 ++ (stop_d_8_22 ++ stop_d_8_23))) ++ ((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28)))) ++ (((stop_d_8_29 ++ stop_d_8_30) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33))) ++ ((stop_d_8_34 ++ stop_d_8_35) ++ (stop_d_8_36 ++ (stop_d_8_37 ++ stop_d_8_38)))))) ++ (((((stop_d_8_39 ++ stop_d_8_40) ++ (stop_d_8_41 ++ stop_d_8_42)) ++ ((stop_d_8_43 ++ stop_d_8_44) ++ (stop_d_8_45 ++ (stop_d_8_46 ++ stop_d_8_47)))) ++ (((stop_d_8_48 ++ stop_d_8_49) ++ (stop_d_8_50 ++ (stop_d_8_51 ++ stop_d_8_52))) ++ ((stop_d_8_53 ++ stop_d_8_54) ++ (stop_d_8_55 ++ (stop_d_8_56 ++ stop_d_8_57))))) ++ ((((stop_d_8_58 ++ stop_d_8_59) ++ (stop_d_8_60 ++ (stop_d_8_61 ++ stop_d_8_62))) ++ ((stop_d_8_63 ++ stop_d_8_64) ++ (stop_d_8_65 ++ (stop_d_8_66 ++ stop_d_8_67)))) ++ (((stop_d_8_68 ++ stop_d_8_69) ++ (stop_d_8_70 ++ (stop_d_8_71 ++ stop_d_8_72))) ++ ((stop_d_8_73 ++ stop_d_8_74) ++ (stop_d_8_75 ++ (stop_d_8_76 ++ stop_d_8_77)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13))) (LevelN_append (LevelN_append stop_l_8_14 stop_l_8_15) (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_19 stop_l_8_20) (LevelN_append stop_l_8_21 (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_29 stop_l_8_30) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33))) (LevelN_append (LevelN_append stop_l_8_34 stop_l_8_35) (LevelN_append stop_l_8_36 (LevelN_append stop_l_8_37 stop_l_8_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_39 stop_l_8_40) (LevelN_append stop_l_8_41 stop_l_8_42)) (LevelN_append (LevelN_append stop_l_8_43 stop_l_8_44) (LevelN_append stop_l_8_45 (LevelN_append stop_l_8_46 stop_l_8_47)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_48 stop_l_8_49) (LevelN_append stop_l_8_50 (LevelN_append stop_l_8_51 stop_l_8_52))) (LevelN_append (LevelN_append stop_l_8_53 stop_l_8_54) (LevelN_append stop_l_8_55 (LevelN_append stop_l_8_56 stop_l_8_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_58 stop_l_8_59) (LevelN_append stop_l_8_60 (LevelN_append stop_l_8_61 stop_l_8_62))) (LevelN_append (LevelN_append stop_l_8_63 stop_l_8_64) (LevelN_append stop_l_8_65 (LevelN_append stop_l_8_66 stop_l_8_67)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_68 stop_l_8_69) (LevelN_append stop_l_8_70 (LevelN_append stop_l_8_71 stop_l_8_72))) (LevelN_append (LevelN_append stop_l_8_73 stop_l_8_74) (LevelN_append stop_l_8_75 (LevelN_append stop_l_8_76 stop_l_8_77)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 340 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w3,w4,w2,w25,w42,w109],[w3,w4,w1,w2,w25,w42,w109],[w4,w1,w2,w25,w42,w109],[w13,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 485 [9153269267060225529,1188875496070278173,1220876186296815547,17838543520836447219,14041130458302975760,17657506659197475347,9203381333674293912,11484706336204087198,17696823897088038031,17542047341900011293,1302405739482509734,16577170916197224722,6129292587476333413,3995219961569227616,18126892783908204341,10310988665580195815,8212524854919793662,1737809471819413279,2279374600853946847,9358376646335197434,16093646193293241331,10322523582621283969,9158626752934592767,18117921912517041658,1809869462396780401,4248899103623385567,13829422092341279263,10511253224995930367,10511135727633239288,2294898455738269947,13804060331030214343,17370148442037055995,15912536832976293648,17564547869486064124,14826922826032484140,9952383026165734141,14014991968225921274,18379033926000570560,12642162772272619504,11670409321175282166,18162913926179782415,2301608582199578608,1099145351385837818,8210484225746387188,9183392484558763471,1799786121019761139,12817118060490062863,8212823591193886967,12817141147278965455,18023365155639783676,16089105338396823401,4680297602030105025,1112940795969467407,8213456802619060479,14947996985393070559,11672221861983265277,13970062685982751759,17499492751624892664,17685624714740109120,13531899376673976264,15149846334954142649,8355242808422944156,2281421602333510108,18166941218163710707,18401586933045187039,3251020037434863560,17713184764921183951,12824878986101878045,3396832476750906105,8356217508935074552,17991069045220144121,2275196845382679837,18239014243277807091,2157754047366488543,17645630770408185646,6781849495240064898,9087691073080522559,18005918037264884191,12822381122728091441,16275923253823928367,18222091522698883579,4576492021919924098,18294148914858632183,1008491715074993955,7968002621321]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w13,w4,w2,w25,w42,w109],[w20,w3,w4,w2,w25,w42,w109],[w3,w4,w2,w15,w25,w42,w109],[w11,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 410 [16118945886911331727,4576496282446459121,17816010456665367538,17518808065559879539,17428771257370763037,17428824034122904055,17455814699317703162,8356217792402829091,18442768167152251359,206939014792416817,12824052380257464817,2283872580210390847,17455814660948210163,4549751900726574883,17883552176238723826,17816109343939157795,16121471319257071409,3312047155122741217,12790273500862668640,1087274926695458299,13996080499103223089,6485992296281201693,10306190488457974028,18433212327498058750,7088595642221780773,1009614607098967603,1359823285726345973,4696677248795749873,3558175699603893745,3310492286476562911,1005729338306466417,7318681390094946604,6127730992550901299,4256710214933427040,17734597343737732917,2158862352238113199,16630582753313873773,14318831695014090994,3311501621367059138,14321485160257549537,13479887193701272502,10370641334202720046,16082967756877776565,2512803133169484834,16630587151372175046,13532678947599350705,13676233376033124623,13478353448175645643,16963668007508011963,3314285299117192591,13478829672798907266,11686261503310356238,13608665380157176684,15905373283130522843,868102617702325435,17992494016213224635,17857299817837828125,13339218696974680109,3183037144135237310,17419725596351097707,16072903672365638189,3200664114913259696,16430026439402679084,9109694826539068912,1021449791513455803,16947940334508174187,3200700799377079988]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w195,w3,w4,w2,w25,w42,w109],[w190,w3,w4,w2,w25,w42,w109],[w290,w3,w4,w2,w25,w42,w109],[w3,w4,w2,w25,w42,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 299 [16412580350619553500,4376157898487836144,15913142526755564558,13911356413170210524,14461270342552634317,2159884137584117936,15000919514124304184,4529563963840424748,17776490800005155644,15861235244719641389,16769772098160614460,17132230308389840595,12821116911416170197,4373890175743421896,14678294154777386766,14802607469864861923,1220773726208749005,903829406833458396,9358295436433001355,16153843217754562038,4385448775764568876,12884010043653697244,2192526432132083190,15269664761819373276,15343132710682870246,16195487152058447574,16867157014346669728,13433291296146206193,15766434959088860075,13675388904745799596,13804732283554416824,16087065805405560315,4470982112935451922,16086968017518518090,16197772335114004290,5659650394122034851,8790902327100301514,17636709659997851567,9731700346150946573,16087073660456410763,16089746146765699138,1006397147086453570,3310358931388292983,1005559518624353476,882295538179804039,126]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w118,w3,w4,w2,w25,w42,w109],[w118,w3,w4,w2,w25,w42],[w3,w4,w2,w17,w25,w42,w109],[w3,w4,w17,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 371 [4818803420106984972,14557091944906825390,14603970816807516838,1129518183268460230,12159095286496618673,2157238106104979339,1139938321485168552,16767440455791095284,16083812171528315073,16767440539241153618,13972614563586941121,14559193014844918944,12736402045329026544,207060995182616776,5971676704806350330,5971680003344379385,12561347798048779772,445285438792370990,15572868755375612639,17299134370409271775,11839930632310546244,16108121887749069916,3904042958466645298,6675850733720724191,7124566566354418268,16108121620595104935,17542047610327246946,16929560823715770315,13478829693246444255,13358485440805256044,18356318311788966635,4990796988475534307,2751122484652163807,13744492718845533804,7740328953858745342,3310397265943421663,7834975191715149014,13478830285423164174,1039411284643876460,13608678350784543675,13790830460902510843,12955657444645387723,13524533639695543227,14894185427277758667,12786528462382215394,14317724635097983822,12816990681121662706,2390841794430377457,16121685136771388127,18320526707454637170,18316948598576616237,17739560382360413229,16424881567872009517,16093382363443493215,16102389549815297650,7132139264534247538,18190847461121253134,16129411149620820963,18140344129194540658,16096704757999011885,4581842386161480322,9430506804927131883,17618890527535502835,12366871478035]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w18,w3,w4,w2,w25,w42,w109],[w16,w3,w4,w25,w42,w109],[w3,w302,w4,w2,w25,w42,w109],[w297,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 356 [13504094015156330171,2192276849630043934,13479550458903096507,12955643434194811853,13901402362453147083,16080416868307880880,12618509882403648401,7980015831529631217,5351084775038528619,1039411284636216816,7722596300905954993,7754754716695007595,3312093421009431340,3200854467863178152,16629966994378861675,17645630246418901499,16999764738690760477,8371618529984033983,7124506791390752244,14035104021697219573,1030623787385484978,12882194352953000671,10583261206702777038,12882179028519964336,16085777246352294598,10583243934345184146,17406408156356264901,14344773078538477085,14109146404744509106,1070843158942233069,14308744961371958332,7884977174946955747,17370168730086919629,10019399264850730000,13074758319611808524,7884444412517232118,15269649748168989758,13972613478667370982,13673463762128393453,4357564627094203848,14322503367473159950,7859052751981104051,1097873138249485677,873289155786576113,10583330741491108620,17856641809347895081,14416830745590853149,12821116911316547250,8277452478835716840,7722665570607167159,12865428283962703469,13972613478635459560,17132228275948934637,903345]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w3,w82,w4,w2,w25,w42,w109],[w3,w82,w4,w2,w25,w42],[w85,w3,w4,w2,w25,w42],[w375,w3,w4,w2,w25,w42,w109],[w46,w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 381 [18066521934776889578,932714447598438701,17590763136751630543,16767440513285435949,7827784786307227841,7830277260599868330,1223516391061125740,13442080006081355403,7124484372068642296,2210285412521815547,13972614563586907787,14559193014844918944,12736402045323062768,3310606282585727176,11736180715172323114,8871527762352070565,16070235448386576863,6655370610562954274,14930241505122790906,18048788993958453472,11736252186464804612,18186343550770161849,6678137716832577325,18040396060534970972,2201041558924135172,15721499650677410908,16077253422882962956,11393536066194373521,2512807462496633567,16083456039920545269,3313913611837554336,16767766859396104631,1056068543082087233,16195140931118146271,1127811664091704481,13900554930761682337,16072397954131806397,16275900191228255906,3311872918309318138,5345223133057950755,9430332866509562591,11736602782328364719,14577742005013482270,14033466864485779424,15054903263080136931,14802713832424542454,15883311951150791789,11496435359782014603,16122356661684759295,7834975190557520386,16081944284044881166,16632047186498472034,4506900558723018177,15883311940335660140,6835354193799965742,8686272546303341]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w410,w3,w4,w2,w25,w42,w109],[w3,w4,w2,w77,w42,w109],[w215,w3,w4,w2,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 340) (nx := stop_x_8) (decHints stop_P 170 [2214438540564242107,13505183041716140868,1223779375713595663,13514137600119283339,17698866051681542027,16627342798326194140,11736593834240109473,12591706179291016300,14476473422458920587,17861503398544729792,16275881638629439261,2512809661523045885,7893471014434319863,16088637837331434349,16089816513966371186,10046806788542623890,4472342576609025804,16217213822412090763,14776575427821501888,14833976246532967438,12321745084842315566,13552139764173300191,16635932204144406014,9430299223237189825,16632236389286030836,1654498289508545]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w25,w42,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 74 [18266326303504990047,15064378060183661718,7781601974726753500,2159914780300724111,17784292410987080886,13767782086202095133,2161058317843942855,1146712332379753527,11519324303606471889,15064390249155184335,12614860581593009372,14828309098924145872,3520]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12388747050914480385
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 58) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_132939__k13

theorem PEqualNP.Outside.V_meta_132939__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12388747050914480385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12388747050914480385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132939__k13.upper, PEqualNP.Outside.V_meta_132939__k13.lower⟩
