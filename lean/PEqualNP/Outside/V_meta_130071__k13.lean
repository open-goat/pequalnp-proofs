import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130071__k13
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
def w17 : Nat := 18374966859414961920
def w18 : Nat := 67555025218437360
def w19 : Nat := 18377781652132396810
def w20 : Nat := 922126094231669964
def w21 : Nat := 12249977906276641280
def w22 : Nat := 14699973487531969536
def w23 : Nat := 57421771435671756
def w24 : Nat := 12252792698994076170
def w25 : Nat := 13889313184910721216
def w26 : Nat := 768438411859724970
def w27 : Nat := 3675217672255110912
def w28 : Nat := 10340422526768811904
def w29 : Nat := 18446462603027742720
def w30 : Nat := 8102099357864587376
def w31 : Nat := 12295014589755599520
def w32 : Nat := 57646071807790284
def w33 : Nat := 17938111029669066992
def w34 : Nat := 11529390970613309440
def w35 : Nat := 6845575888801652480
def w36 : Nat := 14699749187159851008
def w37 : Nat := 868082074056920076
def w38 : Nat := 14178673876263027908
def w39 : Nat := 17294086455919964160
def w40 : Nat := 17654379923751630080
def w41 : Nat := 47851476196393130
def w42 : Nat := 5832250510525092080
def w43 : Nat := 17316604797659443280
def w44 : Nat := 14766740961777025194
def w45 : Nat := 3074316605982386858
def w46 : Nat := 18226121503562281200
def w47 : Nat := 9991810450861984426
def w48 : Nat := 18062524867779689130
def w49 : Nat := 14757170082422194176
def w50 : Nat := 18432387754677305088
def w51 : Nat := 14757170958595522764
def w52 : Nat := 280375465148160
def w53 : Nat := 3674993371882992384
def w54 : Nat := 9982803114166192778
def w55 : Nat := 14915938461998386944
def w56 : Nat := 8138128704647753968
def w57 : Nat := 9151454082924314368
def w58 : Nat := 18374686483949813760
def w59 : Nat := 9259542123273814144
def w60 : Nat := 1080880403494997760
def w61 : Nat := 17872807838624577544
def w62 : Nat := 17940362863843014904
def w63 : Nat := 70079538276137208
def w64 : Nat := 578721382704613384
def w65 : Nat := 18442521884633399280
def w66 : Nat := 14754017507706719424
def w67 : Nat := 2497847057451721386
def w68 : Nat := 9799982325021313024
def w69 : Nat := 8574984534393648896
def w70 : Nat := 13835269164735971328
def w71 : Nat := 3526372316402430192
def w72 : Nat := 14703351238792891404
def w73 : Nat := 5497853135693827148
def w74 : Nat := 6890612572280610720
def w75 : Nat := 14736002834315136128
def w76 : Nat := 17510262536618963712
def w77 : Nat := 17307597460963651632
def w78 : Nat := 13892690936171643084
def w79 : Nat := 14719114078010526788
def w80 : Nat := 17341937932116357290
def w81 : Nat := 11719107999768421026
def w82 : Nat := 14770681912099602672
def w83 : Nat := 14747600663356244138
def w84 : Nat := 54044020174749888
def w85 : Nat := 4539697694678990592
def w86 : Nat := 224300372118528
def w87 : Nat := 18226345803934399728
def w88 : Nat := 11577242446809702570
def w89 : Nat := 3459028397416574976
def w90 : Nat := 216189274838535936
def w91 : Nat := 614750729487779976
def w92 : Nat := 18229710361055785212
def w93 : Nat := 3472539402460262448
def w94 : Nat := 864704322795998208
def w95 : Nat := 18162168529976884236
def w96 : Nat := 38505773387009228
def w97 : Nat := 4391076639198428400
def w98 : Nat := 3526596616774548720
def w99 : Nat := 14757170907055915200
def w100 : Nat := 3742772697473548272
def w101 : Nat := 18442297584261280752
def w102 : Nat := 9836011671804479616
def w103 : Nat := 18374742559042843392
def w104 : Nat := 225176545447116
def w105 : Nat := 1148435428713435120
def w106 : Nat := 18059710075062254240
def w107 : Nat := 765623619142290080
def w108 : Nat := 720586935663331840
def w109 : Nat := 382811809571145040
def w110 : Nat := 9223512776490647552
def w111 : Nat := 17870556004450629632
def w112 : Nat := 17798497310884296448
def w113 : Nat := 10304393179985645312
def w114 : Nat := 9291067801709084912
def w115 : Nat := 9802234159195260936
def w116 : Nat := 9261793957447762056
def w117 : Nat := 5476460711041321984
def w118 : Nat := 12898506148373639936
def w119 : Nat := 18420003542893920160
def w120 : Nat := 5533882482476993740
def w121 : Nat := 45036683478958240
def w122 : Nat := 9280934547926319308
def w123 : Nat := 17050888365133589664
def w124 : Nat := 2350914877601620128
def w125 : Nat := 11595820078744772844
def w126 : Nat := 11538398307309101088
def w127 : Nat := 12259548201515919906
def w128 : Nat := 17365019232399323388
def w129 : Nat := 14123503939001304064
def w130 : Nat := 633891319966337228
def w131 : Nat := 14846905667382070794
def w132 : Nat := 778571665642490574
def w133 : Nat := 12695841072718327856
def w134 : Nat := 14465782733441386688
def w135 : Nat := 10091594850547567628
def w136 : Nat := 11673508357745975808
def w137 : Nat := 13853283838127554624
def w138 : Nat := 3508357643010846896
def w139 : Nat := 14718889485580632064
def w140 : Nat := 904111420840086668
def w141 : Nat := 913681716079365294
def w142 : Nat := 15348501729628968192
def w143 : Nat := 16909585770718358186
def w144 : Nat := 9271364252687040682
def w145 : Nat := 6701458501668986112
def w146 : Nat := 11721359833942368938
def w147 : Nat := 18378344610675883788
def w148 : Nat := 624321024727058602
def w149 : Nat := 15010726603536781392
def w150 : Nat := 15948653659115814912
def w151 : Nat := 12150897202622933152
def w152 : Nat := 9946914504871414282
def w153 : Nat := 18446516410378039536
def w154 : Nat := 14920144093975609344
def w155 : Nat := 11576679488266215592
def w156 : Nat := 18067028536127584954
def w157 : Nat := 759431075163933322
def w158 : Nat := 2450145114836740608
def w159 : Nat := 3688729501932519408
def w160 : Nat := 14142644529479861316
def w161 : Nat := 11683078652985254434
def w162 : Nat := 14753792382700879872
def w163 : Nat := 225125005839552
def w164 : Nat := 2495595223277773474
def w165 : Nat := 14703126886881165312
def w166 : Nat := 224351911726092
def w167 : Nat := 5495601301519879236
def w168 : Nat := 38281180957114504
def w169 : Nat := 4957412933946328268
def w170 : Nat := 18082228416801733360
def w171 : Nat := 17364456273855836410
def w172 : Nat := 16927600444109941482
def w173 : Nat := 4919131752989213764
def w174 : Nat := 18350759642045021866
def w175 : Nat := 18080539541171272426
def w176 : Nat := 18432388630850633676
def w177 : Nat := 18229723555195321596
def w178 : Nat := 18158790778715962368
def w179 : Nat := 18445899635894321148
def w180 : Nat := 70932776479359228
def w181 : Nat := 216176080698999552
def w182 : Nat := 1084258154755919628
def w183 : Nat := 14973571339666640844
def w184 : Nat := 12288259087233755784
def w185 : Nat := 12297827174859843752
def w186 : Nat := 17207388641199713484
def w187 : Nat := 17361588498421825728
def w188 : Nat := 278159262022908
def w189 : Nat := 3689345503322124336
def w190 : Nat := 71777149870080240
def w191 : Nat := 18229445395933298688
def w192 : Nat := 217295366356466940
def w193 : Nat := 71777201409687804
def w194 : Nat := 1085099281151364108
def w195 : Nat := 18374963560880077824
def w196 : Nat := 12249975707253385216
def w197 : Nat := 47851467606458536
def w198 : Nat := 12153711986750433448
def w199 : Nat := 723437050191817258
def w200 : Nat := 18446687779573189836
def w201 : Nat := 1084310931314065164
def w202 : Nat := 18446740762289765628
def w203 : Nat := 1085152263867939900
def w204 : Nat := 18374950366740541440
def w205 : Nat := 18432385332315749580
def w206 : Nat := 14771750688941657340
def w207 : Nat := 18446727516610621680
def w208 : Nat := 264913582878960
def w209 : Nat := 14974412466062085324
def w210 : Nat := 1085086035472220160
def w211 : Nat := 144865785184168618
def w212 : Nat := 18445898553562562304
def w213 : Nat := 217017207094444032
def w214 : Nat := 18446742978492890880
def w215 : Nat := 71776119077928960
def w216 : Nat := 18229722472863562752
def w217 : Nat := 217020505629328128
def w218 : Nat := 14771750482783227084
def w219 : Nat := 17365863605790044400
def w220 : Nat := 18230567980125650172
def w221 : Nat := 18158791861047721212
def w222 : Nat := 71776325236359216
def w223 : Nat := 18446515585744318512
def w224 : Nat := 14974399220382941376
def w225 : Nat := 52982716575792
def w226 : Nat := 18432372086636605632
def w227 : Nat := 14771737443262513392
def w228 : Nat := 14757448241684217084
def w229 : Nat := 17510259238084079616
def w230 : Nat := 17578658688232845552
def w231 : Nat := 3674990073348108288
def w232 : Nat := 14355429974016048
def w233 : Nat := 17578661986767729648
def w234 : Nat := 14974415764596969420
def w235 : Nat := 868926498987248652
def w236 : Nat := 3473172721158008880
def w237 : Nat := 17348130476094714048
def w238 : Nat := 14770906264011328764
def w239 : Nat := 723578337436019370
def w240 : Nat := 18229670572478745804
def w241 : Nat := 18442520853841248000
def w242 : Nat := 3689348595698578176
def w243 : Nat := 1085102528146640640
def w244 : Nat := 3689292520605548544
def w245 : Nat := 17361376567555522560
def w246 : Nat := 3684563524529094400
def w247 : Nat := 17149969068787297792
def w248 : Nat := 17216698429492559872
def w249 : Nat := 18432332555744182272
def w250 : Nat := 14128939181734650
def w251 : Nat := 18084767257870336000
def w252 : Nat := 18445335603609009920
def w253 : Nat := 18070969460667251450
def w254 : Nat := 18440832003980590848
def w255 : Nat := 18446744069414584320
def w256 : Nat := 2459565879863208682
def w257 : Nat := 18440551628515442688
def w258 : Nat := 17362783942439403520
def w259 : Nat := 19215357269263428
def w260 : Nat := 3684544978856094378
def w261 : Nat := 18229723554993205488
def w262 : Nat := 3472328299461538032
def w263 : Nat := 1084258154755133184
def w264 : Nat := 18422724877122972330
def w265 : Nat := 18432388630837264128
def w266 : Nat := 18446687779573137408
def w267 : Nat := 3684544978860568302
def w268 : Nat := 3674993375305596672
def w269 : Nat := 3689292524041469952
def w270 : Nat := 18441940234392235758
def w271 : Nat := 13522808482543872682
def w272 : Nat := 4919131751848363076
def w273 : Nat := 14714384783031402240
def w274 : Nat := 14757395255531667456
def w275 : Nat := 17362485906069516528
def w276 : Nat := 1081144286285725440
def w277 : Nat := 3617008645272435450
def w278 : Nat := 18393901841219077188
def w279 : Nat := 3703760336125357806
def w280 : Nat := 70369817935872250
def w281 : Nat := 18445055228143861760
def w282 : Nat := 13890443500044207300
def w283 : Nat := 1084820013787778574
def w284 : Nat := 66992066674950382
def w285 : Nat := 18441677528422547456
def w286 : Nat := 17357120220604457184
def w287 : Nat := 67253750442421998
def w288 : Nat := 12317044739742297838
def w289 : Nat := 18070914270337433600
def w290 : Nat := 14355223828955136
def w291 : Nat := 18389322083243917056
def w292 : Nat := 18432332555757604044
def w293 : Nat := 6144110851919201348
def w294 : Nat := 3612505045639822074
def w295 : Nat := 18062249259728240640
def w296 : Nat := 3612449855310004224
def w297 : Nat := 19215360700763340
def w298 : Nat := 1084254856221035532
def w299 : Nat := 19215361556401356
def w300 : Nat := 18228593236630335600
def w301 : Nat := 18228593240061835512
def w302 : Nat := 18422724873691472418
def w303 : Nat := 3435973836
def w304 : Nat := 3703760332693857894
def w305 : Nat := 14757395255536141380
def w306 : Nat := 18080263658241916928
def w307 : Nat := 18080521944775524352
def w308 : Nat := 18080521948985223914
def w309 : Nat := 18028527452858022650
def w310 : Nat := 1446781380629626880
def w311 : Nat := 16999681222398115840
def w312 : Nat := 18224093969760451816
def w313 : Nat := 18164420364150832148
def w314 : Nat := 1447059539891649788
def w315 : Nat := 16927342153366634496
def w316 : Nat := 18440833009002938346
def w317 : Nat := 3684563670557982698
def w318 : Nat := 65866149587976426
def w319 : Nat := 16927600440168677376
def w320 : Nat := 1083695196212432650
def w321 : Nat := 18440833004709347328
def w322 : Nat := 1083678660588339200
def w323 : Nat := 18085032171453214960
def w324 : Nat := 1519120449661108224
def w325 : Nat := 1083695153262759680
def w326 : Nat := 18440831999687000064
def w327 : Nat := 18229723550950883328
def w328 : Nat := 216737943969770154
def w329 : Nat := 23736622042119420
def w330 : Nat := 3684563670553788330
def w331 : Nat := 3746713415867891712
def w332 : Nat := 18432107379212156928
def w333 : Nat := 13522808482548329130
def w334 : Nat := 18422724872833597440
def w335 : Nat := 18427509951728167594
def w336 : Nat := 18389322083230547712
def w337 : Nat := 14700029562624999168
def w338 : Nat := 14771750479360622592
def w339 : Nat := 216453157830590208
def w340 : Nat := 18432107379198787584
def w341 : Nat := 17308441679748919296
def w342 : Nat := 1095235627323952896
def w343 : Nat := 17348130476082130944
def w344 : Nat := 6148914326164296960
def w345 : Nat := 3689348599134551808
def w346 : Nat := 1098613327044480768
def w347 : Nat := 18229670572276580352
def w348 : Nat := 1084522862179581696
def w349 : Nat := 17348130682240561392
def w350 : Nat := 6148914618222073088
def w351 : Nat := 1098613378584088320
def w352 : Nat := 281251638476544
def w353 : Nat := 230528006194397184
def w354 : Nat := 3675781725143629824
def w355 : Nat := 14916202341567889152
def w356 : Nat := 14757395255545089228
def w357 : Nat := 14700029559202447104
def w358 : Nat := 14834237924263133184
def w359 : Nat := 1152640029898506240
def w360 : Nat := 18378908608601456640
def w361 : Nat := 15982655830579544064
def w362 : Nat := 18422537230001766400
def w363 : Nat := 3689067270186401706
def w364 : Nat := 14973624112990191360
def w365 : Nat := 57646071794368512
def w366 : Nat := 14738179898266877952
def w367 : Nat := 18441940234387761834
def w368 : Nat := 14738179901698377864
def w369 : Nat := 18445331179792694010
def w370 : Nat := 1083689698654292490
def w371 : Nat := 3689066239394249466
def w372 : Nat := 14974133198698499790
def w373 : Nat := 48038393173158570
def w374 : Nat := 12302426809961480192
def w375 : Nat := 17362220992486637568
def w376 : Nat := 18062525211377072890
def w377 : Nat := 13527612317570695168
def w378 : Nat := 14468034567615334600
def w379 : Nat := 18427528712149794816
def w380 : Nat := 18432332551465992192
def w381 : Nat := 14762199094847864832
def w382 : Nat := 18445331179540377840
def w383 : Nat := 18413117194201202688
def w384 : Nat := 18445896337106989296
def w385 : Nat := 14355228107145216
def w386 : Nat := 18441940230098386944
def w387 : Nat := 17365032426538070256
def w388 : Nat := 18389041707778768896
def w389 : Nat := 3684544975424594466
def w390 : Nat := 3431499912
def w391 : Nat := 4289374890
def w392 : Nat := 3490413338363457648
def w393 : Nat := 4293848814
def w394 : Nat := 1130318569196748
def w395 : Nat := 18070914270350592200
def w396 : Nat := 12659247667880046254
def w397 : Nat := 18446744073692774400
def w398 : Nat := 1446803456761533460
def w399 : Nat := 361695345157406720
def w400 : Nat := 16927623620107173888
def w401 : Nat := 17287893911941607402
def w402 : Nat := 17365598692207165440
def w403 : Nat := 13811061947366031274
def w404 : Nat := 4557361348983324672
def w405 : Nat := 6148820867675914240
def w406 : Nat := 70931694147600384
def w407 : Nat := 18375530908880142336
def w408 : Nat := 71209853409623292
def w409 : Nat := 18205986937392113832
def w410 : Nat := 23736617803207764
def w411 : Nat := 18423855192256458414
def w412 : Nat := 17555773118199538338
def w413 : Nat := 1248904471955963904
def w414 : Nat := 18422818335611355050
def w415 : Nat := 3732415143318664140
def w416 : Nat := 3732358192052305920
def w417 : Nat := 14714104410975436800
def w418 : Nat := 18432388626559008768
def w419 : Nat := 13541967763579255790
def w420 : Nat := 1244138381106221380
def w421 : Nat := 3674937300225884160
def w422 : Nat := 17351508227355635916
def w423 : Nat := 18081665458258246382
def w424 : Nat := 5783836075785211972
def w425 : Nat := 18446743854666153984
def w426 : Nat := 6144129543616877892
def w427 : Nat := 18445899635641872624
def w428 : Nat := 5788339744133107796
def w429 : Nat := 18389041707765399552
def w430 : Nat := 6129680569255133184
def w431 : Nat := 57702365930717184
def w432 : Nat := 14771525306237779968
def w433 : Nat := 14714328711347555328
def w434 : Nat := 1081724828425326336
def w435 : Nat := 12658122850304700330
def w436 : Nat := 17351507351182307328
def w437 : Nat := 17348129651460993024
def w438 : Nat := 18432387750385680384
def w439 : Nat := 3674937300212580096
def w440 : Nat := 14757451549668016128
def w441 : Nat := 1095235627310583552
def w442 : Nat := 14771806773496971264
def w443 : Nat := 14771525302815227904
def w444 : Nat := 18375530908880928768
def w445 : Nat := 18445898553561775872
def w446 : Nat := 18229445395731185664
def w447 : Nat := 287948901443371008
def w448 : Nat := 14770906260587938032
def w449 : Nat := 18445899429735104256
def w450 : Nat := 17294087486712115440
def w451 : Nat := 1098596834370060288
def w452 : Nat := 18446727310452191232
def w453 : Nat := 18446743854666219264
def w454 : Nat := 18432951804129902592
def w455 : Nat := 3674937300212514816
def w456 : Nat := 18216212549936934912
def w457 : Nat := 14973571336431996672
def w458 : Nat := 3458817294405267456
def w459 : Nat := 13902824186733134064
def w460 : Nat := 3472275316744912896
def w461 : Nat := 13889366164393488624
def w462 : Nat := 18388477658312802048
def w463 : Nat := 18429011085735559152
def w464 : Nat := 4539644921342070528
def w465 : Nat := 17307597254817804288
def w466 : Nat := 17524614462114361344
def w467 : Nat := 384213343299502080
def w468 : Nat := 6126302869533818880
def w469 : Nat := 18446479095702163200
def w470 : Nat := 18445336333753450410
def w471 : Nat := 12658210811234942890
def w472 : Nat := 6144110851914727424
def w473 : Nat := 18445896337358647536
def w474 : Nat := 1084254856220246016
def w475 : Nat := 17365019180859715824
def w476 : Nat := 17362485906068730096
def w477 : Nat := 18216212756095365360
def w478 : Nat := 6072070850050544708
def w479 : Nat := 1085102592318504960
def w480 : Nat := 72057589742960640
def w481 : Nat := 14756264943834155208
def w482 : Nat := 3689066235958538802
def w483 : Nat := 18445331175498055680
def w484 : Nat := 18441940233534360780
def w485 : Nat := 22606306706780400
def w486 : Nat := 18429010879589711808
def w487 : Nat := 4557430887737720832
def w488 : Nat := 4340410370284600380
def w489 : Nat := 18378064183671128064
def w490 : Nat := 18443365278771576576
def w491 : Nat := 17578393774649966592
def w492 : Nat := 3530540633703776256
def w493 : Nat := 14974415773995368448
def w494 : Nat := 17197745778192984746
def w495 : Nat := 17197820544983690922
def w496 : Nat := 18446686903399861248
def w497 : Nat := 1138302174930669516
def w498 : Nat := 12320347724212513530
def w499 : Nat := 17364755143450165452
def w500 : Nat := 18084954904991541930
def w501 : Nat := 13522808481403021994
def w502 : Nat := 18229710309516177648
def w503 : Nat := 3472540227093983472
def w504 : Nat := 1084258103216312064
def w505 : Nat := 18216198479838769152
def w506 : Nat := 14973359357260730112
def w507 : Nat := 17307597254805221376
def w508 : Nat := 18229726866412990704
def w509 : Nat := 4554000141936430848
def w510 : Nat := 18158790778514632704
def w511 : Nat := 70932776478572784
def w512 : Nat := 216176080900329216
def w513 : Nat := 14916149565009694464
def w514 : Nat := 13511005056270576
def w515 : Nat := 922126094016970752
def w516 : Nat := 18442240478376099840
def w517 : Nat := 18379188984066604800
def w518 : Nat := 17294102948594384640
def w519 : Nat := 57420895262343168
def w520 : Nat := 14355223815585792
def w521 : Nat := 18215934597048041472
def w522 : Nat := 18216212550151634124
def w523 : Nat := 18216212545910341632
def w524 : Nat := 307375364743889988
def w525 : Nat := 1152657617521213440
def w526 : Nat := 18445242875265067690
def w527 : Nat := 9856278179370010824
def w528 : Nat := 12320347721343959040
def w529 : Nat := 14770680881307451392
def w530 : Nat := 18379189044211875840
def w531 : Nat := 4553983649262010368
def w532 : Nat := 3473119738441433088
def w533 : Nat := 1085367505901322240
def w534 : Nat := 14973571336180334592
def w535 : Nat := 14467963923993233544
def w536 : Nat := 18084954900780810240
def w537 : Nat := 70932570320928972
def w538 : Nat := 6126396328022201600
def w539 : Nat := 13889313185112837324
def w540 : Nat := 17348077699536568512
def w541 : Nat := 14699749187173272780
def w542 : Nat := 18432388845602340864
def w543 : Nat := 18388477864458649392
def w544 : Nat := 14916149568230969088
def w545 : Nat := 14974187289516638208
def w546 : Nat := 3674937296789962752
def w547 : Nat := 14771750698387243008
def w548 : Nat := 3688504376926679856
def w549 : Nat := 868294004923223244
def w550 : Nat := 13889326430589865164
def w551 : Nat := 14699974363705298124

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

def s1_T : Nat := 1781200831592798392
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,32,128,2048,4096]
def s1_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [45024]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 16782920098433788136
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64,128]
def s2_QM : List Nat := [1,2,4,16]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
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
def s3_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 641772739575154920
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128,2048]
def s4_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,4,2,6,3,5,8,7,10,9]]
def s4_d_2 : List (List Nat) := [[w18,w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w8,w4,w2,w17],[w18,w14,w3,w4],[w3,w4,w2,w19],[w18,w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 1) (nx := s4_x_2) (decHints s4_P 2 [37]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 4 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w3,w4,w2,w17],[w14,w3,w4,w2,w17],[w11,w3,w4,w2,w17],[w18,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 13 [2660955645683761]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 18 [262178410574517013,1118]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 12159904539318724800
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,4,3,2,9,10,7,8,5,6]]
def s6_d_2 : List (List Nat) := [[w20,w21,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w21,w22,w4,w2],[w23,w21,w4,w2],[w20,w3,w2,w17],[w24,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 2 [50]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 4 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w21,w4,w2,w17],[w3,w25,w4,w2,w17],[w3,w22,w4,w2,w17],[w23,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 13 [668864677880576]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 4 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 17 [5882142297249822432,1124]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 180146733915832960
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,512]
def s7_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 16383 2 14 16384 16385 268435455 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [53216]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 200976200024851146
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,512]
def s8_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_3 : List (List Nat) := [[w11,w4,w2,w17],[w23,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 623758066183571624
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,32,128,2048]
def s9_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 180366636241439360
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (281470681808895,6,[1,0,3,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (187647121205930,3,[1,3,2],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(281470681808895,6,[1,0,3,2],false),(18446462603027742720,6,[0,1,2,3],false),(12297641735351828480,5,[1,2,3],false),(18374966859414961920,5,[0,1,2,4],false),(225176545447116,4,[0,2,3],false),(17361641481138401520,4,[1,0,3,4],false),(9838263505978427528,3,[2,3,4],false),(12249977906276641280,3,[4,2,1],true),(187647121205930,3,[1,3,2],false),(13889313184910721216,3,[0,3,4],false),(280375465148160,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(2,0,1)]),(4,[(0,0,1)]),(1,[(0,1,2),(3,4,0)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,0,2)]),(3,[(0,1,3)]),(4,[(0,0,2)]),(1,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(3,0,1),(3,3,2)]),(4,[(3,0,1)]),(1,[(2,0,2)]),(4,[(0,0,2),(1,3,1)]),(4,[(0,0,2),(3,3,1)]),(1,[(0,0,2),(3,4,1)]),(1,[(0,0,2)]),(0,[(0,2,3),(3,4,0)]),(3,[(2,1,3)]),(4,[(2,0,2)]),(5,[(2,1,3)]),(4,[(3,0,2)]),(4,[(0,1,2)]),(5,[(2,0,2)]),(4,[(2,1,2)]),(1,[(2,2,3)]),(4,[(0,1,2),(3,3,0)]),(4,[(1,1,2),(0,3,0)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(2,[(0,0,3)]),(2,[(0,2,3),(3,4,1)]),(2,[(0,1,3)]),(2,[(0,1,3),(3,4,2)]),(2,[(0,1,3),(0,0,3)]),(2,[(2,1,3),(3,4,0)]),(2,[(2,1,3)]),(2,[(2,1,3),(0,0,3)]),(2,[(0,2,3)]),(2,[(0,1,2)]),(1,[(2,2,3),(0,0,2)]),(1,[(2,0,2),(2,2,3)]),(1,[(0,1,2)]),(1,[(2,0,2),(1,4,3)]),(1,[(2,1,2)]),(1,[(2,2,3),(2,1,2)]),(1,[(2,2,3),(0,1,2)]),(2,[(0,0,3),(0,2,3)]),(2,[(2,2,3),(0,0,3)]),(2,[(2,2,3),(3,4,0)]),(2,[(2,2,3)]),(1,[(2,1,2),(1,4,3)]),(3,[(2,2,3),(3,2,3)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,9,11,14,15,23,25],[0,1,2,3,4,5,6,8,10,12,13,16,17,18,19,20,21,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,512,2048,16384,32768,8388608,33554432]
def s10_QM : List Nat := [1,2,4,8,16,32,64,256,1024,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 67 67 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[5,11,0,1,4,7,6,2,3,36,12,9,14,15,56,8],[43,37,34,17,19,20,22,39,30,40,58,52,13,67,45,68],[23,16,46,70,38,60,35,18,71,79,42,26,50,73,74,80],[84,86,69,10,72,75,89,96,102,105,134,222,64,76,78,81],[82,87,95,27,111,148,219,44,77,83,61,85,88,91,97,103],[112,135,147,150,153,163,185,192,90,93,28,98,99,101,41,31],[47,106,107,108,109,113,117,118,119,120,121,122,129,130,133,137],[140,143,151,152,155,158,169,176,177,178,187,191,194,203,207,208],[220,236,53,59,92,94,100,104,110,114,115,116,123,124,125,126],[131,136,139,142,144,145,146,154,157,159,166,170,171,172,173,174],[175,179,180,181,182,183,184,193,198,199,201,202,204,206,216,221],[232,237,238,241,62,48,127,128,132,138,141,149,156,160,161,162],[165,167,168,186,188,189,190,196,197,205,209,211,212,214,215,218],[224,231,233,234,235,239,29,54,55,164,195,200,210,213,63,223],[225,228,229,230,240,242,243,318,319,320,491,492,49,51,217,226],[227,245,248,249,250,251,252,253,264,296,328,329,330,331,369,370],[32,466,24,244,246,247,255,259,261,265,266]]
def s10_d_2 : List (List Nat) := [[w26,w27,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3_0 : List (List Nat) := [[w28,w3,w22,w29],[w30,w31,w22,w29],[w32,w3,w33,w17],[w27,w34,w3,w25],[w35,w3,w25,w36],[w32,w37,w35,w3],[w27,w14,w21,w25],[w27,w3,w38,w39],[w27,w3,w25,w40],[w41,w11,w27,w25],[w16,w27,w42,w3],[w27,w3,w25,w43],[w3,w25,w44,w39],[w45,w27,w25,w2],[w3,w25,w46,w17],[w26,w25,w36,w17],[w27,w47,w25,w17],[w26,w27,w25,w2],[w26,w27,w25,w17],[w27,w25,w39,w48],[w26,w27,w3,w25],[w26,w27,w25,w39],[w26,w27,w25],[w26,w25,w49,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 2 [20012]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := [[w26,w27,w25,w49],[w26,w27,w25,w29],[w26,w25,w51,w17],[w52,w26,w53,w25],[w54,w25,w51,w17],[w3,w25,w51,w55],[w32,w26,w37,w17],[w27,w56,w3,w4],[w45,w27,w4,w2],[w26,w27,w25,w4],[w26,w37,w27,w4],[w26,w16,w27,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 2 [7724]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (s10_d_3_0 ++ s10_d_3_1)
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append s10_l_3_0 s10_l_3_1)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 36 = s10_d_3.length := by decide +kernel
def s10_d_4_0 : List (List Nat) := [[w57,w3,w4,w2,w58],[w59,w21,w22,w2,w29],[w59,w21,w4,w39,w29],[w60,w59,w3,w22,w29],[w28,w3,w4,w17,w29],[w3,w4,w61,w17,w29],[w32,w3,w2,w62,w17],[w63,w3,w4,w2,w17],[w32,w64,w3,w2,w17],[w30,w21,w22,w2,w29],[w18,w30,w21,w4,w29],[w30,w3,w22,w65,w29],[w30,w31,w4,w17,w29],[w30,w3,w66,w17,w29],[w67,w4,w33,w17,w29],[w3,w4,w33,w58,w17],[w56,w3,w4,w58,w17],[w32,w68,w3,w2,w17],[w32,w69,w3,w2,w17],[w0,w25,w40,w17,w29],[w11,w0,w70,w17,w29],[w11,w0,w25,w58,w17],[w32,w11,w0,w2,w17],[w0,w21,w70,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 11 [9028675105113648172,637]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w0,w21,w25,w39,w29],[w0,w21,w22,w2,w58],[w71,w0,w21,w2,w29],[w0,w21,w36,w22,w2],[w0,w21,w72,w2,w29],[w32,w0,w21,w2,w17],[w26,w0,w25,w17,w29],[w0,w31,w22,w2,w29],[w73,w21,w4,w39,w29],[w32,w73,w3,w2,w17],[w74,w3,w4,w2,w29],[w34,w3,w25,w49,w17],[w27,w34,w3,w4,w2],[w14,w21,w75,w2,w29],[w14,w31,w4,w39,w29],[w35,w3,w25,w22,w29],[w35,w3,w25,w49,w17],[w35,w3,w25,w4,w58],[w37,w35,w3,w4,w58],[w32,w35,w3,w4,w2],[w14,w21,w70,w4,w29],[w14,w21,w25,w22,w29],[w14,w21,w25,w49,w17],[w14,w21,w4,w76,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 16 [4362909744672329956,794524340116620]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w14,w21,w4,w77,w29],[w27,w14,w21,w4,w2],[w14,w21,w49,w4,w39],[w14,w21,w4,w39,w58],[w20,w14,w21,w4,w29],[w27,w14,w3,w25,w17],[w32,w37,w14,w3,w17],[w27,w14,w3,w4,w39],[w14,w3,w78,w49,w17],[w27,w3,w38,w2,w17],[w3,w38,w49,w39,w17],[w3,w25,w49,w40,w17],[w27,w3,w4,w2,w40],[w11,w25,w79,w17,w29],[w41,w11,w70,w4,w29],[w41,w11,w25,w22,w29],[w41,w11,w25,w49,w17],[w41,w11,w4,w76,w29],[w41,w11,w27,w4,w2],[w41,w11,w49,w4,w39],[w11,w4,w39,w80,w29],[w41,w11,w20,w4,w29],[w11,w67,w25,w17,w29],[w11,w27,w3,w25,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 20 [12957940052478833709,4332729708431264466,141647852047]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := [[w32,w11,w37,w3,w17],[w11,w27,w3,w4,w39],[w27,w42,w3,w4,w2],[w27,w21,w3,w25,w2],[w21,w3,w25,w49,w39],[w81,w21,w4,w39,w29],[w32,w21,w3,w22,w2],[w21,w3,w4,w82,w2],[w3,w25,w49,w43,w17],[w27,w3,w4,w43,w2],[w41,w8,w22,w2,w29],[w41,w8,w4,w39,w29],[w3,w25,w44,w2,w17],[w41,w27,w3,w25,w2],[w41,w3,w25,w49,w39],[w3,w22,w83,w4,w2],[w3,w4,w44,w39,w2],[w26,w4,w80,w2,w29],[w52,w3,w25,w2,w76],[w26,w37,w25,w17,w29],[w45,w25,w49,w2,w17],[w27,w3,w70,w25,w2],[w45,w4,w2,w58,w17],[w52,w45,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 16 [4337233291113205565,16054983092124697359,8713428]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := [[w3,w70,w51,w2,w17],[w84,w27,w3,w25,w2],[w85,w3,w51,w2,w17],[w86,w3,w25,w87,w17],[w71,w3,w25,w36,w17],[w60,w3,w25,w36,w22],[w86,w60,w3,w25,w22],[w26,w25,w22,w17,w29],[w60,w3,w25,w22,w58],[w52,w60,w3,w25,w22],[w88,w3,w25,w22,w29],[w89,w27,w3,w25,w17],[w90,w27,w3,w25,w17],[w27,w3,w25,w39,w2],[w27,w3,w25,w39,w17],[w27,w3,w25,w39],[w18,w27,w3,w25,w2],[w60,w27,w3,w25,w17],[w26,w25,w49,w2,w17],[w25,w49,w39,w48,w17],[w26,w3,w25,w49,w17],[w26,w25,w49,w39,w17],[w26,w25,w49,w17],[w3,w25,w82,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 29 [5833996560491614124,10088614978674753039,6749959869571665773,15129015093038099309,3171021343]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_5 : List (List Nat) := [[w88,w3,w25,w49,w17],[w26,w20,w25,w17,w29],[w91,w26,w25,w17,w29],[w26,w25,w49,w17,w29],[w26,w25,w4,w58,w17],[w52,w26,w25,w4,w17],[w3,w25,w51,w39,w17],[w60,w3,w25,w51,w17],[w3,w25,w51,w92,w17],[w93,w3,w25,w51,w17],[w32,w81,w3,w2,w17],[w32,w94,w3,w2,w17],[w32,w3,w2,w76,w17],[w4,w48,w95,w17,w29],[w26,w37,w4,w58,w17],[w52,w26,w37,w4,w17],[w32,w37,w3,w39,w17],[w32,w37,w60,w3,w17],[w3,w36,w4,w33,w17],[w56,w3,w36,w4,w17],[w32,w67,w3,w2,w17],[w96,w67,w3,w2,w17],[w45,w36,w4,w2,w17],[w86,w45,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_5 : LevelN true s10_T 4 s10_d_4_5 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 14 [14852771507445233999,2269024707544969466,19858175]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_6 : List (List Nat) := [[w97,w3,w4,w17,w29],[w32,w3,w2,w87,w17],[w98,w3,w4,w2,w17],[w3,w4,w2,w46,w17],[w71,w3,w51,w2,w17],[w86,w60,w71,w3,w4],[w71,w3,w99,w2,w17],[w52,w60,w71,w3,w4],[w32,w60,w3,w22,w2],[w31,w36,w22,w4,w2],[w100,w3,w22,w4,w2],[w60,w3,w22,w51,w2],[w3,w22,w4,w2,w101],[w86,w31,w22,w4,w2],[w102,w31,w22,w2,w29],[w27,w47,w4,w2,w17],[w26,w27,w4,w2,w17],[w27,w4,w39,w2,w48],[w26,w27,w3,w4,w2],[w26,w27,w4,w39,w2],[w26,w27,w4,w2],[w27,w24,w3,w4,w2],[w27,w3,w78,w2,w17],[w26,w4,w2,w103,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_6 : LevelN true s10_T 4 s10_d_4_6 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 19 [1102439058106630390,5697605548899107326,949774702043]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_7 : List (List Nat) := [[w20,w3,w2,w103,w17],[w104,w26,w20,w2,w17],[w104,w91,w26,w2,w17],[w104,w102,w31,w2,w17],[w105,w4,w2,w48,w29],[w4,w39,w2,w106,w29],[w52,w26,w60,w4,w2],[w107,w4,w39,w2,w29],[w26,w105,w4,w2,w29],[w52,w108,w26,w4,w2],[w32,w26,w4,w2,w17],[w26,w51,w4,w2,w17],[w52,w26,w53,w4,w2],[w32,w20,w3,w2,w17],[w107,w105,w4,w2,w29],[w109,w105,w4,w2,w29],[w3,w78,w51,w2,w17],[w54,w51,w4,w2,w17],[w3,w51,w4,w55,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_7 : LevelN true s10_T 4 s10_d_4_7 := levelStep_fast (nl := 36) (nx := s10_x_3) (decHints s10_P 7 [8140906399333073695,205]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (((s10_d_4_0 ++ s10_d_4_1) ++ (s10_d_4_2 ++ s10_d_4_3)) ++ ((s10_d_4_4 ++ s10_d_4_5) ++ (s10_d_4_6 ++ s10_d_4_7)))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append (LevelN_append s10_l_4_0 s10_l_4_1) (LevelN_append s10_l_4_2 s10_l_4_3)) (LevelN_append (LevelN_append s10_l_4_4 s10_l_4_5) (LevelN_append s10_l_4_6 s10_l_4_7)))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 187 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w73,w59,w3,w2,w17,w29],[w110,w3,w4,w2,w17,w29],[w57,w3,w4,w2,w17,w29],[w59,w21,w4,w2,w17,w29],[w59,w3,w22,w2,w17,w29],[w59,w3,w4,w39,w17,w29],[w60,w59,w3,w4,w17,w29],[w59,w3,w4,w2,w58,w17],[w18,w3,w4,w62,w17,w29],[w3,w4,w2,w111,w17,w29],[w3,w4,w2,w62,w58,w17],[w3,w4,w2,w112,w17,w29],[w64,w3,w4,w39,w17,w29],[w64,w3,w4,w2,w58,w17],[w113,w3,w4,w2,w17,w29],[w30,w21,w4,w2,w17,w29],[w30,w3,w22,w2,w17,w29],[w30,w3,w4,w17,w65,w29],[w18,w30,w3,w4,w17,w29],[w30,w3,w4,w2,w58,w17],[w0,w3,w4,w33,w17,w29],[w56,w0,w3,w4,w17,w29],[w67,w68,w4,w2,w17,w29],[w68,w3,w4,w33,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 53 [13842795645070918322,3013682811891419332,14616949102713063541,1007978525758291190,1147534107850245009,3395574441616786643,1816196111]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w3,w4,w33,w17,w29],[w56,w68,w3,w4,w17,w29],[w56,w3,w4,w2,w17,w29],[w56,w3,w4,w17,w29],[w68,w3,w25,w2,w17,w29],[w68,w3,w4,w2,w58,w17],[w114,w3,w4,w2,w17,w29],[w69,w3,w25,w2,w17,w29],[w69,w3,w4,w2,w58,w17],[w0,w4,w2,w40,w17,w29],[w11,w0,w25,w17,w29],[w11,w0,w22,w2,w17,w29],[w11,w0,w4,w39,w17,w29],[w11,w0,w4,w2,w58,w17],[w0,w21,w25,w2,w17,w29],[w0,w21,w22,w2,w17,w29],[w0,w21,w22,w2,w29],[w0,w21,w4,w39,w2,w29],[w18,w0,w21,w4,w2,w29],[w0,w21,w4,w2,w58,w17],[w0,w3,w70,w2,w17,w29],[w85,w0,w3,w2,w17,w29],[w0,w3,w25,w39,w17,w29],[w60,w0,w3,w25,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 100 [13399758056323354965,16209879335021117215,15081230462125875037,1376713851858383398,1294386935343898866,17582670536315630013,1102291202566495124,11888975052857815842,17951907899929545140,5282666290443514992,81613583227511026]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w0,w3,w25,w2,w58,w17],[w67,w0,w22,w2,w17,w29],[w71,w0,w3,w2,w17,w29],[w0,w3,w36,w22,w2,w17],[w0,w3,w22,w2,w65,w29],[w60,w0,w3,w22,w2,w29],[w0,w3,w22,w2,w58,w17],[w91,w3,w4,w2,w17,w29],[w26,w0,w4,w2,w17,w29],[w102,w3,w4,w2,w17,w29],[w0,w31,w4,w2,w17,w29],[w0,w3,w66,w2,w17,w29],[w115,w3,w4,w2,w17,w29],[w0,w24,w4,w2,w17,w29],[w0,w3,w72,w2,w17,w29],[w116,w3,w4,w2,w17,w29],[w0,w3,w78,w2,w17,w29],[w32,w0,w3,w2,w17],[w14,w4,w2,w40,w17,w29],[w11,w14,w4,w39,w17,w29],[w11,w14,w4,w2,w58,w17],[w73,w14,w3,w25,w17,w29],[w117,w3,w4,w2,w17,w29],[w3,w118,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 70 [17932805139558765044,14055786437014238372,17695521715046904856,4959923067102712626,7383390210503590764,4823389688111654468,7742344628060278205,1473]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := [[w73,w21,w4,w2,w17,w29],[w73,w3,w25,w2,w17,w29],[w73,w3,w4,w39,w17,w29],[w60,w73,w3,w4,w17,w29],[w73,w3,w4,w2,w58,w17],[w26,w14,w4,w2,w17,w29],[w34,w3,w4,w2,w119,w29],[w35,w34,w3,w4,w2,w29],[w26,w34,w4,w2,w17,w29],[w26,w4,w2,w17,w29],[w120,w3,w4,w2,w17,w29],[w34,w3,w25,w4,w17,w29],[w37,w34,w3,w4,w17,w29],[w34,w3,w49,w4,w2,w17],[w34,w3,w4,w2,w58,w17],[w14,w21,w4,w2,w119,w29],[w14,w31,w4,w2,w17,w29],[w14,w3,w75,w2,w17,w29],[w14,w3,w4,w39,w119,w29],[w14,w3,w4,w2,w58,w119],[w14,w24,w4,w2,w17,w29],[w121,w35,w3,w4,w2,w29],[w35,w14,w21,w4,w2,w29],[w35,w14,w3,w4,w39,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 41 [7722352928831025455,16975951432628973419,15284983127122760491,5722928622532409021,5932069943510482652]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := [[w35,w14,w3,w4,w2,w58],[w122,w3,w4,w2,w17,w29],[w35,w3,w25,w4,w17,w29],[w37,w35,w3,w4,w17,w29],[w35,w3,w22,w4,w2,w29],[w23,w35,w3,w4,w2,w29],[w35,w3,w49,w4,w2,w17],[w35,w3,w4,w39,w2,w29],[w18,w35,w3,w4,w2,w29],[w35,w3,w4,w2,w58,w17],[w35,w3,w4,w2,w58],[w14,w21,w25,w4,w17,w29],[w37,w14,w21,w4,w17,w29],[w14,w21,w22,w4,w2,w29],[w23,w14,w21,w4,w2,w29],[w14,w21,w49,w4,w2,w17],[w14,w21,w4,w39,w2,w29],[w14,w21,w4,w39,w17,w29],[w14,w21,w4,w39,w29],[w18,w14,w21,w4,w2,w29],[w60,w14,w21,w4,w17,w29],[w14,w21,w4,w2,w58,w17],[w37,w14,w3,w25,w17,w29],[w14,w3,w25,w49,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 79 [3402803232994452208,3397736477221675765,18252899044953356421,11742326310812594002,2254349907764596507,12896672185493812469,15348528785137992992,17946604349627175671,409986210448748498,1360624]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := [[w14,w3,w70,w4,w17,w29],[w85,w14,w3,w4,w17,w29],[w14,w3,w25,w22,w17,w29],[w14,w3,w25,w49,w17],[w14,w3,w25,w4,w58,w17],[w94,w14,w3,w4,w17,w29],[w14,w3,w4,w76,w17,w29],[w37,w14,w3,w4,w58,w17],[w3,w4,w123,w2,w17,w29],[w124,w3,w4,w2,w17,w29],[w60,w14,w3,w22,w4,w29],[w125,w3,w4,w2,w17,w29],[w126,w3,w4,w2,w17,w29],[w14,w127,w4,w2,w17,w29],[w14,w3,w4,w128,w17,w29],[w14,w3,w4,w77,w17,w29],[w23,w60,w14,w3,w4,w29],[w27,w14,w3,w4,w2,w17],[w14,w3,w49,w4,w39,w17],[w60,w14,w3,w49,w4,w17],[w14,w3,w4,w39,w65,w29],[w60,w14,w3,w4,w39,w29],[w26,w14,w4,w39,w17,w29],[w20,w14,w3,w4,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 62 [1909334884823404322,1257346360876200753,18050220717013368603,16498954448907990242,14376483011081875292,430729279167279800,1580833507037675055,1012856870381]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := [[w14,w3,w4,w39,w58,w17],[w14,w3,w66,w2,w17,w29],[w14,w3,w78,w4,w17,w29],[w60,w14,w3,w4,w58,w17],[w32,w14,w3,w4,w2,w17],[w3,w129,w4,w2,w17,w29],[w3,w38,w22,w2,w17,w29],[w3,w38,w49,w2,w17],[w3,w38,w4,w39,w17,w29],[w3,w38,w4,w2,w58,w17],[w108,w3,w4,w2,w58,w17],[w11,w26,w4,w2,w17,w29],[w41,w11,w4,w2,w40,w29],[w26,w4,w2,w40,w17,w29],[w3,w25,w4,w40,w17,w29],[w37,w3,w4,w40,w17,w29],[w130,w3,w4,w2,w17,w29],[w3,w49,w4,w2,w40,w17],[w3,w4,w2,w40,w58,w17],[w11,w79,w4,w2,w17,w29],[w11,w4,w43,w2,w17,w29],[w41,w11,w25,w4,w17,w29],[w41,w11,w37,w4,w17,w29],[w41,w11,w22,w4,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 52 [13497118415209546484,9804827882280703223,1395876129731768627,5040291977902158687,9181509211797580587,6855588314027831484,4557994373890093493,2]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := [[w41,w11,w49,w4,w2,w17],[w41,w11,w4,w39,w2,w29],[w41,w11,w4,w39,w29],[w11,w3,w70,w4,w17,w29],[w11,w3,w25,w22,w17,w29],[w11,w3,w25,w49,w17],[w11,w3,w25,w4,w58,w17],[w11,w3,w4,w76,w17,w29],[w11,w37,w3,w4,w58,w17],[w3,w4,w131,w2,w17,w29],[w11,w67,w4,w2,w17,w29],[w132,w3,w4,w2,w17,w29],[w11,w3,w4,w77,w17,w29],[w11,w27,w3,w4,w2,w17],[w11,w3,w49,w4,w39,w17],[w11,w26,w4,w39,w17,w29],[w11,w20,w3,w4,w17,w29],[w11,w3,w4,w39,w58,w17],[w11,w60,w3,w4,w58,w17],[w32,w11,w3,w4,w2,w17],[w67,w21,w4,w2,w17,w29],[w21,w3,w4,w33,w17,w29],[w56,w21,w3,w4,w17,w29],[w3,w133,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 90 [2263916420380442411,18259265517314075542,4895716217465521225,3167355113222959679,13782235256206941969,6690082042025076722,3653614653888689652,9165946192232670898,2356860336987919358,7698538986011516713,12894359954049687485,50]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := [[w26,w21,w4,w2,w17,w29],[w3,w134,w2,w17,w29],[w88,w21,w4,w2,w17,w29],[w135,w3,w4,w2,w17,w29],[w42,w3,w49,w4,w2,w17],[w21,w3,w70,w4,w2,w29],[w21,w3,w25,w22,w2,w29],[w21,w3,w25,w49,w2,w17],[w21,w3,w25,w4,w39,w29],[w136,w3,w4,w2,w17,w29],[w81,w21,w4,w2,w17,w29],[w21,w3,w4,w2,w76,w29],[w37,w21,w3,w4,w39,w29],[w21,w3,w22,w4,w2,w58],[w67,w21,w22,w4,w2,w29],[w71,w21,w3,w4,w2,w29],[w21,w3,w36,w22,w4,w2],[w21,w3,w4,w77,w2,w29],[w27,w21,w3,w4,w2,w17],[w27,w21,w3,w4,w2],[w21,w3,w49,w4,w39,w2],[w18,w21,w3,w49,w4,w2],[w21,w3,w4,w39,w2,w58],[w26,w21,w4,w39,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 84 [815346014395011250,2246064726520214027,11741409047600009469,6657430891245336671,17602706055483856368,7845817324654687380,12632398655943669974,2290639648181234295,6898395308252723188,4951134118809487864,592943]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := [[w20,w21,w3,w4,w2,w29],[w21,w3,w72,w4,w2,w29],[w32,w21,w3,w4,w2,w17],[w3,w137,w4,w2,w17,w29],[w138,w3,w4,w2,w17,w29],[w3,w139,w79,w4,w2,w17],[w3,w25,w79,w2,w17,w29],[w26,w4,w43,w2,w17,w29],[w140,w3,w4,w2,w17,w29],[w3,w25,w4,w43,w17,w29],[w37,w3,w4,w43,w17,w29],[w3,w49,w4,w43,w2,w17],[w41,w8,w4,w2,w17,w29],[w41,w3,w70,w4,w2,w29],[w41,w3,w25,w22,w2,w29],[w41,w3,w25,w49,w2,w17],[w41,w3,w25,w4,w39,w29],[w141,w3,w4,w2,w17,w29],[w41,w3,w4,w2,w76,w29],[w41,w37,w3,w4,w39,w29],[w41,w71,w3,w4,w2,w29],[w41,w3,w36,w22,w4,w2],[w3,w4,w44,w2,w17],[w41,w27,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 83 [18218851891108822319,8901021079581646658,8210954835567574431,17334121259298925355,17455680512226106241,10518226568174573171,4953255199844202527,1006342897157300076,10207759813584150419,5380129943230073485,239660235488196]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := [[w41,w3,w49,w4,w39,w2],[w3,w4,w39,w80,w2,w29],[w41,w26,w4,w39,w2,w29],[w41,w20,w3,w4,w2,w29],[w59,w3,w25,w49,w2,w17],[w3,w4,w142,w2,w17,w29],[w8,w3,w22,w2,w17,w29],[w8,w3,w4,w39,w17,w29],[w8,w3,w4,w2,w58,w17],[w81,w3,w25,w2,w17,w29],[w3,w25,w2,w76,w17,w29],[w37,w3,w25,w39,w17,w29],[w37,w3,w25,w2,w58,w17],[w52,w37,w3,w25,w2,w17],[w45,w25,w4,w2,w17,w29],[w20,w3,w25,w2,w17,w29],[w3,w70,w25,w49,w2,w17],[w70,w4,w143,w2,w17,w29],[w45,w3,w4,w2,w17,w29],[w45,w70,w4,w2,w17,w29],[w45,w4,w2,w17,w29],[w20,w3,w70,w2,w17,w29],[w71,w3,w70,w4,w17,w29],[w3,w70,w4,w2,w58,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 44 [17734921315870918975,10316362180758311448,17832635862703677200,10375138992800554965,10320265395431025426,15288680996]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := [[w52,w3,w70,w4,w2,w17],[w3,w25,w72,w2,w17,w29],[w84,w3,w25,w49,w2,w17],[w144,w3,w4,w2,w17,w29],[w85,w3,w4,w2,w58,w17],[w52,w85,w3,w4,w2,w17],[w67,w3,w25,w2,w17,w29],[w3,w25,w22,w87,w17,w29],[w71,w3,w25,w22,w17,w29],[w3,w25,w36,w22,w2,w17],[w86,w3,w25,w22,w2,w17],[w3,w25,w22,w39,w17,w29],[w60,w3,w25,w22,w17,w29],[w60,w3,w25,w22,w29],[w3,w25,w22,w2,w58,w17],[w52,w3,w25,w22,w2,w17],[w27,w3,w25,w2,w17],[w3,w25,w49,w39,w2,w17],[w3,w25,w49,w39,w17],[w18,w3,w25,w49,w2,w17],[w60,w3,w25,w49,w17],[w26,w25,w4,w2,w17,w29],[w25,w4,w39,w48,w17,w29],[w26,w3,w25,w4,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 120 [17561253578894428703,17527833020249731561,17849568038768917096,139875677514711029,1240443896948824048,17729334146729348147,17754719456483804694,2951661227828215778,17757662532581195423,10880082914413845366,4116118514659949167,1289152366170403091,1293642596643203215,13217950493028981119,2246054816984835058,10941107]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := [[w26,w25,w4,w39,w17,w29],[w26,w25,w4,w17,w29],[w20,w3,w25,w39,w17,w29],[w3,w25,w4,w39,w58,w17],[w52,w3,w25,w4,w39,w17],[w88,w3,w25,w4,w17,w29],[w60,w3,w25,w4,w58,w17],[w52,w60,w3,w25,w4,w17],[w3,w25,w51,w2,w17],[w145,w3,w4,w2,w17,w29],[w81,w3,w4,w39,w17,w29],[w60,w81,w3,w4,w17,w29],[w81,w3,w4,w2,w58,w17],[w146,w3,w4,w2,w17,w29],[w94,w3,w4,w2,w58,w17],[w52,w94,w3,w4,w2,w17],[w52,w37,w3,w4,w2,w147],[w52,w37,w3,w4,w2,w76],[w148,w3,w4,w2,w17,w29],[w3,w4,w2,w76,w58,w17],[w52,w3,w4,w2,w76,w17],[w52,w3,w4,w2,w76],[w26,w37,w4,w2,w17,w29],[w3,w4,w39,w95,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 68 [17490450118880471851,2285843660168702883,17408941569757852347,12397318813787291652,94319378047431535,10349824347390194287,1512206494380063221,15417446385508219231,6662983686413546944,193118822293278]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_13 : List (List Nat) := [[w37,w4,w39,w48,w17,w29],[w26,w37,w3,w4,w17,w29],[w26,w37,w4,w39,w17,w29],[w26,w37,w4,w17,w29],[w37,w3,w4,w39,w58,w17],[w52,w37,w3,w4,w39,w17],[w37,w88,w3,w4,w17,w29],[w37,w60,w3,w4,w58,w17],[w52,w37,w60,w3,w4,w17],[w32,w37,w3,w2,w17],[w3,w22,w4,w33,w17,w29],[w56,w3,w22,w4,w17,w29],[w68,w3,w36,w4,w2,w17],[w67,w3,w36,w4,w2,w17],[w3,w4,w149,w2,w17,w29],[w67,w3,w4,w150,w2,w17],[w67,w3,w4,w2,w58,w17],[w45,w22,w4,w2,w17,w29],[w20,w3,w22,w2,w17,w29],[w3,w70,w4,w87,w17,w29],[w3,w70,w36,w4,w2,w17],[w86,w3,w70,w4,w2,w17],[w3,w36,w4,w2,w87,w17],[w86,w3,w4,w2,w87,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_13 : LevelN true s10_T 5 s10_d_5_13 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 69 [18405945782683480239,1724887385277165319,15489688432244324096,17401668130068168303,2245035686483988352,3815896841925421311,5725440669623958943,718341643122505971,16941121924842360717,8932312202454167967]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_14 : List (List Nat) := [[w151,w3,w4,w2,w17,w29],[w3,w4,w39,w87,w17,w29],[w3,w4,w2,w87,w58,w17],[w52,w3,w4,w2,w87,w17],[w3,w78,w22,w2,w17,w29],[w94,w71,w3,w4,w17,w29],[w94,w3,w36,w4,w2,w17],[w86,w94,w3,w4,w2,w17],[w71,w3,w36,w4,w2,w17],[w86,w71,w3,w4,w2,w17],[w60,w71,w3,w22,w4,w29],[w152,w3,w4,w2,w17,w29],[w71,w3,w4,w2,w17,w153],[w71,w3,w4,w154,w2,w17],[w71,w3,w4,w39,w17,w29],[w60,w71,w3,w4,w17,w29],[w71,w3,w4,w2,w58,w17],[w52,w71,w3,w4,w2,w17],[w32,w3,w22,w2,w17],[w3,w36,w22,w4,w2,w65],[w60,w3,w36,w22,w4,w2],[w3,w22,w51,w2,w17],[w86,w3,w22,w4,w2,w65],[w86,w60,w3,w22,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_14 : LevelN true s10_T 5 s10_d_5_14 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 85 [2353302817113932021,11483289491989984175,7178503569510037090,4321059766768960383,11496115332086940264,6860378433599610723,12751861451054512058,8717578435674223951,12253841173390068379,1110224555922661391,3019079520]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_15 : List (List Nat) := [[w26,w22,w4,w2,w17,w29],[w31,w3,w22,w4,w2,w29],[w31,w22,w4,w2,w29],[w60,w3,w22,w4,w2,w58],[w52,w60,w3,w22,w4,w2],[w88,w3,w22,w4,w2,w29],[w155,w3,w4,w2,w17,w29],[w4,w77,w2,w156,w17,w29],[w157,w3,w4,w2,w17,w29],[w157,w4,w77,w2,w17,w29],[w157,w4,w2,w17,w29],[w23,w88,w3,w4,w2,w29],[w158,w27,w3,w4,w2,w17],[w89,w27,w3,w4,w2,w17],[w90,w27,w3,w4,w2,w17],[w27,w3,w4,w39,w2,w17],[w27,w3,w4,w39,w2],[w18,w27,w3,w4,w2],[w60,w27,w3,w4,w2,w17],[w49,w4,w39,w2,w48,w17],[w26,w3,w49,w4,w2,w17],[w26,w49,w4,w39,w2,w17],[w26,w49,w4,w2,w17],[w31,w3,w49,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_15 : LevelN true s10_T 5 s10_d_5_15 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 102 [97655336911436092,1654542991321526544,3959349385862642447,12745950766245759787,8003165642178483894,6628113751361701540,12640183721009851711,16916996861542238967,9164450079765939184,9580968033424789413,10878075083617499638,11200323581671616299,8010612866401844267,724283896]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_16 : List (List Nat) := [[w31,w49,w4,w2,w17],[w159,w3,w4,w2,w17],[w3,w66,w49,w2,w17],[w24,w3,w49,w4,w2,w17],[w3,w4,w82,w2,w17],[w88,w3,w49,w4,w2,w17],[w3,w78,w49,w2,w17],[w3,w4,w39,w2,w103,w17],[w60,w3,w4,w2,w103,w17],[w104,w26,w4,w39,w2,w17],[w104,w26,w4,w2,w17],[w104,w20,w3,w39,w2,w17],[w104,w20,w3,w2,w17],[w104,w31,w4,w2,w17],[w104,w3,w66,w2,w17],[w26,w4,w39,w2,w17,w29],[w70,w4,w2,w48,w17,w29],[w20,w4,w2,w48,w17,w29],[w60,w4,w39,w2,w48,w29],[w4,w39,w2,w48,w65,w29],[w4,w39,w2,w48,w58,w17],[w3,w160,w4,w2,w17,w29],[w26,w3,w4,w2,w58,w17],[w108,w26,w4,w39,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_16 : LevelN true s10_T 5 s10_d_5_16 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 103 [9334292568936980762,17374501655030325623,1445084350812741463,4247801000611495799,3118665361283565471,16336384928900683343,13375668315021634352,16246726549093553134,3672605993978435505,18059204375884208049,7392366128026]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_17 : List (List Nat) := [[w26,w70,w4,w2,w17,w29],[w26,w20,w4,w2,w17,w29],[w26,w60,w4,w39,w2,w29],[w26,w60,w4,w2,w17,w29],[w26,w4,w39,w2,w65,w29],[w26,w4,w39,w2,w58,w17],[w52,w26,w4,w39,w2,w17],[w91,w26,w4,w2,w17,w29],[w26,w160,w4,w2,w17,w29],[w108,w26,w4,w2,w17,w29],[w26,w4,w2,w58,w17],[w52,w26,w4,w2,w17],[w45,w4,w39,w2,w17,w29],[w161,w3,w4,w2,w17,w29],[w20,w3,w4,w2,w58,w17],[w52,w20,w3,w4,w2,w17],[w60,w3,w4,w39,w2,w58],[w52,w60,w3,w4,w39,w2],[w88,w3,w4,w39,w2,w29],[w31,w3,w4,w39,w2,w29],[w31,w4,w39,w2,w29],[w105,w3,w4,w39,w2,w29],[w105,w3,w4,w2,w29],[w32,w3,w4,w39,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_17 : LevelN true s10_T 5 s10_d_5_17 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 69 [17906078356132014923,7492458744166199210,7778789057130712843,10157510093288586300,9181622440847983097,8846704331633404712,12653696502657972059,18059340978579398362,7778894209053409210,38763510]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_18 : List (List Nat) := [[w3,w51,w4,w39,w2,w17],[w102,w31,w4,w2,w17,w29],[w102,w3,w66,w2,w17,w29],[w3,w162,w66,w2,w17],[w163,w3,w66,w2,w17],[w164,w3,w4,w2,w17,w29],[w3,w165,w72,w4,w2,w17],[w166,w3,w72,w4,w2,w17],[w18,w88,w3,w4,w2,w29],[w167,w3,w4,w2,w17,w29],[w88,w3,w4,w2,w58,w17],[w3,w78,w4,w2,w58,w17],[w52,w3,w78,w4,w2,w17],[w32,w60,w3,w4,w2,w17],[w60,w3,w51,w4,w2,w17],[w3,w51,w4,w2,w92,w17],[w93,w3,w51,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_18 : LevelN true s10_T 5 s10_d_5_18 := levelStep_fast (nl := 187) (nx := s10_x_4) (decHints s10_P 59 [17031610392386510068,11608647016635692463,1382459379275163150,17706597167730753915,7714411035645099834,5084458014121196223,220987868482495]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_d_5 : List (List Nat) := ((((s10_d_5_0 ++ s10_d_5_1) ++ (s10_d_5_2 ++ s10_d_5_3)) ++ ((s10_d_5_4 ++ s10_d_5_5) ++ (s10_d_5_6 ++ (s10_d_5_7 ++ s10_d_5_8)))) ++ (((s10_d_5_9 ++ s10_d_5_10) ++ (s10_d_5_11 ++ (s10_d_5_12 ++ s10_d_5_13))) ++ ((s10_d_5_14 ++ s10_d_5_15) ++ (s10_d_5_16 ++ (s10_d_5_17 ++ s10_d_5_18)))))
set_option maxRecDepth 16384 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) (LevelN_append s10_l_5_2 s10_l_5_3)) (LevelN_append (LevelN_append s10_l_5_4 s10_l_5_5) (LevelN_append s10_l_5_6 (LevelN_append s10_l_5_7 s10_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s10_l_5_9 s10_l_5_10) (LevelN_append s10_l_5_11 (LevelN_append s10_l_5_12 s10_l_5_13))) (LevelN_append (LevelN_append s10_l_5_14 s10_l_5_15) (LevelN_append s10_l_5_16 (LevelN_append s10_l_5_17 s10_l_5_18)))))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 449 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w59,w0,w3,w4,w2,w17,w29],[w59,w3,w4,w2,w17,w29],[w3,w4,w2,w62,w17,w29],[w64,w0,w3,w4,w2,w17,w29],[w64,w3,w4,w2,w17,w29],[w30,w3,w4,w2,w17,w29],[w68,w0,w3,w4,w2,w17,w29],[w68,w3,w4,w2,w17,w29],[w168,w0,w3,w4,w2,w17,w29],[w69,w3,w4,w2,w17,w29],[w11,w0,w4,w2,w17,w29],[w0,w21,w4,w2,w17,w29],[w0,w3,w25,w2,w17,w29],[w0,w3,w22,w2,w17,w29],[w0,w3,w4,w39,w2,w17,w29],[w0,w3,w4,w2,w17,w65,w29],[w18,w0,w3,w4,w2,w17,w29],[w60,w0,w3,w4,w2,w17,w29],[w0,w3,w4,w2,w58,w17],[w11,w14,w4,w2,w17,w29],[w59,w14,w3,w4,w2,w17,w29],[w73,w14,w3,w4,w2,w17,w29],[w73,w3,w4,w2,w17,w29],[w34,w14,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 493 [2030016340962253845,1258905066795715403,3286813727187016588,1032646143286909757,12469997553346294354,1114787724609454607,13021344319323311613,9741549880636415067,5421125407352116600,5412001991753943842,1085618987115745024,2259978307069076661,6985277431884936912,12734134490104115487,2275713237935846592,13190894356070638846,5241548649205972413,3684826514519444230,8685063561484260530,13552161292733598539,3120733000591019569,2517818640591178514,17600421325909908753,13046800723980858564,15141401783998656516,4678597002059955646,3683466549399138078,3418501176821436946,2517823429492680288,3405937348342651885,2314888905038488826,6884636793778343900,10048364402687445792,11190371073201344395,13027153609538481988,2239963487751832564,17714234236943172340,5043238986693935141,14407780400590254019,11282344035360183283,5968781549808604341,17568793272005944561,3386932828207664592,17650967019698545729,5972411300181439206,15282145884480017215,14605537612692145247,2474270234070073906,17295017889406594076,14366220148769589223,4577345517464015857,819556110525467574]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w34,w3,w4,w2,w17,w29],[w14,w3,w4,w2,w17,w119,w29],[w121,w14,w3,w4,w2,w17,w29],[w35,w14,w3,w4,w2,w17,w29],[w35,w3,w4,w2,w17,w29],[w14,w21,w4,w2,w17,w29],[w14,w3,w25,w4,w2,w17,w29],[w14,w3,w25,w4,w17,w29],[w37,w14,w3,w4,w2,w17,w29],[w37,w14,w3,w4,w17,w29],[w14,w3,w22,w4,w2,w17,w29],[w23,w14,w3,w4,w2,w17,w29],[w14,w3,w49,w4,w2,w17],[w14,w3,w4,w39,w2,w17,w29],[w14,w3,w4,w39,w17,w29],[w14,w3,w4,w2,w17,w65,w29],[w18,w14,w3,w4,w2,w17,w29],[w60,w14,w3,w4,w2,w17,w29],[w60,w14,w3,w4,w17,w29],[w14,w3,w4,w2,w58,w17],[w3,w38,w4,w2,w17,w29],[w108,w3,w4,w2,w17,w29],[w11,w3,w4,w2,w17,w19,w29],[w11,w3,w4,w2,w40,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 473 [795152742284760863,4576210861847961355,12728851198711006199,15418831502686799349,14167866569105077682,13111581762185529015,12836844384636433039,13110541665468367861,18401524414798071929,1652943502897024872,666351717196345967,17297304870435996942,6265755173588896568,8572161322615307327,16480628486945831023,18064239732130521521,3723108150737932209,1954880158460671583,18392450953794318107,13326638083522643096,13483588931514473243,14338369517450831028,14226860190152742212,18419525367363189425,18176362002128322504,17354896657364033523,576301370142290134,8363835229790472132,9508306846930664572,5638297020890038186,10342792184504155150,144839216096524987,3816360869233631343,2314902433620284495,17955728097801145695,16785390748585979766,4565401660991161593,323233556366204713,17397132426607536418,5814345371759217558,6073461381607322194,15633606667399459541,7058744388472009295,8631086307427640276,17469359535526508831,17316142033552753718,11459963164173499412,2464965548017038402,4320455661054867443,6120867918052793105,9833907003256583451,6133362929823994135,2978764378604942463,5399832606151013405,1321]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := [[w3,w4,w2,w40,w17,w29],[w41,w11,w4,w2,w17,w29],[w11,w3,w25,w4,w17,w29],[w11,w37,w3,w4,w17,w29],[w11,w3,w22,w4,w2,w17,w29],[w23,w11,w3,w4,w2,w17,w29],[w11,w3,w49,w4,w2,w17],[w11,w3,w4,w39,w2,w17,w29],[w11,w3,w4,w39,w17,w29],[w18,w11,w3,w4,w2,w17,w29],[w11,w60,w3,w4,w17,w29],[w11,w3,w4,w2,w58,w17],[w68,w21,w3,w4,w2,w17,w29],[w169,w3,w4,w2,w17,w29],[w34,w21,w3,w4,w2,w17,w29],[w3,w4,w2,w170,w17,w29],[w108,w21,w3,w4,w2,w17,w29],[w42,w3,w4,w2,w17,w29],[w21,w3,w25,w4,w2,w17,w29],[w37,w21,w3,w4,w2,w17,w29],[w21,w3,w22,w4,w2,w17,w29],[w21,w3,w22,w4,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 525 [17699033464432466767,9172695199834346144,16510232065496956723,1081135187061344369,2782958949793588922,17777026505031969602,5713272886521208663,16459324491309774518,6553077435813534481,9158933108959679009,1950526980163630421,5922851553771854255,1536331431055406364,17372529030502591221,4319857995349867450,15382036417805545985,5938929168591527745,2122340475676216015,11620494238241984881,1461874506351078129,13767955896124513565,6219467790924188440,5787319838643625941,12747766121254961648,6167890434996529142,368531175185825604,5766038379879858795,7740299370822980133,7371625265573392865,20256427766728015,4742822991967352751,16064585189614452587,18144778927937941969,12731874818909995037,2158720350562558473,15789069955898749472,795830695003622363,5909291162464357145,3833691241448803083,2370312934997930293,12733796384953730306,2451559865414176656,11552981492379824,18131415068225013874,12757374061384593437,8065147319264440560,12690580593498446836,134874900397602075,16093320196986625805,14925126128694443777,1287748324719354619,807001003770513840,18282558473897554449,15848176693329759090,17602798741603095007,2614877164]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := [[w23,w21,w3,w4,w2,w29],[w21,w3,w49,w4,w2,w17],[w21,w3,w4,w39,w2,w17,w29],[w21,w3,w4,w39,w2,w29],[w18,w21,w3,w4,w2,w29],[w60,w21,w3,w4,w2,w17,w29],[w21,w3,w4,w2,w58,w17],[w3,w79,w4,w2,w17,w29],[w3,w4,w2,w171,w17,w29],[w3,w4,w43,w2,w17,w29],[w41,w3,w25,w4,w2,w17,w29],[w41,w37,w3,w4,w2,w17,w29],[w41,w3,w22,w4,w2,w29],[w41,w3,w49,w4,w2,w17],[w41,w3,w4,w39,w2,w29],[w59,w3,w25,w4,w2,w17,w29],[w8,w3,w4,w2,w17,w29],[w37,w3,w25,w2,w17,w29],[w3,w70,w25,w4,w2,w17,w29],[w3,w70,w4,w2,w17,w29],[w84,w3,w25,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 493 [4692170866614731952,854294916122021440,17820590540088982847,16073773670719141748,5336288642274182913,1287837207488843534,2159214196072119542,8056079962704521601,5949818715139677703,2159803138661765298,18284501817086677665,16136430428773921053,144678895084410641,6128837122302153183,14416549123059661103,12029314294096667225,17345929573624004699,8020153666915208007,16101762852426413131,4652532806698532113,625734864073820942,2589884200397168414,17836677330205007666,6557411537589178909,1225319059552544181,9831395378619876608,3030678586380161031,16086314568496312553,16091957352925704993,16174826504912410145,17370979646012518418,6338572242848006685,16114475372537384639,16092782183093222177,17843211274694669601,3472357813399577117,17296249253729013249,5310873287946002411,12054617832975113716,11588670551783316986,12222569338873437969,11681759304479580900,16071387959910862093,5989209788855419953,2161375324419329682,3593839646060175203,17357237262781513875,1378718459398026013,1954025163224899328,2157472243489645023,14059663111038562723,12823557049951662643,17419553763677106997,16073904677601678365,2157862066873701185,10444538157859987284,13829426079565037371,4285323556739150783,4746577596493271355,8235200632959932]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := [[w85,w3,w4,w2,w17,w29],[w3,w25,w22,w2,w17,w29],[w3,w25,w49,w2,w17],[w3,w25,w4,w39,w2,w17,w29],[w3,w25,w4,w39,w17,w29],[w18,w3,w25,w4,w2,w17,w29],[w60,w3,w25,w4,w17,w29],[w3,w25,w4,w2,w58,w17],[w52,w3,w25,w4,w2,w17],[w37,w81,w3,w4,w2,w17,w29],[w81,w3,w4,w2,w17,w29],[w94,w3,w4,w2,w17,w29],[w37,w3,w4,w2,w17,w147,w29],[w37,w3,w4,w2,w76,w17,w29],[w3,w4,w2,w76,w17,w29],[w37,w3,w4,w39,w2,w17,w29],[w37,w3,w4,w39,w17,w29],[w18,w37,w3,w4,w2,w17,w29],[w37,w60,w3,w4,w17,w29],[w37,w3,w4,w2,w58,w17],[w52,w37,w3,w4,w2,w17],[w68,w3,w22,w4,w2,w17,w29],[w67,w3,w22,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 512 [3459630060932035105,16256008189341365169,2161094854089907700,12248259457447301011,1384027860395491023,3697982325835821312,7300862490802724339,5899562808337912287,8295061318236708344,10342787852805741329,2157716592729452827,16072844050899016610,7786466595661878081,1111280529501649935,15356707732978998780,16076712803790298609,2602503410543734881,2159988140842725179,17393428985114406819,16088579649983948317,3473327200426392321,17534235131732033840,15356710745286599965,8511229771014814523,7040177633613820720,1262729666957008656,6133426684804805941,1752427424130334977,7052375285953036046,17632469900929146361,8135430537709156084,17757484281780565862,7589092479512667866,9980459005093765599,1974465726558298554,17756495615708840372,7975817079647305772,7052485412651684319,12746649073421866282,54076121605587489,17677132902023586271,13560865947712802845,2161272485182304490,16507107834394426358,17370636384012366768,2158133877067271996,3725973134390310455,135014515019816437,2161166929101971244,12914973203481354194,16102769031974683107,8205378712765843057,17031680954385682360,8205553280319578591,14347900454371061770,18375214138381922783,8205370758977020445,240585493178752511,6124984959034675971,17429277270019768799,2158425796624984093,274568287288668150,7903741416640552432,9358470258727444302,13503704539565964130,16090506468359387972,8583285234748752753,14656660362086609375,2157420175600681439,2160558716921962328,10069323914615626616,700452537120976991]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := [[w67,w3,w4,w2,w17,w29],[w3,w70,w22,w4,w2,w17,w29],[w3,w22,w4,w2,w87,w17,w29],[w3,w4,w2,w87,w17,w29],[w94,w3,w22,w4,w2,w17,w29],[w71,w3,w22,w4,w2,w17,w29],[w71,w3,w4,w2,w17,w29],[w3,w36,w22,w4,w2,w17],[w86,w3,w22,w4,w2,w17],[w3,w22,w4,w39,w2,w17,w29],[w3,w22,w4,w2,w65,w29],[w60,w3,w22,w4,w2,w17,w29],[w60,w3,w22,w4,w2,w29],[w3,w22,w4,w2,w58,w17],[w52,w3,w22,w4,w2,w17],[w127,w3,w4,w2,w17,w29],[w3,w4,w2,w128,w17,w29],[w3,w4,w77,w2,w17,w29],[w23,w60,w3,w4,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 479 [2158733365679786941,9358214535346004888,13533154121266288506,11172600634924447928,17710438488739643871,2157452817352218653,18425888665744039928,3469212015625443613,2563075407923143425,5842629075642765605,5980841943654538741,10511218040547858551,9880322793304617910,14052081486236586463,18127515755148791660,10365348948257786141,12740405379458789932,10345295505129472307,7853067151066914574,2232644250721443692,18383458512036536799,16097635410584395761,7795605095759533953,7389498805297811935,16098903890969600479,2159917883685994369,16098695642022373049,18211650236128818849,16840255647447943709,2962788639187990449,5899547050856059359,16112223561342217397,17533423444836268705,2158227807759452445,11664073647988006872,17364491609032482572,3473120947234368029,10511176900088299745,5899534165226938199,17436281886792945159,17294160192424971037,15644925731607736802,2157534979028557297,3407960339102425477,2157733355524841327,14737878297575935833,2158040699590698888,14413465071753683034,2160807172473587596,16145012455034783370,11664126181805862128,17321091332120113252,6804669804968999453,17347223136360407221,17793737236125059850,1392479878218718709,16640808905713331713,12817028064322723314,2160266604315352564,12683178557979209793,542806972930327475,1153218377059008782,207487671100420575]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := [[w27,w3,w4,w2,w17],[w3,w49,w4,w39,w2,w17],[w3,w49,w4,w2,w17,w65],[w18,w3,w49,w4,w2,w17],[w60,w3,w49,w4,w2,w17],[w3,w4,w2,w103,w17],[w104,w3,w4,w39,w2,w17],[w104,w3,w4,w2,w17,w65],[w104,w18,w3,w4,w2,w17],[w104,w60,w3,w4,w2,w17],[w34,w3,w4,w39,w2,w17,w29],[w4,w39,w2,w48,w17,w29],[w26,w3,w4,w39,w2,w17,w29],[w26,w3,w4,w2,w17,w29],[w26,w4,w39,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 438 [9972812127723303391,12747343851722158559,18142680438462465644,2530454156823449885,17057044300507892668,13483208501281733216,5206120616103632810,873135042200515039,1287901943892656607,2165229523429432823,3725386991613424095,4268239396627668795,16074123184007340458,1661442446682309569,2158316363476739863,5339613405539144540,12284726845947780596,1287766764636289655,2160797493617998504,10096494502347471845,2157524263923421431,1086969670180856220,5629308077755538929,10261282919658094154,16770312062197481951,16837866063867153552,5603005479194806592,17014022918393541097,16247715574996517343,7500880948034516912,4670759616051437928,1374474325727461697,9690453474195634963,8907068992026994811,13236336320407403315,16094481567023870231,13339120249023503297,17344044926121368341,2158547835395635462,11076354731107371853,1123312803422056927,11064575233433083386,16815629503265427935,10889428540734643697,3593768177781176569,635534432638956021,3104659683661729826,13388349574848313643,16124889917684657814,17776286732998647729,15122897461960630171,17537543803175301819,7767616377189291805,11041961099473837931,15933162321469366076,129351344607]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := [[w26,w4,w2,w17,w29],[w3,w70,w4,w39,w2,w17,w29],[w20,w3,w4,w39,w2,w17,w29],[w20,w3,w4,w2,w17,w29],[w60,w3,w4,w39,w2,w17,w29],[w60,w3,w4,w39,w2,w29],[w60,w3,w4,w2,w17,w29],[w3,w4,w39,w2,w65,w29],[w3,w4,w39,w2,w58,w17],[w52,w3,w4,w39,w2,w17],[w31,w3,w4,w2,w17,w29],[w31,w4,w2,w17,w29],[w3,w66,w4,w2,w17,w29],[w3,w66,w2,w17,w29],[w24,w3,w4,w2,w17,w29],[w3,w72,w4,w2,w17,w29],[w3,w4,w39,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 493 [7727646938831708639,13352642870987653369,17321371093205539318,16653741264556738077,17564802375466737451,14928267411142155293,4366588302820030134,7741157767295131452,13627316130216287737,12696205848601042419,4322326245716860403,2451068618636878303,3819949943128908255,2160249093820543923,16085490205186973617,2161362502824476033,12731146155696525820,5818645156058701301,17713184001055646175,4874003316464925,9831445952636236325,16081796889981310391,16275819181354383057,76562362162863886,1010247904856579568,18001414685133326623,13542499201994133021,7629624854920630751,17428663338446250463,54255379655716866,9764914359575752462,17429457862141188775,2158962480919113245,12394048971282970286,2733685794656009984,8684945599995448115,51045098088084319,17350713434244692510,16081807682674895901,51045098088084721,16069218475859556894,18429077249624772001,6502652374753021213,12997143481125045756,8156022452728630032,18019429966251852167,80253298666462237,5881431804769066782,5839817351312048309,17523249903216746517,16164315552196689693,9203088606083061,53584749779191922,17489713624915910128,869722472523665181,17428701876604582670,4746645070430570361,10439361596071350204,12686238420382487186,360447140397529907,1356888199]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := [[w18,w60,w3,w4,w2,w29],[w60,w88,w3,w4,w2,w17,w29],[w88,w3,w4,w2,w17,w29],[w3,w78,w4,w2,w17,w29],[w60,w3,w4,w2,w58,w17],[w52,w60,w3,w4,w2,w17],[w32,w3,w4,w2,w17],[w3,w51,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 449) (nx := s10_x_5) (decHints s10_P 219 [16091366970480516944,2468218135137750001,2589821598561328981,6566971736111308595,9664150570983061639,17776234443048059359,13771442382125632541,6193032383243874783,1383646324008758001,4247201838871705735,17428911994825195999,7367042305746028543,17364463478648009183,2159865108234026793,1054368979645173544,9249001720259866895,12707937760023263111,1148945010427016261,18041946777169431536,2161937894999013405,17762450380229079526,17225692633434810071,4825523643215639599,7323380099470717414,12938742305251102,18023456260745072612,7052579269124698157,12000437128417168235,72866466287713462]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_d_6 : List (List Nat) := (((s10_d_6_0 ++ s10_d_6_1) ++ (s10_d_6_2 ++ s10_d_6_3)) ++ ((s10_d_6_4 ++ s10_d_6_5) ++ (s10_d_6_6 ++ (s10_d_6_7 ++ s10_d_6_8))))
set_option maxRecDepth 16384 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 s10_l_6_1) (LevelN_append s10_l_6_2 s10_l_6_3)) (LevelN_append (LevelN_append s10_l_6_4 s10_l_6_5) (LevelN_append s10_l_6_6 (LevelN_append s10_l_6_7 s10_l_6_8))))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 173 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := [[w0,w3,w4,w2,w17,w29],[w14,w3,w4,w2,w17,w29],[w11,w3,w4,w2,w17,w29],[w21,w3,w4,w2,w17,w29],[w41,w3,w4,w2,w17,w29],[w3,w25,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 173) (nx := s10_x_6) (decHints s10_P 381 [14467766200777695794,12730836892029408445,3594563565101785332,14077728033122350050,17586332553265884734,2179776503248457552,17558192120325416658,10732675848527330577,5208209626594599408,6786028409456568136,12372779263328449311,2180902525427429935,3423570449651391567,14206273102174703177,5905642055875646237,9544522883389524527,7937263264897070212,2030936184006254687,17430323588123008303,5639455965789118211,810005758042063967,12834999438213332403,3278351500385919984,16298793633707226126,15975181839276846290,15799735827906559423,17295299719788292084,166147473432666103,6849422386954178050,9819100691780537866,2315419712046433412,644029731600539502,16173534699667276256,1302886366438239809,17518754330405091615,2241442352867512578,2178721005728129463,11813237999260989759,4350228988381856118,16368609988077051662,7971118586260306162,8025162865268122033]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[w37,w3,w4,w2,w17,w29],[w3,w22,w4,w2,w17,w29],[w23,w3,w4,w2,w17,w29],[w3,w49,w4,w2,w17],[w104,w3,w4,w2,w17],[w3,w4,w39,w2,w17,w29],[w3,w4,w2,w17,w65,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 173) (nx := s10_x_6) (decHints s10_P 393 [17544043443085495749,17316348243408446405,16390434728985128726,18238666949998351089,6860876812919639836,17678587072370167356,18139300004168947395,8031873665306392291,17920437674042403000,12722387910265899986,1799591778979711848,17910732134226000495,14739375005387252723,3485291740303755919,14338369399827435358,18013483805841345734,1009654903018103264,31540854410579343,17347252114585321608,14919125806435273698,7957629682290189157,2175774348577404367,5196958803705152543,6787645027665212275,3596150631930789743,6791959593862228023,18415013213137008099,11468735247992207680,2970672194661752608,8500849893242231887,10319984155629192511,4103688874272699313,13327194112075740303,875943115705039616,10884153518377201888,12749936839724419224,10397387400544306511,6210194577552246175,145451119117467829,1536022125064880654,3488865139059328240,3818983249039864032,18183851390009347841,31674733128289797]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := [[w18,w3,w4,w2,w17,w29],[w60,w3,w4,w2,w17,w29],[w3,w4,w2,w58,w17],[w52,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 173) (nx := s10_x_6) (decHints s10_P 201 [3472522131321921760,9225375375478000368,863296814423476232,16210689314415228719,6268933848824548257,4970225500176900347,16188692205072756234,9941589684338892627,17357042225144509429,17895153679203651504,6426499185030584080,1361688012355483125,896148094988934815,10329869407747172080,17318575738365611807,17703761121700590864,5040888029049385063,4568214903256456820,8502819149577316205,17863659197372346142,14696929915906943145,405265696541163071,26608]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ (s10_d_7_1 ++ s10_d_7_2))
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 (LevelN_append s10_l_7_1 s10_l_7_2))
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 17 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 17) (nx := s10_x_7) (decHints s10_P 44 [15864143530155979308,12480551183570862706,17019371070675881843,17907736499373477709,2016]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 1880844493789993498
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w3,w6],[w172,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w3,w1,w2],[w173,w3,w2],[w3,w25,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 137924843154309610
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(1,[(0,1,2),(1,3,0)]),(1,[(0,1,2)]),(0,[(1,1,2),(2,3,0)]),(0,[(1,0,2),(2,3,1)]),(1,[(3,1,2)]),(0,[(1,0,2)]),(2,[(3,1,2)]),(0,[(3,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,256]
def s12_QM : List Nat := [1,4,16,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,7,9,11,8,3,12,14,16,17,6,15,23,13],[28,4,10,5,29,19,20,21,22]]
def s12_d_3 : List (List Nat) := [[w4,w2,w174,w17],[w4,w175,w17,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [31595]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w3,w4,w177,w17,w65],[w3,w4,w2,w178,w17],[w3,w4,w2,w17,w179],[w180,w3,w4,w2,w17],[w181,w3,w4,w2,w17],[w60,w3,w4,w17,w65],[w3,w66,w2,w17,w65],[w182,w3,w4,w2,w17],[w182,w3,w4,w17,w176],[w182,w3,w4,w17],[w3,w4,w183,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 18 [3125888584029771776,48440859]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 11 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w3,w4,w2,w177,w17],[w3,w4,w2,w17,w176],[w60,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 11) (nx := s12_x_4) (decHints s12_P 66 [4260442495352121095,1459247830306816224,11179535555409196052,96000613933560466,2747774463201970907,8715]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 3 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 3) (nx := s12_x_5) (decHints s12_P 14 [3035619985050832353,9]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 2893606913523066920
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,32]
def s13_QM : List Nat := [1,2,4,16,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,3,2]]
def s13_d_1 : List (List Nat) := [[w0,w14],[w11,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w3,w2],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [4896]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 200413241481364168
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s14_d_3 : List (List Nat) := [[w67,w4,w2,w17],[w3,w4,w87,w17],[w184,w4,w2,w17],[w182,w3,w4,w17],[w23,w53,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 5 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w3,w22,w4,w2,w17],[w3,w4,w2,w17,w176],[w23,w3,w4,w2,w17],[w53,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 10 [439445885728]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 13 [16236657661324563936,1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 182398568089780872
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,128,512]
def s15_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 8191 3 13 8192 67117057 549755813887 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 65303191044489448
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,7],[0,1,2,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,128]
def s16_QM : List Nat := [1,2,4,16,256,512,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [992]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 16764905425042204840
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s17_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [992]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 818895644715208
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(2459565876494606882,5,[2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[1,0,2,3],false),(723401728380766730,4,[1,3,4],false),(47851476196393130,4,[1,2,4],false),(4222189076152335,4,[0,1,4],false),(280375465148160,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,1,3),(2,4,0)]),(0,[(1,1,3)]),(0,[(1,0,1),(2,4,3)]),(1,[(2,1,3)]),(3,[(2,0,2)]),(0,[(1,1,3),(1,4,0)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3),(1,0,1)]),(1,[(1,1,3)]),(1,[(1,1,3),(2,4,2)]),(1,[(0,1,3)]),(0,[(3,1,3)]),(1,[(3,1,2)]),(1,[(3,1,3)]),(1,[(2,1,3),(3,1,3)]),(1,[(1,1,3),(0,4,0)]),(0,[(1,0,3),(2,4,1)]),(2,[(1,1,3),(2,4,2)]),(3,[(1,0,2),(2,3,1)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,0,2),(2,4,1)]),(2,[(1,1,3)]),(3,[(0,0,1)]),(0,[(1,0,2),(1,1,3)]),(3,[(1,0,2),(0,3,1)]),(0,[(1,1,3),(3,0,2)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,3),(1,4,1)]),(0,[(1,1,2)]),(0,[(1,1,3),(0,4,2)]),(0,[(3,1,3),(1,4,0)]),(1,[(1,2,3)]),(0,[(1,2,3),(2,4,0)]),(2,[(3,1,3)]),(0,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(2,4,1)]),(0,[(3,2,3),(1,4,0)]),(1,[(3,2,3)]),(0,[(3,2,3),(1,4,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,11,13,14,15,17],[0,1,2,4,5,8,9,10,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,2048,8192,16384,32768,131072]
def s18_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 51 51 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[4,1,5,2,9,6,10,3,7,0,19,16,17,8,14,24],[12,52,33,51,36,13,11,55,57,58,60,32,20,53,54,56],[28,64,65,71,18,59,29,66,69,72,73,75,76,27,61,62],[63,67,35,39,68,70,23,83,86,34,15,37,99,100,101,41],[42,48,22,30,31,26,74,77,79,80,81,84,85,90,91,92],[93,94,44,43,46,50,25,78,82,87,88,89,95,96,97,98],[38,102,104,106,109,110,111,112,49,40,21,103,105,107,108,113],[114,115,116,117,118,45,119,47,120,121]]
def s18_d_3 : List (List Nat) := [[w185,w186,w2,w29],[w185,w187,w176,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w188,w189,w3,w2,w17],[w188,w190,w3,w4,w2],[w185,w4,w2,w191,w17],[w192,w3,w4,w2,w17],[w188,w185,w4,w2,w17],[w188,w193,w3,w4,w2],[w189,w185,w2,w17,w29],[w194,w185,w4,w17,w29],[w185,w4,w2,w195,w29],[w193,w185,w4,w2,w29],[w196,w185,w4,w2,w29],[w197,w185,w4,w2,w29],[w198,w4,w2,w17,w29],[w199,w2,w176,w29,w200],[w201,w3,w2,w29,w200],[w3,w187,w176,w29,w202],[w185,w2,w176,w29,w200],[w185,w4,w187,w17,w29],[w203,w3,w4,w17,w29],[w185,w4,w2,w204,w29],[w190,w185,w4,w2,w29],[w189,w3,w2,w205,w29],[w189,w3,w206,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 5 [28835081099]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 23 = s18_d_4.length := rfl
def s18_d_5_0 : List (List Nat) := [[w3,w177,w17,w29,w200,w207],[w208,w3,w177,w17,w29,w200],[w3,w187,w177,w17,w29,w200],[w194,w3,w177,w17,w29,w200],[w3,w2,w191,w177,w17,w200],[w188,w3,w2,w177,w17,w200],[w189,w3,w2,w177,w17,w29],[w188,w3,w4,w2,w17,w207],[w190,w3,w4,w2,w177,w29],[w189,w3,w177,w17,w29,w207],[w3,w4,w191,w177,w17,w207],[w188,w3,w4,w177,w17,w207],[w3,w4,w177,w204,w29,w207],[w190,w3,w4,w177,w29,w207],[w3,w209,w2,w177,w17,w29],[w188,w210,w3,w4,w2,w17],[w211,w4,w2,w177,w17,w29],[w3,w4,w2,w177,w212,w29],[w3,w4,w2,w191,w17,w202],[w185,w4,w2,w177,w17,w29],[w188,w3,w4,w2,w17,w202],[w193,w3,w4,w2,w177,w29],[w185,w4,w2,w17,w29,w202],[w185,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 23) (nx := s18_x_4) (decHints s18_P 38 [7738428307036270608,13387843124270293446,16995341198223866044,11599600614669810604]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w189,w3,w2,w17,w29,w202],[w194,w3,w4,w17,w29,w202],[w3,w4,w2,w195,w29,w202],[w193,w3,w4,w2,w29,w202],[w188,w213,w3,w4,w2,w17],[w188,w3,w4,w2,w17,w214],[w188,w215,w3,w4,w2,w17],[w3,w4,w2,w216,w17,w29],[w217,w3,w4,w2,w17,w29],[w3,w218,w2,w177,w17,w29],[w3,w4,w219,w177,w17,w29],[w3,w4,w2,w220,w17,w29],[w3,w4,w2,w221,w17,w29],[w222,w3,w4,w2,w29,w223],[w3,w4,w224,w17,w29,w207],[w190,w16,w3,w4,w29,w207],[w3,w187,w2,w176,w29,w200],[w3,w2,w176,w29,w200,w202],[w225,w3,w2,w176,w29,w200],[w194,w3,w2,w176,w29,w200],[w3,w4,w2,w226,w29,w207],[w3,w4,w2,w226,w29],[w3,w4,w227,w2,w29,w207],[w3,w4,w227,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 23) (nx := s18_x_4) (decHints s18_P 60 [13459886395276967353,3617451305350669762,14297926350908281168,2784269637472672967,5461674700301352603,3827049148]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w189,w3,w2,w17,w29,w200],[w194,w3,w4,w17,w29,w207],[w3,w228,w2,w17,w29,w200],[w208,w194,w3,w4,w17,w29],[w199,w4,w2,w17,w29,w200],[w3,w4,w187,w17,w29,w202],[w185,w4,w2,w17,w29,w200],[w225,w194,w3,w4,w17,w29],[w3,w4,w2,w229,w230,w29],[w185,w4,w2,w17,w29,w207],[w3,w4,w2,w204,w29,w202],[w190,w3,w4,w2,w29,w202],[w189,w3,w4,w2,w204,w29],[w190,w189,w3,w4,w2,w29],[w231,w189,w3,w4,w2,w29],[w232,w189,w3,w4,w2,w29],[w3,w4,w2,w205,w29,w207],[w3,w4,w206,w2,w29,w207],[w3,w4,w206,w2,w29],[w3,w4,w2,w233,w17,w29],[w3,w4,w234,w2,w17,w29],[w235,w3,w4,w2,w17,w29],[w236,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 23) (nx := s18_x_4) (decHints s18_P 56 [15338359407420754326,14618044539870296534,12806207305792273112,5747697239337124406,13599803232160771227,10134626594]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (s18_d_5_0 ++ (s18_d_5_1 ++ s18_d_5_2))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append s18_l_5_0 (LevelN_append s18_l_5_1 s18_l_5_2))
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 71 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w3,w2,w177,w17,w29,w200],[w3,w4,w2,w177,w17,w29,w207],[w3,w4,w177,w17,w29,w207],[w208,w3,w4,w177,w17,w29],[w210,w3,w4,w2,w177,w17,w29],[w3,w4,w2,w177,w17,w179,w29],[w180,w3,w4,w2,w177,w17,w29],[w3,w4,w2,w191,w177,w17,w29],[w3,w4,w2,w177,w17,w29,w202],[w3,w4,w2,w17,w29,w202],[w188,w3,w4,w2,w177,w17,w29],[w188,w3,w4,w2,w17,w29],[w213,w3,w4,w2,w177,w17,w29],[w3,w4,w2,w177,w17,w29,w214],[w215,w3,w4,w2,w177,w17,w29],[w3,w4,w2,w17,w29,w223],[w16,w3,w4,w17,w29,w207],[w182,w3,w4,w2,w17,w29],[w3,w2,w176,w29,w200],[w3,w4,w237,w2,w176,w29],[w182,w3,w4,w2,w176,w29],[w3,w4,w2,w176,w29,w207],[w208,w3,w4,w2,w176,w29],[w53,w3,w4,w2,w29,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 71) (nx := s18_x_5) (decHints s18_P 476 [7187793412663350247,4873057098030262,14610892199298403761,12799697135465886185,6724178899876697711,13903438951432519788,6071897607825800841,15333720238308726725,129215076596134475,13670585812148661053,18428976785142631876,12743984805781223856,12880842706826244564,1120355397480224970,3463550688384621245,12818284585971925794,17657391271802633422,18217673057608479440,2585614692627116289,12270620790057660661,4847000202776350897,5314389260648784675,1245939219804652800,1382900412050317812,884225409604985634,2756451763906460964,17590833601728020084,1015058566163603281,15209521179657760116,16313273856601498702,1382900266023937089,13672120193464542242,1044098879083275812,1879800166274136022,2463208359944668778,1457793914556917286,15451814949841674468,1100600423025099711,3401049173669463616,1488159262741892932,4699869563418]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w210,w53,w3,w4,w2,w29],[w3,w4,w2,w17,w29,w200,w207],[w208,w3,w4,w2,w17,w29,w200],[w3,w4,w187,w2,w17,w29,w200],[w3,w4,w2,w17,w29,w200,w202],[w225,w3,w4,w2,w17,w29,w200],[w194,w3,w4,w2,w17,w29,w200],[w194,w3,w4,w2,w17,w29],[w3,w4,w2,w230,w17,w29],[w24,w4,w2,w17,w29],[w3,w4,w238,w2,w17,w29],[w239,w4,w2,w17,w29],[w3,w4,w2,w240,w17,w29],[w3,w2,w240,w17,w29],[w3,w4,w2,w241,w29],[w3,w4,w2,w17,w29,w207,w202],[w189,w3,w4,w2,w17,w29,w207],[w189,w3,w4,w2,w17,w29],[w3,w4,w2,w204,w29,w207],[w190,w3,w4,w2,w29,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 71) (nx := s18_x_5) (decHints s18_P 395 [7017929089247228995,1624467288567771620,17298521227657150735,8516032477281325360,17633763191634874431,8282417965703622770,2237060924801710877,17426150150800682757,800819747143363970,2182871623031337507,15640594012011715676,6515495947171433880,3613614449729299998,9359186041021927425,7340900808233443358,16152327842672419040,4675320327811898913,137399396828865809,16457351369155930142,16725894990510693968,2181508326851385490,3750977528605508069,16149441968244855123,16743909406474821719,2440984335076171265,2170981671239570478,11743469321871590207,18018333757244828516,1202702690736156594,1378756735636074837,11605510903934202112,4680000940398625012,11210296975644974379,13133664496586214191,7799701515893371889,5065475480924307999,278758]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w190,w3,w4,w2,w29],[w3,w4,w228,w2,w17,w29],[w3,w4,w209,w2,w17,w29],[w242,w3,w4,w2,w17,w29],[w243,w3,w4,w2,w17,w29],[w3,w4,w218,w2,w17,w29],[w3,w4,w2,w219,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 71) (nx := s18_x_5) (decHints s18_P 208 [16264999110579434210,4740817192568429377,2164130844707799526,3612732495305438267,17965128359614263473,2190077376993491280,1167033825213109579,17303518035107075329,3535574272308202899,4550438956632055571,15798373641350148714,5268933594581246492,16577545866337055780,3387253250286030736,1212591795921952301,5919897121621258466,2244087974857777652,16303633382080631105,370139813923472720]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2))
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 51 = s18_d_6.length := by decide +kernel
def s18_d_7_0 : List (List Nat) := [[w3,w4,w2,w177,w17,w29],[w16,w3,w4,w2,w17,w29],[w3,w4,w2,w17,w176,w29],[w3,w4,w2,w176,w29],[w53,w3,w4,w2,w29],[w3,w4,w2,w17,w29,w200],[w244,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 51) (nx := s18_x_6) (decHints s18_P 290 [16248557608673112545,289322789776658691,2649045340730977028,5565881432241554139,8753043258330596701,16154658292228821015,2154716364689771712,16433079597398888462,8302164972187098641,1385104406412687630,3684825079685189937,1015076048888455682,2477228637420724451,16274902067938488801,7090632755641461456,16653772537084718642,1665787417861578261,7197186587076566759,6320353154438783452,18427901795010088733,4014227193024540896,10921483143997520678,3819305153988743543,6548724742377252133,25318809825]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w3,w4,w2,w17,w65,w29],[w18,w3,w4,w2,w17,w29],[w3,w4,w245,w2,w17,w29],[w3,w4,w2,w17,w29,w207],[w208,w3,w4,w2,w17,w29],[w210,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 51) (nx := s18_x_6) (decHints s18_P 393 [2441804771199258159,4902282994811216931,7215063613472711472,3765119252042998558,2468221437852398339,72092228805824992,6980632328654422303,9449083211220537568,16365624624575275038,9380488814100800256,652406771638394910,16280530623596324894,16457353567939916272,16141730097099972176,2184773945101648689,12971977186042296411,9634806382515828357,7857141338134132153,1898862469825621092,7206919603068318239,3770748623219852384,1366313785897661727,16150735167371121632,6557294796622389264,5902059567702737384,17658138893286915072,6072355193725729728,5994099063414937886,239344248077766926,17584446062637551374,4633019850686883952,5765737829125406950,3035141]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_2 : List (List Nat) := [[w3,w4,w2,w17,w29,w214],[w215,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_2 : LevelN true s18_T 7 s18_d_7_2 := levelStep_fast (nl := 51) (nx := s18_x_6) (decHints s18_P 128 [9291687080158738447,9291583725297066795,2536795386976199314,3396011129538236643,1017854499720733492,2369776527625752352,2454216782171941134,3616406044518916366,17488651154533977886,17853428165203143568,2441828755721893074,975509331539]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := (s18_d_7_0 ++ (s18_d_7_1 ++ s18_d_7_2))
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append s18_l_7_0 (LevelN_append s18_l_7_1 s18_l_7_2))
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 15 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 15) (nx := s18_x_7) (decHints s18_P 28 [4335865493049053161,4237522052929669937,34963109823987195]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 138186526921781226
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s19_B s12_B s12_L (by decide +kernel)
def s19_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,24],[0,2,4,12,16,18,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216]
def s19_QM : List Nat := [1,4,16,4096,65536,262144,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [118752]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 200633143806970568
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,9,11,14,15,19,22,23,25],[0,1,2,4,5,8,10,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,512,2048,16384,32768,524288,4194304,8388608,33554432]
def s20_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 17213576778541623520
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,6,[3,0,4,1],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,6,[3,0,4,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,7,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,10,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,128,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,65536,262144,524288,1048576,16777216,268435456]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [118752]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 65564874811961064
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,19,21,22,23],[0,1,2,4,8,12,16,17,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608]
def s22_QM : List Nat := [1,2,4,16,256,4096,65536,131072,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [110560]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 825604383633122
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,5,[0,3,1,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,17],[0,2,3,4,8,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768,131072]
def s23_QM : List Nat := [1,4,8,16,256,4096,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1248]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 7957419012188434030
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64]
def s24_QM : List Nat := [1,16,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 7 5 3 8 4681 32767 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3]]
def s24_d_1 : List (List Nat) := [[w81,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w14,w3,w4],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 1) (nx := s24_x_1) (decHints s24_P 1 [0]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 4 [12801]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 1943895850660535034
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s25_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 182583286043290248
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,25,29),(3,1,9),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,9,11,13,15,19,23,25],[0,1,2,4,5,6,8,10,12,14,16,17,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,512,2048,8192,32768,524288,8388608,33554432]
def s26_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [3552]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 1925881177268951738
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s27_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 2929636260306233512
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s24_B s24_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,128,2048,8192]
def s28_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2016]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 17215272259831787240
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s29_QM : List Nat := [1,2,4,16,256,4096]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [736]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 38465898910623880
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,11,13,15,19,23],[0,1,2,4,5,6,8,9,10,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [8,128,2048,8192,32768,524288,8388608]
def s30_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_4 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 66127833355448042
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s31_QM : List Nat := [1,4,16,256,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_4 : List (List Nat) := [[w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 12306273760625339080
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide +kernel)
def s32_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s32_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 17213583384201326306
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s33_QM : List Nat := [1,4,8,16,256,4096]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 1080317444951510782
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s34_QM : List Nat := [1,256,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 12298392341016521388
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
def s35_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s35_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 786453085251308266
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [2,8,32,64,128,512,2048]
def s36_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 17220338886723170042
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide +kernel)
def s37_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s37_QM : List Nat := [1,4,256,4096]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 15 12 4 16 18764998447377 281474976710655 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := []
def s37_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def stop_T : Nat := 3613613138616707584
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,11,43)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[4,2,3,1,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,9,[4,0,3,2,1],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,2,3,1,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462598732840960,7,[0,2,3,1],false) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,0,3,1,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,7,[4,3,0,2,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,4,0,1,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (5787213827046133840,6,[3,4,1,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,3,1,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1431655765,6,[2,1,4,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,2,3,1],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1085102592318504960,6,[4,0,3,1],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6148820866244280320,5,[2,3,1],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,3,0,2,5],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71777214294589695,6,[4,0,2,1,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,3,4,2],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,3,1,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4222189076152335,5,[4,0,1,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4042322160,5,[3,4,0,1],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361641477096079360,5,[0,3,4,1],false) := mkSlice (w := 36) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71776119077928960,5,[0,2,1,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214277877760,5,[4,0,2,1],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (858993459,5,[0,3,4,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868082074056920076,5,[4,0,3,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,2,3,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71776119061217280,4,[0,2,1],false) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1085086035219578880,4,[0,3,1],false) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4222189075169280,4,[4,0,1],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4222124651642880,4,[0,1,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (281470681808895,5,[3,0,2,1,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,2,4,1,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (252645135,4,[0,4,1,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3435973836,4,[4,3,0,2],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (67555025218437360,4,[4,0,1,5],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,4,1,5],false) := mkSlice (w := 12) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (264913582878960,4,[3,0,1,5],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (14757170082422194176,4,[5,3,0,2],true) := mkSlice (w := 18) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,3,1,5],false) := mkSlice (w := 20) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (280375465148160,4,[0,2,1,5],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (4294901760,4,[0,2,1,3],false) := mkSlice (w := 16) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (6124988953138320640,4,[2,4,1,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1431633920,3,[2,1,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (868068828377776128,3,[5,3,0],true) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (5787125522518507520,3,[3,1,5],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (5764695485306654720,3,[4,1,5],false) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (263882790727680,3,[0,1,5],false) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (67553994426286080,3,[0,1,5],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (4919056694140731392,3,[5,3,2],true) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[4,2,3,1,5],false),(18446744069414584320,9,[4,0,3,2,1],false),(18446462603027742720,8,[0,2,3,1,5],false),(18446462598732840960,7,[0,2,3,1],false),(1085102592571150095,7,[4,0,3,1,5],false),(4294967295,7,[4,3,0,2,1],false),(17361641481138401520,7,[3,4,0,1,5],false),(5787213827046133840,6,[3,4,1,5],false),(6148820867675914240,6,[2,3,1,5],false),(1431655765,6,[2,1,4,3],false),(6148914689804861440,6,[4,2,3,1],false),(1085102592318504960,6,[4,0,3,1],false),(6148820866244280320,5,[2,3,1],false),(14757395258967641292,6,[4,3,0,2,5],false),(71777214294589695,6,[4,0,2,1,5],false),(3689348813882916864,5,[0,3,4,2],false),(1085086035472220160,5,[0,3,1,5],false),(4222189076152335,5,[4,0,1,5],false),(4042322160,5,[3,4,0,1],false),(17361641477096079360,5,[0,3,4,1],false),(71776119077928960,5,[0,2,1,5],false),(71777214277877760,5,[4,0,2,1],false),(858993459,5,[0,3,4,2],false),(868082074056920076,5,[4,0,3,5],false),(4919131752989213764,5,[4,2,3,5],false),(71776119061217280,4,[0,2,1],false),(1085086035219578880,4,[0,3,1],false),(4222189075169280,4,[4,0,1],false),(4222124651642880,4,[0,1,5],false),(3472328295419215872,4,[0,3,4],false),(808464432,4,[0,3,4],false),(1347440720,4,[1,3,4],false),(281470681808895,5,[3,0,2,1,5],false),(18374966859414961920,5,[0,2,4,1,5],false),(252645135,4,[0,4,1,3],false),(3435973836,4,[4,3,0,2],false),(67555025218437360,4,[4,0,1,5],false),(17294086455919964160,4,[0,4,1,5],false),(264913582878960,4,[3,0,1,5],false),(14757170082422194176,4,[5,3,0,2],true),(17361376567555522560,4,[0,3,1,5],false),(280375465148160,4,[0,2,1,5],false),(4294901760,4,[0,2,1,3],false),(6124988953138320640,4,[2,4,1,5],false),(1431633920,3,[2,1,3],false),(868068828377776128,3,[5,3,0],true),(202116108,3,[0,4,3],false),(5787125522518507520,3,[3,1,5],false),(5764695485306654720,3,[4,1,5],false),(263882790727680,3,[0,1,5],false),(1145324612,3,[2,4,3],false),(67553994426286080,3,[0,1,5],false),(4919056694140731392,3,[5,3,2],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(0,[(0,1,3)]),(23,[(2,1,3)]),(0,[(0,1,3),(2,5,4)]),(0,[(0,1,3),(1,5,2)]),(0,[(0,3,4),(0,1,3)]),(0,[(3,2,3),(0,5,1)]),(0,[(0,1,3),(2,5,2)]),(0,[(0,1,3),(0,5,0)]),(4,[(0,0,1)]),(12,[(0,0,2)]),(23,[(0,0,1)]),(4,[(0,0,1),(1,5,2)]),(12,[(0,0,2),(1,3,1)]),(8,[(0,0,2)]),(3,[(1,0,2),(2,4,3)]),(12,[(2,1,2)]),(23,[(0,0,1),(1,4,2)]),(28,[(0,1,2)]),(11,[(1,1,2),(0,4,0)]),(28,[(0,0,2)]),(11,[(0,0,1),(1,4,2)]),(4,[(0,0,1),(0,1,4)]),(0,[(0,3,4)]),(0,[(0,1,3),(3,5,2)]),(1,[(1,3,4)]),(2,[(1,1,3)]),(3,[(1,1,3)]),(7,[(2,0,2)]),(0,[(0,1,3),(3,5,0)]),(1,[(0,3,4)]),(1,[(2,2,3),(3,5,0)]),(1,[(2,2,3)]),(0,[(3,1,2)]),(2,[(2,1,3)]),(0,[(2,0,2),(0,3,4)]),(0,[(0,1,2)]),(1,[(0,2,3)]),(3,[(1,1,3),(2,4,2)]),(7,[(0,0,1)]),(1,[(1,3,4),(2,5,2)]),(0,[(0,0,2)]),(0,[(2,0,2),(3,5,0)]),(1,[(0,0,2),(1,5,1)]),(2,[(1,0,2)]),(3,[(1,0,2)]),(5,[(0,0,1),(1,5,2)]),(0,[(2,0,2)]),(2,[(3,1,3)]),(23,[(2,0,2)]),(1,[(3,3,4)]),(1,[(2,0,2),(3,3,4)]),(36,[(1,1,2)]),(36,[(3,1,2)]),(0,[(2,1,3)]),(0,[(2,1,3),(3,5,2)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(1,[(3,2,4)]),(2,[(3,2,3)]),(0,[(2,2,3)]),(0,[(0,0,2),(0,5,3)]),(0,[(0,2,3),(3,5,0)]),(1,[(0,2,4),(3,5,0)]),(24,[(2,0,2)]),(12,[(0,1,2)]),(7,[(0,0,2),(3,4,1)]),(0,[(1,2,3)]),(1,[(1,2,4)]),(2,[(1,2,3)]),(2,[(0,3,4),(1,2,3)]),(0,[(0,2,3),(1,2,3)]),(1,[(1,2,4),(2,5,3)]),(3,[(1,2,3)]),(0,[(2,0,3)]),(1,[(2,0,4)]),(2,[(0,3,4),(3,2,3)]),(0,[(2,0,3),(0,2,3)]),(0,[(0,3,4),(0,2,3)]),(1,[(0,2,4)]),(0,[(3,1,4),(0,2,3)]),(0,[(0,0,3)]),(1,[(1,3,4),(2,2,4)]),(1,[(0,2,3),(1,5,4)]),(1,[(2,2,4),(1,2,4)]),(1,[(2,2,4),(2,0,4)]),(1,[(2,2,4)]),(0,[(0,3,4),(1,2,3),(3,1,2)]),(24,[(3,1,2)]),(2,[(1,2,3),(2,5,1)]),(0,[(0,3,4),(0,0,2)]),(0,[(1,2,3),(0,1,2)]),(9,[(0,0,3)]),(0,[(1,2,3),(3,1,2)]),(11,[(1,1,2),(3,4,3)]),(14,[(3,1,3)]),(11,[(1,2,3)]),(0,[(1,2,3),(0,5,1)]),(1,[(1,2,4),(0,5,3)]),(3,[(1,2,3),(2,4,1)]),(0,[(1,2,3),(0,0,2)]),(0,[(0,0,2),(3,5,3)]),(1,[(0,0,2),(3,5,4)]),(3,[(3,2,3)]),(9,[(0,2,3)]),(0,[(1,2,3),(0,5,0)]),(2,[(3,2,3),(1,5,1)]),(0,[(3,2,3),(3,5,0)]),(0,[(3,2,3),(1,5,1)]),(1,[(3,2,4),(1,5,3)]),(3,[(3,2,3),(1,4,1)]),(2,[(3,2,3),(1,5,2)]),(3,[(3,2,3),(1,4,2)]),(8,[(1,1,2)]),(8,[(3,1,2),(1,4,1)]),(12,[(1,1,2)]),(12,[(3,1,2),(1,3,1)]),(24,[(1,0,2),(3,1,2)]),(0,[(3,2,3),(3,5,1)]),(9,[(2,1,3),(3,4,0)]),(8,[(3,1,2),(3,4,0)]),(0,[(3,2,3),(0,5,0)]),(1,[(3,2,4),(2,2,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(0,3,4),(3,2,3)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(0,1,2),(3,2,3)]),(0,[(0,1,2),(3,2,3)]),(0,[(3,1,2),(3,2,3)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,2,3)]),(0,[(0,0,2),(3,2,3)]),(2,[(1,0,2),(1,5,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,3),(0,0,3)]),(0,[(2,0,3),(1,5,2)]),(1,[(2,0,4),(1,5,2)]),(1,[(1,3,4),(1,2,4)]),(1,[(2,0,4),(1,2,4)]),(0,[(0,0,3),(3,5,1)]),(0,[(0,0,3),(1,5,2)]),(0,[(0,0,3),(3,5,2)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(0,3,4),(0,1,2)]),(0,[(0,0,3),(2,1,2)]),(0,[(0,0,3),(3,1,2)]),(0,[(3,1,4),(0,0,3)]),(0,[(2,0,3),(3,5,2)]),(1,[(2,0,4),(3,5,2)]),(3,[(2,2,3)]),(5,[(2,0,1)]),(9,[(2,2,3)]),(1,[(2,0,4),(2,5,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,2),(2,0,3)]),(7,[(2,1,2)]),(0,[(2,0,3),(3,1,2)]),(0,[(2,0,2),(2,0,3)]),(3,[(1,1,3),(1,2,3)]),(9,[(0,2,3),(3,4,1)]),(3,[(2,1,3)]),(0,[(0,3,4),(0,0,1)]),(3,[(1,0,2),(1,2,3)]),(9,[(2,2,3),(3,4,0)]),(14,[(1,1,3)]),(0,[(0,1,2),(3,5,0)]),(8,[(0,0,1)]),(0,[(0,3,4),(2,1,2)]),(0,[(2,1,2),(3,5,0)]),(0,[(0,3,4),(3,1,2)]),(0,[(0,0,1),(1,5,2)]),(3,[(1,1,2)]),(0,[(0,0,1),(3,5,2)]),(0,[(2,0,2),(0,3,4),(0,0,1)]),(2,[(1,0,2),(3,5,3)]),(3,[(1,0,2),(3,4,3)]),(8,[(3,1,2)]),(14,[(0,1,4),(0,5,3)]),(21,[(3,1,3),(2,1,3)]),(14,[(0,3,4),(3,5,1)]),(0,[(0,3,4),(0,0,2),(3,2,3)]),(14,[(0,3,4),(1,1,3)]),(8,[(3,1,2),(0,2,3)]),(14,[(3,1,3),(0,3,4)]),(0,[(0,3,4),(0,0,2),(2,1,2)]),(2,[(1,0,1)]),(10,[(3,1,3)]),(12,[(1,1,2),(0,3,0)]),(21,[(1,1,3)]),(12,[(3,0,1),(1,1,2)]),(24,[(2,1,3),(2,0,2)]),(7,[(0,0,1),(3,4,2)]),(0,[(2,0,2),(0,3,4),(0,0,2)]),(2,[(0,3,4),(0,1,2),(3,0,3)]),(24,[(2,0,2),(3,4,1)]),(0,[(2,0,2),(3,5,1)]),(23,[(2,1,3),(0,0,1)]),(12,[(2,0,2),(0,3,1)]),(24,[(0,1,2)]),(1,[(1,2,3)]),(0,[(2,1,2)]),(11,[(0,1,3)]),(0,[(2,1,2),(3,5,3)]),(0,[(0,0,1),(3,5,3)]),(0,[(2,0,2),(0,0,1)]),(3,[(1,0,2),(1,4,3)]),(3,[(1,0,2),(0,4,3)]),(14,[(0,1,3)]),(12,[(3,1,2)]),(14,[(3,1,3),(3,5,4)]),(14,[(2,1,3),(3,5,4)]),(14,[(2,1,3)]),(7,[(2,1,2),(0,4,0)]),(0,[(0,0,2),(2,1,2)]),(27,[(0,0,1)]),(14,[(0,1,4),(3,5,3)]),(0,[(0,0,2),(3,5,4)]),(0,[(2,0,2),(3,5,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,14,15,17,18,19,22,28,41,45,49,50,53,60],[1,3,5,6,7,8,10,12,16,20,24,26,33,37,43,51])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,8192,16384,32768,131072,262144,524288,4194304,268435456,2199023255552,35184372088832,562949953421312,1125899906842624,9007199254740992,1152921504606846976]
def stop_QM : List Nat := [2,8,32,64,128,256,1024,4096,65536,1048576,16777216,67108864,8589934592,137438953472,8796093022208,2251799813685248]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 272 272 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[15,18,11,13,14,17,20,25,4,21,6,23,7,3,29,5],[9,16,27,28,24,2,22,31,12,1,8,36,26,0,34,125],[35,37,156,42,144,43,70,19,41,32,30,39,33,51,98,40],[38,205,48,50,47,52,153,46,101,204,44,151,79,120,213,116],[49,111,167,121,217,45,67,259,114,91,10,203,68,229,88,155],[185,140,128,293,320,97,108,333,142,87,292,302,309,318,321,340],[472,137,158,159,177,109,119,277,282,304,306,338,353,354,439,477],[78,58,93,272,275,278,280,287,288,291,305,307,310,319,324,332],[341,379,408,447,468,481,75,273,274,279,283,284,285,286,294,295],[311,312,313,316,325,329,330,331,337,350,352,360,378,438,443,450],[84,112,99,276,281,297,303,104,308,314,315,322,323,326,327,335],[336,162,339,345,383,387,392,395,424,427,428,430,437,442,445,446],[449,454,455,475,478,480,525,528,558,573,669,95,138,170,133,289],[290,300,317,334,342,344,349,351,355,356,358,359,361,365,367,373],[381,382,389,393,394,396,397,400,406,407,409,416,419,429,440,441],[444,448,456,470,476,520,557,184,141,168,73,296,301,328,117,164],[212,346,348,216,357,362,364,366,368,369,372]]
def stop_d_3 : List (List Nat) := [[w246,w244,w172,w2],[w246,w4,w172,w245],[w247,w248,w15,w249],[w250,w1,w251,w17],[w1,w15,w249,w252],[w1,w253,w17,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [287]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 6 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w4,w172,w191,w254,w255],[w256,w4,w2,w17,w257],[w246,w4,w172,w2,w29],[w4,w172,w258,w254,w255],[w3,w4,w128,w249,w214],[w259,w260,w261,w17,w29],[w259,w262,w260,w17,w29],[w263,w4,w264,w265,w266],[w259,w260,w2,w265,w29],[w267,w2,w264,w265,w29],[w259,w2,w264,w265,w266],[w268,w269,w2,w264,w270],[w259,w268,w269,w2,w264],[w268,w269,w271,w2,w270],[w268,w269,w272,w271,w2],[w259,w268,w260,w2,w29],[w259,w260,w269,w2,w17],[w260,w269,w272,w2,w17],[w267,w269,w271,w2,w17],[w3,w273,w274,w4,w275],[w215,w276,w277,w3,w4],[w259,w260,w2,w17,w29],[w260,w2,w17,w278,w29],[w279,w2,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 2 [12908607]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w259,w260,w2,w17,w266],[w259,w279,w2,w17,w29],[w260,w279,w2,w17,w29],[w280,w260,w4,w2,w29],[w260,w4,w2,w17,w281],[w260,w282,w2,w17,w29],[w259,w267,w2,w17,w29],[w283,w267,w17,w264,w29],[w284,w267,w2,w264,w29],[w267,w2,w17,w264,w285],[w284,w274,w286,w264,w29],[w274,w286,w17,w264,w285],[w287,w15,w17,w249,w29],[w215,w1,w15,w17,w249],[w288,w15,w17,w249,w29],[w247,w1,w15,w249,w29],[w284,w1,w15,w249,w29],[w248,w1,w15,w17,w249],[w1,w289,w15,w17,w29],[w250,w1,w15,w17,w29],[w1,w251,w15,w17,w249],[w290,w1,w15,w17,w249],[w3,w247,w248,w2,w249],[w3,w4,w2,w249,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 10 [16073080976727342415,18171905716696379888,212]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w250,w3,w4,w251,w17],[w3,w4,w15,w249,w252],[w3,w4,w253,w17,w249],[w3,w4,w275,w291,w249],[w277,w17,w264,w292,w29],[w260,w293,w2,w17,w29],[w32,w277,w17,w264,w29],[w294,w3,w4,w295,w17],[w296,w294,w3,w4,w17],[w297,w298,w17,w264,w29],[w299,w298,w17,w264,w29],[w4,w300,w17,w264,w29],[w4,w301,w17,w302,w29],[w303,w304,w2,w17,w29],[w283,w305,w17,w264,w29],[w306,w307,w308,w17,w292],[w32,w309,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 4 [49273497704659263]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 65 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w310,w4,w172,w17,w29,w255],[w4,w172,w311,w17,w29,w255],[w4,w172,w312,w17,w29,w255],[w4,w172,w177,w17,w257,w255],[w4,w172,w313,w17,w29,w255],[w314,w4,w172,w17,w29,w255],[w4,w172,w177,w254,w29,w255],[w4,w315,w172,w191,w17,w255],[w256,w4,w2,w17,w316,w29],[w317,w4,w172,w2,w17,w29],[w274,w4,w172,w2,w17,w257],[w318,w256,w4,w2,w17,w29],[w274,w4,w172,w2,w254,w29],[w4,w319,w172,w2,w17,w257],[w320,w4,w172,w17,w257,w255],[w4,w172,w2,w17,w257,w321],[w4,w172,w15,w17,w257,w255],[w322,w4,w172,w17,w257,w255],[w4,w172,w2,w257,w254,w255],[w4,w172,w323,w254,w29,w255],[w324,w4,w172,w2,w254,w255],[w4,w172,w15,w254,w29,w255],[w4,w319,w172,w2,w254,w29],[w325,w4,w172,w254,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 26 [14191880931517153106,15344116735992186098,1048049347049373919,4674608852559216863,155188208]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w4,w172,w2,w326,w254,w29],[w324,w4,w172,w251,w17,w255],[w3,w274,w4,w2,w17,w257],[w2,w327,w17,w264,w270,w29],[w259,w2,w327,w17,w264,w29],[w328,w4,w2,w17,w264,w29],[w297,w2,w177,w17,w264,w29],[w329,w4,w2,w17,w264,w29],[w297,w37,w2,w17,w264,w29],[w330,w331,w3,w4,w2,w17],[w268,w269,w3,w4,w2,w332],[w268,w269,w3,w4,w237],[w269,w333,w274,w4,w2,w17],[w182,w274,w4,w17,w264,w29],[w182,w4,w17,w334,w264,w29],[w274,w4,w128,w17,w264,w29],[w3,w4,w128,w17,w249,w29],[w4,w128,w17,w334,w264,w29],[w3,w128,w292,w214,w255],[w330,w3,w4,w77,w17,w29],[w274,w1,w2,w17,w335,w29],[w268,w269,w3,w4,w2,w336],[w215,w3,w337,w274,w4,w261],[w290,w3,w337,w274,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 36 [6664685036555587519,11591997739688037691,10035281771277891769,13310311799645247883,488600234999]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w290,w268,w244,w3,w4,w2],[w244,w3,w4,w338,w2,w265],[w215,w276,w3,w274,w4,w261],[w215,w339,w3,w274,w4,w261],[w4,w261,w17,w264,w249,w29],[w274,w261,w17,w264,w292,w29],[w32,w274,w261,w17,w264,w29],[w260,w4,w261,w17,w264,w29],[w274,w261,w17,w264,w270,w29],[w259,w274,w261,w17,w264,w29],[w32,w3,w261,w17,w249,w29],[w215,w3,w4,w261,w17,w249],[w290,w3,w4,w261,w17,w249],[w215,w3,w274,w261,w17,w292],[w262,w260,w4,w17,w264,w29],[w262,w274,w17,w264,w270,w29],[w259,w262,w274,w17,w264,w29],[w290,w262,w3,w4,w17,w249],[w263,w268,w3,w4,w340,w29],[w290,w263,w268,w3,w4,w29],[w290,w268,w3,w4,w2,w340],[w290,w268,w3,w4,w275,w29],[w3,w274,w4,w341,w265,w29],[w342,w3,w274,w4,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 30 [8907411073279029360,12737015083779698043,8909236856220332484,130790439487]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w274,w4,w343,w264,w265,w29],[w344,w274,w4,w343,w265,w29],[w345,w3,w4,w343,w265,w29],[w346,w3,w274,w4,w265,w29],[w52,w290,w3,w274,w4,w343],[w263,w274,w4,w264,w265,w29],[w263,w3,w4,w338,w265,w29],[w263,w274,w4,w17,w264,w29],[w215,w3,w4,w2,w347,w265],[w290,w3,w4,w2,w347,w17],[w290,w276,w3,w274,w4,w2],[w215,w348,w3,w274,w4,w2],[w32,w274,w2,w264,w265,w29],[w260,w4,w2,w264,w265,w29],[w274,w2,w264,w265,w270,w29],[w259,w274,w2,w264,w265,w29],[w3,w4,w338,w2,w340,w265],[w52,w290,w3,w274,w4,w349],[w350,w274,w4,w343,w265,w29],[w351,w3,w274,w4,w265,w29],[w352,w290,w3,w274,w4,w343],[w290,w3,w4,w2,w347,w265],[w290,w348,w3,w274,w4,w2],[w3,w4,w338,w275,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 26 [8186835131341700028,17974140370991805143,12691857896976307]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w352,w290,w3,w274,w4,w349],[w260,w271,w4,w2,w17,w29],[w271,w274,w2,w17,w270,w29],[w272,w271,w274,w2,w17,w29],[w268,w269,w4,w2,w264],[w268,w269,w3,w2,w292],[w268,w269,w271,w4,w2],[w290,w268,w269,w3,w4,w275],[w290,w268,w269,w3,w4,w349],[w268,w269,w3,w4,w349],[w353,w268,w269,w3,w4,w2],[w268,w354,w269,w3,w4,w2],[w268,w260,w4,w2,w264,w29],[w268,w274,w2,w264,w270,w29],[w259,w268,w274,w2,w264,w29],[w290,w268,w3,w4,w2,w249],[w268,w260,w271,w4,w2,w29],[w268,w271,w274,w2,w270,w29],[w268,w272,w271,w274,w2,w29],[w3,w4,w2,w347,w17,w291],[w3,w4,w2,w17,w291,w249],[w3,w274,w2,w17,w291,w292],[w269,w4,w2,w17,w264,w249],[w269,w274,w2,w17,w264,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 39 [8576541780466012665,17392721838506560909,14107824423106067493,8097406133359886227,8153187818309358073,46]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w32,w269,w274,w2,w17,w264],[w260,w269,w4,w2,w17,w264],[w269,w274,w2,w17,w264,w270],[w259,w269,w274,w2,w17,w264],[w32,w269,w3,w2,w17,w249],[w290,w3,w274,w4,w355,w2],[w269,w271,w4,w2,w17,w249],[w269,w271,w274,w2,w17,w292],[w269,w271,w274,w356,w2,w17],[w260,w269,w271,w4,w2,w17],[w269,w271,w274,w2,w17,w270],[w269,w272,w271,w274,w2,w17],[w3,w273,w274,w4,w2,w17],[w342,w269,w3,w274,w4,w17],[w269,w3,w274,w4,w341,w17],[w269,w3,w4,w338,w275,w17],[w290,w3,w357,w274,w4,w275],[w290,w3,w357,w274,w4,w349],[w290,w3,w273,w274,w4,w2],[w3,w4,w358,w2,w17,w29],[w359,w277,w3,w4,w17,w29],[w277,w3,w4,w17,w360,w29],[w3,w4,w361,w2,w17,w29],[w277,w3,w4,w17,w241,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 24 [6907309064105229751,6481066109958607856,4544924902668323319,14938846]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w330,w3,w4,w2,w241,w29],[w3,w274,w4,w2,w362,w241],[w363,w3,w4,w2,w17,w29],[w215,w3,w274,w4,w364,w2],[w215,w276,w173,w3,w274,w2],[w276,w277,w3,w4,w17,w29],[w215,w276,w3,w274,w4,w15],[w276,w330,w3,w4,w2,w29],[w2,w17,w264,w249,w270,w29],[w259,w2,w17,w264,w249,w29],[w290,w4,w2,w17,w264,w249],[w365,w2,w17,w264,w270,w29],[w259,w365,w2,w17,w264,w29],[w366,w2,w17,w264,w292,w29],[w32,w366,w2,w17,w264,w29],[w260,w2,w17,w264,w292,w29],[w32,w260,w2,w17,w264,w29],[w259,w260,w2,w58,w17,w29],[w298,w274,w4,w17,w264,w29],[w298,w274,w17,w264,w292,w29],[w287,w274,w2,w17,w264,w29],[w274,w2,w17,w278,w264,w29],[w366,w2,w17,w264,w270,w29],[w259,w366,w2,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 27 [17437330766389155756,17879176308282202841,6860663916120096053,8519092]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w259,w274,w2,w17,w367,w29],[w259,w260,w274,w2,w17,w29],[w260,w2,w17,w264,w270,w29],[w260,w368,w4,w2,w17,w29],[w259,w260,w4,w2,w17,w29],[w259,w260,w2,w17,w264,w29],[w259,w260,w2,w17,w29],[w260,w4,w2,w17,w369,w29],[w370,w260,w4,w2,w17,w29],[w274,w4,w301,w17,w264,w29],[w259,w274,w2,w17,w270,w29],[w283,w274,w4,w17,w264,w29],[w274,w4,w2,w17,w264,w285],[w267,w2,w17,w264,w270,w29],[w274,w2,w17,w270,w369,w29],[w370,w274,w2,w17,w270,w29],[w274,w286,w17,w264,w270,w29],[w283,w274,w17,w264,w270,w29],[w284,w274,w2,w264,w270,w29],[w274,w2,w17,w264,w285,w270],[w371,w4,w2,w17,w264,w29],[w274,w4,w2,w17,w264,w281],[w274,w372,w2,w17,w264,w29],[w282,w274,w2,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 37 [18176444508483549215,5041814426009550604,1006801767819508335,17848274852337803150,8067055446012948226,17509484864025391868,11511464873745506527,1899958]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w1,w15,w58,w17,w249,w29],[w1,w2,w17,w264,w249,w29],[w287,w3,w2,w17,w249,w29],[w215,w3,w1,w2,w17,w249],[w259,w3,w2,w17,w249,w29],[w173,w2,w17,w264,w249,w29],[w215,w173,w3,w2,w17,w249],[w4,w15,w17,w264,w249,w29],[w32,w3,w15,w17,w249,w29],[w215,w3,w4,w15,w17,w249],[w290,w373,w4,w2,w17,w249],[w3,w288,w2,w17,w249,w29],[w290,w32,w3,w2,w17,w249],[w173,w1,w2,w17,w249,w29],[w4,w1,w15,w17,w249,w29],[w284,w3,w4,w2,w249,w29],[w3,w4,w248,w2,w17,w249],[w1,w2,w15,w17,w249,w29],[w1,w15,w17,w249,w29],[w3,w247,w1,w2,w249,w29],[w284,w3,w1,w2,w249,w29],[w3,w248,w1,w2,w17,w249],[w290,w3,w1,w2,w17,w249],[w173,w2,w17,w249,w367,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 47 [3447207750505264911,10470753751802686865,1949760632697459447,18379032845099595103,6914994032464060272,17843116669561434360,3419919590060339029,2914802]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w290,w173,w3,w2,w17,w249],[w3,w4,w2,w289,w17,w29],[w250,w3,w4,w2,w17,w29],[w3,w4,w2,w251,w17,w249],[w4,w15,w17,w249,w367,w29],[w3,w4,w289,w15,w17,w29],[w250,w3,w4,w15,w17,w29],[w3,w4,w251,w15,w17,w249],[w290,w3,w4,w15,w17,w249],[w290,w12,w3,w4,w17,w249],[w320,w3,w4,w17,w249,w29],[w3,w374,w4,w2,w17,w249],[w3,w4,w2,w375,w17,w249],[w290,w3,w4,w275,w17,w249],[w290,w3,w4,w349,w17,w249],[w290,w3,w4,w2,w291,w249],[w274,w15,w17,w264,w292,w29],[w274,w15,w58,w17,w270,w29],[w277,w3,w58,w17,w292,w29],[w293,w274,w2,w17,w264,w29],[w260,w3,w2,w17,w292,w29],[w288,w274,w15,w58,w17,w29],[w288,w274,w2,w17,w264,w29],[w32,w274,w15,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 39 [16133854359517770439,17523371980151517680,17577794654729961361,14803596628083601687,17356656966574658319,17514230214718742420,10721377044]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w32,w277,w3,w58,w17,w29],[w32,w260,w3,w2,w17,w29],[w32,w330,w3,w2,w17,w29],[w294,w3,w4,w376,w17,w29],[w294,w3,w4,w17,w29],[w3,w274,w4,w295,w376,w17],[w215,w276,w3,w377,w4,w2],[w215,w276,w3,w378,w4,w255],[w2,w17,w264,w379,w292,w29],[w259,w298,w17,w264,w29,w255],[w259,w2,w17,w264,w380,w29],[w381,w2,w17,w264,w292,w29],[w298,w4,w17,w264,w380,w29],[w298,w17,w264,w270,w29,w255],[w298,w4,w17,w334,w264,w29],[w297,w2,w17,w264,w292,w29],[w2,w17,w264,w380,w270,w29],[w298,w17,w334,w264,w292,w29],[w298,w17,w264,w380,w292,w29],[w17,w334,w264,w292,w382,w29],[w2,w17,w383,w264,w292,w29],[w299,w2,w17,w264,w292,w29],[w17,w264,w380,w292,w384,w29],[w385,w2,w17,w264,w380,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 26 [3521676302240350093,17356640949498755062,9219728225513704955,6880229109171721907,200075605157370]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w32,w2,w17,w264,w386,w29],[w32,w381,w2,w17,w264,w29],[w297,w32,w2,w17,w264,w29],[w365,w32,w387,w17,w264,w29],[w365,w32,w2,w264,w265,w29],[w365,w32,w2,w17,w388,w264],[w32,w17,w334,w264,w382,w29],[w2,w17,w264,w292,w386,w29],[w32,w2,w17,w264,w379,w29],[w389,w4,w301,w17,w29,w255],[w366,w4,w301,w17,w264,w29],[w390,w4,w301,w17,w264,w29],[w4,w301,w17,w270,w29,w255],[w303,w4,w301,w17,w264,w29],[w4,w301,w17,w334,w264,w29],[w391,w4,w301,w17,w264,w29],[w392,w366,w4,w17,w264,w29],[w297,w368,w2,w17,w264,w29],[w304,w4,w2,w17,w29,w255],[w303,w368,w2,w17,w270,w29],[w304,w2,w17,w264,w29,w255],[w381,w2,w17,w264,w270,w29],[w284,w4,w286,w264,w29,w255],[w4,w286,w17,w264,w285,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 14 [17604507136022752635,5760944086689013572,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w4,w286,w17,w264,w386,w29],[w283,w4,w17,w264,w386,w29],[w393,w283,w4,w17,w264,w29],[w303,w283,w4,w17,w264,w29],[w283,w4,w17,w334,w264,w29],[w391,w283,w4,w17,w264,w29],[w284,w4,w2,w264,w386,w29],[w284,w4,w2,w334,w264,w29],[w4,w2,w17,w334,w264,w285],[w4,w2,w17,w264,w285,w386],[w303,w259,w389,w2,w17,w29],[w259,w381,w2,w17,w264,w29],[w391,w259,w389,w2,w17,w29],[w297,w389,w2,w17,w264,w29],[w280,w4,w2,w334,w264,w29],[w4,w2,w17,w334,w264,w281],[w394,w4,w2,w17,w264,w29],[w297,w4,w17,w264,w382,w29],[w288,w15,w17,w292,w29,w255],[w32,w15,w17,w270,w29,w255],[w32,w3,w395,w17,w29,w255],[w396,w17,w264,w292,w29,w255],[w3,w396,w17,w292,w29,w397],[w298,w293,w17,w264,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 13 [17879203642582694047,34785648259129217]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w298,w3,w17,w270,w29,w397],[w298,w293,w3,w17,w29,w397],[w215,w3,w17,w380,w292,w384],[w15,w17,w264,w380,w292,w29],[w15,w58,w17,w380,w270,w29],[w293,w2,w17,w264,w380,w29],[w3,w17,w249,w292,w384,w29],[w306,w308,w17,w292,w255],[w307,w308,w17,w292,w29],[w3,w17,w380,w292,w384,w214],[w3,w2,w17,w291,w380,w292],[w32,w3,w387,w17,w249,w29],[w32,w3,w2,w17,w388,w249],[w365,w288,w15,w58,w17,w29],[w365,w288,w2,w17,w264,w29],[w32,w3,w309,w58,w17,w29],[w365,w32,w15,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 37 [3529932667563658444,1005568854125736185,3521567578550034207,9209242743286730239,15082281895431769588,15384068683085983996,12]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)) (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 stop_l_5_13))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 329 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w398,w4,w172,w17,w29,w255],[w4,w172,w177,w17,w316,w29,w255],[w318,w4,w172,w177,w17,w29,w255],[w4,w315,w172,w177,w17,w29,w255],[w324,w4,w172,w177,w17,w29,w255],[w4,w172,w191,w17,w29,w255],[w274,w4,w172,w2,w17,w316,w29],[w318,w274,w4,w172,w2,w17,w29],[w274,w4,w315,w172,w2,w17,w29],[w324,w274,w4,w172,w2,w17,w29],[w318,w4,w172,w2,w316,w29,w255],[w4,w319,w172,w2,w17,w316,w29],[w320,w4,w172,w17,w316,w29,w255],[w4,w172,w2,w17,w257,w316,w255],[w4,w172,w2,w17,w257,w255],[w4,w172,w2,w17,w321,w316,w29],[w318,w4,w319,w172,w2,w17,w29],[w4,w315,w172,w2,w254,w29,w255],[w4,w172,w2,w254,w29,w255],[w324,w4,w315,w172,w2,w17,w255],[w4,w315,w319,w172,w2,w17,w29],[w399,w324,w4,w172,w17,w29,w255],[w324,w4,w172,w400,w2,w17,w29],[w324,w4,w319,w172,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 195 [4306840094567504776,13817237934010515682,3149908670093258979,6503130730331664155,13296521323498176079,7774611808915087542,10046160893598047484,15200688883486362431,1006483388463319836,428576382766812131,792883183672680315,12860970041978254258,13819491579156239859,8362617432407668919,17816486222955591999,1041472744162495443,10048672030403792523,18176299155934519179,17693486214041797645,16077441255985962993,2200995778322101568,16139758950537363231,4674608368524505408,11496435392042821808,13329521024560855221,8878268579707269574,13817547711643795679,127141048311618598]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w4,w172,w401,w17,w29,w255],[w4,w172,w402,w17,w255],[w3,w274,w4,w2,w17,w316,w29],[w3,w403,w274,w4,w2,w17,w29],[w324,w3,w274,w4,w2,w17,w29],[w404,w405,w3,w274,w4,w2,w17],[w406,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w2,w17,w407,w29],[w215,w3,w274,w4,w2,w191,w17],[w274,w4,w2,w177,w17,w264,w29],[w3,w4,w2,w177,w17,w249,w29],[w408,w3,w274,w4,w2,w17,w29],[w4,w2,w327,w17,w264,w29],[w2,w177,w17,w264,w270,w29,w255],[w259,w2,w177,w17,w264,w29,w255],[w4,w2,w409,w17,w264,w29,w255],[w410,w4,w2,w17,w264,w29,w255],[w4,w2,w177,w17,w334,w264,w29],[w37,w274,w4,w2,w17,w264,w29],[w37,w3,w4,w2,w17,w249,w29],[w215,w37,w276,w3,w4,w255],[w4,w2,w17,w264,w411,w29,w255],[w4,w2,w412,w17,w264,w29,w255],[w37,w2,w17,w264,w270,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 157 [10039960749137926939,18197792135795440779,2184783144944805810,2200988611583425403,13238245075651637733,2186411589949019830,3144108411504774060,6601516033041582973,10606059706635885915,13670588865539373947,14390865246664768951,12834684017774290864,15842323237408045947,8924863112269541181,15296114078992218636,16850635342522790089,15044188551494096816,14338457625099525555,8111861]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w259,w37,w2,w17,w264,w29,w255],[w37,w4,w2,w17,w334,w264,w29],[w413,w3,w274,w4,w2,w17,w29],[w331,w3,w274,w1,w2,w17,w29],[w331,w405,w3,w274,w4,w2,w17],[w413,w331,w3,w274,w4,w2,w17],[w331,w3,w274,w1,w2,w17],[w331,w12,w3,w274,w4,w17],[w331,w3,w274,w4,w2,w17,w414],[w415,w3,w274,w2,w17,w29],[w416,w415,w3,w4,w2,w29,w255],[w415,w3,w417,w4,w2,w29,w255],[w182,w415,w3,w17,w29,w255],[w415,w3,w2,w17,w418,w29],[w415,w3,w419,w2,w17,w29,w255],[w420,w415,w3,w2,w17,w29,w255],[w415,w3,w15,w17,w29,w255],[w268,w3,w4,w261,w176,w29],[w3,w4,w261,w17,w176,w266],[w3,w274,w4,w261,w17,w332,w29],[w268,w269,w3,w4,w2,w17,w176],[w268,w269,w3,w4,w2,w176,w29],[w268,w269,w3,w4,w2,w176],[w268,w3,w274,w4,w237,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 262 [13891741039012476853,12950009794836357872,15057508069632824757,995827337860799451,15842321935083221213,13237892258780101499,13238247257680361879,11185670387152254899,16143998086924001435,11172228931766151571,13077217033034140484,138398524759584953,6606793533358914491,13309179552551385525,13898243691466750723,8865248512671767301,14038161471386660956,10185836528237136069,4253022853090116528,13963990087677100407,12734507713840731585,17418805812475447042,8576839438584018930,13098082708659932252,1175259438122731733,10176746730139398459,8905790260001979228,21403591609]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w268,w3,w274,w4,w2,w332,w29],[w3,w274,w4,w237,w17,w266],[w269,w3,w274,w4,w237,w17,w29],[w269,w3,w274,w4,w2,w17,w332],[w421,w269,w3,w274,w4,w2,w17],[w269,w3,w274,w4,w237,w17],[w3,w274,w4,w422,w17,w29],[w182,w3,w274,w4,w58,w17,w29],[w215,w182,w3,w274,w4,w17,w29],[w274,w4,w2,w17,w264,w176,w29],[w215,w3,w274,w4,w2,w17,w332],[w3,w4,w422,w17,w418,w29],[w3,w4,w423,w17,w29,w255],[w424,w3,w4,w17,w29,w255],[w3,w4,w237,w17,w418,w425],[w385,w3,w4,w237,w17,w418],[w182,w4,w17,w264,w29,w255],[w4,w2,w17,w334,w264,w176,w29],[w4,w2,w17,w264,w418,w29],[w32,w426,w3,w2,w17,w29,w255],[w3,w4,w17,w176,w427,w425],[w428,w3,w4,w17,w429,w29,w255],[w3,w4,w128,w17,w335,w29,w255],[w415,w3,w128,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 254 [6669052178089685719,13194546108037893435,13964467351587109827,13650230335570640561,14471105473504723157,12953392399019201461,14101069842917243763,12837957274327822522,17974471991500191635,941449903770409746,14611580144818780089,11511201846041418447,14324484519960233879,16630224037563294198,7812708474541231792,10439252114389302664,1007335304760838850,1232891794140466489,15047071497254397756,14972212637173088192,18282289779239275983,15786514962166283026,8885874441389453855,267362185510509691,6633445516960881595,9207534379255684283,6651074071251562865,12814337684174324656,23806886923]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w3,w274,w4,w128,w58,w17,w29],[w215,w3,w274,w4,w128,w17,w29],[w4,w128,w17,w264,w29,w255],[w3,w128,w17,w292,w29,w255],[w3,w4,w77,w17,w335,w29,w255],[w3,w274,w4,w77,w17,w414,w29],[w405,w3,w274,w4,w77,w17,w29],[w3,w274,w1,w2,w17,w429,w29],[w12,w3,w274,w4,w17,w429,w29],[w3,w274,w4,w2,w17,w335,w29],[w430,w3,w274,w4,w2,w17,w29],[w215,w3,w274,w4,w2,w17,w429],[w431,w12,w3,w4,w17,w429,w29],[w431,w3,w4,w2,w17,w335,w29],[w23,w274,w4,w2,w17,w264,w29],[w23,w3,w4,w2,w17,w249,w29],[w23,w4,w2,w17,w334,w264,w29],[w3,w274,w4,w432,w261,w17,w29],[w3,w274,w4,w432,w2,w265,w29],[w269,w3,w274,w4,w432,w2,w17],[w3,w433,w2,w336,w29,w255],[w434,w53,w3,w336,w29,w255],[w3,w435,w4,w50,w29,w255],[w3,w4,w436,w50,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 159 [1621015148501972319,18283968282272688119,16463860572493740917,12731875563779348881,1005343915503266742,13744805218635923658,9654248334608029557,3110838373224295243,13069167713745571709,1115615027017770487,1664659557749685692,13380398688936623799,12397014977914909497,795761694240082796,13900356593459309740,4268056061833890506,7492896507502034887,9207152068823563054]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w3,w4,w437,w17,w438,w29],[w439,w3,w4,w440,w2,w336,w29],[w3,w274,w4,w261,w17,w336,w29],[w3,w274,w4,w2,w336,w265,w29],[w268,w3,w274,w4,w2,w336,w29],[w434,w3,w274,w4,w17,w336,w29],[w3,w4,w48,w336,w29,w255],[w441,w3,w4,w336,w29,w255],[w215,w3,w337,w4,w440,w2],[w3,w337,w274,w4,w261,w17,w29],[w3,w337,w274,w4,w2,w265,w29],[w215,w3,w337,w274,w4,w2],[w215,w3,w337,w4,w15,w255],[w244,w3,w4,w440,w442,w2,w17],[w268,w244,w3,w4,w261,w29],[w215,w244,w3,w274,w4,w261,w17],[w268,w244,w3,w4,w2,w265,w29],[w215,w244,w3,w274,w4,w2,w265],[w290,w244,w3,w274,w4,w2,w265],[w244,w3,w274,w4,w443,w2,w17],[w215,w268,w244,w3,w274,w4,w2],[w268,w244,w3,w274,w4,w443,w2],[w244,w3,w274,w4,w338,w2,w17],[w359,w3,w274,w4,w261,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 233 [13817356041236266092,18229511346196593683,3255340766000641803,3874449505167805195,5436644143485989180,7358331076214486943,6968969574664793196,14366736860440103710,2190909372653004490,12499718906277399307,13550218975001730477,8111598186578058315,15769198305926598411,10570713259369889242,13141720913701184249,17349409123914866024,13102989571502406464,6569957304660636375,266019899222744205,17496731238137857472,17559701612297072400,14178227740602462353,8587117577152991732,8587083391372917037,7894994685996845]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w3,w274,w4,w261,w17,w360,w29],[w3,w274,w4,w261,w17,w241,w29],[w276,w3,w274,w4,w261,w17,w29],[w215,w3,w274,w4,w245,w261,w17],[w3,w274,w4,w2,w17,w444,w29],[w3,w274,w4,w2,w17,w445,w29],[w215,w3,w274,w4,w2,w446,w17],[w274,w4,w2,w261,w17,w264,w29],[w3,w4,w2,w261,w17,w249,w29],[w447,w3,w274,w4,w261,w17,w29],[w3,w274,w4,w261,w17,w444,w29],[w3,w274,w4,w261,w17,w445,w29],[w339,w3,w274,w4,w261,w17,w29],[w215,w3,w274,w4,w446,w261,w17],[w274,w4,w261,w58,w17,w264,w29],[w274,w4,w261,w17,w264,w29],[w3,w4,w261,w58,w17,w249,w29],[w3,w4,w261,w17,w249,w29],[w3,w274,w261,w58,w17,w292,w29],[w3,w274,w261,w17,w292,w29],[w32,w3,w274,w261,w58,w17,w29],[w215,w3,w274,w4,w261,w58,w17],[w262,w274,w4,w17,w264,w29],[w262,w3,w4,w17,w249,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 212 [5583139155183606796,574575618436057879,5569558592533877037,899333240174488332,13103741775408842681,14360602946518032928,13020122940522415312,5583075384294098135,5699288581574301689,13092667348720530387,4031795647560798951,11957847824159055165,13315841576149405593,1953188382613751284,14395670625621531890,13244065661444749505,6655467961836695780,14811650179021679995,8889081448058555659,14250191930457291532,17473698006901399189,6866631730217574192,8906217338953660348,17571858957372964219,14393814023466745671,18140754052804621751,213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w263,w268,w3,w4,w17,w265,w29],[w268,w3,w4,w343,w265,w29],[w263,w268,w3,w4,w265,w29],[w263,w268,w3,w4,w29],[w268,w3,w4,w2,w340,w265,w29],[w268,w3,w4,w2,w340,w29],[w290,w268,w3,w4,w2,w265,w29],[w290,w268,w3,w4,w2,w29],[w60,w3,w4,w265,w266],[w3,w4,w343,w17,w265,w266],[w263,w3,w4,w17,w265,w266],[w263,w3,w4,w17,w266],[w359,w3,w274,w4,w2,w265,w29],[w3,w274,w4,w39,w340,w265,w29],[w290,w3,w274,w4,w39,w265,w29],[w3,w4,w448,w2,w17,w265,w29],[w3,w4,w448,w2,w265,w29],[w3,w274,w4,w2,w360,w265,w29],[w60,w3,w274,w4,w340,w265,w29],[w290,w60,w3,w274,w4,w265,w29],[w3,w274,w4,w343,w58,w265,w29],[w3,w274,w4,w343,w265,w29,w214],[w52,w3,w274,w4,w343,w265,w29],[w215,w3,w274,w4,w343,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 251 [11249455003552387473,13898525696672365326,1259633629492812747,4260065755209481019,8643202426737490747,13239659025725927393,12948068490768791475,10512441585350982835,8409548113840438208,1659301265806518215,17834180286293164785,1535446390333294402,13550888375089609742,16270117302158980823,1025636795412257224,14540927932310167243,13578847397777030331,13553387488745866721,1085717409350499275,12686606069549813984,16408281061873464243,13220773517113550037,914577942700609204,4344585280360762128,8597898868361892065,14644524821144837918,5899465732509341823,8088082625056539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w3,w274,w4,w343,w17,w340,w29],[w290,w3,w274,w4,w343,w17,w29],[w263,w3,w274,w4,w58,w265,w29],[w215,w263,w3,w274,w4,w265,w29],[w263,w3,w274,w4,w17,w340,w29],[w290,w263,w3,w274,w4,w17,w29],[w263,w3,w274,w4,w58,w17,w29],[w215,w263,w3,w274,w4,w17,w29],[w3,w4,w2,w347,w17,w265,w29],[w3,w274,w4,w2,w265,w241,w29],[w276,w3,w274,w4,w2,w265,w29],[w3,w274,w4,w2,w17,w449,w29],[w348,w3,w274,w4,w2,w17,w29],[w215,w3,w274,w4,w245,w2,w265],[w290,w3,w274,w4,w245,w2,w17],[w274,w4,w2,w17,w264,w265,w29],[w215,w3,w274,w4,w2,w58,w265],[w290,w3,w274,w4,w2,w58,w17],[w274,w4,w2,w58,w264,w265,w29],[w274,w4,w2,w264,w265,w29],[w32,w3,w274,w2,w58,w265,w29],[w290,w3,w274,w4,w2,w58,w265],[w215,w3,w274,w4,w2,w17,w340],[w3,w4,w338,w2,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 178 [13547092781888732092,69719807804035004,873239930161311759,67836501236445199,8643201257694277647,12754472031764934671,1355988173531968727,5415879902925638924,14683899994691728847,5583095687242402579,17565401603120607531,13924881145716128985,13243388555744060411,10109583651802236100,11050683365525280975,15679791439598681405,11460253261193858931,346549566484298234,13373416522429975415,3672404491371603666,14870811715151032599,7368571]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w3,w274,w4,w450,w265,w29],[w215,w3,w274,w4,w2,w340,w265],[w290,w3,w274,w4,w2,w17,w340],[w3,w274,w4,w349,w17,w265,w29],[w290,w3,w274,w4,w275,w17,w29],[w290,w3,w274,w4,w349,w17,w29],[w451,w3,w274,w4,w2,w265,w29],[w3,w274,w4,w343,w265,w29,w452],[w451,w3,w274,w4,w343,w265,w29],[w3,w274,w4,w343,w340,w265,w29],[w3,w274,w4,w343,w265,w29,w453],[w352,w3,w274,w4,w343,w265,w29],[w290,w3,w274,w4,w343,w265,w29],[w3,w274,w4,w2,w265,w454,w29],[w263,w3,w274,w4,w340,w265,w29],[w290,w263,w3,w274,w4,w265,w29],[w3,w4,w2,w347,w265,w29],[w3,w274,w4,w2,w265,w449,w29],[w348,w3,w274,w4,w2,w265,w29],[w290,w3,w274,w4,w245,w2,w265],[w290,w3,w274,w4,w2,w340,w265],[w290,w3,w4,w338,w2,w265,w29],[w290,w3,w274,w4,w275,w265,w29],[w290,w3,w274,w4,w349,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 123 [4500152553475477453,3119997029983392060,13581603360590724791,67570851925266961,14759341872601877441,15255609129645096155,13547104531912203772,16069111407949642703,4308538531512712033,12952716466996702385,14920869498600690628,1266832268525775605,18141254782936890491,5443809900040843212,17565075897428198319,3887581523611476]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w3,w274,w4,w349,w265,w29],[w271,w274,w4,w2,w17,w29],[w268,w3,w4,w2,w291,w29],[w290,w268,w269,w3,w4,w2,w29],[w268,w269,w3,w4,w2,w58],[w215,w268,w269,w3,w4,w2],[w268,w269,w345,w3,w4,w2,w17],[w290,w268,w269,w3,w4,w2,w17],[w455,w268,w269,w3,w4,w2],[w268,w269,w3,w4,w2,w17,w291],[w268,w269,w3,w4,w2,w291],[w290,w268,w269,w3,w4,w2],[w268,w269,w3,w357,w4,w2],[w268,w269,w3,w4,w39,w2],[w18,w268,w269,w3,w4,w2],[w268,w3,w4,w2,w456,w29],[w268,w3,w4,w456,w29],[w268,w3,w4,w457,w29],[w268,w274,w4,w2,w264,w29],[w268,w3,w4,w2,w249,w29],[w268,w3,w274,w2,w292,w29],[w458,w268,w269,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 468 [4358212564471582669,1292836299622299406,15677999931054751439,1043027342820173747,10119711900374597004,13928354592116018193,5437862540783175627,15327802821365410603,17833229487735327614,337617966545198076,5425691271786231559,8340768147530151351,13900034187549796113,3119848354322262907,17854340322247101377,12636098192173655837,14373457271557457780,14906588245691973863,1141021239841642360,4329014908564539143,411752629345503425,16072809897975875015,10122059614371694705,2192616111688084845,13823156444472848615,4328364367916498293,14371234123468182705,14653371556652586744,1662873913908729691,13597975101349575694,12745593147279214012,12760027183180354492,13093573462884334772,8884217469083300119,16794343674349711691,14752037269767246769,16816003304700234937,16410188726596607509,4472610158729960976,8897719212246471641,18433079169193729853,16702044197008879450,17830059926277699504,13319630926768805783,10932400992259986887,8148638679648552825,4253007507155777420,12771024627285497607,5052]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w268,w269,w3,w459,w4,w2],[w268,w271,w274,w4,w2,w29],[w268,w269,w3,w4,w443,w2],[w268,w269,w3,w4,w245,w2],[w268,w269,w345,w3,w4,w2],[w460,w268,w269,w3,w4,w2],[w268,w269,w3,w461,w4,w2],[w3,w4,w2,w456,w17,w266],[w3,w4,w456,w17,w266],[w3,w4,w457,w17,w266],[w269,w271,w274,w4,w2,w17,w29],[w3,w274,w4,w245,w2,w17,w291],[w3,w274,w4,w2,w58,w17,w291],[w269,w3,w274,w4,w349,w17,w29],[w215,w3,w357,w274,w4,w2],[w353,w3,w274,w4,w2,w17,w29],[w359,w269,w3,w274,w4,w2,w17],[w354,w3,w274,w4,w2,w17,w29],[w269,w3,w4,w448,w2,w17,w29],[w269,w3,w274,w4,w2,w17,w360],[w269,w3,w4,w2,w347,w17],[w269,w3,w274,w4,w2,w17,w241],[w276,w269,w3,w274,w4,w2,w17],[w269,w274,w4,w2,w58,w17,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 361 [12954128841899382545,12739297672288386229,16073902958459683763,15677736048012423297,16101450001962551219,15327803338837771889,8123488144322836182,8920435585600177600,1491055538433411004,14653371556651996337,1419672075214375771,18301939412595427095,6596854270832512119,2259835525820841356,14683739183048113152,12947949859538407795,1016895130642234371,13586255877018209084,13915204418073820103,4308761063624216083,14644317562842320049,1233137453918919739,12809558176301787932,5409229357081237268,4308709683607597387,13857548826742410140,16410188726663581209,6779579067917606416,3118775663610819815,14381994844774758319,10570713250253031288,8410273804162939081,14173587466450223303,3115380558821372363,12771024455006628625,13928273736587654588,3151477112076223667,2158305532125334289,413063944710077800]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w269,w274,w4,w2,w17,w264],[w269,w3,w4,w2,w58,w17,w249],[w269,w3,w4,w2,w17,w249],[w269,w3,w274,w2,w58,w17,w292],[w269,w3,w274,w2,w17,w292],[w32,w269,w3,w274,w2,w58,w17],[w269,w3,w4,w338,w2,w17],[w269,w3,w274,w4,w450,w17],[w269,w3,w274,w4,w2,w17,w462],[w269,w3,w274,w4,w355,w2,w17],[w460,w3,w274,w4,w2,w17,w291],[w290,w460,w3,w274,w4,w2,w17],[w290,w3,w461,w274,w4,w2,w17],[w269,w3,w274,w4,w2,w17,w463],[w269,w464,w3,w274,w4,w2,w17],[w290,w455,w3,w274,w4,w2,w17],[w455,w269,w271,w274,w4,w2,w17],[w269,w271,w274,w4,w2,w17],[w455,w269,w3,w4,w2,w17,w249],[w455,w269,w3,w274,w2,w17,w292],[w455,w269,w3,w274,w356,w2,w17],[w455,w3,w274,w4,w2,w17,w291],[w269,w3,w274,w4,w39,w17,w291],[w60,w269,w3,w274,w4,w17,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 217 [15264736933201125083,14409741494080491379,17638284726719249527,14159844496544337066,6565821832160786628,14029012899285707611,10193930693680612020,15403656181944114252,14251031654440949976,16555768014354275445,12877773407046565632,13577608899827955906,5425561342001490731,10446398186237182439,13911873494342418663,8596169858348729531,14676971636730265457,1425191081072221467,5488611483035416769,9358453766073322572,16075913277894806271,6727601000630055569,14372800465334425405,3137966931767205364,17810413324003570887,12630378103203224522,12635163158664257015,7805]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w269,w3,w274,w4,w465,w17],[w290,w269,w3,w4,w338,w2,w17],[w290,w269,w3,w274,w4,w275,w17],[w290,w269,w3,w274,w4,w349,w17],[w269,w3,w274,w4,w349,w17],[w290,w3,w357,w274,w4,w2,w17],[w290,w3,w357,w274,w4,w2],[w290,w269,w3,w274,w4,w39,w17],[w290,w60,w269,w3,w274,w4,w17],[w353,w269,w3,w274,w4,w2,w17],[w269,w3,w274,w4,w39,w466,w17],[w353,w269,w3,w274,w4,w39,w17],[w354,w269,w3,w274,w4,w2,w17],[w269,w3,w4,w448,w2,w17],[w60,w3,w4,w456,w29],[w467,w3,w274,w4,w2,w17,w29],[w359,w173,w3,w274,w2,w17,w29],[w359,w3,w274,w4,w15,w17,w29],[w359,w405,w3,w274,w4,w2,w17],[w105,w3,w274,w4,w17,w29],[w353,w3,w274,w4,w456,w17,w29],[w173,w3,w448,w2,w17,w29],[w173,w3,w274,w2,w17,w360,w29],[w3,w274,w4,w15,w17,w360,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 163 [4331367985898658844,15526383803922321726,8205405620488956670,2055644738920127431,14487957941921987612,13550834784359530947,17430981275708649951,18301211956453615901,10114343196026506270,4332029160956877559,13961694407153882871,6582921024120775921,13020206572141460657,2218932310349512212,2157759812708737511,17345505253722835897,8920396786105567517,16222593726627389969,3183090126851608177,13457330779402738459,3642618304]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w468,w3,w274,w4,w2,w17,w29],[w3,w78,w274,w245,w17,w29],[w3,w274,w183,w17,w469],[w3,w78,w274,w402,w17],[w215,w3,w274,w4,w2,w347,w17],[w173,w3,w274,w2,w17,w241,w29],[w3,w274,w4,w15,w17,w241,w29],[w3,w274,w4,w2,w414,w241,w29],[w3,w274,w4,w2,w17,w470,w29],[w3,w471,w274,w4,w2,w17,w29],[w3,w274,w4,w364,w2,w17,w29],[w276,w173,w3,w274,w2,w17,w29],[w276,w3,w274,w4,w15,w17,w29],[w276,w3,w274,w4,w2,w414,w29],[w215,w276,w3,w274,w4,w2],[w274,w4,w2,w17,w264,w249,w29],[w4,w2,w17,w264,w249,w29],[w365,w4,w2,w17,w264,w29],[w366,w4,w2,w58,w17,w264,w29],[w260,w4,w2,w58,w17,w264,w29],[w274,w4,w2,w17,w264,w292,w29],[w274,w2,w17,w264,w292,w29],[w32,w274,w4,w2,w17,w264,w29],[w32,w274,w2,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 250 [12804785675895214559,797334714128055473,1232604697543827789,2202510617392427291,16653915246125191655,12758200538445323921,8349988796117397777,1437442032394168606,12405582944921768385,2143592336679713755,5452761964817203116,1861316853623857631,15148766762919833977,11664053728798699705,2855809505912813461,11317143165152262039,8892953350721494429,12920719380810071961,4457321740757470455,11365356589620756443,18129655472179608334,1043495468859783163,17869860273565710653,15806237155882957721,16071972678971423739,17488004549998408113,2157997834493655957,16103633633771231738,15823920186387395505,1043471659534712249,13256076251406245535,153]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w274,w2,w58,w17,w264,w270,w29],[w259,w274,w2,w58,w17,w264,w29],[w366,w4,w2,w17,w264,w29],[w274,w4,w2,w17,w264,w367,w29],[w260,w274,w4,w2,w17,w264,w29],[w260,w4,w2,w17,w264,w29],[w368,w274,w4,w2,w17,w264,w29],[w274,w4,w2,w17,w264,w270,w29],[w274,w2,w17,w264,w270,w29],[w259,w274,w4,w2,w17,w264,w29],[w259,w274,w2,w17,w264,w29],[w389,w274,w4,w2,w17,w264,w29],[w274,w4,w2,w17,w264,w369,w29],[w370,w274,w4,w2,w17,w264,w29],[w32,w3,w274,w2,w17,w249,w29],[w215,w3,w274,w4,w2,w17,w249],[w290,w3,w274,w4,w2,w17,w249],[w3,w1,w2,w58,w17,w249,w29],[w173,w3,w2,w58,w17,w249,w29],[w3,w4,w15,w58,w17,w249,w29],[w3,w4,w2,w17,w264,w249,w29],[w373,w4,w2,w17,w249,w29],[w32,w3,w4,w2,w17,w249,w29],[w32,w3,w2,w17,w249,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 246 [18281432361355181439,17415947490156470040,16415832589041876272,16083465253852918001,4322065024174389216,9940429384349236239,10014614954396481999,14825211222160159935,6625515467997171904,11389033776903943055,18090697998163769423,8033112157285203376,15797534542630203635,17496444197324644575,8024006745686568902,18162837106044381426,17766628022269566874,2160619084423085944,13905921439148679084,17127786722474540507,1007222749010015216,7705851754811809686,17622366490755593023,18293867831189339937,18213083823380107200,15842570569714228072,935655802597739532,8914311084777207487,10571293031027676367,17810455292757392479,15122960334328782660,3251026151910219248,16111996488440209243,15122959961333155281,13354007490992086512,6709784903553981941,5724356325274014175,17492763465276903353,8759978123609569776,5731094471781306847,11073697803958552841,11238620142593080187]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w215,w3,w4,w2,w17,w249],[w290,w3,w4,w2,w58,w17,w249],[w3,w4,w1,w2,w17,w249,w29],[w3,w1,w2,w17,w249,w29],[w173,w3,w4,w2,w17,w249,w29],[w173,w3,w2,w17,w249,w29],[w3,w4,w2,w15,w17,w249,w29],[w3,w4,w15,w17,w249,w29],[w12,w3,w4,w17,w249,w29],[w3,w4,w2,w17,w414,w249,w29],[w3,w4,w2,w17,w249,w367,w29],[w472,w3,w4,w2,w17,w249,w29],[w3,w4,w2,w17,w249,w473,w29],[w474,w3,w4,w2,w17,w249,w29],[w290,w3,w4,w2,w17,w249],[w365,w3,w2,w17,w292,w29],[w32,w3,w274,w2,w17,w292,w29],[w298,w3,w274,w4,w58,w17,w29],[w3,w274,w15,w58,w17,w292,w29],[w3,w274,w2,w17,w264,w292,w29],[w3,w274,w2,w58,w17,w270,w29],[w293,w3,w274,w2,w58,w17,w29],[w298,w3,w274,w58,w17,w292,w29],[w215,w3,w274,w2,w17,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 262 [17924112240827928807,16103909928136842525,4573897232614292129,17365829446540433652,5727527557594152719,16081277282604162554,1112669549160690657,16203794185661149439,2159211155451416059,14141192427303566397,11173036740103368946,14394287131955330172,17415910007544614386,13425105273577062256,16117853075479175879,8948122467323116513,14036842487247240060,16112045416762044663,8142475003198045665,12750217746367510287,14035406398447785927,18140754106832908530,8138833418758397725,8993158456389139451,2159243410075850511,17428780719849372479,16095616516244686772,17831019621576996593,16073098549887200797,8889150855324156401,6664075501795630094,17561701987303266701,17560397030732016413,12618516548195946269,18075993216294377231,6683093340469825309,13551224754714505695,15031781711100539129,4681728274689105402,4286120629632217567,4682295388390344669,5480453869510057339,232239849]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w373,w32,w274,w4,w2,w17,w29],[w3,w288,w274,w2,w58,w17,w29],[w259,w3,w274,w2,w58,w17,w29],[w32,w3,w274,w15,w58,w17,w29],[w32,w3,w274,w2,w17,w264,w29],[w373,w32,w274,w2,w17,w29],[w3,w288,w274,w2,w17,w29],[w32,w12,w3,w274,w17,w29],[w32,w3,w274,w2,w17,w414,w29],[w215,w3,w274,w4,w275,w17,w29],[w215,w3,w274,w4,w475,w17,w29],[w215,w3,w274,w4,w476,w17,w29],[w173,w3,w274,w450,w17,w29],[w3,w274,w4,w376,w17,w29],[w3,w274,w4,w477,w17,w29],[w478,w4,w48,w17,w29,w255],[w215,w276,w173,w3,w4,w2,w255],[w215,w276,w3,w4,w15,w255],[w479,w368,w4,w2,w17,w264,w29],[w479,w4,w2,w17,w264,w270,w29],[w259,w479,w4,w2,w17,w264,w29],[w479,w389,w4,w2,w17,w264,w29],[w368,w2,w17,w264,w292,w29,w255],[w259,w2,w17,w264,w292,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 244 [17230206964670074715,15686794554324759311,16077270767306220027,17294630920601591563,15002088420585061202,1165852293910625243,10931097959167750927,1084940010610728719,16409657855339198355,12749970645420355825,4265176835377020419,8879827365169926011,15256392027981537083,206897111763497914,1102550819964958642,12397014550290362896,14479318538784522466,833441672521879802,4254527880846948623,1089320877180915628,3310401977323516457,1805793440051683120,10444049656082083313,4345537989500455183,2870682686801963025,1004556432981805010,16113140792369638286,12999840851171914913,8907393747962952527,899429227416715999,14731081724746897337,8924829881692084144,10574259268828061452,45086543792024569]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w389,w2,w17,w264,w292,w29,w255],[w298,w4,w17,w264,w292,w29,w255],[w298,w4,w17,w264,w29,w255],[w4,w2,w17,w334,w264,w292,w29],[w4,w2,w17,w264,w380,w292,w29],[w4,w2,w17,w264,w380,w29],[w298,w17,w264,w292,w29,w255],[w2,w17,w334,w264,w292,w29],[w2,w17,w264,w380,w292,w29],[w365,w32,w4,w2,w17,w264,w29],[w32,w368,w2,w17,w264,w29,w255],[w32,w2,w17,w264,w270,w29,w255],[w32,w389,w2,w17,w264,w29,w255],[w32,w4,w2,w17,w334,w264,w29],[w365,w32,w2,w17,w264,w29],[w32,w2,w17,w334,w264,w29],[w480,w368,w4,w2,w17,w264,w29],[w480,w4,w2,w17,w264,w270,w29],[w4,w2,w58,w17,w264,w386,w29],[w4,w2,w58,w17,w264,w379,w29],[w259,w480,w4,w2,w17,w264,w29],[w4,w381,w2,w58,w17,w264,w29],[w480,w389,w4,w2,w17,w264,w29],[w297,w4,w2,w58,w17,w264,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 178 [8879724031351060987,13668640671173182175,3106913108694203831,16081219289920511611,10529376209705877250,3313681599822690233,8880389342950448032,6144103401903439227,16109426425573390604,11033391519539638546,1237910350529224571,8906238995912122265,14925261152785404639,3313681141131829144,6897785583443614112,7984253271801827471,13689695118969803487,13480082485600448655,16103706620888740071,11230809374847401234,18129657546945722297,15784093821140160713,9308376461374909660,12691952629507166043,3314508235459600885,15822761488387596208,6602609101989985709]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w4,w58,w17,w334,w264,w382,w29],[w259,w368,w2,w17,w264,w29,w255],[w368,w4,w301,w17,w264,w29,w255],[w4,w301,w17,w264,w29,w255],[w392,w368,w4,w17,w264,w29,w255],[w389,w368,w4,w2,w17,w29,w255],[w366,w368,w4,w2,w17,w264,w29],[w368,w4,w2,w17,w270,w29,w255],[w368,w2,w17,w264,w270,w29,w255],[w368,w4,w2,w17,w334,w264,w29],[w259,w4,w2,w17,w270,w29,w255],[w389,w2,w17,w264,w270,w29,w255],[w4,w2,w17,w270,w369,w29,w255],[w370,w4,w2,w17,w270,w29,w255],[w4,w286,w17,w264,w270,w29,w255],[w283,w4,w17,w264,w270,w29,w255],[w283,w4,w17,w264,w29,w255],[w284,w4,w2,w264,w270,w29,w255],[w4,w2,w17,w334,w264,w270,w29],[w4,w2,w17,w264,w285,w270,w255],[w4,w2,w17,w264,w285,w255],[w4,w2,w17,w264,w386,w270,w29],[w4,w2,w17,w264,w386,w29],[w259,w4,w2,w17,w264,w379,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 139 [13393159801659396831,17375695860985036725,16087471341206184493,12737381662188957986,8227496398744826061,1132576291220680896,17541399799858799327,2512870250943536947,13992115744509406708,16130554090495013487,7564851085047740706,8932264193558343509,3312607682436330764,15352503519386368771,14141921713577652949,3665714721210813872,2161645576259841523,17789464665458053036,16103507730628567853,3310743255624037426,6769523749203991427,18162897647981939903,8138257267432573981,3313540747310063453,13128801883511774979,1008170507013664253,12737257064711118639,3404013]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w4,w2,w17,w264,w379,w29],[w259,w389,w4,w2,w17,w29,w255],[w259,w389,w2,w17,w264,w29,w255],[w259,w4,w2,w17,w334,w264,w29],[w389,w4,w381,w2,w17,w264,w29],[w4,w381,w2,w17,w264,w29],[w389,w4,w2,w17,w369,w29,w255],[w370,w389,w4,w2,w17,w29,w255],[w389,w4,w2,w17,w334,w264,w29],[w481,w4,w2,w17,w264,w29,w255],[w482,w4,w2,w17,w264,w29,w255],[w4,w2,w17,w334,w264,w369,w29],[w4,w2,w17,w264,w281,w255],[w4,w2,w17,w264,w483,w29],[w4,w372,w2,w17,w264,w29,w255],[w282,w4,w2,w17,w264,w29,w255],[w370,w4,w2,w17,w334,w264,w29],[w4,w2,w17,w334,w264,w484,w29],[w297,w4,w2,w17,w334,w264,w29],[w297,w4,w2,w17,w264,w29],[w4,w2,w17,w334,w264,w382,w29],[w4,w17,w334,w264,w382,w29],[w485,w4,w17,w334,w264,w29],[w3,w288,w2,w17,w292,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 138 [14339988361156108093,3310386577963996112,12753106588717150370,3745886321029886687,18090919781388368831,17568754093801004987,16086208036376231185,2160819403344443393,15797871915982248864,3312325176667618779,10070081742517033971,14930241022205856524,12700959355659361788,14824950262341353703,13104134666474877132,926469444054414301,4412705397489671997,16132720903537232908,14996420518707001634,13238244530450140283,13672288388947361213,17024490796238746583,3141244355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w259,w3,w2,w17,w292,w29,w255],[w365,w32,w3,w2,w17,w292,w29],[w32,w3,w15,w17,w292,w29,w255],[w32,w3,w2,w17,w270,w29,w255],[w32,w293,w3,w2,w17,w29,w255],[w32,w298,w3,w17,w292,w29,w255],[w32,w3,w2,w17,w380,w292,w29],[w298,w3,w4,w58,w17,w380,w29],[w3,w396,w58,w17,w292,w29,w255],[w298,w3,w17,w264,w292,w29,w255],[w298,w3,w58,w17,w270,w29,w255],[w298,w293,w3,w58,w17,w29,w255],[w215,w298,w3,w17,w292,w255],[w480,w298,w3,w17,w292,w29],[w298,w3,w58,w17,w380,w292,w29],[w215,w3,w15,w17,w292,w255],[w215,w3,w2,w17,w380,w292],[w480,w3,w15,w17,w292,w29],[w3,w15,w58,w17,w380,w292,w29],[w3,w2,w17,w264,w380,w292,w29],[w3,w2,w58,w17,w380,w270,w29],[w293,w3,w2,w58,w17,w380,w29],[w3,w58,w17,w380,w292,w384,w29],[w385,w3,w2,w58,w17,w380,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 247 [3311192158856525257,5463784300548561700,3311772727436919519,13082183668448081204,13373368473399114499,8934079240461029319,15941504309798047759,10307706203636384479,13097509485095955963,18290790304816101303,16103530431568970797,7555143376525965122,13334126347499165878,16698740190781365655,16696472993034507712,17679115380741688529,13681871621661073709,13461511673130410183,13334046069849080919,1102389111843721111,8906221197144545204,1050690910208803551,15671287607792991131,13891586477211867064,4818741324477192368,4818641593640095644,14790630180533229499,13587294302575489269,11221208660763767033,1120676104982315743,13100481893984447988,16090336919105580539,136020620793618]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w308,w17,w292,w29,w255],[w3,w17,w380,w292,w384,w29],[w385,w3,w2,w17,w380,w292],[w373,w365,w32,w4,w2,w17,w29],[w365,w32,w3,w387,w58,w17,w29],[w365,w32,w3,w2,w17,w249,w29],[w365,w32,w3,w2,w58,w265,w29],[w365,w32,w3,w2,w58,w17,w388],[w365,w3,w288,w2,w58,w17,w29],[w259,w365,w3,w2,w58,w17,w29],[w365,w32,w3,w15,w58,w17,w29],[w365,w32,w3,w2,w17,w264,w29],[w373,w365,w32,w2,w17,w29],[w365,w3,w288,w2,w17,w29],[w365,w32,w12,w3,w17,w29],[w365,w32,w3,w2,w17,w414,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 329) (nx := stop_x_5) (decHints stop_P 174 [10084736011748815333,11408154075596815134,10163372410879573515,11028291272425852301,1012038486350451423,3312843677517877084,6669088661117029413,6662450225696569229,14039887531871244151,12921636103595830773,17357036047543389431,3311007473421633356,9868248599592552261,17709015086988088031,3530680910738938160,17930328610568622815,18145211520589464877,13281923467118077229,1124064882887154391,689912181104371635,2178438214709932205,4286154966895031055,13462305710799904635,4286084551806269363,16742719056559513]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13)) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))) ++ ((stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19)) ++ (stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13)) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))) (LevelN_append (LevelN_append stop_l_6_17 (LevelN_append stop_l_6_18 stop_l_6_19)) (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 542 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w4,w172,w177,w17,w29,w255],[w274,w4,w172,w2,w17,w29],[w4,w172,w2,w17,w316,w29,w255],[w318,w4,w172,w2,w17,w29,w255],[w4,w315,w172,w2,w17,w29,w255],[w324,w4,w172,w2,w17,w29,w255],[w4,w319,w172,w2,w17,w29],[w60,w4,w172,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 401 [12817810092215246363,4565893304574800609,1954047334093862585,5886906320626573749,3521584049322421099,846116123737522727,6773607365993439456,5738702689281974795,3326311966321145790,18140993837482566203,11813137195046331844,1035035228020727675,9621185135224261515,8888052992284145691,6884620599722963173,13529931169184396978,5772237084452958907,3425076447053668229,13484546441777744733,12902240904228527439,13636771626058854229,10020042658179600615,2192008309896840571,17900518914937270495,5329315727442428685,7774327143176445835,13310032666838115003,12745696156310365880,1039156195966236854,1953554448016698140,2241534835054807819,13708773341081481656,18139289145005165494,1517134496947661702,5040063162788580203,7718059716469526044,842378742130051854,842378751386526395,2428033639853568187,5727186949415234482,5040022553334895615,2025630255446737634,17501463904175800543,17921196967137778444,10024543148905798566,12818685053039766379,7733211607814551224,6169963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w210,w4,w172,w17,w29,w255],[w3,w274,w4,w2,w17,w486,w29],[w85,w3,w4,w177,w17,w29,w255],[w85,w3,w274,w4,w2,w17,w29],[w404,w3,w274,w4,w2,w17,w29],[w60,w487,w3,w4,w17,w29],[w488,w3,w4,w17,w29,w255],[w3,w25,w4,w191,w17,w29,w255],[w3,w25,w4,w402,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 376 [6781131509709085467,13064409400577419371,13050908018087778480,7718659322140121272,6567286245813510686,63615714312462815,12745802894776403120,13236573819348139559,4992984578021638834,1004498596247666868,811864053059336965,2480193728404306100,5404402409661390683,1018140131420287888,16301624065673835193,1011341987948839424,11465139457398792715,3110585133178336694,155862493018401568,153631582072081309,3153014672706109666,6247916022000211262,16330644946307667307,2185284517180596896,13166469110062345099,2198849212394459318,822869053072411461,1144392503301712818,10046241393211498032,12276280158434997730,7740433278608149867,16395472554171460365,5828142487606830417,7307950902036511343,6155089643012052331,12762728453856652236,13931159130044419267,31792332]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w3,w274,w4,w2,w178,w17,w29],[w180,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w2,w191,w17,w29],[w3,w274,w4,w2,w177,w58,w17,w29],[w215,w3,w274,w4,w2,w177,w17,w29],[w180,w3,w4,w39,w17,w29,w255],[w3,w4,w39,w191,w17,w29,w255],[w3,w4,w39,w327,w17,w29],[w406,w3,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w407,w29,w255],[w3,w4,w2,w17,w212,w29,w255],[w215,w3,w4,w2,w191,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 447 [6600969782075530011,2644258508965518233,2317422181753958881,8264871895060322576,5413972558877514647,17524105044097643043,11182914768319752962,3738456164706922673,3580837589640350478,1218704983402262939,1377558512496912915,12686687648928115507,17354920990924800178,14537408366110783746,356789393730761153,17352863900533715475,16881888468036037602,16262817218951559346,13068537552842739891,9707626693589343064,7746420979706760043,14703807538792213099,1306512596227353451,16192659504894806891,1288608531838930469,13601376773702012108,202321971185304007,13747388155985428616,13169860936623242952,5827379736153344712,14461271608729331898,10030832128757653746,13311040570424248500,12301785451583933064,10082467250955795180,7803414256584223819,1057268516338212235,976026828494572459,12302333948482784014,13312289654285318685,13020428428559036888,3580841910072368820,7740351759553046707,7821518479462075244,13456415598454175413,4939301213422666216,11051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w4,w2,w327,w58,w17,w29],[w215,w3,w4,w2,w327,w17,w29],[w4,w2,w177,w17,w264,w29,w255],[w408,w3,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w489,w29,w255],[w3,w4,w2,w17,w490,w29,w255],[w215,w3,w4,w2,w491,w17,w255],[w37,w3,w274,w4,w2,w58,w17,w29],[w215,w37,w3,w274,w4,w2,w17,w29],[w37,w359,w3,w4,w17,w29,w255],[w37,w276,w3,w4,w17,w29,w255],[w215,w37,w3,w4,w245,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 488 [2016481764094049807,8870819250537217551,8864063938156526379,13414578109974819771,13237412770800252855,13963330138482527428,2320200117574023089,13604464843812825708,15476575965981819332,14032023150269546423,14321670869536330449,14389501868165806006,5697881345122177265,5820146900996453361,14222162376773031307,904093208006125040,17851633094826487675,4923223906693446517,10064325446031919192,8929313471897250731,15351892611582127083,12746627834055055289,1093260957146877527,12695844208491021002,867972795039877944,831912121572461323,2092885525180140299,795745891798297739,3317933617091098800,13411062984089512843,12155735157019555520,14462394029678701483,16881948436868477373,17040929861019593536,12370224745640861085,5241843119924448907,793398514278383300,3528272073195417488,12876004708812783904,2192022655635410386,801195725809257227,2921326763960230411,822797355332391090,4922632452638368267,7740355497983216651,11914985518293639691,5814883078120714794,7073008265630704139,15471752644442304950,14219341040425809607,11317071870231556784,6319051318653955451,93653831278366]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w37,w4,w2,w17,w264,w29,w255],[w492,w3,w4,w2,w17,w255],[w60,w3,w4,w493,w17,w29],[w4,w494,w2,w17,w29,w255],[w3,w4,w495,w2,w17,w496,w255],[w244,w331,w3,w4,w2,w17,w255],[w331,w3,w274,w4,w2,w17,w29],[w331,w3,w4,w2,w17,w176,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 349 [899014326671969365,14389221535329595951,6128369665387773360,1031860594746192463,12911632168791880972,7053858253459644007,5002183849776397086,12948101176928225566,6247587928071544390,16558422043383917461,13066830841385598500,5916360035439521971,5900298851820735262,7734899423706843934,4275461967849588075,4746999624078606565,4891012847078860094,16193649328814511028,7710268176394293170,7690659767323487061,6070899761424871611,17023886695812369926,317017289416273167,13455260376735202094,7349980195328340658,13021507959094227168,3607700146277888690,4251819904455617323,265958896109359036,466537332724177310,18288499127533823558,6070853277019323200,13492789229007878974,3017648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w331,w3,w274,w4,w2,w17],[w479,w331,w3,w4,w2,w17],[w415,w3,w4,w2,w17,w29,w255],[w3,w22,w274,w2,w17,w176,w29],[w415,w3,w4,w2,w29,w255],[w415,w3,w2,w17,w176,w29,w255],[w415,w3,w2,w17,w29,w255],[w182,w3,w22,w17,w176,w29,w255],[w3,w22,w2,w17,w418,w176,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 395 [193702065013224463,17429097105812060974,16408778244136952016,16182576046883207088,11059569207015244723,5971979517734645435,16504491626043247390,5786654609426332421,3214333373653733456,12350527737800437300,12696496991777371819,3675782525260248153,11957113098700328500,1009057370493653043,13380205145514985029,17510893312387264697,16144012727245828261,2205417122691612722,6874381945284547043,13045691218529558028,13704982234991585712,3594078446335386928,13381102370006905886,379695807306482841,4332343227601400912,16544896789230860547,9175398184676246321,10379030356394511957,16453072228354178633,6073579868222710787,3833423767511171251,6319410497939264591,13524513879705641867,10720709095896357689,216378610078649118,58440627]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w244,w3,w22,w274,w2,w17,w29],[w244,w3,w22,w440,w2,w17,w29],[w3,w4,w128,w17,w176,w29,w255],[w23,w3,w4,w237,w17,w29,w255],[w3,w49,w4,w237,w17,w29,w255],[w3,w274,w4,w261,w17,w176,w29],[w268,w3,w274,w4,w2,w17,w176,w29],[w268,w3,w274,w4,w2,w176,w29],[w3,w274,w4,w2,w17,w176,w266],[w269,w3,w274,w4,w2,w17,w176,w29],[w269,w3,w274,w4,w2,w17,w176],[w60,w3,w274,w4,w17,w176,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 456 [11169831988744958875,3508351573599951616,8121080890929326851,3706523102750153486,16337849095072365488,845282255813983152,13457231438948839655,12973478547770646027,2098123591836252992,1205570017070743772,9535339234041901792,12837432357732004664,4085296273659615671,3358375481552688451,7739073685245107051,2457895952786491499,13144615565469649692,15253704569515061942,16144012720347329980,17323111294090735808,49785933985234848,8650835113951628043,832052640912347425,10414589466125244720,9803755948398412847,12708187339962224864,12722678661292342483,17676362496700634611,2158851157152739481,6662981027261559157,13098079665854466256,13898112795237419221,8133565801714617860,2024508066094319472,242115943872861105,414345963208651449,15403070193162720975,15000184325737044992,10185836531583485384,13878392210191528160,15402411940868285173,4256941485045560252,810247408839421953,13597406016155786847,8208157327263396016,8122647308065806651,11996025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w3,w274,w4,w237,w17,w29],[w182,w3,w274,w4,w17,w29],[w3,w274,w4,w2,w58,w17,w176,w29],[w215,w3,w274,w4,w2,w17,w176,w29],[w3,w274,w4,w2,w17,w332,w29],[w497,w3,w4,w17,w29,w255],[w3,w4,w39,w17,w418,w29],[w3,w4,w422,w2,w17,w29,w255],[w3,w4,w2,w402,w17,w176,w255],[w3,w4,w422,w17,w176,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 400 [1020542682740768411,12889997084792610459,17848810481539157495,7850276073743545629,2171067235628362655,11664616680664603771,3319784126165393633,1400227156853461275,6849145769365315091,11491782792461358079,10570840032439136764,13380953426758073287,11194712114098576185,12246625358110996238,843613425474669867,3967168979821310835,17352416654820189963,9431675868155687715,13375331402680533220,11513767328137218974,16437734815238972446,1506907731780116069,1578826615516547867,1123962644138633618,16796625374139715730,9019703092575303441,817588780404028341,11797326080478823691,7690659988393796538,6221249976227064651,13958127793760197013,12990179806917677494,11913908074466446915,7401180371026688619,14756550031675308870,12442332015287364636,12990927133349033033,16593871316156157504,200212975793]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w3,w4,w422,w17,w29,w255],[w60,w3,w4,w17,w418,w176,w29],[w60,w3,w4,w17,w418,w29],[w3,w4,w237,w17,w332,w29,w255],[w3,w4,w237,w17,w418,w29],[w182,w3,w4,w17,w332,w29,w255],[w182,w3,w4,w17,w418,w29],[w182,w3,w4,w58,w17,w29,w255],[w215,w182,w3,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 374 [14888738380090903355,11153479357955897302,4749580140695512094,11437431771556744776,18162624504815044164,13599410489638456208,14342608637415571632,828599800628820383,1161393714626629815,1950596553425763150,1305500634919803665,12961674823033647287,16396267281663504569,2164965575356201136,3524267612872683703,11172035525169262531,3617277685305904651,1084816727360473902,10439094876427190450,8871383164477372342,792017600120749085,8277815817033653003,12962357184789453595,15255164531388386872,1202709370221310417,724545285502657294,12759173964326908641,2151663011471727377,11581583552040475917,16208933035929814085,3853863373076367093,1033502031458155317,6392034306328122763,12806731058352188325,1535983329297412568,14323896830994271436,13459787970851685040,17921383468172178904,8092635]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w4,w2,w17,w264,w176,w29,w255],[w32,w3,w2,w17,w176,w29,w255],[w480,w3,w4,w2,w17,w176,w29],[w3,w4,w2,w58,w17,w418,w29],[w215,w3,w4,w2,w17,w332,w255],[w215,w3,w4,w2,w17,w418,w29],[w3,w4,w2,w17,w332,w418,w29],[w3,w4,w17,w418,w176,w427,w29],[w3,w4,w2,w17,w418,w176,w425],[w385,w3,w4,w2,w17,w418,w176],[w3,w4,w128,w17,w429,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 474 [6073407521394318404,5322205109548997694,7573634970044587259,15825010066517851131,6030323409567893979,4903218648364932285,315327900409902053,701204794730815076,12877123619356992912,15399431886273745588,14115763812179883080,8885872730074493983,18128599678444993627,10570708893551898875,10932405698567934129,5425588647272355001,7393745628051397753,13171537062743172659,17610310834235296456,12360989505282795299,2122799280081513452,12733661963545161819,12424474019904141168,11086862494693063675,8751012474452208652,13381796179600690297,12930647567010818485,12733100061659040624,5412514543115549584,13248391364715261965,12748490839518720181,16983268514983898032,13524480911470212016,13533212408133958848,792916250635320251,13520087284564669711,13190686574412323725,13527634312032055531,13978082261433962443,8578527962749725629,6655437045294128220,13514558509044071644,13527683929116204046,13483709097726401788,5502289042348956859,13500977824968912699,2164176298426010368,2112192295695263078,4709543339741365]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w23,w53,w3,w128,w17,w29,w255],[w53,w3,w4,w128,w17,w29,w255],[w244,w3,w4,w128,w17,w29,w255],[w3,w274,w4,w128,w17,w29],[w3,w4,w128,w58,w17,w29,w255],[w215,w3,w4,w128,w17,w29,w255],[w3,w4,w77,w17,w429,w29,w255],[w3,w274,w4,w77,w17,w29],[w3,w274,w4,w2,w17,w429,w29],[w215,w3,w4,w2,w17,w429,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 408 [10016158424947208016,306450509412414725,1968161956321843376,627560898864260357,52641378126071086,291402467383313669,12803933985327569072,5621911930428630272,49552472736993467,3110645093941501963,1009281312816651740,2729303193116795083,18288940043544305376,17419376956905258855,12416904775862187488,17655521701788692603,5959023487097338844,17921249331249515278,12731705960278218098,10046276685703552256,6740670847415047563,4929188483761417388,3425929476681993068,12465116907105138615,12889454967982701532,16144995133495320072,628446446713486256,775710654797505054,8867063964301789966,14672973308468524207,207731704228344257,12817828252898943646,536455760658416071,6599776720133414715,8265426792753267055,8087072960658033451,2841779073009611440,454707376603443489,12322623371620673038,13143664170011159552,8554225097428874858,3133017340315929358,60430]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w431,w3,w4,w2,w17,w429,w29],[w23,w53,w3,w274,w2,w17,w29],[w23,w415,w3,w2,w17,w29,w255],[w23,w3,w274,w4,w39,w17,w29],[w23,w3,w274,w4,w2,w58,w17,w29],[w23,w215,w3,w274,w4,w2,w17,w29],[w23,w3,w4,w422,w17,w29,w255],[w23,w498,w4,w2,w17,w29,w255],[w23,w3,w238,w2,w17,w29,w255],[w3,w4,w2,w499,w17,w29,w255],[w23,w4,w2,w500,w17,w29,w255],[w23,w3,w2,w240,w17,w29,w255],[w23,w4,w2,w17,w264,w29,w255],[w23,w3,w2,w17,w292,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 494 [52841685859740859,12635912111177576683,16983210192734700981,14348400227910354688,13429506356446817405,806201075994668553,12725924299424151299,11171953153465204224,6944607065574405376,13381412435655864800,16085521164832621579,10644698769963332272,12734706065205149279,13371944718010355187,10426089579008954003,17354548388394791097,3100480966372596586,8085737230262137643,16477610747559540491,5388207211176790914,5276923830827875357,872320765368747019,13045670626574063701,2114354433746187960,6320996369804131084,4072726873358579083,4677469084846700723,13081643529637410355,13077323965566626899,13450856855298918464,6159610972285021091,16999764415089378104,14448970492314510667,18157259501388223709,12733172261845105547,6319351536866908088,12746128699641412021,16515715350024825016,6072351139062699952,18108342866674578908,15823111398142889151,4942330494862510555,16841501206433256853,4841903099288607825,11077083055824379491,16097006586065924932,13693633440]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w501,w4,w2,w17,w29,w255],[w3,w274,w4,w432,w2,w17,w29],[w53,w3,w49,w274,w2,w17,w29],[w53,w3,w2,w336,w29,w255],[w53,w3,w274,w4,w261,w17,w29],[w53,w3,w274,w4,w2,w17,w265,w29],[w53,w3,w274,w4,w2,w265,w29],[w53,w3,w274,w4,w2,w17,w266],[w53,w269,w3,w274,w4,w2,w17,w29],[w53,w269,w3,w274,w4,w2,w17],[w3,w274,w4,w502,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 362 [11076918164282298851,16543099386764190494,6600933148557991489,4151081955709639579,1011929058214328107,3653311723138613727,3110582307059233294,232420886877672240,3110583314218119391,3490817526648733851,2159444619541089027,12745391113988727624,12623039169084416489,2189277970698018407,818260459044889063,16625852962508272,827819563810524171,14389247147533718448,12745199100263796480,3484793934144666000,14246513816424724880,16625968823275269,4253019286175255644,13898267742802870477,13226327993063575045,13186570570167533685,724862961059918514,8102222505041541902,14178671599633199328,13835312251444310709,10185994526879036869,12708308285818428252,14470166759690449171,8277681016371231493,12682612050805655087,7983525414470094337,6780474766317856224,7693]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w503,w3,w274,w4,w17,w29],[w244,w3,w4,w2,w17,w50,w255],[w3,w49,w4,w437,w17,w29,w255],[w3,w274,w4,w2,w17,w50,w29],[w60,w3,w4,w50,w29,w255],[w3,w4,w437,w17,w50,w29,w255],[w504,w3,w4,w17,w50,w29,w255],[w3,w4,w2,w17,w438,w50,w29],[w27,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 422 [135841234292980514,12500600586827246878,63627759117499309,938451986741396222,15897974672066325261,7690653563816557485,16157522636848739840,12876547986475060144,2088662322623074515,6378986816819194731,12808837427447040907,6982462751371604152,4251638568204315499,780724542428076559,193702074551122702,3099240764403671191,13203212084907029171,15046527708262698275,16602552970364267312,16408308914782215670,9207361407049390785,2189285136409486878,12815193683588448199,13310583221014092488,16768426807794251955,4290635819525398737,13310586304647399610,18429240633344440499,7184291232064066231,4251648429992403894,13820071376011837904,16767433270105781171,12814380190251135920,13916054510154142643,12402259147663131580,842362637652831419,13239311525677305351,16984129482157423547,12825160755719561152,13527664291457338891,195266313069623053,1265830983734833840,12685985954493313026,13357122001091352499,466583]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w3,w49,w274,w4,w39,w17,w29],[w3,w4,w2,w505,w17,w29,w255],[w3,w4,w505,w17,w29,w255],[w498,w49,w4,w2,w17,w29,w255],[w3,w4,w82,w2,w17,w29,w255],[w3,w49,w238,w2,w17,w29,w255],[w3,w4,w506,w17,w29,w255],[w3,w4,w440,w2,w17,w336,w29],[w434,w244,w3,w4,w17,w29,w255],[w215,w244,w3,w4,w2,w336,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 433 [5480304274870767419,8152096648304999179,10529610202254389771,1011967461596117367,8133702185092085563,14035102873192696587,7713271343135314630,1011918395719465131,7726952897635321528,13219163002344224363,4231892299819022006,4254506622286293835,12891181256553622541,7740392665611986614,13218259345520112870,13219871865277672032,7400511961737718654,7718093393855569003,10040923463482198123,13308631824179705227,13889882667508360880,12360887633221762498,5226058937677164728,13744621796553602218,13165906027724465844,12950160899816468713,13453098862184544390,13165906027724845882,9207431733412156387,7521547095216416286,8641127540849534990,11212567854637279211,13199548252658834267,1011991563912555314,8210823750279016412,13910230431394827228,11541366556200809245,12731876512738884155,820202356962735030,4254647152829926171,12952283330772779185,13104842355963453624,18357832803241845683,17025410583771933760,7699710423578657271,6734954425474735580]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w3,w274,w4,w2,w17,w336,w29],[w3,w4,w39,w336,w29,w255],[w3,w4,w507,w17,w336,w29,w255],[w434,w3,w4,w17,w336,w29,w255],[w3,w337,w4,w440,w2,w17,w29],[w215,w244,w3,w337,w4,w2,w255],[w3,w337,w274,w4,w2,w17,w29],[w215,w3,w337,w4,w2,w255],[w244,w3,w4,w440,w508,w17,w29],[w439,w244,w3,w4,w440,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 422 [13382922079439133595,1012072911784491445,2245971488499498111,3130814774235565559,803644093034607283,8212066749901640210,9358310829918958256,8207436611981151854,16097622138778937260,2189285286524907393,2098022714912238695,6248943623623872172,7353827933362522987,12817445800083764747,14462948157835827384,2118603659908600355,15525815327887418891,13308395016512715457,4254647704161398960,9203942260716018955,4280655854376628406,14352722203193871243,13380390110252086717,13020665961851333433,13507054731539820816,8636793627155227579,5063957975633103836,17023886709494674662,17009699373733073126,9067548894822255351,4159559533952994078,12876552993868848027,13331554371132664628,16190882523293717170,10609003938267602416,2189754232707025678,4748498621066798180,16092840302570901278,11403652196744451217,10440784930284736997,13524509451613483493,5832372353375194032,13609818498081820427,16983280562551697643,13491442784422047920,12910460266995480507,14199699588904659824,509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w60,w244,w3,w4,w440,w17,w29],[w215,w244,w3,w4,w440,w2,w17],[w3,w4,w440,w39,w17,w29],[w60,w3,w4,w440,w17,w29],[w244,w3,w274,w4,w261,w17,w29],[w244,w3,w274,w4,w2,w17,w265,w29],[w244,w3,w274,w4,w2,w265,w29],[w268,w244,w3,w274,w4,w2,w17,w29],[w268,w244,w3,w274,w4,w2,w29],[w60,w244,w3,w274,w4,w17,w29],[w215,w244,w3,w274,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 428 [795870253479407985,8133708394186869623,837102666798297266,13478851229352245003,9134867806279463099,17018588335581606583,16122812652942444381,9065998763401854421,12762018042277388471,802026047548276912,1205206244391588363,1857479147315596811,14851940361611119374,1951097336557199627,824477458621340433,12819353474588962999,49837566600460501,10511132815397204242,1012416769314065921,1221831037719470091,17829751680858632416,2158856443778739984,6630643694237299497,18083293567496540971,14246513816610332459,14250428344051715077,16198668330603955652,13851680503461970864,10511203875032161285,17489459990298831674,17498619574933240093,2157258368386003060,16645432821749512649,13098954526379934192,15051165269680943221,12626693680287909320,505441522279198221,8122025831498979088,13596567519484119819,13189795051765544816,4284958490837957075,10511279347563880631,3110710841472454142,15967432982801536015,1143346936835602909,15410947574862790900,8920448413837491669,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w509,w3,w4,w2,w17,w29,w255],[w244,w3,w4,w2,w402,w17,w255],[w262,w3,w4,w261,w17,w29],[w3,w4,w2,w261,w265,w29],[w268,w3,w4,w2,w261,w29],[w3,w4,w2,w261,w17,w266],[w269,w3,w4,w2,w261,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 325 [12370159772015583020,6954464417693728954,13024056855662104235,16576455051090837683,8120243063309250736,2093595170319675575,13308394438245686252,14345203163930953302,10051973567410585836,16653861975404601403,12805337596204595376,3323907970338762981,4476630693167895073,13105768488206270640,1153044537095078343,265777253496914176,17717561228864499771,16551263843128185168,1207775092021082881,18328256831144266798,4507658372579334,16225643606939024129,13611481029478847184,76568777498932671,265732925451942672,1355880679090536507,16234647714307058958,2025578724003484371,15195430688013572941,16551262798639968533,3098805301903622191,1093830333950868225,7701]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w3,w274,w4,w39,w261,w17,w29],[w18,w3,w274,w4,w261,w17,w29],[w3,w274,w4,w245,w261,w17,w29],[w3,w274,w4,w2,w510,w17,w29],[w511,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w2,w446,w17,w29],[w3,w274,w4,w2,w261,w58,w17,w29],[w215,w3,w274,w4,w2,w261,w17,w29],[w268,w3,w4,w261,w17,w29],[w268,w3,w4,w261,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 474 [13597972221382085403,12831400901139876645,12760605126748687140,803277987314208967,17950770373433835040,13092370094490894617,5425467611339774764,17477380717135536306,2174307587260619531,1806274524116136161,6614480786871229198,5426029732628974354,2022916337332790450,2387667230045376845,1256823849641681375,12804210649772141355,10789698607827628988,12867429663103851713,1259689543340724756,10541542109979091067,1015305590312898891,5430157849998308025,5409388440146993724,16080994431441976334,13964276770748347553,3264283754782370332,1422206959077112849,2071953570148342731,1013893422834168234,3104019271164964108,12953114151834297010,14240909311593026500,11664158236743766419,5465105742619067831,2386920297866161275,1318266257724916113,14324754978283011105,7646532789540869328,121849741359255339,868087690330353858,868204399027752523,17347874217395420763,8875753533202956501,1207259442468098316,3245983154603560059,13911830410308886107,74843424997691584,84744711323177019]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w3,w4,w261,w17,w266],[w3,w274,w4,w510,w261,w17,w29],[w3,w274,w4,w510,w17,w29],[w511,w3,w274,w4,w261,w17,w29],[w512,w3,w274,w4,w17,w29],[w3,w274,w4,w446,w261,w17,w29],[w3,w274,w4,w261,w58,w17,w29],[w215,w3,w274,w4,w261,w17,w29],[w458,w3,w274,w4,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 411 [3242661016778104411,1500029709731169488,12804211842764427597,12762282932802270140,2860431265579650076,12686971434296652513,14105521682803429888,13898455971339826120,4256390641462875923,16833498403501219021,10482143496086560372,11080851184835741970,13597974662483142494,5425450019178460604,14466618741493866672,12771024485627862515,3264283725002820636,5627738239845612561,16410188726583103771,16833924072712117904,12951422005162876529,13601168615158430901,14042545457009081364,12826445327109001936,2269599704142658579,15185875096797320129,16071367698736990681,12819416924153036705,14173305073833998276,17350038158145209527,2157418269427715344,793955005721861931,17406285620301775164,7879919429813866256,3309351797877594989,1015346214657346379,11317811462422688711,1085638887958539677,17496712008715455425,16929329986138885392,1222940119039917977,9286191713546735500,14752870718444224039,16293585750034615065,11080851184835741968,8206027550]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w274,w4,w513,w17,w29],[w262,w3,w274,w4,w58,w17,w29],[w215,w262,w3,w274,w4,w17,w29],[w268,w3,w4,w2,w17,w265,w29],[w268,w3,w4,w2,w265,w29],[w3,w4,w2,w17,w265,w266],[w3,w274,w4,w39,w2,w17,w265,w29],[w3,w274,w4,w39,w2,w265,w29],[w3,w274,w4,w39,w17,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 402 [4254717522078380513,2442954930484089147,824360073708953870,17849937691575980258,8960789404076610064,13963328970317524859,5439023661551436977,13236273354626530427,13530979051177540352,12837244755455885767,341952259635469253,14328122713590205195,7921123090393791435,13600005679743876110,16076860132073258221,16479112559282468560,612734774334291633,1259768847814004745,12747323918863352767,1841982727548568037,6591432631936293134,9803755879664715006,1246362088575011072,17397822311436849531,16553067605208043355,208783744901820447,5488488268737559297,1999905499741450928,1277915468145278833,16479077564801741935,14179426079590534256,4327422228296939204,13095541600056058145,7799131439981731004,1255397552188338507,14101073570750464281,14177858553082809875,14610083168914751763,11298296411953621450,16796474880795712715,10561666515451256434,12475405793]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w3,w274,w4,w39,w265,w29],[w18,w3,w274,w4,w2,w17,w265,w29],[w18,w3,w274,w4,w2,w265,w29],[w60,w3,w274,w4,w17,w265,w29],[w60,w3,w274,w4,w265,w29],[w3,w274,w4,w343,w2,w17,w265,w29],[w3,w274,w4,w343,w17,w265,w29],[w3,w274,w4,w343,w17,w29],[w514,w3,w274,w4,w2,w17,w265,w29],[w263,w3,w274,w4,w17,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 386 [4308709873783979185,11298296287134861724,4328216100137049291,14344221671928458396,14788576240715209753,17840887748340693913,1822683474565749789,12763549599164735819,1711108119007640757,11246544055100028081,17566505596171182411,16247611628207184925,10800136642732562354,4308760729932644764,10583900160748469433,1050380745550797081,16270116970110194066,12948888841172402207,10456434139072619452,12948378257489533201,8623300319099730323,14390908207491695071,2383461091541469979,14752047118932429505,14539791930620497081,13024264557721392838,4295515234972059575,14500477135292808141,15861111372276177353,13894132599342678495,14752871817938858433,12745921567875009306,3008899111060289991,1858228725242453806,16329097983377382523,2052267183591252145,14683899834345176092,3008858215087280659,4257569279458455777,1208019211498811873,4308887366900576271,2157240718258724625,6709782967083421501]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w263,w3,w274,w4,w17,w29],[w3,w274,w4,w245,w2,w17,w265,w29],[w3,w274,w4,w2,w58,w17,w265,w29],[w3,w274,w4,w2,w58,w265,w29],[w215,w3,w274,w4,w2,w17,w265,w29],[w215,w3,w274,w4,w2,w265,w29],[w3,w274,w4,w2,w17,w340,w265,w29],[w3,w274,w4,w2,w17,w340,w29],[w290,w3,w274,w4,w2,w17,w265,w29],[w290,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w343,w2,w265,w29],[w3,w274,w4,w343,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 482 [3234042898372741905,14644363560496510177,14186844676170649147,16229880094450071280,16069107420021253041,16085939206791296977,17476485179356989905,10316414089913515163,14382609676317302265,17638568705128110340,12819437836659796904,14245978394970683333,13242490315712480695,14526295416665064644,17315298625483918452,2157571752106937885,5523938484115595212,8163748362511395660,18141316422149294988,3129471728276700445,2161401589840833883,8340768060176026750,14030042019418370273,12415484033120777416,7849061036888845740,5543215115693190508,4896487979819597743,17488239051468300108,13969889812330269787,5518300227627130357,14031494463223467083,6565822387826073076,8965660240024198012,12746526921827271879,5490652962327153010,12876109262948627123,14466904200840524996,17398754331904056824,10325756203913494045,6709784903556013558,6578824599365345759,17504141463118376301,10097877534694821405,16634831120212549516,9139711085475452097,17110520015749639500,5714110215977230156,13093016026344638666,5438972521996924348,1639839451925889985,12947913804568663745,4362928170173968659,13924019625929925087,14671827339835126035,11258097042025323579,11298296488511904971,7826196311490665531,14537984570214827713,4268352299494841369,16270726781417110477,17361903491544380352,16086609323267923741,1265]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w514,w3,w274,w4,w2,w265,w29],[w263,w3,w274,w4,w265,w29],[w3,w274,w4,w245,w2,w265,w29],[w3,w274,w4,w2,w340,w265,w29],[w290,w3,w274,w4,w2,w265,w29],[w455,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w443,w2,w17,w29],[w268,w269,w3,w4,w2,w17,w29],[w268,w269,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 427 [12717023214351141723,14466618744404444083,8871160236386229747,16270148741184860897,4308602595214737439,17478207624240352014,1112140574908211510,13093016039919124720,1492856478591923644,12961723754923286332,13924025810399461655,13914699939811630579,8988936318305963539,8956617855927606046,8970127348871228524,14178950641933153727,2157571752106937348,14924358281390579487,15401450768138259532,16275989120876394198,16280264110709169159,14465565160938348016,7875703303153065464,10371206566843862092,18055457902596752628,5530171818186329885,10787467754967200223,5518516727018872700,1238136649590369100,12747369609485029010,10936877074869635479,13174947691294725902,13373113347812973429,17130580332270857074,13339089468467703159,8264869799506534770,2267977442350680907,8264868058243148656,3130761191982674289,17837756537736902443,5438183905437884461,17325471276610771787,1665143778543986530,2267283099719229303,3125548681620486000,17487545915524641463,1030123777208026946,13551819488486235739,16113930014249954295,6611334794815862530,11475998699122852606,18140811077002162185,1171501]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w268,w3,w274,w4,w39,w2,w29],[w268,w3,w274,w4,w39,w29],[w18,w268,w3,w274,w4,w2,w29],[w60,w268,w3,w274,w4,w29],[w268,w3,w274,w4,w2,w58,w29],[w215,w268,w3,w274,w4,w2,w29],[w458,w268,w3,w274,w4,w2,w29],[w458,w268,w3,w274,w4,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 398 [3321768737808625945,13356492712603011865,17306762810454683927,16216355101996265803,8868005000665337713,11079955793648908569,14752870718451605854,11068787729864932121,11081406951545956764,8775000983561903247,13597969340398727657,5425448919732893111,13530915242330534832,1707211480222275863,2162536770410955033,1237914723208499774,12817629993771113953,1290015468240452380,5408423794307293585,17954492257096248107,10936349240569437969,13240839484032029407,1359972483640832199,207015806499525811,1842130857213123588,13212274284068049275,6660906883464262836,10720705725281171376,15068782612283206414,3246230674649891046,17820794268369271820,6601350926026131741,8726015902266613529,8879915163453364601,1207264595716176657,1691965306348369694,14481820385396989463,14752870719525866473,16689280064823311129,209307917083545233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w512,w268,w3,w274,w4,w29],[w268,w3,w459,w274,w4,w2,w29],[w455,w268,w3,w274,w4,w2,w29],[w268,w3,w274,w4,w443,w2,w29],[w268,w269,w3,w4,w2,w29],[w268,w269,w3,w4,w2],[w268,w3,w274,w4,w245,w2,w29],[w3,w274,w4,w39,w2,w17,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 388 [1230291106087901457,14636159929892858270,1233547471371875249,1015869240242556441,1422219052807080795,339090557483305851,10501399803728001851,11052165519873477649,6583023991713679707,1359907386859321289,10937406739528550804,12747369609485195022,14373158705669065111,8750750777275498359,8482203141856686111,8410919632414535003,15046201241033291595,581773037758300354,1015416413436206087,17798780737935741159,8452977111749046317,141770993792259952,17552058936132087,16481136011628274423,17798290602852345264,1360012745712271361,1359994664335143193,11457691518377067002,1359824652849931001,3310254509569205686,74843464761545137,13236492418344385339,8888921882251479831,3277235930535868337,18141309832627794251,16244901099175186733,6614480790103986546,3312138827463725511,3247426413530270673,1232983796816418577,1662235849377322780,1513230]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w3,w274,w4,w39,w17,w266],[w18,w3,w274,w4,w2,w17,w266],[w60,w3,w274,w4,w17,w266],[w460,w269,w3,w274,w4,w2,w17,w29],[w455,w269,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w2,w17,w291,w29],[w290,w269,w3,w274,w4,w2,w17,w29],[w3,w357,w274,w4,w2,w17,w29],[w269,w3,w274,w4,w39,w2,w17,w29],[w269,w3,w274,w4,w39,w17,w29],[w18,w269,w3,w274,w4,w2,w17,w29],[w60,w269,w3,w274,w4,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 390 [14559921102307244481,8196122269509205177,11272807224557041564,6805187176440129303,1355896072791968603,1256909037564638385,1422219051210058524,1016618214258471196,17378815787706226460,14644363607855430113,13794773534450847291,13556135109935447574,14244923963824935196,1043019738980486644,6596747880292945548,10118581813358988541,3131323366338250951,14358029268431940427,17925092613206771464,1783743386360470285,2462898095306908383,5416577094417849996,17926797652980003193,18256340048679809069,5449311233374734683,2382970119317564203,11046005604492069785,8280303843566058380,1307489610345226975,4330059127997140769,12786066882853546795,2453066686257547724,14660036752609612407,1043077989219671159,16650315209347501681,13268413133677038629,14684306401915518068,17055661160244391441,1015974690147737969,16244989046273330123,8338260439539455856,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w269,w3,w274,w4,w245,w2,w17],[w269,w3,w274,w4,w2,w58,w17],[w215,w269,w3,w274,w4,w2,w17],[w460,w269,w3,w274,w4,w2,w17],[w269,w3,w461,w274,w4,w2,w17],[w455,w269,w3,w274,w4,w2,w17],[w269,w3,w274,w4,w2,w17,w291],[w290,w269,w3,w274,w4,w2,w17],[w269,w3,w357,w274,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 464 [1246112473064135643,13370925807258624331,2068767092437204413,11686264619611663307,653830896047403339,16085779433074700347,12876139614321232674,5450761638594787266,15842410754270748556,6618316452264615548,6727669943216397180,229119681309199228,16102558652284238923,2534947366077465602,8159418364942560752,13243131896672727735,3665909707223520981,4325080446846861012,3110671424458001943,14468231046621785453,12819177196197437336,17144498813350630066,14684931140545949175,4268053047419157595,16085841018074774571,16085765030858766130,1422219053206730802,13480082634529948107,4328453046048734227,6614481234132779233,4344789551160275403,13847208778492087851,14064165265405328403,1360012518609719745,16094719278074051356,6592281338453675570,3099371510666813275,16094777848618894047,14466618718659195458,14469660107060332408,8968854705170510823,10127748441794410364,14425838688346358815,5691756683771902152,15619644098034240603,207042634888824277,13313402128089793722,16081101010813094914,4818724317047944258,14884270243433233430,17110351417645127095,17564801357678129887,16085894894096319533,17430275083893000770,10350166916951174157,15871494001765435598,15408466705533560542,3313245109544153582,16773508141013983188,13823161626690596336,3119670132496451781,1423184946011484855,14255538546730910657,33706825887812728]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w269,w3,w274,w4,w39,w2,w17],[w269,w3,w274,w4,w39,w17],[w18,w269,w3,w274,w4,w2,w17],[w60,w269,w3,w274,w4,w17],[w3,w274,w4,w2,w456,w17,w29],[w3,w4,w2,w456,w17,w29],[w359,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w39,w17,w65,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 417 [1424209793304509463,6614480790103987137,17564402973831973835,2167655554958314320,4256248247492851959,11285118027605139772,17317149205375150027,15289144878046844205,13599125759415012119,11275262819418536387,1086792048776964043,14806084163530234997,10104967156862908219,13095549305053437756,339090568512476100,1232879760036608827,14186651210751921099,17157791957903224315,8337209033049951132,4259868566330098399,1260089490160732987,2070725039178071575,14653529404837346059,7787055974699897570,3312135774215410028,16942843412062605777,1491294770501136050,16478918568953651490,815765002910941456,7794828422393527598,8632165419659832523,3364803214186766973,2643861599937409209,2469430519463855282,8591757680103198247,6581216970886707564,8215463245313341259,15141430886163163947,2833572741224905177,1022196027979279863,16191111559915028959,12732153032132208928,1018132902732049587,3310463625387357665,387392149]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w60,w3,w274,w4,w39,w29],[w210,w3,w274,w4,w39,w17,w29],[w3,w274,w4,w39,w456,w17,w29],[w3,w274,w4,w456,w17,w29],[w3,w4,w39,w456,w17,w29],[w515,w3,w4,w39,w17,w29],[w3,w274,w4,w2,w17,w516,w29],[w3,w274,w4,w448,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 390 [1274819638091394529,1360683511894978059,12817875735981403634,12889614471091069408,1953192871458835216,2166479982917532427,14400756524482896050,13388272379833729203,4364799942916449228,2670480384992384713,10891710585345542923,14662895646128326972,14100974670596636107,11284265625411243193,11281866890701224395,17842260931730248092,2453119965859012909,14524310057141907641,11120196133133883849,14009605697233270679,16653910932267123123,2164857670678027809,2819892380442979362,1290596238519736590,1327469120415976219,16192348413761230537,2193790740495214546,2171054007800205794,6591884180742844905,12257885366832028619,1491055747785863393,1014067664742526990,13596615195494625835,2435140952490969884,13797042517558698318,17371177339861840151,2516156164540957229,13020435710180648113,1216660391014347716]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w3,w4,w448,w2,w17,w29],[w3,w274,w4,w2,w17,w360,w29],[w18,w60,w3,w274,w4,w17,w29],[w3,w274,w183,w2,w17,w29],[w3,w78,w274,w2,w17,w29],[w3,w274,w4,w2,w402,w17,w29],[w3,w274,w4,w2,w402,w17],[w60,w3,w274,w4,w245,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 376 [12736967801078492683,899328084449411788,3364801470364613579,5407735039874969266,4326968839860528306,8871564345944579100,5971504467165322268,3311748563667856892,14538146323900605157,16076850311510213819,2500108190235167010,17369868923984089778,2360205935742457133,13197553657342271762,4254524076047085084,12890166010668310818,2205525465480506905,2009658878052930323,914239071911108121,13387844963996277534,12748284044090514620,16253981480483618318,12805870718268288498,13597976254792055985,12775334050183034748,13219106156749475348,8587829126739399347,1952195612819270433,1217023804320062225,11294106249077705518,1422259666647370769,16254533088258243358,16270264625257845105,16334852862459637939,3223647399949572880,802169741057532190,8182603129355]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w3,w274,w4,w457,w17,w29],[w60,w3,w274,w183,w17,w29],[w60,w3,w78,w274,w17,w29],[w60,w3,w274,w4,w17,w469],[w60,w3,w274,w4,w402,w17],[w3,w274,w4,w2,w347,w17,w29],[w3,w4,w2,w347,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 345 [1025636795412165089,8987438606564051729,1230291491643006135,4268172068533434126,8736440453692879801,16253794214939922809,1950369998285496176,2203302214375617457,824697072082031079,1419445094856954039,4268029458542106974,16794399174984350667,1290033426952429169,16085624340150872478,12759174318630244450,8208107445834955537,2193791207489671454,7124478960673559017,12761812777166795025,1290596238424322995,13596752730757405889,14653529404840020764,3391560322250826254,2022447714264882677,16938779466695381325,5414088375616089778,12761297578123989522,16191112320551817442,5561042901503453650,14662536889072626891,2355912903839456459,5413993104173838002,15051677765205025357,2034636630592790052,15335254611450716493,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w3,w274,w4,w2,w17,w241,w29],[w276,w3,w274,w4,w2,w17,w29],[w215,w3,w274,w4,w245,w2,w17],[w3,w274,w4,w2,w17,w517,w29],[w3,w274,w4,w518,w2,w17,w29],[w274,w4,w2,w58,w17,w264,w29],[w274,w4,w2,w17,w264,w29],[w3,w274,w4,w2,w58,w17,w249,w29],[w3,w274,w4,w2,w17,w249,w29],[w3,w4,w2,w58,w17,w249,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 509 [5056965562581363884,13142312246624792050,2157472823309903797,18142668328656403357,8134116859886416429,14389600533635838507,13363919477531159323,2320203427892556981,3110739543567012395,16111115228897988889,11664079610686941794,13992111861628079650,8136077709346386098,1700385720402469599,16122801671654963470,1006470820140027389,15542593974650501950,12988115772272785330,8904375941702598103,14635321615310518651,13092463006153031995,1491055475584781340,217214780115632459,3103738991621497203,12804344154817675745,12808683452953246897,16260828418742731164,3108209115915289346,3321724351049441969,17946416843665029015,3312747059730830893,16070864343538727414,16110065121773973874,17966879787082183538,16824176723370141485,13392539361014312368,14961485152683274477,18239008011680007120,17569125847792869855,12046552693546649389,18282960665439859423,10934300038926274465,8277553640402252095,589407995103227389,11105836942480212703,8874393607727462329,2277640251280425695,15826203089211080122,2159894755637075931,2512860486967065355,17634058442004886735,16702249214885517357,8969779127858480565,4574386718997609855,3543762794867084435,16090372409689656473,10658787436017922098,14030037496070480169,5501197491376538808,3311489891414453068,17977129660789743480,3312816328963369005,3311492956958996920,11037076638695029192,8939249125579914107,11059033974664821067,16264695]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w3,w4,w2,w17,w249,w29],[w365,w3,w4,w2,w58,w17,w29],[w3,w274,w4,w2,w58,w17,w292,w29],[w3,w274,w2,w58,w17,w292,w29],[w3,w274,w2,w17,w292,w29],[w32,w3,w274,w4,w2,w58,w17,w29],[w32,w3,w274,w2,w58,w17,w29],[w32,w3,w274,w2,w17,w29],[w215,w3,w274,w4,w2,w58,w17],[w3,w274,w4,w338,w2,w17,w29],[w290,w215,w3,w274,w4,w2,w17,w29],[w519,w215,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 460 [16103774052670431100,17623394012187456146,16111226205511637293,14452859536347219858,8884607335766291143,14526348269312212783,8596415025835724468,10583313548475865420,13580459178192763818,9430389514099791049,18143083103177700558,14180001303395867131,16111563584695682967,17940471785868083042,10923250623580835984,17984497057144450553,15983549053362497837,1886438125785184986,11736268176402886137,10441510738105871858,16810986948109060428,12747732845593812848,10441927723764559351,810256066441522679,16400343722502101771,809273477637007794,3752307273897396526,12037549675897117753,4483773992726049503,8765990556655623691,8277390410787431135,16069063570241498612,13369548985415474834,18148331801441938322,3312866115343587885,12817134188357685079,9430419434545145780,3665781998120143117,43199210182114195,16207048694381191903,11736234455008480222,8606934351707561885,13238786166021293855,5726212111918938519,13813299539210319738,10876438819715878399,3310400475914513166,15968233319983610200,16337255909348224505,6590374663474319856,17110520197526875501,16680803020509548077,8352838877557259985,8408826395726090719,8134265588860529451,3311465273994495865,10096638127101492474,15834852961567603279,125279482111216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w520,w215,w3,w274,w4,w2,w17,w29],[w3,w274,w4,w219,w17,w29],[w3,w274,w4,w450,w17,w29],[w3,w4,w2,w521,w17,w29,w255],[w105,w3,w4,w17,w29,w255],[w173,w3,w39,w522,w17,w29,w255],[w3,w4,w48,w522,w17,w29,w255],[w478,w3,w4,w39,w17,w29,w255],[w3,w4,w39,w523,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 339 [3620737951529623408,12761812777028750199,16702494293108765619,1303201684412743957,14487957932974663550,16078461096014427082,12889071398882780082,16095435029780835876,16290331695693833522,11181482589940293233,13274548139816872859,14591912841619867322,7741941430614407342,5470724880586507371,7733780202079237739,1144392503499302251,10749514408569216576,17906506413654295010,17356709597356478221,13245563404126457388,16190673417034512339,12732160489513668545,7729403113344848304,9273112571473460587,1948681091086201928,7812455918597839627,13144718004791128546,13295101847936343072,2097411578440220849,2869316791540915003,17345561947257535758,15627736435124820781,15037713596792485847,12758180708288356535,16293585747711933617,8650835313205911193,8185602149101736930,513394455]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w524,w3,w4,w39,w17,w29,w255],[w20,w173,w3,w39,w17,w29,w255],[w20,w3,w4,w48,w17,w29,w255],[w525,w173,w3,w4,w39,w17,w29],[w525,w3,w4,w48,w17,w29],[w4,w2,w17,w526,w29,w255],[w527,w498,w4,w2,w17,w29,w255],[w528,w498,w4,w2,w17,w29],[w3,w4,w529,w2,w17,w29,w255],[w60,w3,w4,w238,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 401 [12815568037855562507,1018853500968975267,13817244595487621435,51440323794088163,795760003114565808,13267054184769653531,12745815227959115955,12948043420911318995,1011932275568326608,795760030545283948,13165740539772603244,9015655728169487206,13168774338732311688,4908396613001822432,14970299146909674598,9010572676623506214,13261970664970717963,7740557804133712048,12817446647248176399,12889983975478663971,16194018342839463457,14275965945583142865,7401303278680981686,2169360933307769828,12819410477308498405,15543014927514688993,900914267119019956,1953749817432411675,849811213661203420,17356603586759101454,12451235582911230159,13239651376275000354,8871565565324542412,16288424859086294219,15114576056071276465,11181325289730563628,13306900615823858476,5226058940646810506,13024056855712009099,364218409413949622,12804337752697315557,13067338337743663536,7740433537263775928,12382767883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w60,w3,w4,w17,w530,w29],[w531,w3,w4,w2,w17,w29,w255],[w3,w78,w4,w245,w17,w29,w255],[w532,w3,w4,w2,w402,w17,w255],[w60,w3,w4,w240,w17,w29,w255],[w60,w533,w3,w4,w17,w29],[w3,w4,w183,w17,w469,w255],[w60,w3,w4,w534,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 348 [7733773537112345429,2185284517180561077,16534603979597947314,2170935916265087265,2093596316337092277,12288811192409533676,13478969140131935048,434035219582634827,16262505314033624606,6157253277174864722,7126114265427848072,12268949698779222198,17013770298981682693,6248939003042293275,2288088950489105979,16589919122679706545,8135342671048111026,3389902468341163421,12804337832284608647,831852599585657264,2358315464944599563,6134661540761382433,6155108651364574667,12950630770871771570,16534603979541426352,1969962775718095729,4256999227846691070,4485895071224704497,12878549097924727782,12745588047187665938,4254506622054419996,16221528153673241009,11088156336299348257,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w78,w4,w402,w17,w255],[w535,w4,w2,w500,w17,w29,w255],[w4,w2,w536,w500,w17,w29],[w215,w4,w2,w500,w17,w255],[w537,w3,w4,w2,w17,w29,w255],[w215,w3,w4,w2,w240,w17,w255],[w215,w276,w3,w4,w2,w255],[w538,w4,w2,w17,w29,w255],[w215,w3,w539,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 366 [1433339167374900763,17382509057786584780,13915631477687326253,1967370126334631116,6759275266981759758,849811213924375532,13032908106177924363,2171531961456190672,14806461519391215051,5558090496801078061,13598545076177342434,15336925882278534589,13032774917928369588,13165524407800747229,13670589737434919640,15336114450710575037,13072678527583329874,5903575576858771391,13077182127205612334,4072147534907989437,13454700942101225944,13067674525128505530,6392111663392108777,4683135267767651979,15471408010230945069,12810403162683926194,6318802261517228727,7235950583045346373,18321178019204787038,6248378206519139584,12819951079363424991,11268815056065728086,2165121286497725214,1948983437048897051,1954030205297134366,7718637728331164574,2432438696796822302,2457855606019633328,2048288986479926300,3322578088979356956,2169744481152867421]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w479,w4,w2,w17,w264,w29],[w479,w3,w2,w17,w292,w29],[w32,w479,w3,w2,w17,w29],[w4,w2,w17,w264,w292,w29,w255],[w2,w17,w264,w292,w29,w255],[w32,w4,w2,w17,w264,w29,w255],[w32,w2,w17,w264,w29,w255],[w368,w4,w2,w58,w17,w264,w29,w255],[w4,w2,w58,w17,w264,w270,w29,w255],[w259,w4,w2,w58,w17,w264,w29,w255],[w389,w4,w2,w58,w17,w264,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 318 [12818668248651992187,6798110784987050183,18064746912920679135,13323208849042946861,6754754972003229117,1043598693596126091,13220233008824817051,8614011746183595351,8457161327306123,5787331180055167163,16175591459707179088,13034889933267607120,3310677894012385144,5670841013274746827,10624800291005865572,14042218337948484654,14699666700227664208,8052355395917692411,15825002315205755615,16522631671346776539,16091912460793144724,14042102583870223776,2204163333125709461,18157182168010605030,3312111633307524287,11366445388932184444,11253924559719383525,10696857386691518397,16092932963550196447,14042150100816731074,16846890854066674649,16617792129412185665,5819185212709592977,3313998908233858996,134851862619938763,16112804097650601460,3313540732862355058,12741492568888245244,15793545356259316221,15194901033306480573,16086064011723668290,3313259112144174770,77]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w480,w4,w2,w17,w264,w29],[w4,w2,w58,w17,w334,w264,w29],[w368,w4,w2,w17,w264,w29,w255],[w4,w2,w17,w264,w270,w29,w255],[w259,w4,w2,w17,w264,w29,w255],[w389,w4,w2,w17,w264,w29,w255],[w4,w2,w17,w264,w369,w29,w255],[w370,w4,w2,w17,w264,w29,w255],[w4,w2,w17,w334,w264,w29],[w32,w3,w4,w2,w17,w292,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 457 [12890873687468027385,8050639255748496829,17018524528966818779,7265114534040290015,6754751713787698139,13670199196108184388,16094789716258191725,17326156585120013250,16103480937378569517,11527981109341566674,13672294865453301680,3314013506769754005,15194877468272344445,5746509929618731209,17076519406105514719,16130635121792176863,16131099965731484673,3313473808180838098,2158296520727973831,17568331168804364112,2157502595398295356,16131099959042961472,12750221467706064594,3313540842701054687,1007347126104756199,3311621468070272941,3311802548613072206,11181865095522946926,3314033314955575291,16072834679810613118,3314308352045021410,3314314798203665326,15834935277536624062,14201835307982077403,16348062098397024448,2251215955762662384,16347853196840988082,16347922808784753918,17811157027250908656,16078398359784518175,3310394349846393744,16347787504578125739,5746509908472613873,18157365906437296863,17500723013714907116,16122092766831292658,3310412769973367266,134984972114792216,1058616335909465593,5821763913493754591,14407823689077940959,6319257123845697728,2186415754071837742,12690564058116503035,14392600554131626837,18125857855091814604,13671788135469321211,923006960800742839,6147342797554709215,15784126087845116811,4480501935280741243,13899651306168382175,1954088106996577616,17851362636729605915,584889263094706037,4467556397234385881,16140107164772720384,11670782524491954402,13373359626282589147,17848614004715437559,13399017560959959101,4674696673957457399,13671274381189980056,15826195469339188125,5341229419446542299,12949430657222270123,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w32,w3,w2,w17,w292,w29,w255],[w298,w3,w4,w58,w17,w292,w29,w255],[w298,w3,w4,w58,w17,w29,w255],[w215,w3,w4,w2,w17,w292,w255],[w480,w3,w4,w2,w17,w292,w29],[w3,w4,w2,w58,w17,w380,w292,w29],[w3,w4,w2,w58,w17,w380,w29],[w298,w3,w58,w17,w292,w29,w255],[w215,w3,w2,w17,w292,w255],[w480,w3,w2,w17,w292,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 412 [16544923475295592347,8087891206356611905,18146551277116061945,4943503251166040125,16453220897260434405,13518684439383000162,17698015335513915536,15941470864536743997,14848222630786744335,8875200978371716432,16095318730682011435,6005472953059356866,2196623219022844851,5842678126137094373,1129184450113328523,1143162304913595860,3312922260370987732,6761791274539477338,11181191843993531737,14173080084462656665,6669034532302402741,6401222306136165724,1568349175985464350,16096624513168618539,8906215725435826882,14032613587693667295,12953161321221173479,11219473411035716501,11029510758849491899,14179948024326487163,11059033944899238292,5818849785469073351,17311262574675514692,1431961843056520693,4463319550071487984,8887045989734890416,6392069388340908047,7300869489535565301,5854104839935901925,4683143090391630053,4463882236234121465,4465704142631920929,3339794188587952481,17677163031606301156,6655349510424064317,3548259147843757709,8162001381]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w3,w2,w58,w17,w380,w292,w29],[w3,w540,w17,w292,w29,w255],[w298,w3,w17,w292,w29,w255],[w3,w2,w17,w380,w292,w29],[w365,w32,w3,w4,w2,w58,w17,w29],[w365,w32,w3,w2,w58,w17,w29],[w32,w480,w3,w2,w17,w29],[w365,w32,w3,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 308 [16111930992938718175,4466122608644568770,12747732845759553441,10670117195469635063,16113755619626601502,11046310904808061955,17697833517858627223,5007610389738152253,16365616288851247333,12817440148277132881,807609229349507257,6465397801343826254,15850618029938946787,16391791704203458741,831894325938670791,11212196951771290379,10426037177999876926,16365531226665181369,3874442908984795315,4122504359437957406,2175278061987350364,17853077462438508843,15839416557746786877,10602563201048657403,2584918036548780767,8087892239270952437,2584951528265611513,11690774196518051737,65717208318966681,16581763330343669913,2180557599087901585,2189281644266213862,16194203197309342692,14847000037258298288,16112793009574001531,10673380767128681763,10922275246146303929,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w3,w541,w4,w2,w17,w29],[w215,w3,w4,w475,w17,w29,w255],[w215,w3,w4,w476,w17,w29,w255],[w215,w3,w4,w2,w17,w542,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 542) (nx := stop_x_6) (decHints stop_P 162 [143652484191824987,10232616002131070539,12804271500979966361,16892651374490271432,7786724986425226928,16135425138713463724,3110733814505664690,14461549647739428491,12748108041622368702,7790326585257328822,16135425138713463724,3102008090220884402,13747446491097271339,1660626718477249653,5470875978566776590,12879951869399297143,17009177064923196530,3967075047]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20))))) ++ ((((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25))) ++ ((stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28)) ++ (stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31)))) ++ (((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36))) ++ ((stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)) ++ (stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25))) (LevelN_append (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36))) (LevelN_append (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)) (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 410 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w172,w2,w17,w29,w255],[w3,w4,w2,w17,w486,w29,w255],[w85,w3,w4,w2,w17,w29,w255],[w404,w3,w4,w2,w17,w29,w255],[w487,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 367 [209562486023762096,16340451477177782283,18252896773511968897,4552065461776741779,12966682347178565162,16324259383014334696,16754250399699634949,5964317377493216848,9359232266493409461,3864147442937430046,5657051744887834288,7734061705321610885,12352154880473703710,2644434517012195509,3174558628850091038,16764724279353029796,12847404464305016386,17906324260376472366,7401303278684259341,16776744798647487986,3408985253111406144,9881153093952202782,3200790639913157662,13403493905876323947,13306745510044285622,9541873129560127626,12703298519912722958,13046507354886504624,16078221064176097464,22530100954014272,3351208112910172267,2932659959150078091,3335808388900342654,6794675008111425674,9648312288725704283,3350872096455569438,2452695652663647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w3,w25,w4,w177,w17,w29,w255],[w3,w25,w274,w4,w2,w17,w29],[w60,w3,w25,w4,w17,w29,w255],[w210,w3,w25,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 292 [11664800122070899592,9394412660672305966,5657152805040631598,14119605454533502435,13178248753118324714,12851914680136949541,3509148650617635365,10596400036377731584,2968118011730033563,13022772618492355147,17649856077629620772,207735070476382434,3471751025510228650,12889877385079619595,12302739190721490467,16721482419336702491,9289284104988872352,9807575244644817678,1046258476583550491,9881434741369343620,13165913634856366622,6783946522382973728,11984324394394196906,1054592242124450362,1144391393338727304,9995927975212132480,13081562017405872926,6782956165475803622]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w274,w4,w2,w177,w17,w29],[w3,w4,w39,w177,w17,w29,w255],[w3,w4,w2,w178,w17,w29,w255],[w180,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 322 [16224695820634624432,16839903548257012512,1161402218349407782,2536144588776673537,1301858099002794798,3863822624479054625,17434334327587356430,9347363833064131853,137586404776589838,13165904852285084136,15603434116293462816,3886864082481069696,17446565285254787306,10046241430791383564,3178163849138386402,16886810844156661275,7148394893684520001,9550509509011510115,6046743212849791210,5424104941038748394,1505438421704462004,12881106042103123148,3887990257920213763,10064291341427337864,16991038069771537579,1958680878724017100,12914972685772122862,11800853777854624056,10041525583504909151,14724723838195224799,483180821]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w3,w4,w2,w191,w17,w29,w255],[w3,w4,w2,w327,w17,w29],[w3,w4,w2,w177,w58,w17,w29,w255],[w215,w3,w4,w2,w177,w17,w29,w255],[w3,w4,w2,w17,w147,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 414 [16263274173343342107,2210211473825837760,12937579126818319163,14115390860253412147,11590773311963074812,1221858742335987470,8065016874377972650,14766120426042706106,10046215712905933291,7767701181501806239,13020685740171476507,16954678919971517124,4301988001139592779,11737711361381872571,1220984977892483279,13046049602363650319,8024868198434189519,894905406619079099,17434343798157086315,9969422310800390940,4903953480642026117,4995798954685811290,12812594758705458059,10040413319362426802,1969962775817019989,1056296436449897611,10063973344107792523,1306419286766040746,9077969301527100797,7740680106932002187,2022382074511330062,13081647092991570191,13309416229724443640,13454709180292885576,13169281976579311802,8886717748782482098,12881387517758020475,792667249402101985,49598420590527744,5665732843347685387,5974599857961861304,13780745556183266699,5407434128820845232,1491232346371698763,256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w3,w4,w2,w76,w17,w29,w255],[w3,w4,w2,w491,w17,w29,w255],[w37,w16,w3,w4,w17,w29,w255],[w37,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 326 [16263274173343342107,4848201065652400832,49645562409927496,11826074452427841680,5382052443620025694,16955699328552559787,4754304993545028,1957969741559751089,13259136067939544078,49551736443505334,11532311318068463280,930568430626597547,11821399209942453162,2211526811773612302,12997634177582713611,7718607979607816374,1045092518089586856,9361334265178641130,12891619004420882872,3472241991943851651,16324259383064277598,5449455664817527557,16306178272527298635,16144012685369937456,1945584728793612976,12732254567005205248,3222814514281561273,3684698771451150382,2381035323837841970,18018856965011190289,77728]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w37,w3,w4,w39,w17,w29,w255],[w37,w3,w4,w245,w17,w29,w255],[w37,w3,w4,w2,w58,w17,w29,w255],[w215,w37,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 340 [12151248472529547498,1055725682822875918,9817314074485254667,5829971891069184027,801841629436906251,2371168237328565474,12276294399473032832,3361162559351745051,13448507058742278821,16263316409335815074,12733095664689887373,6858565388916012726,17777148639771666565,18112956943133525517,5354998445145902607,4994743063462760634,3101989537164536715,928020865682713467,5887642281307074997,816003332151409565,9777815832467812432,14390561078093974149,5828314924714472784,6968944988834411793,13170972525452790667,13297072421220659969,13170741587142334134,13009645093010192063,866090492166322360,6980345411335318636,15696690364121864151,1366236341271447225,10049234950607134492,14323901704091252107,5047962016402684086,31611]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w2,w17,w543,w29,w255],[w3,w4,w544,w2,w17,w29,w255],[w3,w4,w545,w2,w17,w29,w255],[w3,w4,w493,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 321 [3337422666274124699,7740451174684538156,3833497765202735755,2552195986161808467,16763944298969424443,6133380885817649188,12847407122734623595,11183452853458103086,9819021789833937604,12855163079683532859,12819675579624463913,4261367552955069571,12818421611862327778,2644429876608322234,9694075061911073515,3718669416978612798,4281564311185025947,16624364622168210312,13166901016913943329,7726122352284437050,12747471883934591795,1039001868965743286,12892438705444514699,16747495619587230510,2187445543715858468,6595604307897953355,13021242105990066408,7726967202315666622,6794675008111425667,10046241393325044456]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w16,w3,w274,w4,w2,w17,w29],[w60,w16,w3,w4,w17,w29,w255],[w23,w3,w22,w2,w17,w29,w255],[w53,w3,w22,w4,w2,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 241 [17560139338717275570,12745815033475421197,12803798760818413091,3004509749699000761,2495737132214033166,266205214691013552,3691577520511138619,16301660913770029883,1993558117920655280,5827494153413985770,1045311099251080870,1045976978094196763,17446532785208233606,13166469107739925494,2696366801343422646,4630791322528243806,16517889646754030304,9097799816060476992,16453021759686598902,2183932648578293253,13475304509378220515,3328410855761261024,8450081898724912]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w3,w36,w4,w2,w17,w29,w255],[w3,w22,w4,w2,w17,w496,w255],[w331,w3,w22,w4,w2,w17,w255],[w331,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 334 [3190905070663189188,4676209024855982788,1082062243941705246,3335060978682579014,16955699328552587510,5179172839760808772,4746897659003004222,6133344482902013179,16193538973002425659,7714179139339486273,4806514042733552356,4891017910312518368,434003992304084286,5792157621997921822,17640864602956882974,16433164128549356752,16451900145720670977,16430307921914750032,14275924070186106370,7689333604589964898,13129265764496638123,16937669086415203178,1120077790860739766,16632064206074239165,12734895572721062130,3413735527000982792,6072352308312821506,13478718455161378405,13142634449854678155,6692363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w331,w3,w4,w2,w17,w255],[w3,w22,w4,w2,w17,w176,w29,w255],[w3,w22,w4,w2,w176,w29,w255],[w3,w22,w2,w17,w176,w29,w255],[w3,w22,w49,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 351 [7278432038977236239,15055639157687076235,15057006697811086607,17297499040926126324,290798032217226192,4995688491861934895,575247854462693460,11169824594015327236,844903465533283141,7224195139455177780,216243464917239823,3814604972409160755,6003549357247533107,7233964423427863859,14560846281049092,5816874685667999811,16193547564202713867,330437341959434289,16361264086497099840,16176432559600391764,16433172630662880833,10379030356525529521,4863650052597554761,14939343057710020110,16430333554217463378,4206245736572052483,4290676305944404880,13453625080724983435,773124763875846922,9106806641091469483,6460141188320]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w244,w3,w22,w4,w2,w17,w29,w255],[w244,w3,w22,w2,w17,w29,w255],[w3,w22,w274,w4,w2,w17,w29],[w479,w3,w22,w4,w2,w17,w29],[w23,w3,w4,w2,w17,w176,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 417 [796633622204070323,12696491993585640275,836265660764503995,12683041105332338875,3459523933344497898,17307389443584298544,7402525833114432437,6986878484194374400,3521927292379672755,10019108808724034416,13501343841142276319,64000788293943451,16581697933325085542,353123256305650615,2886227209949677152,2886230120144438704,1004506898368606211,11203189624103893288,12748299320537809119,16144896749897653764,3671083508400566961,3814798490400437216,8906349793433891584,13229204817618639115,145440259760042731,138399811443080112,13476179338085659931,10049654262028652731,64604694684678992,9190533107796848869,13475021897873032448,11171654682248196283,50947266880472116,3668657683069721606,3473451997427644851,13975606101724053683,2151800390842256179,13475674148896251149,196659]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w23,w3,w4,w2,w176,w29,w255],[w53,w3,w2,w17,w176,w29,w255],[w3,w49,w4,w2,w17,w176,w29,w255],[w3,w274,w4,w2,w17,w176,w29],[w3,w4,w39,w17,w176,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 319 [16153338962833846752,16361027256816705079,3498788801793354161,16176432559601617838,7941591257224347185,2189280612956085077,10729050079871539641,3904872200770171365,12734403603733800574,792742389215918911,3904691371314053133,16357323856169606659,4265105902890563168,4231904531762098400,16839014749829839619,16193168208263570177,11184039740178557360,50805181081776942,17689860125334965771,283955586395665365,3815642946572613616,6121201905756403939,2158089678418998051,940594758384749429,12912580079809149055,12733053800520368608,16643067750372139185,7125833009867631761,2157420914345556286,5277726954693649589,10428479023623497230,8560325784934351]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w4,w2,w17,w176,w65,w29,w255],[w60,w3,w4,w2,w17,w176,w29,w255],[w60,w3,w4,w17,w176,w29,w255],[w3,w4,w237,w17,w176,w29,w255],[w3,w4,w237,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 383 [11185633887444383035,3841586153213378501,6360565962468898096,12746758208946415784,766606262306125136,1202661996407325610,12683697128403503905,1028298678948101451,6873698162218606347,12732156887556505678,811862552725145553,9620904746092486884,6221258941374439610,7247524028378077589,4905028166150941547,16498370572426776799,2180780917552899077,13956850480996621228,4749517024669535738,16813337355223317278,6981866831963468865,10563519635319421278,5816874685667862041,11181938367274792203,4993991403539522446,5815566975810879717,4332234901984119563,17674673570146113717,3940900199181535501,2464352908872834846,11183453323065515059,6417054486792036232,12851318364957160859,9940502053332196905,9957038636408125107,10046241421875800910,1506]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w182,w3,w4,w17,w176,w29,w255],[w182,w3,w4,w17,w29,w255],[w210,w3,w4,w2,w17,w176,w29,w255],[w479,w3,w4,w2,w17,w176,w29],[w3,w4,w2,w58,w17,w176,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 395 [810843521637096971,12731761957926548494,16364728550762416896,10246479922564116912,15047051660605930943,1025078262946316225,18213089030694649279,12320787809399195405,12590567800319896091,12914973201297112603,14343398304658616627,14704375774010346227,12950304901800137164,12999230243895184137,13419094577054894264,12951138717767479478,16191495950264480176,9682933496202726224,8121773922751916043,12361126687961451275,3110592247226895275,13527044972653165489,8885803003516349360,13020105241046399852,8915755836375808800,13886210682182663099,1948746675477237942,10055268569045470731,13527506740222932349,5816605286302724837,6488421217375151371,16983273255174119608,12875991242708978512,10439138675205911216,13677349172396797768,17582971353890885119,11141736214758179756,15877072035731359060,5048495661156749487,5431868453441963078,15882712327951508700,161296308485369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w215,w3,w4,w2,w17,w176,w29,w255],[w3,w4,w2,w17,w332,w176,w29,w255],[w3,w4,w2,w17,w332,w29,w255],[w520,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 382 [7304945125285811867,12338367651340782350,14267609523117798198,12455948109674952886,9799201558053901415,17426879629044921415,7233939237091366150,12351881394347472911,3110706122889221803,16839859410942146919,6981530377144645170,11470862542538432739,795853702508360509,5538333653186134484,6981629459169520438,11183782797514162659,13384012956628130611,3214279022864829936,1008457538302172941,11212815849454541785,3918988404561918391,9293194545681163228,14064994746958572214,6969520960956493044,6970143410935922870,6727657351210383542,7354038126738725558,13899083124894492687,8535641664388822206,9359372890215230518,3895388862773701171,16951195724361728243,13380388770986806067,16840764089614164192,821429977457503796,16192444019539404299,7261914720211775073]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w3,w4,w2,w17,w418,w176,w29],[w3,w4,w2,w17,w418,w29],[w23,w3,w4,w128,w17,w29,w255],[w3,w4,w128,w17,w29,w255],[w23,w3,w4,w77,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 297 [16839206094876226019,12746131682334718897,14907941658433592117,17343568534947367732,11470865113876728796,15830681278798179902,2151660365099704561,17355675265563565325,3724250881527167980,5416787732765821966,12903863096401669195,13741807094182689595,1202879948734020532,12757341271877792319,14768645457689070352,1008983196197469771,1010019080065966107,4295874882166458159,14610189403631443758,14969415065670546173,1025487792885657615,2151627553746576308,16919490737175901664,16070865492457574145,1877420534449243761,8205469163930429600,1153369134540485368,3022161820705099777,482131497988633312,13059878177269182222,13674367855357808867,10016106592041027768,627560916221974240,1654263976934222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w3,w4,w77,w17,w29,w255],[w519,w3,w4,w2,w17,w29,w255],[w23,w3,w4,w2,w17,w429,w29,w255],[w3,w4,w2,w17,w429,w29,w255],[w23,w53,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 418 [17658194810659451056,3023805078119292713,360481615264229874,11738665578626330731,13165910160336401640,1012642370912542248,9800009441171595308,16934854429210316544,12746234444500373168,7416410240253038072,9080961120491778284,16180138835165547366,9435185216174844852,10016066173053961728,16168169688929141103,13675664258099246004,433205409755831819,5454105694157760046,13478065184490468381,3403466810681651424,17036499217897010104,17042464052336930604,13493329876529966182,7207554753281852336,774273955307456171,56046440960493152,13297835074266727455,13514007856788573091,18287629750577792464,17754895512769312352,17315138861356025434,5434432696806533953,11169348396632816459,3841575633155213744,16400765909465433603,3674993797894460240,5312475532761435056,216422664166899899,6128910429517770803,18091666129682660]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w23,w53,w3,w4,w2,w29,w255],[w23,w53,w3,w2,w17,w29,w255],[w23,w244,w3,w4,w2,w17,w29,w255],[w23,w3,w274,w4,w2,w17,w29],[w23,w3,w4,w39,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 390 [4458621019922756355,5816874685667738878,16365530949060303627,13070922354170061573,4648241764459302400,5835808639132894079,3761033892629319221,4914627190980883508,2179995081786086467,4488276875086292123,3334427706212549349,702480385778781760,29024842183749883,12369992556295162731,3718629358331670764,229740969599372086,16357279505141400368,15914800852131590147,6561182466781327584,2441033524504626352,3913383849163092224,14347888055391674382,13705271512248800,12731921387518376715,17992074985770520057,16157576260810152817,10948781759246905359,12790749655852326704,17559732518628077747,15112531627049166877,9825622125174698935,13132699397638564411,13063173147398858422,13055993180586267571,6093570837530824880,6609388696081031396,7824258425559601892,70]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w23,w3,w4,w39,w17,w29,w255],[w23,w18,w3,w4,w2,w17,w29,w255],[w23,w60,w3,w4,w17,w29,w255],[w23,w3,w4,w245,w2,w17,w29,w255],[w23,w479,w3,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 408 [1005344714081966907,17602352068328926267,7380105324339967221,4254506623582150889,4805586329640427332,16432313710391628262,9097809012056473184,4289680733737729600,1962351296899621034,10038726451024607300,12658586188992179051,7502420080869356887,6164115134473306195,18166770186923495648,6143104189146903675,5899508478740093268,1025495863452087227,10561387417371272219,4473135658451346,18199580586809733348,13348212878932328937,12744935287854210707,2158697051784852406,9587780636925513848,12876226379062661304,17697941425373443346,3493663613583078755,6128080457097579253,6392091474628643686,1033028951682125317,5456990745576611415,5772413759370539440,9852567611680471045,3099245908371159995,13527406572241378747,13475310725840458464,7812716026159386811,5787331163546236885,13477228251033484219,10040974634470786491,9132213]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w23,w3,w4,w2,w58,w17,w29,w255],[w23,w215,w3,w4,w2,w17,w29,w255],[w546,w3,w4,w2,w17,w29,w255],[w3,w4,w432,w2,w17,w29,w255],[w53,w3,w4,w547,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 432 [14318156791835320315,17644072777003687773,3110745631688547456,13379991842926711033,17596859852595281737,2159023356537487559,1028326293887076648,5048364464114500678,7182022093342901764,12814628044108648371,2128913495949254136,3131601950557778150,447604612861114155,13493926212219758160,8848946672466052608,4934396925117227476,10835931485181679445,14033748237336392387,4051614827906272818,12964714557853807427,16544911244297286462,18316678013869497920,7486141849511650304,3174583392489675550,11217074658747289078,13452497477301586101,12349779158580697529,3905574579838072115,7684944521879859059,3768024885486978650,4921148749744748046,10779248495607235669,10585225241790007479,10584403665906522934,1023499437824074731,6133508762880052790,3809537199221826971,1029428955688803894,33268367770086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w3,w4,w547,w2,w17,w29],[w53,w3,w49,w4,w2,w17,w29,w255],[w53,w3,w49,w2,w17,w29,w255],[w53,w244,w3,w2,w17,w29,w255],[w53,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 342 [5416787238057614939,5470548961813839451,5419584844712915253,5860385243468708366,1081984560947152449,12370033812993412664,11212568548631294774,13523652539593472,16155327087975075083,2175294708803383346,1010604499949592048,9293194385550409915,3939306853244101475,17920017097292145504,13525970540746750733,12731691037424726025,9106806273166304776,16153964068760219835,12338379398026626657,16405270641133185507,4482838921576669215,16840619329620478731,6800963989125430883,12746202025334099559,3544929057045017397,17522154510519317006,12734406109426200762,16841663373981563312,16190453626646313265,11497735057260535552,16089424061345429249,4504126540392314257,8727425879833811230,121]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w479,w53,w3,w4,w2,w17,w29],[w3,w49,w4,w502,w17,w29,w255],[w3,w4,w502,w17,w29,w255],[w503,w3,w49,w4,w17,w29,w255],[w503,w3,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 306 [12850094971903169717,12734976570099743163,12746729621900275947,5787371063201217403,9630285369041033998,12734975459575641061,10049654261979372464,845282049833809637,16148501782674007307,14618066236652839859,9491020358740922590,16144560295262605536,16408367704736530654,17006348841636477792,3360214968273997069,936977476778380827,11862500041701654736,17352603833749662590,4268122788345151827,7718617822317448555,12745220392125642934,58561149132614402,7740540470016379710,22764346690744556,12684587225193701387,9646863695309667846,10283099253317045752,868619686465538283,16333758525219722669,16929606072594860801,1656463314080226]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w3,w49,w4,w2,w17,w50,w29,w255],[w3,w4,w2,w17,w50,w29,w255],[w27,w3,w49,w4,w2,w17,w29,w255],[w27,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 402 [13465140627670880464,12683840844078231775,5045788605871554771,4229068504146702544,7184286070652429227,16408499928227998523,17005852691319688704,12875839417007451051,13897892443288817666,1004819607862162353,2102244362568473884,2021547522141569247,13523184522972915420,459369180635530160,7163731885455577003,16070900714165505888,10032765865180531345,10511270394493625270,15644935814158891916,12745305743057905850,9291179472823649995,13162728749784571398,339105405692752346,843505458142822635,12718429710294252384,7545336331773557434,12875908684751858446,13176559695312244738,7223867261017861643,10043555348643602912,4810970743163453670,4848886050128576735,9559528632498826051,4950692577242526180,6125125086259098859,4810089885422764255,5787293749362157070,1121922999155687908,361102907032879248,436356876362601742,96]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w244,w3,w49,w4,w2,w17,w255],[w3,w49,w274,w4,w2,w17,w29],[w3,w49,w4,w39,w2,w17,w29,w255],[w3,w49,w4,w39,w17,w29,w255],[w18,w3,w49,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 412 [1056986979075044347,18090872821107570147,796006402500542387,2174107409855519739,16334802641418718891,12818004487221292595,12818013875021787872,12683752505291507133,13897894805437616061,17347218924263968179,1008159532571638797,3327011323607132988,1058101687084974112,13804059584267149070,3133946448905644850,17510840030358200366,4254758925614442525,13406964706971433739,4281634597885686705,4289686026910985019,13296508923493343083,5226069629983766662,12899155003640427622,16190694331478225078,1039112891768301232,13165829014711635499,1114278856860546662,11598107007096304565,12731873735487732507,12963166657909319347,16623322013439059638,7401211485006911105,2370970064756557448,7400511961654064935,13218259242608627307,3128642084004367968,13165828476419616998,13165905996373948095,9557165330556555199,6493613878860494955,7749405672716895923,13504903485688884139,14317985216253074363,9705514738367508943,6999181719086271304,7737437807180834486,439991]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w60,w3,w49,w4,w17,w29,w255],[w479,w3,w49,w4,w2,w17,w29],[w244,w3,w4,w2,w17,w336,w29,w255],[w3,w4,w2,w17,w336,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 385 [17561340475800084326,3126270989196225053,1962298462014911414,2189285965374570043,7224308960025000804,4295978238732236347,13528740411771614135,341062714284555707,16983323440553111554,10091999080817484465,15784478692575550427,18282574753130298171,13527546978963807056,7834944524931276970,842221213204593584,4479827889822085227,12950301632931785659,3509257634129327586,17812823068744344331,836396424875684673,3895222232678112155,6981612115965208110,1012020604300561203,795853718357281643,14529140081284672563,61940626185011709,4160699401627184059,836485416642197939,7619159141921894623,14631616652026622175,14297165959917218971,3509464762817296829,9358307616347284235,6988094592364274799,11664114072087157931,10081296819662485306,11662343879791086347,10044728812524455947,1024224523466491659,7214615286801391862,15759972400870749215,12816883811446169345,6880392967796]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w244,w3,w337,w4,w2,w17,w29,w255],[w3,w337,w4,w2,w17,w29,w255],[w244,w3,w4,w440,w2,w17,w29],[w3,w4,w440,w2,w17,w29],[w244,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 389 [796633623814683059,3718059462890677075,12734410613136754935,12370045355777825641,1057044311509612211,5635897777786597222,795853686332875574,4811100490888507878,11183453016794185951,13897901803514683221,3765547617835421257,4056136088577291179,15057297906643100686,3834053459190695092,801070319974695732,16543099412866677139,1029428873088355905,6618940819065647590,3508553771404443179,3652576589023141646,15824518634747976491,795971218126388219,17501971302655433691,845320118131090373,14677478282328453599,8133270215264697277,10335245796486865087,12881619514083632561,12876563960122828212,3115281183823082174,12890065077466450718,16335469614327066804,3124331781205376437,2157473951898608462,12876683086329340842,15795209178772520893,12731884751808215475,13766102057813391805,184449604145316019,4571399011169989487,3112745884034720523,5257638875830815534]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w244,w3,w4,w39,w17,w29,w255],[w244,w3,w4,w2,w17,w65,w29,w255],[w60,w244,w3,w4,w2,w17,w29,w255],[w60,w244,w3,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 340 [12745397780555176715,13134333461907236529,819855535866019680,12857619365369684510,16603487325403918816,12819492001248884403,13118540460881000038,13165828668211323062,12746923534608395110,1975803045025835878,12287709507616821471,11793250897357409096,12745762096083718330,14465478164022014224,3509152432519537599,13144612081079380747,13165904833695915622,12876560686686843112,7675524332166297787,3529522282713789290,6983594724459329027,1004790568057203702,830926687236197149,812447318260976554,12948043613935373078,7713371066030080179,16603380285445289654,16599547705851687090,3246516879248238192,17415620056497262566,2246467116571090785,13131199288939798966,1491218632549758736,17824793985708962623,10336577237161207649,114067364081843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w479,w244,w3,w4,w2,w17,w29],[w215,w244,w3,w4,w2,w17,w255],[w3,w274,w4,w2,w261,w17,w29],[w3,w274,w4,w261,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 342 [813949906770938811,13671716599612181323,12745944169326885823,13670064115040367051,2007210201283686577,9708084731667222059,13486962435160061195,6704694070151469867,13311995153281149915,13311434040863535586,12890071459630726064,15484138376876044470,5048197697223683781,7416414900173326075,16334813917634521264,1008458668443762611,13746628230841629501,16100027414978774616,1798592879025672097,1005956056242445819,13677348303032548157,6727686380064549743,13010665569288742539,15340023841669145058,12805059411876897461,12836583509407937716,2182878802949908196,4331883132156669804,15124412193385029195,266275401022316021,49551699902345707,2384250424177766411,1229237609170016143,1928067367145955086,17371141511428824846,13673455207530351645,13019959186353664484,16480235964989705716,17358209703199120884,4251681604945174288,4318970669031245808,4403941186716422623,13767802122238137585,137567551820024]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w262,w3,w274,w4,w2,w17,w29],[w262,w3,w274,w4,w17,w29],[w3,w274,w4,w2,w17,w265,w29],[w3,w274,w4,w2,w265,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 250 [2535160060691832411,1216553412431964942,6565767848157950178,16479316772080474955,2315147273718566689,1018007077088398082,14389297819559202337,5429358404285743553,11321470163707101714,13716639944809320978,49551733020576587,17784960863110737931,13021509493518724365,1029953175159893989,5425504916037585772,2183006621366794687,17294402153196269584,3607360222816835869,5471957123445161648,3323087320113992159,16073714435614695185,16080069344291059169,3089996086113073377,16275954206515519249,16135867435381247005,17428665704233881569,14030054182764879345,16480344352839561908,5413595808986555825,4488756168397975310,185174259633729552,9159748735833010252,17428824033902665201,16090319952412757018,3313]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w268,w3,w274,w4,w2,w17,w29],[w268,w3,w274,w4,w2,w29],[w3,w274,w4,w2,w17,w266],[w269,w3,w274,w4,w2,w17,w29],[w269,w3,w274,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 302 [9217466258168700507,1014769146844428597,2159773212252655385,5471625019703605215,5425437865621019422,6794784076155905209,18442767751299987903,6870223672386256941,16110342367917084685,3312310741870022914,10480293323447275824,16100403371713037023,17315007910591706626,1273382911365717973,18087264932532388575,6565768595529277185,13150756426410253131,16483106325729767652,17310430752418019576,1161681326082617345,5632840242655075915,5408011664603680331,194977161000095566,3114553533998840577,2390832033291865886,3125035651451399665,2599386136131136286,16077275706184745441,17428773525163007884,5416505627066104005,3124139000525970206,5430512441201744686,3119635240452218766,10511128297410138206,3314491954622562996,16076464044253568913,12767190171060976658,13768312400222694898,3310417365398893029,16078464133361504514,16480116753715557154,16478920341779166641,17294631321298804208,16070021063250075693,16075355737742505361,39239751714]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w3,w274,w4,w39,w2,w17,w29],[w3,w274,w4,w39,w17,w29],[w3,w274,w4,w2,w17,w65,w29],[w18,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 361 [3399666939520135601,3399696217611066153,8987438363499994153,3036234447497368311,10317224144536281823,18238999197113920166,2057987869036321423,157874898263937759,10426036693229417186,3108241177864969739,17950833264667274738,8787136335567708888,11284925125731523705,3398299701978148619,11282354426047402745,229105111496358345,3665820296611443423,11253965479759654691,17803061343471807993,10523517216998007085,824353068635250443,1699993578743257337,12735248132113895707,14684967122331837363,2516581296429707643,1014635794743824670,12948050904109932875,12948046510340378640,1321510589444125216,16076662904152187410,17463588344224748594,16078496244919622925,2644934467058005298,2977124605452231438,8299555955393225234,16081803490195452337,17848014762318900688,16076756430086724877,17375629152894201296,207019437501398557,18091767921819720723,16086336566001304109,52948204271839282]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w60,w3,w274,w4,w2,w17,w29],[w60,w3,w274,w4,w17,w29],[w3,w274,w4,w245,w2,w17,w29],[w210,w3,w274,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 363 [16234093131233695153,1376187095320630450,2166479970962169601,16119278004713106219,12732715301315746866,14637228526524412092,1288816158758976697,1419388227761056270,8121038216327574046,3665686081752867339,1699986912881577768,2071604010343784395,16085469825494887921,18270980830152826674,3312135029868565773,16085469996401144100,15050814227005439952,16102562866779971487,16275831061031591888,1374406513802475798,4275316352513479391,2007331620477432761,13668619197836155851,2869038315636329968,18280359914229588571,5632819146578951437,2612896076367078578,2495741582802989643,16103494518738656753,3522607853835828994,5632628792099070466,7218690632610345186,2585838658227712555,14633811159008882219,93218883701037841,3310393177084604721,12876402200031584644,13596575843405730237,13671999222745117629,3033756149107965372,12830214043967075553,2512764374606917811,121131544678943]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w3,w274,w4,w2,w58,w17,w29],[w215,w3,w274,w4,w2,w17,w29],[w3,w4,w2,w522,w17,w29,w255],[w20,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 402 [15839722554825636827,15839719677712530719,13672118660596104479,4818750643736924661,15839715537198628283,13970020144795991327,15122941367284435964,16128566726997527450,5971574630961249858,18366206624854414512,3326840908132711965,10934018555359662815,5971532510198574576,5971585286709521907,16337133232487109526,13238772637948686993,5632724599216191895,12749162185686995679,3312488645620848061,743902403663880085,1689619549463437111,15361200497412035295,18428081750709050923,2297396277957876705,2297396277956181438,9060714529565691326,2160532526339141163,18142415570779365340,9138351059245070216,13614713669726634719,8826923292751493151,13221385188590693931,13209866046421609970,3524237719438767074,5312475814124643116,16725851913189026715,2531985467859200050,4505438298175957070,3311169375261892226,5425485373595366373,5094779742602800818,9421776758354501158,16187063169591443518,2644932535622765232,49544762409820907,15306728259555395598,16725854110963119799,481889833124489216,4264491232499204622,6784187628100002024]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w359,w3,w4,w2,w17,w29,w255],[w525,w3,w4,w2,w17,w29],[w3,w4,w39,w17,w65,w29,w255],[w60,w3,w4,w39,w29,w255],[w210,w3,w4,w39,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 302 [14320269096592813163,1044952996232496818,12352146854077049707,3364834476313324395,13622809089654698731,7729975824066076552,2198287120367410990,17441085020199747919,7714248547014722093,2788931809262970088,3335808388900342654,6794675008111425666,9648312288725704283,822869809098175518,2169438057339044584,16869254819954039688,3361270698038845874,9808325138442840933,5657170459408443530,1055725683245720036,9981641564421754530,16752857481706846186,16725856158948748129,16869092916866981415,7714288653036332720,12830370572137939178,16770871811494150625,3310742122430563249,9995927976379802354,6782956193938156318]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w479,w3,w4,w39,w17,w29],[w3,w4,w39,w522,w17,w29,w255],[w20,w3,w4,w39,w17,w29,w255],[w525,w3,w4,w39,w17,w29],[w3,w66,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 292 [13108441957147980522,16743850213729927649,822869352384301905,3317876077583305352,12747463131970691807,2751119593360634288,9359180579593740772,7054526244849191710,7531294059983151282,16624591958830490600,5035646904315881057,3310392779895857694,16475434838419770182,3310720935549908579,9824090158330667571,7740388016690455263,4677000369960811814,9821823787860407870,2180278790155284100,3687869867901433570,17343564294259900898,16433222048559953453,7737716454554561377,3178167230458791531,16263318756853026331,578716985306128044,337922850082721283,16163423367449194731,16549051782378948789,24065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w548,w3,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w516,w29,w255],[w498,w4,w2,w17,w29,w255],[w3,w4,w238,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 274 [16898044752343804955,4229129929209471874,12964714557853971371,1958680878724199230,9095216488196074190,14757194155136051802,1958008224466723249,3178182459035350299,5788058105974275611,14137607477507045555,1056853782175399116,13166373246911310507,1054938986913826490,5428503718024008885,839408918303519051,3265322698781756427,9359243284079995755,7740311125709862174,13165445039318491659,16369522186066471094,11191700828725129920,16328690738688275867,16083313172091727489,4854463555390289313,4229942375648306083,12839395624133735339,16777647983117938366,424054608404539428]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w3,w72,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w360,w29,w255],[w3,w4,w2,w17,w530,w29],[w18,w60,w3,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 281 [16144030286400389824,16068876408805636224,2159113938432643073,721711633317736960,147223166720017162,5417477074270178123,16285591700891501544,7733217280384511620,16071952756027591531,10038779674248122064,17776482776259147147,9359290306126408973,7725556185896629534,16317436392809117360,9993743394515857025,13166954844551807598,1045365675933804218,12817890153392186546,5412863920077046245,16725906444524407596,13495917974531017553,9864622555100048235,2182872042593340395,16116274085896828597,9345446312216006482,9982293507754352398,2443363457644267022,11594603697194033887,7053764007744676446,16437619888906201963,24097]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w4,w183,w2,w17,w29,w255],[w3,w78,w4,w2,w17,w29,w255],[w3,w4,w2,w402,w17,w29,w255],[w3,w4,w2,w402,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 301 [1953203302492294683,4845489601242051306,3330749333059626467,4048751699631712314,3797855977168614203,6819756828409934827,1498650043721793190,3174504663590161601,12114310133042535963,12745332081807360078,16934855070199098122,4899991182480445104,5345221021345383936,7253618851557798634,12892149985386431588,3450235331032564145,4854989663916166048,7779518339998245990,12302171500490993137,16890344287771208494,12126705794008001172,5412971398262206734,1014660418767317828,3360214949116693611,17754229778161520155,3665670869196478253,11970182108837366988,14754151252415146570,21808156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w60,w3,w4,w245,w17,w29,w255],[w60,w3,w4,w183,w17,w29,w255],[w60,w3,w78,w4,w17,w29,w255],[w60,w3,w4,w17,w469,w255],[w60,w3,w4,w402,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 272 [16764657506867354538,3107108511652974241,13295102085958443706,3310401629320649601,7401303279080290343,9515689360035604722,3976100259001657512,11653809377288869557,17730289834056629102,12673605347947726637,16074386376537411232,16610652089945476914,11295815490203630357,13448255139217674642,11830573251388190369,1949672342433953358,1578017199487585022,1433901980573248705,4691005663498596667,17503833319170425182,11725867830009808685,1289751603781417515,7016117411195732703,3311810505539505356,1949682237559974503,2607004871574290686,4741388884927696076,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w4,w2,w500,w17,w29,w255],[w3,w4,w2,w240,w17,w29,w255],[w549,w3,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w241,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 328 [13045605457248252392,863560822146054128,5968629664472531426,16078098883215941453,18157966139510892658,4590007145926418315,16369512521184877358,7753889837599109824,16731690781881047915,2441887727058099762,9993743396599516707,16721170693352515640,4211673853643057187,13020797379269048846,7734003186433977124,424102723000382783,9994024324022972460,721717236405938990,16943866366787236011,1008999850759154466,6471956198154845064,16725854112245836701,9575218005588094979,7740370442059791150,1012730133066670731,16203763505082457992,5964188734632762960,9359232266493409461,3820518141147698462,16308710668212333451,12325941755915882113,13165522441715885448,13167037371958594390,2644434517012195930,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w276,w3,w4,w2,w17,w29,w255],[w533,w3,w4,w2,w17,w29],[w215,w3,w4,w245,w2,w17,w255],[w3,w4,w209,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 324 [16441532020026196676,12123946020300403760,5383115765913127608,15326571067687512740,16203819715686084793,13118496298162720386,6192986178859460278,17466849097842472008,16746780755818079277,16341080308835280931,2514331033519965367,5416471265897287211,16743125703639051038,12733117064662869424,3114008188649614171,7544021650872466270,7730070708928558731,2173847374193646181,16095779314367979003,13072647593473823233,13113170121344540511,3311670878331939679,7738856402845087159,12330340607774077413,8277410878841973518,3122519931268489916,16263275478996137294,16919490737172755136,16387248341717871153,4083281323055809447,12338371495289622068,13741395827820802947,12964292531607718718,16623292876446939814,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w3,w550,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w517,w29,w255],[w3,w4,w518,w2,w17,w29,w255],[w3,w539,w4,w2,w17,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 278 [16878958329460370459,12302334070673433010,770256552413824008,5408454725961023659,11808556274582291434,13105508363411319403,3178182744734605793,8277452404294422043,6030575765650137533,2191905774986768491,7755511699238825457,12302297801985590506,14212915322137668267,7758413009328561356,13165346307553389483,16624113054891030206,12804508766167032241,3748174549684530849,2191920074961364666,9820690304831073777,13007537741334489786,5671416511085194058,12279977694743644747,2191861366519149284,16874454730051103771,16982716445055443378,792827095774027306,16076756086000099504,3698]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w479,w3,w4,w2,w58,w17,w29],[w215,w479,w3,w4,w2,w17,w29],[w4,w2,w58,w17,w264,w29,w255],[w4,w2,w17,w264,w29,w255],[w3,w4,w2,w58,w17,w292,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 446 [899589470672452571,6103800449882422044,3107011316704563794,14257236425791494942,17717430434068348336,6752393054610257709,1033212548484347355,9430356977821545739,9708169163841420881,13068930814548732837,5436438655286334690,12807593888520281051,9708554681932544952,2173981288653630071,14969315082909889205,3163547779595355840,15815285280131368206,7771924929896635261,13101783536674528139,16336116653928003766,3121759074760701394,3310396545024832814,17602369670515389480,9430370691311753261,18157222333491195383,1029527428030193558,13069375418725713221,4912370542739118941,5601827712144356422,18104734059652636564,8052355103772959758,18148268292982713849,1942273407906610139,16129692627978111407,13812646572203048578,15831329101597511167,17673344588421570523,13816961301545814317,3312310585871293272,8052353653110207735,1008735635321503156,11519041441841061638,11592260888116791792,6133711332909732341,5311040457448641012,2186969661759102971,4848457000795631844,3312702287983820355,1033207659257588005,6437494205344249195,10583287615855726149,12360461200911012935,16098885109983496884,3110741297655159186,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w3,w4,w2,w17,w292,w29,w255],[w3,w2,w58,w17,w292,w29,w255],[w3,w2,w17,w292,w29,w255],[w32,w3,w4,w2,w58,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 355 [5816874687764773299,3174530601679696907,13382887101170301363,17357788732703257913,13971116999270720455,4914355807857225204,11791412987695416405,795894207977928037,5192478862298987187,12934605949279743478,3741141866144574266,5905721690569305067,4864696035480322277,2259133504238515355,1006869411360542197,16527723845390559578,3333197626902916594,14496513549120344799,4489965210274927076,2206362356381277766,5905797262673400294,7618317305098490356,4921479576852070646,16071996840512668757,13355790375115444386,1109231255603916279,4039610757525927496,7436790099718655030,6155089163742739305,7688852597621579627,373228303696702379,13638358438306298155,6466408017054674420,5273139265141793822,5971654714568107236,16453220702193200789,308016883603358816]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w32,w3,w4,w2,w17,w29,w255],[w32,w3,w2,w58,w17,w29,w255],[w32,w3,w2,w17,w29,w255],[w215,w3,w4,w2,w58,w17,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 326 [9227386082700362432,12339866323508043936,5404426139622617312,16162027899909484619,13641653637846207440,12709429066643266516,12461535283084217867,16168187508748731392,47584607862074864,13496734708457035076,16509841289320359012,16581770108436930369,16554481395098115985,5464089202310057536,16437747046768960701,16437673882932237392,17950867150822564962,13619420040725285421,6935733591468608464,10439062848585883888,15840493956700026122,53404795723452235,6392126590285036477,1742325367964241392,8049622189613540452,1056954301506547638,5827652549830683436,16505118671611232190,5743467272911672827,2174107408575822606,14496511576874697189,16437623472230938084,3107109174001329233,31634526]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w480,w3,w4,w2,w58,w17,w29],[w480,w3,w4,w2,w17,w29],[w519,w215,w3,w4,w2,w17,w29,w255],[w3,w4,w218,w2,w17,w29,w255],[w520,w215,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 323 [373229204258028507,13740731721091207657,135068269466727906,13669935314609593790,13671383514434625349,2173916684304538437,5732880646310609381,4747554750280365243,16335785288737834254,3335808388900342596,3107003947336245983,17604875637695077214,4995690328611337757,13748029182066418356,10050396064806516335,17792738025852857227,2192908787414906714,13035259065472648940,16607813928020107275,16674778176608403139,3183542898077362352,836274300283699427,7149057812112729614,4229798707696208099,12818277233032487851,7256402820044895412,7466512849998580606,7739150003615762156,13166476613763697644,13218820746589990600,17035351174691078370,10020052533838573254,12460449403250308326,10044851614770806375,33355823695203958]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w3,w551,w4,w2,w17,w29,w255],[w3,w4,w219,w17,w29,w255],[w3,w4,w450,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 410) (nx := stop_x_7) (decHints stop_P 155 [12961408170539811520,842276900632246456,12730273204267518046,17726356195721347850,16162027840769142992,13033556289041981539,1958680878743821931,14755250268843141838,7704443701074466764,16076949899589763358,16107298949512084688,7401303519808883184,6225415603114282482,9359277368946374326,7735089284881746478,6170219]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25)) ++ (stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28))) ++ ((stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)) ++ (stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34)))) ++ (((stop_d_8_35 ++ (stop_d_8_36 ++ stop_d_8_37)) ++ (stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40))) ++ ((stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43)) ++ (stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25)) (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28))) (LevelN_append (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)) (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_35 (LevelN_append stop_l_8_36 stop_l_8_37)) (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40))) (LevelN_append (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43)) (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 209 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w3,w25,w4,w2,w17,w29,w255],[w3,w4,w2,w177,w17,w29,w255],[w37,w3,w4,w2,w17,w29,w255],[w16,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 374 [3208884575784633032,16107125925698110152,5887665822646568240,2427920895635581723,16772799092819630875,10662460729961534704,8019654106756854248,7711570693637025672,16497503601266991280,9390250555503538920,4475274183679849758,11727630907085426344,4264498354596662811,16327502703430939571,1054919894108474864,11907388396811244280,17649865136153300648,12302169456578523370,13451893809184107179,17671935805683904190,1991376164464239059,16882292864766361834,16427631340388243952,13469118229912374186,9857846874864869812,792827095858411690,2765455423101141168,17918286031846007007,14963781639663684165,2424894146285538800,9971215327793651986,9953482111170653198,9995927451900960526,13298770073073125023,1006705913024421108,13050206924055832742,12833881963134826161,3725419112951194033,3351208100021842747,16727468961707887471,6470559820625]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w3,w22,w4,w2,w17,w29,w255],[w3,w4,w2,w17,w176,w29,w255],[w23,w3,w4,w2,w17,w29,w255],[w53,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 473 [17343912110042772164,17670913223190847409,17756320363353076913,17346654034284493745,4559993898067963874,12369986260187768575,5422702369310730932,6868054323074125488,1098682797995812341,549166887820357231,6220673213462482416,3439358148637296011,11195961563918255682,836458947703184179,14536264568037554991,17995029079597461298,11219304197838052274,6869664036011323291,17524336908213122550,17514077782189223782,17344242813942988576,9273895867205115700,13112805925056803535,17344574975737117791,18167275645842427424,1117166071820463908,4422350064082438136,9160585796430335915,12830510141703124151,3399093889188708030,3387487846354952954,693454627357635070,17460361164920583098,12730375392092434321,1058428424422386938,7201365730347233515,7204122930852802363,18027737759575439919,13132215467860701027,2244197992216148747,1108150378892852473,16069113884987232006,13663704820022709856,13491483708629182963,12680442962944331248,13474975723664924912,17538980345024282811,6357727194838244198,1942091574163298874,11499013304037882550,5455580957836754609,7419239867189148623,7616883736279709083,6228367893719639798,17856547070898614451,12625345465856974777,6071725280900094451,10777570847910941765,7497923034864340859,7243351723508]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w49,w4,w2,w17,w29,w255],[w244,w3,w4,w2,w17,w29,w255],[w3,w274,w4,w2,w17,w29],[w3,w4,w39,w2,w17,w29,w255],[w3,w4,w39,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 432 [17306483694396976379,11474040520513157945,18102781324128026547,12818018263659885471,2160081980874031338,3388025851881431095,17906038829109157375,12328316704359679773,12694288263728008747,17487196427438275331,3126890885191478220,13163805497795665694,9358284497804302323,14966001086462290608,18151492164344740274,9275790203640785708,17521287273388120819,12785626193357078275,17491614535066444474,11239647348128689018,863537800860983291,16139747736923566303,12818018263659888240,4368272148388842288,16080998206816301999,13308057668307564417,17645861911733967600,16911547371478756266,12881902088572547761,5743485609649173940,5743485609649173947,12877404659051197883,18339184671095239922,1809880456586000413,16090016894497709899,13668190996710421649,9365639650113219314,18289107029349494831,16139484351802583908,2160762311300479633,3110853874849800153,11664089024034631871,2270597278981992882,9813897956429409411,2241503004357500699,13767084163849105843,6885211282159558529,13578879822822328451,11738665618891650742,16742727518570328296,11664124611352510129,10195940548127094918,17446533334804891150,7731169690053547277,1022871398960718436,7142501335294030328,17884342910305841654,12628725801774186471,12186170292480505445,15561226499721846562,16975489705733162351,8728616295378923192,1570]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w3,w4,w2,w17,w65,w29,w255],[w18,w3,w4,w2,w17,w29,w255],[w60,w3,w4,w2,w17,w29,w255],[w60,w3,w4,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 347 [3216381264532086299,17693139414380888298,11664092827052489621,13339083250521912255,9773338442081558306,9289389508953845416,10040974443282555103,12369903883436823077,2399203344345510122,12817225907802654738,3106904197919678081,9813889943231918312,9561669270780972682,1798265074355006238,1006711681903692571,13050287188404660463,12833882276667438769,12636431000439103921,2174273107625686710,7733217280383185896,1054328488705821547,16878348917185505836,12298110926290816640,12590634800998053055,16264783734176095051,2879127238579474316,15644926328415958075,9847920980454108962,8037419599373763183,2469738694581952165,16115375760786661905,9170331208303883600,11134295365407879677,17416916053096577771,1964050271455368461,12806296819609760182,7601881141770213105,8041714924527798262,7595202661643998965]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w3,w4,w245,w2,w17,w29,w255],[w210,w3,w4,w2,w17,w29,w255],[w479,w3,w4,w2,w17,w29],[w3,w4,w2,w58,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 323 [17882815215085226779,16729890513091058445,6561165974263500273,12804492312130008347,4504848146698764770,12820258974921491551,16721490612548345330,12343273599241297392,13741255139298294456,12929604207222139778,7562364801614840810,16869255818227949099,13240317542314975936,16072970770267939050,3164638743882283713,13262722799910988779,9359238356676555489,10032688429928459071,16105402991202999979,3111613004885043617,12820254876469213774,11869980855693451972,13424004194134376927,13262722799918822068,2519951465539351521,3100761323692751903,9991423385538309931,16080995050132745003,18426266749625155009,17496404560174333811,13817571336957411187,4610406136098845391,2174107407753105335,15123073204875150325,4403942993843527152,9015635529850288463,2209931164833290996,6510025703262641963,16335095383427664456,13453711270617030132,2157996846377513442,5977379218556660637,514530859]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w215,w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 97 [10316896885942922491,17727281112297146360,12159668277423410072,13453711270614726758,18424985557638492386,13217914272022002550,12353293994488690879,17920353705248911150,13116439792818221011,16335296778309661418,12351397639411512929,5979300095660534558,12333985724778626731]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w29,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 37 [18253024385244266028,4604079870840434579,17202958840521996987,14119452329591698673,17200829911473454399,16970120550886138868,94]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3613613138616707584
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 18) (p1 := 26) (p2 := 27) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130071__k13

theorem PEqualNP.Outside.V_meta_130071__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3613613138616707584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3613613138616707584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130071__k13.upper, PEqualNP.Outside.V_meta_130071__k13.lower⟩
