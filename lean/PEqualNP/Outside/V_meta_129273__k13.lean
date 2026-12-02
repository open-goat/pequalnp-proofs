import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129273__k13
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
def w1 : Nat := 11574427654092267680
def w2 : Nat := 723401728380766730
def w3 : Nat := 2459565876494606882
def w4 : Nat := 12297829382473034410
def w5 : Nat := 17361641481138401520
def w6 : Nat := 14757395258967641292
def w7 : Nat := 16204198715729174752
def w8 : Nat := 15914838024376868060
def w9 : Nat := 17216961135462248174
def w10 : Nat := 5787213827046133840
def w11 : Nat := 12731870419501494448
def w12 : Nat := 16927600444109941482
def w13 : Nat := 4919131752989213764
def w14 : Nat := 13889313184910721216
def w15 : Nat := 3472328296227680304
def w16 : Nat := 17294086455919964160
def w17 : Nat := 11596945995831746800
def w18 : Nat := 18374966859414961920
def w19 : Nat := 16932104112457837306
def w20 : Nat := 67555025218437360
def w21 : Nat := 6124988953138320640
def w22 : Nat := 13455272147882261178
def w23 : Nat := 14916149568230969088
def w24 : Nat := 13522827173100698538
def w25 : Nat := 13902824189954408688
def w26 : Nat := 18062524867779689130
def w27 : Nat := 18216212550151634124
def w28 : Nat := 3674993371882992384
def w29 : Nat := 17506321826814554866
def w30 : Nat := 17072280789786094828
def w31 : Nat := 3038287259199220266
def w32 : Nat := 12153149036796881064
def w33 : Nat := 3617008641903833650
def w34 : Nat := 18085043209519168250
def w35 : Nat := 18288271243717967308
def w36 : Nat := 47851476196393130
def w37 : Nat := 18220716218499529948
def w38 : Nat := 15986896717943201244
def w39 : Nat := 18442521884633399280
def w40 : Nat := 720586935663331840
def w41 : Nat := 18377781652132396810
def w42 : Nat := 2814792717434890
def w43 : Nat := 17654379923751630080
def w44 : Nat := 12249977906276641280
def w45 : Nat := 18082228416801733360
def w46 : Nat := 17364456273855836410
def w47 : Nat := 17316604797659443280
def w48 : Nat := 12295014589755599520
def w49 : Nat := 6147507294877799760
def w50 : Nat := 1080880403494997760
def w51 : Nat := 11577242446809702570
def w52 : Nat := 18014673391583296000
def w53 : Nat := 70369817935872250
def w54 : Nat := 17721934948970067440
def w55 : Nat := 768438411859724970
def w56 : Nat := 18422818335611355050
def w57 : Nat := 18206079296368868520
def w58 : Nat := 18446462603027742720
def w59 : Nat := 18446473641093696010
def w60 : Nat := 163834164653985358
def w61 : Nat := 18206066067869593760
def w62 : Nat := 15986934255957377024
def w63 : Nat := 18278123661924298912
def w64 : Nat := 18422537230001766400
def w65 : Nat := 281105609588650
def w66 : Nat := 18297277480902130924
def w67 : Nat := 275608051448490
def w68 : Nat := 18302049378547658992
def w69 : Nat := 18422812838053214890
def w70 : Nat := 275951648832250
def w71 : Nat := 14901859258551110154
def w72 : Nat := 14738309790099373738
def w73 : Nat := 14902075604643794638
def w74 : Nat := 14738310889611001770
def w75 : Nat := 3689345503322124336
def w76 : Nat := 14178673876263027908
def w77 : Nat := 17723071912712929280
def w78 : Nat := 18422801799987261600
def w79 : Nat := 18350479635947061248
def w80 : Nat := 280006097960618
def w81 : Nat := 17723288258805613764
def w82 : Nat := 278159262022908
def w83 : Nat := 18350490674013014538
def w84 : Nat := 17723340880744936608
def w85 : Nat := 597866371229682764
def w86 : Nat := 14882930616118725258
def w87 : Nat := 17718556098197517540
def w88 : Nat := 6144128444105249860
def w89 : Nat := 18229723555195321596
def w90 : Nat := 144689176128915978
def w91 : Nat := 18225219886847425772
def w92 : Nat := 18229710309516177648
def w93 : Nat := 18350755243998509738
def w94 : Nat := 3689517697150995660
def w95 : Nat := 17433984965396264180
def w96 : Nat := 17723341241522189556
def w97 : Nat := 17699415507718960288
def w98 : Nat := 597861973183170636
def w99 : Nat := 17339123139398922400
def w100 : Nat := 9838301035402668714
def w101 : Nat := 16186201634523639968
def w102 : Nat := 17197558131071778816
def w103 : Nat := 264913582878960
def w104 : Nat := 8608349214746279936
def w105 : Nat := 6944815540605087984
def w106 : Nat := 7378697629483820646
def w107 : Nat := 5063812098665367110
def w108 : Nat := 18301934582661744776
def w109 : Nat := 5642533481369980494
def w110 : Nat := 16493559407081481444
def w111 : Nat := 3689292520605548544
def w112 : Nat := 17216698429492559872
def w113 : Nat := 17216950097396294884
def w114 : Nat := 14757432788391882478
def w115 : Nat := 17216773488341042244
def w116 : Nat := 14757245141270676548
def w117 : Nat := 18422630688490149120
def w118 : Nat := 262705969688302
def w119 : Nat := 7378660100059579460
def w120 : Nat := 5642522443304027204
def w121 : Nat := 12176793295623334140
def w122 : Nat := 9857439486987512060
def w123 : Nat := 6293499005738876928
def w124 : Nat := 217282120677322992
def w125 : Nat := 4919308362044466404
def w126 : Nat := 18413248186400964522
def w127 : Nat := 17216945682169913568
def w128 : Nat := 17506054705618485248
def w129 : Nat := 18446650250148948650
def w130 : Nat := 18301784464964780032
def w131 : Nat := 18301969904472795304
def w132 : Nat := 15987121903078582954
def w133 : Nat := 18446500132451983906
def w134 : Nat := 2315115122590281968
def w135 : Nat := 15986971785381618210
def w136 : Nat := 18301961074020032672
def w137 : Nat := 2459753523615812812
def w138 : Nat := 17651002172490708212
def w139 : Nat := 17361376567555522560
def w140 : Nat := 18350759642045021866
def w141 : Nat := 17627357913664255136
def w142 : Nat := 17650732843681447936
def w143 : Nat := 269328809260276
def w144 : Nat := 11598071912918720756
def w145 : Nat := 795999088155555060
def w146 : Nat := 13527600178847789232
def w147 : Nat := 18302009641510227148
def w148 : Nat := 3617006434290642992
def w149 : Nat := 12297641735351828480
def w150 : Nat := 2459528347070365696
def w151 : Nat := 8589302374813881600
def w152 : Nat := 8608424273594762308
def w153 : Nat := 144865785184168618
def w154 : Nat := 18229445395933298688
def w155 : Nat := 17197839236681367466
def w156 : Nat := 11719105792155230368
def w157 : Nat := 18389322083230547712
def w158 : Nat := 17578658688232845552
def w159 : Nat := 14700029562624999168
def w160 : Nat := 5136148960083657796
def w161 : Nat := 217017207094444032
def w162 : Nat := 795924029307072688
def w163 : Nat := 723578337436019370
def w164 : Nat := 18229670572478745804
def w165 : Nat := 18422818292661682080
def w166 : Nat := 4919326022949991668
def w167 : Nat := 17197838137169739434
def w168 : Nat := 14757448241684217084
def w169 : Nat := 6274452165806478592
def w170 : Nat := 1302202585160243802
def w171 : Nat := 17848879819898746272
def w172 : Nat := 17699416607230588320
def w173 : Nat := 17050909255854522272
def w174 : Nat := 3617229403222899450
def w175 : Nat := 14757170082422194176
def w176 : Nat := 18084822448200102450
def w177 : Nat := 18422593451123684130
def w178 : Nat := 14468089757945101050
def w179 : Nat := 14757450449297407742
def w180 : Nat := 18084767257870336000
def w181 : Nat := 14810368483665706922
def w182 : Nat := 18301793295417542664
def w183 : Nat := 17812850335676626176
def w184 : Nat := 14901848220485156864
def w185 : Nat := 18446727516610621680
def w186 : Nat := 14902064566577841348
def w187 : Nat := 280366875213566
def w188 : Nat := 3544667365259161648
def w189 : Nat := 14901923279333639236
def w190 : Nat := 3689557434188427504
def w191 : Nat := 14757434996005073136
def w192 : Nat := 14159598337359151018
def w193 : Nat := 4268058055573975088
def w194 : Nat := 14902073397030603980
def w195 : Nat := 14738308681997811112
def w196 : Nat := 17216923606038006988
def w197 : Nat := 578990711513873660
def w198 : Nat := 17699411109672448160
def w199 : Nat := 723655603897692400
def w200 : Nat := 12153241756550888700
def w201 : Nat := 6148820867675914240
def w202 : Nat := 18446687779573189836
def w203 : Nat := 18205801497884098560
def w204 : Nat := 18446740401512512680
def w205 : Nat := 277798484769960
def w206 : Nat := 240661105143644160
def w207 : Nat := 18374134572062214666
def w208 : Nat := 18422815028486536360
def w209 : Nat := 723671057190027006
def w210 : Nat := 18374399485645093626
def w211 : Nat := 866959464094764810
def w212 : Nat := 14902071189417413322
def w213 : Nat := 14757382013288497344
def w214 : Nat := 4268069093639928378
def w215 : Nat := 14738241439989809280
def w216 : Nat := 18441955618965093612
def w217 : Nat := 19153818977832012
def w218 : Nat := 3684560359997452320
def w219 : Nat := 4268016110923352586
def w220 : Nat := 14846959543451844362
def w221 : Nat := 17908839530459888298
def w222 : Nat := 9838298827789478056
def w223 : Nat := 14700026264090115072
def w224 : Nat := 17723336826295808240
def w225 : Nat := 3544879296125464816
def w226 : Nat := 12153228510871744752
def w227 : Nat := 6148895926524396612
def w228 : Nat := 18374311181117467306
def w229 : Nat := 6148913226652668928
def w230 : Nat := 18206082603493687210
def w231 : Nat := 17216886076613765802
def w232 : Nat := 18446727173013237920
def w233 : Nat := 2459678464767330440
def w234 : Nat := 1229839232383665220
def w235 : Nat := 14738086005123330850
def w236 : Nat := 12297791853048793224
def w237 : Nat := 18422762114489437320
def w238 : Nat := 11068065208937851562
def w239 : Nat := 17433980550169882864
def w240 : Nat := 1011637602157727498
def w241 : Nat := 18228319496026193920
def w242 : Nat := 17216956720235866858
def w243 : Nat := 14974130991085309132
def w244 : Nat := 11598353370715627760
def w245 : Nat := 6149008514797120170
def w246 : Nat := 17940358448616633588
def w247 : Nat := 12297906648934707440
def w248 : Nat := 18229630835441313960
def w249 : Nat := 14178669461036646592
def w250 : Nat := 68962400102318320
def w251 : Nat := 18422255377067868072
def w252 : Nat := 70932724939751664
def w253 : Nat := 18369900232523579118
def w254 : Nat := 6129774319801292100
def w255 : Nat := 18427603410216550314
def w256 : Nat := 18418033261006159786
def w257 : Nat := 13527593556008217258
def w258 : Nat := 15968075063146184618
def w259 : Nat := 6129774027743515904
def w260 : Nat := 12153151244410071722
def w261 : Nat := 17216958927849057516
def w262 : Nat := 12297818344407081120
def w263 : Nat := 17940362863843014904
def w264 : Nat := 17940089119807373312
def w265 : Nat := 18446639212082995360
def w266 : Nat := 17867926659831144608
def w267 : Nat := 9838389339930295034
def w268 : Nat := 6944656592455360608
def w269 : Nat := 10416984888683040912
def w270 : Nat := 7378585041211097088
def w271 : Nat := 18446575191300466278
def w272 : Nat := 112588272723558
def w273 : Nat := 11067877561816645632
def w274 : Nat := 17940239237504338056
def w275 : Nat := 9838387132317104376
def w276 : Nat := 8608384536557330464
def w277 : Nat := 17723248521768181920
def w278 : Nat := 8608351422359470594
def w279 : Nat := 8608386744170521122
def w280 : Nat := 15987084373654341768
def w281 : Nat := 4919169282413454950
def w282 : Nat := 1085350949055099120
def w283 : Nat := 144680345676153346
def w284 : Nat := 17506092235042726434
def w285 : Nat := 2459795468266435314
def w286 : Nat := 17072020291429597184
def w287 : Nat := 17216875038547812512
def w288 : Nat := 17072196900484849824
def w289 : Nat := 12948869965690413216
def w290 : Nat := 16493570445147434734
def w291 : Nat := 17216709467558513162
def w292 : Nat := 11038065953290
def w293 : Nat := 4919319400110419694
def w294 : Nat := 187647121205930
def w295 : Nat := 17361652519204354810
def w296 : Nat := 17578393774649966592
def w297 : Nat := 2459715994191571626
def w298 : Nat := 17433715636587003904
def w299 : Nat := 11574438692158220970
def w300 : Nat := 9982943851654580874
def w301 : Nat := 1012762419733073422
def w302 : Nat := 1013009672410427118
def w303 : Nat := 12321744061030441200
def w304 : Nat := 12297652773417781770
def w305 : Nat := 17216713882784894478
def w306 : Nat := 6269106340270987008
def w307 : Nat := 144940844032650990
def w308 : Nat := 17216700637105750530
def w309 : Nat := 6076574518398440532
def w310 : Nat := 18446709855705096416
def w311 : Nat := 18446478056320077326
def w312 : Nat := 18229463056838823952
def w313 : Nat := 18229458641612442636
def w314 : Nat := 18158790778715962368
def w315 : Nat := 70932776479359228
def w316 : Nat := 6727533419927764992
def w317 : Nat := 16348629601114783744
def w318 : Nat := 2097833001912958976
def w319 : Nat := 868331534347464430
def w320 : Nat := 8430867147260982528
def w321 : Nat := 18446515585744318512
def w322 : Nat := 17216733751303610400
def w323 : Nat := 4485090715960753726
def w324 : Nat := 18374176516712837168
def w325 : Nat := 18374388447579140336
def w326 : Nat := 2459791053040053998
def w327 : Nat := 17072267544106950880
def w328 : Nat := 18158777584576425984
def w329 : Nat := 1085086035472220160
def w330 : Nat := 18422818189582466952
def w331 : Nat := 6125026336533673728
def w332 : Nat := 17433927567453307072
def w333 : Nat := 1229989350080629964
def w334 : Nat := 8574947150998295808
def w335 : Nat := 16348876853792137440
def w336 : Nat := 17578641027327320288
def w337 : Nat := 1013027333315952382
def w338 : Nat := 1230029087118061808
def w339 : Nat := 17216963343075438832
def w340 : Nat := 4919142791055167054
def w341 : Nat := 18374950366740541440
def w342 : Nat := 71777149870080240
def w343 : Nat := 6125164874998805760
def w344 : Nat := 15191436295996101330
def w345 : Nat := 18301819786775830560
def w346 : Nat := 267121196069618
def w347 : Nat := 18384537154654240546
def w348 : Nat := 14033993530586874562
def w349 : Nat := 17506266636484788416
def w350 : Nat := 18446464810640933378
def w351 : Nat := 15924971278159633664
def w352 : Nat := 18375529817958448898
def w353 : Nat := 18230849472282295552
def w354 : Nat := 18278137989935201704
def w355 : Nat := 6269669298814473986
def w356 : Nat := 6293501213352067586
def w357 : Nat := 144945259259032306
def w358 : Nat := 18384499625229999360
def w359 : Nat := 15963289988540989354
def w360 : Nat := 8584517300208686336
def w361 : Nat := 2459793260653244656
def w362 : Nat := 15963252459116748168
def w363 : Nat := 8584554829632927522
def w364 : Nat := 37529424241186
def w365 : Nat := 18422780806187113864
def w366 : Nat := 2459804298719197946
def w367 : Nat := 15987159432502824140
def w368 : Nat := 18301837447681355824
def w369 : Nat := 71214199916527856
def w370 : Nat := 18432388630850633676
def w371 : Nat := 18230835178631131136
def w372 : Nat := 18374161063420502562
def w373 : Nat := 2459808713945579262
def w374 : Nat := 15986951916862902288
def w375 : Nat := 15987163847729205456
def w376 : Nat := 9838351810506053848
def w377 : Nat := 6872211557990727680
def w378 : Nat := 17582321230185296896
def w379 : Nat := 68680942305411316
def w380 : Nat := 18446731931837002996
def w381 : Nat := 795729759346294784
def w382 : Nat := 13527405908887011328
def w383 : Nat := 13527582517942263968
def w384 : Nat := 13527416946952964618
def w385 : Nat := 4900197501329538986
def w386 : Nat := 18157371240484696304
def w387 : Nat := 18427602680072109824
def w388 : Nat := 1374442311598145536
def w389 : Nat := 3689327842416599072
def w390 : Nat := 723390690314813440
def w391 : Nat := 3689294728218739202
def w392 : Nat := 14757397466580831950
def w393 : Nat := 18085032171453214960
def w394 : Nat := 6125176600259526570
def w395 : Nat := 17650807902529930308
def w396 : Nat := 8391407066500318276
def w397 : Nat := 9982979173465631402
def w398 : Nat := 13889366167627297008
def w399 : Nat := 17654204001891144960
def w400 : Nat := 6124999948254600960
def w401 : Nat := 6148909172203540560
def w402 : Nat := 4900184676557190144
def w403 : Nat := 17072282997399285486
def w404 : Nat := 4919317192497229036
def w405 : Nat := 12153224095645363436
def w406 : Nat := 5497853135693827148
def w407 : Nat := 18229622004988551328
def w408 : Nat := 5208492444341520456
def w409 : Nat := 6510615555426900570
def w410 : Nat := 1302123111085380114
def w411 : Nat := 6510516212833320960
def w412 : Nat := 5642531273756789836
def w413 : Nat := 5476481601762254592
def w414 : Nat := 225176545447116
def w415 : Nat := 3616953451574067200
def w416 : Nat := 14829509151453675520
def w417 : Nat := 18084988019189401800
def w418 : Nat := 18374348710541708492
def w419 : Nat := 3978648796731473920
def w420 : Nat := 14468034567615334600
def w421 : Nat := 6125139362893061580
def w422 : Nat := 14468072097039575786
def w423 : Nat := 144954089711794938
def w424 : Nat := 578988503900683002
def w425 : Nat := 18374136779675405324
def w426 : Nat := 14829721082319978688
def w427 : Nat := 18084992434415783116
def w428 : Nat := 14468036775228525258
def w429 : Nat := 361960258740285680
def w430 : Nat := 18446471433480505352
def w431 : Nat := 17867750050775891968
def w432 : Nat := 14323354221939181254
def w433 : Nat := 17867752258389082626
def w434 : Nat := 578721382704613384
def w435 : Nat := 17844096952906741666
def w436 : Nat := 578986296287492344
def w437 : Nat := 3544614382542585856
def w438 : Nat := 14178684914328981198
def w439 : Nat := 18374403900871474942
def w440 : Nat := 4195730024608447034
def w441 : Nat := 14902128587360370430
def w442 : Nat := 4919284078299369166
def w443 : Nat := 144905522221600462
def w444 : Nat := 227384158637774
def w445 : Nat := 14902060151351460032
def w446 : Nat := 4268005072857399296
def w447 : Nat := 14178726858979603700
def w448 : Nat := 18377770614066443520
def w449 : Nat := 18161042612889910280
def w450 : Nat := 723618074473451214
def w451 : Nat := 18377765116508303360
def w452 : Nat := 17654389596017982924
def w453 : Nat := 723666641963645690
def w454 : Nat := 17723082950778882570
def w455 : Nat := 17699427645296541610
def w456 : Nat := 4195718986542493744
def w457 : Nat := 18377781609182723840
def w458 : Nat := 17654390918867910400
def w459 : Nat := 6848379643453134080
def w460 : Nat := 14757181120488147466
def w461 : Nat := 14757386428514878660
def w462 : Nat := 18422807297545401760
def w463 : Nat := 17723124895429505072
def w464 : Nat := 17654374426193489920
def w465 : Nat := 18446726485818470400
def w466 : Nat := 17723259559834135210
def w467 : Nat := 18301797710643923980
def w468 : Nat := 723615866860260556
def w469 : Nat := 3689310181511073808
def w470 : Nat := 3689330050029789730
def w471 : Nat := 18446740762289765628
def w472 : Nat := 723399520767576072
def w473 : Nat := 17361654726817545468
def w474 : Nat := 13455119822572105776
def w475 : Nat := 14178709198074078436
def w476 : Nat := 8463724059399893040
def w477 : Nat := 18157117364967770634
def w478 : Nat := 578723590317804042
def w479 : Nat := 18377782493945987022
def w480 : Nat := 17654164419472535808
def w481 : Nat := 18391573925994430218
def w482 : Nat := 14123557815071077632
def w483 : Nat := 12804191827627450528
def w484 : Nat := 144733328392729138
def w485 : Nat := 4919149413894739028
def w486 : Nat := 8319081243147980880
def w487 : Nat := 4919281870686178508
def w488 : Nat := 6149046044221361356
def w489 : Nat := 12297866911897275596
def w490 : Nat := 11719107999768421026
def w491 : Nat := 17578572591318409890
def w492 : Nat := 3689480167726754474
def w493 : Nat := 14757357729543400106
def w494 : Nat := 14738273360186760584
def w495 : Nat := 18441921396665671116
def w496 : Nat := 19290708175521996
def w497 : Nat := 6727546665606908940
def w498 : Nat := 18446475848706886668
def w499 : Nat := 12297827174859843752
def w500 : Nat := 12297650565804591112
def w501 : Nat := 1012758004506692106
def w502 : Nat := 17506330657267317498
def w503 : Nat := 18085041001905977592
def w504 : Nat := 1083695196212432650
def w505 : Nat := 1229764173535182848
def w506 : Nat := 56221121917730
def w507 : Nat := 18228600945233166330
def w508 : Nat := 1083678660588339200
def w509 : Nat := 9982941644041390216
def w510 : Nat := 16927554084232937664
def w511 : Nat := 8589339904238122786
def w512 : Nat := 15408433634571829440
def w513 : Nat := 12176607495338065920
def w514 : Nat := 185800285268220
def w515 : Nat := 6269948566178059520
def w516 : Nat := 12176784447990702320
def w517 : Nat := 17866894562009806320
def w518 : Nat := 9277592187195924720
def w519 : Nat := 14902110926454845166
def w520 : Nat := 17216925813651197646
def w521 : Nat := 18422817605466914560
def w522 : Nat := 17940354033390252272
def w523 : Nat := 7378810217756544204
def w524 : Nat := 5642672561000991948
def w525 : Nat := 16493532915723193548
def w526 : Nat := 11574515958619894000
def w527 : Nat := 16348841531981086912
def w528 : Nat := 1012760212119882764
def w529 : Nat := 1012972142986185932
def w530 : Nat := 17072245467975044300
def w531 : Nat := 6510781126416199920
def w532 : Nat := 6125175870115086080
def w533 : Nat := 14612703875225534656
def w534 : Nat := 3617218365156946160
def w535 : Nat := 5787390436101386480
def w536 : Nat := 4919206811837696136
def w537 : Nat := 15987196961927065326
def w538 : Nat := 1229801702959424034
def w539 : Nat := 9838188447129945156
def w540 : Nat := 18374686483949813760
def w541 : Nat := 280375465148160
def w542 : Nat := 18422818481640243148
def w543 : Nat := 6076706975189880012
def w544 : Nat := 18389322813374988202
def w545 : Nat := 17578660895846036210
def w546 : Nat := 18389322229259435810
def w547 : Nat := 18229714724742558964
def w548 : Nat := 9838376094251151086
def w549 : Nat := 9838338564826909900
def w550 : Nat := 18229633043054504618
def w551 : Nat := 18302062624226802940
def w552 : Nat := 940421143088401420
def w553 : Nat := 17072298450691620092
def w554 : Nat := 5497782492071726092
def w555 : Nat := 940633073954704588
def w556 : Nat := 17940367279069396220
def w557 : Nat := 3834023641385087024
def w558 : Nat := 14251008530068127936
def w559 : Nat := 17723283843579232448
def w560 : Nat := 14178722443753222384
def w561 : Nat := 17072285205012476144
def w562 : Nat := 15348501729628968192
def w563 : Nat := 8430791280958648320
def w564 : Nat := 18384537738769792938
def w565 : Nat := 8463935990266196208
def w566 : Nat := 11719194096682856688
def w567 : Nat := 12153188773834312908
def w568 : Nat := 6221254864074593878
def w569 : Nat := 18374123533996261376
def w570 : Nat := 12321473641299487486
def w571 : Nat := 12297922102227042046
def w572 : Nat := 18446648042535757992
def w573 : Nat := 6293574064587359300
def w574 : Nat := 13527591348395026600
def w575 : Nat := 18374138987288595982
def w576 : Nat := 144958504938176254
def w577 : Nat := 18374125741609452034
def w578 : Nat := 217242383639891148
def w579 : Nat := 18375807985810406400
def w580 : Nat := 217295366356466940
def w581 : Nat := 18422818327021420456
def w582 : Nat := 18420566501437407138
def w583 : Nat := 18446641419696186018
def w584 : Nat := 9838318696308193978
def w585 : Nat := 13527558234197166730
def w586 : Nat := 795740797412248074
def w587 : Nat := 13310594009819298490
def w588 : Nat := 14106330392005165248
def w589 : Nat := 17506242352739691178
def w590 : Nat := 12297917687000660730
def w591 : Nat := 12153140206344118432
def w592 : Nat := 18084954904991541930
def w593 : Nat := 12321473624119618298
def w594 : Nat := 13527668614856699630
def w595 : Nat := 9838150917705703970
def w596 : Nat := 18389322959403876300
def w597 : Nat := 3617141098695273130
def w598 : Nat := 14902035867606362794
def w599 : Nat := 68962417282187508
def w600 : Nat := 12297904441321516782
def w601 : Nat := 17506319619201364208
def w602 : Nat := 16348894514697662704
def w603 : Nat := 13310576348913773226
def w604 : Nat := 3038251937388169738
def w605 : Nat := 16204216376634700016
def w606 : Nat := 13455254486976735914
def w607 : Nat := 17940365071456205562
def w608 : Nat := 16927618105015466746
def w609 : Nat := 17940276766928579242
def w610 : Nat := 14106383374721741040
def w611 : Nat := 13527611216913742522
def w612 : Nat := 14699973487531969536
def w613 : Nat := 17005853880677887488
def w614 : Nat := 273744035641592
def w615 : Nat := 506373483220369408
def w616 : Nat := 18446612720724707464
def w617 : Nat := 17868014964358770928
def w618 : Nat := 9259665749612490992
def w619 : Nat := 8246779703540740722
def w620 : Nat := 15625477333024561368
def w621 : Nat := 8608472841084956784
def w622 : Nat := 868082074056920076
def w623 : Nat := 16348879061405328098
def w624 : Nat := 14974187289516638208
def w625 : Nat := 1085099281151364108
def w626 : Nat := 2242511139975921664
def w627 : Nat := 1012746966440738816
def w628 : Nat := 15453292334606
def w629 : Nat := 1157690018086580464
def w630 : Nat := 17361656934430736126
def w631 : Nat := 1229781834440708112
def w632 : Nat := 16204214169021509358
def w633 : Nat := 18446497924838793248
def w634 : Nat := 16131612394020339712
def w635 : Nat := 2314885530818453536
def w636 : Nat := 940407897409257472
def w637 : Nat := 15046755950319947984
def w638 : Nat := 144678138062962688
def w639 : Nat := 18384537008625352448
def w640 : Nat := 15925008661554986752
def w641 : Nat := 144715667487203874
def w642 : Nat := 2459563668881416224
def w643 : Nat := 2459530554683556354
def w644 : Nat := 18446537661876225092
def w645 : Nat := 4629965331597684976
def w646 : Nat := 4900196771185098496
def w647 : Nat := 13310591802206107832
def w648 : Nat := 3472275313511104512
def w649 : Nat := 6655295901103053916
def w650 : Nat := 18084855562397962320
def w651 : Nat := 18446517793357509170
def w652 : Nat := 12297679264776069666
def w653 : Nat := 18157382278550649594
def w654 : Nat := 289581452671372492
def w655 : Nat := 3689347710935314994
def w656 : Nat := 14829734327999122636
def w657 : Nat := 14178682706715790540
def w658 : Nat := 578937728797297868
def w659 : Nat := 18446550907555369040
def w660 : Nat := 12587190073825341102
def w661 : Nat := 723392897928004098
def w662 : Nat := 15852912584593300480
def w663 : Nat := 15914595186925895680
def w664 : Nat := 2531867416101847040
def w665 : Nat := 12659337080509235200
def w666 : Nat := 15914683491453522000
def w667 : Nat := 1085097073538173450
def w668 : Nat := 14974412466062085324
def w669 : Nat := 4557361348983324672
def w670 : Nat := 3472540227093983472
def w671 : Nat := 8102240645108789488
def w672 : Nat := 9838113388281462784
def w673 : Nat := 11574251045037015040
def w674 : Nat := 16204163393918124224
def w675 : Nat := 18374401693258284284
def w676 : Nat := 5497994422938029260
def w677 : Nat := 14468025737162571968
def w678 : Nat := 3038240899322216448
def w679 : Nat := 12152963597288865792
def w680 : Nat := 6076759957906455804
def w681 : Nat := 12587011257156897804
def w682 : Nat := 11718929183099977728
def w683 : Nat := 9982791526344425472
def w684 : Nat := 6149085781258793200
def w685 : Nat := 217019414707634690
def w686 : Nat := 14699992179229646080
def w687 : Nat := 18374967589559402410
def w688 : Nat := 18374779942438196480
def w689 : Nat := 18229725762808512254
def w690 : Nat := 868084281670110734
def w691 : Nat := 18229538115687306324
def w692 : Nat := 868260890725363374
def w693 : Nat := 15046738289414422720
def w694 : Nat := 578725797930994700
def w695 : Nat := 6076481798644432896
def w696 : Nat := 16927342153366634496
def w697 : Nat := 15408221703705526272
def w698 : Nat := 12297783022596030592
def w699 : Nat := 12369980804383309824
def w700 : Nat := 6148913587429921876
def w701 : Nat := 12297643942965019138
def w702 : Nat := 18375811284345290496
def w703 : Nat := 18158794077250846464
def w704 : Nat := 12586998011477753856
def w705 : Nat := 6701458501668986112
def w706 : Nat := 18157293974023023274
def w707 : Nat := 578900199373056682
def w708 : Nat := 13455066839855529984
def w709 : Nat := 8463671076683317248
def w710 : Nat := 12297677057162879008
def w711 : Nat := 15924821744578221312
def w712 : Nat := 6076570103172059216
def w713 : Nat := 723406143607148046
def w714 : Nat := 18085034379066405618
def w715 : Nat := 18422817751495802658
def w716 : Nat := 6125138486719732992
def w717 : Nat := 4900009854208333056
def w718 : Nat := 5859552896077615184
def w719 : Nat := 12370168451504515754
def w720 : Nat := 3616990980998308386
def w721 : Nat := 14178532589018825796
def w722 : Nat := 12153113714985830536
def w723 : Nat := 6076556857492915268
def w724 : Nat := 4919140583441976396
def w725 : Nat := 15987177093408349404
def w726 : Nat := 9838265713591618186
def w727 : Nat := 2459583537400132146
def w728 : Nat := 4919273040233415876
def w729 : Nat := 2531904945526088226
def w730 : Nat := 18446725308997431022
def w731 : Nat := 18446738554676574970
def w732 : Nat := 361695345157406720
def w733 : Nat := 14757320200119158920
def w734 : Nat := 18446674533894045888
def w735 : Nat := 12659524727630441130
def w736 : Nat := 868068828377776128
def w737 : Nat := 18446744069414584320

def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w5],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4896]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w6,w7],[w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w6,w9,w5],[w3,w6,w5],[w1,w6,w5],[w10,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w4,w11],[w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w9,w5],[w13,w4,w5],[w4,w14,w5],[w15,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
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
def s3_d_2 : List (List Nat) := [[w4,w6,w5]]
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
def s4_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1930384845616847562
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(71777214294589695,3,[1,0,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(2,[(3,1,2)]),(0,[(0,0,1)]),(3,[(0,1,2)]),(0,[(2,0,1)]),(3,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,0,2),(1,3,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,64,128,512,2048,4096]
def s5_QM : List Nat := [1,4,16,32,256,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 18 18 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,1,3,0,4,5,19,18,20,22,23,10,14,9,21,8],[24,25,11,26,27,15,16,13,12,6,7,28,29,30,31,17]]
def s5_d_3 : List (List Nat) := [[w4,w6,w7,w16],[w15,w17,w4,w18],[w6,w19,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [203]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w4,w6,w7,w5,w18],[w4,w6,w9,w16,w5],[w20,w4,w6,w9,w5],[w17,w4,w6,w5,w18],[w21,w4,w14,w5,w18],[w15,w21,w4,w5,w18],[w4,w22,w6,w5,w18],[w15,w4,w22,w5,w18],[w15,w4,w23,w5,w18],[w4,w24,w6,w5,w18],[w4,w25,w6,w5,w18],[w4,w6,w5,w26,w18],[w4,w6,w16,w5,w26],[w4,w6,w16,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 22 [10209766277766411281,86720531]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 14 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w4,w6,w9,w5,w18],[w10,w4,w6,w5,w18],[w21,w4,w6,w5,w18],[w4,w14,w5,w18],[w15,w4,w6,w5,w18],[w15,w4,w5,w18],[w28,w4,w6,w5,w18],[w4,w6,w16,w5,w18],[w4,w6,w16,w5],[w20,w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 14) (nx := s5_x_4) (decHints s5_P 193 [8161666995789697251,3549983333035430912,4697850360343372371,3684858959018067220,3119620168895243689,5022426187239070027,135464321357504771,16216132622189936865,827267180175588160,864762748271279626,5988716927451742433,167236819191157285,12881890443254571582,166076469268832337,9080606742957656034]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 10 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 28 [266138040999809907,11178087568339245713,0]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s6_d_2 : List (List Nat) := [[w0,w9,w5],[w4,w6,w29],[w4,w11,w6],[w4,w30,w5],[w31,w6,w5],[w32,w6,w5],[w33,w4,w5],[w2,w10,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 8 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w4,w6,w5],[w4,w6,w9,w5],[w3,w4,w6,w5],[w1,w4,w6,w5],[w4,w6,w5,w34],[w2,w4,w6,w5],[w15,w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 10 [581519483136]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 7 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 7) (nx := s6_x_3) (decHints s6_P 12 [451118976617130256]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 206042826916233948
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,0,2)]),(1,[(3,1,2)]),(0,[(1,1,2),(0,3,0)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,3,0)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,128,512]
def s7_QM : List Nat := [1,2,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 14 14 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,0,4,5,14,16,8,10,12,13,9,3,20,30,11],[15,18,17,19,7,6,21,22,23,24,25,26,27,28,29,31]]
def s7_d_3 : List (List Nat) := [[w4,w5,w35,w18],[w36,w4,w37,w18],[w38,w5,w18,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [199579]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w40,w4,w6,w5,w18],[w4,w6,w5,w18,w41],[w42,w4,w6,w5,w18],[w4,w6,w5,w43,w18],[w36,w2,w6,w5,w18],[w2,w4,w6,w18,w39],[w36,w44,w6,w5,w18],[w4,w6,w5,w45,w18],[w36,w4,w6,w46,w18],[w4,w6,w5,w46,w18],[w4,w6,w46,w18],[w36,w4,w6,w47,w18],[w48,w4,w6,w5,w18],[w48,w6,w5,w18,w39],[w48,w6,w5,w18],[w49,w6,w5,w18,w39],[w50,w4,w6,w18,w39],[w51,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 31 [801641902525559619,2179842484331655956,3351366]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 18 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w2,w4,w6,w5,w18],[w44,w4,w6,w5,w18],[w36,w4,w6,w5,w18],[w4,w6,w5,w18,w39],[w50,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 18) (nx := s7_x_4) (decHints s7_P 112 [8891712051482833409,12793338642858774960,13190481851940565506,2918898495373643264,9286442203230354609,14461508688093034160,2963808617259778496,5476466291902189081,1270361032543120034,4411]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 5 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 5) (nx := s7_x_5) (decHints s7_P 16 [1720944629111591906,438651]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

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
def s8_d_1 : List (List Nat) := [[w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 2 := lowSearch s8_B s8_l_1 (by decide +kernel)

def s9_T : Nat := 783638292533873376
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,2,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,17,9,10,11,12,13,14,15,16,3,4,5,6],[7,8,18,19,20]]
def s9_d_3 : List (List Nat) := [[w4,w6,w5,w52],[w53,w4,w6,w5],[w4,w6,w54,w18],[w17,w4,w6,w18],[w6,w5,w26,w18],[w55,w6,w5,w18],[w48,w6,w5,w18],[w49,w6,w5,w18],[w20,w50,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [34]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 9 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w1,w4,w6,w5,w18],[w4,w6,w5,w34,w18],[w2,w4,w6,w5,w18],[w10,w4,w6,w5,w18],[w44,w4,w6,w5,w18],[w4,w6,w5,w18,w56],[w36,w4,w6,w5,w18],[w21,w4,w6,w5,w18],[w4,w6,w16,w5,w18],[w4,w6,w5,w18,w39],[w20,w4,w6,w5,w18],[w50,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (decHints s9_P 42 [266468933299739393,6923915060258844689,85850970529044519,3]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 12 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 12) (nx := s9_x_4) (decHints s9_P 25 [52521979651948800,11208187547489403182]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 549447538443290528
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,256,512,1024]
def s10_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 163820936154710598
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,64,512]
def s11_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12316407014408104684
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 215613122155512574
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512]
def s13_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12172289627275438316
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 786453085251308266
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,512,2048]
def s15_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 164087696573527268
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,7,[1,2,0,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18374966859414961920,7,[0,2,1,4],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,6,[4,3,0,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1080880403494997760,5,[0,4,1],false) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (12297829382473034410,4,[2,1,4],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (71776119077928960,4,[1,2,0],false) := mkSlice (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (4222189076152335,4,[4,1,0],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (47851476196393130,4,[2,1,4],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (281470681808895,4,[2,1,3,0],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (14757395258967641292,4,[4,0,3,2],true) := mkSlice (w := 2) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (1095216660735,3,[2,1,0],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,7,[1,2,0,4],false),(18374966859414961920,7,[0,2,1,4],false),(3689348814741910323,6,[0,3,2,4],false),(1085102592571150095,6,[4,3,0,1],false),(1080880403494997760,5,[0,4,1],false),(18446462603027742720,5,[0,1,2,3],false),(12297829382473034410,4,[2,1,4],false),(71776119077928960,4,[1,2,0],false),(1085086035472220160,4,[0,3,1],false),(4222189076152335,4,[4,1,0],false),(3674993371882992384,4,[0,2,4],false),(14355442858917939,4,[0,2,4],false),(12249977906276641280,4,[2,1,4],false),(47851476196393130,4,[2,1,4],false),(281470681808895,4,[2,1,3,0],false),(17361641481138401520,4,[1,0,3,4],false),(14757395258967641292,4,[4,0,3,2],true),(6148914691236517205,4,[1,2,3,4],false),(5787213827046133840,3,[1,3,4],false),(67555025218437360,3,[1,0,4],false),(1095216660735,3,[2,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(3,[(2,2,3)]),(1,[(2,0,2)]),(0,[(3,0,2)]),(1,[(2,0,2),(1,4,3)]),(12,[(0,1,2)]),(1,[(2,0,2),(3,4,3)]),(12,[(1,0,1)]),(4,[(0,0,2)]),(0,[(3,1,2)]),(5,[(2,0,2),(1,0,3)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(8,[(1,0,1)]),(1,[(1,2,3),(0,4,0)]),(2,[(1,2,3)]),(12,[(3,1,2)]),(3,[(0,2,3),(3,4,0)]),(4,[(0,0,2),(3,3,1)]),(2,[(1,0,3)]),(3,[(1,2,3)]),(4,[(1,0,2)]),(2,[(0,0,2)]),(3,[(3,2,3)]),(2,[(1,0,1),(1,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(1,[(2,0,1),(1,4,3)]),(1,[(2,0,1),(3,4,3)]),(2,[(1,0,1),(2,0,2)]),(1,[(0,0,3)]),(1,[(0,0,3),(0,0,2)]),(2,[(1,0,1),(0,0,3)]),(2,[(1,0,1),(3,0,3)]),(4,[(2,0,2)]),(0,[(0,2,3)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(1,[(2,0,3),(1,4,2)]),(1,[(2,0,3)]),(2,[(3,0,3)]),(2,[(3,0,3),(3,4,2)]),(2,[(0,2,3),(1,4,0)]),(2,[(1,2,3),(0,4,0)]),(2,[(3,2,3)]),(0,[(3,1,3)]),(2,[(3,0,3),(1,4,2)]),(12,[(3,0,1)]),(13,[(0,1,2)]),(3,[(1,2,3),(0,4,0)]),(0,[(1,0,1)]),(0,[(3,0,3)]),(1,[(3,2,3)]),(0,[(3,0,3),(1,0,2)]),(1,[(1,1,3),(2,4,2)]),(4,[(3,0,2)]),(4,[(1,0,1)]),(4,[(0,1,2),(1,3,0)]),(4,[(1,0,2),(0,3,1)]),(1,[(1,2,3),(2,4,2)]),(4,[(2,1,2)]),(6,[(3,0,1),(3,3,2)]),(6,[(0,1,2),(1,3,0)]),(1,[(1,2,3)]),(1,[(0,0,3),(1,4,2)]),(0,[(3,1,2),(1,4,0)]),(0,[(0,2,3),(1,4,0)]),(8,[(3,0,1)]),(13,[(3,1,2)]),(10,[(2,0,1)]),(2,[(0,2,3),(3,4,0)]),(0,[(1,0,2),(1,0,1)]),(12,[(3,0,1),(3,3,2)]),(12,[(0,1,2),(1,3,0)]),(13,[(0,1,2),(1,3,0)]),(10,[(0,0,2)]),(2,[(1,0,2),(0,4,3)]),(4,[(2,0,2),(3,0,2)]),(2,[(3,0,2)]),(1,[(0,0,3),(2,4,2)]),(1,[(1,2,3),(3,4,0)]),(10,[(3,0,2),(1,3,1)]),(11,[(2,0,2)]),(4,[(0,1,2),(3,3,0)]),(11,[(0,0,1)]),(0,[(2,2,3)]),(1,[(2,0,2),(2,0,3)]),(1,[(1,1,2),(0,4,3)]),(1,[(1,1,2),(2,4,3)]),(2,[(1,2,3),(2,4,0)]),(0,[(0,1,2)]),(7,[(0,1,2)]),(2,[(2,2,3),(3,2,3)]),(4,[(0,1,2)]),(4,[(0,0,1)]),(7,[(1,0,1)]),(0,[(3,0,3),(0,1,2)]),(4,[(3,0,1)]),(4,[(2,0,1)]),(0,[(3,0,3),(3,4,2)]),(1,[(1,0,1),(1,2,3)]),(10,[(1,0,1),(0,3,2)]),(4,[(1,1,2),(0,3,0)]),(1,[(1,0,1),(2,2,3)]),(10,[(1,0,1)]),(2,[(1,0,2),(2,4,3)]),(11,[(2,0,1)]),(7,[(3,1,2)]),(4,[(1,0,1),(0,0,1)]),(9,[(3,0,2)]),(4,[(2,0,1),(1,3,2)]),(4,[(3,0,1),(1,3,2)]),(0,[(1,0,1),(0,4,2)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(4,[(1,1,2),(2,3,0)]),(0,[(3,1,2),(3,0,3)]),(1,[(2,0,3),(0,0,3)]),(1,[(2,0,3),(3,4,2)]),(1,[(3,2,3),(3,4,0)]),(0,[(3,1,3),(3,4,2)]),(0,[(3,1,3),(1,4,0)]),(11,[(0,0,2)]),(0,[(0,2,3),(1,0,1)]),(4,[(2,0,1),(3,3,2)]),(0,[(2,2,3),(1,0,1)]),(8,[(3,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,5,6,7,10,12,13,14,15,17,18,22,25],[0,1,3,4,8,9,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32,64,128,1024,4096,8192,16384,32768,131072,262144,4194304,33554432]
def s16_QM : List Nat := [1,2,8,16,256,512,2048,65536,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 147 147 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[8,4,18,12,5,2,3,7,6,17,14,15,10,16,11,0],[1,9,20,13,33,36,19,80,40,27,25,28,46,32,60,21],[35,114,41,31,56,30,49,87,54,43,113,117,39,57,50,45],[58,89,82,42,66,72,75,48,71,22,44,64,34,55,53,84],[70,29,85,86,26,23,115,63,119,107,127,149,103,69,148,67],[52,59,778,61,118,139,133,1759,147,153,83,74,77,65,104,88],[156,126,38,359,152,93,237,130,108,154,159,162,168,169,47,151],[157,158,90,238,256,258,167,172,97,99,216,350,24,848,155,161],[166,183,102,243,273,282,310,337,343,358,380,98,150,160,163,165],[180,186,78,207,215,242,244,250,257,260,263,264,122,271,304,353],[381,132,405,434,436,440,449,458,467,73,725,1488,170,174,176,177],[178,182,185,188,191,192,193,204,206,210,214,218,227,228,230,231],[235,240,241,248,251,259,261,262,270,272,286,293,297,307,327,328],[330,339,345,367,371,391,397,401,164,101,179,181,201,217,219,220],[222,223,225,233,246,247,249,255,265,266,268,269,274,275,276,277],[283,284,288,289,294,296,300,302,303,305,309,311,317,318,329,332],[334,340,344,349,351,357,360,374,377,379,395]]
def s16_d_3_0 : List (List Nat) := [[w9,w57,w58,w59],[w60,w4,w61,w58],[w13,w62,w63,w58],[w4,w6,w63,w64],[w65,w4,w6,w63],[w4,w63,w66,w58],[w67,w6,w68,w69],[w70,w6,w71,w56],[w2,w72,w6,w58],[w73,w57,w58,w59],[w74,w73,w5,w59],[w75,w73,w56,w59],[w75,w76,w77,w56],[w76,w6,w77,w78],[w2,w6,w57,w79],[w80,w2,w6,w57],[w4,w66,w78,w58],[w6,w81,w57,w58],[w82,w2,w74,w6],[w6,w57,w83,w58],[w6,w84,w57,w58],[w6,w71,w78,w58],[w2,w66,w78,w58],[w85,w2,w78,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 5 [1011127909757]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w6,w86,w78,w58],[w6,w87,w78,w58],[w88,w89,w78,w58],[w90,w61,w91,w58],[w91,w92,w93,w58],[w4,w6,w61,w79],[w67,w4,w6,w61],[w61,w91,w93,w58],[w6,w61,w79,w93],[w67,w6,w61,w93],[w94,w95,w56,w58],[w74,w6,w96,w58],[w97,w96,w66,w58],[w98,w97,w96,w58],[w32,w6,w99,w79],[w90,w6,w79,w93],[w67,w90,w6,w93],[w100,w6,w101,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 3 [255960]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := (s16_d_3_0 ++ s16_d_3_1)
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append s16_l_3_0 s16_l_3_1)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 42 = s16_d_3.length := by decide +kernel
def s16_d_4_0 : List (List Nat) := [[w103,w104,w4,w73,w18],[w105,w106,w4,w18,w58],[w103,w107,w4,w18,w58],[w6,w5,w108,w56,w58],[w75,w109,w4,w18,w58],[w75,w4,w110,w18,w58],[w9,w89,w56,w58,w59],[w111,w9,w5,w56,w59],[w6,w112,w5,w56,w59],[w6,w113,w5,w56,w58],[w2,w6,w9,w57,w58],[w2,w9,w57,w58],[w2,w75,w9,w56,w58],[w2,w6,w9,w78,w58],[w114,w115,w5,w56,w58],[w116,w9,w5,w117,w58],[w111,w115,w5,w56,w58],[w4,w9,w61,w58],[w4,w74,w6,w112,w5],[w118,w4,w74,w6,w5],[w111,w119,w5,w56,w58],[w4,w74,w114,w5,w58],[w120,w6,w5,w56,w58],[w103,w121,w4,w9,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 17 [12888434812669078815,12335913337759453617]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w122,w4,w9,w5,w58],[w103,w32,w6,w112,w18],[w103,w123,w4,w9,w18],[w124,w4,w9,w18,w58],[w125,w9,w89,w18,w58],[w9,w92,w93,w58],[w111,w119,w5,w126,w58],[w75,w9,w5,w69,w58],[w6,w127,w5,w69,w58],[w13,w5,w128,w56,w58],[w6,w5,w128,w56,w129],[w13,w5,w130,w56,w58],[w6,w5,w131,w56,w58],[w6,w132,w5,w56,w58],[w4,w74,w6,w5,w133],[w134,w4,w114,w62,w18],[w134,w4,w6,w135,w18],[w134,w106,w4,w18,w58],[w13,w5,w136,w18,w58],[w13,w62,w68,w56,w58],[w13,w68,w56,w58],[w134,w13,w62,w56,w58],[w6,w68,w56,w58,w129],[w4,w74,w6,w62,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 20 [2485280179387347581,2870994355948953631]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w4,w6,w62,w63,w58],[w4,w6,w63,w56,w58],[w4,w6,w63,w58],[w4,w6,w68,w64,w56],[w65,w4,w6,w68,w56],[w134,w4,w6,w132,w18],[w134,w137,w4,w6,w18],[w65,w4,w6,w68,w18],[w6,w68,w69,w58],[w6,w138,w77,w56,w58],[w6,w139,w138,w140,w58],[w103,w6,w138,w140,w58],[w4,w141,w138,w91,w58],[w4,w6,w141,w142,w58],[w143,w144,w4,w6,w58],[w6,w142,w138,w140,w58],[w143,w6,w138,w140,w58],[w145,w4,w6,w18,w58],[w143,w145,w4,w6,w18],[w4,w146,w30,w18,w58],[w13,w5,w147,w56,w58],[w111,w13,w5,w77,w56],[w2,w13,w57,w58],[w2,w13,w74,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 30 [3396351772958990367,17857158988831469347,10241039468714622275,315220038478827]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w2,w146,w6,w56,w58],[w2,w13,w6,w78,w58],[w148,w13,w5,w56,w58],[w13,w149,w74,w5,w58],[w150,w13,w74,w5,w58],[w103,w13,w121,w4,w58],[w151,w152,w4,w5,w58],[w13,w122,w4,w5,w58],[w103,w13,w123,w4,w18],[w124,w13,w4,w18,w58],[w103,w13,w89,w140,w58],[w103,w153,w13,w18,w58],[w13,w5,w154,w140,w58],[w111,w152,w155,w5,w58],[w13,w156,w5,w157,w58],[w13,w155,w5,w158,w58],[w13,w156,w159,w5,w58],[w160,w4,w5,w157,w58],[w161,w13,w155,w5,w58],[w162,w4,w6,w18,w58],[w163,w146,w6,w18,w58],[w4,w146,w164,w18,w58],[w6,w113,w5,w165,w58],[w166,w6,w167,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 5 [8534818]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w13,w168,w167,w5,w58],[w151,w4,w30,w5,w58],[w169,w4,w30,w5,w58],[w170,w4,w6,w18,w58],[w4,w6,w5,w171,w58],[w75,w4,w6,w172,w58],[w4,w6,w173,w158,w58],[w2,w33,w73,w56,w58],[w2,w33,w76,w56,w58],[w70,w2,w6,w77,w56],[w2,w33,w6,w172,w58],[w6,w71,w34,w56,w58],[w2,w174,w6,w56,w58],[w70,w2,w175,w6,w56],[w2,w6,w176,w56,w58],[w2,w6,w34,w177,w58],[w2,w178,w6,w56,w58],[w2,w74,w6,w34,w58],[w2,w6,w179,w56,w58],[w70,w4,w6,w71,w18],[w4,w6,w5,w180,w177],[w6,w181,w5,w34,w58],[w90,w174,w6,w56,w58],[w6,w5,w180,w34,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 7 [10245552055517380143]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w72,w6,w5,w34,w58],[w178,w6,w155,w5,w58],[w6,w5,w182,w56,w58],[w4,w73,w5,w183,w58],[w73,w89,w56,w58,w59],[w111,w73,w5,w56,w59],[w6,w184,w5,w56,w59],[w6,w73,w56,w59,w185],[w75,w4,w73,w18,w59],[w6,w186,w5,w56,w58],[w2,w6,w73,w57,w58],[w2,w73,w57,w58],[w2,w74,w73,w5,w58],[w187,w2,w6,w73,w56],[w2,w75,w73,w56,w58],[w2,w188,w6,w56,w58],[w2,w6,w73,w78,w58],[w6,w189,w5,w56,w58],[w4,w74,w73,w5,w58],[w4,w6,w73,w78,w58],[w151,w4,w73,w5,w58],[w190,w4,w73,w18,w58],[w4,w191,w73,w18,w58],[w6,w73,w69,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 17 [7203014283854029647,6052220739547222637,103749183]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w76,w5,w130,w56,w58],[w76,w5,w147,w56,w58],[w111,w76,w5,w77,w56],[w76,w6,w77,w56,w185],[w75,w4,w76,w77,w18],[w2,w192,w6,w5,w58],[w2,w76,w57,w58],[w2,w76,w74,w5,w58],[w2,w193,w6,w56,w58],[w2,w75,w76,w56,w58],[w2,w76,w6,w78,w58],[w6,w194,w5,w56,w59],[w2,w148,w6,w56,w58],[w2,w6,w57,w58,w59],[w2,w74,w6,w5,w59],[w2,w195,w6,w5,w58],[w2,w75,w6,w56,w59],[w2,w6,w78,w59],[w6,w196,w5,w56,w59],[w4,w6,w57,w58,w59],[w4,w74,w6,w5,w59],[w4,w195,w6,w5,w58],[w197,w2,w6,w56,w58],[w2,w6,w77,w57,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 25 [1644643936749416674,6048988449484239601,5297387189577279]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w2,w74,w6,w5,w77],[w2,w6,w198,w77,w58],[w2,w6,w77,w78,w58],[w2,w75,w6,w77,w56],[w2,w199,w6,w77,w56],[w2,w6,w77,w78],[w2,w6,w77,w140,w58],[w2,w6,w77,w69,w58],[w4,w74,w6,w5,w77],[w4,w6,w198,w77,w58],[w4,w6,w77,w78,w58],[w2,w6,w57,w58,w129],[w2,w200,w6,w56,w58],[w2,w201,w6,w57,w58],[w2,w201,w6,w78,w58],[w2,w6,w57,w140,w58],[w4,w6,w198,w78,w58],[w2,w6,w78,w69,w58],[w2,w6,w5,w171,w58],[w2,w75,w6,w172,w58],[w6,w81,w89,w56,w58],[w2,w6,w57,w58,w202],[w2,w74,w6,w89,w58],[w2,w111,w6,w57,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 31 [985200210622754732,4559034716229036908,3287535441619056656,1863820713375]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w82,w2,w111,w6,w56],[w2,w6,w57,w154,w58],[w82,w2,w6,w57,w58],[w2,w6,w141,w57,w58],[w2,w6,w203,w57,w58],[w2,w6,w57,w58,w204],[w205,w2,w6,w57,w58],[w206,w2,w6,w57,w58],[w6,w89,w207,w56,w58],[w2,w6,w208,w58],[w2,w209,w6,w56,w58],[w6,w71,w210,w56,w58],[w6,w71,w56,w58,w185],[w2,w6,w61,w58],[w2,w175,w6,w78,w58],[w6,w81,w96,w56,w58],[w2,w74,w6,w158,w58],[w2,w211,w74,w6,w58],[w2,w74,w6,w58,w185],[w2,w111,w6,w78,w58],[w6,w212,w56,w58,w185],[w2,w213,w6,w78,w58],[w2,w75,w6,w78,w58],[w2,w214,w6,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 43 [15070539049248236639,17907098737847513030,17739550062241052173,16125177152753713122,840163462878198]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w2,w6,w198,w78,w58],[w2,w215,w6,w78,w58],[w2,w6,w78,w216,w58],[w217,w2,w6,w78,w58],[w2,w218,w6,w78,w58],[w2,w6,w154,w140,w58],[w2,w6,w89,w79,w140],[w80,w2,w6,w89,w140],[w219,w6,w155,w5,w58],[w100,w6,w220,w5,w58],[w2,w6,w221,w18,w58],[w2,w100,w27,w18,w58],[w2,w75,w6,w69,w58],[w2,w6,w64,w69,w185],[w2,w222,w223,w6,w58],[w2,w6,w168,w167,w58],[w4,w74,w196,w5,w58],[w4,w6,w61,w58,w129],[w116,w224,w56,w58],[w188,w4,w6,w198,w58],[w225,w4,w6,w56,w58],[w4,w6,w224,w177,w58],[w4,w74,w6,w224,w58],[w4,w198,w224,w66,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 42 [13406644416869770232,14635232872357445410,9800957281473312802,18096302430385328353,7416246201339]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w85,w4,w198,w224,w58],[w226,w4,w6,w56,w58],[w201,w4,w6,w61,w58],[w227,w6,w5,w57,w58],[w4,w74,w6,w5,w154],[w82,w4,w74,w6,w5],[w4,w6,w203,w57,w185],[w205,w4,w6,w57,w185],[w4,w6,w154,w78,w58],[w4,w89,w78,w216,w58],[w217,w4,w89,w78,w58],[w4,w6,w61,w78,w58],[w6,w5,w57,w228,w58],[w4,w6,w5,w57,w79],[w80,w4,w6,w5,w57],[w229,w6,w5,w57,w58],[w6,w92,w228,w56,w58],[w4,w6,w61,w154,w58],[w4,w6,w5,w203,w230],[w6,w231,w5,w78,w58],[w6,w5,w61,w93,w58],[w90,w6,w61,w58],[w6,w61,w92,w93,w58],[w4,w61,w91,w92,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 35 [16082288707332650015,18352761234570026400,4289310179892718404,18018329068116832738,2748679320123]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w4,w6,w61,w93,w58],[w6,w61,w93,w58],[w4,w61,w91,w58],[w4,w6,w203,w61,w58],[w4,w6,w61,w58,w232],[w206,w4,w6,w61,w58],[w233,w94,w5,w56,w58],[w234,w94,w5,w56,w58],[w94,w4,w235,w5,w58],[w236,w74,w6,w5,w58],[w111,w6,w96,w56,w58],[w6,w77,w96,w56,w202],[w6,w96,w64,w56,w202],[w6,w96,w237,w56,w58],[w227,w74,w6,w5,w58],[w111,w227,w74,w5,w58],[w188,w6,w96,w56,w58],[w6,w97,w96,w58],[w6,w77,w96,w56,w58],[w94,w4,w74,w5,w58],[w238,w6,w5,w56,w58],[w4,w74,w6,w239,w58],[w240,w4,w74,w6,w58],[w4,w74,w6,w102,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 41 [17617861778607340925,6915824955742695255,17415903371595831285,7491868869020074546,7275142627180208044,1008118313183]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w4,w74,w6,w5,w241],[w6,w242,w5,w78,w58],[w88,w6,w5,w78,w58],[w4,w6,w243,w78,w58],[w188,w244,w4,w6,w58],[w245,w6,w246,w18,w58],[w32,w247,w6,w18,w58],[w6,w5,w248,w140,w58],[w188,w6,w5,w69,w58],[w249,w6,w224,w69,w58],[w188,w6,w224,w69,w58],[w250,w225,w4,w6,w58],[w6,w5,w131,w251,w58],[w252,w226,w4,w6,w58],[w6,w132,w5,w126,w58],[w32,w6,w99,w140,w58],[w32,w6,w5,w79,w140],[w80,w32,w6,w5,w140],[w4,w6,w99,w89,w79],[w5,w92,w93,w253,w58],[w6,w99,w92,w93,w58],[w6,w5,w92,w79,w93],[w67,w6,w5,w92,w93],[w90,w6,w93,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 19 [13222418938784177954,17357501859001563134,52651172460068146]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_13 : List (List Nat) := [[w4,w6,w92,w79,w93],[w67,w4,w6,w92,w93],[w92,w93,w253,w58],[w6,w92,w79,w93],[w67,w6,w92,w93],[w94,w4,w95,w18,w58],[w94,w254,w4,w5,w58],[w238,w6,w5,w255,w58],[w238,w6,w5,w256,w58],[w257,w6,w258,w5,w58],[w238,w6,w5,w126,w58],[w259,w100,w114,w5,w58],[w100,w6,w258,w5,w58],[w100,w114,w155,w5,w58],[w100,w6,w101,w155,w58],[w240,w100,w6,w155,w58],[w100,w6,w102,w155,w5],[w65,w100,w6,w155,w5],[w260,w6,w155,w5,w58],[w111,w4,w6,w101,w102],[w6,w261,w5,w69,w58],[w262,w6,w5,w64,w69],[w222,w6,w167,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_13 : LevelN true s16_T 4 s16_d_4_13 := levelStep_fast (nl := 42) (nx := s16_x_3) (decHints s16_P 41 [9042445164422856061,4259980045593587935,11492479793419418939,13208970808337851903,18136241259744319415,9797730490708110090,2737]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := (((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ ((s16_d_4_3 ++ s16_d_4_4) ++ (s16_d_4_5 ++ s16_d_4_6))) ++ ((s16_d_4_7 ++ (s16_d_4_8 ++ s16_d_4_9)) ++ ((s16_d_4_10 ++ s16_d_4_11) ++ (s16_d_4_12 ++ s16_d_4_13))))
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append (LevelN_append s16_l_4_3 s16_l_4_4) (LevelN_append s16_l_4_5 s16_l_4_6))) (LevelN_append (LevelN_append s16_l_4_7 (LevelN_append s16_l_4_8 s16_l_4_9)) (LevelN_append (LevelN_append s16_l_4_10 s16_l_4_11) (LevelN_append s16_l_4_12 s16_l_4_13))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 335 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w4,w6,w68,w18,w58],[w103,w4,w9,w263,w18,w58],[w4,w9,w5,w264,w18,w58],[w4,w6,w263,w18,w58,w265],[w4,w6,w263,w18,w58,w59],[w2,w6,w263,w56,w58],[w201,w32,w6,w5,w18,w58],[w201,w6,w5,w263,w56,w58],[w4,w6,w5,w264,w56,w58],[w103,w21,w4,w6,w263,w58],[w104,w4,w114,w5,w18,w58],[w104,w4,w9,w139,w5,w18],[w103,w104,w4,w9,w5,w18],[w4,w6,w5,w266,w18,w58],[w104,w4,w30,w5,w18,w58],[w267,w4,w6,w5,w18,w58],[w104,w6,w5,w34,w56,w58],[w70,w104,w4,w6,w5,w18],[w104,w4,w73,w5,w18,w58],[w104,w4,w6,w5,w18,w59],[w2,w104,w6,w5,w56,w58],[w103,w2,w104,w4,w6,w18],[w103,w21,w104,w4,w6,w5],[w268,w106,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 36 [905533130246500834,2453067670600420369,2256881714109684625,13758765]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w106,w269,w4,w5,w18,w58],[w270,w106,w4,w5,w18,w58],[w106,w4,w5,w18,w58,w271],[w272,w106,w4,w5,w18,w58],[w106,w273,w4,w5,w18,w58],[w106,w4,w139,w5,w18,w58],[w103,w106,w4,w5,w18,w58],[w4,w9,w5,w274,w18,w58],[w275,w4,w9,w5,w18,w58],[w201,w0,w30,w5,w18,w58],[w276,w4,w6,w5,w18,w58],[w0,w6,w5,w277,w18,w58],[w0,w6,w5,w180,w56,w58],[w107,w4,w73,w5,w18,w58],[w107,w4,w5,w18,w58],[w103,w0,w4,w73,w18,w58],[w278,w4,w6,w5,w18,w58],[w4,w6,w5,w108,w18,w58],[w0,w6,w5,w77,w56,w58],[w2,w279,w6,w5,w18,w58],[w2,w275,w4,w6,w18,w58],[w6,w280,w5,w56,w58],[w0,w6,w224,w56,w58],[w21,w4,w6,w5,w274,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 35 [11185564000837647131,2234330906785395355,16726945751533295101,51136598380069]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w21,w275,w4,w6,w5,w58],[w119,w4,w196,w5,w18,w58],[w119,w4,w5,w18,w58],[w245,w0,w6,w5,w18,w58],[w281,w4,w114,w5,w18,w58],[w4,w6,w274,w18,w58,w185],[w282,w0,w4,w6,w18,w58],[w4,w6,w112,w5,w18,w133],[w4,w6,w9,w68,w18,w58],[w118,w4,w6,w62,w5,w18],[w4,w9,w5,w128,w18,w58],[w4,w9,w5,w130,w18,w58],[w103,w283,w4,w9,w18,w58],[w134,w3,w4,w9,w18,w58],[w4,w62,w9,w68,w18,w58],[w4,w9,w68,w18,w58],[w134,w4,w62,w9,w18,w58],[w4,w9,w5,w284,w18,w58],[w285,w4,w9,w5,w18,w58],[w4,w286,w9,w5,w18,w58],[w4,w30,w112,w5,w18,w58],[w4,w30,w9,w18,w58,w185],[w109,w4,w89,w18,w58],[w111,w109,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 27 [2765808492856046489,4478075699236889245,32]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w109,w4,w6,w18,w58,w185],[w4,w9,w89,w18,w58,w265],[w4,w6,w112,w5,w18,w265],[w4,w6,w287,w5,w18,w58],[w4,w288,w9,w5,w18,w58],[w4,w289,w9,w5,w18,w58],[w75,w1,w4,w9,w18,w58],[w149,w6,w110,w5,w18,w58],[w4,w110,w89,w18,w58],[w111,w4,w110,w5,w18,w58],[w4,w6,w110,w18,w58,w185],[w4,w6,w290,w5,w18,w58],[w6,w9,w5,w56,w58,w59],[w4,w9,w89,w18,w58,w59],[w111,w4,w9,w5,w18,w59],[w4,w6,w112,w5,w18,w59],[w4,w6,w291,w5,w18,w58],[w4,w6,w113,w5,w18,w58],[w292,w6,w9,w5,w56,w58],[w111,w4,w9,w5,w77,w18],[w2,w6,w9,w5,w172,w58],[w2,w6,w9,w89,w56,w58],[w2,w9,w89,w56,w58],[w2,w175,w9,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 60 [4751900409923847155,3450303271799239138,18315931747720574206,2679390150428012340,13741137739854128416,16943070861364765105,2880827434559]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w2,w111,w9,w5,w56,w58],[w2,w6,w112,w5,w56,w58],[w2,w6,w9,w56,w58,w185],[w2,w293,w6,w5,w18,w58],[w103,w2,w4,w6,w112,w18],[w2,w75,w4,w9,w18,w58],[w2,w4,w168,w9,w18,w58],[w294,w114,w9,w5,w56,w58],[w294,w116,w9,w5,w56,w58],[w294,w6,w115,w5,w56,w58],[w6,w115,w5,w56,w58],[w6,w9,w5,w295,w56,w58],[w294,w6,w9,w5,w117,w58],[w294,w175,w9,w5,w56,w58],[w294,w111,w9,w5,w56,w58],[w294,w6,w112,w5,w56,w58],[w32,w6,w9,w5,w56,w58],[w4,w6,w9,w5,w57,w58],[w4,w9,w5,w57,w58],[w4,w9,w5,w154,w56,w58],[w4,w9,w5,w296,w56,w58],[w297,w9,w5,w56,w58],[w4,w9,w92,w56,w58],[w236,w6,w9,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 90 [8498612794352115247,3428074254353010479,285168532381486799,17906920500360070386,4549228528882900817,9592445103647095472,2427917463254408124,13677065841541529374,12776957450603209150,12948452430445093297,8474872178157521]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w4,w6,w112,w5,w56,w202],[w100,w6,w9,w5,w56,w58],[w4,w74,w6,w9,w5,w58],[w111,w4,w6,w112,w5,w56],[w118,w111,w4,w6,w5,w56],[w111,w100,w9,w5,w56,w58],[w111,w4,w114,w5,w56,w58],[w111,w4,w74,w9,w5,w58],[w4,w74,w9,w5,w58],[w4,w6,w5,w298,w56,w58],[w75,w4,w9,w5,w56,w58],[w4,w6,w127,w5,w56,w58],[w4,w6,w9,w5,w78,w58],[w299,w6,w9,w5,w56,w58],[w121,w4,w6,w9,w5,w58],[w21,w32,w6,w9,w5,w58],[w121,w4,w9,w5,w58],[w103,w21,w4,w9,w89,w58],[w21,w4,w9,w5,w154,w58],[w21,w4,w9,w5,w296,w58],[w21,w300,w6,w9,w5,w58],[w301,w15,w21,w4,w6,w58],[w21,w4,w9,w92,w58],[w21,w236,w6,w9,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 46 [5428232140202136056,18067103964292887647,1218982232056638227,17416003060153397112,12760934253836778275,29803376914867]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w21,w4,w6,w112,w5,w202],[w151,w4,w6,w9,w5,w58],[w21,w100,w6,w9,w5,w58],[w111,w151,w4,w9,w5,w58],[w151,w4,w9,w5,w58],[w111,w21,w100,w9,w5,w58],[w103,w301,w21,w4,w6,w58],[w103,w21,w4,w6,w112,w5],[w21,w4,w9,w5,w164,w58],[w302,w21,w4,w6,w5,w58],[w4,w303,w6,w9,w5,w58],[w75,w21,w4,w9,w5,w58],[w21,w4,w6,w127,w5,w58],[w21,w304,w6,w9,w5,w58],[w21,w4,w168,w9,w5,w58],[w21,w4,w6,w305,w5,w58],[w293,w4,w114,w5,w18,w58],[w111,w293,w4,w5,w18,w58],[w4,w114,w115,w5,w18,w58],[w4,w114,w112,w5,w18,w58],[w111,w4,w115,w5,w18,w58],[w107,w32,w6,w5,w18,w58],[w32,w6,w9,w5,w251,w58],[w306,w32,w6,w9,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 21 [2819665937995115323,3113664459849834719,28013]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w32,w6,w112,w5,w18,w58],[w32,w6,w9,w18,w58,w185],[w103,w32,w6,w9,w18,w58],[w82,w301,w4,w6,w18,w58],[w103,w4,w6,w112,w89,w18],[w82,w4,w6,w112,w5,w18],[w4,w6,w127,w89,w18,w58],[w304,w6,w9,w89,w18,w58],[w4,w6,w305,w89,w18,w58],[w307,w4,w6,w5,w18,w58],[w4,w6,w308,w5,w18,w58],[w123,w4,w9,w5,w18,w58],[w103,w32,w4,w9,w18,w58],[w103,w32,w9,w89,w18,w58],[w103,w309,w9,w89,w18,w58],[w309,w9,w5,w154,w18,w58],[w4,w9,w89,w18,w58,w310],[w4,w9,w89,w18,w58,w311],[w103,w4,w112,w9,w89,w18],[w4,w112,w9,w5,w154,w18],[w4,w9,w5,w312,w18,w58],[w118,w103,w4,w9,w89,w18],[w118,w4,w9,w5,w154,w18],[w4,w127,w9,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 14 [11592111460732431423,2458734695074955773,5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w4,w9,w154,w18,w58,w185],[w304,w9,w89,w18,w58],[w4,w305,w9,w89,w18,w58],[w4,w9,w313,w89,w18,w58],[w103,w4,w9,w314,w89,w58],[w103,w4,w9,w154,w18,w58],[w103,w161,w4,w9,w18,w58],[w4,w9,w5,w314,w154,w58],[w315,w4,w9,w5,w154,w58],[w307,w4,w9,w5,w18,w58],[w4,w9,w154,w92,w18,w58],[w4,w9,w5,w154,w18,w58],[w316,w4,w9,w5,w18,w58],[w4,w317,w9,w5,w18,w58],[w318,w4,w9,w5,w18,w58],[w319,w4,w9,w5,w18,w58],[w4,w112,w9,w5,w296,w18],[w118,w4,w9,w5,w296,w18],[w320,w300,w6,w9,w5,w58],[w300,w6,w9,w18,w58,w185],[w4,w6,w73,w18,w58,w185],[w301,w4,w6,w18,w58,w321],[w4,w6,w322,w5,w18,w58],[w301,w323,w4,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 24 [1253722736180535935,4547267488252236514,2335908439]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w4,w6,w5,w324,w18,w58],[w15,w4,w6,w325,w18,w58],[w15,w4,w6,w127,w18,w58],[w326,w4,w112,w5,w18,w58],[w4,w7,w9,w92,w18,w58],[w4,w327,w9,w5,w18,w58],[w4,w9,w139,w92,w18,w58],[w103,w4,w9,w92,w18,w58],[w4,w327,w9,w92,w18,w58],[w4,w112,w9,w92,w18,w58],[w118,w4,w9,w92,w18,w58],[w4,w9,w328,w92,w58],[w252,w4,w9,w92,w58],[w302,w4,w175,w5,w18,w58],[w190,w4,w9,w5,w18,w58],[w304,w175,w9,w5,w18,w58],[w4,w191,w9,w5,w18,w58],[w103,w329,w4,w175,w9,w18],[w281,w236,w6,w5,w18,w58],[w236,w6,w9,w5,w330,w58],[w331,w236,w6,w9,w5,w58],[w4,w6,w5,w332,w18,w58],[w333,w4,w6,w112,w5,w18],[w119,w100,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 37 [13713706237618772811,12948833245565399985,12804548538653717027,3481875265680513825,65781312395]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w100,w6,w9,w5,w126,w58],[w334,w100,w6,w9,w5,w58],[w4,w6,w335,w5,w18,w58],[w257,w9,w5,w158,w18,w58],[w111,w119,w4,w5,w18,w58],[w111,w119,w100,w5,w18,w58],[w111,w100,w9,w5,w126,w58],[w111,w334,w100,w9,w5,w58],[w4,w9,w5,w158,w157,w58],[w4,w159,w9,w5,w158,w58],[w4,w7,w9,w158,w18,w58],[w4,w335,w9,w5,w18,w58],[w4,w9,w139,w158,w18,w58],[w4,w9,w5,w336,w18,w58],[w118,w111,w4,w112,w5,w18],[w302,w111,w4,w5,w18,w58],[w111,w304,w9,w5,w18,w58],[w4,w6,w112,w5,w18,w310],[w4,w6,w127,w5,w18,w58],[w4,w6,w7,w325,w18,w58],[w4,w6,w112,w5,w18,w311],[w118,w4,w6,w5,w298,w18],[w103,w301,w4,w6,w112,w18],[w118,w103,w301,w4,w6,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 15 [17595471023325532383,2881194663329377203,224036]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w301,w337,w4,w6,w18,w58],[w338,w4,w6,w5,w18,w58],[w4,w6,w339,w5,w18,w58],[w4,w6,w112,w339,w5,w18],[w103,w4,w6,w239,w18,w58],[w4,w9,w164,w18,w58,w185],[w302,w4,w6,w18,w58,w185],[w282,w4,w6,w9,w18,w58],[w340,w4,w6,w5,w18,w58],[w75,w4,w9,w5,w341,w58],[w342,w75,w4,w9,w5,w58],[w4,w6,w127,w5,w341,w58],[w342,w4,w6,w127,w5,w58],[w6,w9,w5,w69,w58,w185],[w125,w6,w9,w5,w18,w58],[w343,w304,w6,w9,w5,w58],[w120,w4,w6,w5,w18,w58],[w4,w30,w29,w18,w58],[w4,w62,w30,w5,w18,w58],[w4,w6,w344,w18,w58],[w4,w6,w5,w345,w18,w58],[w346,w283,w4,w6,w18,w58],[w4,w6,w5,w128,w347,w58],[w346,w4,w6,w5,w347,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 40 [17592545083108144691,17462694026552144983,10538235316121082105,625615446025]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w4,w6,w5,w128,w18,w133],[w346,w4,w6,w62,w5,w18],[w13,w5,w29,w56,w58],[w13,w4,w5,w128,w18,w58],[w2,w6,w29,w56,w58],[w6,w5,w29,w56,w58,w129],[w4,w6,w5,w128,w56,w58],[w15,w21,w4,w6,w29,w58],[w4,w6,w5,w128,w18,w129],[w4,w348,w6,w29,w18,w58],[w4,w6,w5,w349,w18,w58],[w257,w6,w5,w29,w18,w58],[w32,w6,w62,w5,w18,w58],[w103,w3,w32,w6,w18,w58],[w4,w73,w62,w5,w18,w58],[w103,w3,w4,w73,w18,w58],[w4,w6,w5,w347,w58,w350],[w4,w6,w5,w130,w347,w58],[w103,w283,w4,w6,w351,w58],[w283,w285,w4,w6,w18,w58],[w32,w6,w5,w130,w18,w58],[w103,w283,w32,w6,w18,w58],[w4,w73,w5,w130,w18,w58],[w103,w283,w4,w73,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 47 [4261565893637558795,17680923178830225211,3299042621772121357,1539985534343826114,2355576874086559919,14726674]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w4,w6,w5,w352,w58,w350],[w4,w6,w5,w130,w352,w58],[w103,w283,w4,w6,w353,w58],[w13,w4,w5,w130,w18,w58],[w4,w6,w5,w130,w56,w58],[w4,w6,w130,w18,w185],[w283,w13,w5,w56,w58],[w103,w283,w13,w4,w18,w58],[w4,w6,w5,w354,w58],[w283,w6,w5,w56,w58,w129],[w355,w4,w6,w5,w58],[w103,w283,w21,w4,w6,w58],[w4,w6,w5,w131,w18,w58],[w356,w4,w6,w5,w18,w58],[w283,w357,w4,w6,w18,w58],[w4,w6,w5,w358,w58],[w4,w6,w62,w68,w347,w58],[w4,w6,w68,w347,w58],[w134,w4,w6,w62,w347,w58],[w134,w3,w4,w6,w351,w58],[w4,w6,w351,w68,w58],[w4,w6,w351,w5,w284,w58],[w285,w4,w6,w351,w5,w58],[w4,w6,w135,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 64 [16327377284828302091,18008648745378253731,16999914255559864935,15873864404615557151,876395106373983266,1018177777973586700,117914588819103]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w4,w6,w135,w5,w18,w133],[w4,w6,w135,w5,w18],[w150,w13,w5,w56,w58],[w4,w6,w359,w5,w58],[w150,w6,w5,w56,w58,w129],[w360,w4,w6,w5,w58],[w4,w6,w132,w5,w18,w58],[w361,w4,w6,w5,w18,w58],[w4,w6,w68,w18,w58,w133],[w106,w4,w5,w18,w58,w133],[w3,w13,w5,w56,w58,w133],[w4,w6,w362,w5,w58,w133],[w363,w4,w6,w5,w58,w133],[w111,w4,w6,w5,w56,w133],[w4,w114,w62,w5,w18,w58],[w4,w114,w62,w5,w18],[w4,w6,w62,w135,w5,w18],[w364,w134,w4,w6,w62,w18],[w4,w6,w5,w365,w58],[w106,w4,w62,w5,w18,w58],[w3,w13,w62,w5,w56,w58],[w134,w3,w13,w4,w18,w58],[w4,w6,w362,w62,w5,w58],[w363,w4,w6,w62,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 60 [12335282051051335913,17952672723863515819,11046005571663576948,10387411783323279275,16097549180182355753,17462503105906391984,2431169227151845767,49884]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w134,w3,w21,w4,w6,w58],[w4,w6,w68,w18,w347,w58],[w13,w1,w62,w5,w18,w58],[w13,w62,w5,w56,w58],[w294,w13,w62,w5,w18,w58],[w13,w4,w62,w68,w18,w58],[w13,w4,w68,w18,w58],[w134,w13,w4,w62,w18,w58],[w6,w62,w5,w56,w58,w129],[w4,w6,w68,w18,w58,w129],[w297,w6,w62,w5,w56,w58],[w134,w297,w4,w6,w18,w58],[w4,w6,w5,w136,w18,w58],[w6,w62,w5,w34,w56,w58],[w366,w4,w6,w5,w18,w58],[w70,w4,w6,w62,w5,w18],[w2,w6,w62,w5,w56,w58],[w294,w6,w62,w5,w56,w58],[w4,w6,w62,w5,w56,w202],[w111,w4,w6,w62,w5,w56],[w4,w6,w62,w68,w56,w58],[w4,w6,w68,w56,w58],[w134,w4,w6,w62,w56,w58],[w21,w4,w6,w62,w5,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 92 [16086571101478510348,10643055399726427824,16080717301521969081,18027643406169792176,12103458212975420055,17451725081673841535,12744925227858464785,10596700619996787373,16090115219643371282,1348826649032979136,16327798933145501919,1005640681403186096,17472856007739646556,73639]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w21,w4,w6,w68,w58],[w4,w6,w62,w132,w5,w18],[w294,w134,w4,w6,w62,w18],[w4,w6,w367,w68,w18,w58],[w134,w4,w6,w367,w18,w58],[w309,w6,w62,w5,w18,w58],[w4,w6,w5,w368,w18,w58],[w15,w4,w6,w68,w18,w58],[w4,w6,w68,w18,w58,w202],[w4,w6,w62,w68,w18,w202],[w134,w4,w6,w62,w18,w202],[w137,w4,w6,w62,w5,w18],[w134,w4,w6,w68,w18,w58],[w369,w4,w6,w62,w68,w58],[w103,w4,w6,w68,w18,w58],[w4,w6,w68,w18,w56,w58],[w188,w4,w6,w68,w18,w58],[w4,w6,w68,w18,w370,w58],[w4,w6,w371,w68,w58],[w369,w4,w6,w68,w58],[w3,w106,w5,w56,w58],[w3,w13,w5,w18,w58,w265],[w13,w4,w5,w284,w18,w58],[w285,w13,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 47 [1006096621897966267,12803481908239010700,16114076484324487446,1021121807678057152,2453260176922163979,15273346751528669832]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w70,w3,w6,w5,w56,w58],[w3,w6,w5,w56,w58,w59],[w2,w285,w4,w6,w18,w58],[w3,w6,w362,w5,w58,w129],[w3,w6,w280,w5,w56,w58],[w3,w4,w74,w6,w5,w58],[w3,w151,w4,w6,w5,w58],[w21,w4,w6,w5,w284,w58],[w285,w21,w4,w6,w5,w58],[w3,w245,w6,w5,w18,w58],[w285,w4,w6,w89,w18,w58],[w4,w6,w5,w372,w18,w58],[w373,w4,w6,w5,w18,w58],[w4,w6,w374,w5,w18,w58],[w15,w4,w6,w375,w18,w58],[w282,w3,w4,w6,w18,w58],[w3,w376,w6,w5,w18,w58],[w4,w30,w138,w18,w58],[w4,w6,w138,w18,w58,w265],[w377,w4,w6,w138,w18,w58],[w4,w6,w138,w18,w58,w59],[w4,w6,w138,w77,w18,w58],[w2,w6,w138,w56,w58],[w4,w6,w5,w142,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 66 [18066273315123597599,13234772542566227831,11940374100443558679,2516120391561076959,2919102270345841408,12405313298979651368,528616]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_18 : List (List Nat) := [[w21,w4,w6,w139,w138,w58],[w103,w21,w4,w6,w138,w58],[w4,w6,w139,w378,w138,w58],[w262,w6,w138,w18,w58],[w75,w4,w138,w18,w58],[w103,w4,w6,w378,w138,w58],[w6,w5,w138,w140,w58],[w379,w4,w6,w5,w142,w58],[w143,w379,w4,w6,w5,w58],[w149,w6,w138,w56,w58],[w4,w6,w141,w138,w58],[w4,w6,w142,w138,w56,w58],[w143,w4,w6,w138,w56,w58],[w144,w4,w6,w138,w58],[w21,w4,w6,w142,w138,w58],[w143,w21,w4,w6,w138,w58],[w4,w114,w138,w18,w58],[w6,w138,w140,w58],[w4,w6,w378,w142,w138,w58],[w143,w4,w6,w378,w138,w58],[w379,w4,w6,w142,w138,w58],[w143,w379,w4,w6,w138,w58],[w143,w4,w6,w142,w18,w58],[w4,w6,w142,w18,w58,w380]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_18 : LevelN true s16_T 5 s16_d_5_18 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 106 [802236716803689969,13897895711271124766,1953304910362410797,2371181385120816907,7719987939297136258,7717880150599530536,2895639596867051400,17730094129247751666,15050780425428483714,2198288446285094433,4399439489054285371,795796889474645634,1292759221]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_19 : List (List Nat) := [[w143,w381,w4,w6,w18,w58],[w143,w381,w4,w6,w18],[w4,w382,w114,w5,w18,w58],[w4,w383,w6,w5,w18,w58],[w4,w382,w30,w5,w18,w58],[w4,w382,w6,w5,w18,w265],[w4,w384,w6,w5,w18,w58],[w4,w382,w6,w5,w18,w59],[w2,w382,w6,w5,w56,w58],[w385,w4,w382,w6,w5,w58],[w4,w6,w5,w386,w387,w58],[w13,w149,w30,w5,w18,w58],[w13,w4,w286,w5,w18,w58],[w388,w13,w4,w5,w18,w58],[w13,w4,w30,w18,w58,w185],[w13,w4,w89,w18,w58,w265],[w389,w13,w4,w5,w18,w58],[w13,w4,w289,w5,w18,w58],[w1,w4,w146,w6,w18,w58],[w75,w13,w1,w4,w18,w58],[w390,w13,w6,w5,w56,w58],[w13,w4,w89,w18,w58,w59],[w111,w13,w4,w5,w18,w59],[w391,w13,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_19 : LevelN true s16_T 5 s16_d_5_19 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 36 [12817257033790443743,12781861548703490224,400864738430727606,185280435259940735]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_20 : List (List Nat) := [[w13,w4,w392,w5,w18,w58],[w13,w6,w5,w77,w56,w58],[w13,w4,w5,w147,w18,w58],[w111,w13,w4,w5,w77,w18],[w2,w13,w6,w5,w172,w58],[w2,w13,w89,w56,w58],[w2,w111,w13,w5,w56,w58],[w2,w13,w6,w56,w58,w185],[w2,w13,w114,w5,w18,w58],[w2,w4,w146,w6,w18,w58],[w2,w75,w13,w4,w18,w58],[w2,w166,w4,w6,w18,w58],[w2,w13,w4,w168,w18,w58],[w149,w6,w115,w5,w56,w58],[w13,w6,w5,w393,w56,w58],[w13,w394,w149,w6,w5,w58],[w111,w13,w149,w5,w56,w58],[w13,w4,w5,w57,w58],[w13,w4,w5,w154,w56,w58],[w111,w152,w4,w5,w56,w58],[w150,w111,w13,w5,w56,w58],[w111,w13,w4,w74,w5,w58],[w13,w4,w74,w5,w58],[w4,w146,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_20 : LevelN true s16_T 5 s16_d_5_20 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 102 [17938955929777598475,12892435821654659733,16943152021518757566,4247600373511223787,13535203913773548719,11037707918188714973,2382881056374519215,2427931346626326302,12902729331332819389,12804773581031435002,17334261966733160890,584592748424026]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_21 : List (List Nat) := [[w13,w262,w6,w5,w56,w58],[w75,w13,w4,w5,w56,w58],[w13,w4,w6,w5,w78,w58],[w13,w121,w4,w5,w58],[w103,w13,w21,w4,w89,w58],[w13,w21,w4,w5,w154,w58],[w111,w21,w152,w4,w5,w58],[w111,w13,w151,w4,w5,w58],[w13,w151,w4,w5,w58],[w21,w4,w6,w5,w395,w58],[w163,w13,w21,w6,w5,w58],[w13,w21,w4,w5,w164,w58],[w21,w4,w146,w6,w5,w58],[w13,w4,w303,w6,w5,w58],[w13,w21,w262,w6,w5,w58],[w75,w13,w21,w4,w5,w58],[w166,w21,w4,w6,w5,w58],[w13,w21,w4,w168,w5,w58],[w13,w149,w114,w5,w18,w58],[w148,w13,w4,w5,w18,w58],[w13,w123,w4,w5,w18,w58],[w103,w13,w32,w4,w18,w58],[w4,w146,w89,w18,w58],[w13,w4,w154,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_21 : LevelN true s16_T 5 s16_d_5_21 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 53 [4261723704248575279,1012730339835229106,12950861279961739705,5412806348643600243,15928652105146823041,10317224831032975759,2]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_22 : List (List Nat) := [[w103,w13,w4,w314,w89,w58],[w103,w13,w4,w154,w18,w58],[w103,w161,w13,w4,w18,w58],[w13,w5,w89,w140,w58],[w13,w4,w5,w314,w154,w58],[w315,w13,w4,w5,w154,w58],[w13,w5,w154,w228,w18,w58],[w153,w13,w5,w154,w18,w58],[w153,w13,w5,w18,w58],[w111,w152,w4,w5,w157,w58],[w152,w4,w5,w157,w58],[w111,w152,w4,w159,w5,w58],[w111,w396,w4,w5,w18,w58],[w111,w13,w397,w5,w18,w58],[w13,w4,w5,w158,w157,w58],[w13,w4,w159,w5,w158,w58],[w111,w13,w156,w5,w18,w58],[w13,w156,w5,w18,w58],[w13,w4,w139,w158,w18,w58],[w111,w160,w4,w5,w18,w58],[w161,w13,w4,w398,w18,w58],[w161,w13,w4,w5,w157,w58],[w161,w13,w4,w159,w5,w58],[w111,w13,w155,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_22 : LevelN true s16_T 5 s16_d_5_22 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 69 [1025458366703853791,16960008580540642226,2428083408064366834,4581162656031699378,13452730989352528279,10353227955119721969,11245252703297702645,18221810168431284009,1007322747734384562,138124438368104366]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_23 : List (List Nat) := [[w111,w4,w5,w395,w18,w58],[w163,w111,w13,w5,w18,w58],[w111,w13,w262,w5,w18,w58],[w4,w6,w395,w18,w58,w185],[w163,w13,w6,w5,w399,w58],[w163,w13,w6,w18,w58,w185],[w13,w4,w164,w18,w58,w185],[w4,w146,w6,w139,w18,w58],[w282,w13,w4,w6,w18,w58],[w329,w4,w146,w6,w18,w58],[w4,w146,w6,w5,w341,w58],[w342,w4,w146,w6,w5,w58],[w381,w4,w146,w6,w18,w58],[w75,w13,w262,w5,w18,w58],[w13,w262,w6,w5,w341,w58],[w342,w13,w262,w6,w5,w58],[w262,w6,w113,w5,w18,w58],[w13,w262,w6,w5,w165,w58],[w13,w400,w262,w6,w5,w58],[w75,w13,w401,w5,w18,w58],[w75,w13,w4,w5,w341,w58],[w342,w75,w13,w4,w5,w58],[w402,w166,w4,w6,w5,w58],[w329,w166,w4,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_23 : LevelN true s16_T 5 s16_d_5_23 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 34 [1006149888082281458,1303092735770116094,8715724154043304786,268631972464247442,4]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_24 : List (List Nat) := [[w13,w4,w223,w168,w5,w58],[w13,w4,w403,w5,w18,w58],[w219,w4,w6,w5,w18,w58],[w2,w75,w4,w6,w18,w58],[w21,w4,w175,w30,w5,w58],[w111,w21,w4,w30,w5,w58],[w21,w4,w6,w30,w58,w185],[w404,w4,w6,w5,w18,w58],[w4,w6,w30,w393,w18,w58],[w4,w6,w30,w224,w18,w58],[w4,w30,w92,w18,w58],[w4,w30,w158,w18,w58],[w123,w4,w30,w5,w18,w58],[w201,w32,w30,w5,w18,w58],[w4,w30,w5,w130,w18,w58],[w21,w4,w286,w30,w5,w58],[w388,w21,w4,w30,w5,w58],[w21,w4,w30,w58,w185],[w404,w4,w30,w5,w18,w58],[w4,w30,w393,w18,w58],[w405,w4,w30,w5,w18,w58],[w4,w30,w224,w18,w58],[w4,w286,w30,w92,w18,w58],[w406,w4,w224,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_24 : LevelN true s16_T 5 s16_d_5_24 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 65 [6850761507693823217,2172231175304779451,7072094933655888486,7714123464097788194,2174871843073790226,37383976067302]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_25 : List (List Nat) := [[w4,w6,w154,w89,w18,w265],[w4,w6,w407,w89,w18,w58],[w408,w409,w4,w6,w18,w58],[w410,w409,w4,w6,w18,w58],[w411,w409,w4,w6,w18,w58],[w409,w4,w175,w6,w18,w58],[w111,w409,w4,w6,w18,w58],[w4,w6,w288,w34,w18,w58],[w174,w1,w4,w6,w18,w58],[w1,w4,w178,w6,w18,w58],[w4,w6,w172,w89,w58],[w4,w175,w6,w5,w172,w58],[w111,w4,w6,w5,w172,w58],[w4,w6,w172,w58,w185],[w21,w4,w6,w288,w5,w58],[w151,w1,w4,w6,w5,w58],[w21,w4,w289,w6,w5,w58],[w75,w21,w1,w4,w6,w58],[w412,w4,w6,w5,w18,w58],[w148,w1,w4,w6,w18,w58],[w4,w6,w277,w89,w18,w58],[w188,w1,w4,w6,w18,w58],[w1,w200,w4,w6,w18,w58],[w4,w289,w6,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_25 : LevelN true s16_T 5 s16_d_5_25 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 64 [11166307605166488335,1255215153300019952,12615166174166550200,9707148971843065530,17850772603771455595,2691058096548035509,1478441139]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_26 : List (List Nat) := [[w1,w4,w6,w314,w154,w58],[w4,w289,w159,w6,w5,w58],[w413,w4,w289,w6,w5,w58],[w1,w4,w159,w6,w158,w58],[w111,w4,w6,w173,w5,w58],[w2,w6,w73,w34,w56,w58],[w2,w33,w4,w73,w18,w58],[w2,w76,w6,w34,w56,w58],[w2,w33,w4,w76,w18,w58],[w2,w6,w34,w56,w58,w59],[w2,w6,w77,w34,w56,w58],[w70,w2,w4,w6,w77,w18],[w2,w6,w172,w34,w58],[w2,w33,w6,w56,w58],[w2,w175,w6,w34,w56,w58],[w2,w6,w34,w56,w58,w202],[w414,w2,w6,w34,w56,w58],[w2,w111,w6,w34,w56,w58],[w70,w2,w6,w56,w58],[w4,w6,w71,w34,w18,w58],[w2,w174,w4,w6,w18,w58],[w70,w2,w4,w175,w6,w18],[w2,w4,w6,w176,w18,w58],[w2,w4,w178,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_26 : LevelN true s16_T 5 s16_d_5_26 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 87 [7735894756344003343,6875794824884304815,14526634991074800012,2085412707857695114,17373981441570764830,14610496185853120453,10663591024662542474,10343301866634316488,13972607754236223258,9848409199734664332,14482643313793888479,45362837823]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_27 : List (List Nat) := [[w2,w4,w6,w179,w18,w58],[w6,w196,w5,w34,w56,w58],[w6,w114,w5,w34,w56,w58],[w114,w5,w34,w56,w58],[w116,w5,w34,w56,w58],[w294,w33,w6,w5,w56,w58],[w415,w4,w6,w5,w56,w58],[w4,w6,w416,w5,w56,w58],[w174,w4,w6,w5,w56,w58],[w4,w175,w6,w5,w180,w56],[w70,w4,w175,w6,w5,w56],[w4,w6,w5,w417,w56,w58],[w4,w6,w5,w176,w56,w58],[w4,w6,w5,w34,w177,w58],[w414,w4,w6,w5,w180,w56],[w4,w178,w6,w5,w56,w58],[w4,w74,w6,w5,w34,w58],[w4,w6,w5,w418,w56,w58],[w4,w6,w179,w5,w56,w58],[w419,w6,w5,w34,w56,w58],[w420,w6,w5,w180,w56,w58],[w415,w6,w5,w34,w56,w58],[w6,w416,w5,w34,w56,w58],[w70,w33,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_27 : LevelN true s16_T 5 s16_d_5_27 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 78 [13218798940319038351,8588287110503147962,1106513179841639067,13812840984595118781,8256223710050568959,6883741003710322161,13328542046567960351,1298991193174424847,3837]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_28 : List (List Nat) := [[w6,w34,w92,w56,w58],[w174,w6,w5,w34,w56,w58],[w174,w6,w5,w56,w58],[w175,w6,w5,w180,w34,w56],[w70,w175,w6,w5,w34,w56],[w6,w5,w417,w34,w56,w58],[w6,w5,w417,w56,w58],[w6,w5,w176,w34,w56,w58],[w6,w5,w34,w177,w58],[w414,w6,w5,w180,w34,w56],[w178,w6,w5,w34,w56,w58],[w111,w74,w6,w5,w34,w58],[w74,w6,w5,w34,w58],[w6,w5,w34,w418,w56,w58],[w6,w179,w5,w34,w56,w58],[w174,w21,w4,w6,w5,w58],[w21,w4,w6,w5,w417,w58],[w421,w4,w6,w5,w34,w58],[w21,w4,w6,w5,w176,w58],[w414,w21,w4,w6,w5,w180],[w151,w4,w6,w5,w34,w58],[w21,w4,w178,w6,w5,w58],[w21,w4,w6,w5,w418,w58],[w4,w422,w114,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_28 : LevelN true s16_T 5 s16_d_5_28 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 73 [13992614645152295202,13392283613785563087,10662316657115001779,8581320713665343711,4583535891531280751,12648847121909017338,13578598922547472638,16572327921793306108,18238328903135262875,8487323]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_29 : List (List Nat) := [[w32,w6,w5,w180,w18,w58],[w423,w4,w6,w5,w18,w58],[w424,w4,w6,w5,w18,w58],[w33,w323,w4,w5,w18,w58],[w4,w6,w5,w425,w18,w58],[w4,w178,w6,w5,w18,w58],[w70,w419,w4,w6,w5,w18],[w4,w420,w5,w418,w18,w58],[w4,w420,w179,w5,w18,w58],[w70,w4,w6,w416,w5,w18],[w33,w4,w6,w68,w18,w58],[w4,w6,w426,w5,w18,w58],[w70,w4,w6,w92,w18],[w90,w174,w4,w6,w18,w58],[w4,w6,w5,w180,w427,w18],[w100,w6,w5,w34,w157,w58],[w100,w159,w6,w5,w34,w58],[w4,w178,w6,w5,w157,w58],[w4,w178,w159,w6,w5,w58],[w111,w6,w155,w5,w34,w58],[w4,w428,w6,w5,w18,w58],[w429,w4,w6,w5,w180,w18],[w188,w4,w6,w224,w18,w58],[w2,w6,w5,w56,w430]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_29 : LevelN true s16_T 5 s16_d_5_29 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 36 [12732206801384157471,17927457581565849424,12870046219591468282,10680958855609]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_30 : List (List Nat) := [[w4,w73,w5,w431,w18,w58],[w4,w6,w5,w431,w18,w59],[w2,w6,w5,w431,w56,w58],[w103,w2,w4,w6,w431,w18],[w4,w73,w5,w431,w18],[w2,w6,w5,w431,w56],[w4,w432,w73,w5,w18,w58],[w4,w432,w5,w18,w58],[w4,w6,w5,w433,w18,w58],[w4,w6,w5,w182,w18,w58],[w434,w6,w5,w77,w56,w58],[w2,w6,w5,w435,w58],[w436,w2,w4,w6,w18,w58],[w4,w175,w73,w5,w41,w58],[w111,w4,w73,w5,w41,w58],[w4,w6,w184,w5,w41,w58],[w437,w4,w6,w5,w41,w58],[w4,w6,w73,w41,w58,w185],[w4,w175,w73,w5,w43,w58],[w111,w4,w73,w5,w43,w58],[w4,w6,w73,w43,w58,w185],[w103,w4,w6,w73,w43,w58],[w4,w438,w6,w5,w18,w58],[w4,w6,w73,w393,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_30 : LevelN true s16_T 5 s16_d_5_30 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 59 [10533520780156924434,17470297686416500527,13785712795269410674,868105189613250992,13477878457839717410,10338306975325058545,18365]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_31 : List (List Nat) := [[w6,w73,w5,w56,w58,w59],[w4,w73,w89,w18,w58,w59],[w111,w4,w73,w5,w18,w59],[w4,w6,w184,w5,w18,w59],[w4,w6,w73,w18,w59,w185],[w4,w6,w186,w5,w18,w58],[w292,w6,w73,w5,w56,w58],[w111,w4,w73,w5,w77,w18],[w4,w6,w73,w224,w18,w58],[w409,w4,w6,w73,w18,w58],[w4,w6,w73,w5,w172,w58],[w2,w6,w73,w5,w172,w58],[w2,w6,w73,w89,w56,w58],[w2,w73,w89,w56,w58],[w2,w175,w73,w5,w56,w58],[w2,w111,w73,w5,w56,w58],[w2,w6,w73,w439,w56,w58],[w2,w6,w184,w5,w56,w58],[w2,w437,w6,w5,w56,w58],[w2,w6,w73,w56,w58,w185],[w440,w4,w6,w73,w18,w58],[w187,w2,w4,w6,w73,w18],[w103,w2,w4,w6,w184,w18],[w2,w75,w4,w73,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_31 : LevelN true s16_T 5 s16_d_5_31 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 82 [8006269604628853359,17491730240785780546,1202655242625991995,5472308729482846594,2441270335229537218,17480660115338157948,17421607565969533416,6850701792298262384,17911130117164962183,13213421797439291300,159557812712951]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_32 : List (List Nat) := [[w2,w188,w4,w6,w18,w58],[w2,w4,w168,w73,w18,w58],[w2,w4,w6,w441,w18,w58],[w6,w73,w5,w56,w58,w129],[w294,w6,w73,w5,w56,w58],[w4,w175,w73,w5,w56,w58],[w111,w4,w73,w5,w56,w58],[w4,w6,w184,w5,w56,w58],[w437,w4,w6,w5,w56,w58],[w4,w6,w73,w56,w58,w185],[w21,w4,w175,w73,w5,w58],[w111,w21,w4,w73,w5,w58],[w21,w4,w6,w73,w58,w185],[w103,w21,w4,w6,w73,w58],[w442,w4,w6,w5,w18,w58],[w4,w6,w189,w5,w18,w58],[w4,w73,w5,w154,w18,w58],[w4,w348,w73,w5,w18,w58],[w4,w73,w5,w296,w18,w58],[w443,w4,w73,w5,w18,w58],[w4,w73,w92,w18,w58],[w4,w175,w73,w18,w58,w185],[w103,w4,w175,w73,w18,w58],[w111,w4,w73,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_32 : LevelN true s16_T 5 s16_d_5_32 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 40 [13816124493904988751,9328627791360389782,8786837277372410715,802297190791509115,9618780045067]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_33 : List (List Nat) := [[w103,w111,w4,w73,w18,w58],[w4,w6,w73,w325,w18,w58],[w103,w4,w6,w184,w73,w18],[w103,w4,w6,w184,w18],[w444,w103,w4,w6,w73,w18],[w4,w6,w445,w5,w18,w58],[w4,w213,w73,w18,w58,w185],[w75,w4,w73,w18,w58,w185],[w4,w6,w445,w18,w58,w185],[w188,w4,w6,w18,w58,w185],[w4,w6,w73,w341,w58,w185],[w342,w4,w6,w73,w58,w185],[w32,w6,w5,w77,w18,w58],[w4,w76,w5,w130,w18,w58],[w4,w6,w5,w130,w41,w58],[w2,w6,w5,w130,w56,w58],[w283,w76,w5,w56,w58],[w103,w283,w4,w76,w18,w58],[w103,w283,w4,w6,w43,w58],[w283,w6,w5,w56,w58,w59],[w2,w6,w5,w354,w58],[w283,w440,w4,w6,w18,w58],[w357,w2,w4,w6,w18,w58],[w390,w76,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_33 : LevelN true s16_T 5 s16_d_5_33 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 57 [2448405094067206079,820484309426239023,2968468029084738015,3611316725227440417,4570429953919081410,14826431756304957341,185702964963164717]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_34 : List (List Nat) := [[w446,w4,w6,w5,w18,w59],[w4,w76,w89,w18,w58,w59],[w111,w4,w76,w5,w18,w59],[w391,w4,w76,w5,w18,w58],[w4,w76,w392,w5,w18,w58],[w76,w6,w5,w77,w56,w58],[w4,w76,w5,w147,w18,w58],[w111,w4,w76,w5,w77,w18],[w4,w76,w6,w77,w18,w185],[w409,w4,w76,w6,w18,w58],[w4,w76,w6,w5,w172,w58],[w2,w76,w6,w5,w172,w58],[w2,w446,w6,w5,w56,w58],[w2,w76,w89,w56,w58],[w2,w111,w76,w5,w56,w58],[w2,w76,w6,w56,w58,w185],[w2,w193,w4,w6,w18,w58],[w2,w75,w4,w76,w18,w58],[w2,w4,w447,w6,w18,w58],[w2,w4,w76,w168,w18,w58],[w4,w6,w194,w5,w41,w58],[w4,w6,w89,w41,w58,w59],[w111,w4,w6,w5,w41,w59],[w391,w4,w6,w5,w41,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_34 : LevelN true s16_T 5 s16_d_5_34 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 62 [17338649786911063819,717492094234116073,2963800759283349951,13600074564837118497,11230801137634189586,16859716867715965087,16127986182657285618,15473202560061274913,62241723]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_35 : List (List Nat) := [[w4,w6,w392,w5,w41,w58],[w4,w392,w5,w41,w58],[w4,w6,w5,w448,w58],[w4,w6,w5,w147,w41,w58],[w4,w6,w5,w77,w41,w202],[w111,w4,w6,w5,w77,w41],[w4,w6,w77,w224,w41,w58],[w4,w6,w77,w41,w58,w185],[w2,w4,w6,w449,w58],[w82,w2,w4,w6,w41,w58],[w4,w6,w71,w5,w41,w58],[w4,w6,w5,w81,w41,w58],[w450,w4,w6,w5,w41,w58],[w219,w4,w6,w5,w41,w58],[w2,w75,w4,w6,w41,w58],[w2,w4,w6,w451,w58],[w4,w6,w194,w5,w43,w58],[w4,w6,w5,w43,w147,w58],[w4,w6,w5,w43,w77,w202],[w2,w440,w4,w6,w43,w58],[w4,w6,w71,w5,w43,w58],[w4,w6,w5,w43,w81,w58],[w450,w4,w6,w5,w43,w58],[w2,w4,w6,w5,w452,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_35 : LevelN true s16_T 5 s16_d_5_35 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 56 [13482382327473224567,13511404382491185516,13092979085364238376,795847617840199092,13092979085209144248,71092]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_36 : List (List Nat) := [[w219,w4,w6,w5,w43,w58],[w2,w4,w6,w5,w183,w58],[w2,w75,w4,w6,w43,w58],[w2,w453,w4,w6,w43,w58],[w2,w4,w6,w168,w43,w58],[w4,w6,w194,w5,w18,w59],[w4,w6,w194,w5,w77,w18],[w2,w6,w194,w5,w56,w58],[w2,w6,w393,w56,w58],[w2,w148,w4,w6,w18,w58],[w4,w6,w5,w454,w18],[w390,w6,w5,w56,w59],[w2,w6,w5,w455,w58],[w2,w456,w4,w6,w18,w58],[w2,w199,w4,w6,w18,w58],[w4,w6,w194,w393,w18,w58],[w4,w6,w194,w5,w457,w58],[w4,w6,w194,w5,w458,w58],[w4,w6,w194,w5,w56,w58],[w21,w4,w6,w194,w5,w58],[w4,w6,w194,w18,w58,w185],[w103,w4,w6,w194,w18,w58],[w4,w6,w5,w455,w58],[w459,w4,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_36 : LevelN true s16_T 5 s16_d_5_36 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 89 [1708858445334006619,3224454998560281035,2796101129011269138,13763204548416793617,11180670994169276828,1340296431674335899,9286365406498138513,10568096780988632257,13943390514189192011,2066003132]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_37 : List (List Nat) := [[w199,w4,w6,w18,w58],[w2,w6,w89,w56,w58,w59],[w2,w111,w6,w5,w56,w59],[w2,w391,w6,w5,w56,w58],[w2,w6,w56,w59,w185],[w2,w75,w4,w6,w18,w59],[w149,w6,w5,w56,w59],[w4,w6,w89,w56,w58,w59],[w111,w4,w6,w5,w56,w59],[w391,w4,w6,w5,w56,w58],[w4,w6,w196,w5,w18,w59],[w111,w4,w6,w89,w18,w59],[w315,w4,w6,w89,w58,w59],[w111,w4,w6,w5,w157,w59],[w111,w4,w460,w6,w5,w18],[w4,w6,w392,w5,w77,w18],[w2,w6,w392,w5,w56,w58],[w4,w392,w5,w77,w18],[w2,w392,w5,w56,w58],[w2,w461,w5,w56,w58],[w2,w6,w295,w56,w58],[w4,w6,w5,w77,w454,w18],[w2,w6,w5,w462,w58],[w4,w6,w392,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_37 : LevelN true s16_T 5 s16_d_5_37 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 131 [14421492625452989292,3593609920138612634,16333478605699030002,14127218894533765616,3022688380229197298,3006630461013401535,17993271591650230495,3440612805034520332,14049305595649010098,11223808933191332505,11212601573652994492,11065899613443435554,52276415771031986,18069050532505915689,39825]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_38 : List (List Nat) := [[w4,w392,w5,w56,w58],[w4,w6,w5,w462,w58],[w409,w4,w6,w77,w18,w58],[w4,w6,w5,w172,w77,w58],[w2,w6,w5,w172,w77,w58],[w2,w6,w77,w89,w56,w58],[w2,w6,w5,w147,w56,w58],[w2,w6,w5,w77,w56,w202],[w2,w111,w6,w5,w77,w56],[w2,w6,w77,w224,w56,w58],[w2,w6,w224,w56,w58],[w2,w6,w77,w56,w58,w185],[w2,w6,w77,w56,w185],[w197,w2,w4,w6,w18,w58],[w2,w4,w6,w77,w314,w58],[w2,w4,w6,w463,w18,w58],[w2,w4,w6,w77,w18,w321],[w2,w4,w6,w464,w77,w58],[w2,w6,w77,w26,w18,w58],[w2,w4,w77,w27,w18,w58],[w2,w4,w6,w77,w18,w465],[w2,w4,w6,w77,w341,w58],[w2,w75,w4,w6,w77,w18],[w2,w199,w4,w6,w77,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_38 : LevelN true s16_T 5 s16_d_5_38 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 99 [13022483515765913490,2414324751785499428,3593752784501469714,716794899007135530,3184571717698838418,3048693597072845298,2087078439840941752,7722813599399451634,296659288916614925,7713843855722929954,2157623441711292173,17518422201456516900]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_39 : List (List Nat) := [[w4,w6,w5,w147,w56,w58],[w4,w6,w5,w77,w56,w202],[w111,w4,w6,w5,w77,w56],[w4,w6,w77,w224,w56,w58],[w4,w6,w77,w56,w58,w185],[w21,w4,w6,w5,w147,w58],[w21,w4,w6,w5,w77,w202],[w4,w6,w196,w5,w77,w18],[w4,w6,w114,w5,w77,w18],[w4,w114,w5,w77,w18],[w4,w6,w5,w77,w466,w18],[w309,w6,w5,w77,w18,w58],[w4,w6,w5,w467,w18,w58],[w4,w6,w224,w147,w18,w58],[w103,w4,w6,w147,w18,w58],[w4,w6,w147,w18,w58,w185],[w4,w6,w77,w224,w18,w202],[w468,w4,w6,w5,w77,w18],[w4,w6,w158,w77,w18],[w250,w4,w6,w77,w224,w58],[w75,w4,w6,w5,w77,w18],[w199,w4,w6,w5,w77,w18],[w2,w410,w4,w6,w18,w58],[w2,w469,w4,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_39 : LevelN true s16_T 5 s16_d_5_39 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 28 [17578466197046397279,10755123040426778408,12748034820709482537,96]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_40 : List (List Nat) := [[w10,w4,w6,w71,w18,w58],[w2,w201,w6,w5,w172,w58],[w2,w6,w196,w5,w56,w58],[w2,w6,w89,w56,w58,w129],[w2,w470,w6,w5,w56,w58],[w2,w6,w114,w5,w56,w58],[w2,w114,w5,w56,w58],[w2,w116,w5,w56,w58],[w2,w6,w367,w5,w56,w58],[w2,w201,w6,w89,w56,w58],[w2,w201,w6,w56,w58,w185],[w2,w4,w6,w57,w58],[w82,w2,w4,w6,w56,w58],[w4,w6,w71,w5,w56,w58],[w4,w6,w5,w81,w56,w58],[w450,w4,w6,w5,w56,w58],[w2,w4,w6,w5,w177,w58],[w219,w4,w6,w5,w56,w58],[w2,w4,w74,w6,w5,w58],[w2,w75,w4,w6,w56,w58],[w2,w4,w6,w78,w58],[w2,w6,w172,w89,w58],[w2,w175,w6,w5,w172,w58],[w2,w111,w6,w5,w172,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_40 : LevelN true s16_T 5 s16_d_5_40 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 171 [9674258743772025122,12869531785581146642,11077900445157566905,12403647414454021522,4175541820623657837,1955154949083415711,6048583566443120667,9628557649382614591,1245793283757751170,9804880707037834440,13092397596733257137,2157451939889934566,17507894177500297268,2933002210498285329,2643369298332081934,4391761890412875000,7715065744640254481,15284637835152467982,107]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_41 : List (List Nat) := [[w2,w6,w172,w58,w185],[w2,w6,w89,w56,w58,w202],[w2,w111,w6,w89,w56,w58],[w2,w6,w57,w89,w58],[w2,w6,w57,w58],[w2,w6,w154,w89,w56,w58],[w2,w6,w56,w58,w471],[w82,w2,w6,w89,w56,w58],[w82,w2,w6,w56,w58],[w2,w6,w71,w5,w56,w58],[w6,w71,w5,w56,w58],[w90,w6,w5,w56,w58],[w2,w6,w92,w56,w58],[w2,w175,w6,w56,w58,w185],[w472,w6,w5,w56,w58],[w2,w6,w5,w81,w56,w58],[w6,w5,w81,w56,w58],[w2,w450,w6,w5,w56,w58],[w2,w6,w473,w56,w58],[w2,w6,w5,w177,w58],[w2,w219,w6,w5,w56,w58],[w2,w111,w6,w158,w56,w58],[w2,w6,w158,w56,w58],[w2,w111,w74,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_41 : LevelN true s16_T 5 s16_d_5_41 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 247 [2895369657389687313,3080552167436579345,2782983905455575329,16079767385067907854,7864993449998689617,7738624462167155103,17785807444114552562,14975861094368478493,14030153175095278071,2918582104959905018,2157982862171647160,9286234543775032005,9286330148570591782,11505609588216742438,13947349939473878518,3416943199770702315,2371442153450574577,15479187626979501785,17785297038961967654,3012746990940456477,11180627458310565835,17405508423800070811,14422247807934788637,13167059418780507018,2920216127642013174,4583377631862002029,13531550771555252666,7715099055110145753,3220786364041526449,16076932238516407054,115127137]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_42 : List (List Nat) := [[w2,w74,w6,w5,w58],[w2,w111,w6,w56,w58,w185],[w2,w213,w6,w56,w58,w185],[w2,w75,w6,w56,w58,w185],[w2,w75,w6,w56,w58],[w2,w6,w78,w58,w185],[w2,w6,w78,w58],[w2,w440,w21,w4,w6,w58],[w21,w4,w6,w71,w5,w58],[w21,w4,w6,w5,w81,w58],[w450,w21,w4,w6,w5,w58],[w2,w421,w4,w6,w5,w58],[w219,w21,w4,w6,w5,w58],[w2,w151,w4,w6,w5,w58],[w2,w75,w21,w4,w6,w58],[w2,w453,w21,w4,w6,w58],[w2,w21,w4,w6,w168,w58],[w2,w4,w474,w6,w18,w58],[w2,w4,w247,w6,w18,w58],[w4,w475,w114,w5,w18,w58],[w2,w200,w4,w6,w18,w58],[w2,w476,w4,w6,w18,w58],[w4,w6,w5,w207,w18,w58],[w2,w32,w6,w314,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_42 : LevelN true s16_T 5 s16_d_5_42 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 127 [6891103326824262507,2160807744115571902,17786646479697046854,9439069815667018668,16126147946100882610,14968831641657866849,2070725791257853109,17573726535842187969,6625443872738583228,7052399852441968114,17424185279944337083,16129112085284979741,16499723129858948705,12817608583526729185,14634366982239940884,16934140182532317643,16190743107444585375,206412384898593]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_43 : List (List Nat) := [[w82,w2,w32,w6,w18,w58],[w82,w2,w309,w6,w18,w58],[w4,w6,w81,w89,w18,w58],[w219,w4,w6,w89,w18,w58],[w2,w257,w6,w89,w18,w58],[w82,w2,w111,w4,w6,w18],[w2,w6,w89,w140,w58],[w2,w4,w6,w314,w154,w58],[w82,w315,w2,w4,w6,w58],[w4,w6,w89,w207,w18,w58],[w2,w209,w4,w6,w18,w58],[w4,w6,w5,w477,w18,w58],[w2,w111,w4,w6,w18,w321],[w15,w219,w4,w6,w18,w58],[w478,w15,w4,w6,w18,w58],[w2,w15,w257,w6,w18,w58],[w2,w15,w100,w6,w18,w58],[w4,w6,w71,w210,w18,w58],[w4,w6,w71,w18,w58,w185],[w103,w4,w6,w71,w18,w58],[w103,w90,w4,w6,w18,w58],[w2,w190,w4,w6,w18,w58],[w2,w4,w6,w191,w18,w58],[w4,w6,w81,w96,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_43 : LevelN true s16_T 5 s16_d_5_43 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 67 [2252326926665810143,9489712383034782347,13164779234431351682,16080128950669328054,2157630899868344433,7497913326505757479,356097425612165599,3414567019659354869,14465504449472307105,639497919]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_44 : List (List Nat) := [[w450,w4,w6,w5,w479,w58],[w450,w4,w6,w5,w480,w58],[w219,w4,w6,w5,w157,w58],[w219,w4,w159,w6,w5,w58],[w219,w4,w6,w5,w481,w58],[w219,w4,w482,w6,w5,w58],[w478,w4,w6,w5,w157,w58],[w2,w257,w6,w158,w18,w58],[w2,w257,w398,w6,w18,w58],[w2,w483,w6,w5,w18,w58],[w2,w257,w6,w18,w58,w185],[w103,w2,w257,w6,w18,w58],[w2,w100,w398,w6,w18,w58],[w2,w100,w6,w5,w157,w58],[w2,w100,w159,w6,w5,w58],[w2,w100,w6,w16,w18,w58],[w103,w2,w100,w6,w18,w58],[w2,w4,w6,w158,w157,w58],[w111,w4,w6,w220,w5,w58],[w2,w111,w6,w155,w5,w58],[w214,w4,w6,w5,w18,w58],[w75,w4,w6,w224,w18,w58],[w2,w75,w262,w6,w18,w58],[w2,w262,w6,w341,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_44 : LevelN true s16_T 5 s16_d_5_44 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 66 [11478368454501423947,11753117083975922873,12788834677491438027,17686163275358084598,8205430752900486860,4304203153872631220,795749324544527127,551624880]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_45 : List (List Nat) := [[w2,w75,w401,w6,w18,w58],[w4,w6,w212,w18,w58,w185],[w2,w75,w4,w6,w341,w58],[w342,w2,w75,w4,w6,w58],[w2,w214,w4,w6,w18,w58],[w2,w6,w69,w58,w185],[w484,w2,w4,w6,w18,w58],[w2,w222,w6,w168,w18,w58],[w2,w485,w6,w168,w18,w58],[w2,w4,w223,w6,w168,w58],[w10,w151,w4,w6,w5,w58],[w486,w4,w159,w6,w5,w58],[w149,w116,w5,w56,w58],[w294,w6,w196,w5,w56,w58],[w394,w4,w6,w196,w5,w58],[w236,w6,w196,w5,w56,w58],[w6,w196,w5,w56,w58,w129],[w4,w175,w196,w5,w56,w58],[w111,w4,w196,w5,w56,w58],[w487,w394,w4,w6,w5,w58],[w148,w4,w6,w5,w56,w58],[w245,w149,w6,w5,w56,w58],[w245,w6,w5,w56,w58],[w488,w4,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_45 : LevelN true s16_T 5 s16_d_5_45 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 71 [7052579253949837259,8867067282453569018,8205314854557853730,9403820379111628279,8205309821487330993,12860441682383985914,17835696530948827577,1004844727592623953,5395057590237]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_46 : List (List Nat) := [[w4,w489,w6,w5,w56,w58],[w149,w4,w6,w5,w177,w58],[w149,w4,w74,w6,w5,w58],[w4,w6,w5,w57,w58,w129],[w4,w6,w5,w248,w56,w58],[w490,w6,w5,w56,w58,w129],[w4,w6,w5,w296,w56,w129],[w4,w6,w5,w491,w56,w58],[w297,w6,w5,w56,w58,w129],[w4,w6,w92,w56,w58,w129],[w492,w4,w6,w5,w56,w58],[w4,w74,w6,w5,w58,w129],[w4,w493,w6,w5,w56,w58],[w470,w4,w494,w6,w5,w58],[w4,w116,w114,w5,w56,w58],[w4,w6,w114,w5,w117,w58],[w4,w114,w5,w117,w58],[w4,w175,w114,w5,w56,w58],[w4,w116,w6,w5,w117,w58],[w4,w116,w5,w117,w58],[w201,w116,w5,w56,w58],[w4,w6,w5,w117,w495,w58],[w496,w4,w6,w5,w117,w58],[w294,w6,w367,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_46 : LevelN true s16_T 5 s16_d_5_46 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 82 [12617939332171789751,17514360517137661621,4277137337604707597,11180497879769516283,11075084545996941202,12867038742125944895,17508864164064923129,18130138564866847318,3527180007677949710]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_47 : List (List Nat) := [[w294,w6,w224,w56,w58],[w294,w4,w74,w6,w5,w58],[w4,w175,w367,w5,w56,w58],[w111,w4,w367,w5,w56,w58],[w188,w4,w6,w5,w56,w58],[w4,w249,w6,w224,w56,w58],[w188,w4,w6,w224,w56,w58],[w4,w175,w6,w224,w56,w58],[w4,w6,w224,w56,w58,w202],[w414,w4,w6,w224,w56,w58],[w111,w4,w6,w224,w56,w58],[w4,w6,w198,w224,w58],[w200,w4,w6,w5,w56,w58],[w201,w32,w6,w5,w56,w58],[w201,w4,w6,w5,w57,w58],[w497,w4,w6,w5,w56,w58],[w201,w4,w6,w5,w56,w498],[w201,w4,w6,w5,w296,w56],[w297,w201,w6,w5,w56,w58],[w201,w4,w6,w92,w56,w58],[w201,w236,w6,w5,w56,w58],[w201,w4,w6,w5,w177,w58],[w201,w100,w6,w5,w56,w58],[w201,w4,w74,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_47 : LevelN true s16_T 5 s16_d_5_47 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 106 [2371160757764747490,5442468324580766440,5703864945348673912,17806655662229757434,13871614103237698351,5120023991685186188,16080250569368936066,2157825857175810689,17376777097571174631,17403210692037070649,17442989407771267632,17992540346953713693,2157940063585634333,11258648]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_48 : List (List Nat) := [[w201,w4,w6,w5,w78,w58],[w123,w4,w6,w5,w56,w58],[w227,w6,w5,w89,w56,w58],[w4,w6,w5,w57,w58,w202],[w4,w6,w5,w154,w56,w202],[w4,w74,w6,w5,w89,w58],[w111,w4,w6,w5,w57,w58],[w111,w4,w6,w5,w154,w56],[w82,w111,w4,w6,w5,w56],[w4,w6,w57,w58,w185],[w4,w6,w154,w56,w58,w185],[w4,w6,w89,w78,w58],[w4,w6,w5,w57,w154,w58],[w82,w4,w6,w5,w57,w58],[w4,w6,w5,w57,w140,w58],[w4,w6,w5,w203,w57,w58],[w4,w6,w5,w57,w58,w204],[w205,w4,w6,w5,w57,w58],[w206,w4,w6,w5,w57,w58],[w6,w5,w89,w228,w56,w58],[w6,w5,w154,w228,w56,w58],[w153,w6,w5,w154,w56,w58],[w153,w6,w5,w56,w58],[w4,w6,w154,w92,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_48 : LevelN true s16_T 5 s16_d_5_48 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 134 [7502419129761255186,17447340909233774072,2239001627096715716,9358385419128004379,2157701070554556920,1304666348730834840,9358217372048018209,2427931139132602876,17878717464936905970,16944039191725085106,16078274992806765983,1950734826756239505,14958739139322822159,17415730998453329703,14674167882494107513,9887967412020441803,2455015648294146546,5268633466222731551]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_49 : List (List Nat) := [[w499,w6,w5,w56,w58],[w4,w6,w5,w208,w58],[w4,w6,w5,w230,w58],[w316,w4,w6,w5,w56,w58],[w500,w6,w5,w56,w58],[w501,w6,w5,w56,w58],[w6,w231,w5,w56,w58,w185],[w329,w6,w231,w5,w56,w58],[w6,w5,w502,w56,w58],[w4,w6,w5,w61,w58],[w6,w92,w210,w56,w58],[w90,w6,w92,w56,w58],[w4,w6,w61,w92,w58],[w4,w6,w61,w58],[w227,w175,w5,w56,w58],[w94,w4,w5,w56,w58],[w4,w175,w6,w5,w78,w58],[w227,w236,w6,w5,w56,w58],[w111,w236,w6,w5,w56,w58],[w6,w5,w503,w56,w58],[w4,w6,w96,w56,w58,w202],[w227,w6,w96,w56,w58,w202],[w6,w96,w56,w58,w202],[w111,w227,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_49 : LevelN true s16_T 5 s16_d_5_49 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 225 [16077330699272288146,8871855658162158673,8573923695686627810,2958435196712655819,13987766979230079899,9696776837764425867,1293575095372583215,12827973517624156447,13970646196943396340,1004833764641268159,16078478644190700231,13557755599689481328,7859327680491943634,12843027116298711661,13443771728016649763,1953207374892102881,2160480833769684383,3408982130013631177,2006668032876052959,16140049071809355598,17992741493293510817,11664070276060002096,1979221652249899442,11178255809917345563,8586598212580610295,14747930642933723503,14748261964374003359,12423775485036552415,12428279049789530591,16107909980480905695,3364471306657]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_50 : List (List Nat) := [[w111,w227,w5,w56,w58],[w504,w227,w6,w56,w58,w202],[w227,w6,w5,w64,w56,w202],[w227,w6,w5,w237,w56,w58],[w6,w5,w96,w56,w58],[w6,w96,w56,w58],[w4,w74,w6,w5,w58,w202],[w111,w4,w74,w5,w58,w202],[w111,w94,w4,w5,w56,w58],[w414,w111,w4,w74,w5,w58],[w111,w4,w6,w359,w5,w58],[w150,w257,w6,w5,w56,w58],[w150,w4,w74,w6,w5,w58],[w4,w257,w74,w6,w5,w58],[w111,w4,w6,w239,w56,w58],[w505,w100,w6,w5,w56,w58],[w505,w4,w74,w6,w5,w58],[w100,w4,w74,w6,w5,w58],[w4,w74,w6,w5,w158,w58],[w111,w4,w6,w5,w230,w58],[w161,w4,w74,w6,w5,w58],[w4,w74,w6,w155,w5,w58],[w506,w4,w74,w6,w5,w58],[w4,w74,w6,w5,w507,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_50 : LevelN true s16_T 5 s16_d_5_50 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 121 [13383210663676075947,8799464892256664249,13304160483329904887,4506328794403551092,17451060628208403099,16117447287238081053,11664110333644998049,2158528101615840301,2157710900882774938,17417022566242954218,17492227161518111261,16105577830573324394,4598442375603990705,17634605614443994622,13596989727412525843,13306812884926271925,16127656040054070780,7664824166233249]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_51 : List (List Nat) := [[w211,w4,w74,w6,w5,w58],[w4,w74,w6,w5,w58,w185],[w329,w4,w74,w6,w5,w58],[w111,w4,w6,w5,w78,w58],[w4,w6,w261,w5,w56,w58],[w6,w242,w5,w56,w58,w185],[w4,w213,w6,w5,w78,w58],[w75,w4,w6,w5,w78,w58],[w329,w4,w6,w78,w58],[w4,w6,w5,w78,w69,w58],[w4,w215,w6,w5,w78,w58],[w4,w6,w5,w78,w216,w58],[w217,w4,w6,w5,w78,w58],[w218,w4,w6,w5,w78,w58],[w508,w4,w6,w78,w58],[w4,w6,w403,w5,w56,w58],[w4,w403,w5,w56,w58],[w509,w6,w5,w56,w58],[w4,w6,w196,w5,w117,w58],[w487,w4,w6,w5,w117,w58],[w15,w21,w4,w6,w393,w58],[w148,w21,w4,w6,w5,w58],[w21,w4,w6,w510,w5,w58],[w21,w4,w474,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_51 : LevelN true s16_T 5 s16_d_5_51 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 89 [13916435095598948831,17480432330876642559,11172913225884832444,8179126585619594770,15428753641697304359,12822342433200872951,1997907606023639665,2788254981490777889,17992489349527708641,11178667748065713090,635247]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_52 : List (List Nat) := [[w121,w4,w6,w5,w58,w129],[w21,w4,w6,w5,w248,w58],[w21,w4,w6,w5,w296,w129],[w21,w4,w6,w5,w491,w58],[w470,w511,w4,w6,w5,w58],[w21,w4,w14,w6,w224,w58],[w15,w21,w4,w6,w224,w58],[w188,w21,w4,w6,w5,w58],[w244,w4,w6,w224,w58],[w21,w4,w249,w6,w224,w58],[w188,w21,w4,w6,w224,w58],[w21,w4,w6,w512,w5,w58],[w31,w21,w201,w6,w5,w58],[w201,w121,w4,w6,w5,w58],[w21,w200,w4,w6,w5,w58],[w21,w201,w32,w6,w5,w58],[w21,w497,w4,w6,w5,w58],[w21,w476,w4,w6,w5,w58],[w103,w121,w4,w6,w89,w58],[w121,w4,w6,w5,w154,w58],[w82,w121,w4,w6,w5,w58],[w513,w121,w4,w6,w5,w58],[w514,w121,w4,w6,w5,w58],[w121,w4,w6,w5,w58,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_52 : LevelN true s16_T 5 s16_d_5_52 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 26 [17372549659559991371,9316560142832532253,7368862296891]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_53 : List (List Nat) := [[w111,w121,w4,w6,w5,w58],[w121,w4,w6,w58,w185],[w103,w121,w4,w6,w58],[w103,w21,w32,w4,w6,w58],[w21,w4,w6,w5,w154,w202],[w151,w4,w6,w5,w89,w58],[w4,w303,w6,w89,w58],[w21,w4,w6,w313,w89,w58],[w515,w4,w6,w5,w58],[w15,w151,w4,w6,w5,w58],[w15,w21,w4,w6,w158,w58],[w15,w4,w303,w6,w58],[w15,w21,w262,w4,w6,w58],[w516,w4,w6,w5,w58],[w516,w4,w6,w92,w58],[w151,w4,w257,w6,w5,w58],[w151,w100,w4,w6,w5,w58],[w151,w4,w6,w5,w158,w58],[w151,w4,w398,w6,w5,w58],[w151,w4,w6,w5,w517,w58],[w151,w518,w4,w6,w5,w58],[w21,w4,w6,w519,w5,w58],[w21,w4,w6,w261,w5,w58],[w21,w4,w6,w520,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_53 : LevelN true s16_T 5 s16_d_5_53 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 76 [13524888484177162871,7744816698437343227,7726835263168739255,2789892980421108331,12836299330404703131,2572595189064344499,13094410471002022459,8337209075632405172,113]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_54 : List (List Nat) := [[w122,w4,w6,w168,w5,w58],[w122,w4,w6,w5,w58],[w21,w4,w6,w403,w5,w58],[w21,w4,w403,w5,w58],[w294,w6,w196,w5,w521,w58],[w4,w196,w522,w18,w58],[w523,w4,w196,w5,w18,w58],[w523,w4,w5,w18,w58],[w524,w4,w6,w5,w18,w58],[w4,w6,w525,w5,w18,w58],[w6,w196,w5,w521,w58,w129],[w4,w6,w196,w224,w18,w58],[w526,w4,w6,w196,w18,w58],[w245,w4,w6,w196,w5,w18],[w245,w6,w196,w5,w18,w58],[w103,w4,w196,w89,w18,w58],[w4,w527,w196,w5,w18,w58],[w137,w4,w196,w5,w18,w58],[w4,w196,w92,w18,w58],[w103,w528,w4,w6,w18,w58],[w529,w4,w6,w5,w18,w58],[w487,w4,w530,w5,w18,w58],[w148,w487,w4,w5,w18,w58],[w487,w245,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_54 : LevelN true s16_T 5 s16_d_5_54 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 23 [3318585168802569035,7286425472766586743,31610211]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_55 : List (List Nat) := [[w487,w245,w6,w5,w18,w58],[w4,w6,w530,w393,w18,w58],[w4,w530,w393,w18,w58],[w531,w4,w6,w18,w58],[w148,w4,w6,w5,w521,w58],[w15,w532,w4,w6,w393,w58],[w148,w532,w4,w6,w5,w58],[w4,w6,w393,w154,w18],[w4,w533,w6,w393,w18,w58],[w534,w4,w6,w5,w18,w58],[w257,w6,w5,w393,w18,w58],[w4,w6,w393,w164,w18,w58],[w199,w4,w6,w393,w18,w58],[w535,w4,w6,w194,w18,w58],[w4,w6,w194,w5,w521,w58],[w532,w4,w6,w194,w5,w58],[w245,w6,w5,w521,w58],[w488,w4,w6,w5,w521,w58],[w4,w489,w6,w5,w521,w58],[w532,w4,w6,w510,w5,w58],[w532,w4,w474,w6,w5,w58],[w200,w4,w6,w5,w18,w58],[w245,w4,w175,w6,w5,w18],[w111,w245,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_55 : LevelN true s16_T 5 s16_d_5_55 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 19 [13094878517871077017,7537252]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_56 : List (List Nat) := [[w536,w245,w4,w6,w5,w18],[w245,w4,w6,w537,w5,w18],[w538,w245,w4,w6,w5,w18],[w245,w539,w4,w6,w5,w18],[w536,w245,w6,w5,w18,w58],[w245,w6,w537,w5,w18,w58],[w538,w245,w6,w5,w18,w58],[w245,w539,w6,w5,w18,w58],[w103,w32,w149,w6,w18,w58],[w32,w149,w6,w5,w540,w18],[w541,w32,w149,w6,w5,w18],[w4,w247,w6,w89,w18,w58],[w4,w489,w6,w5,w542,w58],[w543,w4,w6,w5,w18,w58],[w6,w5,w89,w140,w58,w129],[w4,w6,w5,w314,w248,w58],[w315,w4,w6,w5,w248,w58],[w252,w4,w6,w92,w58,w129],[w4,w6,w407,w92,w18,w58],[w492,w4,w6,w5,w544,w58],[w4,w493,w6,w5,w157,w58],[w4,w6,w5,w545,w546,w58],[w201,w4,w116,w114,w5,w18],[w4,w114,w547,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_56 : LevelN true s16_T 5 s16_d_5_56 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 38 [16101224566574219891,2157870367582845361,8410385381142165675,63643148018132304]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_57 : List (List Nat) := [[w245,w4,w6,w114,w5,w18],[w245,w4,w114,w5,w18],[w4,w6,w114,w224,w18,w58],[w201,w4,w175,w114,w5,w18],[w4,w114,w5,w154,w18],[w4,w114,w92,w18,w58],[w201,w100,w114,w5,w18,w58],[w548,w4,w114,w5,w18,w58],[w4,w114,w224,w18,w58],[w245,w4,w116,w6,w5,w18],[w245,w4,w116,w5,w18],[w4,w116,w224,w18,w58],[w245,w6,w367,w5,w18,w58],[w245,w549,w6,w5,w18,w58],[w245,w6,w224,w18,w58],[w294,w549,w6,w224,w18,w58],[w4,w6,w5,w154,w550,w18],[w492,w4,w6,w5,w157,w58],[w4,w249,w367,w224,w18,w58],[w188,w4,w367,w224,w18,w58],[w4,w6,w512,w224,w18,w58],[w526,w4,w6,w551,w18,w58],[w552,w526,w4,w6,w18,w58],[w526,w4,w367,w553,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_57 : LevelN true s16_T 5 s16_d_5_57 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 54 [2688664508187716473,144927362762088494,15051688560829530745,339378571400655401,56825520]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_58 : List (List Nat) := [[w554,w526,w4,w367,w18,w58],[w497,w526,w4,w6,w18,w58],[w333,w4,w367,w5,w18,w58],[w103,w4,w6,w551,w18,w58],[w555,w4,w6,w5,w18,w58],[w188,w549,w4,w5,w18,w58],[w476,w4,w6,w224,w18,w58],[w188,w549,w4,w224,w18,w58],[w526,w4,w6,w556,w18,w58],[w549,w4,w553,w5,w18,w58],[w526,w200,w4,w6,w18,w58],[w549,w526,w4,w553,w18,w58],[w4,w6,w553,w224,w18,w58],[w188,w526,w4,w6,w18,w58],[w31,w201,w6,w224,w18,w58],[w200,w4,w6,w224,w18,w58],[w201,w32,w6,w224,w18,w58],[w497,w4,w6,w224,w18,w58],[w201,w4,w6,w224,w18,w498],[w4,w247,w6,w224,w18,w58],[w4,w489,w6,w224,w18,w58],[w488,w4,w6,w224,w18,w58],[w557,w4,w6,w224,w18,w58],[w4,w14,w6,w464,w224,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_58 : LevelN true s16_T 5 s16_d_5_58 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 23 [4085662832609278131,43781685541647875]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_59 : List (List Nat) := [[w32,w6,w224,w18,w58],[w4,w6,w224,w18,w498],[w4,w558,w6,w224,w18,w58],[w15,w4,w6,w464,w224,w58],[w188,w4,w6,w5,w464,w58],[w250,w188,w4,w6,w5,w58],[w103,w188,w4,w6,w18,w58],[w225,w4,w6,w5,w18,w58],[w103,w111,w4,w6,w224,w18],[w4,w6,w224,w164,w18,w58],[w429,w4,w6,w224,w18,w58],[w4,w6,w168,w224,w18,w58],[w6,w5,w224,w69,w58],[w4,w249,w6,w464,w224,w58],[w250,w4,w249,w6,w224,w58],[w4,w6,w224,w431,w18],[w188,w4,w6,w464,w224,w58],[w250,w188,w4,w6,w224,w58],[w225,w4,w6,w224,w18,w58],[w225,w4,w6,w18,w58],[w250,w4,w175,w6,w224,w58],[w250,w4,w6,w224,w58,w202],[w4,w6,w559,w224,w18,w58],[w4,w6,w463,w224,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_59 : LevelN true s16_T 5 s16_d_5_59 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 52 [4157016735162085858,12937489560622576095,8880689111290720809,14636127603325938370,16103705814231986658,12816975691574542001,14526]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_60 : List (List Nat) := [[w414,w250,w4,w6,w224,w58],[w100,w6,w224,w18,w58],[w4,w560,w6,w224,w18,w58],[w250,w111,w4,w6,w224,w58],[w6,w224,w69,w58],[w4,w6,w194,w224,w18,w58],[w201,w526,w32,w6,w18,w58],[w4,w6,w561,w18,w58],[w297,w526,w4,w6,w18,w58],[w100,w526,w4,w6,w18,w58],[w31,w201,w6,w562,w5,w58],[w200,w4,w6,w5,w314,w58],[w315,w200,w4,w6,w5,w58],[w200,w4,w6,w18,w58,w185],[w103,w200,w4,w6,w18,w58],[w201,w32,w6,w5,w314,w58],[w315,w201,w32,w6,w5,w58],[w201,w6,w5,w131,w18,w58],[w32,w6,w5,w131,w18,w58],[w201,w32,w6,w5,w251,w58],[w201,w306,w32,w6,w5,w58],[w201,w32,w6,w18,w58,w185],[w103,w201,w32,w6,w18,w58],[w497,w4,w6,w551,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_60 : LevelN true s16_T 5 s16_d_5_60 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 59 [16078760736964092859,14389538312223337649,16729397600406977226,12684317741757427891,7714685951665049543,18094898912677241057,27755100637213151]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_61 : List (List Nat) := [[w563,w476,w4,w6,w5,w58],[w297,w201,w6,w5,w564,w58],[w226,w4,w6,w5,w18,w58],[w226,w4,w6,w92,w18,w58],[w226,w4,w6,w18,w58],[w252,w201,w4,w6,w92,w58],[w565,w4,w6,w18,w58],[w100,w6,w132,w5,w18,w58],[w201,w100,w6,w5,w126,w58],[w566,w4,w6,w5,w18,w58],[w567,w4,w6,w5,w18,w58],[w201,w222,w6,w5,w18,w58],[w103,w123,w4,w6,w89,w18],[w315,w123,w4,w6,w5,w58],[w82,w123,w4,w6,w5,w18],[w568,w6,w5,w18,w58],[w32,w6,w5,w569,w18,w58],[w32,w6,w5,w569,w18],[w103,w32,w4,w6,w314,w58],[w32,w6,w5,w140,w58],[w32,w570,w6,w5,w58],[w32,w6,w5,w228,w18,w58],[w32,w571,w6,w5,w18,w58],[w4,w6,w5,w251,w58,w572]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_61 : LevelN true s16_T 5 s16_d_5_61 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 63 [13970020182644202331,827334250106692336,18117887842928607711,1670689384375411382,1233461496427751215,17833043116974811259,2648643505164004381,2427658939]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_62 : List (List Nat) := [[w123,w4,w6,w5,w251,w58],[w103,w306,w32,w4,w6,w58],[w103,w32,w4,w6,w18,w572],[w103,w123,w32,w4,w6,w18],[w103,w123,w4,w6,w18],[w573,w4,w6,w5,w18,w58],[w227,w32,w6,w5,w18,w58],[w4,w574,w6,w5,w18,w58],[w4,w6,w89,w575,w18,w58],[w103,w4,w6,w89,w569,w18],[w576,w4,w6,w5,w18,w58],[w4,w6,w5,w577,w18,w58],[w82,w4,w6,w5,w569,w18],[w309,w6,w5,w130,w18,w58],[w315,w4,w6,w5,w130,w58],[w103,w283,w309,w6,w18,w58],[w357,w4,w6,w89,w18,w58],[w103,w283,w4,w6,w314,w58],[w578,w4,w6,w5,w154,w18],[w124,w4,w6,w5,w154,w18],[w4,w6,w314,w154,w185],[w315,w4,w6,w154,w58,w185],[w124,w4,w6,w89,w18,w58],[w124,w4,w6,w154,w89,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_62 : LevelN true s16_T 5 s16_d_5_62 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 45 [17663363618905486065,10365612860405919512,5430007446065869553,805617324136280244,8920236110031600571,8061131]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_63 : List (List Nat) := [[w124,w4,w6,w18,w58],[w4,w6,w314,w313,w89,w58],[w103,w4,w6,w89,w140,w58],[w103,w153,w4,w6,w18,w58],[w103,w260,w4,w6,w18,w58],[w4,w6,w99,w89,w140,w58],[w4,w6,w5,w154,w140,w58],[w4,w6,w5,w89,w79,w140],[w80,w4,w6,w5,w89,w140],[w4,w6,w5,w579,w58],[w4,w570,w6,w5,w154,w58],[w82,w4,w570,w6,w5,w58],[w315,w4,w6,w154,w92,w58],[w315,w499,w6,w5,w58],[w499,w6,w5,w154,w18],[w580,w4,w6,w5,w154,w18],[w580,w4,w6,w5,w18],[w4,w6,w92,w228,w18,w58],[w4,w519,w5,w154,w18,w58],[w252,w4,w6,w154,w92,w58],[w499,w6,w5,w581,w58],[w4,w6,w5,w582,w58,w583],[w316,w4,w6,w5,w582,w58],[w100,w22,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_63 : LevelN true s16_T 5 s16_d_5_63 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 77 [17440928960495547007,3367004905023823373,6637731567370420703,16943582108085777551,2161367439524327903,17469990632114216796,9802973861929045021,2453054469289665051,8615995461917880543,4557411928437403]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_64 : List (List Nat) := [[w584,w4,w6,w5,w18,w58],[w4,w585,w6,w5,w18,w58],[w300,w257,w6,w5,w18,w58],[w586,w15,w4,w6,w18,w58],[w4,w587,w6,w5,w18,w58],[w4,w588,w6,w158,w18,w58],[w15,w156,w4,w6,w18,w58],[w15,w400,w262,w4,w6,w58],[w103,w501,w4,w6,w18,w58],[w4,w231,w5,w164,w18,w58],[w262,w6,w231,w5,w18,w58],[w304,w6,w231,w5,w18,w58],[w103,w329,w4,w6,w231,w18],[w4,w6,w5,w589,w18,w58],[w297,w590,w6,w5,w18,w58],[w103,w591,w4,w6,w18,w58],[w4,w6,w592,w92,w18,w58],[w4,w590,w6,w92,w18,w58],[w6,w5,w92,w93,w58],[w591,w4,w6,w328,w58],[w4,w6,w92,w569,w18],[w90,w4,w6,w328,w58],[w4,w6,w92,w93,w58],[w6,w92,w93,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_64 : LevelN true s16_T 5 s16_d_5_64 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 123 [1953175690485517147,18044253685664313647,16406806725434073869,1025532216105986929,17472608042605855199,2843937988925059760,16288125242461176287,3671035331536282032,12745382718844314415,13527601809660251691,8011378048991443747,13247253301981559596,2157816977347703219,15861101622118703036,17494547185228795451,12876057948084946701,13970079161476980215,1983]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_65 : List (List Nat) := [[w4,w593,w6,w92,w58],[w233,w94,w4,w5,w18,w58],[w94,w4,w594,w5,w18,w58],[w234,w94,w4,w5,w18,w58],[w94,w595,w4,w5,w18,w58],[w94,w4,w5,w596,w58],[w597,w4,w6,w5,w18,w58],[w4,w6,w598,w5,w18,w58],[w4,w175,w519,w5,w18,w58],[w4,w175,w261,w5,w18,w58],[w4,w175,w520,w5,w18,w58],[w236,w257,w6,w5,w18,w58],[w111,w4,w6,w96,w18,w58],[w599,w4,w6,w96,w58,w202],[w4,w6,w77,w96,w18,w202],[w227,w100,w6,w5,w18,w58],[w111,w227,w100,w5,w18,w58],[w188,w4,w6,w96,w18,w58],[w4,w6,w77,w96,w18,w58],[w100,w4,w5,w157,w58,w202],[w111,w100,w600,w5,w18,w58],[w111,w548,w4,w5,w18,w58],[w94,w4,w257,w5,w18,w58],[w94,w100,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_65 : LevelN true s16_T 5 s16_d_5_65 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 60 [8193089724767935259,1945785796639433183,16080399299466894839,6581479919895147152,1084841047619533643,2160256270308422193,16121230778837451370,1970073111812079009,7]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_66 : List (List Nat) := [[w94,w4,w5,w157,w58],[w111,w94,w4,w5,w596,w58],[w414,w100,w4,w5,w157,w58],[w257,w6,w5,w601,w18,w58],[w4,w6,w5,w601,w157,w58],[w238,w4,w6,w5,w18,w58],[w238,w257,w6,w5,w18,w58],[w238,w6,w5,w18,w58],[w150,w257,w6,w5,w255,w58],[w4,w6,w602,w5,w18,w58],[w150,w4,w6,w155,w5,w58],[w397,w257,w6,w5,w18,w58],[w4,w257,w5,w164,w18,w58],[w156,w257,w6,w5,w18,w58],[w4,w603,w6,w5,w18,w58],[w604,w257,w6,w5,w18,w58],[w586,w4,w398,w6,w18,w58],[w111,w257,w6,w155,w5,w58],[w103,w586,w4,w6,w18,w58],[w163,w257,w6,w5,w18,w58],[w262,w257,w6,w5,w18,w58],[w304,w257,w6,w5,w18,w58],[w4,w398,w6,w239,w18,w58],[w100,w6,w239,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_66 : LevelN true s16_T 5 s16_d_5_66 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 43 [5430068718086069111,2160235473541390251,2159402833658215213,12807409866286161709,13623130168503659290,237154579]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_67 : List (List Nat) := [[w100,w4,w6,w605,w18,w58],[w100,w238,w6,w5,w18,w58],[w505,w100,w6,w5,w126,w58],[w100,w606,w6,w5,w18,w58],[w4,w398,w6,w607,w18,w58],[w100,w6,w608,w5,w18,w58],[w100,w4,w114,w5,w157,w58],[w4,w6,w5,w607,w157,w58],[w259,w100,w4,w6,w5,w58],[w259,w100,w6,w5,w58],[w111,w100,w6,w155,w5,w58],[w100,w4,w159,w114,w5,w58],[w100,w4,w6,w155,w5,w58],[w100,w6,w155,w5,w58],[w111,w4,w114,w5,w126,w58],[w103,w4,w6,w607,w18,w58],[w4,w6,w5,w609,w18,w58],[w100,w6,w5,w592,w18,w58],[w100,w590,w6,w5,w18,w58],[w397,w6,w158,w18,w58],[w4,w610,w6,w158,w18,w58],[w4,w610,w6,w18,w58],[w156,w4,w6,w5,w157,w58],[w259,w4,w6,w5,w158,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_67 : LevelN true s16_T 5 s16_d_5_67 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 60 [17849403456732490512,2159382660294794525,9015634410434609005,16100719667789091295,12361569506067970257,11321478317312817080,13605901952607769055,1710442491074909178,145722203]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_68 : List (List Nat) := [[w4,w6,w155,w5,w158,w58],[w156,w4,w159,w6,w5,w58],[w124,w4,w6,w158,w18,w58],[w260,w4,w398,w6,w18,w58],[w260,w4,w6,w5,w157,w58],[w260,w4,w159,w6,w5,w58],[w161,w4,w6,w155,w5,w58],[w111,w4,w6,w101,w155,w58],[w240,w111,w4,w6,w155,w58],[w111,w4,w6,w102,w155,w5],[w65,w111,w4,w6,w155,w5],[w4,w6,w519,w5,w399,w58],[w4,w6,w519,w18,w58,w185],[w4,w213,w261,w5,w18,w58],[w4,w6,w261,w5,w341,w58],[w342,w4,w6,w261,w5,w58],[w262,w6,w242,w5,w18,w58],[w262,w611,w6,w5,w18,w58],[w262,w6,w5,w69,w58],[w4,w6,w261,w5,w165,w58],[w400,w4,w6,w261,w5,w58],[w75,w4,w6,w5,w69,w58],[w586,w75,w4,w6,w18,w58],[w4,w6,w5,w64,w69,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_68 : LevelN true s16_T 5 s16_d_5_68 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 77 [17777031247222726879,13023486222103916632,12816433066291305970,18067511093474407164,1953991235764546845,16117124094358321323,1923518338443480785,15122836043966837798,2159232597752221231,17830277968654558990,25633468123678493]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_69 : List (List Nat) := [[w343,w4,w6,w520,w5,w58],[w222,w4,w223,w6,w5,w58],[w4,w6,w168,w167,w5,w58],[w4,w612,w403,w5,w18,w58],[w21,w4,w403,w5,w18,w58],[w4,w613,w403,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_69 : LevelN true s16_T 5 s16_d_5_69 := levelStep_fast (nl := 335) (nx := s16_x_4) (decHints s16_P 12 [17892762776000992433,14048329943972584989]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := ((((((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ s16_d_5_7))) ++ (((s16_d_5_8 ++ s16_d_5_9) ++ (s16_d_5_10 ++ s16_d_5_11)) ++ ((s16_d_5_12 ++ s16_d_5_13) ++ (s16_d_5_14 ++ (s16_d_5_15 ++ s16_d_5_16))))) ++ ((((s16_d_5_17 ++ s16_d_5_18) ++ (s16_d_5_19 ++ s16_d_5_20)) ++ ((s16_d_5_21 ++ s16_d_5_22) ++ (s16_d_5_23 ++ (s16_d_5_24 ++ s16_d_5_25)))) ++ (((s16_d_5_26 ++ s16_d_5_27) ++ (s16_d_5_28 ++ s16_d_5_29)) ++ ((s16_d_5_30 ++ s16_d_5_31) ++ (s16_d_5_32 ++ (s16_d_5_33 ++ s16_d_5_34)))))) ++ (((((s16_d_5_35 ++ s16_d_5_36) ++ (s16_d_5_37 ++ s16_d_5_38)) ++ ((s16_d_5_39 ++ s16_d_5_40) ++ (s16_d_5_41 ++ s16_d_5_42))) ++ (((s16_d_5_43 ++ s16_d_5_44) ++ (s16_d_5_45 ++ s16_d_5_46)) ++ ((s16_d_5_47 ++ s16_d_5_48) ++ (s16_d_5_49 ++ (s16_d_5_50 ++ s16_d_5_51))))) ++ ((((s16_d_5_52 ++ s16_d_5_53) ++ (s16_d_5_54 ++ s16_d_5_55)) ++ ((s16_d_5_56 ++ s16_d_5_57) ++ (s16_d_5_58 ++ (s16_d_5_59 ++ s16_d_5_60)))) ++ (((s16_d_5_61 ++ s16_d_5_62) ++ (s16_d_5_63 ++ s16_d_5_64)) ++ ((s16_d_5_65 ++ s16_d_5_66) ++ (s16_d_5_67 ++ (s16_d_5_68 ++ s16_d_5_69)))))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 s16_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_8 s16_l_5_9) (LevelN_append s16_l_5_10 s16_l_5_11)) (LevelN_append (LevelN_append s16_l_5_12 s16_l_5_13) (LevelN_append s16_l_5_14 (LevelN_append s16_l_5_15 s16_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_17 s16_l_5_18) (LevelN_append s16_l_5_19 s16_l_5_20)) (LevelN_append (LevelN_append s16_l_5_21 s16_l_5_22) (LevelN_append s16_l_5_23 (LevelN_append s16_l_5_24 s16_l_5_25)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_26 s16_l_5_27) (LevelN_append s16_l_5_28 s16_l_5_29)) (LevelN_append (LevelN_append s16_l_5_30 s16_l_5_31) (LevelN_append s16_l_5_32 (LevelN_append s16_l_5_33 s16_l_5_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_35 s16_l_5_36) (LevelN_append s16_l_5_37 s16_l_5_38)) (LevelN_append (LevelN_append s16_l_5_39 s16_l_5_40) (LevelN_append s16_l_5_41 s16_l_5_42))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_43 s16_l_5_44) (LevelN_append s16_l_5_45 s16_l_5_46)) (LevelN_append (LevelN_append s16_l_5_47 s16_l_5_48) (LevelN_append s16_l_5_49 (LevelN_append s16_l_5_50 s16_l_5_51))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_52 s16_l_5_53) (LevelN_append s16_l_5_54 s16_l_5_55)) (LevelN_append (LevelN_append s16_l_5_56 s16_l_5_57) (LevelN_append s16_l_5_58 (LevelN_append s16_l_5_59 s16_l_5_60)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_61 s16_l_5_62) (LevelN_append s16_l_5_63 s16_l_5_64)) (LevelN_append (LevelN_append s16_l_5_65 s16_l_5_66) (LevelN_append s16_l_5_67 (LevelN_append s16_l_5_68 s16_l_5_69)))))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1662 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w4,w6,w5,w29,w18,w58],[w283,w4,w6,w5,w18,w58],[w150,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w133],[w3,w4,w6,w62,w5,w18,w58],[w4,w6,w62,w5,w18,w58],[w4,w9,w5,w263,w18,w58],[w1,w4,w6,w263,w18,w58],[w2,w4,w6,w263,w18,w58],[w32,w4,w6,w5,w18,w58],[w4,w6,w5,w263,w56,w58],[w21,w4,w6,w5,w263,w58],[w4,w6,w5,w263,w18,w58,w129],[w201,w4,w6,w5,w263,w18,w58],[w4,w6,w263,w18,w58,w185],[w103,w4,w6,w263,w18,w58],[w4,w6,w5,w264,w263,w18,w58],[w4,w6,w5,w264,w18,w58],[w614,w4,w6,w5,w263,w18,w58],[w615,w4,w6,w5,w18,w58],[w4,w6,w5,w56,w58,w616],[w149,w4,w6,w5,w18,w616],[w236,w4,w6,w5,w18,w58],[w104,w4,w6,w5,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 492 [5958458184737798434,11868592180667921235,5407428057093945924,11838357356176890635,13126772063973992747,11868315488857929376,18132665765358113466,18157190034715545844,12921770332755281221,13021712664371111586,2462077655921767861,2314623650372694763,1583457914148162315,12684026295107346665,813839150815950224,10427628337335910155,12684026295107530683,5432843465986232496,13376898480448005561,14042769996821271218,2421018128517307168,1953404392862061201,13092439939517978648,12948378560287273397,1218570198722000051,17445567371847342873,13132708378821753682,3450303497157787824,6224221770770746926,12734584403587211445,12734139900233822400,7291059842497393136,11579892689554574246,7312496653660373023,5408436904559007333,12973644625386101595,6578364484008083616,1990796239753071451,1114938297611426587,12745671247878653825,6590369029718897017,3781134146199700599,10715752799896145479,12877010988137123419,11137653078524137474]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w104,w100,w4,w6,w5,w18,w58],[w100,w4,w6,w5,w18,w58],[w104,w4,w6,w5,w617,w18,w58],[w4,w6,w5,w617,w18,w58],[w104,w618,w4,w6,w5,w18,w58],[w104,w4,w9,w5,w18,w58],[w104,w1,w4,w6,w5,w18,w58],[w104,w4,w6,w5,w34,w18,w58],[w2,w104,w4,w6,w5,w18,w58],[w10,w104,w4,w6,w5,w18,w58],[w104,w4,w6,w5,w56,w58],[w21,w104,w4,w6,w5,w58],[w104,w149,w4,w6,w5,w18],[w294,w104,w4,w6,w5,w18,w58],[w294,w104,w4,w6,w5,w18],[w104,w4,w6,w139,w5,w18],[w104,w4,w6,w5,w18,w58,w185],[w103,w104,w4,w6,w5,w18,w58],[w103,w104,w4,w6,w5,w18],[w106,w4,w5,w18,w58],[w0,w4,w9,w139,w5,w18,w58],[w103,w0,w4,w9,w5,w18,w58],[w0,w4,w30,w5,w18,w58],[w0,w4,w6,w5,w18,w58,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 389 [1056467610311588516,10715764506951214229,3140491445760757339,1962344713128847659,12836397246258750149,13405985439279764928,13021513668179047600,11728963372174763344,12370014139756230955,2735640963118246809,16112255605436015210,11503142343755310368,5709187001807319213,11972278629232064933,12763790800187853218,3887093222261241265,8282649376840727359,12949172417253717807,1763028998825423281,12806429445459128610,11766308559206479793,15125807922386672247,12258123376307295217,2204358401961843093,12161477843332998565,14583441011871251098,11034398143721616306,17496254804344760917,14033849151746167309,4303767727501155922,9212691364783528731,1982062887635127794,9167951270212679739,9158979255330438947,9192796402574776307,2804777964354351604,42422152428350313,6848890223520470095,9942669291873]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w377,w0,w4,w6,w5,w18,w58],[w201,w0,w1,w6,w5,w18,w58],[w619,w4,w6,w5,w18,w58],[w0,w6,w5,w34,w56,w58],[w0,w4,w6,w5,w180,w18,w58],[w70,w0,w4,w6,w5,w18,w58],[w0,w4,w73,w5,w18,w58],[w0,w4,w6,w5,w18,w58,w59],[w0,w4,w6,w5,w77,w18,w58],[w2,w0,w6,w5,w56,w58],[w2,w0,w6,w5,w18,w58,w129],[w103,w2,w0,w4,w6,w18,w58],[w4,w6,w620,w5,w18,w58],[w363,w4,w6,w5,w58],[w0,w149,w6,w5,w56,w58],[w201,w0,w6,w5,w56,w58],[w4,w6,w362,w5,w58],[w21,w0,w4,w6,w139,w5,w58],[w103,w21,w0,w4,w6,w5,w58],[w0,w4,w196,w5,w18,w58],[w0,w149,w6,w5,w18,w58,w129],[w279,w4,w6,w5,w18,w58],[w0,w4,w114,w5,w18,w58],[w294,w201,w0,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 407 [2244621155603536389,816615349319587326,4198661852960699659,11180230197717887006,16745776395398428146,6009195673675255888,10570719767184097343,17359418382561620191,4540824031390684485,17706761707018581107,15784546736670573959,10991487653594108307,10588685690878163212,14029831710733570457,16084182760947851456,7716459793289313968,9814299498292974576,6582938178945377586,1966811588549954123,9910602106841996168,11034032445431974281,10606222971360604431,3521701837501602167,16083214028159973507,2919194197478048560,17514467032948444031,9816589462841817136,9910603412430698523,4259062862044666761,3297440243184778011,10987500077417624028,8165868082720148977,1005640683281887807,12048423496327271004,821137640074428639,3838285921840838155,10570708330885472014,10798146949711642847,17359447286740195193,305785367565]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w4,w6,w280,w5,w18,w58],[w0,w4,w6,w224,w18,w58],[w0,w526,w4,w6,w18,w58],[w4,w6,w5,w274,w18,w58],[w0,w6,w5,w592,w18,w58],[w163,w0,w6,w5,w18,w58],[w0,w4,w6,w139,w18,w58,w185],[w621,w4,w6,w5,w18,w58],[w0,w262,w6,w5,w18,w58],[w401,w0,w6,w5,w18,w58],[w275,w4,w6,w5,w18,w58],[w103,w329,w0,w4,w6,w18,w58],[w4,w6,w9,w5,w29,w18,w58],[w4,w6,w9,w5,w18,w58,w133],[w4,w6,w62,w9,w5,w18,w58],[w3,w4,w6,w112,w5,w18,w58],[w118,w3,w4,w6,w5,w18,w58],[w4,w9,w5,w29,w18,w58],[w283,w4,w9,w5,w18,w58],[w150,w4,w9,w5,w18,w58],[w3,w4,w9,w5,w18,w58,w133],[w3,w4,w62,w9,w5,w18,w58],[w4,w62,w9,w5,w18,w58],[w3,w4,w9,w139,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 372 [5996607221923136819,13093570185611928403,3605988025079322020,2531931190017100590,892710135799477123,12745528553794303500,9476122521408812728,1004520606660319224,14465807565023700268,7150121524315665584,4226822731571858934,2203019677032420907,876682028842051308,4912049447164756191,13021228522441884761,10800289849443834661,16792528400485101796,4327713952750081088,12901417873486787250,7302118838347666504,14960769143741832011,17564283791926673634,5491342933119574042,4993015201799681291,13897918531631446837,16108027065583775163,4259045861690682048,2474052126901793907,3296880303738790943,17357631813248530731,3139774609089542615,5301504199562568747,1004913238149675771,15050842595833632013,12876551994284605217,2975621672895]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w103,w3,w4,w9,w5,w18,w58],[w4,w30,w9,w5,w18,w58],[w109,w4,w6,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w265],[w377,w4,w6,w9,w5,w18,w58],[w1,w4,w6,w9,w89,w18,w58],[w1,w4,w9,w89,w18,w58],[w1,w4,w175,w9,w5,w18,w58],[w111,w1,w4,w9,w5,w18,w58],[w1,w4,w6,w112,w5,w18,w58],[w1,w4,w6,w9,w18,w58,w185],[w2,w4,w6,w110,w5,w18,w58],[w4,w6,w110,w5,w18,w58],[w390,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w59],[w292,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w77,w18,w58],[w2,w6,w9,w5,w56,w58],[w2,w149,w6,w9,w5,w18,w58],[w2,w4,w6,w9,w89,w18,w58],[w2,w4,w9,w89,w18,w58],[w2,w15,w4,w6,w9,w18,w58],[w2,w4,w175,w9,w5,w18,w58],[w2,w111,w4,w9,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 343 [3141365645517902047,6137047209485265678,7715065706041229183,7302265686622996831,6133398363345475035,9359505089604836171,3499047162995483080,15050796122423114483,3473580111759257421,2933589292255402762,12836577381878590222,2042012041914752558,10313290486041951003,7327191432373402288,17446771980129766202,3862271195784392691,6221216436203645107,6263492450961033267,2952347952614641001,11868592180760208694,17489144616668314180,10236116480021961528,5012307239963941039,3403344515219925812,10595334169942108971,10367531595775195419,2850539487081198735,9371570282740811900,16072935546551800193,12623042188939871728,13129839263141941817,1004906699094167080,16319073285451752078,14281539843494670000,12872963054544443329,9509544019776147346,544544]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w2,w4,w6,w112,w5,w18,w58],[w2,w4,w6,w9,w18,w58,w185],[w103,w2,w4,w6,w9,w18,w58],[w294,w6,w9,w5,w56,w58],[w4,w6,w9,w5,w89,w56,w58],[w4,w9,w5,w89,w56,w58],[w622,w4,w9,w5,w56,w58],[w4,w175,w9,w5,w56,w58],[w4,w6,w9,w5,w56,w58,w202],[w111,w4,w6,w9,w5,w56,w58],[w111,w4,w9,w5,w56,w58],[w301,w4,w6,w5,w56,w58],[w4,w6,w112,w5,w56,w58],[w118,w4,w6,w5,w56,w58],[w4,w6,w9,w5,w56,w58,w185],[w329,w4,w6,w9,w5,w56,w58],[w21,w4,w6,w9,w5,w89,w58],[w21,w4,w9,w5,w89,w58],[w622,w21,w4,w9,w5,w58],[w15,w21,w4,w6,w9,w5,w58],[w21,w4,w175,w9,w5,w58],[w21,w4,w6,w9,w5,w58,w202],[w111,w21,w4,w6,w9,w5,w58],[w111,w21,w4,w9,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 460 [18063390517246580976,17536469334928788405,13471263950967627533,17415607740344590179,17928563973305241541,10137518094266916621,2942531982818707726,17766448858558775176,13323320708085954728,16943265927760060849,1015862892267746027,13330288193294768923,13334626246767447842,2014781260464603633,12817565730492588571,18424702921885848545,13813025216568966053,16264603487981907745,4681403980481882865,862542170017466488,16787934138090855195,12370018587209168793,5740715252064629183,12356390476301003448,16724535103916675614,2198385502074549680,17908496334716018306,2200957883371481169,12690573601864911423,17503340400342080911,8601133630079065973,1118878818712887579,9738743312841117314,3111853137125210552,17904167099854798619,9376978286066299165,13305027175353649592,3364770763844882963,10561543330892558002,4268032636612648626,13334660611450039282,1953428588946211315,1364905113346054929,16407090320230518552,10084188465850424208,12358477571127184955,2440818541502603743,8879756479172311172,11149425183623453687,4261103125883699115,8842724664257784635]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w301,w21,w4,w6,w5,w58],[w21,w4,w6,w112,w5,w58],[w21,w4,w6,w9,w139,w5,w58],[w21,w4,w6,w9,w5,w58,w185],[w103,w21,w4,w6,w9,w5,w58],[w329,w21,w4,w6,w9,w5,w58],[w294,w149,w6,w9,w5,w18,w58],[w293,w149,w4,w6,w5,w18,w58],[w293,w4,w6,w5,w18,w58],[w4,w6,w9,w5,w393,w18,w58],[w149,w4,w175,w9,w5,w18,w58],[w111,w149,w4,w9,w5,w18,w58],[w294,w4,w114,w9,w5,w18,w58],[w4,w114,w9,w5,w18,w58],[w294,w4,w116,w9,w5,w18,w58],[w294,w4,w6,w115,w5,w18,w58],[w4,w6,w115,w5,w18,w58],[w4,w6,w9,w5,w295,w18,w58],[w294,w4,w175,w9,w5,w18,w58],[w294,w111,w4,w9,w5,w18,w58],[w294,w4,w6,w112,w5,w18,w58],[w32,w4,w6,w9,w5,w18,w58],[w32,w6,w9,w5,w18,w58],[w301,w4,w6,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 323 [1833230135890481483,17472825667131765384,9293017872409004057,13294945060159348631,17875837100123889143,17560328923235463611,13778473371068998091,17396264281658889150,14738067419417403161,6143907396080449989,6967269117149749076,17357810045409778507,3761032548771399834,3122695692599080227,17624040200755419949,18068370642355045149,12334140081833795394,13187149960745724843,14031460193662892722,3863239599743807929,6076538202781336459,13086426118254288696,795836203955034706,17357811073691268278,13117631163536240397,936663596034800074,3863161580695744427,12804229299213124491,16945737321095803571,2159812330878344693,12906736748805893027,12733195796136189739,3508914339938776400,12734968843302215859,49412402362552]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w4,w6,w112,w5,w89,w18,w58],[w4,w6,w9,w89,w18,w58,w185],[w103,w4,w6,w9,w89,w18,w58],[w4,w6,w9,w5,w154,w18,w58],[w82,w4,w6,w9,w5,w18,w58],[w32,w4,w9,w5,w18,w58],[w32,w9,w5,w89,w18,w58],[w309,w9,w5,w89,w18,w58],[w4,w7,w9,w89,w18,w58],[w301,w4,w9,w89,w18,w58],[w4,w112,w9,w5,w89,w18,w58],[w118,w4,w9,w5,w89,w18,w58],[w4,w9,w89,w18,w58,w185],[w103,w4,w9,w89,w18,w58],[w4,w9,w5,w314,w89,w58],[w315,w4,w9,w5,w89,w58],[w4,w9,w5,w154,w89,w18,w58],[w4,w9,w5,w154,w18,w58],[w82,w4,w9,w5,w89,w18,w58],[w161,w4,w9,w5,w18,w58],[w490,w4,w9,w5,w18,w58],[w4,w623,w9,w5,w18,w58],[w4,w9,w5,w89,w18,w58],[w4,w9,w5,w296,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 388 [723678810162803167,6630457511927296479,5770269942257299935,14928364168117633503,12877352706424917089,4984166087653192450,2158014782001766243,10761210484380316676,17442039947388378894,2173868813452489273,1019311818157269682,12956612801373872683,1021168272518279858,12978796597712448491,5958510982045198043,1020947184778104053,6857847526589672427,16080997153355603449,368715404928794433,7090622900731653199,5919593849437675281,17499821719828702546,7286258727359863660,17897104754889993250,1622974191814802492,8995078590203960817,16335367542455007183,1237281594154232593,17491626150352630059,1957916921842869533,1346905119378170395,13050859708240040625,18037443369999114027,18198933448153609501,14971405519449936157,11467709420242584821,22339545243745526,2499545072921600690,8786771547853360683,2370473337398436581,12850249628522533097,10530913620110745074,7362086550414429739,5704701573218768427,1008683128171352752,7052362267342462917,2462101624063401458,3881813]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w622,w4,w112,w9,w5,w18,w58],[w118,w622,w4,w9,w5,w18,w58],[w300,w4,w6,w9,w5,w18,w58],[w300,w6,w9,w5,w18,w58],[w4,w6,w73,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w321],[w4,w6,w624,w9,w5,w18,w58],[w301,w15,w4,w6,w18,w58],[w15,w4,w6,w112,w5,w18,w58],[w15,w4,w6,w9,w18,w58,w185],[w297,w4,w9,w5,w18,w58],[w326,w4,w9,w5,w18,w58],[w4,w9,w5,w92,w18,w58],[w4,w9,w92,w18,w58],[w111,w4,w9,w5,w18,w58],[w4,w175,w7,w9,w5,w18,w58],[w301,w4,w175,w9,w5,w18,w58],[w4,w175,w112,w9,w5,w18,w58],[w118,w4,w175,w9,w5,w18,w58],[w4,w175,w9,w139,w5,w18,w58],[w4,w175,w9,w5,w18,w58,w185],[w103,w4,w175,w9,w5,w18,w58],[w329,w4,w175,w9,w5,w18,w58],[w236,w4,w6,w9,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 279 [2746618949444967925,13317906360842826165,17029782676984476593,7111679359488850987,7305605899638276374,3831186823375288261,3432950503478872915,5287753440186555832,5778297210342685492,3460266870737854427,8947452861138120883,16081134272636741567,6354406334697270369,12876047670733267423,18129551491595832927,18098634354433597925,16581675148776550629,2488786529454020091,12804777529455802927,16296026702270559153,1962195189282571504,17483803386308574639,1953220434428796834,17686163102639447867,8583282210517236642,1962199935120625467,4806540064885250875,12982659102261961394,3108144134111747906,12876964819004973535,360204593451103153,17458329162305969653,17076086143933168604,17437985445530202591,16929791525029852660,139743]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w236,w6,w9,w5,w18,w58],[w301,w4,w6,w5,w18,w58,w202],[w4,w6,w112,w5,w18,w58,w202],[w4,w6,w112,w5,w18,w202],[w4,w6,w196,w5,w18,w58],[w625,w4,w6,w9,w5,w18,w58],[w100,w4,w6,w9,w5,w18,w58],[w100,w6,w9,w5,w18,w58],[w4,w6,w114,w5,w18,w58],[w4,w6,w9,w5,w158,w18,w58],[w301,w111,w4,w6,w5,w18,w58],[w111,w4,w6,w112,w5,w18],[w118,w111,w4,w6,w5,w18],[w111,w257,w9,w5,w18,w58],[w111,w100,w4,w9,w5,w18,w58],[w111,w100,w9,w5,w18,w58],[w100,w4,w9,w5,w18,w58],[w111,w4,w114,w5,w18,w58],[w4,w114,w5,w18,w58],[w111,w4,w9,w5,w158,w18,w58],[w4,w9,w5,w158,w18,w58],[w111,w4,w398,w9,w5,w18,w58],[w111,w4,w9,w5,w157,w58],[w111,w4,w159,w9,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 355 [8205531161904377685,12988679477673386687,4369946339813749824,12273772649812525535,10055178017840398815,13450017058809266873,6582938158985816610,3099321736105382731,18084963738510279349,3109768483675263135,3254742744445452767,6461305556671015723,2180277810730851674,6072342528324755462,5008529498995764060,12959964598372403760,18037843624286892968,10352416046784875297,4923636344856139709,12333967890343543859,9358246017254519407,16337575886397235894,8046712025464412848,15195913369501559038,2159900291808894450,10546319797893606312,12334140083697964302,16671607526403623211,10440517636173677233,1041975772906728235,4748797600484688356,2161674129860845406,17490276888229561032,5978561433551693853,3110706113803366437,12817731291139002205,4823604477249632954,14419953347965201195,3115149175755062059,29367]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w111,w4,w7,w9,w5,w18,w58],[w301,w111,w4,w9,w5,w18,w58],[w111,w4,w112,w9,w5,w18,w58],[w111,w4,w112,w9,w5,w18],[w118,w111,w4,w9,w5,w18,w58],[w118,w111,w4,w9,w5,w18],[w111,w4,w9,w139,w5,w18,w58],[w111,w4,w9,w5,w18,w58,w185],[w103,w111,w4,w9,w5,w18,w58],[w329,w111,w4,w9,w5,w18,w58],[w301,w4,w6,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w310],[w626,w4,w6,w9,w5,w18,w58],[w4,w6,w7,w112,w5,w18,w58],[w4,w6,w7,w9,w18,w58,w185],[w33,w4,w6,w5,w18,w58],[w4,w6,w5,w569,w18,w58],[w4,w6,w5,w569,w18],[w187,w4,w6,w5,w18],[w627,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w311],[w628,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w298,w18,w58],[w301,w4,w6,w112,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 261 [1018582757358473695,3110802011880486187,11505477877090888533,13027212670032392892,12876969646779658943,5384812819406566466,4796860458065588917,16117218660970392818,6207086541691372433,6582937964101416293,3687053399542745675,10511167726253234955,3473580111759372100,5268642461251100426,12880082874403462650,795821247976485632,2178128844000965813,5900709694578297736,822476538925196587,13093570203175926438,12732273744970710580,11665343797741200048,136196805504409355,6805467384379802398,2157986513577247413,1979038652219372665,10511300217479017019,12734624065936800312,10034685]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w118,w301,w4,w6,w5,w18,w58],[w301,w4,w6,w9,w18,w58,w185],[w103,w301,w4,w6,w9,w18,w58],[w301,w4,w6,w73,w5,w18,w58],[w627,w4,w6,w5,w18,w58],[w301,w4,w6,w5,w18,w58,w311],[w301,w4,w6,w5,w298,w18,w58],[w4,w6,w5,w298,w18,w58],[w301,w4,w6,w18,w58,w185],[w103,w301,w4,w6,w18,w58],[w150,w4,w112,w9,w5,w18,w58],[w118,w4,w6,w112,w5,w18,w58],[w4,w6,w9,w5,w325,w18,w58],[w4,w6,w112,w9,w139,w5,w18],[w103,w4,w6,w112,w9,w5,w18],[w4,w6,w112,w196,w5,w18,w58],[w4,w6,w112,w5,w325,w18,w58],[w4,w6,w5,w325,w18,w58],[w629,w4,w6,w112,w5,w18,w58],[w4,w6,w112,w139,w5,w18],[w4,w6,w112,w5,w18,w58,w185],[w103,w4,w6,w112,w5,w18,w58],[w103,w4,w6,w112,w5,w18],[w470,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 305 [16089307422147636660,12912580317950113937,17983400426433882936,5776764501165320477,6582937793727739141,13420931448825883211,7160931984211237680,7179699134423317491,11868592180671679290,4224570763577063018,804749101146190003,15783950161682303883,13310585179274449375,14558906918811099312,12924011498161117687,7574477008110482488,4806215169232826123,2446813722668347875,12009467109553312223,2464652118500258699,13448510497680908043,12733282209612041120,807845703806399925,3133227653287780851,2237902786550968554,17549341503571671218,12876689543001136929,17922279976055284210,2160076214918360865,4986417972418584563,13021892632454234212,4709485462612]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w118,w4,w114,w9,w5,w18,w58],[w4,w6,w112,w5,w18,w58],[w4,w6,w9,w5,w630,w18,w58],[w118,w4,w6,w9,w139,w5,w18],[w118,w103,w4,w6,w9,w5,w18],[w4,w6,w367,w5,w18,w58],[w4,w6,w5,w239,w18,w58],[w4,w6,w239,w18,w58],[w505,w4,w6,w5,w18,w58,w185],[w103,w505,w4,w6,w5,w18,w58],[w163,w4,w6,w9,w5,w18,w58],[w4,w9,w5,w164,w18,w58],[w302,w4,w6,w9,w5,w18,w58],[w302,w4,w6,w5,w18,w58],[w329,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w139,w18,w58,w185],[w262,w4,w6,w9,w5,w18,w58],[w4,w213,w9,w5,w18,w58,w185],[w75,w4,w9,w5,w18,w58,w185],[w75,w4,w9,w5,w18,w58],[w4,w6,w127,w9,w5,w18,w58],[w4,w6,w127,w5,w18,w58,w185],[w4,w6,w127,w5,w18,w58],[w631,w4,w6,w5,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 319 [6065014664845833461,13160285925520148564,2279723791421847200,13418091363150508850,5899507889682198578,4072472679491428096,6582938158985816606,15601422806223772235,4481843639423643833,13093570206785990842,15124076252299421348,12237047776381284537,12818282005473763811,10511182442153341280,14030157559268711932,3139775058537591230,13142267233866578958,11664135717309321570,7439773639689698736,13021651882197341781,14357321655811093941,16080416897402649591,11664044902124990881,17488931036059524960,12876402728533441053,16087996216791774272,4807889656553010337,8859343276091785908,12875987858385270927,2604520887772312640,2447602903429280678,17731198761226533903,17447298858170365403,13093570188122969629,8025610382757553716,232231]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w329,w4,w6,w9,w18,w58,w185],[w4,w6,w9,w5,w341,w58,w185],[w342,w4,w6,w9,w5,w58,w185],[w304,w4,w6,w9,w5,w18,w58],[w304,w6,w9,w5,w18,w58],[w4,w168,w9,w5,w18,w58],[w4,w6,w305,w9,w5,w18,w58],[w4,w6,w305,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w185],[w103,w329,w4,w6,w9,w18,w58],[w299,w4,w6,w9,w5,w18,w58],[w4,w6,w632,w9,w5,w18,w58],[w3,w300,w6,w5,w18,w58],[w3,w4,w30,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w633],[w3,w4,w6,w634,w5,w18,w58],[w635,w4,w6,w29,w18,w58],[w635,w4,w6,w62,w5,w18,w58],[w283,w4,w6,w29,w18,w58],[w4,w6,w5,w29,w347,w58],[w4,w6,w351,w5,w29,w58],[w4,w6,w5,w29,w18,w58,w133],[w4,w6,w62,w5,w29,w18,w58],[w3,w4,w6,w5,w128,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 336 [11664106605613371554,12806183755884464916,11664053747450845987,14525148656068539463,11105312380736911095,17448103814218506108,7174761590233608812,15792764957677076758,5960059694653885359,12760434297149764277,6133325128323574594,5959708293512652134,13021651918840258347,820417245207639477,17483500536479369071,11664132495901657721,7324308202541265339,3126257586826597963,14022336957355569377,13135703974241276596,3128702885947367202,2157227205282935009,13192383171587812314,750722370226105154,14564063619410775116,43113139048149547,2862336605090062815,813756300265230518,16288145396912958219,12876390684750880720,13406984929950241554,16323000097731491253,12876555158996367762,13020386715952180022,16072023427597382331,11845804826670416817,7227342545919343180,2879749662814687]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w346,w3,w4,w6,w5,w18,w58],[w13,w4,w5,w29,w18,w58],[w1,w4,w6,w29,w18,w58],[w2,w4,w6,w29,w18,w58],[w4,w6,w5,w29,w56,w58],[w21,w4,w6,w5,w29,w58],[w4,w6,w5,w29,w18,w58,w129],[w201,w4,w6,w5,w29,w18,w58],[w4,w6,w29,w89,w18,w58],[w15,w4,w6,w29,w18,w58],[w33,w4,w6,w5,w29,w18,w58],[w4,w6,w5,w29,w18,w58,w202],[w111,w4,w6,w5,w29,w18,w58],[w4,w6,w5,w128,w29,w18,w58],[w4,w6,w5,w128,w18,w58],[w346,w4,w6,w5,w29,w18,w58],[w636,w4,w6,w5,w18,w58],[w3,w32,w6,w5,w18,w58],[w3,w4,w73,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w350],[w3,w4,w6,w5,w130,w18,w58],[w283,w4,w6,w637,w18,w58],[w283,w4,w6,w5,w347,w58],[w283,w4,w6,w351,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 396 [9723467166983546052,2976075413741727559,6565672246333220137,803525157437316898,10563522548060043531,792751642588571166,13020107049931026617,16121638404084043952,1017820897546442673,8871513552380354557,3057868422981427483,6619215896191180226,15914638586849213275,2502676598541198011,9343594777426344857,14586950227718805889,12733440608180236468,6134664262121645248,12875990394879402169,12683556343663801008,12817010390958518448,3098570737061840220,12992236071557313803,5457729638567190000,10855559526850886155,13090752315292065270,839370889121213010,18067050430712886458,11903951699912690461,3072780637799522059,12731925413782852894,10777876948394828464,3122414641309933353,13506046977725115211,2158000335683237202,5104824010777212732,12836026926680111659,3110837381965425554,14029291369520218777,13969932106327045821,10573821463252611764,8896627016904412715,6330230303019]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w283,w4,w6,w5,w18,w58,w133],[w283,w4,w6,w62,w5,w18,w58],[w103,w283,w3,w4,w6,w18,w58],[w283,w32,w6,w5,w18,w58],[w283,w4,w73,w5,w18,w58],[w283,w4,w6,w5,w352,w58],[w283,w4,w6,w5,w353,w58],[w638,w4,w6,w5,w18,w58],[w283,w4,w6,w5,w18,w58,w350],[w283,w4,w6,w5,w130,w18,w58],[w4,w6,w5,w130,w18,w58],[w283,w13,w4,w5,w18,w58],[w283,w4,w6,w5,w56,w58],[w283,w21,w4,w6,w5,w58],[w283,w4,w6,w5,w18,w58,w129],[w283,w201,w4,w6,w5,w18,w58],[w283,w4,w6,w18,w58,w185],[w103,w283,w4,w6,w18,w58],[w4,w6,w637,w62,w5,w18,w58],[w150,w4,w6,w5,w347,w58],[w3,w4,w6,w5,w347,w58,w133],[w4,w6,w5,w347,w58,w133],[w364,w4,w6,w5,w347,w58],[w3,w4,w6,w62,w5,w347,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 349 [2158562050704372047,17636298146232102907,13969897891952356381,5445051793780016626,10572131814569880331,3101731891575720718,1050105905454910283,1011949869947711243,2157430662855609275,833374566362983372,8896592077501893419,13446301658618325291,5425607084631329698,13239489966841080746,16103779304612084288,795914188309350849,5281293126596496204,3144967578854605279,16114084692381797226,11143231170047287505,13969900589599391723,2161368460874134206,1050132419541965085,2159328510635223420,13371782258231405052,10443216612848639483,10562928006338305979,3950183680633961335,2158580881076067831,801839473472970637,2160051115846055983,12732207012870404621,795902511146906816,16131009612823970271,18285408195033345473,13342866771726986525,3134011844926247602,12877930071913052431,3112465748609962226,17388153112752233259,10440106669650874132,3103738900010676495,8164792671977890015,2500262715323003127,220]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w4,w6,w62,w5,w347,w58],[w150,w4,w6,w351,w5,w58],[w3,w4,w6,w351,w5,w58,w133],[w3,w4,w6,w351,w62,w5,w58],[w4,w6,w351,w62,w5,w58],[w3,w4,w6,w351,w139,w5,w58],[w103,w3,w4,w6,w351,w5,w58],[w3,w100,w6,w5,w18,w58],[w3,w4,w196,w5,w18,w58],[w150,w4,w6,w5,w18,w58,w133],[w150,w4,w6,w5,w18,w133],[w150,w4,w6,w62,w5,w18],[w150,w100,w6,w5,w18,w58],[w150,w4,w196,w5,w18,w58],[w4,w6,w5,w601,w18,w58],[w150,w4,w6,w5,w639,w58],[w150,w4,w6,w640,w5,w58],[w150,w13,w4,w5,w18,w58],[w150,w4,w6,w5,w56,w58],[w150,w21,w4,w6,w5,w58],[w150,w4,w6,w5,w18,w58,w129],[w103,w150,w4,w6,w5,w18,w58],[w4,w6,w62,w5,w18,w58,w133],[w3,w13,w4,w5,w18,w58,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 332 [3581236025952809743,12876665659963455759,16081459125876285202,3143782700657221073,12745953492178898731,12877676663892942327,16103590998454473399,15122844224712668224,8903885022772334078,12876768489531225883,13166194009509967026,3128712542966374183,17828390889508483371,2159108340762222109,16335166263624701276,3141640257798876064,3143761795297793449,17804129635405052459,4476000660259286557,5452218306579980767,3144841912291765162,5416609485414936226,7569304268774780578,11724289654708643339,11143711199862672158,3146410284036526778,2789337554450227433,13898015122887714490,12331615266087184789,16837720261363677481,16275978237348233457,6781846127627538326,17502106896955849106,1051838862958936035,3524483954047588367,2159442897120665079,13054541009607829166,6025220228610137586]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w3,w4,w6,w5,w56,w58,w133],[w3,w21,w4,w6,w5,w58,w133],[w4,w6,w5,w56,w58,w133],[w149,w4,w6,w5,w18,w133],[w111,w4,w6,w5,w18,w133],[w3,w236,w6,w5,w18,w58],[w3,w4,w114,w5,w18,w58],[w364,w4,w6,w62,w5,w18,w58],[w364,w4,w6,w62,w5,w18],[w364,w4,w6,w5,w56,w58],[w3,w13,w4,w62,w5,w18,w58],[w3,w4,w6,w62,w5,w56,w58],[w3,w21,w4,w6,w62,w5,w58],[w3,w4,w6,w62,w68,w18,w58],[w3,w4,w6,w68,w18,w58],[w134,w3,w4,w6,w62,w18,w58],[w134,w3,w4,w6,w18,w58],[w13,w4,w62,w5,w18,w58],[w4,w6,w62,w5,w18,w58,w129],[w297,w4,w6,w62,w5,w18,w58],[w1,w4,w6,w62,w5,w18,w58],[w4,w6,w62,w5,w34,w18,w58],[w2,w4,w6,w62,w5,w18,w58],[w10,w4,w6,w62,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 345 [11376619947437253087,11212691461153616312,12750217728566720887,5701962937989564289,3117748076747509617,5272386079466027307,1033311260829774516,1221231974605472948,6425320227510333711,338986799458757529,8264868217084117682,16077602122979521207,2242222598003012337,13342761050751295967,17578076197170836146,5700979442989092381,17804736336715911063,13220641568645400077,18426180867465469737,16080523711148016653,11069599360008386801,17428891152060772831,15050958615040589754,14026386074545036785,12732494164988464676,2507693539742125600,3038770724435255227,2157291351629274382,5504742687661259741,7771819935483305742,750812429041066460,17938364037955329952,18110645067036220545,2157487820596270021,18442767826171984879,2318775534469906477,4624627477215771545,14530786197947529552,17726976456110504531,1127712099393133085,13259405868675233721,11542156917173406304,17850315093692369775,3439107867557998637,6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w4,w6,w62,w5,w56,w58],[w21,w4,w6,w62,w5,w58],[w149,w4,w6,w62,w5,w18],[w294,w4,w6,w62,w5,w18,w58],[w294,w4,w6,w62,w5,w18],[w4,w6,w62,w367,w5,w18,w58],[w4,w6,w62,w5,w89,w18,w58],[w15,w4,w6,w62,w5,w18,w58],[w4,w6,w62,w5,w18,w58,w202],[w4,w6,w62,w5,w18,w202],[w111,w4,w6,w62,w5,w18],[w4,w6,w62,w5,w68,w18,w58],[w4,w6,w62,w68,w18,w58],[w4,w6,w5,w68,w18,w58],[w4,w6,w68,w18,w58],[w134,w4,w6,w62,w5,w18,w58],[w134,w4,w6,w62,w18,w58],[w4,w6,w62,w5,w18,w58,w185],[w103,w4,w6,w62,w5,w18,w58],[w3,w106,w4,w5,w18,w58],[w3,w13,w1,w5,w18,w58],[w3,w13,w5,w56,w58],[w294,w3,w13,w5,w18,w58],[w3,w13,w4,w139,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 462 [13759023738135753487,1968123553274584961,10932412241479216632,9764292187642856159,17306754888201208543,4256202011873193458,8871687717655632731,13238245019413166351,17904194013351755711,2527327702482624813,13423720561672524155,8838758103279903652,10446629159565204983,192532042212302715,16111956623260563882,5849598231110915090,8155445061154912887,6969341176555895339,10461288611942772912,797945985540218790,5960832063203631004,3313825653042576037,11869890729137023969,11924370926361295525,17946698757082918565,2594882213654764813,7002528056005897722,8003705412269243037,2315658880660252602,11322683557451336462,11724289686420523787,2512739902067620794,6582867767065250721,3350603415878527563,16078425762092474269,3543765223752987170,16071952466861633018,18067207237691749154,815765041698418989,2512739901974437819,17378817067078630049,17568788239323573754,1359812221890863149,509714920730765233,13449632048370232826,16080400968325390176,12914961612994666786,14852301522532506417,16076587957471878649,10778685357701576482,16398695988019804562,2538202998957466034,12817008724902120767,2159902323165486997,2159460489076268894,9427145437098273007,1016461750411614526,16072952017151669131,4148428730594639857,54265]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w103,w3,w13,w4,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w265],[w3,w377,w4,w6,w5,w18,w58],[w3,w6,w5,w34,w56,w58],[w3,w4,w6,w5,w180,w18,w58],[w70,w3,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w59],[w3,w4,w6,w5,w77,w18,w58],[w2,w3,w6,w5,w56,w58],[w2,w3,w201,w6,w5,w18,w58],[w2,w3,w15,w4,w6,w18,w58],[w103,w2,w3,w4,w6,w18,w58],[w3,w4,w6,w362,w5,w58],[w3,w6,w5,w56,w58,w129],[w294,w3,w6,w5,w56,w58],[w3,w4,w6,w5,w56,w58,w202],[w3,w111,w4,w6,w5,w56,w58],[w3,w363,w4,w6,w5,w58],[w3,w15,w21,w4,w6,w5,w58],[w3,w21,w4,w6,w5,w58,w202],[w3,w111,w21,w4,w6,w5,w58],[w3,w21,w4,w6,w139,w5,w58],[w103,w3,w21,w4,w6,w5,w58],[w3,w149,w6,w5,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 314 [3251023333295792863,16085806922444569919,1766751818601244706,9236305159014326562,759052447647307803,4199891285542744996,3745625858949117043,7620704044490863767,1952645410427251485,10989259976332090257,2157947187384999900,207053131430861179,17564054885385428011,3941040062128712461,13969995359638970332,10714881666597022482,13398736239891288722,17952395406833989761,17641127123614294573,17510804033931633197,16726905696510603821,12806427239396382865,17983469841723398433,6980509250995463693,17815015329959567146,9766488018260709421,11015855201421573035,1953237911336070648,16113846342107959528,1276913094664239857,12950524775422341528,10994333943327809393,9309749101160675448,3310454839979347096,3777708583569363251,288533716391]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w3,w4,w6,w280,w5,w18,w58],[w294,w3,w201,w6,w5,w18,w58],[w3,w279,w4,w6,w5,w18,w58],[w3,w4,w6,w224,w18,w58],[w3,w526,w4,w6,w18,w58],[w3,w309,w6,w5,w18,w58],[w103,w3,w4,w6,w89,w18,w58],[w3,w4,w6,w5,w154,w18,w58],[w82,w3,w4,w6,w5,w18,w58],[w3,w22,w6,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w321],[w3,w4,w6,w624,w5,w18,w58],[w3,w15,w4,w6,w18,w58,w185],[w3,w227,w6,w5,w18,w58],[w3,w257,w6,w5,w18,w58],[w3,w4,w6,w5,w284,w18,w58],[w4,w6,w5,w284,w18,w58],[w641,w4,w6,w5,w18,w58],[w3,w4,w6,w139,w18,w58,w185],[w642,w4,w6,w5,w18,w58],[w4,w6,w375,w5,w18,w58],[w3,w285,w4,w6,w5,w18,w58],[w285,w4,w6,w5,w18,w58],[w643,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 370 [3313226755086005059,63936099504124739,47485206444247819,7261146446144004906,7749303060384331807,9287409744822143595,17489926012904813240,3653132001773584685,7716010706135625203,3126393100993348063,5130408550588997872,7353870990947725099,3130339656173555219,45515064579645252,16070726982811609882,2175239595704985906,16072839859736495243,9823254218821254833,14289092578109234475,5552373401471819261,15881211686858334943,12733377517664219871,3139776694214571444,1034468142156396075,13342806305636305707,3665829427583658386,13021772076857135802,13431604034678089138,15424249154836861618,3665687462465914181,5425472141450588777,16098792675598512731,16275969935257421264,7261266416086861105,13093290176847671478,2512829431710786741,17524315239564047562,820414590499967789,13020663973273712139,62591222948]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w3,w590,w6,w5,w18,w58],[w3,w304,w6,w5,w18,w58],[w103,w329,w3,w4,w6,w18,w58],[w1,w4,w6,w138,w18,w58],[w2,w4,w6,w138,w18,w58],[w4,w6,w5,w138,w56,w58],[w21,w4,w6,w5,w138,w58],[w4,w6,w139,w138,w18,w58],[w4,w6,w138,w18,w58,w185],[w103,w4,w6,w138,w18,w58],[w329,w4,w6,w138,w18,w58],[w4,w6,w5,w378,w138,w58],[w379,w4,w6,w5,w138,w58],[w4,w6,w5,w142,w138,w18,w58],[w4,w6,w5,w142,w18,w58],[w143,w4,w6,w5,w138,w18,w58],[w381,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 456 [10019967549992284895,7411681874490381636,14022333031827181081,5984057335308561908,4265846879841810642,3665687876507591091,9813540616413568813,12684022674482751026,16263407770948191536,861082465588197552,4818631759907275487,30180179942205489,9806610376168473016,1274850865203544353,9635090912147919848,9115979593025084251,9304015860187576395,1274830110196439937,8873290691963445128,14210033283863093879,4259027813579656280,2766419450434358027,3509160862329801486,4818582617428374886,5815566975188918455,12804773550866283019,3183009416189493680,12732715948289085125,4818682569325008480,792903065907407832,1953220100738823253,4662366955222338363,13349477692182575284,4259062860676819843,1962227393857526542,829838743199473438,1983848243655285531,16263363646913723182,13533523389552073490,13887767401667505648,4818705644082506840,12083794276643152058,13089248695244183122,3218467739455393440,5423142576401845333,11867189870965501963,766221773501501019]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w4,w6,w138,w56,w58],[w21,w4,w6,w138,w58],[w149,w4,w6,w138,w18,w58],[w294,w4,w6,w138,w18,w58],[w4,w6,w378,w138,w58],[w379,w4,w6,w138,w58],[w4,w6,w142,w138,w18,w58],[w4,w6,w138,w18,w58,w380],[w143,w4,w6,w138,w18,w58],[w381,w4,w6,w138,w18,w58],[w21,w4,w11,w6,w58],[w149,w4,w11,w6,w18,w58],[w4,w6,w5,w56,w58,w644],[w294,w4,w382,w6,w5,w18,w58],[w1,w4,w382,w6,w5,w18,w58],[w2,w4,w382,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 413 [3351033124065751528,12819529441135575775,10259445748955316705,16730664667025956654,12948339207883845679,1526143793297994673,12849504567710526962,12950295211924988080,9494764438304198195,15155495869283512883,2355578683830644210,9454097648603738939,4259054094681957160,4984908335162268475,12937587421695446587,12948327988028738360,12804773550883058099,816609424368001459,13266339727523861215,6781117249449342177,3606122358998782687,14204939461963472690,12948633236410371160,16092819355258302897,13353981745640290130,807906708890198016,13097887532538933427,13426038690559569392,12804773550866280928,3183009416189493680,4259027815184543221,2679078016029559563,3311925694449844258,13055355536631062405,792903065907516127,12731924295621587125,3310955731863253939,2167894217829048245,16636964304197096,1014272374469910534,13757673659657099,9736368465215862787,1979080736365812526,9635551520629397639,3693861108089806648,13111436443775065959,17323964761358857137,11701160226821772845,117742421552627]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w4,w382,w6,w5,w56,w58],[w21,w4,w382,w6,w5,w58],[w4,w382,w6,w5,w386,w18,w58],[w4,w6,w5,w386,w18,w58],[w645,w4,w382,w6,w5,w18,w58],[w4,w382,w6,w5,w387,w58],[w646,w4,w382,w6,w5,w58],[w4,w382,w6,w5,w18,w58,w185],[w103,w4,w382,w6,w5,w18,w58],[w13,w4,w30,w5,w18,w58],[w13,w4,w6,w5,w18,w58,w265],[w13,w377,w4,w6,w5,w18,w58],[w13,w1,w149,w6,w5,w18,w58],[w13,w1,w4,w89,w18,w58],[w111,w13,w1,w4,w5,w18,w58],[w13,w1,w4,w6,w18,w58,w185],[w2,w109,w4,w6,w5,w18,w58],[w390,w13,w4,w6,w5,w18,w58],[w13,w4,w6,w5,w18,w58,w59],[w292,w13,w4,w6,w5,w18,w58],[w13,w4,w6,w5,w77,w18,w58],[w2,w13,w6,w5,w56,w58],[w294,w2,w13,w6,w5,w18,w58],[w2,w13,w4,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 362 [1977557322291868392,7124428921811116315,13279776652985403268,8582575031191298551,17774048684432040219,12836177308091635245,6582937875310204352,2177122796593112395,1897754806598710152,1953304663722498875,8582469145197222747,1901048692660202267,12877790683833021127,7976652492143028626,17667040859229591222,16135249492775244473,7124543075285644898,17612789655044238840,2512979102647256621,6585071184467968248,7124512121151158864,3313540068313918520,3365010363986449254,3310957879434142225,4259042895012749254,10821584080731496671,10030529401514549042,1987699448338998118,1095183907830106939,16075086451395931636,16079871525228769394,4259089625454277537,11575663915905785867,3311648955887181804,15123013451020485479,16138136859903391873,1765766055123846258,13562077873657352577,3313462453450780146,18359077651322210455,12676262999211827098,3364759765516636706,2914638109509489387,929458]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_24 : List (List Nat) := [[w2,w111,w13,w4,w5,w18,w58],[w2,w13,w4,w6,w18,w58,w185],[w103,w2,w13,w4,w6,w18,w58],[w13,w149,w6,w5,w56,w58],[w13,w4,w5,w89,w56,w58],[w111,w13,w4,w5,w56,w58],[w13,w4,w6,w5,w56,w58,w185],[w329,w13,w4,w6,w5,w56,w58],[w13,w21,w4,w5,w89,w58],[w111,w13,w21,w4,w5,w58],[w13,w21,w4,w6,w139,w5,w58],[w13,w21,w4,w6,w5,w58,w185],[w103,w13,w21,w4,w6,w5,w58],[w329,w13,w21,w4,w6,w5,w58],[w149,w4,w6,w115,w5,w18,w58],[w294,w13,w149,w6,w5,w18,w58],[w13,w4,w6,w5,w393,w18,w58],[w111,w13,w149,w4,w5,w18,w58],[w294,w293,w4,w6,w5,w18,w58],[w294,w13,w4,w114,w5,w18,w58],[w13,w4,w114,w5,w18,w58],[w13,w4,w6,w5,w295,w18,w58],[w294,w111,w13,w4,w5,w18,w58],[w4,w647,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_24 : LevelN true s16_T 6 s16_d_6_24 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 345 [16075367919603715993,226217470144452210,13651219329637446367,16130758267145498104,16072767090042065617,17980373625066170520,1742318981325388113,9376749683453420255,1304670067239113208,16077324081406483227,1962194077110933618,3310623726481030834,1953196107414313800,2159889635024995039,9812764908610759518,12806742973907918619,16076508815326623601,16106984574834881410,2934145710924180098,11207445364733042459,1234305274641309570,12804361635761951291,13371801383240655793,17440521607404528049,3311186494927608109,4259027708022569785,3310457005872462763,6426065004937549897,10583326638030099167,1956982460815433607,3312427843553235679,10341072972510337993,4085707766832530124,161446649540390388,9430468283115831481,1949206903304090913,3662164658913206075,13103555110893798283,12324543151581840122,12370103992745012722,3139776215480814263,15649439960098070443,5910142524409062059,16313889091637862395,598968976363091]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_25 : List (List Nat) := [[w13,w32,w4,w5,w18,w58],[w13,w4,w89,w18,w58,w185],[w103,w13,w4,w89,w18,w58],[w13,w4,w5,w314,w89,w58],[w315,w13,w4,w5,w89,w58],[w13,w4,w5,w154,w89,w18,w58],[w13,w4,w5,w154,w18,w58],[w82,w13,w4,w5,w89,w18,w58],[w161,w13,w4,w5,w18,w58],[w111,w152,w4,w5,w18,w58],[w150,w111,w13,w4,w5,w18,w58],[w111,w13,w100,w4,w5,w18,w58],[w13,w100,w4,w5,w18,w58],[w648,w111,w13,w4,w5,w18,w58],[w111,w13,w4,w5,w158,w18,w58],[w13,w4,w5,w158,w18,w58],[w161,w111,w13,w4,w5,w18,w58],[w111,w13,w4,w398,w5,w18,w58],[w111,w13,w4,w5,w157,w58],[w111,w13,w4,w159,w5,w58],[w111,w13,w4,w139,w5,w18,w58],[w111,w13,w4,w5,w18,w58,w185],[w103,w111,w13,w4,w5,w18,w58],[w329,w111,w13,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_25 : LevelN true s16_T 6 s16_d_6_25 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 313 [16813514019157273067,3310967192618085872,17463870912079223818,2675747505548958253,17015210910232404565,16073641931857207948,18411524230242758818,6498118817741093421,16301656346165586747,1955190314602722225,11736128957704958491,1347055339332309287,2427918358315866907,2505460101832433597,358250069108433631,12262731800991317644,2347183925635031775,11736140154479676498,2345340494336896498,3110734097523150606,12345873106867454194,2006967100222136235,7506925896186372831,12338802069089653471,12370147389850450617,12342584524132795439,2202916688815041321,12732485026259530411,12889050542705275825,14005106722620517874,16081836722256777765,14101252787641066930,12889173688103132968,16076665593607151401,12889050542851669410,13218541762355770296,4824533035199101617,1989234180820507419,4299661365534735131,6570173872714986207,3183115710366462687,3311766078677168863,38818394]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_26 : List (List Nat) := [[w4,w6,w5,w395,w18,w58],[w163,w13,w4,w6,w5,w18,w58],[w163,w13,w6,w5,w18,w58],[w13,w4,w5,w164,w18,w58],[w13,w4,w6,w139,w18,w58,w185],[w4,w146,w6,w5,w18,w58,w185],[w4,w146,w6,w5,w18,w58],[w13,w262,w4,w6,w5,w18,w58],[w13,w262,w6,w5,w18,w58,w185],[w13,w262,w6,w5,w18,w58],[w13,w401,w6,w5,w18,w58,w185],[w75,w13,w4,w5,w18,w58,w185],[w75,w13,w4,w5,w18,w58],[w329,w13,w4,w6,w18,w58,w185],[w13,w4,w6,w5,w341,w58,w185],[w342,w13,w4,w6,w5,w58,w185],[w166,w4,w6,w5,w18,w58],[w13,w304,w4,w6,w5,w18,w58],[w13,w4,w168,w5,w18,w58],[w103,w329,w13,w4,w6,w18,w58],[w13,w299,w4,w6,w5,w18,w58],[w2,w4,w6,w73,w5,w18,w58],[w390,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w77,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_26 : LevelN true s16_T 6 s16_d_6_26 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 381 [14291703457302525494,17720650287220993528,6506394534340782893,13662058950610508709,3139775798059569887,7982418587420909501,18208861932489449750,7550502664009419821,15184215561783527622,14898403306784763387,16081278897285685032,6513263749614137538,7795156747366968818,16124907557132121140,6150883848443787906,13093570183946231563,6638766405015922260,3233830050733408991,16120685416120695120,3313540069977696658,18162925135672303500,7218690468251024429,3310912272893480715,18162774034494971852,3174831077658386368,13052429991549952223,3314300641176581184,2966626073306128380,8371611945797858642,15505328792712535051,17605310541826130655,6642233597011643437,13817852051905430239,17781019762416989105,3702190749373410349,16100017808420988502,13093578018183754194,16658250709158151252,3314300517686108093,13635522625216961325,7362308284939940530,18149351329399129105,17679957664816548141,11736275500255886381,3310184823322965157,17853688442130642253,11935300975751560304,10422654148839974064,820725002021978121]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_27 : List (List Nat) := [[w4,w6,w5,w77,w18,w58],[w2,w4,w6,w89,w18,w58],[w2,w111,w4,w6,w5,w18,w58],[w2,w4,w6,w18,w58,w185],[w32,w4,w6,w30,w5,w18,w58],[w21,w4,w6,w30,w5,w58],[w149,w4,w6,w30,w5,w18,w58],[w201,w4,w6,w30,w5,w18,w58],[w4,w175,w30,w5,w18,w58],[w111,w4,w30,w5,w18,w58],[w4,w6,w286,w30,w5,w18,w58],[w4,w6,w286,w5,w18,w58],[w388,w4,w6,w5,w18,w58],[w4,w6,w30,w18,w58,w185],[w32,w4,w30,w5,w18,w58],[w283,w4,w30,w5,w18,w58],[w21,w4,w30,w5,w58],[w149,w4,w30,w5,w18,w58],[w201,w4,w30,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_27 : LevelN true s16_T 6 s16_d_6_27 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 473 [743855945100904006,13093570176306356330,6139344222959329444,2166428442493452465,18014417798460151394,13347058628343499766,12757434364354539872,152580341217931264,6996535633193664560,1202710374795622038,16975954542228268721,14398816416450518713,13220230813463739596,13442447928897383927,7716563016725225378,6400374552670907897,16957731333033481003,3314584861404798495,6921420057706102909,3098551322076583606,193907946603228139,1014073760523670239,3313722781768313643,3100172050757856141,6518448086046501076,1010501077968878681,5430034155017493098,6980761943824535050,12728497158053668022,4549163920921079282,11325973668147945263,10570711806039417190,13166570487933380331,2966512744991228054,3139766237738693097,12745516162387669518,3106971301793150642,16623033941855746347,16279279795977264657,14043031908552141713,1505010490645806284,10835148273903796238,1015961276786814448,10378091103664912057,3164638585312316937,10245109621188648747,16347795527836591616,809922362085040]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_28 : List (List Nat) := [[w4,w286,w30,w5,w18,w58],[w388,w4,w30,w5,w18,w58],[w4,w30,w18,w58,w185],[w406,w21,w4,w5,w58],[w406,w149,w4,w5,w18,w58],[w406,w201,w4,w5,w18,w58],[w149,w4,w6,w5,w18,w265],[w262,w4,w6,w5,w18,w58],[w4,w6,w89,w18,w58,w265],[w389,w4,w6,w5,w18,w58],[w21,w377,w4,w6,w5,w58],[w377,w149,w4,w6,w5,w18],[w409,w4,w6,w18,w58],[w33,w1,w4,w6,w18,w58],[w1,w4,w175,w6,w34,w18,w58],[w111,w1,w4,w6,w34,w18,w58],[w4,w6,w5,w172,w58],[w21,w1,w4,w6,w89,w58],[w21,w1,w4,w175,w6,w5,w58],[w111,w21,w1,w4,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_28 : LevelN true s16_T 6 s16_d_6_28 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 452 [18191778320195755705,16071626194264711903,195538344944340434,6920110591470218014,3128706520304185387,16080949878228955361,2513056138132240482,16347835858946043711,16213769402361929220,4259062860269424225,1419112933356550929,2275478423136529230,27268065968594452,11027463272329746102,271277265410363616,784434493915136960,2252345818668775008,5157914145428922516,28476437688512547,7369213588597871798,5399855842995212180,1612324035907707615,3310354830655026513,6919293276503040206,7373717188225215307,13021111362895344309,13369101205248586934,1843346066195856577,16155544586719125883,16616499655397607280,2167056251834215921,4048192782245815007,3310146769242690304,13164925942159761695,9455504557941768198,3311006841125678584,17500824414703267903,2167556201298565265,1014984330927769931,3313748580688141931,1015828755857465727,7740299485056675435,1419109838568851128,16126300754853081330,15194893466034181874,17500733817654157751,10173059755796469691,59]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_29 : List (List Nat) := [[w21,w1,w4,w6,w58,w185],[w1,w4,w6,w196,w5,w18,w58],[w1,w4,w6,w393,w18,w58],[w4,w6,w5,w277,w18,w58],[w1,w4,w6,w367,w5,w18,w58],[w1,w4,w6,w224,w18,w58],[w201,w1,w4,w6,w89,w18,w58],[w649,w4,w6,w89,w18,w58],[w111,w1,w4,w6,w89,w18,w58],[w1,w4,w6,w314,w89,w58],[w1,w4,w6,w154,w89,w18,w58],[w4,w6,w288,w5,w18,w58],[w1,w4,w6,w92,w18,w58],[w111,w4,w289,w6,w5,w18,w58],[w4,w289,w6,w5,w18,w58],[w111,w1,w4,w6,w158,w18,w58],[w1,w4,w6,w158,w18,w58],[w111,w1,w4,w159,w6,w5,w58],[w75,w1,w4,w6,w18,w58],[w4,w6,w73,w5,w34,w18,w58],[w4,w6,w5,w77,w34,w18,w58],[w2,w33,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w180,w18,w58],[w2,w4,w6,w73,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_29 : LevelN true s16_T 6 s16_d_6_29 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 432 [2920223793952452971,1014685266107822369,3103489414484468091,1099157528650102428,16122092750056595976,17481115707684816610,231512508721786669,13046913685166507590,12682996395394083666,6035580402842056116,13618566241961515,16113035652458402527,16180078876507179746,17436057676940065,18387623774580861835,6153421992701738482,1612871278913545814,17684252577366929697,1419109838198163213,2932524015810572814,17730093597039255947,17347353352722053314,16091561136636244029,6198740836796859122,13114734510281362784,229402544184866228,5768498555316931342,266750324267549189,2789613170932785694,13061569078999705195,7124428588598376817,5783754140118986764,4463319829372600421,145205175165602640,793396612126435870,2440987148458783408,17777509513914622770,17777400835785506877,12683033768046850109,12618530708693345974,13838702798015180279,316111058478739911,7544458649287045286,626955136813255691,4465323287578195658,25488]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_30 : List (List Nat) := [[w2,w4,w76,w6,w34,w18,w58],[w2,w4,w6,w34,w18,w58,w59],[w2,w4,w6,w77,w34,w18,w58],[w2,w6,w34,w56,w58],[w2,w33,w4,w6,w18,w58],[w2,w4,w175,w6,w34,w18,w58],[w2,w4,w6,w34,w18,w58,w202],[w414,w2,w4,w6,w34,w18,w58],[w2,w111,w4,w6,w34,w18,w58],[w70,w2,w4,w6,w18,w58],[w149,w6,w5,w34,w56,w58],[w294,w6,w5,w34,w56,w58],[w33,w4,w6,w5,w56,w58],[w4,w175,w6,w5,w34,w56,w58],[w4,w6,w5,w34,w56,w58,w202],[w414,w4,w6,w5,w34,w56,w58],[w111,w4,w6,w5,w34,w56,w58],[w4,w6,w5,w180,w56,w58],[w70,w4,w6,w5,w56,w58],[w420,w6,w5,w34,w56,w58],[w33,w6,w5,w34,w56,w58],[w175,w6,w5,w34,w56,w58],[w6,w5,w34,w56,w58,w202],[w414,w6,w5,w34,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_30 : LevelN true s16_T 6 s16_d_6_30 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 462 [16072022175206568437,16096094032666561539,2168236483362659843,4465811877919654879,4463596101151418576,1431917348651261713,4474415556285971988,4252488283775519846,4049580951296239243,17657313682820961247,6346661977358799165,1807033312217273311,4464073628287104395,4463601873587843489,4463220277058928817,4463920679713978592,2449162236218847361,4506279270594806290,3320243440082626695,9404098908893609938,3353408109474471710,13094243546348638433,18240209573768322949,4463322322756814056,18428650682730422786,17520092751064076605,9376844022240199229,9739177712771391362,1432006409082519032,1314473332855422451,13455387752822726536,9333367756952780282,4463551682340559745,16087488924819069890,6582998390942079267,13245717587382113512,3310682680168903185,9766145118576896178,1290324760275967758,11212834428173668642,16721017755275240415,10363101682169167346,4465804671950225688,1432019070504215059,1853715590995193472,16127706728253747965,5998218782365781647,11212834749850325501,8340613463082515709,18301780557617837023,12831845622735376027,3737837199920926201,17914063368633579960,12797849639170311949,4465470424412573929,13190473421732682659,17994624694425957343,4465173280279179581,10700657236931]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_31 : List (List Nat) := [[w111,w6,w5,w34,w56,w58],[w6,w5,w180,w34,w56,w58],[w70,w6,w5,w34,w56,w58],[w33,w21,w4,w6,w5,w58],[w21,w4,w175,w6,w5,w34,w58],[w21,w4,w6,w5,w34,w58,w202],[w414,w21,w4,w6,w5,w34,w58],[w111,w21,w4,w6,w5,w34,w58],[w21,w4,w6,w5,w180,w58],[w4,w6,w196,w5,w34,w18,w58],[w33,w149,w4,w6,w5,w18,w58],[w4,w6,w114,w5,w34,w18,w58],[w4,w114,w5,w34,w18,w58],[w4,w116,w5,w34,w18,w58],[w4,w6,w5,w650,w18,w58],[w294,w33,w4,w6,w5,w18,w58],[w32,w6,w5,w34,w18,w58],[w33,w4,w5,w89,w18,w58],[w4,w6,w5,w180,w89,w18,w58],[w4,w6,w5,w34,w154,w18,w58],[w490,w6,w5,w34,w18,w58],[w4,w6,w5,w296,w34,w18,w58],[w622,w33,w4,w5,w18,w58],[w622,w4,w6,w5,w180,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_31 : LevelN true s16_T 6 s16_d_6_31 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 393 [17906369151600008091,16374508672766432061,13824275075478839243,13248969752627248313,3737984410402675900,3737815333561581040,9843498856334103068,4890798207089895441,9302336424208488881,11212682407162666782,16761140120086724088,10525167491103622322,1368287651189716913,16112603699374688283,9739179621236572995,16102132145372544504,13277701903693154115,9806607877996329100,4465239529506463515,14705342984083284324,3806303649375912633,2500303820562281099,16181445221489519915,4463069627649338144,4646222198392105892,17383331276924718596,1953287925058044130,614255652811850759,13093283944692263763,12877283647621039285,7070690856470787282,12732433375316544294,5958461756898819568,12912014410512028469,16071952116482777648,4085549963357666115,6648402915315416074,6134150223026856458,11588955856003861259,6224168968916295435,47955491154960661]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_32 : List (List Nat) := [[w419,w4,w6,w5,w34,w18,w58],[w4,w420,w6,w5,w180,w18,w58],[w70,w4,w420,w6,w5,w18,w58],[w415,w4,w6,w5,w34,w18,w58],[w4,w6,w416,w5,w34,w18,w58],[w33,w4,w6,w5,w180,w18,w58],[w70,w33,w4,w6,w5,w18,w58],[w415,w4,w6,w5,w18,w58],[w33,w4,w6,w5,w18,w58,w651],[w33,w4,w6,w416,w5,w18,w58],[w4,w6,w416,w5,w18,w58],[w33,w4,w6,w5,w18,w58,w185],[w329,w33,w4,w6,w5,w18,w58],[w4,w6,w34,w92,w18,w58],[w174,w4,w6,w5,w34,w18,w58],[w174,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w34,w18,w58],[w4,w175,w6,w5,w180,w34,w18],[w4,w175,w6,w5,w180,w18],[w70,w4,w175,w6,w5,w34,w18],[w70,w4,w175,w6,w5,w18],[w4,w6,w5,w417,w34,w18,w58],[w4,w6,w5,w417,w18,w58],[w652,w6,w5,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_32 : LevelN true s16_T 6 s16_d_6_32 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 314 [16117859557709990432,16114060911689199955,6004388280705307219,16098981424116612596,5549655246394748979,5560714447729016314,17605660855007597780,13126772047431213885,11868315488857929376,12878741402698822330,14218953827070556738,8872722318223196084,12308883939747640629,12733552237068634965,11575248348331766850,4466359228861252128,816571334132048435,12727370122720949518,5815848113475411712,3843370869052421087,5816491136181947731,18157286961673100107,17520092652865057503,3621983793557266193,3737929876469920674,4467500131768217782,11593125949259938626,825071265964067723,4809124081390837555,2584926814169987891,528010830153729141,7233907211571758960,1655411371291321311,27267498253698015,382888824072242694,308783899433107558]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_33 : List (List Nat) := [[w4,w6,w5,w176,w34,w18,w58],[w4,w6,w5,w176,w18,w58],[w414,w4,w6,w5,w180,w34,w18],[w414,w4,w6,w5,w180,w18],[w111,w257,w6,w5,w34,w18,w58],[w111,w100,w6,w5,w34,w18,w58],[w100,w6,w5,w34,w18,w58],[w111,w4,w6,w5,w653,w18,w58],[w111,w4,w178,w6,w5,w18,w58],[w4,w178,w6,w5,w34,w18,w58],[w4,w178,w6,w5,w18,w58],[w111,w4,w6,w5,w34,w157,w58],[w111,w4,w159,w6,w5,w34,w58],[w262,w6,w5,w34,w18,w58],[w75,w4,w6,w5,w34,w18,w58],[w4,w6,w5,w180,w18,w185],[w4,w6,w5,w393,w18,w58],[w329,w4,w6,w5,w180,w18],[w4,w6,w5,w34,w418,w18,w58],[w4,w6,w5,w180,w418,w18,w58],[w4,w6,w5,w418,w18,w58],[w654,w4,w6,w5,w180,w18,w58],[w4,w6,w5,w180,w393,w18,w58],[w655,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_33 : LevelN true s16_T 6 s16_d_6_33 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 297 [16070410540718219104,4890753330799073555,13093570161004467029,5490978158841709572,12745351038725300227,12877554812022814904,4466062072910920226,1019610309906915237,3625303799887503585,1008054112152843147,11102463441391018711,1431950265425770150,7297054344785051130,4923760084648332043,6043616779955539445,17923401537004975018,18254179505098831165,13903190470125086013,17671547911969746955,17510600988296940491,12683893501643982349,12837025031525534472,6578352368626218240,1011624425069497179,17323766808551049990,3837914272384353341,18168610737046638826,6968936393882637373,13056827347332451083,3488777514702254930,6582938087389942581,4900066135180068171]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_34 : List (List Nat) := [[w4,w6,w179,w5,w34,w18,w58],[w4,w6,w5,w180,w18,w58],[w4,w6,w179,w5,w18,w58],[w4,w6,w656,w5,w18,w58],[w4,w6,w5,w224,w18,w58],[w4,w6,w224,w18,w58],[w2,w490,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w430],[w2,w4,w6,w5,w431,w18,w58],[w2,w4,w6,w5,w431,w18],[w434,w4,w73,w5,w18,w58],[w434,w4,w6,w5,w18,w58,w59],[w434,w4,w6,w5,w77,w18,w58],[w434,w2,w6,w5,w56,w58],[w103,w434,w2,w4,w6,w18,w58],[w2,w4,w6,w73,w5,w41,w58],[w4,w6,w73,w5,w41,w58],[w2,w4,w6,w73,w5,w43,w58],[w4,w6,w73,w5,w43,w58],[w390,w4,w6,w73,w5,w18,w58],[w4,w6,w73,w5,w18,w58,w59],[w292,w4,w6,w73,w5,w18,w58],[w4,w6,w73,w5,w77,w18,w58],[w2,w10,w4,w6,w73,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_34 : LevelN true s16_T 6 s16_d_6_34 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 484 [5704711893151899442,5065164054430721330,434046118600575110,3099324590751173390,2584979590715423147,27272473095455869,5430034017498647414,4071342381446612267,13045533229521612979,6931895614405195188,13045608753968743524,5425583137113703170,2175350790434435931,13390046358484935424,4179518450902626480,13070290792678024075,11033268596989711956,13496174900210471094,815346992225717003,306375664026192752,13371860056192057520,13016869937631768576,18017571966230928128,821412086097335869,5814348758508112729,4296632385558065333,835764330628520715,13373548906052368651,795935806961267136,16193365222113538233,17984376773432196596,7196547961469484867,7196647183155084795,11038087099383328957,2755633122642222860,11225651146865762201,13889899762423730702,5498039991007232544,12731870512701966001,1274968476598694129,18139287502866840603,13524647306021766973,16112642684693689781,827614763004969843,12797280756204059403,824430377693887251,4464602009117855518,8625713888757494119,12734055350005528503,8140197450516741616,14804422446928327647,18038073530802700977,13872176589319173949,2029716819482210551,4052659852710937567,421519417307]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_35 : List (List Nat) := [[w2,w4,w6,w73,w5,w56,w58],[w2,w6,w73,w5,w56,w58],[w2,w21,w4,w6,w73,w5,w58],[w2,w4,w6,w73,w89,w18,w58],[w2,w4,w73,w89,w18,w58],[w2,w15,w4,w6,w73,w18,w58],[w2,w4,w175,w73,w5,w18,w58],[w2,w111,w4,w73,w5,w18,w58],[w2,w4,w6,w73,w439,w18,w58],[w2,w4,w6,w184,w5,w18,w58],[w2,w437,w4,w6,w5,w18,w58],[w2,w4,w6,w73,w18,w58,w185],[w103,w2,w4,w6,w73,w18,w58],[w300,w4,w6,w73,w5,w18,w58],[w4,w6,w73,w5,w56,w58],[w21,w4,w6,w73,w5,w58],[w149,w4,w6,w73,w5,w18,w58],[w4,w6,w73,w5,w18,w58,w129],[w294,w4,w6,w73,w5,w18,w58],[w201,w4,w6,w73,w5,w18,w58],[w4,w73,w5,w89,w18,w58],[w622,w4,w73,w5,w18,w58],[w4,w175,w73,w5,w18,w58],[w111,w4,w73,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_35 : LevelN true s16_T 6 s16_d_6_35 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 363 [17877066850800442265,17360191000361992253,4465255825253630013,17471782896481329079,16111695771807680573,1259926575434898051,17994621060710601084,16703433063853250621,14203239523193829777,801842010393165297,12835466143856462620,1612896163411468464,8948852537380876465,17686725383811304203,16075385517634197565,12723376894687180403,4466308449749712368,6060719833642759824,4466136233825956831,4467411509579221960,15581881527508892471,8349523342146133771,2971811171473571327,16089459275079433712,8973208917055071635,13190898519734588383,1711856710663824050,16103870577081305112,8970082600374630035,8942039555313800159,4465172331088272219,17503183412280458425,1736578882984152944,2203350766854482328,16138998873803174280,17412006199299903651,10655243006482556733,4738546249509286342,16070830821253969451,4052659330024126355,3108062135674099163,797507346085138613,12732700749864885006,4463314297172200336,16092937143200142682,14313529355710363795,3110610803250557105,1021079331484720964,3101585048805327033,16806863797918964766,13420158046366250027]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_36 : List (List Nat) := [[w4,w6,w184,w73,w5,w18,w58],[w4,w6,w184,w5,w18,w58],[w444,w4,w6,w73,w5,w18,w58],[w437,w4,w6,w5,w18,w58],[w4,w6,w73,w5,w18,w58,w185],[w4,w6,w73,w18,w58,w185],[w103,w4,w6,w73,w18,w58],[w329,w4,w6,w73,w5,w18,w58],[w2,w32,w6,w5,w18,w58],[w2,w4,w6,w5,w130,w18,w58],[w283,w4,w76,w5,w18,w58],[w283,w4,w6,w5,w41,w58],[w283,w4,w6,w5,w43,w58],[w283,w4,w6,w5,w18,w58,w59],[w283,w4,w6,w5,w77,w18,w58],[w283,w2,w6,w5,w56,w58],[w283,w2,w15,w4,w6,w18,w58],[w103,w283,w2,w4,w6,w18,w58],[w2,w4,w76,w6,w5,w41,w58],[w2,w4,w76,w6,w5,w43,w58],[w390,w4,w76,w6,w5,w18,w58],[w4,w76,w6,w5,w18,w58,w59],[w292,w4,w76,w6,w5,w18,w58],[w4,w76,w6,w5,w77,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_36 : LevelN true s16_T 6 s16_d_6_36 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 347 [3160341930968812316,13444334848677920250,6530424356129286999,11682089651194410165,13190898867790324703,7395819264237579074,16553626299231003322,12086416613822909344,4662315645666443450,16097591835949380276,11808168894042864787,3115912272064167416,12961160982049316778,7347674807790157301,5479260031044207071,4466343636228766831,842071837444537050,6968398380565465611,7608747867134176011,13524521582031628555,6391698157779075248,16072124111230271668,17420126815755745971,10572397896383833661,835905080744545035,8938397025592871708,16072110167750807051,854570174305442227,800439027784282297,4463271309063322487,16124643634220056539,7196606235590835891,8939245865695427803,11507787611392565033,4466375565300857243,15864469813872634299,17776002626230166236,1207461541349952573,12961321018072002411,12771016332002446797,12793525990814609648,4464107028163870192,4340893961970191148,6646737747182024005,16111414344741043701,4463260793006938051,4465893320551489420,847767023168386460]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_37 : List (List Nat) := [[w2,w10,w4,w76,w6,w18,w58],[w2,w4,w76,w6,w5,w56,w58],[w2,w76,w6,w5,w56,w58],[w2,w21,w4,w76,w6,w5,w58],[w2,w446,w4,w6,w5,w18,w58],[w2,w4,w76,w89,w18,w58],[w2,w111,w4,w76,w5,w18,w58],[w2,w4,w76,w6,w18,w58,w185],[w103,w2,w4,w76,w6,w18,w58],[w390,w4,w6,w5,w41,w58],[w2,w4,w6,w5,w41,w58,w59],[w4,w6,w5,w41,w58,w59],[w292,w4,w6,w5,w41,w58],[w2,w4,w6,w5,w77,w41,w58],[w4,w6,w5,w77,w41,w58],[w2,w4,w6,w89,w41,w58],[w2,w4,w175,w6,w5,w41,w58],[w2,w4,w6,w5,w41,w58,w202],[w414,w2,w4,w6,w5,w41,w58],[w2,w111,w4,w6,w5,w41,w58],[w2,w4,w6,w41,w58,w185],[w390,w4,w6,w5,w43,w58],[w2,w4,w6,w5,w43,w58,w59],[w2,w4,w6,w5,w43,w77,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_37 : LevelN true s16_T 6 s16_d_6_37 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 397 [4465630725544920031,8944578904723653084,8213356118963636668,16081296521416663037,14417198827680929987,17994620270196207899,14682312294897876029,16122250174347856859,10072612213499876051,14114064747120226337,13818133732727128995,14114011900502870816,15267127010887082164,12876319860722876960,836196044923335601,15835745955299316703,15266988598041067001,13174118963428156148,4463552165780864509,15039695149617318781,795860329131915676,3544783118416976845,1989814753139676127,807263339043298203,6587458998787715339,16122110345039384075,12745382322190204115,11172154808425332219,1426808800892619707,16076612051831697675,18434323128113020627,3517647638724939325,12731908022717894093,1998385132778927542,12804632804787794353,3508903037875720369,4463360929481756851,4463547596493492542,13578828363209575262,13380405409628254475,4463543369111322096,13239194270994996094,17542610214262272185,16420015655880431421,4463380298155997488,3332084147157666631,12912015973909476107,12555455981833547952,12735022919236760033,8866423549694369971,8894813462651837369,13605568777752349595,2840]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_38 : List (List Nat) := [[w4,w6,w5,w43,w77,w58],[w2,w4,w6,w43,w89,w58],[w2,w15,w4,w6,w43,w58],[w2,w4,w175,w6,w5,w43,w58],[w2,w4,w6,w5,w43,w58,w202],[w414,w2,w4,w6,w5,w43,w58],[w2,w111,w4,w6,w5,w43,w58],[w2,w4,w6,w43,w58,w185],[w103,w2,w4,w6,w43,w58],[w2,w4,w6,w194,w5,w18,w58],[w2,w4,w6,w393,w18,w58],[w390,w4,w6,w5,w18,w59],[w390,w4,w6,w5,w77,w18],[w390,w2,w6,w5,w56,w58],[w390,w2,w15,w4,w6,w18,w58],[w103,w390,w2,w4,w6,w18,w58],[w390,w4,w6,w194,w5,w18,w58],[w4,w6,w194,w5,w18,w58],[w390,w4,w657,w6,w5,w18,w58],[w390,w4,w6,w393,w18,w58],[w390,w4,w6,w5,w457,w58],[w390,w4,w6,w5,w458,w58],[w390,w4,w6,w5,w56,w58],[w390,w21,w4,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_38 : LevelN true s16_T 6 s16_d_6_38 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 442 [16085619206590987213,12789059924578778339,13238243914589714360,1202663100089308336,10030555493211091889,2453918778750090043,822770854919877387,17167157794681088907,1242092726878712033,4464109438646006027,13957699179422354430,8578194272977359035,2251227039962035167,7723459991454658743,17847963183269780251,835619727941003069,8349411799544577521,10029718340465922231,12732574113120488203,822904238087552496,1725968356776734945,4465446432438687409,49736277410124251,16122391850653799467,12734759038118394099,12711023720968159328,459571718594277556,17572777025989376953,832952557195671228,53466909716295691,792646290188925881,5404332380288578016,14532902627469597098,18392127799608341147,13361215353550511321,13990087831581572601,7784103619596320998,14557805284987831519,16082439971199212198,17655520910439740420,11578959864178626637,11868592180740950874,5960519464533228117,12684986819553767866,351029644207136420,11072745903071304611,13419499855512572138,1988808287425641376,5617898763584865503,13517887858234153360,16121638611877022107,10500529894075243012,528981130130]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_39 : List (List Nat) := [[w390,w4,w6,w18,w58,w185],[w103,w390,w4,w6,w18,w58],[w2,w4,w6,w5,w56,w58,w59],[w2,w6,w5,w56,w58,w59],[w2,w21,w4,w6,w5,w58,w59],[w2,w4,w6,w89,w18,w58,w59],[w2,w111,w4,w6,w5,w18,w59],[w2,w391,w4,w6,w5,w18,w58],[w2,w4,w6,w18,w59,w185],[w4,w6,w5,w56,w58,w59],[w149,w4,w6,w5,w18,w59],[w4,w6,w89,w18,w58,w59],[w111,w4,w6,w5,w18,w59],[w391,w4,w6,w5,w18,w58],[w2,w262,w6,w5,w18,w58],[w2,w4,w6,w392,w5,w18,w58],[w2,w4,w392,w5,w18,w58],[w2,w4,w461,w5,w18,w58],[w2,w4,w6,w295,w18,w58],[w292,w4,w6,w5,w77,w18],[w292,w2,w6,w5,w56,w58],[w4,w6,w392,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_39 : LevelN true s16_T 6 s16_d_6_39 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 502 [2463645049683238656,351032328633426656,13880281001663405736,9331908953841129372,4467205653831479682,17572935327755836352,13383577551076432798,351170389148192249,12461545908329511358,11183548496421242898,13238218651966575423,16090303723172993065,16069049145926483762,4463261504458783748,13377834107569168343,17490397033390951920,1588525449328159805,862225954901385067,157349870944968734,16089380560959758094,1246924901805833250,11178301475535286647,12976242129011559927,4572067872161346553,10742456496338728371,5147918799106308352,17326156517660192803,1004309727012659533,17678340335505301444,10439497915236147120,10470296843436688457,17812103700636732148,4941348966245622093,13021892632296251398,1503963878864012372,13551062329168643188,6920731579669744384,12731676902502764057,16094223546690957490,13480645468517333971,4463263702661335808,13606464893660171132,5616000891162685616,11318917760156741825,5814645326563246265,4645193695867138059,11390975354194669572,5424132881237672121,13332449347476917003,16171018936831266299,3318049976181715088,835700164670792927,11083725898717798032,18010262089260916668,10485470216696684433,11212601537078622505,16080994833692339234,4932045083508052850,13021314249331208672,22621238709]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_40 : List (List Nat) := [[w4,w392,w5,w18,w58],[w292,w4,w6,w5,w56,w58],[w292,w4,w6,w89,w18,w58],[w2,w10,w4,w6,w77,w18,w58],[w2,w4,w6,w5,w77,w56,w58],[w2,w6,w5,w77,w56,w58],[w2,w21,w4,w6,w5,w77,w58],[w2,w4,w6,w77,w89,w18,w58],[w2,w15,w4,w6,w77,w18,w58],[w2,w4,w6,w5,w147,w18,w58],[w2,w4,w6,w5,w77,w18,w202],[w2,w111,w4,w6,w5,w77,w18],[w2,w4,w6,w77,w224,w18,w58],[w2,w4,w6,w224,w18,w58],[w103,w2,w4,w6,w77,w18,w58],[w2,w4,w6,w16,w77,w18,w58],[w2,w50,w4,w6,w77,w18,w58],[w2,w4,w6,w77,w18,w58,w185],[w2,w4,w6,w77,w18,w185],[w163,w4,w6,w5,w77,w18,w58],[w4,w6,w5,w77,w56,w58],[w21,w4,w6,w5,w77,w58],[w149,w4,w6,w5,w77,w18],[w294,w4,w6,w5,w77,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_40 : LevelN true s16_T 6 s16_d_6_40 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 407 [17830278927335207609,2193780914048676429,5618092607413318116,8246567794161016610,10564089540187650335,5910853507125813735,8481496683795712,7084810857230351291,9354044568223670130,14114235318745471361,2657013395425869304,973426204421627095,16129710217048154044,18168892132537793060,16081471189986431565,15066425376384089636,1787253337156802972,16072082966456753922,2543953294893379636,6468258865832218102,16126895480345919668,16420121208950929700,16072116416544702653,8867092837410140803,2179162443319652537,4849803688139602555,707262520461295627,3461579988154396208,10655247904178828163,15038476191419250867,16092291641755346864,2076559046167901748,16114063853500747115,12684446483144900132,2358209496766758384,5616235791230754747,8920857770831699859,16130501841276175882,9299117084138067058,3809794164891679611,5619424570541732283,14808065983496815059,13093848739612586701,1494306382539234517,17418120263076655435,1707221460383892557,11035991389303310264,12703142422398689024,538929556938728356,17501063253546295050,33498379522692173]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_41 : List (List Nat) := [[w4,w6,w5,w77,w89,w18,w58],[w622,w4,w6,w5,w77,w18,w58],[w4,w6,w5,w77,w147,w18,w58],[w4,w6,w5,w147,w18,w58],[w658,w4,w6,w5,w77,w18,w58],[w4,w6,w5,w77,w18,w202],[w111,w4,w6,w5,w77,w18],[w4,w6,w5,w77,w224,w18,w58],[w4,w6,w77,w224,w18,w58],[w103,w4,w6,w77,w18,w58],[w4,w6,w5,w77,w18,w185],[w4,w6,w77,w18,w58,w185],[w329,w4,w6,w5,w77,w18],[w2,w409,w4,w6,w18,w58],[w2,w4,w6,w8,w18,w58],[w2,w4,w6,w18,w58,w659],[w2,w10,w4,w175,w6,w18,w58],[w2,w111,w10,w4,w6,w18,w58],[w2,w4,w6,w5,w172,w58],[w2,w149,w6,w5,w56,w58],[w2,w6,w5,w56,w58,w129],[w294,w2,w6,w5,w56,w58],[w2,w201,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_41 : LevelN true s16_T 6 s16_d_6_41 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 478 [839370905983890399,6288396557571568323,17889668873740925450,5284743208268829773,13447824214904927275,16072046032857861618,5430034155894078020,15755175325009159514,11912180739392884217,11584469838461160944,6533954359147890958,16097885937302395482,806145339837365556,3809818788057938794,16116650531843385278,8911087866197617476,6918550061638894815,12252768798685769942,4962686070453046016,1008899633520708463,11839383598685020006,11664516883685613738,11971247629959995872,14114163051314931206,2656842960985599516,9295448414092402277,1614560135400776294,626393973661571249,1320925794755154434,16073116131322802190,1816676826704155476,15870114819315667307,7083592445986936856,17402321474487717369,4993922218907004989,2274732435500597522,11056641510218700933,13780437142571668703,2480476416090116505,9821539307244949100,13138371757448214732,12442469907918523337,10993710064707112577,6115753388809981465,5616711824448407961,8736412119992474097,13380927929871997065,3528741400516149801,16106974831370076943,9859028238221478740,9285389851044157457,584347635192]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_42 : List (List Nat) := [[w2,w4,w6,w89,w56,w58],[w2,w4,w175,w6,w5,w56,w58],[w2,w4,w6,w5,w56,w58,w202],[w414,w2,w4,w6,w5,w56,w58],[w2,w111,w4,w6,w5,w56,w58],[w2,w4,w6,w56,w58,w185],[w2,w6,w5,w172,w58],[w2,w6,w89,w56,w58],[w2,w175,w6,w5,w56,w58],[w2,w6,w5,w56,w58,w202],[w414,w2,w6,w5,w56,w58],[w2,w111,w6,w5,w56,w58],[w2,w6,w56,w58,w185],[w2,w21,w4,w6,w89,w58],[w2,w15,w21,w4,w6,w58],[w2,w21,w4,w175,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_42 : LevelN true s16_T 6 s16_d_6_42 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 476 [2890053235889019665,10308214070139891185,2893689065845192950,5616663070732593192,17442974954703413701,1986198345065035085,9910574698125104095,17855666487880829535,1431887730647352141,11057010945986959506,4466659768451279240,16120984481985067313,17515870588075358611,6218891722639397709,17371531513709852751,17357593341321201981,2733930337385247565,15370207924390097631,1015109675538088578,10845758145284165106,14492054752413533151,16250762003283763100,16126489311631763120,1973947802600741476,9502445946225453838,16078556697171311656,13856997815074361666,14289354024321961458,16077398629192884156,8421485514538753892,10655837178202377713,18143128566286808287,4466385023699543885,1853713766456229137,1999910231568413372,14535843799113647825,7885236180654413531,16112667791121847263,16112113053513521700,13575221155181738612,12824485633987296201,12398819753142103212,11176159328253714209,2002335588057741723,13380504223801537179,13384263645557100057,11221965097044884985,7902881032890465294,16129710209232664987,18209201042354993795,12848203509334255181,1751321947598330779,9574386849400560818,7268735840183778482,18211635209373994173,17503308061615016013,16117294233327578429,2518160895589166852,9749714720525251112,17462793267725708460,1694724998875453261,13466211821463854942,3102843496754688545,9808321579614712033,12961826255494127890,17361958789763088817,17418155678739972577,80465353021]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_43 : List (List Nat) := [[w2,w21,w4,w6,w5,w58,w202],[w414,w2,w21,w4,w6,w5,w58],[w2,w111,w21,w4,w6,w5,w58],[w2,w21,w4,w6,w58,w185],[w103,w2,w21,w4,w6,w58],[w2,w4,w6,w196,w5,w18,w58],[w2,w15,w149,w4,w6,w18,w58],[w103,w2,w149,w4,w6,w18,w58],[w2,w4,w6,w5,w277,w18,w58],[w2,w4,w6,w89,w18,w58,w129],[w2,w470,w4,w6,w5,w18,w58],[w2,w4,w6,w114,w5,w18,w58],[w2,w4,w114,w5,w18,w58],[w2,w4,w116,w5,w18,w58],[w2,w4,w6,w367,w5,w18,w58],[w2,w201,w4,w6,w89,w18,w58],[w2,w15,w201,w4,w6,w18,w58],[w2,w201,w4,w6,w18,w58,w185],[w103,w2,w201,w4,w6,w18,w58],[w2,w309,w6,w5,w18,w58],[w2,w4,w6,w5,w154,w18,w58],[w2,w32,w6,w89,w18,w58],[w2,w309,w6,w89,w18,w58],[w2,w4,w6,w89,w18,w58,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_43 : LevelN true s16_T 6 s16_d_6_43 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 354 [14433464480196065179,9574538288089731739,17892231341329782926,17849801521059641273,16081822866618190157,1015606256848482195,1266882734603798568,4129222000098205454,7862705111073427985,17024363242574674811,2616016428570047503,10727293275693470943,1900617234137919844,3904856770294606955,627782515871970015,12930711026358407344,15182401207289688416,4962763783113191602,12693488869106179987,678158923671863392,10440470349825813399,40733804729748976,9017753413337849,16265155316923309570,17787248821823109008,4335559203756811597,6970258167375596293,14217299663108639536,5616834081687728267,796468805950037849,4962698006252008115,859073798736327526,13372558765902258156,1036038748464091040,873945858232696331,13444616782056504075,3508499873144893664,13912202037591847091,14505514822843216062,18186907319637422165,393456]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_44 : List (List Nat) := [[w2,w111,w4,w6,w89,w18,w58],[w2,w4,w6,w314,w89,w58],[w315,w2,w4,w6,w89,w58],[w2,w4,w6,w154,w89,w18,w58],[w2,w4,w6,w18,w58,w471],[w82,w2,w4,w6,w89,w18,w58],[w82,w2,w4,w6,w18,w58],[w2,w660,w6,w5,w18,w58],[w2,w4,w6,w5,w296,w18,w58],[w2,w440,w4,w6,w18,w58],[w2,w4,w6,w18,w58,w321],[w2,w15,w111,w4,w6,w18,w58],[w2,w4,w6,w71,w5,w18,w58],[w4,w6,w71,w5,w18,w58],[w90,w4,w6,w5,w18,w58],[w2,w4,w6,w92,w18,w58],[w2,w4,w175,w6,w18,w58,w185],[w103,w2,w4,w175,w6,w18,w58],[w472,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w81,w18,w58],[w4,w6,w5,w81,w18,w58],[w2,w450,w4,w6,w5,w18,w58],[w450,w4,w6,w5,w18,w58],[w661,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_44 : LevelN true s16_T 6 s16_d_6_44 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 497 [5617700534556202207,1008072803680125689,12731871520622960520,12950295035805491377,1895447755318079731,10019255355289153762,1084006649588464395,1779119632315101375,12804632804787794353,807000999078219249,813548391532268305,190522277310172044,13484625007996874928,7867208213070968031,16069617878303442608,17362068017970543508,217761434866787551,17362753010841071718,3985121689297874955,795533977421152015,11808175880106030419,266198411182471765,4467434349953858746,4841591780798732,17361641986725900769,17361905580237665101,7867208532170375936,5618421814541781761,17844633256266237338,17711367726039018061,16140406240841785661,16096214667376342132,6290949438777979732,2020799798240473391,5428275934628017438,7130939442655353691,817697908303176927,813756300969839403,11071055471225540187,13887296354687621387,13042699733522496433,3523234427410706880,12745662706322967307,12912016025140310960,12733472918040722208,854080800020281526,13033284615621092319,16134794315525219056,3121011904613318564,12731928693684833114,13515548819828245684,4464226119093679327,28049975891189614,16102635798093841990,5619512530378292084,13033142446474350809,5785818593947944498,3891659694246065413,3122777315933645590,6573933794481427723,17312968041691406094,3315141965017720397,16550927298783654581,2691896601522352]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_45 : List (List Nat) := [[w2,w600,w6,w5,w18,w58],[w2,w652,w6,w5,w18,w58],[w2,w4,w6,w473,w18,w58],[w2,w219,w4,w6,w5,w18,w58],[w111,w219,w4,w6,w5,w18,w58],[w219,w4,w6,w5,w18,w58],[w478,w111,w4,w6,w5,w18,w58],[w478,w4,w6,w5,w18,w58],[w2,w111,w257,w6,w5,w18,w58],[w2,w257,w6,w5,w18,w58],[w2,w111,w100,w6,w5,w18,w58],[w2,w100,w6,w5,w18,w58],[w2,w111,w4,w6,w158,w18,w58],[w2,w4,w6,w158,w18,w58],[w2,w111,w4,w398,w6,w18,w58],[w2,w111,w4,w6,w5,w157,w58],[w2,w111,w4,w159,w6,w5,w58],[w2,w111,w4,w6,w18,w58,w185],[w103,w2,w111,w4,w6,w18,w58],[w2,w401,w6,w5,w18,w58],[w2,w75,w4,w6,w5,w18,w58],[w4,w6,w224,w18,w58,w185],[w2,w262,w6,w18,w58,w185],[w2,w401,w6,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_45 : LevelN true s16_T 6 s16_d_6_45 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 448 [9656672289416238336,1033013378741469409,16255190231375975766,6125755662969340560,5619280673954335499,16420018717005849303,5617872625616240120,6083041439390829559,3703441405602252571,13033151632707024054,16088632434636403896,17796155209153380228,845440114191965012,5407428218781436761,4662715774892137227,12224140527441105076,4302309470886273722,16369224810340797323,16105120233981388976,18281482200397250452,13033175028289170253,7596642130581016063,12221248942657157482,11880259482559288985,13448809374888513019,13025781637136120482,795777085406203387,11578959198564692794,13483974306076378335,13165942415919514847,5619283832675673702,17705021967992687611,5618154436933884749,12775671939433708161,14186246152447306934,1280393984979184501,12267236554201590715,17416791653516791290,12252972940900911181,4345409268282532831,276423754526799537,797561021603793075,14029470092541010144,12685355117013566197,4463264043542929596,63253550477647179,13563612761885198,1013884963693202278,14186070243740155938,2387752983536025098,528574342758929]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_46 : List (List Nat) := [[w2,w4,w213,w6,w18,w58,w185],[w2,w75,w4,w6,w18,w58,w185],[w2,w75,w4,w6,w18,w58],[w2,w4,w6,w341,w58,w185],[w342,w2,w4,w6,w58,w185],[w2,w453,w4,w6,w18,w58],[w2,w4,w6,w168,w18,w58],[w21,w4,w6,w8,w5,w58],[w4,w6,w662,w8,w5,w58],[w4,w6,w663,w8,w5,w18,w58],[w4,w6,w663,w5,w18,w58],[w664,w4,w6,w5,w18,w58],[w469,w4,w6,w5,w18,w58],[w21,w4,w665,w6,w5,w58],[w10,w21,w4,w175,w6,w5,w58],[w111,w10,w21,w4,w6,w5,w58],[w10,w4,w6,w196,w5,w18,w58],[w4,w6,w666,w5,w18,w58],[w10,w4,w6,w92,w18,w58],[w111,w486,w4,w6,w5,w18,w58],[w486,w4,w6,w5,w18,w58],[w111,w10,w4,w159,w6,w5,w58],[w294,w149,w6,w5,w56,w58],[w149,w4,w6,w196,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_46 : LevelN true s16_T 6 s16_d_6_46 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 431 [16113064994647360735,12961260975220979076,7515936877592657396,15874608953103598815,257795878423545055,11402539022391262704,4122164755646772191,8277485231996841987,18210169715020942845,16192045805924784461,10018451847389425664,14186058322126175154,15874608170900434954,1264106186841567713,220114187713950687,2189064724782526467,17695732990055759345,2976300877432823117,10655355356245647206,18135854128463429109,4417454209165686573,16068862601203675617,5442618841669244116,1434422986236724408,3726872944425262616,8871552186883707707,13815372157341150071,456641093631693663,13093570187038186090,11868674280452759716,1018570687192370779,6582938156126212922,2688069170567210315,16738618336136398795,2427764422394823094,13052197380952236561,7281793060401447522,6578434307300599397,2669227642312832434,10529943947804942416,10608912053944327721,5430034155016967237,16098998684953499237,2237854400643835604,5618389757114273269,9286186829184838029,11334981616596737913,2201]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_47 : List (List Nat) := [[w4,w6,w196,w5,w56,w58],[w487,w149,w4,w6,w5,w56,w58],[w4,w6,w5,w393,w56,w58],[w394,w149,w4,w6,w5,w58],[w394,w4,w6,w5,w58],[w149,w6,w5,w56,w58,w129],[w149,w4,w175,w6,w5,w56,w58],[w149,w4,w6,w5,w56,w58,w202],[w414,w149,w4,w6,w5,w56,w58],[w111,w149,w4,w6,w5,w56,w58],[w4,w6,w5,w89,w56,w58,w129],[w622,w4,w6,w5,w56,w58,w129],[w4,w175,w6,w5,w56,w58,w129],[w111,w4,w6,w5,w56,w58,w129],[w470,w4,w6,w5,w56,w58],[w667,w4,w6,w5,w56,w58],[w294,w4,w6,w114,w5,w56,w58],[w294,w4,w114,w5,w56,w58],[w4,w6,w114,w5,w56,w58],[w4,w114,w5,w56,w58],[w294,w4,w116,w6,w5,w56,w58],[w294,w4,w116,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_47 : LevelN true s16_T 6 s16_d_6_47 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 456 [1129644814757351929,6115819290842072961,15339186998351986933,14793748697333246360,6582926684735788255,17950089372543514503,17479193095054159181,11221599348214841149,11096110757381368866,1263078668715344492,16683717262301382344,10565115832681422736,9761712893593194114,1040587075024866183,14738162304093358473,16275935720876002338,17874309668167858615,9405656833451826765,2003343139348907806,10584830725386795399,10902737477726785016,15339082544823409544,7299770617985724861,16106812764324699640,5618115525695014884,17888855055802047390,5618729701317787213,17171654216727361502,1306394118515057887,1962303851852618632,8613263264960748407,12869910119568187880,9403928443421920897,9761703592104722958,17506862959078274936,8192598437816535493,14264997840275993202,13363819034485618985,5619669760834382746,13453898821066155909,2457082445557528026,15111971167616218577,16230395378467049957,13454355514751536633,5617636605664277033,15175764986402142031,12348156996198300085,17644947161595893023,15339145548520814981,16101057468162170743,10563632144105470592,12109601723206046183,7]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_48 : List (List Nat) := [[w4,w116,w5,w56,w58],[w4,w6,w5,w295,w56,w58],[w294,w4,w6,w5,w117,w58],[w4,w6,w5,w117,w58],[w294,w201,w6,w5,w56,w58],[w294,w4,w175,w6,w5,w56,w58],[w294,w111,w4,w6,w5,w56,w58],[w4,w6,w367,w5,w56,w58],[w4,w6,w5,w224,w56,w58],[w4,w6,w224,w56,w58],[w201,w4,w6,w5,w89,w56,w58],[w622,w201,w4,w6,w5,w56,w58],[w201,w4,w175,w6,w5,w56,w58],[w201,w4,w6,w5,w56,w58,w202],[w414,w201,w4,w6,w5,w56,w58],[w111,w201,w4,w6,w5,w56,w58],[w201,w4,w6,w5,w56,w58,w185],[w329,w201,w4,w6,w5,w56,w58],[w32,w4,w6,w5,w56,w58],[w4,w6,w5,w89,w56,w58,w202],[w111,w4,w6,w5,w89,w56,w58],[w4,w6,w89,w56,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_48 : LevelN true s16_T 6 s16_d_6_48 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 458 [6115781726689639963,18426328156577261354,11190912324361486157,1004779593324933751,1304338884184937199,8768985781103980841,9804999787747420599,17506863356233617905,8020336943486680909,3011484181340890919,10995646205999417465,9841693897164101784,10326181897560504455,2861957813028648159,16749466985761845915,16082619144776579184,10012873125046892532,16077436353745575720,4582547978074324964,8870847709223820073,16731151203623106697,17359324110108766450,17645067390924926797,8615659158420660766,1788577704845647497,12741282382611554696,15135822710671612705,14809442753090126368,2656946258397006097,2307496176298974861,16077953963274558962,16106286098776191749,3809814998824224261,6771206098574773550,17906415456762194800,1117378716952465501,1086141970025668483,17419348172815798147,16139722791640113245,16492070992490847749,17908333355685928435,9879641613852934493,17644858552538455544,7787475595392053694,10486686011987154143,10439793194338261889,10795655026850863896,11036522303303573367,1012221453340113164,6769496373574001887,1306450123196144481,18258964535986688625,12780646289391718749,2457595069530772194,2508889761683430897,1576014545907986971,7710]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_49 : List (List Nat) := [[w4,w6,w5,w57,w89,w58],[w4,w6,w5,w57,w58],[w4,w6,w5,w154,w89,w56,w58],[w4,w6,w5,w154,w56,w58],[w4,w6,w5,w56,w58,w471],[w82,w4,w6,w5,w89,w56,w58],[w82,w4,w6,w5,w56,w58],[w161,w4,w6,w5,w56,w58],[w490,w4,w6,w5,w56,w58],[w4,w6,w5,w56,w58,w498],[w4,w6,w5,w296,w56,w58],[w6,w231,w5,w56,w58],[w297,w4,w6,w5,w56,w58],[w297,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_49 : LevelN true s16_T 6 s16_d_6_49 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 405 [16315185085853864226,2427916404692988177,170559479387369697,9430286018648863154,2262178234212757012,17459161571259473394,1275048179690270285,10474794072686926670,17357367048083190497,16087524117814649437,1956292727969543461,14479686397958420257,8241016258427192031,13238492036948418456,6770904612683756071,13817355515924165025,3444433338302980337,18306889359874702863,16103032884615570144,2493710168119282469,6611950521357414903,16132159609755104695,9738984648081351284,13093959846631380888,13786890218709177077,12780643388545781241,2992808884654911387,2729123241362842267,14637485743701626669,2369205152337566478,16311465525460548377,5616467818009704731,16072917958625704334,13292507282537945861,1662515327100088545,17723764288907866546,16076508756737510171,1216448476483549668,13093566870277173778,16263034945413219041,1046163874255937153,1364931394282186827,9842365314468296159,9888527347460673051,2169335280771502328,17995906893318138153,10439819403051389021,12804410275158777330,13043233331471159731,16263080935768985569,3]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_50 : List (List Nat) := [[w4,w6,w5,w92,w56,w58],[w4,w6,w92,w56,w58],[w4,w175,w5,w56,w58,w202],[w4,w175,w6,w5,w56,w58,w185],[w329,w4,w175,w6,w5,w56,w58],[w236,w4,w6,w5,w56,w58,w202],[w236,w4,w6,w5,w56,w58],[w236,w6,w5,w56,w58,w202],[w236,w6,w5,w56,w58],[w227,w4,w6,w5,w56,w58,w202],[w227,w6,w5,w56,w58,w202],[w227,w6,w5,w56,w58],[w111,w4,w6,w5,w56,w58,w202],[w111,w4,w5,w56,w58,w202],[w625,w4,w6,w5,w56,w58],[w652,w4,w6,w5,w56,w58],[w4,w6,w5,w473,w56,w58],[w4,w6,w5,w177,w58],[w414,w111,w4,w5,w56,w58],[w150,w111,w4,w6,w5,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_50 : LevelN true s16_T 6 s16_d_6_50 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 457 [5616590390976979378,13287674929910157943,14050173223561322931,6564941226719687215,12618553034990885723,6769564852850581949,3234955768200540771,1978027993456313823,14024875487335560671,9201390169207216943,6770910736412128735,16078191378581625763,1953352079648041076,13916724684922663201,4681623493630457983,12652994548614111625,16102505511027810206,13380492533349547781,1041773556764899193,2844499320252478943,17975855092612428047,11400263400320249165,423188354233365727,8439497284973111743,17481602729491258871,17830048965198322448,6771614984283688720,6771637328880040131,1115826041581706004,6770920550667071729,17993984651355462452,9761684564794102877,12891699472463421262,5863116832408014468,10618910742671897359,12963669105487241079,13350321978516027257,1977557724570017265,8194048439789502687,5034877812937038667,1044624969189685683,3004350112852139922,2456557033820465009,8771639295895777911,8650976806401769911,2441428081158331271,16264601176143879966,12805829073552087824,17992973088598373813,16084128860502721085,17633691172532239988,8566321574225333837,12806468748741555995,6772083290669168497,2000827427129371555,15339121456134601143,16455587901780286973,33827571617489913]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_51 : List (List Nat) := [[w111,w4,w257,w6,w5,w56,w58],[w505,w111,w4,w6,w5,w56,w58],[w111,w100,w4,w6,w5,w56,w58],[w100,w4,w6,w5,w56,w58],[w111,w4,w6,w5,w158,w56,w58],[w4,w6,w5,w158,w56,w58],[w161,w111,w4,w6,w5,w56,w58],[w111,w4,w74,w6,w5,w58],[w4,w74,w6,w5,w58],[w111,w4,w6,w5,w56,w58,w185],[w329,w111,w4,w6,w5,w56,w58],[w262,w4,w6,w5,w56,w58],[w4,w213,w6,w5,w56,w58,w185],[w75,w4,w6,w5,w56,w58,w185],[w75,w4,w6,w5,w56,w58],[w329,w4,w6,w56,w58,w185],[w4,w6,w5,w78,w58,w185],[w4,w6,w5,w78,w58],[w299,w4,w6,w5,w56,w58],[w4,w6,w668,w5,w56,w58],[w149,w4,w6,w5,w117,w58],[w21,w149,w4,w6,w196,w5,w58],[w21,w4,w6,w196,w5,w58],[w487,w21,w149,w4,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_51 : LevelN true s16_T 6 s16_d_6_51 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 497 [8840660487102154207,1539666975307275035,9391658397048052683,2244303315669308895,16787081545503825402,10489473520484849817,17950090391745067551,1251430947414514170,14632982035826682399,5617081685556680159,17397910224048326936,6583078673170768386,1989215257174806962,18211627399315346911,16070354196311799133,16094487497280451413,17678281977773292101,2015322410937185629,12863652602767246047,5034773301188213457,6770238818802294268,17491712610477608948,4466648902184665901,9574466225807024050,5620181033015966899,10763034463028240335,14678741890247936795,13264753584792997403,1953317994603068593,15374722588737522605,17619453918916243745,2430168203769144669,17680553482510524177,17978677637753737657,14009691433717643309,1321892192517486278,12831231864454193199,3397506286255361521,6558069136129886352,16090219836519493467,16126095375868935298,2458405708386236292,6770913650170270363,8248211110891872566,2764637812687835687,2167187856050676001,9430299102448509275,1838839839443594781,17830396850449309170,16072817199417471325,6770992574944376165,16277519745705959302,16228261613614292466,13140934603186485651,16109931219815963545,11036494327454374404,13339551194236557599,13302377160466471833,1853708308846528953,1689302151923364135,8618677998024597403,2966155120898104825,13292242872874584968,1099144088590344071,1102116322370617588,1709030475331828120,13719617584871473442,145]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_52 : List (List Nat) := [[w21,w4,w6,w5,w393,w58],[w21,w149,w4,w14,w6,w5,w58],[w15,w21,w149,w4,w6,w5,w58],[w21,w4,w6,w5,w89,w58,w129],[w622,w21,w4,w6,w5,w58,w129],[w470,w21,w4,w6,w5,w58],[w667,w21,w4,w6,w5,w58],[w21,w4,w6,w114,w5,w58],[w21,w4,w114,w5,w58],[w21,w4,w116,w5,w58],[w21,w4,w6,w5,w295,w58],[w21,w4,w6,w367,w5,w58],[w21,w4,w6,w5,w224,w58],[w21,w4,w6,w224,w58],[w21,w526,w4,w6,w58],[w21,w201,w4,w14,w6,w5,w58],[w21,w201,w4,w6,w5,w89,w58],[w622,w21,w201,w4,w6,w5,w58],[w15,w21,w201,w4,w6,w5,w58],[w31,w21,w4,w6,w5,w58],[w669,w21,w4,w6,w5,w58],[w121,w4,w6,w5,w89,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_52 : LevelN true s16_T 6 s16_d_6_52 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 367 [8762796177847165627,16076480400760709489,17409650725276455029,10459431951811549021,2393485047230750619,1970146678115956191,13292196130821889928,16650407324740270209,1765775066558570113,4504012049486105627,5437166257399823554,3226680254860471191,1042731825671077058,8255831189162157917,11417108736551078942,12819260120860670747,8245655183379641265,2427881165983282359,5412906223561853979,8868187430481462456,2399034008273848695,17449326359057866369,9846942402925533021,18007802641013338747,16078632826171864925,2861966163405421941,6812223707447111439,1794506268275952763,6771434022717912543,9646455718725292552,1331790173123246210,4474737307576458737,16247711549099837467,1422985610344378800,8582621230327884619,7762831444047946011,12949505117126343611,9646468181524919222,695294847639029]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_53 : List (List Nat) := [[w121,w4,w6,w5,w58],[w21,w32,w4,w6,w5,w58],[w21,w4,w6,w5,w89,w58,w202],[w111,w21,w4,w6,w5,w89,w58],[w21,w4,w6,w89,w58,w185],[w103,w21,w4,w6,w89,w58],[w21,w4,w6,w5,w154,w89,w58],[w21,w4,w6,w5,w154,w58],[w82,w21,w4,w6,w5,w89,w58],[w161,w21,w4,w6,w5,w58],[w21,w490,w4,w6,w5,w58],[w21,w4,w6,w5,w296,w58],[w21,w300,w4,w6,w5,w58],[w21,w4,w6,w624,w5,w58],[w15,w111,w21,w4,w6,w5,w58],[w15,w21,w4,w6,w58,w185],[w297,w21,w4,w6,w5,w58],[w21,w4,w6,w5,w92,w58],[w21,w4,w6,w92,w58],[w670,w21,w4,w6,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_53 : LevelN true s16_T 6 s16_d_6_53 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 461 [7762863415768759218,16121629228255130126,2720052257784314245,16079735399047683899,7726812125286310773,7762057259160821563,8011206506794474994,10439792599547867030,11887668444886940440,16743805244822622873,8178402641716993527,8153504508246613793,2502799701632058847,6769678947956159163,8872684047392039449,1255115757599210274,7714984098215828242,17780167751944757038,1255692850111182893,2482068019285528187,17359041989827235707,8225992466099065117,13237118875778019697,12758178464307837715,12847405412707694513,10991399151643221499,13236610074669886658,10489461959962465505,13340701906664389495,16407936931074257843,13075602874946025712,12745769762617235223,10511834123555705265,3011801625701350263,8689861183914946785,8889568765529565132,7730813553868894689,8868170482266248671,7592502452250811585,16262799184485651935,9840807290204621170,8904656273704622971,4272573865306823451,2171775748379130699,1663863575478503817,2384571000768109339,16081856307530505755,4290791014519781781,12805900538510195483,2860825573649002931,12805394759621356303,12805911653160956851,242099]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_54 : List (List Nat) := [[w21,w236,w4,w6,w5,w58],[w625,w21,w4,w6,w5,w58],[w421,w4,w6,w5,w58],[w21,w652,w4,w6,w5,w58],[w21,w4,w6,w5,w473,w58],[w111,w151,w4,w6,w5,w58],[w151,w4,w6,w5,w58],[w111,w21,w4,w257,w6,w5,w58],[w111,w21,w100,w4,w6,w5,w58],[w21,w100,w4,w6,w5,w58],[w111,w21,w4,w6,w5,w158,w58],[w21,w4,w6,w5,w158,w58],[w111,w21,w4,w398,w6,w5,w58],[w163,w21,w4,w6,w5,w58],[w21,w4,w6,w5,w164,w58],[w4,w303,w6,w5,w58],[w21,w262,w4,w6,w5,w58],[w75,w21,w4,w6,w5,w58],[w21,w304,w4,w6,w5,w58],[w21,w4,w6,w168,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_54 : LevelN true s16_T 6 s16_d_6_54 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 449 [17903797507246382999,2440818472945551744,10991399341313698194,2842459071132544193,12806802870384060364,9574446365837210547,16661941187059285198,1983865834232197558,16686429374411970849,9881588862992413104,8579892828288457609,16103651113646208881,17851307810064595861,17996237992883902813,13411573952258189613,4286151108402198453,8933274654501887867,8222996920964692855,17500769546509824735,6723294340928781818,17559699733125756795,13220237205885897053,12353859245423812087,17850453696733639607,16113052273004237917,9875964627455637217,11027619196675234081,1331864588357450130,2174029923004129979,2481889498300057993,7771345924643861115,13333572939453397778,3312694495950741009,13165905041744793945,10583373491106789044,17429347801616652438,6590837147001401776,2480226850237980146,7719616021949966187,10899359781885482463,1810758837546720119,17471594466006106392,8617788844190431581,13796499245250318881,1823391544219610620,13342580138758469410,8579800872340954641,17819464681215430162,16135255573286304349,2167239531606613138,510779767]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_55 : List (List Nat) := [[w21,w299,w4,w6,w5,w58],[w21,w4,w6,w668,w5,w58],[w149,w4,w6,w114,w5,w18,w58],[w149,w4,w114,w5,w18,w58],[w149,w4,w116,w5,w18,w58],[w294,w4,w6,w196,w5,w18,w58],[w294,w201,w149,w6,w5,w18],[w294,w149,w6,w196,w5,w18,w58],[w294,w487,w149,w6,w5,w18,w58],[w294,w149,w6,w5,w521,w58],[w297,w149,w6,w5,w18,w58],[w149,w4,w6,w522,w18,w58],[w671,w149,w4,w6,w18,w58],[w672,w4,w196,w5,w18,w58],[w673,w4,w6,w196,w5,w18,w58],[w4,w6,w196,w5,w393,w18,w58],[w390,w4,w6,w196,w5,w18,w58],[w535,w4,w6,w196,w5,w18,w58],[w149,w4,w6,w196,w5,w521,w58],[w4,w6,w196,w5,w521,w58],[w532,w149,w4,w6,w196,w5,w58],[w532,w4,w6,w196,w5,w58],[w201,w149,w4,w6,w196,w5,w18],[w201,w4,w6,w196,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_55 : LevelN true s16_T 6 s16_d_6_55 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 358 [16830507081787015391,11054751544965566896,13371777186339568411,16129657431664872487,9932704322955820416,8579769708867347081,4203315490658766017,3110743016821618525,5268778182883803807,5156872781695626745,8194184202222683406,9029145025956301086,6168853173576459383,3786768574219292468,6769674638624810036,8817471820454667642,10755920098628172330,11592751792921396270,12152365033415408414,11592751679099610458,467000671416761147,11592730214995922438,11099861118108724075,6769660819289038330,6771657617058294410,793400729408901050,17586497574891049136,2477178955678146432,16825713991835049766,11952413721778418096,12284547797402410493,17543551738961400353,1045103459812642368,11796963142277575499,3997145545561514538,18349317737083054891,260701]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_56 : List (List Nat) := [[w149,w4,w6,w196,w5,w18,w129],[w149,w6,w196,w5,w18,w58,w129],[w236,w4,w6,w196,w5,w18,w58],[w149,w4,w6,w196,w5,w18,w58],[w4,w6,w196,w5,w18,w58,w129],[w4,w196,w5,w89,w18,w58],[w622,w4,w196,w5,w18,w58],[w4,w175,w196,w5,w18,w58],[w111,w4,w196,w5,w18,w58],[w4,w6,w674,w196,w5,w18,w58],[w4,w6,w5,w675,w18,w58],[w528,w4,w6,w196,w5,w18,w58],[w528,w4,w6,w5,w18,w58],[w4,w6,w196,w139,w5,w18,w58],[w4,w6,w196,w5,w18,w58,w185],[w103,w4,w6,w196,w5,w18,w58],[w329,w4,w6,w196,w5,w18,w58],[w100,w149,w6,w5,w18,w58],[w150,w487,w4,w5,w18,w58],[w150,w4,w6,w5,w521,w58],[w150,w532,w4,w6,w5,w58],[w487,w673,w4,w6,w5,w18,w58],[w487,w4,w6,w5,w393,w18,w58],[w390,w487,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_56 : LevelN true s16_T 6 s16_d_6_56 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 285 [10499544235256100319,5617162101084917594,15339058086198749869,2473931212707772875,7112920364373566137,3110683262316517030,3115186863797877262,6168261769997691435,17484299625555612895,6172480867494681437,13678803525178641195,7111380289918776743,3108059011678421170,6582867767065255435,3128351651970353995,12733262419821865739,12838167853684602032,13158439951407297200,820422327802748402,11253159528065881244,13105301973951603381,11838636322722554358,12964221355743789801,12892162696205540519,1882857564134837906,12083415217399379898,7755879709989804923,6770950703166908842,2328560021969941899,12806649258360659445,3]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_57 : List (List Nat) := [[w487,w535,w4,w6,w5,w18,w58],[w487,w149,w4,w6,w5,w521,w58],[w487,w532,w149,w4,w6,w5,w58],[w487,w201,w149,w4,w6,w5,w18],[w487,w149,w4,w6,w5,w18,w129],[w487,w149,w6,w5,w18,w58,w129],[w163,w149,w6,w5,w18,w58],[w149,w4,w6,w530,w5,w18,w58],[w149,w4,w530,w5,w18,w58],[w676,w149,w4,w5,w18,w58],[w673,w4,w6,w393,w18,w58],[w4,w6,w5,w393,w521,w58],[w532,w4,w6,w5,w393,w58],[w201,w4,w6,w5,w393,w18,w58],[w15,w149,w4,w6,w393,w18,w58],[w148,w149,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w393,w540,w18],[w541,w149,w4,w6,w5,w393,w18],[w4,w6,w393,w89,w18,w58],[w15,w4,w6,w393,w18,w58],[w4,w677,w6,w5,w393,w18,w58],[w148,w4,w6,w5,w393,w18,w58],[w148,w4,w6,w5,w18,w58],[w4,w175,w6,w5,w393,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_57 : LevelN true s16_T 6 s16_d_6_57 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 299 [13410383724934227237,12300983535864086771,4902614891198395871,765860039908343722,3145964311830727182,3143519899007442778,61746308067319290,10423219297812376422,46615241253588489,12012993625792929798,13105203339129129360,1059998619620040188,11178522586489723166,12320544498258766882,3536299555747963515,13495938689076980844,4254879043724687257,3997140288347698098,6770817481168019467,6771643484837644812,1019717280470523899,3184963634465680,1012015079434730427,17296928732588301818,6194241651890732125,13087549236981009254,11580174161248694496,17490404960455996597,16127176955842783533,815166973085089748,2857131509]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_58 : List (List Nat) := [[w111,w4,w6,w5,w393,w18,w58],[w4,w6,w139,w393,w18,w58],[w329,w4,w6,w393,w18,w58],[w149,w4,w6,w194,w5,w18,w58],[w390,w535,w4,w6,w18,w58],[w390,w4,w6,w5,w521,w58],[w390,w532,w4,w6,w5,w58],[w149,w6,w5,w521,w58,w129],[w149,w4,w6,w5,w521,w58,w202],[w414,w149,w4,w6,w5,w521,w58],[w532,w149,w4,w14,w6,w5,w58],[w15,w532,w149,w4,w6,w5,w58],[w149,w4,w6,w367,w5,w18,w58],[w149,w4,w6,w224,w18,w58],[w526,w149,w4,w6,w18,w58],[w201,w149,w4,w6,w5,w18,w202],[w414,w201,w149,w4,w6,w5,w18],[w103,w201,w149,w4,w6,w5,w18],[w201,w149,w4,w14,w6,w5,w18],[w15,w201,w149,w4,w6,w5,w18],[w201,w4,w6,w5,w89,w18,w58],[w245,w149,w4,w6,w5,w18,w58],[w245,w4,w6,w5,w18,w58],[w149,w4,w175,w6,w5,w18,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_58 : LevelN true s16_T 6 s16_d_6_58 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 290 [7794658633180366303,722482353878634683,11988594323617504752,7647675439458722272,16077936386030742112,17341890879335299269,16149530881600580445,11267427622317590928,16904730054924345786,12420351325965625266,15735008279453148090,8918780354093361594,8625480007575527182,7753147672464062129,7713643554244904415,18014583997481696299,10029009083142171229,3042378361818265779,18084870582755001907,246408849602603905,399471279124570248,9165022469643524646,3977878099415261680,3110674406250177759,16443967931462058085,235082129066554418,4861502886996576030,3269037468139078446,13338920971550524480,47]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_59 : List (List Nat) := [[w111,w149,w4,w6,w5,w18,w129],[w470,w149,w4,w6,w5,w18,w58],[w245,w149,w4,w6,w5,w18],[w245,w4,w6,w5,w18],[w245,w149,w6,w5,w18,w58],[w245,w6,w5,w18,w58],[w149,w4,w6,w510,w5,w18,w58],[w4,w6,w510,w5,w18,w58],[w678,w4,w6,w5,w18,w58],[w149,w6,w12,w5,w18,w58],[w31,w149,w6,w5,w18,w58],[w679,w4,w6,w5,w18,w58],[w680,w4,w6,w5,w18,w58],[w32,w149,w6,w5,w18,w58],[w309,w149,w6,w5,w18,w58],[w103,w149,w4,w6,w89,w18,w58],[w149,w4,w6,w5,w154,w18],[w82,w149,w4,w6,w5,w18],[w4,w681,w6,w5,w18,w58],[w682,w4,w6,w5,w18,w58],[w149,w4,w474,w6,w5,w18,w58],[w4,w474,w6,w5,w18,w58],[w683,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_59 : LevelN true s16_T 6 s16_d_6_59 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 471 [3106827003024602003,3683459824549655349,12348299580536341623,5226629175698721056,6770271294628688692,3977646187344158557,153271062841471006,18018413120375452471,8823080240335690589,17858425376774800863,16189699563083238749,2180277810690793073,4678217427385729511,11901696006958109780,13093570185432981660,6919317019588318468,11027709425764121163,1009803634032377941,6432276704508838724,11559616583661885029,13159770613814815321,2205256063673850788,12854775640465028266,3765936569155171508,11044003385197236706,16281050361569553195,15951183450728127986,804784526311568163,6773086043873260299,773878025101650987,12262279173764688800,11683368990769652643,12876995361142622074,2172218567092019202,13093290175224980149,18338903544353338549,13138594592361998349,11868315488857929376,14258234106925690522,6770815233474053711,5426843403691556903,11724327809849187163,11593877648447507029,2064151890763]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_60 : List (List Nat) := [[w149,w6,w231,w5,w18,w58],[w149,w4,w6,w92,w18,w58],[w670,w149,w4,w6,w18,w58],[w103,w149,w4,w175,w6,w5,w18],[w488,w149,w4,w6,w5,w18,w58],[w488,w4,w6,w5,w18,w58],[w149,w4,w489,w6,w5,w18,w58],[w4,w489,w6,w5,w18,w58],[w149,w257,w6,w5,w18,w58],[w149,w6,w5,w592,w18,w58],[w149,w4,w6,w5,w164,w18,w58],[w684,w4,w6,w5,w18,w58],[w75,w149,w4,w6,w5,w18,w58],[w149,w4,w247,w6,w5,w18,w58],[w4,w247,w6,w5,w18,w58],[w149,w4,w6,w168,w5,w18,w58],[w32,w4,w6,w5,w18,w58,w129],[w667,w4,w6,w89,w18,w58],[w4,w6,w5,w314,w89,w58,w129],[w315,w4,w6,w5,w89,w58,w129],[w4,w6,w5,w248,w89,w18,w58],[w4,w6,w5,w248,w18,w58],[w685,w4,w6,w5,w18,w58],[w490,w4,w6,w5,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_60 : LevelN true s16_T 6 s16_d_6_60 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 393 [307151531943344725,13426825173470399056,11795976418769482400,467145803736034858,11592730214995922438,765858757351205739,5007094448427016735,6582938156127171924,5973025333124093003,5617472266217309663,5431348134952585022,6074031470702220767,6655750887891275333,16361008193556679482,3117620737818689638,16564136875963834252,7289968071344286480,6567854319853372162,163380969437678427,8083781197294324292,16070609574019506276,6940806467338814868,7369214682310511110,3121771571160374772,2159247612607664842,6072347656710125965,13527599428964327429,797671356109993840,16071965033213353459,17502641015913395173,5616845503660244573,7374170363480366974,4901242086511084901,12732995607784009904,2499572580192661733,5616503051611332622,142]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_61 : List (List Nat) := [[w4,w6,w5,w296,w18,w129],[w4,w6,w5,w491,w18,w58],[w297,w4,w6,w5,w18,w58,w129],[w4,w6,w92,w18,w58,w129],[w492,w4,w6,w5,w18,w58],[w100,w4,w6,w5,w18,w58,w129],[w111,w4,w6,w5,w157,w58,w129],[w111,w4,w493,w6,w5,w18,w58],[w4,w493,w6,w5,w18,w58],[w470,w4,w6,w5,w545,w18,w58],[w4,w6,w5,w545,w18,w58],[w470,w4,w6,w5,w546,w58],[w470,w4,w686,w6,w5,w58],[w4,w116,w114,w5,w18,w58],[w4,w6,w114,w5,w687,w58],[w4,w6,w114,w5,w688,w58],[w294,w201,w4,w6,w114,w5,w18],[w4,w114,w5,w687,w58],[w4,w114,w5,w688,w58],[w294,w201,w4,w114,w5,w18],[w100,w4,w6,w114,w5,w18,w58],[w201,w4,w6,w114,w5,w18,w58],[w4,w114,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_61 : LevelN true s16_T 6 s16_d_6_61 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 451 [16113402251067543775,2234823491680511349,8493699072062083540,6578358304706462166,18427119115417504603,14865803864424693325,1089114992120179471,12731682631428496891,5900935090636173315,1034541889228243045,5620421645238056119,6771066744949589982,10760357238871979902,6073102233404880293,5430034155016966884,16564064264600704069,802262185559600056,5430034153590772816,6769322673619817541,3582457049582218126,8482305267935443075,3713251387920594615,17644920106726373751,202677693783688305,16149417774694458847,12365399442906750577,16653753176613949881,16462263810774867521,13347424852713116785,136267363170678227,13717386002861345566,8583309732378961375,16437700897343072093,10677913651884858993,2179996608263750703,13178691884100252128,332806727521951226,6726887556605026788,13055138361379971767,6771913065884495154,63660810870019310,3098782225150534326,13212905083676076800,4674264882946]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_62 : List (List Nat) := [[w622,w4,w114,w5,w18,w58],[w4,w175,w114,w5,w18,w58],[w4,w6,w5,w689,w18,w58],[w690,w4,w6,w114,w5,w18,w58],[w690,w4,w6,w5,w18,w58],[w100,w4,w114,w5,w18,w58],[w150,w4,w114,w5,w18,w58],[w201,w4,w114,w5,w18,w58],[w4,w114,w5,w689,w18,w58],[w690,w4,w114,w5,w18,w58],[w294,w201,w4,w116,w6,w5,w18],[w294,w4,w6,w547,w18,w58],[w4,w116,w5,w687,w58],[w4,w116,w5,w688,w58],[w294,w201,w4,w116,w5,w18],[w294,w4,w116,w547,w18,w58],[w201,w4,w116,w5,w18,w58],[w294,w4,w6,w367,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_62 : LevelN true s16_T 6 s16_d_6_62 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 450 [4643962664018547241,12365399211278226692,4967010743551844181,12819247853807272656,793244069389868610,795926236200319545,6582867767065250560,13115678401811712843,64182433552009986,6072342528324731061,3110786379463459298,8761149140111592121,16801007351069885591,12827011197066763761,13218824350413797122,10570708027292196338,17716926925655808299,2193781056269757186,5294737871909281609,10521019234692488974,3102420148257172267,3110710994199579695,4634175287573568939,8262821271336790276,18171743206178423872,2306580085546016706,794128917037264133,16671895266721824,16297877175122526690,13218592801216220928,16649246727926451825,4259920561538801217,136249770299744286,4748797600483640240,16564038519318641518,14996989479854677577,1953155001382493682,16149910333928717056,4901973584629313776,501552191998243781,9200858229340497694,14124344944390304991,4867040739937469107,10155231]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_63 : List (List Nat) := [[w294,w4,w6,w224,w18,w58],[w294,w201,w4,w175,w6,w5,w18],[w294,w111,w201,w4,w6,w5,w18],[w294,w245,w4,w6,w5,w18],[w201,w245,w6,w5,w18,w58],[w294,w201,w6,w367,w5,w18,w58],[w294,w201,w549,w6,w5,w18,w58],[w294,w201,w6,w224,w18,w58],[w4,w6,w5,w691,w18,w58],[w294,w4,w6,w5,w154,w18],[w692,w4,w6,w5,w18,w58],[w294,w4,w6,w92,w18,w58],[w111,w492,w4,w6,w5,w18,w58],[w294,w111,w4,w6,w5,w157,w58],[w4,w6,w367,w5,w224,w18,w58],[w4,w6,w367,w224,w18,w58],[w526,w4,w6,w367,w5,w18,w58],[w526,w4,w6,w367,w18,w58],[w201,w4,w6,w5,w551,w18,w58],[w552,w201,w4,w6,w5,w18,w58],[w4,w175,w367,w5,w18,w58],[w111,w4,w367,w5,w18,w58],[w4,w6,w693,w367,w5,w18,w58],[w4,w6,w5,w551,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_63 : LevelN true s16_T 6 s16_d_6_63 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 430 [17836268597477424,3674972527667830685,5616973911171838720,17307372447942607807,16069459879430921565,17600985741781091029,5718995712941735517,8377667551144310239,17716936945213498507,717724919763689271,4032374446755014430,16082481466373109215,16357266664657390069,154129136290597632,16071392071392757022,13020469817975857296,11530411638374737332,13789444682232492720,11914685134864065024,13093290129483686917,3386742233628955829,6769702274864575196,12803735942595936271,144148310925750273,9004348513270563042,12804504454767778644,12682330821361432497,17525902192600987216,6771904480513351517,10061052692317015039,495224186278757043,495150140685839856,1023450571778482019,7715066015058001968,2236019652315291658,7922036555760285518,16116058650984067856,11593291674485957894,17600324690592347475,7111383009424305997,4662363886845633067,845316682028886818,13093288687734021902,11289937425840]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_64 : List (List Nat) := [[w552,w4,w6,w367,w5,w18,w58],[w552,w4,w6,w5,w18,w58],[w4,w6,w367,w139,w5,w18,w58],[w4,w6,w367,w5,w18,w58,w185],[w103,w4,w6,w367,w5,w18,w58],[w329,w4,w6,w367,w5,w18,w58],[w549,w4,w6,w5,w224,w18,w58],[w549,w4,w6,w224,w18,w58],[w549,w526,w4,w6,w5,w18,w58],[w549,w526,w4,w6,w18,w58],[w201,w4,w6,w5,w556,w18,w58],[w526,w4,w6,w224,w18,w58],[w201,w4,w14,w6,w224,w18,w58],[w201,w4,w6,w224,w89,w18,w58],[w622,w201,w4,w6,w224,w18,w58],[w15,w201,w4,w6,w224,w18,w58],[w188,w201,w4,w6,w5,w18,w58],[w201,w4,w6,w224,w18,w58,w185],[w103,w201,w4,w6,w224,w18,w58],[w201,w4,w249,w6,w224,w18,w58],[w201,w4,w6,w224,w551,w18,w58],[w694,w201,w4,w6,w224,w18,w58],[w188,w201,w4,w6,w224,w18,w58],[w201,w4,w6,w224,w18,w58,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_64 : LevelN true s16_T 6 s16_d_6_64 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 267 [12733139961630601398,2173643936071267504,8101398171356965643,10028201613567636422,6948477832558527155,363472203292909734,230162658943260851,3330700954449936611,16084750354296124299,10063913081445669621,9366087406611103571,15018931207463201558,1014272049767737375,18304563613956533131,7922036949014557569,216421205152937648,3472328763822759683,9363230158579851744,13308162048093325023,16068955649384584886,807852347091861493,4085665460280978931,11895940876070907379,12922519904674307846,103003777753181682,16085210953211276790,4044124573081288693,17444375399603705567,10030667418045722989,650452628343690975,103013273933143539,7433712]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_65 : List (List Nat) := [[w414,w201,w4,w6,w224,w18,w58],[w4,w14,w6,w224,w18,w58],[w4,w6,w224,w89,w18,w58],[w622,w4,w6,w224,w18,w58],[w15,w4,w6,w224,w18,w58],[w4,w249,w6,w5,w224,w18,w58],[w188,w4,w6,w5,w224,w18,w58],[w188,w4,w6,w5,w18,w58],[w4,w175,w6,w5,w224,w18,w58],[w111,w4,w6,w5,w224,w18,w58],[w4,w6,w139,w224,w18,w58],[w103,w4,w6,w224,w18,w58],[w329,w4,w6,w224,w18,w58],[w4,w6,w5,w464,w224,w58],[w250,w4,w6,w5,w224,w58],[w4,w249,w6,w224,w18,w58],[w4,w6,w224,w551,w18,w58],[w694,w4,w6,w224,w18,w58],[w188,w4,w6,w224,w18,w58],[w4,w175,w6,w224,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_65 : LevelN true s16_T 6 s16_d_6_65 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 502 [17352407849501202143,218731203949266781,982187082890993803,3509343620399523362,13524310458572612363,7352983257841620283,47484817839459083,12912348666053996730,12736582098935657272,13524506152942035616,7921843847812919483,16072614924335984849,3487490223308626293,3675416361117100803,175076434234968912,3102472946460615478,4465994838100522165,8493788132508163840,16090022197710598842,2801046231735533862,14558906832415562610,2524860722481957682,17296589107308769488,6978239698996056685,11573413381432017670,211933986011263024,3633824436302776031,16154422861447094031,627320217528213664,10043143764700171779,13297848141391345843,16071952483164318582,7922870455419584022,17361578538167929841,16395367051240878859,796346796144375986,3469705870178979083,49852753523028179,12735183446941233955,759757634608691664,17881225236109303200,1648048223675388525,1012075311446297355,17501194566759441375,12912017543585816685,836837338645135528,12157661467856571147,2801134174267633675,13527418674860465706,11357245977761155851,17294912872497492875,11373662673714493757,14010130160188890379,18100593703184020447,17346352869682831355,10079739850054937297,7924006581189643059,242]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_66 : List (List Nat) := [[w4,w6,w224,w18,w58,w202],[w414,w4,w6,w224,w18,w58],[w111,w4,w6,w224,w18,w58],[w4,w6,w464,w224,w58],[w250,w4,w6,w224,w58],[w390,w4,w6,w224,w18,w58],[w201,w4,w6,w553,w5,w18,w58],[w201,w526,w4,w6,w89,w18,w58],[w622,w201,w526,w4,w6,w18,w58],[w201,w526,w4,w6,w553,w18,w58],[w554,w201,w526,w4,w6,w18,w58],[w526,w4,w175,w6,w18,w58],[w111,w526,w4,w6,w18,w58],[w201,w4,w6,w512,w5,w18,w58],[w4,w6,w512,w5,w18,w58],[w31,w201,w4,w6,w5,w18,w58],[w31,w201,w6,w5,w18,w58],[w695,w4,w6,w5,w89,w18,w58],[w201,w200,w4,w6,w5,w18,w58],[w200,w4,w6,w5,w89,w18,w58],[w200,w4,w6,w5,w18,w58],[w201,w32,w4,w6,w5,w18,w58],[w201,w32,w6,w5,w89,w18,w58],[w201,w32,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_66 : LevelN true s16_T 6 s16_d_6_66 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 425 [16185145425029957087,12992304618509758624,216325661475958256,2552960493992149774,423057489328616192,3954143914071486708,11530401278086494883,13406717510803126795,8885705396257990840,7924755818269941002,16108113126195694386,10031408321379481398,7922932027307373451,17363552663975431042,827288539140439823,4086140915913113359,14010118657630724062,17525440205782197983,49769111518929773,12155226228385511950,795767875041992931,3509923063060761354,3964260547728109695,16127511156065432331,9364117080922339638,17439872830768462339,15018927515520721005,17583987207586789087,7502768753123918721,7922852505434120096,12745371387724542899,4206369344292565270,13406682187605175795,16188114895788615350,15299945110997163856,16095931267457441264,5430034155016753141,17824667702773417296,17750169181223964681,7278873152139039085,7922419841719906431,16105421293228258000,7372590819715186230,5432891416484277749,16135249180838550363,6770887022145827075,16135249033431032344,875899408597512262,10558090643865777968,17529943947142696459,7922591186145985645,10623411782370134833,16097111908785774489,668467354584500038]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_67 : List (List Nat) := [[w309,w201,w6,w5,w89,w18,w58],[w201,w4,w6,w89,w18,w58,w185],[w103,w201,w4,w6,w89,w18,w58],[w201,w4,w6,w5,w314,w89,w58],[w315,w201,w4,w6,w5,w89,w58],[w201,w497,w4,w6,w5,w18,w58],[w497,w4,w6,w5,w18,w58],[w201,w490,w4,w6,w5,w18,w58],[w201,w4,w6,w5,w18,w498],[w201,w4,w6,w5,w296,w18],[w201,w476,w4,w6,w5,w18,w58],[w476,w4,w6,w5,w18,w58],[w201,w300,w4,w6,w5,w18,w58],[w297,w201,w4,w6,w5,w18,w58],[w297,w201,w6,w5,w18,w58],[w201,w4,w6,w5,w92,w18,w58],[w201,w4,w6,w92,w18,w58],[w670,w201,w4,w6,w18,w58],[w201,w4,w489,w6,w5,w18,w58],[w201,w236,w4,w6,w5,w18,w58],[w201,w488,w4,w6,w5,w18,w58],[w201,w652,w4,w6,w5,w18,w58],[w201,w100,w4,w6,w5,w18,w58],[w201,w100,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_67 : LevelN true s16_T 6 s16_d_6_67 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 318 [16072002036837376496,3073784673254371398,12197681919616747231,16132859205055459595,16082551153714836038,17588490943196954422,7292265973703262317,7368009870902707935,14132195962941823819,17565097951424962035,4344411254826024001,871128790894335300,271508661295392624,4296685895500322062,6771895018003160891,7166081357192788928,650452753088992836,15399131742327492611,10727293275585492400,2164490757633601752,7922472983649416034,2136884381140908979,6144171875228700602,806321013927910314,11935600042189286899,7925850320676188346,14569050490401405940,16103467136644570611,16168029688006991958,939681194819861584,3490692086466742907,6120495193784468791,4860230914757717492,13002820347704762847,6259909452617349818,16077468275338551986,19275767824953845]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_68 : List (List Nat) := [[w201,w4,w6,w5,w158,w18,w58],[w103,w111,w201,w4,w6,w5,w18],[w163,w201,w4,w6,w5,w18,w58],[w163,w201,w6,w5,w18,w58],[w201,w4,w6,w5,w164,w18,w58],[w201,w4,w247,w6,w5,w18,w58],[w201,w262,w4,w6,w5,w18,w58],[w75,w201,w4,w6,w5,w18,w58],[w201,w684,w4,w6,w5,w18,w58],[w201,w304,w4,w6,w5,w18,w58],[w201,w4,w6,w168,w5,w18,w58],[w103,w329,w201,w4,w6,w18],[w4,w6,w696,w5,w18,w58],[w31,w4,w6,w562,w5,w58],[w31,w4,w6,w697,w5,w18,w58],[w4,w6,w697,w5,w18,w58],[w698,w4,w6,w5,w18,w58],[w123,w4,w6,w5,w89,w18,w58],[w32,w6,w5,w439,w18,w58],[w103,w32,w4,w6,w89,w18,w58],[w32,w4,w6,w5,w314,w58],[w315,w32,w4,w6,w5,w58],[w32,w4,w6,w5,w154,w18,w58],[w82,w32,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_68 : LevelN true s16_T 6 s16_d_6_68 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 387 [3218461222274543627,8866851299253186042,749637837790433290,7216701374380773734,7020538171811115699,3124429653123818240,3469003768701764277,3116723434663748407,16097596658043499820,12008292757945136726,970252001336402400,478836571010057543,1225827145765047136,10511783134288886555,3954042692397923191,10434929017773888445,3833982181395744098,6582938181794047648,13114593864403126859,10688524833589713812,16071077967470535751,10767537735095269206,12876400837203272235,12735149365118497760,8461683617566171744,12739934439029470367,12759290522324021424,5425466327453211427,12829385532297951090,3339101806992641520,893667876706639630,6580025942101814770,12839576579167663538,12804045043621015728,12863808797491982865,13993930828481766066,18016577806825851904,18032552824103569005,16089060122051548781,149137783126]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_69 : List (List Nat) := [[w32,w4,w6,w5,w251,w58],[w306,w32,w4,w6,w5,w58],[w32,w4,w6,w5,w18,w58,w572],[w123,w32,w4,w6,w5,w18,w58],[w123,w4,w6,w5,w18,w58],[w32,w4,w6,w5,w18,w58,w202],[w111,w32,w4,w6,w5,w18,w58],[w32,w4,w6,w18,w58,w185],[w103,w32,w4,w6,w18,w58],[w103,w4,w6,w89,w439,w18,w58],[w4,w6,w5,w154,w439,w18,w58],[w82,w4,w6,w5,w439,w18,w58],[w4,w6,w5,w89,w569,w18,w58],[w4,w6,w5,w89,w569,w18],[w187,w4,w6,w5,w89,w18],[w4,w6,w5,w89,w130,w18,w58],[w283,w309,w6,w5,w18,w58],[w103,w283,w4,w6,w89,w18,w58],[w283,w4,w6,w5,w314,w58],[w315,w283,w4,w6,w5,w58],[w283,w4,w6,w5,w154,w18,w58],[w82,w283,w4,w6,w5,w18,w58],[w103,w309,w4,w6,w89,w18,w58],[w309,w4,w6,w5,w154,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_69 : LevelN true s16_T 6 s16_d_6_69 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 408 [1953174349898390425,7924407273110834321,16077448908055116086,16815192791282927174,12949735385942692785,11070725266362308275,17313646705575328146,7925807138970478189,18243502385352717398,17985823535561413343,839446365444138605,16116777072244516522,12084307751844312641,12715471519813073577,10839594233916442993,13889711666874445302,16582448128461924080,16339936793462443552,2165141537959472626,16072890518429884194,6227909040122413218,14932238060734539487,6769122045697203697,7412806711772569576,796124342482420939,16071905574864215819,5721506473803841126,14298349056634345183,17757113588398047408,4347907729158972090,3102429473189966603,12422861873567443723,12937587236855537419,12691900489882186544,12745199040660026144,8300331437111577522,51240572298969567,837864654804562955,16081803598893510130,12731870631472865398,12931768740482169778,16079941909721606941,1011949868068750454,2355983727520166843,5147034638101820082,12875987095546170299,12787653430991515872,16604195286345845538,15451275005012721167,3181266144442789708,10099161583320477894,6483510073214894988,7715]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_70 : List (List Nat) := [[w82,w309,w4,w6,w5,w18,w58],[w4,w699,w6,w5,w18,w58],[w309,w4,w6,w5,w18,w58,w202],[w111,w309,w4,w6,w5,w18,w58],[w227,w4,w6,w5,w89,w18,w58],[w625,w4,w6,w89,w18,w58],[w4,w6,w5,w154,w18,w202],[w161,w4,w6,w5,w18,w58],[w4,w257,w6,w5,w89,w18,w58],[w4,w6,w158,w89,w18,w58],[w111,w4,w6,w89,w18,w58,w185],[w103,w111,w4,w6,w89,w18,w58],[w111,w4,w6,w5,w154,w18],[w82,w111,w4,w6,w5,w18],[w75,w4,w5,w89,w18,w58],[w4,w6,w5,w154,w18,w185],[w262,w4,w6,w89,w18,w58],[w4,w213,w89,w18,w58,w185],[w75,w4,w6,w89,w18,w58,w185],[w75,w4,w89,w18,w58,w185],[w4,w6,w314,w89,w58,w185],[w315,w4,w6,w89,w58,w185],[w4,w6,w154,w89,w18,w58,w185],[w4,w6,w154,w89,w18,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_70 : LevelN true s16_T 6 s16_d_6_70 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 427 [17459663489208628260,23424559487306061,13308389457106963301,3613649536219493556,12805798121798578214,16069600772164553554,360485285649135974,63660990072636752,6770106787237180080,630685711645138801,720737817788342030,3101374081592048203,5959380845120717026,3114440014461714614,3184538409896738,1012015079271480107,7333446563974783162,6530423969565141776,11627723328179250352,2500996103974266235,11880217377346617412,50994391110737392,16288124576585827413,12836389296273361664,6968804752587022848,2679085935949253376,16339324303266686290,13911625718987234817,14197067883498834693,1017914745583459333,805619728998523056,800245569617113266,12733777173627669265,16222265688175195056,1228111267467301041,13292056588754553627,17370579139499765936,2497818249978943341,12734978735920505355,16121491435784368128,12144571627382]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_71 : List (List Nat) := [[w4,w6,w154,w18,w58,w185],[w82,w4,w6,w89,w18,w185],[w161,w4,w6,w18,w58,w185],[w4,w6,w92,w18,w58,w185],[w4,w6,w89,w341,w58,w185],[w342,w4,w6,w89,w58,w185],[w304,w4,w6,w89,w18,w58],[w4,w6,w313,w89,w18,w58],[w4,w6,w89,w18,w58,w185],[w103,w4,w6,w314,w89,w58],[w103,w4,w6,w154,w89,w18,w58],[w103,w4,w6,w154,w18,w58],[w103,w161,w4,w6,w89,w18,w58],[w103,w161,w4,w6,w18,w58],[w329,w4,w6,w5,w154,w18],[w4,w6,w5,w89,w140,w58],[w4,w6,w5,w314,w154,w89,w58],[w4,w6,w5,w314,w154,w58],[w82,w4,w6,w5,w314,w89,w58],[w161,w4,w6,w5,w314,w58],[w4,w570,w6,w5,w89,w58],[w315,w4,w6,w5,w154,w89,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_71 : LevelN true s16_T 6 s16_d_6_71 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 466 [13625041619868579487,13217485054240254471,1018008002206842378,2161922091295420640,16149386038692413482,389033605978590753,12698754629561791941,2355631095195742211,796578288933867534,2441232726476513294,1225554203893608929,121626936894087195,2306425909866291472,152579101565272543,2489475873302976096,6153625072061472241,2454656281627883231,16144015638687454816,1274836891761725520,4192285344082458335,8565799684549736159,1137071724441583124,18035278200111651338,765724131868862317,48615691276351199,69645239768804858,8920322640411820266,436297269315766944,12836297333891295819,2457362247965093363,16099079501246256863,16937593151533294053,7922430458141031403,17463694371418141143,9718530973573257325,16071952331247915955,5616837418623564369,2932559309970005802,4256661073001166770,7923996346719222651,8897728240501357431,13245914125800901387,1011949868202635440,12836023857530199995,1306351414744887840,13526605637188710626,5434580883349418523,6372014174819654417,3389822625196305906,45245]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_72 : List (List Nat) := [[w315,w4,w6,w5,w154,w58],[w315,w4,w6,w5,w58,w471],[w82,w315,w4,w6,w5,w89,w58],[w82,w315,w4,w6,w5,w58],[w315,w161,w4,w6,w5,w58],[w4,w6,w5,w89,w228,w18,w58],[w4,w6,w154,w92,w89,w18,w58],[w4,w6,w5,w154,w18,w471],[w161,w4,w6,w5,w154,w18],[w4,w6,w5,w154,w228,w18,w58],[w153,w4,w6,w5,w154,w18,w58],[w153,w4,w6,w5,w18,w58],[w4,w6,w5,w154,w89,w18,w58],[w4,w6,w5,w154,w164,w18,w58],[w4,w6,w5,w154,w92,w18,w58],[w4,w6,w154,w92,w18,w58],[w499,w6,w5,w89,w18,w58],[w700,w6,w5,w89,w18,w58],[w499,w4,w6,w5,w18,w58],[w499,w6,w5,w18,w58],[w700,w6,w5,w18,w58],[w75,w4,w6,w5,w18,w58],[w4,w571,w6,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_72 : LevelN true s16_T 6 s16_d_6_72 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 464 [7735982788229564127,3641773806116125627,12766344923697586738,17343854476090961393,845306798788085613,9830778209101448927,15199895800488079539,13092211197123604747,1274819626582521531,3416101197884496667,2568423325512219581,2481689762234282674,16208702116979684107,17511805141931569707,12937446736954548829,3029647588039110752,49586877458411534,11532459563324727054,16297306915670302722,12044278221260061344,17513802818427586271,6771912606208392160,12878424314807790210,16553344784030651794,8354434200602626960,11066010524601524959,17848903755478463146,5767428220431409376,10127744600345635339,12086014192441126394,12804771724889787474,3351783749100465,63625489036616378,12682330868603027632,13224941233542051696,12876358958763663104,1008999834372322048,808238559364430635,7289968062684727091,4950783162680915456,8751022670267726110,3110740376579417567,1044701932907531279,4748797600484688356,9761676300505965406,2193785312916807239,5426843343066936804,17319765917026704219,7412718280347970861,247751524995872305]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_73 : List (List Nat) := [[w4,w6,w5,w154,w18,w58],[w82,w161,w4,w6,w5,w18],[w701,w4,w6,w5,w18,w58],[w260,w4,w6,w5,w18,w58],[w161,w4,w6,w158,w18,w58],[w4,w6,w5,w158,w18,w58],[w161,w4,w6,w5,w702,w58],[w161,w4,w6,w5,w703,w58],[w4,w704,w6,w5,w18,w58],[w490,w4,w6,w5,w582,w58],[w705,w490,w4,w6,w5,w58],[w490,w4,w6,w5,w18,w58,w583],[w316,w490,w4,w6,w5,w18,w58],[w316,w4,w6,w5,w18,w58],[w500,w4,w6,w5,w18,w58],[w4,w6,w5,w296,w706,w18,w58],[w707,w4,w6,w5,w296,w18,w58],[w707,w4,w6,w5,w18,w58],[w4,w6,w5,w296,w158,w18,w58],[w4,w6,w5,w296,w18,w185],[w329,w4,w6,w5,w296,w18],[w622,w75,w4,w5,w18,w58],[w4,w708,w6,w5,w18,w58],[w111,w4,w22,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_73 : LevelN true s16_T 6 s16_d_6_73 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 502 [755444699273674831,2163142181091566949,7922025302805142347,795730515109544120,5454616369230971435,6599099466818202452,12269064455772747534,10715764506951213205,3141899164241694299,8565611924047313195,1018572085579874991,802257231410110976,13093570159824884816,11581617367387825748,10020123114201566139,12275611508321002123,5996689436495110699,13093570188122937899,16265050984138580788,16110697152347508240,1016566332828651670,4259098332350847890,2370776745972013851,12804781693231142585,5291895446744316195,10871474670314602970,7292265973594826673,6582938184656744634,8926800713046010443,10715752799896159386,5264237668509093467,16462893448275429788,12920915954258870928,7318600723860882353,13022455584018270987,18057642204453947732,2314327969067650932,16157512143309137493,4279909853630039456,49735369211911712,315362071398392388,6919317019624867974,11544050450192249675,10871464798904594480,368480840467]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_74 : List (List Nat) := [[w320,w300,w4,w6,w5,w58],[w709,w300,w4,w6,w5,w18,w58],[w709,w4,w6,w5,w18,w58],[w111,w300,w4,w6,w5,w18,w58],[w300,w4,w6,w18,w58,w185],[w710,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w18,w321],[w111,w4,w6,w624,w5,w18],[w15,w4,w257,w6,w5,w18,w58],[w15,w100,w4,w6,w5,w18,w58],[w15,w4,w6,w158,w18,w58],[w15,w262,w4,w6,w18,w58],[w501,w4,w6,w5,w18,w58],[w4,w6,w231,w139,w5,w18,w58],[w4,w6,w231,w5,w18,w58,w185],[w103,w4,w6,w231,w5,w18,w58],[w329,w4,w6,w231,w5,w18,w58],[w4,w6,w5,w502,w18,w58],[w297,w4,w6,w5,w564,w58],[w297,w4,w6,w711,w5,w58],[w297,w4,w6,w139,w5,w18,w58],[w103,w297,w4,w6,w5,w18,w58],[w591,w4,w6,w5,w18,w58],[w4,w6,w139,w92,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_74 : LevelN true s16_T 6 s16_d_6_74 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 449 [1421291349426133777,11295337571102980382,58731173104714770,3505588502133752838,12740864446175688192,7924545987239141543,3130482414084041049,5700996449130473163,13061677050537042222,8135112035299381938,8719181055449647947,11880218926681317860,6218174762335960247,8920224529450950822,2753486550947726597,17756310793087526111,16096026244916083053,793209287121508772,5618687894652284400,3316449593866046362,1109760647950061570,6151925431268065532,13093570173431655254,9440492544358761636,1367852796546849803,1395546759280498399,12917549621101565663,17694470787590730163,17973287905974416914,2520166353543824138,2537179959988211897,13093570162621371218,2390878761256633508,1986354863069149977,16265953880225145273,13092440993173846387,12950412420581865766,7240543225904214961,17731226741895112415,16097151114030780461,10739689908110565284,13351881030620254438,12747903195708887269,16078469663923540144,4210285711135208102,12694521830920944642,113234581404417]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_75 : List (List Nat) := [[w103,w4,w6,w92,w18,w58],[w329,w4,w6,w92,w18,w58],[w4,w6,w5,w328,w92,w58],[w252,w4,w6,w5,w92,w58],[w591,w4,w6,w92,w18,w58],[w4,w6,w92,w210,w18,w58],[w90,w4,w6,w92,w18,w58],[w712,w4,w6,w92,w18,w58],[w4,w6,w328,w92,w58],[w252,w4,w6,w92,w58],[w161,w4,w6,w92,w18,w58],[w111,w4,w257,w6,w5,w18,w58],[w111,w100,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w158,w18,w58],[w227,w4,w175,w5,w18,w58],[w94,w4,w5,w18,w58],[w4,w175,w6,w5,w592,w18,w58],[w163,w4,w175,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_75 : LevelN true s16_T 6 s16_d_6_75 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 461 [721986360936394224,16081271378967506971,6929650030845227686,720769522257046534,13072267830706963722,795762885708678068,4260980339917348970,10019254781470942943,7743577881059212059,13479004833157167931,1954763963056107952,2453066661386468158,1953174316075659443,16190755185348054012,2473919704641098320,11532094920976347707,3671151806797361378,1018559942684485343,2681295147969416715,12948890031796587346,12024506223743316145,13051636732832779015,816571051361038784,4268017227074845451,13483973044848467978,18136191140601673183,12736079549147351661,12833916687948776016,12829363537057132977,12804785763780337184,13449682784275525859,7922026043074879971,4268035287681016458,1962192003323869979,8871593247738895163,13433659008992612107,13218591839146962459,2658776492339306721,858056631834924767,1991632136077708284,795762927644949006,13061204950743255818,8193539826607891313,13813600311643119659,6771156543216506127,12024404023026415507,18045359274617105916,2184499855550280160,2179996908489503200,12024607686048760295,17700830005677077859,12041310073601469293,1660711930]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_76 : List (List Nat) := [[w4,w175,w5,w164,w18,w58],[w262,w4,w175,w6,w5,w18,w58],[w401,w4,w175,w6,w5,w18,w58],[w190,w4,w6,w5,w18,w58],[w4,w590,w175,w6,w5,w18,w58],[w304,w4,w175,w6,w5,w18,w58],[w4,w6,w191,w5,w18,w58],[w103,w329,w4,w175,w6,w18],[w236,w4,w6,w5,w330,w58,w202],[w227,w236,w4,w6,w5,w18,w58],[w111,w236,w4,w6,w5,w18,w58],[w4,w6,w5,w503,w18,w58],[w236,w4,w6,w5,w330,w58],[w331,w236,w4,w6,w5,w58],[w227,w4,w6,w96,w18,w58,w202],[w4,w6,w96,w18,w58,w202],[w111,w227,w4,w6,w5,w18,w58],[w111,w227,w4,w5,w18,w58],[w4,w6,w5,w96,w18,w58],[w4,w6,w96,w18,w58],[w4,w257,w6,w5,w18,w58,w202],[w100,w4,w6,w5,w18,w58,w202],[w111,w4,w257,w5,w18,w58,w202],[w111,w100,w4,w5,w18,w58,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_76 : LevelN true s16_T 6 s16_d_6_76 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 461 [11996460191620830943,12614108532016416352,10871533048964183445,3582513664108531613,6126378018015293362,6225464915655348384,6664395839483792847,3890260269073636928,17682441514750903007,7923832124335937880,14902238529267300841,7313777302452802450,8503048075298745445,7299028071718013771,479077053132498006,8133488810818138272,2616845580726730688,7923298133182739264,3881946428822583659,13483887665073926157,793395544598656479,1979055235441318731,8307864887428355087,1085641467343527735,10906477021627358833,7726936776868000015,8257903099745102738,16069031487019545095,1148683187391627061,555876855414194223,16071577816481529615,5980833119030215348,13177432950925292378,18065437574127627015,5812755428327275373,308341843437465605,17547154875786212110,5815555252694512733,13022353898981044267,16358270438915913140,16394331843989802497,13177263179219075968,10031687763895328316,3459621037059994083,6072384691404988203,4227593592845463988,11436573857759158187,3297295055405279]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_77 : List (List Nat) := [[w111,w4,w5,w157,w58,w202],[w713,w4,w6,w5,w18,w58],[w111,w4,w600,w5,w18,w58],[w4,w6,w5,w714,w18,w58],[w652,w4,w6,w5,w715,w58],[w716,w652,w4,w6,w5,w58],[w111,w94,w4,w5,w18,w58],[w414,w111,w4,w257,w5,w18,w58],[w414,w111,w100,w4,w5,w18,w58],[w414,w111,w4,w5,w157,w58],[w111,w4,w6,w5,w601,w18,w58],[w150,w4,w257,w6,w5,w18,w58],[w150,w257,w6,w5,w18,w58],[w150,w4,w398,w6,w5,w18,w58],[w150,w4,w6,w5,w157,w58],[w150,w4,w159,w6,w5,w58],[w100,w4,w257,w6,w5,w18,w58],[w648,w4,w257,w6,w5,w18,w58],[w4,w257,w6,w5,w158,w18,w58],[w161,w4,w257,w6,w5,w18,w58],[w4,w257,w398,w6,w5,w18,w58],[w111,w4,w257,w6,w5,w157,w58],[w111,w4,w257,w159,w6,w5,w58],[w586,w111,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_77 : LevelN true s16_T 6 s16_d_6_77 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 350 [1979229304368360954,12355554388060369335,5405252706252445303,3477909986476090803,13177439052003063936,8540641460878015,6219664893561554859,13020100265297097254,1288512661210052021,2427918998696325522,13092446918788673977,10550556493254168177,11914124524854044523,12042065506813986527,18066952218526641655,16103541717182401645,14330297584516248006,14330448988997447154,3349186939640574389,1979229304358989306,3462883750079607223,10031986834193280502,13708842634210945835,17490481691188715431,13577784097004743789,18044545386485361275,8908586010503461537,1056021818305653387,13455466146870045967,11830722557104749222,11671548650364557867,4595605861776178447,18065309643562201483,14654910003000053101,12838508208924342971,3943831604075379644,17556915074746445679,13434714565026483105,8582501126441783544,11849451132163649595,597870173963]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_78 : List (List Nat) := [[w111,w4,w257,w6,w5,w255,w58],[w111,w717,w4,w257,w6,w5,w58],[w586,w4,w6,w5,w18,w58],[w4,w257,w6,w139,w5,w18,w58],[w4,w257,w6,w5,w18,w58,w185],[w103,w4,w257,w6,w5,w18,w58],[w329,w4,w257,w6,w5,w18,w58],[w111,w4,w6,w5,w239,w18,w58],[w111,w4,w6,w239,w18,w58],[w111,w4,w6,w605,w18,w58],[w505,w100,w4,w6,w5,w18,w58],[w505,w100,w6,w5,w18,w58],[w505,w4,w6,w5,w158,w18,w58],[w505,w4,w398,w6,w5,w18,w58],[w648,w100,w4,w6,w5,w18,w58],[w100,w4,w398,w6,w5,w18,w58],[w111,w100,w4,w6,w5,w157,w58],[w100,w4,w6,w5,w157,w58],[w111,w100,w4,w159,w6,w5,w58],[w100,w4,w159,w6,w5,w58],[w111,w100,w4,w114,w5,w18,w58],[w111,w4,w6,w5,w607,w18,w58],[w111,w100,w4,w6,w5,w126,w58],[w111,w334,w100,w4,w6,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_78 : LevelN true s16_T 6 s16_d_6_78 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 350 [12323359284221691615,17905090964584377211,3907852005335818192,12746791455906858339,17345758251100452024,16083997897677564269,2160722829209986774,8145713741397079263,15483150716894073567,17792400451998540648,2553828005184101741,10031381871329255610,11725875267546178474,13406717512044640779,8869098372497844408,6920861506517740458,750812101612058112,14330187977505614635,3656095660884025128,15483278428309793675,12496911321753480700,827498420979807210,11343989924808125936,15483126401973840662,2663433949605928862,1039758330876069387,1147131453356330489,13449915314195247805,1277535055096212977,13411563127174260447,8582697038345269477,18038006858805652251,8880656436258606157,14330431396905281247,13221116393119459509,6187747607274483187,1966749023058189012,13164501299979806431,9110205590452747195,3445531958194339087,5619177178440839860,3110768486483208732,11416050485093852895,16079240687592190647,18023367698162627302,9358323593955460445,1980344398939512313,2820535223]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_79 : List (List Nat) := [[w4,w6,w5,w607,w18,w58],[w100,w4,w6,w5,w126,w58],[w334,w100,w4,w6,w5,w58],[w100,w4,w6,w139,w5,w18,w58],[w103,w100,w4,w6,w5,w18,w58],[w111,w4,w606,w6,w5,w18,w58],[w111,w606,w6,w5,w18,w58],[w111,w397,w4,w6,w5,w18,w58],[w111,w397,w6,w5,w18,w58],[w111,w4,w5,w164,w18,w58],[w648,w4,w6,w158,w18,w58],[w111,w4,w6,w5,w158,w157,w58],[w4,w6,w5,w158,w157,w58],[w111,w4,w159,w6,w5,w158,w58],[w4,w159,w6,w5,w158,w58],[w111,w156,w4,w6,w5,w18,w58],[w111,w718,w4,w6,w5,w18,w58],[w156,w4,w6,w5,w18,w58],[w75,w4,w6,w5,w158,w18,w58],[w4,w6,w139,w158,w18,w58],[w329,w4,w6,w158,w18,w58],[w111,w4,w719,w6,w5,w18,w58],[w111,w260,w4,w6,w5,w18,w58],[w161,w4,w398,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_79 : LevelN true s16_T 6 s16_d_6_79 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 456 [12704744874768906530,5430034156332380384,13372829796994229322,12912300330750939665,7922369584299106193,16815206324185472821,7751375812236383153,10563553694546884411,18046321448459782073,16027740840657538669,14186106216876793673,7717256262498333603,4211346324933290795,1903720846395796979,13599378496579615246,12593999327675867303,16081071917387945513,697713656183173298,12012894673176562272,12889067982309531873,7709157552070048944,765860034202920458,16163518020756155179,18333573725819428640,16097690030394373855,1958502680638431888,5616867717379579851,8154659032993149851,13448470725422609073,1232708346347956151,18137111563795614491,13501859795449137181,13527609022134679263,7743573090033250740,16096720606233042599,3120833952787435734,3618255494543536565,10570715031605525131,13334696240967890517,3313539981232219316,11572401606222351179,410636772791304373,6876416100566285490,11592442077288036063,6947398498038867616,8193458089380687930,17789059571150131254,16114643744628633079,65865210819290870,45044503390904107]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_80 : List (List Nat) := [[w161,w4,w6,w5,w157,w58],[w161,w4,w159,w6,w5,w58],[w111,w4,w398,w159,w6,w5,w58],[w111,w4,w6,w608,w5,w18,w58],[w604,w111,w4,w6,w5,w18,w58],[w111,w259,w4,w6,w5,w58],[w111,w4,w6,w5,w157,w58,w185],[w111,w4,w6,w155,w5,w58],[w111,w4,w6,w5,w592,w18,w58],[w163,w111,w4,w6,w5,w18,w58],[w111,w4,w6,w191,w5,w18,w58],[w111,w262,w4,w6,w5,w18,w58],[w111,w401,w4,w6,w5,w18,w58],[w111,w190,w4,w6,w5,w18,w58],[w111,w4,w590,w6,w5,w18,w58],[w111,w304,w4,w6,w5,w18,w58],[w720,w4,w6,w5,w18,w58],[w163,w4,w6,w519,w5,w18,w58],[w4,w6,w519,w5,w18,w58],[w163,w4,w721,w6,w5,w18,w58],[w163,w4,w6,w5,w399,w58],[w163,w4,w6,w18,w58,w185],[w722,w4,w6,w5,w164,w18,w58],[w722,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_80 : LevelN true s16_T 6 s16_d_6_80 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 392 [13460030833212388154,8920376516399507127,1998067087179297514,13527114396286558906,17556915616929754610,916114346474081901,18034413274833614586,15544095822707240301,8867173939419838397,2242646716236162783,12370013903213754079,13240520925861608219,16072930178545511921,17832256572146709990,6187855202861440109,13400143204808309464,12334782937759278006,4285012652701507447,16122726115660755895,4237445193595223286,2136161752011444947,2985163050433457065,14557407218860256022,17959883484501341567,16100849341107371373,12805887899507768754,16027734197371798634,16114103403927565114,5960260727074271586,1036774265541576475,6572077914792342827,16369357909605976846,7633440804348598400,6221207630379580652,16078099918037679147,13093570186288739254,10748926825758082212,4256291689393961755,8616991241992599263,1331821813120760187,16078378577832632166,10092110665215774914,7318602922876168979,11868314389345252949,3413885544274517]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_81 : List (List Nat) := [[w723,w4,w6,w5,w164,w18,w58],[w4,w6,w164,w18,w58,w185],[w282,w4,w6,w18,w58],[w4,w6,w261,w5,w18,w58,w185],[w262,w4,w213,w6,w5,w18,w58],[w75,w262,w4,w6,w5,w18,w58],[w262,w4,w6,w5,w341,w58],[w342,w262,w4,w6,w5,w58],[w262,w4,w6,w261,w5,w18,w58],[w4,w6,w261,w5,w18,w58],[w724,w262,w4,w6,w5,w18,w58],[w262,w4,w6,w5,w165,w58],[w400,w262,w4,w6,w5,w58],[w401,w4,w213,w6,w5,w18,w58],[w75,w401,w4,w6,w5,w18,w58],[w4,w6,w725,w5,w18,w58],[w4,w6,w242,w5,w18,w58,w185],[w4,w611,w6,w5,w18,w58,w185],[w161,w75,w4,w6,w18,w58,w185],[w75,w4,w6,w5,w341,w58],[w342,w75,w4,w6,w5,w58],[w75,w4,w611,w6,w5,w18,w58],[w75,w726,w4,w6,w5,w18,w58],[w726,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_81 : LevelN true s16_T 6 s16_d_6_81 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 452 [11664089056771884684,1253884095975140848,17430652487092016864,14042121580904046362,16221475342966533651,8570550386694156865,8021482540936065876,9076753604531933879,16092307233324464432,16100420369637217287,9075795872264878274,1318165045846454800,14041981819750233870,567298162439495689,1041933382107547509,16076518551757107803,17456255689635340807,16092127837930171437,13343056604086269447,6187712054219718882,5435266467972668927,5430034155028133419,1987497838307390531,1987784940350548283,3312732959847946529,7793134741980025548,567237011423598444,16109911791284992919,3628378334984482242,3269858671348798757,631875187850423075,3151479595838931703,4072155887428128995,6578434742699472414,458797909789750707,3767101708001544159,5026217518732090171,2934291265542992468,4689455649645396292,15874609227444298207,6575330733860587487,4909823505496241591,3311731081242480641,10604644518329184269,3110642673598710827,1029442924494124484,10440955044255806809,1050098172183268171]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_82 : List (List Nat) := [[w4,w6,w5,w69,w58,w185],[w727,w4,w6,w5,w18,w58],[w304,w4,w6,w520,w5,w18,w58],[w4,w6,w520,w5,w18,w58],[w728,w304,w4,w6,w5,w18,w58],[w343,w304,w4,w6,w5,w58],[w222,w4,w6,w168,w5,w18,w58],[w222,w4,w6,w5,w18,w58],[w485,w4,w6,w168,w5,w18,w58],[w4,w223,w6,w168,w5,w58],[w329,w4,w6,w194,w5,w18,w58],[w729,w4,w6,w5,w18,w58],[w329,w4,w6,w656,w5,w18,w58],[w4,w6,w403,w5,w18,w58],[w4,w403,w5,w18,w58],[w509,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_82 : LevelN true s16_T 6 s16_d_6_82 := levelStep_fast (nl := 1662) (nx := s16_x_5) (decHints s16_P 321 [2193487073546641887,13380906458993385330,1042216744728262515,9301171140926365554,820558270781829511,4198661852960699915,11171143125772634142,17853787772467791579,3124211652898794077,3765936569157641014,13660457504317299499,11171142846521913618,1268504224718774587,16072831885315019383,10748732269418902228,1034584050249339110,2966512699650127033,8515346112875196905,16084803796012315313,13870510514383846663,12817611011633392523,65898619013111317,27027315825631059,4632879702294082742,12878423569423938308,18043073061268041202,3399057175348271709,6582938156123685564,3310905183944589387,17993672698916626509,1720196965324550269,3121047181621129904,5445104533486175578,1655354523440730187,129010263519]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := ((((((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ (s16_d_6_3 ++ s16_d_6_4))) ++ ((s16_d_6_5 ++ s16_d_6_6) ++ (s16_d_6_7 ++ (s16_d_6_8 ++ s16_d_6_9)))) ++ (((s16_d_6_10 ++ s16_d_6_11) ++ (s16_d_6_12 ++ (s16_d_6_13 ++ s16_d_6_14))) ++ ((s16_d_6_15 ++ s16_d_6_16) ++ (s16_d_6_17 ++ (s16_d_6_18 ++ s16_d_6_19))))) ++ ((((s16_d_6_20 ++ s16_d_6_21) ++ (s16_d_6_22 ++ (s16_d_6_23 ++ s16_d_6_24))) ++ ((s16_d_6_25 ++ s16_d_6_26) ++ (s16_d_6_27 ++ (s16_d_6_28 ++ s16_d_6_29)))) ++ (((s16_d_6_30 ++ s16_d_6_31) ++ (s16_d_6_32 ++ (s16_d_6_33 ++ s16_d_6_34))) ++ ((s16_d_6_35 ++ (s16_d_6_36 ++ s16_d_6_37)) ++ (s16_d_6_38 ++ (s16_d_6_39 ++ s16_d_6_40)))))) ++ (((((s16_d_6_41 ++ s16_d_6_42) ++ (s16_d_6_43 ++ (s16_d_6_44 ++ s16_d_6_45))) ++ ((s16_d_6_46 ++ s16_d_6_47) ++ (s16_d_6_48 ++ (s16_d_6_49 ++ s16_d_6_50)))) ++ (((s16_d_6_51 ++ s16_d_6_52) ++ (s16_d_6_53 ++ (s16_d_6_54 ++ s16_d_6_55))) ++ ((s16_d_6_56 ++ (s16_d_6_57 ++ s16_d_6_58)) ++ (s16_d_6_59 ++ (s16_d_6_60 ++ s16_d_6_61))))) ++ ((((s16_d_6_62 ++ s16_d_6_63) ++ (s16_d_6_64 ++ (s16_d_6_65 ++ s16_d_6_66))) ++ ((s16_d_6_67 ++ s16_d_6_68) ++ (s16_d_6_69 ++ (s16_d_6_70 ++ s16_d_6_71)))) ++ (((s16_d_6_72 ++ s16_d_6_73) ++ (s16_d_6_74 ++ (s16_d_6_75 ++ s16_d_6_76))) ++ ((s16_d_6_77 ++ (s16_d_6_78 ++ s16_d_6_79)) ++ (s16_d_6_80 ++ (s16_d_6_81 ++ s16_d_6_82)))))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 (LevelN_append s16_l_6_3 s16_l_6_4))) (LevelN_append (LevelN_append s16_l_6_5 s16_l_6_6) (LevelN_append s16_l_6_7 (LevelN_append s16_l_6_8 s16_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_10 s16_l_6_11) (LevelN_append s16_l_6_12 (LevelN_append s16_l_6_13 s16_l_6_14))) (LevelN_append (LevelN_append s16_l_6_15 s16_l_6_16) (LevelN_append s16_l_6_17 (LevelN_append s16_l_6_18 s16_l_6_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_20 s16_l_6_21) (LevelN_append s16_l_6_22 (LevelN_append s16_l_6_23 s16_l_6_24))) (LevelN_append (LevelN_append s16_l_6_25 s16_l_6_26) (LevelN_append s16_l_6_27 (LevelN_append s16_l_6_28 s16_l_6_29)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_30 s16_l_6_31) (LevelN_append s16_l_6_32 (LevelN_append s16_l_6_33 s16_l_6_34))) (LevelN_append (LevelN_append s16_l_6_35 (LevelN_append s16_l_6_36 s16_l_6_37)) (LevelN_append s16_l_6_38 (LevelN_append s16_l_6_39 s16_l_6_40)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_41 s16_l_6_42) (LevelN_append s16_l_6_43 (LevelN_append s16_l_6_44 s16_l_6_45))) (LevelN_append (LevelN_append s16_l_6_46 s16_l_6_47) (LevelN_append s16_l_6_48 (LevelN_append s16_l_6_49 s16_l_6_50)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_51 s16_l_6_52) (LevelN_append s16_l_6_53 (LevelN_append s16_l_6_54 s16_l_6_55))) (LevelN_append (LevelN_append s16_l_6_56 (LevelN_append s16_l_6_57 s16_l_6_58)) (LevelN_append s16_l_6_59 (LevelN_append s16_l_6_60 s16_l_6_61))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_62 s16_l_6_63) (LevelN_append s16_l_6_64 (LevelN_append s16_l_6_65 s16_l_6_66))) (LevelN_append (LevelN_append s16_l_6_67 s16_l_6_68) (LevelN_append s16_l_6_69 (LevelN_append s16_l_6_70 s16_l_6_71)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_72 s16_l_6_73) (LevelN_append s16_l_6_74 (LevelN_append s16_l_6_75 s16_l_6_76))) (LevelN_append (LevelN_append s16_l_6_77 (LevelN_append s16_l_6_78 s16_l_6_79)) (LevelN_append s16_l_6_80 (LevelN_append s16_l_6_81 s16_l_6_82)))))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1900 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w3,w4,w6,w5,w18,w58],[w4,w6,w5,w263,w18,w58],[w4,w6,w5,w18,w58,w616],[w104,w4,w6,w5,w18,w58],[w0,w4,w9,w5,w18,w58],[w0,w1,w4,w6,w5,w18,w58],[w0,w4,w6,w5,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 399 [2246119678142656997,13093581299538703907,2245971627369280945,16542552933824468464,13749968721195099440,12950634237423317937,12804774205648515505,13704208362822259123,819854346223415472,4259090170176217887,575988371116992063,14145537101753162555,1971199271831798768,17585388809297279835,1962192004292064325,17586129107439976933,5757063654100100115,315503087299337840,16526878798982197988,13406639551853633440,2881636218009705535,1966731012903752954,4031536727731149659,13069439476450193637,5739414666963775923,13716407525113272310,12745017595889654587,4259063489791756283,17680763659821995291,4259896058583967201,12804778154316118043,9167951270212678577,7285481810344705833,3718115760012458389,1015961279361381014,15661712452349245113,16265096620890765304,1006884430221622160,16072946376272040764,16366294950453454016,7736073597882141536,6336567473538272787,7786147069980521011,12804775617358013315,255594618262778801]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w2,w0,w4,w6,w5,w18,w58],[w10,w0,w4,w6,w5,w18,w58],[w0,w4,w6,w5,w56,w58],[w21,w0,w4,w6,w5,w58],[w0,w149,w4,w6,w5,w18,w58],[w0,w4,w6,w5,w18,w58,w129],[w294,w0,w4,w6,w5,w18,w58],[w201,w0,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 497 [6152796222317286667,12913325988797781401,13897989375201778579,17346004538871570330,7750942996126305076,4123357993410532879,11367331311060568355,9651844567761727938,4259027815297656115,1399320024815117091,3699126562137541390,10291202006555172402,12758164841738345230,13492518517971218657,9910186491438100705,10498938069906276575,9431028549667639519,873911296758964664,17357919815381135794,9347286454825925901,11597019420891002939,12948330786357096680,9168046498229459731,10995706270989924486,12804773550883058104,6508366725984882163,4147850068932837273,2375529219627192835,10779758210476930202,10642730039581310876,4151208571750125083,4148326388837775657,17297818025658128735,4744393437878427122,3683157193107773428,3827559814444990687,1962192003457401301,6166717359203898425,10562446987606463897,10607019154774660018,8734202858893869881,3999067886257588631,13308294348598819117,3698366047048383544,12951737759788387058,2733700589395620273,11838427920993579068,16713847004776840243,150004611]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w0,w4,w6,w139,w5,w18,w58],[w0,w4,w6,w5,w18,w58,w185],[w103,w0,w4,w6,w5,w18,w58],[w329,w0,w4,w6,w5,w18,w58],[w3,w4,w6,w9,w5,w18,w58],[w3,w4,w9,w5,w18,w58],[w1,w4,w6,w9,w5,w18,w58],[w2,w4,w6,w9,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 454 [17350334604385209484,6971784317451158874,327820180150161607,4111378094137256132,878449175930777356,12948096067757723871,2170954575063003569,2838992573896009308,2718782142786511073,13992136425945252901,2950483590899121701,12817942670799427010,2360363509744352035,6973364487030097238,887423280426341644,5488799683110976268,868073160770464812,3183050067742345062,12105025847546790116,6705280185614994988,2329948217380965420,1105971899887055520,874738129422132512,16224042494709526754,16285283040004077344,15792796725491874036,3137667034036417339,6379038307157336287,14030167851022857515,16203734971909354036,16078612304403730234,3137652360679177440,8716311547930867775,17307302045731926245,15804216440116277925,16086212858072489771,13308615303269398000,10176639665730074803,12621495432967468003,3606880382267415339,3462407055905745766,13067543678936997646,12627795247291640722,12950296111317496636,2034096116204540920,17887839464323920355,500732931693843384,13142360293276057007,17357718145232974102,49146]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w4,w6,w9,w5,w56,w58],[w21,w4,w6,w9,w5,w58],[w149,w4,w6,w9,w5,w18,w58],[w294,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w89,w18,w58],[w4,w9,w5,w89,w18,w58],[w622,w4,w9,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 423 [15633657755907660680,17419517806142614920,12880044184222334100,1287763967891946481,9563494438601982342,6811714086116987359,13684368851902521212,9491310219472952196,4281786072432250846,18379717002949104095,16724154728363015035,16735972116657217008,17807760262449563760,4551893155971178411,18283244354877382488,12804608074584768443,13326964506735719352,2440707152099095432,3767950718345989117,12929601278915485454,12871061449829903346,1960118870459227645,16369755857257804211,4111278071017436033,8302106846299143970,17502443171155820751,3593638869808746376,13068305303151520569,5959717316121538130,17344119412343616811,12876648087794656029,2159107782478082544,2088599162469417139,17560409244007349035,17441969387981450028,16070002296378827450,2602503010079912257,3364870613266661042,2157834876770835435,3110692899276598084,3107115595123047215,16513402538472849887,18281130331051077040,18352929136165384777,16081031536482134873,18355353626545929537,6193608316617995533,2159165705462763999,13352921360899302693,4751933067975586737,1274830111579973339,4269965291749285691,1962212308855495451,6971]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w15,w4,w6,w9,w5,w18,w58],[w4,w175,w9,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w202],[w111,w4,w6,w9,w5,w18,w58],[w111,w4,w9,w5,w18,w58],[w4,w6,w7,w9,w5,w18,w58],[w4,w6,w5,w439,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 435 [16092801771665304363,3654155891845019217,12949358898181792611,6313813018244526513,17940019227302711989,13142263135449338549,12760587414489903794,13569872528032472566,18427708359236853341,17560011856448060378,18157387510456512797,440783006245867349,2161642479588669413,7052420529092557622,1953220813873172404,10817078748688305979,17358327983298517819,7052403533952827179,2185005260537539387,14275833232752817451,16129112043765308272,4079995366411030113,3110820978431896388,13065421569783787999,2157630899801174706,4198269780259842855,13002418977554739891,4263531372501777842,10084614196289463691,5959717316121547445,8094971783399418638,17594240823924824859,8205465629293704989,3165180005128663736,3962973243937306687,13795053317345424751,2160235442440461554,17574497230171089688,12343224094751173528,13497195500681682859,12877060030061878778,9358295436348797626,17488752915326649014,16111660645550369766,12386865459868007041,16380525207933861487,13104168008021661825,13669341723710141634,11474524795985862130,2161080971979633467,7195360495579159528,16357083870907143862,2177547100044904944,16368647250891181019,3331431389501502674,12919502638656719835,10511176453422691125,16390556394870873587,3]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w301,w4,w6,w9,w5,w18,w58],[w301,w4,w6,w5,w18,w58],[w4,w6,w112,w9,w5,w18,w58],[w4,w6,w112,w5,w18,w58],[w4,w6,w5,w18,w58,w730],[w118,w4,w6,w9,w5,w18,w58],[w118,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 443 [6570517809427789139,16085480297855149019,2159636410319894161,17450096741917508505,9358258052952900637,10511184453500288436,853746574979698235,18343688295003010358,13308386890456435668,2157422926925880116,1881928548476903417,16360226297359802847,2531904658035777009,16130499285567454643,14275832238136932945,13309043689779224348,11664282602569776568,5828674087940567220,13062160708203459411,16203815075308317522,12997915645747257146,2159055867626779314,7574482422924526442,10511176384256883675,3936673145101082416,11255509347245088526,4670042862810697203,1025415398468673363,17526393596267663839,11279822314870027020,16112950508150333349,18258120279991040849,11664158988523333149,11664315467069791739,5443544860806843245,18348192272538448099,13410345235039386141,8583301116136732856,4748797335468017528,1028560425488772942,12991554190738079814,3115116506255658565,3936673108365325167,13299656757039970671,4085812360308798397,17535032573189893390,11469308897904256029,3966424284607815162,2157474103624327027,4991411443870064491,5900937041881093181,13093165558183232612,3661677509088664389,16681647443361674639,16086367379910766144,2181763398002755441]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w505,w4,w6,w5,w18,w58],[w4,w6,w9,w139,w5,w18,w58],[w4,w6,w9,w5,w18,w58,w185],[w103,w4,w6,w9,w5,w18,w58],[w329,w4,w6,w9,w5,w18,w58],[w4,w6,w9,w5,w18,w58],[w635,w3,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w29,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 487 [17992407398130053859,6571678978206313245,10877095475735278427,4335625166763821027,18022906788887782187,10948782499972496157,12817030894548836236,12877381180158082109,15842303795689889277,4446010350480784975,1036685662176129503,18053275003255184347,13671244476947163677,15832120488289743805,16555896531693257183,13803847316871777776,2157826358531333625,17883729377720136387,3121756830245955613,13145056699095564767,1685368664914206192,16121512226248056689,4916173634124249025,16130552938673770975,2160443300001985217,12948333524512881596,15784608640974724593,17491336622216495583,15811494346633186589,15122838088381249075,18281150689209859506,15784602693500829654,17892603897579028671,14969118252693707548,16130725213191433663,2159935477348000929,17602233241038872331,10661376973850004253,17488087947739782963,3528884727868007772,13555254804899443616,3295988078077001071,3080362024602902543,12733585027500203806,13970126067796612960,3667392332474219963,5900704736106724126,3905869502781281589,13092444275692248846,3761694738549552561,15841127687544484787,17488235688371665775,16080994710830263089,2012294480994154705,3142701043315325739,2157802751771988447,12745516160710814653,3156211830531471026,5255949581884242219,12879118315686781151,16130805764852620784,2158065476682526417,6455013835515228686,1021001355179991891,16078661968551680827,9185]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w4,w6,w5,w29,w18,w58],[w283,w3,w4,w6,w5,w18,w58],[w283,w4,w6,w5,w18,w58],[w3,w4,w6,w637,w5,w18,w58],[w3,w4,w6,w5,w347,w58],[w3,w4,w6,w351,w5,w58],[w150,w3,w4,w6,w5,w18,w58],[w150,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 518 [16275812433486891250,7934762760253071140,16130809905880806690,16275772528926599137,13699370300819496745,12901498796472486923,15905351717779267408,2158595183112731469,845512475764788222,5456967794724441019,17428731595102837515,12983629184728243696,3160607595215920624,17488239253964109355,13749967622196911901,13182562962767065777,12894565191483596274,16078622328753957675,3143264040658319601,13771430120304655147,11037076608173334315,13055916756795596274,15933155752588287474,6557291616542965023,13020191157649083227,811495515197665460,3398974183349169652,2355586427853587131,9236315184676339145,814201751968165369,3106405242971564811,814038530630822684,13478077613449347807,15128204336034528220,2790245909818140203,15000909827023773921,13052163123875016930,14101247293615420242,2390019630357957668,17082891287545172447,16131944385678858767,17371192088517803778,12912296989321797933,3584532921122888497,12876269285920709135,2427931486263096033,4259258576808035036,7722366105721670414,7722250451898146290,8266164898872090411,10032677952186356447,10082868227270720395,13369947841457950523,12876832244449338296,11597818039988630195,10461284146087595835,3143844563077214898,12948459306811055915,3143780488716407218,2501819047651488831,13691751987282096683,1359853171433255602,16225900095811431932,18379998282936560427,17467925769180097475,13022829162845049389,17849377599686585847,3450089342570803757,4768742195165342617,8905062183192832297,13387679018349109983,14031575538770586402,9380420380305554345,175864746]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w3,w4,w6,w5,w18,w58,w133],[w4,w6,w5,w18,w58,w133],[w364,w3,w4,w6,w5,w18,w58],[w364,w4,w6,w5,w18,w58],[w3,w4,w6,w62,w5,w18,w58],[w4,w6,w62,w5,w18,w58],[w3,w13,w4,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 417 [17333807408436157725,17306760573729312285,5849596812648640847,3157355374435052407,17952156547687833412,2135319750339665298,3834139717049983711,12847684255663598379,1004815856807686579,2512858087859249038,16452464048822554237,3310959495481406544,4748912715972760818,12991528403668452910,2245936179473304389,3310905145908236976,17085297144345275155,3104654399075199771,1005066889061380793,12877887771289771846,12912628423812363330,17600699857577415346,5424038470433992601,4950780101858646852,16102371990160193806,4748797325555430450,17766485284976977694,16089429485299404682,3313789366423125201,1359964981862300624,8155446861610586355,17490048972820970027,16098384887733494573,16096760016250586418,5488528078241634098,3665693920171930335,4259027815832089802,14141154364453825323,16090572978546486771,301177344062283314,17946698435414541023,18033589349883261997,16097041533632468013,4370453454508435266,4818636733433496485,4818754539581667258,7697828215867583995,17317149757029630687,17461264167447696685,6603886415457957165,17847800375268756347,3311362746569265040,6220279615063829077,10728101154800971999,12948327333204722399,3312857319160864664,16085702511426723667,3310629628189488978,5971524857775201157,3049745342634081081,7664812514038495]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w3,w1,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w34,w18,w58],[w2,w3,w4,w6,w5,w18,w58],[w3,w10,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w56,w58],[w3,w21,w4,w6,w5,w58],[w3,w149,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 502 [6220350225300940331,7393043746022372249,16069009181990852971,3138197443676053298,13338515424085751129,15361208529305837811,11040894947664909113,13118478067258930370,12745528585934233776,16366154571412190904,3640004909367157537,17560011807464273205,17487674192201774381,6455394830027937329,12913325549369029305,17987644888080784275,10823162718760539693,1831670445185818379,1454082177782692110,7124655656011940665,13070254415953202835,6633225172379707576,10019967572875021874,13056819524396018539,3617430302491227442,10441611247469519650,15071017837367779105,16110449952214625790,16113073385963910434,12804651692753548338,3312565007628836481,11446478480614488549,2429857123170397688,7124442940585008155,15170636950017012154,17144516444140875214,15050925485546512632,10240607317141808048,16096478565956070905,4912854566400785442,1117600484837744344,2198798654792929162,17560163358975035707,3311199482908759597,3107891520510025718,11050237281197949434,1114979366615982131,4818756279367322018,6425424104278022549,13338515424085709461,3524394101849170163,1022836878188114655,2177218852803190256,15217087302319699851,4043724300672529119,2175927873019863775,4259062895004005685,14619]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w294,w3,w4,w6,w5,w18,w58],[w3,w201,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w89,w18,w58],[w3,w15,w4,w6,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w202],[w3,w111,w4,w6,w5,w18,w58],[w3,w4,w6,w139,w5,w18,w58],[w3,w4,w6,w5,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 517 [140378314288743092,6166185671874287001,4292421727825897769,4138968600101992975,3312694710144415263,5971541330520891236,3524513307612471193,3851386421785341427,16117853033273216831,4947405998801750530,7434864862111159098,12804212816078654515,4072488673473710387,7804547618015731470,13142260983615392555,3112533467788424802,5834046840066763622,2473931232683950123,16081002640164385465,5959024453493074034,13406999674111259150,3145533389643297457,17488240838054736607,6153662149809613085,12879417383544644907,7740327724009829986,16083113732349034539,16513430026371939442,15505315945700766640,17636348115213803307,6137101596466370093,2157315160275907295,12807990066818329582,4818617466558265202,4913461463739543035,16513391892196181035,16081121041952681456,3100778863855874098,12838402768894079461,12691041174596858291,13065966457115308722,13187313635724390226,4808399036849246642,3158199791185240799,1359966910391644971,12876834507888218810,12746771288877547217,3125325379392107858,17753961289204141141,17636856465409714221,14367825043995248685,11838392733953625629,4123481574903275404,14178093774553669596,9430271691204965300,12829460308818797765,2842349787287662064,2775025660560858948,1019927735486917444,6877804924840829532,4259883541558637867,2652288244965417202]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w103,w3,w4,w6,w5,w18,w58],[w329,w3,w4,w6,w5,w18,w58],[w4,w6,w5,w138,w18,w58],[w4,w6,w138,w18,w58],[w4,w11,w6,w18,w58],[w4,w6,w5,w18,w58,w644],[w4,w382,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 353 [10965693908692787894,5519868188311708870,6666136228493536755,12804212804567771947,7371508054120120867,8556889821454393164,2512858582520750556,3312484577757230152,3314023028769959093,3310749103682674455,17483009076034190040,12877360582603325213,2648744518454288978,1014002655920090894,2310080708567248754,16730294402983059246,12913547737217043251,12803895227546547040,12727143075723947507,3314301552342184883,5273150854656887593,5433924950145818379,13094095928537324363,13371996023890949045,13516110671281053504,4504407898636661171,13588168333781336799,16086456409133020081,1948420313610272658,16080715944160321307,12949435383479661474,16081810995141522353,16529709268848211618,2162261213493681760,15290534435680870263,2194517821140184643,12890555595595473636,4440801412744764228,3310679209535528755,3310624785598116778,16083389609311673290,18348473479802861986,6967877559928945197,13093566873454988091,16522382306765419953,17560343791224861630,12948888738992900909,1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w13,w1,w4,w6,w5,w18,w58],[w2,w13,w4,w6,w5,w18,w58],[w13,w4,w6,w5,w56,w58],[w13,w21,w4,w6,w5,w58],[w13,w149,w4,w6,w5,w18,w58],[w294,w13,w4,w6,w5,w18,w58],[w13,w4,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 429 [3310768671995657923,17294784716593312744,12889176704717466157,1016462985689356501,18358557605833161611,3707920414889179949,16080335064251532268,17526517573087996338,17356658227867859757,206915520289128133,12950295211924992854,18099402521685208563,3310342989908329183,17294784716593312760,4039234917683673645,2432721012709769951,3801846347278303967,1958651059481882099,16773988798397646872,9563494438601982225,10133907365051948814,14041975734019234622,1953188431834066561,3322317873379590879,15763407649641186015,13284357438393036283,3312539928573266821,7651036455498866457,6911013519050174696,13601679269567562672,17560014006456136625,16139825736803408941,11469874348172374226,233785717733002802,3313035479761789663,4768742224761819965,13748841909574303429,14043133189993405235,9474498239987920377,4571043817516621619,15195059509479157235,15623795443768358195,12889193479431082706,4268157964565855951,14629199544357603,15052043901764596535,16107172643162369522,4238695584246936530,3311648092352476499,2493637337398990269,16078639216885744351,12806199803918362114,12746852906142805491,14831161914829156787,2016818732834041342,16077338244427210523,13034225616786760418,28553651]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w111,w13,w4,w5,w18,w58],[w13,w4,w6,w139,w5,w18,w58],[w13,w4,w6,w5,w18,w58,w185],[w103,w13,w4,w6,w5,w18,w58],[w329,w13,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w58],[w4,w6,w30,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 473 [2512848260765199861,17934142399173016244,16122374271604334125,12951757552104635618,6909330223304420849,12889036415154024238,16076508901732645562,13794486273579268546,4259027815706209786,17506300026550285023,15820049531719597869,5705496441206934668,3314307106618497221,11838398915815443497,17023264412806384780,13634351965468044787,6337373832724005599,1093803825867310476,1147356992679652588,8024549136825974464,13885603562779337261,4264333002719458917,3311770002291185093,3311766802114207647,14042131476561190843,16081787964476042751,2721281580507803123,5905027649212633823,4467556396515575132,1170371617207872512,12827341608449863695,3178187004646240691,14285486131079632620,6125985332255337570,14218641129286348012,14253545038632171726,10583437324690050482,17600849171531875012,14036403782102567725,14033448297283988990,14047535439698275838,4228010638962926,12889114166754738426,17438207491866227517,13096753449106857728,7998666505140154803,817735319113654827,1092761343933964303,2437256347678412576,1170371595732975858,4464486762093469676,7162161783220555664,6985464645829072049,4464197559263120203,7137751945057656752,16097606734921982222,4463069162940296451,1040054296970979040,17490678219198222817,89497716220857629,16598248557498250543,9356779861257745,4465554195271062495,5829436094184284225,5410425532102829654,3116561797255402463,1038383038631252959,481]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w4,w30,w5,w18,w58],[w406,w4,w5,w18,w58],[w4,w6,w5,w18,w58,w265],[w377,w4,w6,w5,w18,w58],[w1,w4,w6,w34,w18,w58],[w21,w1,w4,w6,w5,w58],[w1,w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 320 [3313263802412831711,4466466779716249179,17429245491029147857,16086400626195493181,16573526256345047331,14141859028741649,3174459262619624415,2190634942917900719,4463881222555464417,1037837681531479138,2584860638726472161,12779831126105587304,217306511761103636,1037244170618406158,5410425532102823520,15361209534564397286,10537845751808504543,135422869527215600,7162445323896677918,16581752341997155166,13996611373224177168,2171824639942980065,4463466551334273854,1737851487544992242,16077311973731829432,4464107238822113555,9913053834579796258,4463375749279220105,16126488748722544899,6944798235604095539,513305235614326672,13838739079035744265,8071526984199585273,16068919490829615631,10848490027920394787,1015961276785049072,16156860336458610361,10016158403976366480,0]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w201,w1,w4,w6,w5,w18,w58],[w1,w4,w6,w89,w18,w58],[w1,w4,w175,w6,w5,w18,w58],[w111,w1,w4,w6,w5,w18,w58],[w1,w4,w6,w18,w58,w185],[w2,w4,w6,w5,w34,w18,w58],[w2,w4,w6,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 393 [3977768293253766915,7738873573362644621,17515588567672515345,8071615873846141245,13897831650352431920,3737721624071111476,7308502028316061705,16095418889292633390,10172417186057840419,16081812356978029279,16217014979713310771,14068666563115878611,16200360397963136497,16108537309569343777,4465547790434463283,7629541255479361,10215839144865956791,86659091510666207,7738874054399004000,17333543564026407697,4463071894897221682,10608622582127069716,14704800398439936,7729370965264264038,17487580723798904171,12473571290940199229,12889188816258979584,2539463601524194810,6921102305358722015,16109725446956924406,16072768754363031843,16155324401686621682,4473556431764840758,16072008289619414512,13308571403890505283,7502459208294330368,1622489880481630987,10681959840053507606,17346251540013146880,10029851947506775101,16416814645832310539,3539340982620458593,2662490768125423160,3698545070047319007,1374499846110458131]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w4,w6,w5,w34,w56,w58],[w6,w5,w34,w56,w58],[w21,w4,w6,w5,w34,w58],[w149,w4,w6,w5,w34,w18,w58],[w294,w4,w6,w5,w34,w18,w58],[w4,w6,w5,w34,w89,w18,w58],[w622,w4,w6,w5,w34,w18,w58],[w4,w420,w6,w5,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 421 [9864341071539736056,9332551223249830369,1767192121275929567,2168293963625248798,18038006764631774175,1563113619335525693,16072938411992068443,17910344987457391955,7196477592682231101,4463370025367387633,7196553253410628068,9304023282869329796,6594598455705960718,2386488757715473896,4464865890793666578,7196635922465808246,13131924909662277514,15187894902953898216,1014272049063594852,1009654181252524939,4162170722033327928,3767950719279578611,17743617811806171150,17511684615337626880,39242673281832765,3914717932961333298,3469810152651108360,821381378393273143,12901462130289221862,13045615352566898992,6995889519992712016,5815848112497090315,1536626807689906997,10020703440951566110,16361026592643609313,13069646674071068848,15127785440665602896,7359593441166143969,13071147484528567819,1267549924163390288,3508315602502422710,4464054467814110774,17531775236510548965,16068928592707004701,14183300936535948147,4356070709548235569,4027359]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w33,w4,w6,w5,w34,w18,w58],[w33,w4,w6,w5,w18,w58],[w4,w175,w6,w5,w34,w18,w58],[w4,w6,w5,w34,w18,w58,w202],[w414,w4,w6,w5,w34,w18,w58],[w111,w4,w6,w5,w34,w18,w58],[w4,w6,w5,w34,w18,w58,w185],[w329,w4,w6,w5,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 489 [6002560190439634531,4463083121556525419,6043610927339725815,4890696116908111935,3495883056773062456,6113133146187858911,3157583960319635683,6572356368258614047,4052661887902108555,5573272659264750260,16085771411023670067,8448173337862862915,4464147217269382963,16090595375055160103,15182998508034767219,7511428896361329332,2532020491225653068,16151298949431410611,18428839488865517040,9817267422212683325,3833492734575267083,1637766410857739477,5572313626254300849,1953280547498033229,4464430891343035895,1530643378280985832,4465443136121729248,3459475064493235990,13276032122716115637,1953278422647299840,1818873747012076551,16145429622232974400,454021971561153329,10655240763270825312,10046124360152464883,11906937835325616608,18118226656253145311,21673905342486077,6430567538751591391,10655270719885753840,690140533290372663,4467135284798753632,10655292019537338152,4464964523396775419,5587678480913457641,6043564772193708877,3908557933123669507,347539319065665483,1978016882350747725,16217005644790933275,806197112606753313,21788188447126982,1040054295449412575,300120426361524320,4630830319199629380,51337166600613940,12709158904539251470,2166477930480562672,12686395925818552806,1035934251112853680,18089869121204705]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w4,w6,w5,w180,w34,w18,w58],[w4,w6,w5,w180,w18,w58],[w4,w6,w5,w18,w58,w731],[w70,w4,w6,w5,w34,w18,w58],[w70,w4,w6,w5,w18,w58],[w732,w4,w6,w5,w18,w58],[w434,w2,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 424 [7196532303829598979,16090616265811638324,17330941204530855539,17345063545764563005,1255167292861551677,8939067892222452587,11570941456574393843,4347063477093819197,4463123318881795571,17772294132349525847,2899748993709865533,16069081231165961099,4196784910001809043,4463076783544203872,6572080842223321130,39277914893104563,9761683047597663115,4984994298442560228,208324994850047246,12991554190739551204,11808160484625242949,910816948521422091,4464053356052114193,4463979223529325398,311838196713643800,16430028866548347760,5594560650708018272,12991554577102161166,4089513714027617093,8089940414698644191,2162623102370266615,4748797658949173735,16083815383362388014,16139280329412066979,3797479197002903731,9453111701060337139,2175250761942841395,12898364171740028938,800301498632368304,1013510797399886620,12961079011564284683,813812274574592770,6128004204476874937,4254509782296890123,8880518707736939323,12961284482849770393,4463261550911732120,155]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_19 : List (List Nat) := [[w2,w4,w6,w73,w5,w18,w58],[w4,w6,w73,w5,w18,w58],[w283,w2,w4,w6,w5,w18,w58],[w2,w4,w76,w6,w5,w18,w58],[w4,w6,w5,w34,w18,w58],[w2,w4,w6,w5,w41,w58],[w2,w4,w6,w5,w43,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_19 : LevelN true s16_T 7 s16_d_7_19 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 457 [12733281292289563611,11834884836764360178,17855281444918019039,16100646517328362301,4467487129680608691,18281064617495224076,4340904560087245885,818597366641975164,827604535597063947,7693238450626544607,7389349192616625119,4463081266130653547,4467223244838473692,6853901057226906876,2045396378692345628,18282648420281613749,16100641079704910960,4464426086389641939,17428704001466294109,15266952586045078975,4463562800202105528,6753943546649914269,1104151154144441131,17632355292009378999,15266994640585211197,14823542917995375437,18280361438662753719,1115890996188487229,4485014630924597191,7934762760305630987,819926370923645803,3101585484512747264,819160290758226399,18136189998974614302,4463270519563320893,16121638415531481502,845478528303078115,10393737150844886795,17420118819690336028,4464110509483843133,17560589257956793310,16077637299828948541,12987817042121024243,16122129368742097887,14270512416662738419,1636603008906031281,800654737761486513,11474593240074220511,13780446360155387439,253856543363981795,10511178390444303920,3921372894362148370,3796916109576967654,814609696727802847,16072145570075238171,1085702980935481059,16086291568386591510,351279937455322079,16226717093302652400,1298407857657045240,351069999492030286,16244569574368890357,13669515358010323127,16767955723546934768,5618245891159428624,12704085022717556624,1779356757199132857,11004933777189210942,5616283130876965259,351117360147426256,1246916644298575358,5616183947686230193,13118821935369548065,24822]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_20 : List (List Nat) := [[w390,w2,w4,w6,w5,w18,w58],[w390,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w58,w59],[w4,w6,w5,w18,w58,w59],[w292,w2,w4,w6,w5,w18,w58],[w292,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w77,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_20 : LevelN true s16_T 7 s16_d_7_20 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 448 [13885746499285812224,16216172880221745329,793723199311753392,13827140523241894064,13477879294562382304,794345332299793631,16121638242212728314,845429118999304212,1504019816910216971,1503956182417624571,13419106201184963421,13094879316981709748,8164456900780510715,987097117637739487,13515624498733255435,12685244913007338719,12685243773416294091,11547878088562831360,18425316152196467200,8125687732776177213,3746700079994368991,438220257932936415,17347933868589445188,16083468232979170365,6944716810024646180,128674604561616371,2656843340001201648,1159307882118799371,17393710820986248960,16699996093406047021,5048049397005606720,16437699801120632835,5617203576845782514,5048049473796826883,5022722247174598208,86940104306765838,17419926884285894128,1013315640796136269,882125748798813872,18136196913034419979,811774344119975741,16121637623736520176,17600068099690305332,5618298668673425981,12989705155679216787,10440552622793115061,16102372045460838975,12920246796907608628,424497739387007200,11402535655142276592,523508084370502623,1174873048178719552,842258856691425229,447227457069731322,17537123340924044255,5619610753726010189,2023327826939189747,4962927472992732383,16092573064747044339,9533543611075880516,4962865969043686623,822770508376591867,11]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_21 : List (List Nat) := [[w4,w6,w5,w77,w18,w58],[w2,w10,w4,w6,w18,w58],[w2,w4,w6,w5,w56,w58],[w2,w6,w5,w56,w58],[w2,w21,w4,w6,w5,w58],[w2,w149,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_21 : LevelN true s16_T 7 s16_d_7_21 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 434 [3310817388823036127,6920629510647705612,16126681331538386752,5619054508618079556,1535147619412541684,5616926478525682911,8929861781528305477,18016180676272573901,18031841526469915981,6115712420393080031,13064362009893340074,6115618178628080863,11869155154961583021,5617853551913407711,14114159077709706981,17296508873912606610,16642293718642508621,1288889725530105365,100450411969787950,14114030083448917488,17572887613778247155,4463408414086140340,5617436650717968882,5619706045150394818,3904051218116770260,16446566950061747704,16106109078763270625,1685717928854394212,16111150431115562481,6781406050912172644,4465516802744345823,4463453425507753804,17876158142574694884,1288959642497409613,5616117237768217823,17717503216971996951,17709243606895773517,13183126275863686461,8585232128105057923,9359012524297871225,17877186846049404431,9333729510138378336,16074006012324518033,5618369038272820852,17417475786099974039,4641354276519724877,4163926666860585060,17625436339367131507,17942609531197772365,5858603369279117133,1111141031647537419,16099401316823528246,13723839305925366884,14990434492141742264,8084481412466294257,598398500483936739,13578697472949744,17307579900003409720,3470109206105823309,72456742632424960,0]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_22 : List (List Nat) := [[w294,w2,w4,w6,w5,w18,w58],[w2,w201,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w89,w18,w58],[w2,w4,w6,w89,w18,w58],[w2,w622,w4,w6,w5,w18,w58],[w2,w15,w4,w6,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_22 : LevelN true s16_T 7 s16_d_7_22 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 426 [513141004625642500,13836330049446211593,23448116360924657,2163433623248765030,2249952852545715705,6115616775800846646,17951224982327713680,626002560122709581,3312067531719444656,12157338681001327776,3899051321704057412,12760587131429379851,17546080242167134518,17835625628330849869,12127623720654309453,795867464179168614,12732532895121804117,1085564191060472304,12746913270215999669,12901462611325589088,16576455149174148592,819855338156810514,56380700900782347,4464971444483319307,13045618550052227964,1203973491083905840,17346745223687046367,12920247605448901197,17420756773704320223,2356240053693463597,16075709779156684275,5616647677731217252,2169522149416366616,670457793137810619,16073735166309490619,16072002702249341588,12733528683433555092,13398403184216619803,13886117542182718219,1588456799505038833,2688068438415444782,16109573200684452619,2169894853397602739,7353078743048323083,6967456847258591713,14114089650441768438,351049964169608696,7355589792652938749,17753522251822476899,7124420770916641101,16667248777792197061,16068874386043887360,1973140]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_23 : List (List Nat) := [[w2,w4,w175,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w58,w202],[w414,w2,w4,w6,w5,w18,w58],[w2,w111,w4,w6,w5,w18,w58],[w2,w4,w6,w5,w18,w58,w185],[w2,w4,w6,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_23 : LevelN true s16_T 7 s16_d_7_23 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 464 [5616495150081837824,1031832928438193113,2025666821784978399,16263348037149151061,10635888939944136176,100450441449233139,16099532274354709727,13804903996611102580,4463567169593434560,7130938857294273760,12877198822512567519,1963655160808070994,16429263314631114527,17297030179263368688,262580161516415565,5615990195066545375,5619119145027837862,16148799427198323079,27038154877844976,4528546414630111,390210035149374725,11880267151415642885,17295542246709366792,7710409953885858381,6043639117632112143,1503936311039227650,17294477736303396720,5617908984597821005,27848438039190679,5619266238299372043,16134794311377412042,66777717126594468,17490525058310618613,13276034818112855869,1503951230867623415,17459880239595969905,5618650987893116404,17954530045973099275,16072022493413522253,16099073904021124532,6986974958887770036,4463150991154289692,18211541902160092981,670467299425859405,9803755966935307487,7689016321949335775,1588464500141322422,16069037963764370222,12988456122712111956,16241681262788730624,5616041517071141153,13033135968514782907,6985101027332677996,4467223243130823393,841959803635829518,802007952057716209,4962697567373829343,5616195808047418874,13033246132546842674,6642232185057918461,12759952145867136786,17480807646871637499,13545506010859367245,11190864534642342673,14186062388683392223,17923113763044347377,14186084495803759693,3684]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_24 : List (List Nat) := [[w103,w2,w4,w6,w18,w58],[w2,w329,w4,w6,w5,w18,w58],[w4,w6,w8,w5,w18,w58],[w4,w6,w5,w18,w58,w659],[w4,w665,w6,w5,w18,w58],[w10,w21,w4,w6,w5,w58],[w10,w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_24 : LevelN true s16_T 7 s16_d_7_24 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 368 [5616804806594453350,1040054296971175532,17430021257318478815,16266788531674795581,4777749747260804594,18266500367917571840,17717561353715244811,12127613320754612045,1924408132328354273,3473473644849531678,792898185535097702,12971492976806800918,1009666137800367872,2170457803339116555,1612484508892836070,12913266207216526854,3321111490352001874,17573448592459810015,17394685516224069637,13092269442959379533,4660185449566784277,2441336289968991040,8278003576439989027,16221511958192730852,7837634739216657985,1563113304138776830,16158072027445834059,16081810999768920128,14186072765931326916,1563130690107499787,16248532120804582987,1734249888056284340,8350020115835969294,1233565055498186977,1290307879456738840,18180465227337096990,2314903084850086369,5616567096708183808,1014272401250578957,9800677428894067595,209120]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_25 : List (List Nat) := [[w10,w4,w175,w6,w5,w18,w58],[w111,w10,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w56,w58],[w4,w6,w5,w56,w58,w129],[w294,w4,w6,w5,w56,w58],[w201,w4,w6,w5,w56,w58],[w4,w6,w5,w89,w56,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_25 : LevelN true s16_T 7 s16_d_7_25 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 434 [7049504533341627600,1977085735568560224,70926412160450672,6921686143599731935,1636601079873339487,17753196267498239665,14186068678376701261,7737190757482784267,6875707304594956747,8071860886634885120,16069032221457018907,16142589660412707428,5616474040711831440,5617434453951700861,5618712560407223197,5617074867586011666,16107548276371286221,5065979300368914370,18004632615055921032,9817121657843117389,16492178871883718461,14110490379104964080,16734599426782424102,16741654370474929650,3336597454347652595,8423102525341951199,16491951495132892663,1218250755209379462,13284357438388981240,15480243664750926724,16113402248165268339,16087752835970497252,9143678454255713508,17377760246690537249,9364355136957505377,9910561167566145806,10914621464738419679,3004733140536579295,4561572612888721842,17476326079121907575,17835977879787641697,9345224722821212257,2199996183476041857,9821090439267399697,16750661582620981309,5618509773980782071,17645014614366752159,954356253915565563,12963892237604680927,1784233710230382321,17446774390806339374,17402595252757463133,1798307492189380944,1950161931421686558,423160320074319327,1514862126770888211,17727820773853958491,17943994032752586845,1092572536807517]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_26 : List (List Nat) := [[w622,w4,w6,w5,w56,w58],[w4,w175,w6,w5,w56,w58],[w4,w6,w5,w56,w58,w202],[w414,w4,w6,w5,w56,w58],[w111,w4,w6,w5,w56,w58],[w4,w6,w5,w56,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_26 : LevelN true s16_T 7 s16_d_7_26 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 381 [2019265317178969627,1950440262364896030,16167343089659535118,4273371658083834651,1016112430165843745,1016650309284847899,12688292836276040120,2013585912697544177,449788576930729499,4259274980912096479,17644907961955704603,17415895976890027507,12759227378599666013,13461788931673927905,16139913820114909153,13784985614430487829,17965949195787841010,11175486738172679741,18155381704281157863,16109760662181212509,12780639816882092565,6769399616560520696,8364837340754680592,1576243780600061723,12807990619894840030,1853714455165137393,17304483000448212471,18383442930003025905,1978683045723879409,2728930168020252443,13196213150794441137,6590373401032331697,13771756366892830235,17466049680675287521,16072917927503836749,13222036133186597092,8618550598702067937,2728929703986142107,2729047396428426741,1576139326895808391,2728931506410053118,12708590963106405882,13093576901595419083,2729091018241267121,13127417591036502462,16119858596900167451,15903183213628879715,5617647757151826157,1954665531134238543,17392336705867881419,12806789095084727067,16126249376216177361,2430495543237726261,16081820743656608223,8584266697418939748,16102744943854810335,17645437995049298484,2548473502289580381,3701380239203366683,17371850372197660127,3881930659024950109,63432018479897367]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_27 : List (List Nat) := [[w329,w4,w6,w5,w56,w58],[w21,w149,w4,w6,w5,w58],[w21,w4,w6,w5,w58,w129],[w294,w21,w4,w6,w5,w58],[w21,w201,w4,w6,w5,w58],[w21,w4,w14,w6,w5,w58],[w21,w4,w6,w5,w89,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_27 : LevelN true s16_T 7 s16_d_7_27 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 380 [9465988634144558578,12708580438260167090,1563278293848890267,2000406557315227995,2302710679667355470,242624530967027550,2375568407343789793,9499173668018337247,8683520084725957135,6772065697575069576,10645724327714879939,9305040322951503649,9288408740355737870,8624470111080898040,9561159498676549559,14188722465882290267,2196844323601145340,1737953250145895352,1042715548765917416,6769445843691689183,5034807910442852180,2198054002864648567,9766188250765484535,8207941753484446072,9635534441250824908,9891557373427169355,6771801816068274958,2375803035161061556,16133123107528342504,8897836859055275845,1491090688264207223,9286737352029497009,1962227050086751729,5034968089051918817,6187679906018865437,1419112933390105362,5833206831135812430,5434526373170443953,18137322488087229711,1111058002893725520,12856639762941933237,16078417184250670579,3310851979230713204,16455574782771102336,6769951345299100593,17442691733365144421,11915946912432358749,16080038001919088095,3413]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_28 : List (List Nat) := [[w622,w21,w4,w6,w5,w58],[w15,w21,w4,w6,w5,w58],[w21,w4,w175,w6,w5,w58],[w21,w4,w6,w5,w58,w202],[w414,w21,w4,w6,w5,w58],[w111,w21,w4,w6,w5,w58],[w21,w4,w6,w139,w5,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_28 : LevelN true s16_T 7 s16_d_7_28 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 421 [5434502363496532843,6187729841358060315,12948329480689749534,12745738204304841587,7740302038561698742,2158264031863092913,6769493123826138065,12770866116639453732,12763519356688341779,1015577198001744660,16245576018613528031,12759232866682297840,3314525334844149270,6769305299382778838,4264363858179443716,16073670730025059249,12949176099808351077,13194266764119853939,4288468845962148723,1287813007777490399,7196491886363784127,13220244983941385719,6223398213191929463,7340604487762339295,8336641961214849975,8626495224949040955,8595980208315036151,16126330225506631483,6769728055520655459,13138652934582011782,8160097923912924355,16666448352763670798,1041656090018078192,8175079489225586808,16652955110241756639,10826086988142326203,1962191880406529247,16103547624194500411,15554724917357174117,7340693867206063293,8175685921295334287,12931487265237072654,1025435836655951351,9067781742922685917,17447472223591983069,2539464778317559341,13818415466340312031,16085579540465170295,8626428544508211813,1491091109257811895,5552359891098972523,1017464828986257567,8896715095471939352,8880557167885545697,2168220587403606903]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_29 : List (List Nat) := [[w21,w4,w6,w5,w58,w185],[w103,w21,w4,w6,w5,w58],[w329,w21,w4,w6,w5,w58],[w294,w149,w4,w6,w5,w18,w58],[w294,w149,w6,w5,w18,w58],[w294,w4,w6,w5,w18,w58],[w672,w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_29 : LevelN true s16_T 7 s16_d_7_29 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 380 [5421895308241957089,8601295739534865591,3692373334918601714,9754219442366373666,17377233579037222791,8493558496701658717,2168240163666358553,1015577198001746251,1016535741776950751,1662143207643996475,17807759992358561550,8421482885812262701,8133946632716805916,17447784659977232670,2893600302343436066,3275770372240995807,8349971074373211615,2442947071505822255,8584179824692505279,8579774518213615995,5725728686078183185,15511527431937587652,1755833432586286147,3595950543498773209,8205625788731095348,17595814563630342009,2298044435470428253,2163000916612341664,2908749277289635703,3333199316371578372,6267215472282648135,5424038470433984996,4950780101858646852,16672879363967498510,8206717895418523200,11097426530047026206,8673355229022291423,8805614412940308650,6771666279196172815,16265378056486890136,8871707440433544096]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_30 : List (List Nat) := [[w149,w4,w6,w196,w5,w18,w58],[w4,w6,w196,w5,w18,w58],[w150,w149,w4,w6,w5,w18,w58],[w487,w149,w4,w6,w5,w18,w58],[w673,w149,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w393,w18,w58],[w4,w6,w5,w393,w18,w58],[w390,w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_30 : LevelN true s16_T 7 s16_d_7_30 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 491 [6771665720732517855,17658222722141043352,16125241800664262749,16087137719901289861,16105136793963265925,1050347923811725717,6772065698677912387,10799412407661092681,12048096719655807650,3168275500527317828,4569286624379330347,17596653745702916786,1084608836249044541,17874576883524255992,16107508860220064605,3310179996623827333,6771665160259738626,16112801516571339689,16125523237856787349,17968798007925894549,12877119610778854879,18059961494675341557,1117160075103120278,11952300926960615668,1117161700839808498,11952441650154799348,4411962626177097637,12224250291966506915,7664556786869727930,13449901191436315178,8871707440438730231,12291225575193173916,9646609536453640736,7664556789456020180,18133145397491246559,17357362958975093341,10650914021944584797,819089115078020601,3433395792846632415,18018480858315225762,4277839115503767665,25717550130443743,4463069496051225351,11123322255713108130,16259884028213452554,45282944183135136,12276235032945888778,1014681057199775498,13484475877802780174,4831968456627238367,3011419270803361312,4946979280052248050,3152288523349614067,17343561399393374943,4638907881375158605,6772202922088776288,6769104421280285411,5820304364152032235,17421576271440502539,14258321019633347677,5617993193554309123,16166900047911366881,13500396727868087792,14573078451462015835,6919429033982386272,12045612397749051616,17604002092412449747,11581672723421460992,12289300771481378571,12420360126488502139,135371463649706]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_31 : List (List Nat) := [[w535,w149,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w521,w58],[w532,w149,w4,w6,w5,w58],[w201,w149,w4,w6,w5,w18,w58],[w201,w149,w4,w6,w5,w18],[w201,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w18,w58,w129],[w149,w4,w6,w5,w18,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_31 : LevelN true s16_T 7 s16_d_7_31 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 472 [144688047653642016,9646465074436965232,6769086600097161005,10896924971527052,17944241834180870697,18340310367380396125,13665574360981370973,3010057837370876321,10633248632509364145,3684211899062522771,2793135042998289887,18214210179329144514,12280236614679714909,6574478630390838077,8218920551133206711,10049654415502242319,1827881550268309991,7756252602891394554,13164774180392754674,8699137643307045096,2516489614625138571,1029767038843733471,3591021619478464499,18018417445451456259,8118219772757948765,17596482422801215971,11877645046922225757,3797611885496753962,2980813623290430206,4085577582227643898,6769515889911085182,16404066230790906749,810084587285995600,8481222805242130483,9471126099560575819,10186562102974691443,505382018477158460,9898333450061246532,16660845948499862239,6894269909767681073,16102745675396210489,17596481897674341844,17602825837500218717,8378670304741875037,16110666554485797959,17549244495127773365,3675469448253533533,3963765867488183152,3964364422699565939,29508]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_32 : List (List Nat) := [[w149,w6,w5,w18,w58,w129],[w149,w4,w14,w6,w5,w18,w58],[w149,w4,w6,w5,w89,w18,w58],[w622,w149,w4,w6,w5,w18,w58],[w15,w149,w4,w6,w5,w18,w58],[w149,w4,w175,w6,w5,w18,w58],[w149,w4,w6,w5,w18,w58,w202],[w414,w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_32 : LevelN true s16_T 7 s16_d_7_32 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 463 [8205588611515112954,6770110085889547767,16437700897344975886,16092784237176168053,5646934094519403237,14318632501690240592,6770800020277890582,6769075054459420781,6769157575795982446,11242181420526870637,10799397869606846688,13742135076971684537,16071983563446838816,6769510585618640533,17460726999916112782,10637042666306702685,703124552672468771,13717384895312694786,6771768133493591922,17874218329069331662,6838116947870056671,2308433045853545042,17997035065957626738,7737378456981383517,207794656899108370,16721295623526817824,16073168882099978463,217006072884388341,5827732714730553865,13105205216924740395,14258130436264189967,8421450366653478591,9033641272511690446,11914910559958506496,11286272661042927354,11801083612683277791,11749508486929693296,2158183399285847519,13645334844989742290,767008175391263300,11838215914991777247,3110672634676731386,16713412149270486533,6770176181351046641,4421955273335562127,8089595919740974153,6771713853094315124,15511527434558387375,6469919073442427971,17430931109765411296,16072862246894849373,78341441078485]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_33 : List (List Nat) := [[w111,w149,w4,w6,w5,w18,w58],[w149,w4,w6,w139,w5,w18,w58],[w149,w4,w6,w5,w18,w58,w185],[w103,w149,w4,w6,w5,w18,w58],[w329,w149,w4,w6,w5,w18,w58],[w294,w4,w6,w5,w18,w129],[w201,w6,w5,w18,w58,w129],[w4,w6,w5,w89,w18,w58,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_33 : LevelN true s16_T 7 s16_d_7_33 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 444 [12275215244440117162,4925352469258526195,11677686721807845920,6172967644606125130,1994280614241263088,16492171925861883258,5315560672684013489,6957113258174334906,16575251084763590822,16260077131380158624,11310191243199690656,739724720285113840,8086006465871869407,3052862496466813152,8516955541189559746,17248210583906881042,11241605108559278624,8391332985218391876,7922082696384487668,495195037236649728,17492513616497515586,11557928552294726237,1040579369879358960,5146760388293285343,6769119550703525646,464427133628900463,11592319182267888390,16115075766260351136,488041370293871781,2351494156709951072,16443839212623119362,8612978019762745375,2193785312916816712,1009650871147197156,16653753644080120295,16999683409979072065,206940212488064496,1009391660224012089,13740728878501516767,6944656186309038174,17543579306620804864,8101395479678640237,17296993578899238384,4318793837]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_34 : List (List Nat) := [[w622,w4,w6,w5,w18,w58,w129],[w4,w175,w6,w5,w18,w58,w129],[w111,w4,w6,w5,w18,w58,w129],[w4,w733,w6,w5,w18,w58,w129],[w470,w4,w6,w5,w18,w58,w129],[w470,w4,w6,w5,w18,w58],[w667,w4,w6,w5,w18,w58],[w149,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_34 : LevelN true s16_T 7 s16_d_7_34 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 463 [3963677888546288413,6559175106204270707,13866002836503150672,2469625429371245599,2108229991161643232,4528546414449925,5620421638998586141,64353198980069198,2098239687053144093,4980152495522136532,5135352912500049166,306269922557832692,4742826106299479838,18066949765966468831,15321497503010348621,288992634301910593,4866207791628709956,15124246923056136974,4900432362661769025,8205633417585837168,9454535362465395571,4629209832420860984,2098172936349566724,5867614268607696453,7922759139804503851,13192977855041723233,3683190032179573940,16084327363880432427,5608634326967596772,16437420895063158836,523666894159573681,495129898772532742,8480378174147806473,3459647584898146379,5034869894734377184,8133571767967958020,16431224942735132467,8745416122799769345,4463736119269238943,6574468993232534074,1023641692176495451,1113300839477295417,8302106775399580482,5239661366275974218,30900]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_35 : List (List Nat) := [[w294,w4,w6,w114,w5,w18,w58],[w294,w4,w114,w5,w18,w58],[w4,w6,w114,w5,w18,w58],[w4,w114,w5,w18,w58],[w294,w4,w116,w6,w5,w18,w58],[w294,w4,w116,w5,w18,w58],[w4,w116,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_35 : LevelN true s16_T 7 s16_d_7_35 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 374 [9326377399541521908,10479303779458241236,18004258008505120580,4933945039173287213,16437700897075304159,16072862315412135425,4615703090299162485,8206897099017437198,3312920863640983263,4676880795748655229,16437700898145623854,3094766673067253361,16081530932476210987,3121764474540652754,9574624486512316447,6770983567988479747,16429815286656786260,2801007050425020416,15525547106234757122,6986475767810125298,2801048125448838955,13212256577971254790,506047283320869588,17541364890256830532,18402797731356574317,8492633170333681741,2801033322471769567,6733077628336922377,6737190721891989341,3263355408693346416,16465562602355116447,4916651243801412609,14865804962800679225,17306489925569213511,2162260115525259885,4649367442745606631,1026836406426758644,16100901803984887360,2162530378610265894,7922645445390950263,2193499392582878211,2184778476356006372,17417396152114298352,9646556873777475149,8078186580691252288,1950811200]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_36 : List (List Nat) := [[w4,w6,w5,w295,w18,w58],[w294,w4,w6,w5,w687,w58],[w294,w4,w6,w5,w688,w58],[w4,w6,w5,w18,w58,w129],[w294,w201,w4,w6,w5,w18,w58],[w294,w201,w4,w6,w5,w18],[w294,w201,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_36 : LevelN true s16_T 7 s16_d_7_36 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 381 [17429103378587393522,17825372602380604237,4648944031595028369,8071862472128413188,508414468868405535,6558842270385062000,4932645970027873463,5482815412077978685,1026892518955883294,2162734496582693953,2162909676121235319,4487606414283260391,15090992902527926799,16429383170525475300,10058993238682321920,10029024782725902816,3333199316371578372,9761683163089935943,3333199315336422452,7125854013018672709,12996056684828057828,4848923103409232708,17565244877950840308,13205740772621820781,216967949908647496,645195515331622623,5618107623141748211,1027530858950002479,306354098561955551,18257016141521318983,7924953117448756723,4629760751604462817,3467262521272186688,3675468872015097870,8589332205798654832,4748447137710491395,11776336415174099454,16087393391447826176,2193785312916816517,1508]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_37 : List (List Nat) := [[w294,w4,w6,w5,w89,w18,w58],[w294,w622,w4,w6,w5,w18,w58],[w294,w4,w175,w6,w5,w18,w58],[w294,w111,w4,w6,w5,w18,w58],[w201,w4,w6,w367,w5,w18,w58],[w4,w6,w367,w5,w18,w58],[w201,w549,w4,w6,w5,w18,w58],[w201,w4,w6,w5,w224,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_37 : LevelN true s16_T 7 s16_d_7_37 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 484 [382807234791015712,12700228685105520742,14082177708922662384,153127951108464896,16150154691830059922,2555546506671133168,4901274763619951091,3953914548374277616,7922623745193164878,63332282182991906,3963731254355966827,144150380534841459,17497790803541332464,6071739462604632429,4879443605984395333,8355548597272679316,16069635180120694596,3251109450301181750,5694483988974159680,289450030714238042,10608586115177436996,8511646369963958340,5619035343353556254,1027617188505470799,7922734702157751111,16088104660179017508,9454197119212467526,17341706546226073144,5364692085521736813,12985351291058470052,3928510203160376146,9193076038533701390,4335625166680153904,9542551228771437355,11848400277468822571,7925287370883986102,13092908823691537364,4346740204098155704,5106953555953185461,1544154503173139966,5828685908630090635,3849999711397098437,1962255993389113139,16069093348329339675,12157338680998217302,4194785355112856132,6259777287041845923,3891239193089552434,217166960744346158,18038851190367213279,7922894177170142573,16532148356708033477,46243749189875898]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_38 : List (List Nat) := [[w201,w4,w6,w224,w18,w58],[w4,w6,w5,w224,w18,w58],[w4,w6,w224,w18,w58],[w201,w526,w4,w6,w5,w18,w58],[w201,w526,w4,w6,w18,w58],[w526,w4,w6,w18,w58],[w201,w4,w14,w6,w5,w18,w58],[w201,w4,w6,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_38 : LevelN true s16_T 7 s16_d_7_38 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 447 [3849998115099505635,2116119955997384499,18101901210586154979,16075156799231096173,7412703357650743910,16128918561513583524,3737709665168109142,4638760823554093880,6769815090211206667,16072034725382849188,9686662764985103974,5817321267461187295,10030514410729662175,64130587380442847,16604191883311199115,7922102696597474800,6572076430536968967,16090107318198824435,2236987608577996884,3923443642763577527,16072843789562557407,3591022243661166580,5147037641030776543,10030514071426922207,17975800735454426847,7922741551217485677,16130572223623695303,232132794005716838,16083558093644866527,3474341153374340182,7921889125365125483,19148009761915111,16138488675321806899,7922731008425721990,7922081393825537909,3546218936098939732,217020324639894321,217019985334208223,220116971705066270,16131439767911965155,6769720818157960656,7922360815843663812,5827690991328362552,217132028436966901,17331379645739942117,16098980445936440941,16070962088439187157,7880733399504980102,13854206065044079072,10767533119158693379,7419519791735955211,16072050118602812915,9718671711071320902,16943222470688140795,9718618797177561067,206953956397051389,6771431279181619002,16937479372762383076,2985307758309162219,3695605862018291423,672935]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_39 : List (List Nat) := [[w622,w201,w4,w6,w5,w18,w58],[w15,w201,w4,w6,w5,w18,w58],[w201,w4,w175,w6,w5,w18,w58],[w201,w4,w6,w5,w18,w58,w202],[w414,w201,w4,w6,w5,w18,w58],[w111,w201,w4,w6,w5,w18,w58],[w201,w4,w6,w139,w5,w18,w58],[w201,w4,w6,w5,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_39 : LevelN true s16_T 7 s16_d_7_39 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 469 [6239419908958176565,8749917054694573372,4370518557463624704,690985487317954036,17346272432247028816,1636601646979708525,18011266259658876593,2234845069540783197,10871594315145044932,907157578993131627,16160049074258105823,16072035212676770640,6770793800905263206,386729955756540029,3765255837556659679,14559673851449420373,7412819801468595699,13202423188056141308,12508430456089899441,13471638658716964575,7924647474964067495,8189478209157783545,12877274181838481203,16179021064824549458,4802771535081184881,4421962810166801887,1027879837776081124,17358126712155553866,12024403510744271469,10048730835143641669,317186037354615268,5574877888698218207,14043434604032904692,6003333119805176387,8821978441665536938,11593293529495760964,10695471572166813879,12064577595075745194,12281793059568349354,7923142078750501803,4943384462638752867,16071770408174775802,7412654568534719491,17510840493699129358,12083387299362024045,4944956568360649732,16094813953374318647,15379219180676841286,4787633605740023280,9574372461840803551,16892422640049802745,7923032136790963012,5135382613242822906,1091]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_40 : List (List Nat) := [[w103,w201,w4,w6,w5,w18,w58],[w329,w201,w4,w6,w5,w18,w58],[w4,w6,w12,w5,w18,w58],[w31,w4,w6,w5,w18,w58],[w4,w6,w5,w18,w58,w734],[w669,w4,w6,w5,w18,w58],[w32,w4,w6,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_40 : LevelN true s16_T 7 s16_d_7_40 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 331 [16087789111813565940,8359873065540075958,12816969034302088308,1109819610873422540,16070072028523230816,16072860905010944644,16086933299027772054,464427140376626102,8376871919725633702,1126276900352689968,1258298701007227488,4629782313361600679,6779015225648013120,6232510400049831736,12779832218807035534,6801337054123188020,6562108689490006497,10715389210452668763,16099082187772847583,6187767852590585782,16102741345338515345,7054077470760130694,16468377352392597790,12889584701050709298,16069095649809881876,1578052417181582565,16595294797620949323,7774653327104486929,5912771459485393278,1327209655409403429,11199871741079237134,12829385531911434930,13378907998594289136,10225543839606578672,7922080285915660514,17348477878528307899,18117403968957242221,2]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_41 : List (List Nat) := [[w32,w4,w6,w5,w18,w58],[w4,w6,w5,w89,w439,w18,w58],[w283,w4,w6,w5,w89,w18,w58],[w309,w4,w6,w5,w89,w18,w58],[w309,w4,w6,w5,w18,w58],[w4,w6,w5,w89,w18,w58,w202],[w111,w4,w6,w5,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_41 : LevelN true s16_T 7 s16_d_7_41 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 503 [89497579862040057,14784746752257430495,16072304278426166933,7923643033549385926,14330311481395727132,17963853907455068482,17983750654755046173,4463802610185228061,423070712245123383,11411551175870672784,17901242849585989343,15451582094576984588,2361793718054055416,7922051401505620492,2499715973442368140,806349627888181426,804752399546845987,16193733373248604971,12734428082642034161,12912017543585804784,12734991032596065784,17345245700116510384,7921843898343738477,9024636069035576300,7723867681935264523,3185245200376075,16072098789963319007,12835495191458660081,16193733357122674866,12886733378205609456,15483106402389176496,7300913387895910580,3396389360460256866,7923715285625826085,2500133169901207704,3509199682864357554,679463972481396914,1021963841133486175,10030399877326231263,5900604840117524191,3698393398199411555,6582999708081633334,4167763920482612403,4288798272211050270,13971202187574065166,12496908832342983214,17018753225759518815,7926199962594647602,1179374478215031644,1034938267656934879,6919024707560976464,13218836586847821920,15483097032984474289,13134260155934064718,16081040422045753088,7922028240642945254,13420804269408979742,12745516160710853104,12915748872832218802,16080994639157433567,1033389056313916374,3345596064145256528,1957689100948727519,17594232127638124461,679533]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_42 : List (List Nat) := [[w4,w6,w5,w89,w18,w58,w185],[w4,w6,w89,w18,w58,w185],[w103,w4,w6,w89,w18,w58],[w329,w4,w6,w5,w89,w18,w58],[w4,w6,w5,w314,w89,w58],[w315,w4,w6,w5,w89,w58],[w4,w6,w5,w154,w89,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_42 : LevelN true s16_T 7 s16_d_7_42 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 470 [2387102082679223842,5787427775390818306,7016808804850346832,805606743791906401,4634292269627633136,1517433531914736724,6639325936044107310,17343564229779509983,18136330354433372205,7922422654466950493,1995347708170141838,6179755484163914526,7924900341106730719,16027731755316263870,17789216801518182155,12895739821886926848,7922030757558017872,94415044971969327,6228317712576114161,16086409229021630694,10893632037901748470,14330378620417269548,13847990334411009528,6771537931767568095,14114578523756626110,16257834062732718082,7921844899487378929,49551819880718287,10335187222563327493,1535940712426653008,1300145152549086750,6944750809777223266,7921844037046177974,3115631895799661807,12735110879701557051,17789026073600151024,12735254915812649775,495159229765513400,1419673174841679653,12876833539889542833,797387507844715187,1013514386114668255,567261098601835355,13195685408191577584,14849502525994860016,13087226437630735631,2976300877669593522,15483106347892268833,1483618481682195235,1347054239840541470,9075001594595054001,16100507140649115472,18016614075080767495,16128302799646602269,17980303938231935892,16090637967510465389,13991089610262706134,1144178215360695304,16097484090326037182,17180652829921340150,12970379774919698143,8863222539375522070,16209871091922962399,938964241505191903,3766352395]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_43 : List (List Nat) := [[w4,w6,w5,w154,w18,w58],[w4,w6,w5,w89,w18,w58,w471],[w4,w6,w5,w18,w58,w471],[w82,w4,w6,w5,w89,w18,w58],[w82,w4,w6,w5,w18,w58],[w161,w4,w6,w5,w89,w18,w58],[w161,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_43 : LevelN true s16_T 7 s16_d_7_43 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 459 [17927267570095935372,902091459894717997,1720162885725740538,6772867911541423600,6771924404897976176,2413349602081046734,13115896299422851212,1069287197662568695,16092513616662523386,1082460362250409239,1111817253986269966,13022984527964761584,16176360638683784631,801834396867931167,17302836467952902667,13525067107250762109,7922359557486468866,567377734183357405,793830698534308727,72340516157243888,5282143883896761120,16081862682421884784,16087753185365542935,1720144443264076311,12991545995455227723,1028426394011720516,6224069677367262704,943467981897229648,4480515663659559697,13577789612488216048,17943994088855819999,15199895222193669469,2264730082241875247,567404038283845376,811774352656683768,9075004147801095664,6076592110853969137,16450318704828527716,201380914530218688,8792679549815283486,16653750554557543438,208324974499278401,795745161100440036,12745480975698487007,2500086989879047856,793390969265004722,14946867586324934880,18136189982398724875,12745325458339111037,11754961137112178432,2873027242045726499,3638340827620736497,5423035421346650971,3111169167894379083,794008881745540559,16121526595332284427,13524321823033961813,792827735829053682,724506552764391168,160]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_44 : List (List Nat) := [[w4,w660,w6,w5,w18,w58],[w490,w4,w6,w5,w18,w58],[w4,w6,w5,w89,w18,w58],[w4,w6,w5,w18,w58,w498],[w4,w6,w5,w296,w18,w58],[w622,w4,w6,w5,w18,w58,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_44 : LevelN true s16_T 7 s16_d_7_44 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 356 [1962223175187969765,16385043575106417080,1971199271837612528,4846808324886969179,3293171129320596787,16086384751236330203,3601140216138456897,13093696805815401314,5425556061383143861,16089470479856721401,17590480588643367207,1962999303139136229,16085481007107650482,6311477780439604821,2648763347588823998,1034789241336044347,3509763328354152934,10431264702275339,5860701911180170719,1085621013895702142,12779908497694569653,12971507222912794100,17830278820563894768,5230613406987833437,16647272705834035167,5134180602324463169,3338772934150081326,16106910693555589599,4334679449958746260,1962226807100745695,789640610913846751,5757176396288558815,11962167403048990208,251621052832746527,13092444275608116992,16671956362573233,17729376648686148411,17296934461918777197,51023129228936061,2306442291941877727,17319806572848111798,16229566807456228221,1634]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_45 : List (List Nat) := [[w622,w329,w4,w6,w5,w18,w58],[w4,w22,w6,w5,w18,w58],[w300,w4,w6,w5,w18,w58],[w4,w6,w5,w18,w58,w321],[w4,w6,w624,w5,w18,w58],[w15,w111,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_45 : LevelN true s16_T 7 s16_d_7_45 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 361 [13555554181956109573,4612215298897087264,49551774246243136,7358343053243518469,4494699176855478562,1613184097607086563,2157474167969036382,1541973688254354217,4025994528234516811,347306304352814083,10441065865511402992,5891587498027335157,1564351148013577814,6771526301623644507,8322078406279708719,15122971352116829689,650310506828947911,126629785330179870,16614761936797793776,6689866313841253904,3334684723955757542,4747108893552424927,16088280934628450094,3320952887740099351,12779831119563764811,18334962747790265957,1289774281736974336,364234315013676846,4025987177499225119,6563065536394061164,2167047292321469873,11557480294012093958,592187085232737311,12933761987595956453,13634611775943864324,4025939573956902386,7722281459594453007,18211313203788076395,93462330680925]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_46 : List (List Nat) := [[w15,w4,w6,w18,w58,w185],[w4,w6,w231,w5,w18,w58],[w297,w4,w6,w5,w18,w58],[w4,w6,w5,w92,w18,w58],[w4,w6,w92,w18,w58],[w670,w4,w6,w18,w58],[w111,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_46 : LevelN true s16_T 7 s16_d_7_46 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 359 [7563478255869489894,3313613445601321070,17501047929096461559,23327367843808381,3955583661264527621,2013212326191905566,16509690415091825435,13128353412103417903,3797578685665621171,12804212797847386479,4935368256679869939,4490567879270680543,17970626893217421519,5178888106432194893,9547054746791425463,5281885492856048459,16540860400229298911,1945939806684091026,5070476700004980191,10871580678339190265,12804212826598632957,12948592739491282419,16069095932751360945,10727305517202456371,3511479358153088783,6769389297076592395,16068884589925047073,122076233578995606,7922047789725072155,4315712816238424127,17417022523609925599,1720176300986664317,13555565911977590260,17358287064509034499,16083900124033389949,4259052152165741655,18304563267465799135,16085624563318125421,16085562085684131159,9078491448016237847,2184780298881547125,16102160815450117606,2167890697325118965,6331843614773019130,16115425337219073017,12473646563314344487,6103712127638002523,16120702967414550318,5394592975856012803,4643241387516028324,7620356]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_47 : List (List Nat) := [[w4,w175,w5,w18,w58,w202],[w4,w175,w6,w139,w5,w18,w58],[w4,w175,w6,w5,w18,w58,w185],[w103,w4,w175,w6,w5,w18,w58],[w329,w4,w175,w6,w5,w18,w58],[w236,w4,w6,w5,w18,w58,w202],[w236,w4,w6,w5,w18,w58],[w227,w4,w6,w5,w18,w58,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_47 : LevelN true s16_T 7 s16_d_7_47 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 448 [1041481463349772773,17606059569216091876,16114132209482843517,17333480830726435399,755474501048718717,361925683911681348,1686035954423341286,5791444261258201713,4674859676428026880,6666160612914885124,7484829842509811184,16070468841078912064,6648939302696780790,4997885356061130228,8377738142163404229,7484775219115999668,311923019521928260,9075958172904354932,13953522748602920100,16069624185033711487,3189330363946110279,11990798000011873856,6251552661549940896,8192175563241218062,17969889876480227840,16071768479385378560,4900100088021388871,12877273916526298122,9160171455108997202,12876715370547074078,8615770879476756482,9075004610073982436,6426152077571130518,404200237829625311,8503540326704078630,13356369959252463435,6070171376741244789,16115601272742534996,657536266687978337,6769208763215843184,2182423232572881313,1220773948275533535,4643254743130720711,17317100008800274180,2193781774066177661,12876423864818550100,8629281679432609794,17358065101993140036,5117285477521880701,17524]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_48 : List (List Nat) := [[w227,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w18,w58,w202],[w111,w4,w5,w18,w58,w202],[w625,w4,w6,w5,w18,w58],[w4,w600,w6,w5,w18,w58],[w652,w4,w6,w5,w18,w58],[w4,w6,w5,w473,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_48 : LevelN true s16_T 7 s16_d_7_48 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 399 [3892533097068310756,7134601725110353395,4842697101700975478,218475098850276677,3733868866530444080,273829930681123719,9075961989837910839,8089598542017454070,8637670127656154948,16509773057032134148,7484839738119205553,8463676597881140297,18018435110608831461,17830279134836316029,8205641252086445949,8637743835368218103,3048356467295133296,5819197039759601888,339840376880460004,1089996313053185350,17807274569316638208,997229618803021405,505599908216174350,3489822712709136496,9735517642615480078,9075003252190420547,1971269874545549447,3683456120016045915,4901888607448333029,12069069072941663344,9075233423818903033,14374917556309547959,3866022651224476491,11118817010575868901,7340710923295726448,1979865687760430235,2162261583684976752,550810258927953119,7340710927590693744,4643218946731820044,339840376880459806,499413687878]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_49 : List (List Nat) := [[w4,w6,w5,w18,w58,w202],[w414,w111,w4,w5,w18,w58],[w150,w111,w4,w6,w5,w18,w58],[w111,w4,w257,w6,w5,w18,w58],[w4,w257,w6,w5,w18,w58],[w505,w111,w4,w6,w5,w18,w58],[w111,w100,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_49 : LevelN true s16_T 7 s16_d_7_49 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 388 [16433211863440687589,8382689729193452530,12890432847636259870,9075568379262425924,16543830248938528727,16210563900322478668,16144930667379947377,16653819834057750385,3146142432730177089,13434415293380990431,15289151934546688721,16112370420831256058,12270195698173718290,7529446533046460283,8886268329705024426,4070676303599774634,9077383141252789050,17543736440313888632,16116269777225222269,9075003699397966727,3146795806674881496,16102970089589469663,6534553594440315060,12195167616723797163,12473836812832245727,2113390942522695451,17646202293081962463,9287296878169495597,3761963898800912435,3573570081473771631,13273712681703131958,7922347639712330932,16077039493061745934,9075284886611415927,10943546424840150825,12130410000164724277,16098536855863484203,15112524093272532887,3723013419005616570,18026689502748704250,1025285562698479997,8241018538700617914,9790690891041319547,18048314041174039095,16097973908302436733,18345376947887797367,17341074777084256208,15179347157576048545,17650367423206564562,16089811089914473972,1994280285469347492,13677243252392503263,4465287003699092978,8493650762259554185,8637672532837849760,15]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_50 : List (List Nat) := [[w100,w4,w6,w5,w18,w58],[w648,w111,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w158,w18,w58],[w4,w6,w5,w158,w18,w58],[w161,w111,w4,w6,w5,w18,w58],[w111,w4,w398,w6,w5,w18,w58],[w111,w4,w6,w5,w157,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_50 : LevelN true s16_T 7 s16_d_7_50 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 461 [17396830934962089465,17497774758798239455,16111530768808119853,9979407361641951140,13377907306696104795,1005591350671152308,8205537567834084794,2994381323311964050,11671399169059820511,17948918181378205151,17773138789416262237,17500486633498966637,3262714937097530785,9075494263365130207,18023353974689493674,12096387957264097232,9078878475059363324,1947525413218726138,18069424599918379181,16071659154346510461,7755446664472560055,12086739884013455979,196326569447203552,1332485746887356576,9078327451674435808,6592702183137856315,16117870687260990556,4464958250253414979,2729035680283156393,14030196265852558842,5003976061036289029,6642653179179561556,17343559269090058975,806347433161284429,3109137181330875615,623430790125313979,1096590228365696779,12789653084923016197,6331779999386618811,12685234046188515514,13526525257232932608,17631792358967260347,52724563360215677,13249498534478479563,12473747922157702669,16115259214957214235,1332485746661173895,18121912856776007434,3310913875781598122,12250548170863796174,18201262402521303007,155337947684530557,14658068338347894286,12503006758957281,584887669229799391,6772488827610981087,5003529353947166023,6376527722948078420,9079142358812755935,16076427865022737162,14698480322547151543,17488006994452142001,18212243390994257949,15111754571864598845,1255935077544079802,1957688334983710431,9075230125676505918,6664758430220909320,118029527755]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_51 : List (List Nat) := [[w111,w4,w159,w6,w5,w58],[w111,w4,w6,w139,w5,w18,w58],[w111,w4,w6,w5,w18,w58,w185],[w103,w111,w4,w6,w5,w18,w58],[w329,w111,w4,w6,w5,w18,w58],[w4,w6,w5,w592,w18,w58],[w163,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_51 : LevelN true s16_T 7 s16_d_7_51 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 433 [10063501758625775098,15973558875784849375,9076081319269689179,13164522946581887579,15960148808413573347,3311186630800255803,13033409891119915006,4283969600499830264,12948609455324233175,12283470380763689906,7351082576647460831,16071769707944912133,7744518016034933431,9074769939285532426,13087596629094555516,16430433607366467330,17440757183635528560,459442116450269565,16238992857861906186,9076051213842910832,5616023017667813206,17603101856255827867,5828884985257376893,4962200704874720084,7484925946997550407,3125154953338281794,17880098955718820948,4952409264516712829,2069243460871390816,3399654559377843982,17989311261030698480,11549270336847494765,723496678402124831,512010972702576133,16071768457633849248,3421062373759257527,6770021707817021602,7706574032061758211,14942366895023481315,16083777265856819968,9074767920208158663,12779832218807559804,2167133037691920180,10509113504533156070,12780764038585156319,4430962981910982932,4962755959919823691,12816978517707210236,1433955774554627997,17294585490945990494,17429245480610540141,16086410126663148925,8070784215]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_52 : List (List Nat) := [[w4,w6,w5,w164,w18,w58],[w329,w4,w6,w5,w18,w58],[w4,w6,w139,w18,w58,w185],[w262,w4,w6,w5,w18,w58,w185],[w262,w4,w6,w5,w18,w58],[w401,w4,w6,w5,w18,w58,w185],[w401,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_52 : LevelN true s16_T 7 s16_d_7_52 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 440 [3312611650214767500,13175244827533633151,1404417147930618674,16069089065117802286,17689568431565597862,1037251097743272704,1490988795097464421,9075623921886540123,17302297738600272081,13974916281693954161,12779832218807060048,1289719385739628132,135422862604513070,8859109393943126084,7562352294129484255,7342119604905828126,7342026350457093622,1454128144641844286,6641357953897129502,16224045192636925536,17500745444540812912,2730433629043826700,4669526876851003138,17614789632112148494,16140195133250661757,368870717202075879,5437541432298823462,17824004557872029548,17745945982250204797,17959262337379854957,738012055681875757,10463514966094990841,1055776483840581111,7813824376633978354,8847285476252317548,2721378434105476866,7350115719656647791,16087498216128516327,5616023983907350051,16708075608990839547,5134119244828374084,9075689132244026507,18420812312627700590,3797863203534474045,5062948368210953051,17501834652048112950,3595060471326096205,17600463028148961824,8378670306553216125]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_53 : List (List Nat) := [[w4,w213,w6,w5,w18,w58,w185],[w75,w4,w6,w5,w18,w58,w185],[w75,w4,w6,w5,w18,w58],[w329,w4,w6,w18,w58,w185],[w4,w6,w5,w341,w58,w185],[w342,w4,w6,w5,w58,w185],[w4,w590,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_53 : LevelN true s16_T 7 s16_d_7_53 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 392 [6650723691086642674,15555277213661941232,16070468842018436171,14152077019384382454,713502806959972165,8358931621835255360,16708113007186822068,11420548551030261496,14152077019381198320,16073332636245685573,4957757265476972996,13721888271627577311,8358931613766927360,5469585769652714996,3115619988945105588,5768634930508496371,873464279875565535,5437448618534456181,16081048417924957483,4463067496840345281,14186280886867320660,17799057189533579010,18045347906208110429,159841899877626544,3418990661489509047,2656850295694558976,16605078602590936579,8143597930245203123,8149085711687179761,2370654002427991780,17356892771724345823,4676986555023309901,16069277976425389870,16445789324856853750,4689392290935766514,1670296369825202190,278992012615922926,9075566976958406163,1014988728968602861,4475425600462500580,3310676851988447508,16444997489589642168,16596626085377168177,12779832218806707764,17429245444288167220,16239538011556296317,1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_54 : List (List Nat) := [[w304,w4,w6,w5,w18,w58],[w4,w6,w168,w5,w18,w58],[w4,w6,w5,w18,w58,w185],[w103,w329,w4,w6,w18,w58],[w390,w329,w4,w6,w5,w18,w58],[w4,w735,w6,w5,w18,w58],[w732,w329,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_54 : LevelN true s16_T 7 s16_d_7_54 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 335 [10590178375135236326,12780764115894960863,5727999674593685780,3582295874700135243,9430431799771405817,8493610861805452796,17789049321131467930,16088061275617168998,2157983717243383495,6880926302181534477,18051235633081808863,16241885568724860797,7923030241742118386,7111716165266105899,13022430860067300622,5964086812473383700,15488475147887882724,8278019652502578626,16097609874564575972,1028278950407596278,16232772401028915013,1563113102215169202,341826997607130715,16216889272446493919,9430340935772737121,7922645876557757949,16221480319776317755,70544107591708835,3421062373765930762,11592442328363430050,1011632277470372000,9454146463043084322,790345510938347571,409910055467746821,2163421086325452891,16113887296639336931,1659415867954277367,11575342465000868465,135145432396902624]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_55 : List (List Nat) := [[w299,w4,w6,w5,w18,w58],[w736,w329,w4,w6,w5,w18,w58],[w4,w6,w668,w5,w18,w58],[w161,w329,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_55 : LevelN true s16_T 7 s16_d_7_55 := levelStep_fast (nl := 1900) (nx := s16_x_6) (decHints s16_P 190 [16127247260467011328,6935790130500079095,5404419632925770928,6709793211642044491,6771478234715405817,9082764152493963651,14415451896271372511,11868961475923936,9074936942726471434,4251491550179756563,12686391668762345904,3666193420856128178,10618919610596848096,3318438104704875295,3098743381615840287,6558560818764469472,16168010968403215792,13249319624570982571,7922010069339609723,11742818673403497199,2062089773216]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_7 : List (List Nat) := (((((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ ((s16_d_7_3 ++ s16_d_7_4) ++ (s16_d_7_5 ++ s16_d_7_6))) ++ ((s16_d_7_7 ++ (s16_d_7_8 ++ s16_d_7_9)) ++ ((s16_d_7_10 ++ s16_d_7_11) ++ (s16_d_7_12 ++ s16_d_7_13)))) ++ (((s16_d_7_14 ++ (s16_d_7_15 ++ s16_d_7_16)) ++ ((s16_d_7_17 ++ s16_d_7_18) ++ (s16_d_7_19 ++ s16_d_7_20))) ++ ((s16_d_7_21 ++ (s16_d_7_22 ++ s16_d_7_23)) ++ ((s16_d_7_24 ++ s16_d_7_25) ++ (s16_d_7_26 ++ s16_d_7_27))))) ++ ((((s16_d_7_28 ++ (s16_d_7_29 ++ s16_d_7_30)) ++ ((s16_d_7_31 ++ s16_d_7_32) ++ (s16_d_7_33 ++ s16_d_7_34))) ++ ((s16_d_7_35 ++ (s16_d_7_36 ++ s16_d_7_37)) ++ ((s16_d_7_38 ++ s16_d_7_39) ++ (s16_d_7_40 ++ s16_d_7_41)))) ++ (((s16_d_7_42 ++ (s16_d_7_43 ++ s16_d_7_44)) ++ ((s16_d_7_45 ++ s16_d_7_46) ++ (s16_d_7_47 ++ s16_d_7_48))) ++ ((s16_d_7_49 ++ (s16_d_7_50 ++ s16_d_7_51)) ++ ((s16_d_7_52 ++ s16_d_7_53) ++ (s16_d_7_54 ++ s16_d_7_55))))))
set_option maxRecDepth 16384 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append (LevelN_append s16_l_7_3 s16_l_7_4) (LevelN_append s16_l_7_5 s16_l_7_6))) (LevelN_append (LevelN_append s16_l_7_7 (LevelN_append s16_l_7_8 s16_l_7_9)) (LevelN_append (LevelN_append s16_l_7_10 s16_l_7_11) (LevelN_append s16_l_7_12 s16_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_14 (LevelN_append s16_l_7_15 s16_l_7_16)) (LevelN_append (LevelN_append s16_l_7_17 s16_l_7_18) (LevelN_append s16_l_7_19 s16_l_7_20))) (LevelN_append (LevelN_append s16_l_7_21 (LevelN_append s16_l_7_22 s16_l_7_23)) (LevelN_append (LevelN_append s16_l_7_24 s16_l_7_25) (LevelN_append s16_l_7_26 s16_l_7_27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_28 (LevelN_append s16_l_7_29 s16_l_7_30)) (LevelN_append (LevelN_append s16_l_7_31 s16_l_7_32) (LevelN_append s16_l_7_33 s16_l_7_34))) (LevelN_append (LevelN_append s16_l_7_35 (LevelN_append s16_l_7_36 s16_l_7_37)) (LevelN_append (LevelN_append s16_l_7_38 s16_l_7_39) (LevelN_append s16_l_7_40 s16_l_7_41)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_42 (LevelN_append s16_l_7_43 s16_l_7_44)) (LevelN_append (LevelN_append s16_l_7_45 s16_l_7_46) (LevelN_append s16_l_7_47 s16_l_7_48))) (LevelN_append (LevelN_append s16_l_7_49 (LevelN_append s16_l_7_50 s16_l_7_51)) (LevelN_append (LevelN_append s16_l_7_52 s16_l_7_53) (LevelN_append s16_l_7_54 s16_l_7_55))))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 401 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w0,w4,w6,w5,w18,w58],[w4,w6,w9,w5,w18,w58],[w3,w4,w6,w5,w18,w58],[w13,w4,w6,w5,w18,w58],[w1,w4,w6,w5,w18,w58],[w4,w6,w5,w34,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 401) (nx := s16_x_7) (decHints s16_P 416 [6200985130591133525,13021408135021811019,4562532412581416532,3818542181651525204,4563258792030968635,12950634287767483126,6906819092963111345,5716263447179670452,16367192737799582709,17565159640033073136,17704772871134632461,3839304935747411751,12634274783572220085,9190454816121710576,17632537252285068855,15784545494349438821,17920729711592255711,12952597908623687591,16119497211180714808,16099258119700214976,12397831085492139968,13095272409501245686,17632925697409662677,17352615130835180557,15050815610009099533,6183687871377241428,15712824900690771839,17631375911862208766,1012735330965511437,16203769006364392181,18018882238995861330,11598052415191965480,16522596480425005037,1006024933015162356,16522393895348516270,17502622086116759792,12948838436323024141,8716311612857650673,13112764149280253427,11166095692695018299,7357539404388825775,2191440774097628079,13093763681870614005,1004555927965555557,1439234259699164895,3319969634722185087,12175035461472221503,16625301968954200294,16281041579988182546,504226603692430835,17515038750301827814,15633736754428620829,5716023348489577071,4319725596617415673,8051028068994512063,1287861344911057248,2158547325204646712,1287866721670680465,1696927289149]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w2,w4,w6,w5,w18,w58],[w10,w4,w6,w5,w18,w58],[w4,w6,w5,w56,w58],[w21,w4,w6,w5,w58],[w149,w4,w6,w5,w18,w58],[w4,w6,w5,w18,w58,w129],[w294,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 401) (nx := s16_x_7) (decHints s16_P 443 [17924181338200338662,17723127012776682013,11462987128214777967,5448218720047838640,2157681257421594443,18240105964292399010,7387028460469628875,17393173185490779999,2530449110237704502,17777114826068062879,2159074828298084108,18100493984833343395,7016878892339151645,6936071136400007409,1087073007852143071,4746624013011215894,6585870463847960163,16072894354209793206,13776057346293036353,3459784191098675565,16590399029966148070,1004460049964146197,2215550009189528062,17640516306201415243,6566039209322337309,17460983267230605086,6133323717754641257,4584184326187073115,17960189234811375093,16097023894185029661,5899568142129362513,5732233854311538170,7052433539733626096,5741232326184410610,2158796651916919550,18266536445711867814,16107677010472850973,2818684640437334129,15399418594442551542,17632916842230117811,17744032027542247197,11527804782701227971,1098132787884407282,16131041133297212914,14940443240617540209,18334681122745609468,16138400715180424480,2374102748759978113,9358260251965472061,1090142147481968116,17578380379102966738,17541594344518311181,14953954061503935517,9808263474762423805,9358207904592109043,4971119889015643641,17674516675065315807,4901890565590738973,8111509621903934976,5023566672104748868,5521275696949361615,5268634946933169653,10511235632850749295,5301263454472101719,6604843276472552383,4950788125580702811,15712481168175528607,17802657910021813679,18325002810736037729,16797860988126360706,1881924797333475807,4911771291938594672,8089598553543123423,2135311514165471]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_2 : List (List Nat) := [[w201,w4,w6,w5,w18,w58],[w4,w14,w6,w5,w18,w58],[w4,w6,w5,w89,w18,w58],[w622,w4,w6,w5,w18,w58],[w15,w4,w6,w5,w18,w58],[w4,w175,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_2 : LevelN true s16_T 8 s16_d_8_2 := levelStep_fast (nl := 401) (nx := s16_x_7) (decHints s16_P 387 [2158698193612185075,7646542067100933962,2159654002522715701,13411156256008298394,12919487721489867231,18216874803908008757,5708944981745749961,16103169387063610939,10511269717531751793,16869920781191683581,12804260454431957471,10877233098630148920,7718598785017164255,4087493710952509919,12817062784517690251,18037443371557338715,5428577384819261676,12816978821502424501,7630616596739722844,16139227549804912990,14976996054657880288,12817221578442087920,17415339453069401599,6697223128736541725,9358467910946738417,6153429614708006393,13969978092392895206,17732384833642028884,17924853628638555165,12775388085853592605,5427107711869378325,18357199692627755487,16077039164933012509,16507116592330896081,16527399127995981296,6175942883387710962,2157476547046466891,16079810060963763597,17560084831532706097,11664226406538134813,5643385695604776433,12474397697559107094,16626478319811146043,1033243921960738288,17358644713969378486,5185311258838490397,3321021124240103343,5886731382920444111,2158637184505435749,2166484369071662845,16514169822223659237,2157998165773866993,1946995337846890419,2161675006427287355,2158316995648974634,13063629572721993038,16532184221649034069,12804212792231861751,12546458885437660659,479050782728671]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_3 : List (List Nat) := [[w4,w6,w5,w18,w58,w202],[w414,w4,w6,w5,w18,w58],[w111,w4,w6,w5,w18,w58],[w4,w6,w139,w5,w18,w58],[w4,w6,w5,w18,w58,w185],[w103,w4,w6,w5,w18,w58],[w329,w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_3 : LevelN true s16_T 8 s16_d_8_3 := levelStep_fast (nl := 401) (nx := s16_x_7) (decHints s16_P 470 [16085714732834617845,17866338617047583793,16085483428975337372,16714133602847030497,5484810392980873695,6332588109203633413,1089292706025250293,8138557714653962719,17322247272357954624,12996056704428224285,17358349736647940980,6982091379558403869,5428345349543908533,5471906906029118795,17805866362278969807,16543678843381024285,8089598534619176443,11465598950658930500,2159897955119329759,17428665704436064207,17428771068061883889,16129344110107569663,12899118218137657858,5422384519589844405,17661130574585259339,4391800602661457845,16088825835173162461,2158246628947784321,15419513638836106587,2242213111125106010,18292173482864271189,16100419202482917421,9152434698513668098,206899938877974778,2158034829646684009,6227103826458042150,16077309599777041910,7255833706713057505,7783028736494253659,3887135474191621950,18198880821145631615,8503954978272932125,5196577146741550321,207130595916111684,16069175504703700815,16103779313221853458,2159213722870966737,4981313197481870494,1359859685948113375,17322761912552874340,8436051068515799341,6563070749157585217,4496201094683890868,7307392619614048991,13135626157538546399,11507029059183205221,17430807370839887357,2158457732596110365,16612686069647754328,8083385508654161424,15072969479789869030,10372121986072513215,16070270833853128463,16070265616575885858,6563066474891441426,13897903876046783921,2159495672553752819,2517887253764830756,7616113637700008655,1234820471245619679,7494797924180554287,3311945707703132513,269627329]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := ((s16_d_8_0 ++ s16_d_8_1) ++ (s16_d_8_2 ++ s16_d_8_3))
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append (LevelN_append s16_l_8_0 s16_l_8_1) (LevelN_append s16_l_8_2 s16_l_8_3))
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 26 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w4,w6,w5,w18,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 26) (nx := s16_x_8) (decHints s16_P 42 [17599809989846891807,12920646237438222226,18388025708557563061,5465667212204592933,18104282435600210779,1725511200124128019,6578452061673464031]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 5798202277537185792
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,24,28),(3,16,24),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,10,[3,4,2,1,0],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,10,[3,4,2,1,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[16,17,18,21,22,28,30,38,41,43,44,46,48,49,50,53],[0,6,12,14,19,23,24,26,29,33,34,36,40,42,45,47])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [65536,131072,262144,2097152,4194304,268435456,1073741824,274877906944,2199023255552,8796093022208,17592186044416,70368744177664,281474976710656,562949953421312,1125899906842624,9007199254740992]
def stop_QM : List Nat := [1,64,4096,16384,524288,8388608,16777216,67108864,536870912,8589934592,17179869184,68719476736,1099511627776,4398046511104,35184372088832,140737488355328]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w18,w58,w737]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [208864]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5798202277537185792
def wit : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 28) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129273__k13

theorem PEqualNP.Outside.V_meta_129273__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5798202277537185792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5798202277537185792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129273__k13.upper, PEqualNP.Outside.V_meta_129273__k13.lower⟩
