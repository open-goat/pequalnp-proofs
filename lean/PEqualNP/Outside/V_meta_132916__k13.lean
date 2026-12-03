import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132916__k13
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
def w18 : Nat := 13775712468136176
def w19 : Nat := 3689292520605548544
def w20 : Nat := 18432107379212156928
def w21 : Nat := 18084767257870336000
def w22 : Nat := 18445335603609009920
def w23 : Nat := 6148820867675914240
def w24 : Nat := 18229445395933298688
def w25 : Nat := 17294086455919964160
def w26 : Nat := 18445336677350834170
def w27 : Nat := 18446462603027742720
def w28 : Nat := 17361640450346250240
def w29 : Nat := 18422818335611355050
def w30 : Nat := 18445055228143861760
def w31 : Nat := 17362220992485851136
def w32 : Nat := 68399450148765936
def w33 : Nat := 13527593556008217258
def w34 : Nat := 1229764173535182848
def w35 : Nat := 3544667365259161648
def w36 : Nat := 12302614457078229674
def w37 : Nat := 8608349214746279936
def w38 : Nat := 2459583537400132146
def w39 : Nat := 12297917687000660730
def w40 : Nat := 18229723555195321596
def w41 : Nat := 67555025218437360
def w42 : Nat := 18446742978492890880
def w43 : Nat := 264913582878960
def w44 : Nat := 70369817935872250
def w45 : Nat := 14355223815585792
def w46 : Nat := 15914838024376868060
def w47 : Nat := 12297641735351828480
def w48 : Nat := 18442521884633399280
def w49 : Nat := 3689330050029789730
def w50 : Nat := 17578658688232845552
def w51 : Nat := 18062524867779689130
def w52 : Nat := 4222124651642880
def w53 : Nat := 12320347724212513530
def w54 : Nat := 18084954904991541930
def w55 : Nat := 18442520853841248000
def w56 : Nat := 67818908009165040
def w57 : Nat := 3689345503322124336
def w58 : Nat := 71777149870080240
def w59 : Nat := 14757448241684217084
def w60 : Nat := 18446650250148948650
def w61 : Nat := 17361376567555522560
def w62 : Nat := 18446727516610621680
def w63 : Nat := 71776119077928960
def w64 : Nat := 13889313184910721216
def w65 : Nat := 868082074056920076
def w66 : Nat := 16927600444109941482
def w67 : Nat := 4919131752989213764
def w68 : Nat := 5832250510525092080
def w69 : Nat := 17207390840222969548
def w70 : Nat := 12249977906276641280
def w71 : Nat := 12288259087233755784
def w72 : Nat := 9982943851654580874
def w73 : Nat := 2314885530818453536
def w74 : Nat := 15046755950319947984
def w75 : Nat := 5497853135693827148
def w76 : Nat := 14902075604643794638
def w77 : Nat := 4957412933946328268
def w78 : Nat := 18082228416801733360
def w79 : Nat := 47851476196393130
def w80 : Nat := 1080880403494997760
def w81 : Nat := 9847833801217706154
def w82 : Nat := 13902824189954408688
def w83 : Nat := 768438411859724970
def w84 : Nat := 18216212550151634124
def w85 : Nat := 11577242446809702570
def w86 : Nat := 14973571339666640844
def w87 : Nat := 3674993371882992384
def w88 : Nat := 6124988953138320640
def w89 : Nat := 18446556061516125440
def w90 : Nat := 12321567108377804800
def w91 : Nat := 12250071364765024000
def w92 : Nat := 280375465148160
def w93 : Nat := 14974412466062085324
def w94 : Nat := 18432332555757604044
def w95 : Nat := 18442505391958978800
def w96 : Nat := 18374686483949813760
def w97 : Nat := 12297922840961417130
def w98 : Nat := 18446687779573189836
def w99 : Nat := 1085086035472220160
def w100 : Nat := 12297641732488560640
def w101 : Nat := 17365582190942810366
def w102 : Nat := 18379695858927127552
def w103 : Nat := 18446462598732840960
def w104 : Nat := 6148820866244280320
def w105 : Nat := 17365317213187211264
def w106 : Nat := 66992066674950382
def w107 : Nat := 6149046047084629196
def w108 : Nat := 12297866913328909516
def w109 : Nat := 1081370566385978572
def w110 : Nat := 1148136434297667584
def w111 : Nat := 17216698425483984896
def w112 : Nat := 1085086039514480640
def w113 : Nat := 18442520853825519360
def w114 : Nat := 18445843353784077516
def w115 : Nat := 12294826982721454080
def w116 : Nat := 18442240474082181120
def w117 : Nat := 225180840348876
def w118 : Nat := 17298590120240218112
def w119 : Nat := 17216961131453612032
def w120 : Nat := 17298607639411818496
def w121 : Nat := 17216698429492559872
def w122 : Nat := 18446744069414584320
def w123 : Nat := 18379471558555009024
def w124 : Nat := 12299049111667015680
def w125 : Nat := 15986934255957377024
def w126 : Nat := 18442521880339415040
def w127 : Nat := 18397292786614272000
def w128 : Nat := 18442505387664998400
def w129 : Nat := 18422537225712435200
def w130 : Nat := 18441902704967994572
def w131 : Nat := 3684563667122271010
def w132 : Nat := 5787390438796226800
def w133 : Nat := 17361376563513262080
def w134 : Nat := 22782915761991920
def w135 : Nat := 3679722371395158016
def w136 : Nat := 14766964531989105664
def w137 : Nat := 1130122031493283840
def w138 : Nat := 14766965554206919918
def w139 : Nat := 18230008341642346496
def w140 : Nat := 18398611856975790080
def w141 : Nat := 14983419811297414382
def w142 : Nat := 1130122761648865450
def w143 : Nat := 14983419665266298060
def w144 : Nat := 18437117630362799308
def w145 : Nat := 14935568335101021252
def w146 : Nat := 18379188984065621760
def w147 : Nat := 13522827173100698538
def w148 : Nat := 17577817557744746496
def w149 : Nat := 18420003542883434240
def w150 : Nat := 6151860796851735756
def w151 : Nat := 4447305491008716
def w152 : Nat := 3002399751580330
def w153 : Nat := 18397484857551814400
def w154 : Nat := 12299274288212462796
def w155 : Nat := 18397429057336691712
def w156 : Nat := 18397485201149198080
def w157 : Nat := 12299199246543867084
def w158 : Nat := 6147694901911945200
def w159 : Nat := 18398892232435367680
def w160 : Nat := 1130122031761653760
def w161 : Nat := 1085311216059927756
def w162 : Nat := 18401426606742896640
def w163 : Nat := 18437680580316220620
def w164 : Nat := 3680285321348579328
def w165 : Nat := 18085043205308416000
def w166 : Nat := 5836191220329500926
def w167 : Nat := 12659337077561753600
def w168 : Nat := 12659530243715891200
def w169 : Nat := 225176545447116
def w170 : Nat := 12297829379609722880
def w171 : Nat := 6148914689804861440
def w172 : Nat := 67216367047068910
def w173 : Nat := 17365582186899570688
def w174 : Nat := 1081145389840531456
def w175 : Nat := 17298590124267859984
def w176 : Nat := 1148136430270087168
def w177 : Nat := 17216698429778886656
def w178 : Nat := 1148136430002765824
def w179 : Nat := 1148153949174366208
def w180 : Nat := 17365317217230389248
def w181 : Nat := 6147507293446471680
def w182 : Nat := 18419722480234004480
def w183 : Nat := 18441339755014442188
def w184 : Nat := 6872211557990727680
def w185 : Nat := 18422537230001766400
def w186 : Nat := 18446742978476179200
def w187 : Nat := 6872211556390666240
def w188 : Nat := 16131837570245774540
def w189 : Nat := 18401706982202474240
def w190 : Nat := 361695349368094720
def w191 : Nat := 3679778446488187648
def w192 : Nat := 18445335603592625920
def w193 : Nat := 18424224980339326720
def w194 : Nat := 18446687778714209484
def w195 : Nat := 18397204477808476160
def w196 : Nat := 18397204482103377920
def w197 : Nat := 49258120924364800
def w198 : Nat := 280379743338240
def w199 : Nat := 1085086035219578880
def w200 : Nat := 17361641477096079360
def w201 : Nat := 17577817558600397568
def w202 : Nat := 3095859666026410
def w203 : Nat := 48131851661541290
def w204 : Nat := 12295003591776665600
def w205 : Nat := 6147501795888332800
def w206 : Nat := 18445336677345591210
def w207 : Nat := 2831289680592810
def w208 : Nat := 17361376567808163840
def w209 : Nat := 66991920646062284
def w210 : Nat := 17298590261706813488
def w211 : Nat := 18441958926089912302
def w212 : Nat := 18441902704110128332
def w213 : Nat := 17339123139398922400
def w214 : Nat := 18445336333748207530
def w215 : Nat := 1083959770234945450
def w216 : Nat := 14699973487531969536
def w217 : Nat := 6147507294877799760
def w218 : Nat := 18397204482091909120
def w219 : Nat := 1082271285704458240
def w220 : Nat := 15987159432216497356
def w221 : Nat := 12659524727546227370
def w222 : Nat := 14974412466011557068
def w223 : Nat := 18437117629506047180
def w224 : Nat := 14771750698387243008
def w225 : Nat := 17316604797659443280
def w226 : Nat := 14766740231632584704
def w227 : Nat := 18441902850996882670
def w228 : Nat := 18230008345886851072
def w229 : Nat := 18230286509494239232
def w230 : Nat := 18230286513738808574
def w231 : Nat := 18398611852692029440
def w232 : Nat := 14766740228194435072
def w233 : Nat := 17364456273855836410
def w234 : Nat := 14719114078010526788
def w235 : Nat := 23925373025976320
def w236 : Nat := 17316340571271331840
def w237 : Nat := 14973849516108532940
def w238 : Nat := 17364472783962112000
def w239 : Nat := 14757170083281174528
def w240 : Nat := 1082271289736232960
def w241 : Nat := 13853297049648548932
def w242 : Nat := 15986896717656935628
def w243 : Nat := 17149931685391944704
def w244 : Nat := 17216923606038006988
def w245 : Nat := 6147694897617960960
def w246 : Nat := 4222128945561600
def w247 : Nat := 12294826985584066560
def w248 : Nat := 18442240478376099840
def w249 : Nat := 18443647850397368320
def w250 : Nat := 18085048724341391360
def w251 : Nat := 14935571341628526336
def w252 : Nat := 18229445391688925184
def w253 : Nat := 18375529817969459114
def w254 : Nat := 18229723550950883328
def w255 : Nat := 18375249433914376192
def w256 : Nat := 18301784462135197696
def w257 : Nat := 18375251641527610026
def w258 : Nat := 11718545038496497664
def w259 : Nat := 12943542828838944768
def w260 : Nat := 18445899635035524300
def w261 : Nat := 18229723554386857164
def w262 : Nat := 12943542829694595840
def w263 : Nat := 868082077290777804
def w264 : Nat := 18442521884617670400
def w265 : Nat := 6147413492792033280
def w266 : Nat := 18445242873833761450
def w267 : Nat := 15986877957239786700
def w268 : Nat := 6147413491360727040
def w269 : Nat := 14770906057849752780
def w270 : Nat := 18378908608617185280
def w271 : Nat := 12295014586892943360
def w272 : Nat := 14757170082422194176
def w273 : Nat := 18445336675919506090
def w274 : Nat := 18445055226712555520
def w275 : Nat := 18374910784321932288
def w276 : Nat := 3039937765764846
def w277 : Nat := 6147657428323323084
def w278 : Nat := 18388477864455503616
def w279 : Nat := 14770906264008182988
def w280 : Nat := 71495739316764910
def w281 : Nat := 17361658034195005440
def w282 : Nat := 57984721391321326
def w283 : Nat := 18375248334392786688
def w284 : Nat := 18422724877122972330
def w285 : Nat := 2825790696368810
def w286 : Nat := 18419899085000540160
def w287 : Nat := 2825792122432170
def w288 : Nat := 18419899089278730240
def w289 : Nat := 18445331178361367210
def w290 : Nat := 18377512271794055850
def w291 : Nat := 18377781652142882730
def w292 : Nat := 15986895618145307852
def w293 : Nat := 14770959040566316236
def w294 : Nat := 6147507294872556800
def w295 : Nat := 67835400667856640
def w296 : Nat := 14761955157026275328
def w297 : Nat := 14762180406586166476
def w298 : Nat := 18374686483966525440
def w299 : Nat := 17216923605465353420
def w300 : Nat := 18379471558557237248
def w301 : Nat := 18397485888359694320
def w302 : Nat := 18424225710494908330
def w303 : Nat := 17316604454056816640
def w304 : Nat := 1082287778378551040
def w305 : Nat := 1082551665195810560
def w306 : Nat := 17316620946982895360
def w307 : Nat := 217017207902896128
def w308 : Nat := 1081144290312257280
def w309 : Nat := 18229670571670293708
def w310 : Nat := 18445899429732745164
def w311 : Nat := 18374686479671623680
def w312 : Nat := 18432332554901966028
def w313 : Nat := 868294008157031628
def w314 : Nat := 14974412466870537420
def w315 : Nat := 4222124667371520
def w316 : Nat := 18397204482092236800
def w317 : Nat := 49258851079946410
def w318 : Nat := 3689292519746568192
def w319 : Nat := 14766402604253498606
def w320 : Nat := 45036726429286570
def w321 : Nat := 15924971278159633664
def w322 : Nat := 17149969068787297792
def w323 : Nat := 15983518966682279376
def w324 : Nat := 11596383037288259822
def w325 : Nat := 18397485201154441040
def w326 : Nat := 17577817561837401072
def w327 : Nat := 18446744070270235392
def w328 : Nat := 18370463186789859328
def w329 : Nat := 14770906264011328764
def w330 : Nat := 12316969972951591662
def w331 : Nat := 4294901760
def w332 : Nat := 17433700170930852096
def w333 : Nat := 3741985438557942766
def w334 : Nat := 18374403896593350656
def w335 : Nat := 17289037498524041216
def w336 : Nat := 1224434832084177150
def w337 : Nat := 1220494122279768304
def w338 : Nat := 1152657617521213440
def w339 : Nat := 1229782937960972288
def w340 : Nat := 15983518962960826368
def w341 : Nat := 18384537154654240546
def w342 : Nat := 1084523085518667776
def w343 : Nat := 18436892453817352192
def w344 : Nat := 18420003542893920160
def w345 : Nat := 3680341396441740032
def w346 : Nat := 18446650248717314730
def w347 : Nat := 18419899089295483040
def w348 : Nat := 6872316011589164800
def w349 : Nat := 18084767253659648000
def w350 : Nat := 18398892232440938240
def w351 : Nat := 18157101899713622784
def w352 : Nat := 14771469219115565056
def w353 : Nat := 18445335599314370560
def w354 : Nat := 71777214277877760
def w355 : Nat := 12659337080509235200
def w356 : Nat := 17289262674479992012
def w357 : Nat := 72057589742960640
def w358 : Nat := 48038393173158570
def w359 : Nat := 49539591606108160
def w360 : Nat := 18423944600595988480
def w361 : Nat := 18397292786619535440
def w362 : Nat := 18397292782336081920
def w363 : Nat := 15914820363201858764
def w364 : Nat := 18397292783683522640
def w365 : Nat := 12659529495032672000
def w366 : Nat := 5787406244517052240
def w367 : Nat := 15923845357365100544
def w368 : Nat := 5832442988126535680
def w369 : Nat := 1085102592318504960
def w370 : Nat := 18445336698820427690
def w371 : Nat := 1083678664625422250
def w372 : Nat := 1083678664625356800
def w373 : Nat := 1407374889123840
def w374 : Nat := 14762180333571722444
def w375 : Nat := 3684507446000353280
def w376 : Nat := 14761955157027389440
def w377 : Nat := 18445336673056194560
def w378 : Nat := 18423944604885647360
def w379 : Nat := 14770906260572209152
def w380 : Nat := 18445055223849287680
def w381 : Nat := 17316340914868715600
def w382 : Nat := 22782911724974320
def w383 : Nat := 17338858569413427200
def w384 : Nat := 18445320137432104960
def w385 : Nat := 18423961157694914560
def w386 : Nat := 14766965408178031820
def w387 : Nat := 17316605484854210800
def w388 : Nat := 18445320141474427120
def w389 : Nat := 6076574518398440532
def w390 : Nat := 70932776479359228
def w391 : Nat := 12321755117702348800
def w392 : Nat := 71495735022846206
def w393 : Nat := 12659524727630441130
def w394 : Nat := 6076574516983627776
def w395 : Nat := 12297922842387480490
def w396 : Nat := 18182435037542415444
def w397 : Nat := 3722844848079385514
def w398 : Nat := 1130122031756410880
def w399 : Nat := 1130122761900851370
def w400 : Nat := 14983419811347811566
def w401 : Nat := 18422537960146206890
def w402 : Nat := 18378908608601456640
def w403 : Nat := 3689348813882916864
def w404 : Nat := 17076784454157991936
def w405 : Nat := 15982374357897628876
def w406 : Nat := 17721757992191262720
def w407 : Nat := 17721946005810730240
def w408 : Nat := 724798067898777600
def w409 : Nat := 17365582182352875772
def w410 : Nat := 17221708895676792832
def w411 : Nat := 6147694899049332720
def w412 : Nat := 12321568200725626880
def w413 : Nat := 6125175870115086080
def w414 : Nat := 18422817605466914560
def w415 : Nat := 18445336632969789440
def w416 : Nat := 17316604454062059520
def w417 : Nat := 1082287778378878720
def w418 : Nat := 5787125522518507520
def w419 : Nat := 361695345157406720
def w420 : Nat := 11574515958619894000
def w421 : Nat := 12297923203170304000
def w422 : Nat := 3463320890812411904
def w423 : Nat := 14973852814643417036
def w424 : Nat := 4293918720
def w425 : Nat := 18442240478360371200
def w426 : Nat := 12153149033967255552
def w427 : Nat := 18374403899456662186
def w428 : Nat := 71495735017341098
def w429 : Nat := 144680348505778858
def w430 : Nat := 15914838024107379916
def w431 : Nat := 18398611118235909888
def w432 : Nat := 12322036601252282112
def w433 : Nat := 18350759640635714218
def w434 : Nat := 191968866147674794
def w435 : Nat := 12369888077448675242
def w436 : Nat := 12153711992521752746
def w437 : Nat := 1084258158795096012
def w438 : Nat := 13902824186717405184
def w439 : Nat := 1080880407521591040
def w440 : Nat := 14766965554204691660
def w441 : Nat := 12587471553029647018
def w442 : Nat := 14758239696782675148
def w443 : Nat := 14767528509312073728
def w444 : Nat := 18445899635891175372
def w445 : Nat := 18157101902006500266
def w446 : Nat := 5859272519533465856
def w447 : Nat := 12369888076307807146
def w448 : Nat := 12299049107372113920
def w449 : Nat := 67835400667791360
def w450 : Nat := 67553994410557440
def w451 : Nat := 3689067335183901218
def w452 : Nat := 14757958218083659502
def w453 : Nat := 2814795580091050
def w454 : Nat := 3688504376067883008
def w455 : Nat := 14699973488387620608
def w456 : Nat := 67555025202708480
def w457 : Nat := 18424132250580462250
def w458 : Nat := 18420003585833107200
def w459 : Nat := 11574438689463336960
def w460 : Nat := 18085048727204702890
def w461 : Nat := 18374405004408581870
def w462 : Nat := 14902073397569580782
def w463 : Nat := 18377781609193209770
def w464 : Nat := 15914839127913974988
def w465 : Nat := 18397485222624034560
def w466 : Nat := 12610265877892366080
def w467 : Nat := 18062530363995630250
def w468 : Nat := 768427419427842730
def w469 : Nat := 6147507316347393280
def w470 : Nat := 14770906276893084876
def w471 : Nat := 12658117354088759210
def w472 : Nat := 18445618178094268416
def w473 : Nat := 18230289820058320896
def w474 : Nat := 216176081504318208
def w475 : Nat := 18229445395124846592
def w476 : Nat := 216453158434569984
def w477 : Nat := 17365863601763450880
def w478 : Nat := 17365598688180633600
def w479 : Nat := 18226345803113352192
def w480 : Nat := 18442505391943188480
def w481 : Nat := 6148914326164296960
def w482 : Nat := 14757394382794312704
def w483 : Nat := 3689348595698578176
def w484 : Nat := 17361657969770561280
def w485 : Nat := 14757183276561779712
def w486 : Nat := 3689295819140444928
def w487 : Nat := 12297834880031195050
def w488 : Nat := 1080877108986694656
def w489 : Nat := 17365810670586495180
def w490 : Nat := 6148895926524396612
def w491 : Nat := 1085099285193673932
def w492 : Nat := 3675837796816466688
def w493 : Nat := 18062530363995652010
def w494 : Nat := 49258851085516970
def w495 : Nat := 72339069300965376
def w496 : Nat := 12658117354088737450
def w497 : Nat := 12299236757362158250
def w498 : Nat := 17316428875798958160
def w499 : Nat := 17352598960070512848
def w500 : Nat := 67818907993374720
def w501 : Nat := 14767002937600036044
def w502 : Nat := 17316428875809485040
def w503 : Nat := 14762199098283838668
def w504 : Nat := 18422537230007336960
def w505 : Nat := 14766740231630356480
def w506 : Nat := 3679722371397386240
def w507 : Nat := 14771750701823216844
def w508 : Nat := 17316604797669929200
def w509 : Nat := 18437117630365027532
def w510 : Nat := 3684507446001467392
def w511 : Nat := 18441902704969108684
def w512 : Nat := 14770680881304305664
def w513 : Nat := 3675781721723437056
def w514 : Nat := 18433176980691078348
def w515 : Nat := 17316428875809443920
def w516 : Nat := 66991920643834060
def w517 : Nat := 1229764174107836416
def w518 : Nat := 18422817605455773440
def w519 : Nat := 12250071366191087360
def w520 : Nat := 18422724875696908970
def w521 : Nat := 1085366414962917120
def w522 : Nat := 17361656943256600320
def w523 : Nat := 3472275313561632768
def w524 : Nat := 6845575888801652480
def w525 : Nat := 15982393049595305420
def w526 : Nat := 11596945995831746800
def w527 : Nat := 18379470527762857744
def w528 : Nat := 1296775004620324864
def w529 : Nat := 18370463191067066096
def w530 : Nat := 17221746279072137216
def w531 : Nat := 1224997790627664128
def w532 : Nat := 3688504376926679856
def w533 : Nat := 16204198715729174752
def w534 : Nat := 18374403900871474942
def w535 : Nat := 17222027762353630976
def w536 : Nat := 1157442765409226768
def w537 : Nat := 2449995581255328256
def w538 : Nat := 63051356870541536
def w539 : Nat := 16208702384077070576
def w540 : Nat := 18369900232523579118
def w541 : Nat := 1075813776603614958
def w542 : Nat := 18433514547937607632
def w543 : Nat := 2521772794962771968
def w544 : Nat := 18441395967546425324
def w545 : Nat := 66429108131463404
def w546 : Nat := 18432388630850633676
def w547 : Nat := 3684000708578784032
def w548 : Nat := 26740122793738240
def w549 : Nat := 11601168182206791680
def w550 : Nat := 18401706982208700160
def w551 : Nat := 12943542831852598176
def w552 : Nat := 18419899089289257120
def w553 : Nat := 18389040823002136370
def w554 : Nat := 14771469222554815742
def w555 : Nat := 18376093858833694720
def w556 : Nat := 71776119061217280
def w557 : Nat := 61925439783567580
def w558 : Nat := 3679497040230888208
def w559 : Nat := 5836472698242334720
def w560 : Nat := 12610271374108307200
def w561 : Nat := 18424224980350795520
def w562 : Nat := 18436892299198529500
def w563 : Nat := 49258120935833600
def w564 : Nat := 14761898927315537116
def w565 : Nat := 22518341739479120
def w566 : Nat := 18397484857557057280
def w567 : Nat := 8309268101867795280
def w568 : Nat := 22606302669721680
def w569 : Nat := 5787125521171087360
def w570 : Nat := 18446550904607887440
def w571 : Nat := 187649984473770
def w572 : Nat := 15923845361072659708
def w573 : Nat := 12614301084225044480
def w574 : Nat := 6196671612285091840
def w575 : Nat := 6196766165990113280
def w576 : Nat := 6172840429334713770
def w577 : Nat := 6123863036051346684
def w578 : Nat := 6192543978356758000
def w579 : Nat := 12614488001201809920
def w580 : Nat := 18446649518561733120
def w581 : Nat := 5787390436101386480
def w582 : Nat := 23925373020405760
def w583 : Nat := 18388477864458649392
def w584 : Nat := 14916149568230969088
def w585 : Nat := 14747824963728362666
def w586 : Nat := 13893816853258617040
def w587 : Nat := 17578380520380888050
def w588 : Nat := 3689067335470166834
def w589 : Nat := 18445320141726740720
def w590 : Nat := 47850746051952640
def w591 : Nat := 18220716218499529948
def w592 : Nat := 3463320959531888656
def w593 : Nat := 17721934944843857920
def w594 : Nat := 17076784458133990652
def w595 : Nat := 6849693559848632320
def w596 : Nat := 12321848576190709760
def w597 : Nat := 6124895494649937920
def w598 : Nat := 12321567105508966400
def w599 : Nat := 6124895497518776320
def w600 : Nat := 12176793295623334140
def w601 : Nat := 8444378152304670000
def w602 : Nat := 17721757996317431040
def w603 : Nat := 6849787018337015040
def w604 : Nat := 18446556058647287040
def w605 : Nat := 18441958780061024204
def w606 : Nat := 1225035174023017216
def w607 : Nat := 18397485888349208560
def w608 : Nat := 18085032171453214960
def w609 : Nat := 6196672707501752320
def w610 : Nat := 12610359335038549760
def w611 : Nat := 18376374234298842880
def w612 : Nat := 18420003886491303920
def w613 : Nat := 11597033956761989360
def w614 : Nat := 5832162549594849520
def w615 : Nat := 17678299799219466240
def w616 : Nat := 384213343299502080
def w617 : Nat := 17723336823600906240
def w618 : Nat := 361695346504826880
def w619 : Nat := 18398611118241414996
def w620 : Nat := 18158790774488039424
def w621 : Nat := 18445899635877805824
def w622 : Nat := 70932776462843904
def w623 : Nat := 216176084926922496
def w624 : Nat := 17269879238550024106
def w625 : Nat := 3530594504656551936
def w626 : Nat := 17352634144442609872
def w627 : Nat := 12302614527228248064
def w628 : Nat := 6144129543616877892
def w629 : Nat := 18445899631599550464
def w630 : Nat := 12727366751153598624
def w631 : Nat := 9847833798924828672
def w632 : Nat := 4923916899462414336
def w633 : Nat := 868926511669837824
def w634 : Nat := 14911082941339586286
def w635 : Nat := 17678035916428738560
def w636 : Nat := 1152640029630136320
def w637 : Nat := 1152640029898506240
def w638 : Nat := 18446726485550100480
def w639 : Nat := 15986896717943201244
def w640 : Nat := 12299049110235709440
def w641 : Nat := 67835465092300800
def w642 : Nat := 18424132252006853290
def w643 : Nat := 18378908604322283520
def w644 : Nat := 18442520849547264000
def w645 : Nat := 12658210811234942890
def w646 : Nat := 17365599783380582400
def w647 : Nat := 49258851080274090
def w648 : Nat := 723390693009697450
def w649 : Nat := 5787219344731668480
def w650 : Nat := 17294102944567787520
def w651 : Nat := 18442521949042179840
def w652 : Nat := 67555089627217920
def w653 : Nat := 1080863914847174400
def w654 : Nat := 3688504376923534080
def w655 : Nat := 18379188984082333440
def w656 : Nat := 18158790777910643712
def w657 : Nat := 70932776476213452
def w658 : Nat := 14973571340471959500
def w659 : Nat := 1080863914847109120
def w660 : Nat := 57421771435671756
def w661 : Nat := 864704326017272832
def w662 : Nat := 13892690932950368460
def w663 : Nat := 18446479095702224640
def w664 : Nat := 16492674481920
def w665 : Nat := 17294102944567852800
def w666 : Nat := 12659524728977861290
def w667 : Nat := 12321754755499010730
def w668 : Nat := 17339035178468679840
def w669 : Nat := 18441940234392235758
def w670 : Nat := 9607678634631714
def w671 : Nat := 6147501797319659600
def w672 : Nat := 48038393161973760
def w673 : Nat := 24019196580986880
def w674 : Nat := 12321754752630128640
def w675 : Nat := 18442521944763924480
def w676 : Nat := 18398611856986931200
def w677 : Nat := 47851476185251840
def w678 : Nat := 23925738092625920
def w679 : Nat := 13902824189951262912
def w680 : Nat := 14699973487545339084
def w681 : Nat := 18422724877128542890
def w682 : Nat := 48038393162017450
def w683 : Nat := 67818907993436400
def w684 : Nat := 6125175872967212800
def w685 : Nat := 17361553175263355040
def w686 : Nat := 17361464869388308560
def w687 : Nat := 18084954903644121770
def w688 : Nat := 48038396025285290
def w689 : Nat := 67818912035696880
def w690 : Nat := 6148914326158726400
def w691 : Nat := 17361640450330521600
def w692 : Nat := 1085102528145657600
def w693 : Nat := 12297828652317452800
def w694 : Nat := 12297642462644142250
def w695 : Nat := 17361377594321142000
def w696 : Nat := 9570295239278626
def w697 : Nat := 6196671613727866880
def w698 : Nat := 17721934948970067440
def w699 : Nat := 13455272147882261178
def w700 : Nat := 13511005043687472
def w701 : Nat := 18445899635894321148
def w702 : Nat := 67553994426286080
def w703 : Nat := 1081144286285725440
def w704 : Nat := 18379188984066604800
def w705 : Nat := 12321755120565660330
def w706 : Nat := 12249977906287782570
def w707 : Nat := 14355442855575552
def w708 : Nat := 17294086455935693040
def w709 : Nat := 264917625139440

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

def s1_T : Nat := 110339874523447688
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,128,256]
def s1_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 8191 3 13 8192 67117057 549755813887 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,3,2]]
def s2_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9260105081817301122
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,128,32768]
def s3_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 8191 3 13 8192 67117057 549755813887 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [2016]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 1152376138517843966
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s4_QM : List Nat := [1,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2784]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 9404222468949967490
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,128]
def s5_QM : List Nat := [1,4,8,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,2,1]]
def s5_d_1 : List (List Nat) := [[w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w3,w2],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 9867537350239750384
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,2048,32768]
def s7_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12304021926451391168
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9838658746048966656
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1085102592571150095,5,[4,0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (71777214294589695,5,[4,0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (18446462603027742720,5,[2,3,0,1],true) := mkSlice (w := 16) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (1085086035472220160,4,[3,0,1],true) := mkSlice (w := 16) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_9 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_10 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_11 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_12 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_13 : SliceProp true s9_R s9_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_14 : SliceProp true s9_R s9_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_15 : SliceProp true s9_R s9_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_16 : SliceProp true s9_R s9_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,6,[2,3,1,4],false),(3689348814741910323,6,[2,3,0,4],false),(1229782938247303441,5,[2,3,4],false),(1085102592571150095,5,[4,0,1,3],false),(71777214294589695,5,[4,0,1,2],false),(18446462603027742720,5,[2,3,0,1],true),(71776119077928960,4,[2,0,1],true),(1085086035472220160,4,[3,0,1],true),(4222189076152335,4,[4,0,1],false),(18374966859414961920,4,[0,1,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(11574427654092267680,3,[1,3,4],false),(12249977906276641280,3,[1,2,4],false),(13889313184910721216,3,[0,3,4],false),(14699973487531969536,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_16
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(2,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(2,[(1,0,1)]),(5,[(1,1,2),(1,4,0)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(6,[(1,0,1)]),(0,[(2,0,1)]),(2,[(2,0,1)]),(7,[(1,0,1)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(1,[(2,0,3),(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,1),(3,3,2)]),(1,[(1,0,2),(0,4,3)]),(0,[(0,0,3),(1,4,1)]),(1,[(0,1,3),(3,4,0)]),(2,[(1,0,2),(2,3,1)]),(0,[(3,2,3),(1,4,0)]),(1,[(3,2,3),(1,4,0)]),(7,[(1,0,2)]),(0,[(3,2,3),(2,4,1)]),(8,[(2,0,2)]),(2,[(0,0,2)]),(2,[(0,1,2),(3,3,0)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,4,2)]),(0,[(1,1,3),(0,4,0)]),(0,[(3,1,3)]),(1,[(3,1,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[2],[0],[0,2]],[12,13,14,15,16,19,23,27,31],[0,1,2,3,4,5,6,7,8,9,10,11,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4096,8192,16384,32768,65536,524288,8388608,134217728,2147483648]
def s9_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 50 50 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[3,6,5,2,7,0,1,8,4,15,11,9,13,16,14,10],[12,51,20,52,29,53,61,28,37,30,32,60,22,25,50,17],[26,21,56,63,64,36,57,59,89,55,73,75,76,18,33,35],[40,27,54,84,67,65,86,44,46,87,90,91,58,136,71,72],[74,77,43,78,79,81,48,19,39,31,106,34,109,38,96,41],[42,47,100,124,171,135,66,97,103,141,68,69,70,108,107,88],[24,23,148,163,126,147,130,138,151,127,152,117,45,155,156,165],[82,120,85,160,159,129,134,49,80,62]]
def s9_d_4 : List (List Nat) := [[w18,w19,w3,w17,w20],[w19,w3,w2,w21,w22],[w18,w23,w4,w17,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [4]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w19,w3,w2,w24,w17],[w19,w3,w2,w21,w17],[w3,w4,w25,w26,w27],[w3,w4,w28,w29,w27],[w3,w4,w2,w17,w30,w27],[w3,w4,w2,w31,w17,w27],[w3,w4,w2,w21,w22,w27],[w3,w4,w2,w22,w27],[w18,w3,w4,w17,w20,w27],[w32,w3,w4,w2,w27],[w19,w23,w33,w2,w17,w27],[w34,w19,w23,w2,w17,w27],[w35,w23,w4,w2,w17,w27],[w32,w19,w3,w2,w27],[w19,w3,w36,w2,w17,w27],[w19,w23,w37,w2,w17,w27],[w38,w39,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 103 [4677457891660752458,1989384567249822822,826904182464916855,801099441908139804,5416869056734499115,14183721699441982731,14644521861618805633,14162496037298309931,3935497077679831747,6727774888835216398,7729]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 17 = s9_d_5.length := rfl
def s9_d_6_0 : List (List Nat) := [[w19,w3,w2,w40,w17,w27],[w19,w3,w2,w15,w17,w27],[w3,w4,w25,w2,w29,w27],[w41,w3,w4,w2,w29,w27],[w3,w4,w2,w29,w27,w42],[w43,w3,w4,w15,w17,w27],[w3,w4,w2,w17,w26,w27],[w44,w3,w4,w2,w17,w27],[w3,w4,w2,w21,w15,w17,w27],[w3,w4,w2,w21,w17,w27],[w45,w3,w4,w2,w17,w27],[w3,w46,w2,w17,w27],[w19,w3,w2,w17,w27],[w19,w47,w2,w17,w27],[w47,w4,w2,w17,w48,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6_0 : LevelN true s9_T 6 s9_d_6_0 := levelStep_fast (nl := 17) (nx := s9_x_5) (decHints s9_P 406 [3918134158370840627,5337533104678921262,16400590632307016252,3139365818559841090,6132579164553131153,9302496680426899227,2168334445990452103,12876096275007166325,16657528114984110209,1766451951009075376,14630820880065843537,1536097875393620759,4643381700339959176,8381128212449464299,6968858059244016711,8408415012824520394,5766027140679119031,8120114257183771558,6661021429171954187,8587272067531344699,8336808347574732043,361771503466427572,5279527897450000612,2180521034751103083,5442619875317037000,13019925561071713092,814617423586069248,280382551297549073,4747671696167667502,2441279627698757918,1364082580084876126,8883264374549135902,7797634285702576977,5102701459358433]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_1 : List (List Nat) := [[w49,w3,w2,w17,w27],[w3,w4,w2,w50,w17,w27],[w19,w23,w3,w2,w17,w27],[w19,w3,w33,w2,w17,w27],[w34,w19,w3,w2,w17,w27],[w19,w3,w2,w50,w17,w27],[w45,w19,w3,w2,w17,w27],[w19,w23,w2,w17,w27],[w19,w3,w2,w17,w48,w27],[w3,w4,w2,w51,w17,w27],[w3,w4,w25,w48,w27],[w52,w3,w4,w2,w17,w27],[w3,w53,w4,w2,w17,w27],[w3,w4,w2,w54,w17,w27],[w3,w4,w2,w55,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6_1 : LevelN true s9_T 6 s9_d_6_1 := levelStep_fast (nl := 17) (nx := s9_x_5) (decHints s9_P 401 [3895110315580211683,4949932860197704366,2622296409572594869,5408335745371087910,3891225303620193160,2180622807045256758,1022652690671219169,14065502061281812018,3905572139894610240,11665196232152269731,10440650440056746979,16472494268510450836,1594944472697344400,11320389520965934129,12761264116444774906,16433126933266643675,10706712307903438353,3320594630761359777,411165818006814228,5787144928619497502,124160345121064280,8205626763394119454,72180756000963543,6969994472760533262,6629349316502164497,382923230672257115,11170176182327203701,361495690905509979,13030133391620589317,4689445572896338611,3315846780912344580,4472149381121]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_2 : List (List Nat) := [[w56,w3,w4,w17,w27],[w57,w3,w4,w2,w17,w27],[w57,w3,w2,w17,w27],[w3,w4,w28,w17,w27],[w58,w3,w4,w2,w27],[w3,w39,w4,w2,w17,w27],[w3,w59,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6_2 : LevelN true s9_T 6 s9_d_6_2 := levelStep_fast (nl := 17) (nx := s9_x_5) (decHints s9_P 164 [16221555520318393824,2712773493226806915,12526199860548224098,13411193991114924474,6981250253666442657,17717756954775785956,1923338170626947937,2369435536747389454,15789103390994718782,16293535140322326811,16221409224486203399,9302190873278553633,2163732965193044517,16312633862414803425,505798752]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6 : List (List Nat) := (s9_d_6_0 ++ (s9_d_6_1 ++ s9_d_6_2))
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := (LevelN_append s9_l_6_0 (LevelN_append s9_l_6_1 s9_l_6_2))
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 37 = s9_d_6.length := by decide +kernel
def s9_d_7_0 : List (List Nat) := [[w3,w4,w2,w15,w17,w27],[w16,w3,w4,w2,w17,w27],[w47,w4,w2,w17,w27],[w3,w4,w2,w17,w27,w60],[w19,w3,w4,w2,w17,w27],[w19,w3,w2,w17,w27],[w3,w4,w25,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7_0 : LevelN true s9_T 7 s9_d_7_0 := levelStep_fast (nl := 37) (nx := s9_x_6) (decHints s9_P 323 [2264835988681732837,16531463220011347512,13835326404151467008,1119069996099274574,12990512130322222273,456304172228162867,148064694090727910,16573499838035813390,5900856822112378953,5314683715065938174,5909002335527641665,1024065556572147493,1017864238840750902,1031649830913319968,12330732935728784211,1210010290302766111,7935252617069018728,1039998251319049230,4765956918908956257,1365769569480938017,3523524714464100911,15215625828566254443,2455625360730046713,1082278085666206913,9851765888126944517,2163424569543876878,16217050145446823983,9223668913819627011,81203224589]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_1 : List (List Nat) := [[w3,w4,w2,w17,w48,w27],[w41,w3,w4,w2,w17,w27],[w3,w4,w61,w2,w17,w27],[w3,w4,w2,w17,w27,w62],[w43,w3,w4,w2,w17,w27],[w63,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7_1 : LevelN true s9_T 7 s9_d_7_1 := levelStep_fast (nl := 37) (nx := s9_x_6) (decHints s9_P 412 [8680548055398292347,1950512167725268085,3420053421686196783,1137459909949355643,292752679959006592,15501708187714983950,3388401327432205569,1009384690484121101,12355658578922812868,3420516920608442247,37119804901193854,13190932539235634689,1432233196221657337,1094099849833628023,16160079038758600198,288234740342394740,1436967216277881134,2167361722812315931,17448055810571785442,5630028675328983091,378067138273748518,16303279141246013457,635590842175976067,6133348811146265886,16169644548358602848,13744914259479945235,17488699043266575,72125909268564543,1520878628883325550,1283773289839988246,4263567103378329120,1306351830433854388,2454885213252037441,2488258729280935953,648]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7 : List (List Nat) := (s9_d_7_0 ++ s9_d_7_1)
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := (LevelN_append s9_l_7_0 s9_l_7_1)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 13 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 13) (nx := s9_x_7) (decHints s9_P 44 [15387768650648085813,2119523977665416031,10446116282668181174,14055471635621660630,17658610019792040140,227]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 7668058320836127338
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64]
def s10_QM : List Nat := [1,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,5]]
def s10_d_1 : List (List Nat) := [[w3,w64]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w3,w64,w4],[w3,w64],[w65,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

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
def s11_d_1 : List (List Nat) := [[w3,w6],[w66,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w3,w1,w2],[w67,w3,w2],[w3,w64,w2],[w16,w3,w2]]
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

def s12_T : Nat := 1925318218725464760
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(71777214294589695,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[(0,1,2)]),(2,[(1,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(2,[(3,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,512,2048,4096]
def s12_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,4,3,7,5,6,12,14,15,13,11,19,20,22],[8,16,17,18,21,31,32,10,33,34,36,38,39,9,23,24],[25,26,27,28,29,30,35,37,40,41,42,43,44,45,46]]
def s12_d_3 : List (List Nat) := [[w68,w3,w69,w2],[w70,w71,w69,w2],[w9,w70,w4,w2],[w72,w70,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [5]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 4 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w73,w3,w4,w2,w17],[w3,w4,w74,w2,w17],[w13,w16,w3,w2,w17],[w14,w3,w7,w2,w17],[w3,w4,w7,w2,w17],[w3,w7,w2,w17],[w75,w14,w3,w2,w17],[w14,w3,w4,w40,w17],[w16,w14,w3,w4,w17],[w3,w4,w76,w2,w17],[w11,w16,w3,w4,w17],[w3,w4,w69,w2,w17],[w3,w69,w2,w17],[w68,w3,w4,w2,w17],[w70,w3,w4,w69,w2],[w70,w3,w69,w2],[w77,w70,w3,w2],[w70,w3,w4,w2,w78],[w68,w70,w3,w4,w2],[w70,w3,w4,w2,w40],[w16,w70,w3,w4,w2],[w79,w3,w4,w2,w40],[w79,w16,w3,w4,w2],[w9,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 4) (nx := s12_x_3) (decHints s12_P 49 [3988787491343589894,6013151530840700215,7508278063794686851,157655049]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w3,w4,w25,w40,w17],[w72,w3,w4,w2,w17],[w16,w3,w4,w25,w17],[w80,w16,w3,w4,w17],[w81,w3,w4,w2,w17],[w3,w82,w4,w2,w17],[w83,w3,w4,w2,w17],[w3,w4,w2,w84,w17],[w85,w3,w4,w2,w17],[w3,w4,w86,w2,w17],[w3,w86,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 4) (nx := s12_x_3) (decHints s12_P 14 [4907572306978675498]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 35 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := [[w13,w3,w4,w2,w17],[w14,w3,w4,w2,w17],[w11,w3,w4,w2,w17],[w70,w3,w4,w2,w17],[w70,w3,w4,w2],[w79,w3,w4,w2],[w3,w4,w2,w40,w17],[w16,w3,w4,w2,w17],[w87,w3,w4,w2,w17],[w3,w4,w25,w2,w17],[w80,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 35) (nx := s12_x_4) (decHints s12_P 229 [16150771589561454082,2489232437928806690,4263516882582180608,16159778854549434884,2464397242522487618,1369395416810243139,6015802155946021681,12346020590597555084,15837855893921270709,12322987417557986251,1239891921992737499,10534221954864119940,13986810738547313467,3369892233883955648,1373527728898253106,16231275494945005778,2613164017347200065,3962761259335954]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 11 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 11) (nx := s12_x_5) (decHints s12_P 26 [8867706003648088066,1268672733537012512,75]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9260150745909602826
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,1,5),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,7,[4,3,2,1],true) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,7,[4,3,2,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,9,11,13,15,17,23,31],[0,2,4,5,6,7,8,10,12,14,16,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,512,2048,8192,32768,131072,8388608,2147483648]
def s13_QM : List Nat := [1,4,16,32,64,128,256,1024,4096,16384,65536,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [135136]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 3327647950551526958
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 628261734531467448
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,128,2048]
def s15_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,0,1,3]]
def s15_d_3 : List (List Nat) := [[w0,w4,w2,w17],[w41,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9845581967043758242
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s16_B s11_B s11_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32,128,2048,32768]
def s16_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2016]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 274160810678158286
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,128,256,512]
def s17_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 16918030148870662856
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12154274953883855020
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12451517064844979404
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12465028069888666876
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s21_QM : List Nat := [1,2,256,512,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12304060409358372288
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,5,[3,0,4,2],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,5,[3,0,1,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18374966859414961920,5,[2,4,1,0],true) := mkSlice (w := 8) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (1080880403494997760,4,[4,1,0],true) := mkSlice (w := 8) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (3674993371882992384,4,[2,0,4],true) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,3,4,2],false) := mkSlice (w := 1) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(3689348814741910323,5,[3,0,4,2],false),(1085102592571150095,5,[3,0,1,4],false),(18374966859414961920,5,[2,4,1,0],true),(1080880403494997760,4,[4,1,0],true),(3674993371882992384,4,[2,0,4],true),(217020518514230019,4,[3,0,4],false),(12297829382473034410,4,[1,3,4,2],false),(18446462603027742720,4,[0,1,2,3],false),(281470681808895,4,[1,3,2,0],false),(17361641481138401520,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(4919131752989213764,3,[2,3,4],false),(93823560602965,3,[1,3,2],false),(14757170082422194176,3,[0,2,3],false),(17294086455919964160,3,[0,1,4],false)]
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(4,[(1,0,1)]),(0,[(2,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[6,7,8,10,11,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,9,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,128,256,1024,2048,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s22_QM : List Nat := [1,2,4,8,16,32,512,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 18 18 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,4,0,5,7,1,2,9,8,6,12,13,27,10,15,14],[22,18,19,20,11,21,23,24,25,26,28,29,17,30,16,31],[32]]
def s22_d_5 : List (List Nat) := [[w10,w3,w2,w17,w27],[w88,w4,w2,w17,w27,w89],[w88,w90,w4,w2,w17,w27],[w91,w3,w4,w2,w17,w27],[w92,w23,w3,w4,w2,w17],[w3,w4,w50,w17,w27],[w3,w93,w2,w17,w27],[w3,w2,w17,w94,w27],[w3,w4,w17,w95,w27],[w92,w3,w4,w2,w96],[w3,w2,w96,w17,w94],[w3,w4,w96,w17,w95],[w92,w3,w97,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 54 [165291312611109163,3696175163154610804,799167933599310714,16650104927761691447,3874320]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 13 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w3,w4,w1,w2,w17,w27],[w3,w4,w2,w15,w17,w27],[w70,w4,w2,w17,w27],[w88,w3,w4,w2,w17,w27],[w88,w4,w2,w17,w27],[w3,w4,w2,w17,w27,w60],[w23,w3,w4,w2,w17,w27],[w3,w4,w2,w17,w27,w98],[w19,w3,w4,w2,w17,w27],[w3,w4,w2,w17,w27,w62],[w99,w3,w4,w2,w17,w27],[w3,w4,w2,w96,w17,w27],[w3,w4,w2,w96,w17],[w92,w3,w4,w2,w17,w27],[w92,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 13) (nx := s22_x_5) (decHints s22_P 410 [7608306288196473058,7088914523364995075,2789018538941497874,11394411091288135186,2162259014134603296,2743084919143924193,1018131425559791682,2441265664588254752,16365520164126962702,4675372197250932225,804847363591350338,7298563837924737208,2468608296861590571,4803145470532789284,4136952460391716162,10909268901570293774,8805475361143298491,10778875609681712517,6922048125257277845,7518084252661072934,4760699007110877185,6752924924382740546,1159139154569913171,2166762492267464750,18100844398050848951,3314896767687721187,1253464499715840769,16221461974402392198,16365098941697603585,16149364980480744977,98573843]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 15 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 15) (nx := s22_x_6) (decHints s22_P 44 [12828699674607429298,5788912625701823930,13122189006076238675,396412240079]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 274385093870407626
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,8,9,10,11,14,15,17,18,19,22,23,24,25],[0,2,4,5,12,13,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,64,128,256,512,1024,2048,16384,32768,131072,262144,524288,4194304,8388608,16777216,33554432]
def s23_QM : List Nat := [1,4,16,32,4096,8192,65536,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [118752]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 1781200831592798392
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,128,2048,4096]
def s24_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [45024]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 110544383686261640
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,8,9,11,12,13,15,19,23,24],[0,1,2,4,5,6,10,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,256,512,2048,4096,8192,32768,524288,8388608,16777216]
def s25_QM : List Nat := [1,2,4,16,32,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 110526791500213128
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,8,9,11,13,15,19,23,24],[0,1,2,4,5,6,10,12,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,256,512,2048,8192,32768,524288,8388608,16777216]
def s26_QM : List Nat := [1,2,4,16,32,64,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [135136]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 623758066183571624
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,2048]
def s27_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 9845019008500271264
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [32,128,2048,32768]
def s28_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 12304059309846744256
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,3,4,2],false) := mkSlice (w := 1) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,3,4,2],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[3,0,1,4],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(1080880403494997760,3,[0,1,4],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[6,7,10,11,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [64,128,1024,2048,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s29_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 7 7 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,4,3,6,5]]
def s29_d_5 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 10 [434918002704]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 4534631067787607790
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s30_QM : List Nat := [1,16,256,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1248]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 9223512956879274026
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,5,[4,3,1,2],true) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,5,[4,3,1,2],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,15,31],[0,2,4,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,32768,2147483648]
def s31_QM : List Nat := [1,4,16,64,128,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [3296]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 9235334905903874090
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,15],[0,2,4,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,32768]
def s32_QM : List Nat := [1,4,16,64,128,256,512,1024,2048,4096,8192,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 4095 4 12 4096 68736258049 281474976710655 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2272]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 9867668192123486192
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s33_B s21_B s21_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,134217728,2147483648]
def s33_QM : List Nat := [1,2,4,8,65536,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 9867651699449065712
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s34_B s20_B s20_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,6,7,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,1048576,2097152,4194304,8388608,134217728,2147483648]
def s34_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 12316407014408104684
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s35_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 12320910682756000508
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s36_B s6_B s6_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s36_QM : List Nat := [1,2,256,1024,4096,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 182961526633267850
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide +kernel)
def s37_PM : List Nat := [2,8,128,512]
def s37_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 4095 4 12 4096 68736258049 281474976710655 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := []
def s37_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def stop_T : Nat := 11574756821970308096
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,48,52),(3,2,10),(4,0,16),(5,20,52)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,9,[0,2,1,3,4],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,2,0,3,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,3,1,4,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,5,3,0,2],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689292520605548544,7,[5,3,0,2],true) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,7,[3,1,2,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,7,[3,1,0,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914689804861440,6,[1,3,2,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1085102592318504960,6,[1,3,0,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (361700864190383365,6,[3,1,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (361700864106168320,5,[1,3,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,3,1,4,5],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214294589695,6,[4,2,5,0,1],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,5,3,0],true) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,0,2,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14355442858917939,5,[4,2,5,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,0,3,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (71776119077928960,5,[1,0,2,5],true) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (71777214277877760,5,[4,0,2,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (67555025218437360,5,[4,0,5,1],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,3,0,2],true) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,1,4,5],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (13511005043687472,4,[4,0,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3472275313511104512,4,[5,3,0],true) := mkSlice (w := 20) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14355223815585792,4,[0,2,5],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14355442855575552,4,[4,0,2],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3689292519746568192,4,[3,0,2],true) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (67553994426286080,4,[1,0,5],true) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (71776119061217280,4,[1,0,2],true) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,2,1,4,5],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757395258967641292,5,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,1,4,5],false) := mkSlice (w := 12) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4294967295,4,[3,4,1,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2459565876494606882,4,[4,2,3,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4,5],false) := mkSlice (w := 3) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (723401728380766730,4,[3,1,4,5],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,4,5,1],false) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,1,4,5],false) := mkSlice (w := 9) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,1,2,3],true) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,1,3,4],false) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,2,3,4],false) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,0,1,3],true) := mkSlice (w := 16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,2,3,5],false) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (252645135,4,[3,4,1,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (4042322160,4,[3,4,1,0],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,4,5],false) := mkSlice (w := 6) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],false) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (217020518514230019,4,[4,3,0,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,2,1,4],false) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (84215045,3,[3,4,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (1347440720,3,[3,4,1],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (361695345157406720,3,[5,1,3],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (12249977903424471040,3,[2,1,4],false) := mkSlice (w := 41) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],false) := mkSlice (w := 12) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (217017207094444032,3,[5,0,3],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (720586935663331840,3,[1,4,5],false) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (13889101254044418048,3,[0,3,5],false) := mkSlice (w := 22) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (13889313181676863488,3,[0,3,4],false) := mkSlice (w := 38) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (360293467831665920,3,[1,4,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (9838263503687778304,3,[2,3,4],false) := mkSlice (w := 35) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (9838113388281462784,3,[2,3,5],false) := mkSlice (w := 19) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (2459528347070365696,3,[2,3,5],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62 : SliceProp true stop_R stop_T (17294086451893370880,3,[0,1,4],false) := mkSlice (w := 44) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,9,[0,2,1,3,4],false),(3689348814741910323,8,[4,2,0,3,5],false),(17361641481138401520,8,[0,3,1,4,5],false),(18446462603027742720,8,[1,5,3,0,2],true),(3689292520605548544,7,[5,3,0,2],true),(6148914691236517205,7,[3,1,2,4,5],false),(1085102592571150095,7,[3,1,0,4,5],false),(6148914689804861440,6,[1,3,2,4],false),(1085102592318504960,6,[1,3,0,4],false),(361700864190383365,6,[3,1,4,5],false),(361700864106168320,5,[1,3,4],false),(12297829382473034410,6,[2,3,1,4,5],false),(71777214294589695,6,[4,2,5,0,1],false),(17361376567555522560,5,[1,5,3,0],true),(3689348813882916864,5,[4,0,2,3],false),(14355442858917939,5,[4,2,5,0],false),(3472328296227680304,5,[4,0,3,5],false),(71776119077928960,5,[1,0,2,5],true),(71777214277877760,5,[4,0,2,1],false),(67555025218437360,5,[4,0,5,1],false),(18446462598732840960,5,[1,3,0,2],true),(5787213827046133840,5,[3,1,4,5],false),(13511005043687472,4,[4,0,5],false),(3472275313511104512,4,[5,3,0],true),(14355223815585792,4,[0,2,5],true),(14355442855575552,4,[4,0,2],false),(3689292519746568192,4,[3,0,2],true),(67553994426286080,4,[1,0,5],true),(71776119061217280,4,[1,0,2],true),(18374966859414961920,5,[0,2,1,4,5],false),(14757395258967641292,5,[0,2,3,4,5],false),(17294086455919964160,4,[0,1,4,5],false),(4294967295,4,[3,4,1,0],false),(2459565876494606882,4,[4,2,3,5],false),(9838263505978427528,4,[2,3,4,5],false),(723401728380766730,4,[3,1,4,5],false),(11574427654092267680,4,[3,4,5,1],false),(12249977906276641280,4,[2,1,4,5],false),(6148820867675914240,4,[5,1,2,3],true),(12297829379609722880,4,[2,1,3,4],false),(14757395255531667456,4,[0,2,3,4],false),(1085086035472220160,4,[5,0,1,3],true),(14757170082422194176,4,[0,2,3,5],false),(252645135,4,[3,4,1,0],false),(4042322160,4,[3,4,1,0],false),(13889313184910721216,4,[0,3,4,5],false),(17361641477096079360,4,[0,1,3,4],false),(217020518514230019,4,[4,3,0,5],false),(18374966855136706560,4,[0,2,1,4],false),(84215045,3,[3,4,1],false),(1347440720,3,[3,4,1],false),(361695345157406720,3,[5,1,3],true),(12249977903424471040,3,[2,1,4],false),(5764695485306654720,3,[1,4,5],false),(217017207094444032,3,[5,0,3],true),(720586935663331840,3,[1,4,5],false),(13889101254044418048,3,[0,3,5],false),(13889313181676863488,3,[0,3,4],false),(360293467831665920,3,[1,4,5],false),(9838263503687778304,3,[2,3,4],false),(9838113388281462784,3,[2,3,5],false),(2459528347070365696,3,[2,3,5],false),(17294086451893370880,3,[0,1,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(0,[(1,0,2)]),(1,[(2,2,3)]),(9,[(3,0,1)]),(1,[(0,1,2),(1,5,3)]),(2,[(1,0,1)]),(4,[(0,2,3),(1,4,1)]),(4,[(0,2,3)]),(4,[(0,2,3),(3,1,2)]),(2,[(1,0,2),(2,5,1)]),(0,[(1,0,2),(2,5,3)]),(4,[(3,1,2)]),(7,[(2,0,1)]),(2,[(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(3,[(1,3,4)]),(4,[(1,2,3)]),(4,[(1,2,3),(3,1,2)]),(1,[(1,1,2),(0,5,4)]),(3,[(1,3,4),(0,5,1)]),(4,[(1,2,3),(0,4,0)]),(4,[(1,2,3),(2,4,1)]),(0,[(1,0,2),(1,0,1)]),(1,[(2,1,2),(1,5,3)]),(0,[(3,0,1),(1,5,3)]),(2,[(2,0,1)]),(4,[(3,2,3),(1,4,1)]),(4,[(3,2,3)]),(0,[(3,2,3),(1,0,2)]),(0,[(3,0,1)]),(4,[(3,2,3),(3,1,2)]),(8,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(3,0,1)]),(4,[(1,1,2),(2,4,1)]),(22,[(0,0,2)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(0,[(1,0,3)]),(4,[(1,1,2)]),(0,[(1,0,3),(1,0,2)]),(0,[(2,0,3),(1,5,2)]),(1,[(2,2,3),(3,5,1)]),(4,[(3,1,2),(3,4,3)]),(24,[(3,0,1)]),(4,[(0,1,2)]),(0,[(2,0,3)]),(5,[(0,0,1)]),(0,[(1,0,2),(0,5,3)]),(0,[(2,2,3),(1,5,0)]),(1,[(0,1,4)]),(4,[(0,0,3)]),(4,[(0,0,3),(2,1,2)]),(0,[(3,2,3),(1,5,0)]),(9,[(2,0,1)]),(0,[(3,2,3)]),(4,[(0,0,3),(1,4,1)]),(9,[(0,0,1)]),(4,[(0,1,2),(0,0,3)]),(0,[(1,2,3),(1,5,0)]),(4,[(1,1,2),(0,0,3)]),(4,[(3,1,2),(0,0,3)]),(23,[(3,1,2)]),(22,[(2,0,1)]),(27,[(1,0,1)]),(2,[(0,3,4)]),(2,[(2,3,4),(3,5,3)]),(4,[(3,1,2),(1,1,3)]),(4,[(3,1,2),(3,1,3)]),(4,[(3,1,2),(2,0,1)]),(10,[(2,0,1)]),(58,[(2,0,1)]),(26,[(3,0,1),(1,3,2)]),(10,[(2,0,2),(2,0,1)]),(58,[(1,0,1)]),(36,[(0,1,2)]),(7,[(0,0,1),(3,4,0)]),(26,[(3,0,1)]),(26,[(3,0,1),(3,1,2)]),(56,[(0,0,2)]),(4,[(1,1,3)]),(0,[(1,1,3)]),(4,[(1,1,3),(0,4,0)]),(0,[(2,1,3),(1,5,2)]),(4,[(3,1,3)]),(0,[(2,1,3)]),(4,[(2,0,1)]),(2,[(2,0,1),(1,5,2)]),(8,[(1,0,2),(0,4,1)]),(0,[(1,0,2),(1,1,3)]),(2,[(2,1,2)]),(0,[(1,0,2),(2,1,3)]),(4,[(3,2,3),(2,0,1)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(4,[(1,2,3),(2,0,1)]),(24,[(0,1,2)]),(0,[(2,0,2),(1,1,3)]),(2,[(3,1,4)]),(2,[(2,0,2),(1,5,1)]),(0,[(2,0,2),(1,5,3)]),(4,[(0,2,3),(2,0,1)]),(0,[(3,0,4)]),(2,[(3,0,3)]),(6,[(0,0,3)]),(7,[(0,1,3)]),(28,[(0,1,2)]),(2,[(3,0,1)]),(4,[(0,2,3),(1,1,2)]),(20,[(0,2,3)]),(2,[(3,0,3),(0,3,4)]),(0,[(1,3,4)]),(0,[(3,3,4),(1,5,3)]),(3,[(1,1,2)]),(4,[(1,0,1)]),(4,[(1,0,1),(0,2,3)]),(0,[(0,3,4),(3,5,3)]),(4,[(3,0,1),(0,2,3)]),(6,[(0,3,4),(3,5,0)]),(36,[(1,1,3)]),(0,[(1,0,3),(0,5,4)]),(2,[(1,0,1),(0,5,3)]),(3,[(1,2,3),(1,1,2)]),(4,[(1,1,2),(1,0,1)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,0,1)]),(0,[(3,2,3),(0,0,1)]),(0,[(0,3,4)]),(5,[(0,0,3),(1,5,1)]),(0,[(0,3,4),(1,5,2)]),(7,[(0,1,3),(1,4,0)]),(2,[(0,1,3)]),(0,[(3,3,4)]),(0,[(3,3,4),(0,0,1)]),(2,[(3,1,3)]),(20,[(0,2,3),(2,4,0)]),(4,[(0,2,3),(3,4,0)]),(2,[(0,3,4),(1,5,1)]),(26,[(0,1,2)]),(0,[(1,0,3),(1,0,1)]),(0,[(1,0,1),(3,5,4)]),(0,[(3,1,4),(2,5,0)]),(0,[(3,0,4),(2,5,1)]),(2,[(2,3,4)]),(0,[(0,0,4)]),(2,[(0,0,3)]),(0,[(3,0,4),(1,0,1)]),(26,[(1,1,2),(2,3,0)]),(0,[(0,3,4),(1,0,1)]),(20,[(1,2,3)]),(4,[(1,2,3),(1,0,1)]),(6,[(0,0,3),(1,5,1)]),(7,[(1,1,2),(0,4,3)]),(0,[(3,0,1),(3,5,4)]),(8,[(0,1,3)]),(2,[(0,0,3),(0,3,4)]),(0,[(1,0,3),(2,5,2)]),(0,[(0,3,4),(1,0,3)]),(0,[(0,3,4),(1,0,3),(3,0,1)]),(8,[(1,1,2),(0,4,3)]),(2,[(1,0,1),(0,3,4)]),(20,[(3,2,3)]),(2,[(3,0,3),(1,5,1)]),(2,[(1,1,2)]),(2,[(0,1,3),(1,5,2)]),(4,[(3,2,3),(3,4,0)]),(28,[(3,1,2)]),(60,[(1,1,2)]),(2,[(0,3,4),(1,5,2)]),(4,[(3,2,3),(1,0,1)]),(4,[(3,0,1),(3,2,3)]),(0,[(3,0,1),(1,5,2)]),(9,[(0,0,2)]),(26,[(3,1,2),(1,3,0)]),(0,[(1,0,3),(3,0,1)]),(0,[(2,0,3),(3,5,4)]),(0,[(3,0,1),(0,3,4)]),(0,[(2,0,3),(3,2,4)]),(5,[(3,1,3),(0,3,4)]),(7,[(3,0,3)]),(29,[(3,2,3),(0,3,4)]),(0,[(3,0,4),(3,0,1)]),(0,[(0,3,4),(1,5,0)]),(20,[(3,2,3),(1,4,0)]),(4,[(3,0,2),(3,2,3)]),(26,[(3,1,2)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(1,0,3),(3,0,4)]),(60,[(0,0,2)]),(4,[(2,0,3),(1,1,2)]),(0,[(1,1,3),(0,5,4)]),(0,[(1,0,3),(3,1,4)]),(0,[(3,1,4)]),(7,[(2,1,3)]),(0,[(3,3,4),(1,0,3)]),(9,[(0,0,2),(1,4,1)]),(4,[(0,0,2),(1,1,2)]),(28,[(1,0,1)]),(0,[(3,3,4),(2,5,0)]),(3,[(0,1,3),(3,5,4)]),(4,[(0,0,2),(3,4,3)]),(28,[(3,0,1)]),(0,[(1,0,3),(0,1,4)]),(9,[(0,2,3),(3,4,0)]),(0,[(0,1,4)]),(4,[(1,1,2),(0,4,0)]),(26,[(1,0,1)]),(0,[(3,0,4),(1,5,3)]),(0,[(1,0,3),(1,1,2)]),(0,[(2,1,2),(1,5,3)]),(4,[(1,1,3),(1,1,2)]),(0,[(1,0,3),(2,1,2)]),(5,[(0,1,3)]),(9,[(0,1,2)]),(7,[(0,0,3)]),(9,[(3,1,2)]),(9,[(3,1,2),(0,2,3)]),(10,[(2,1,2),(3,0,2)]),(4,[(3,1,2),(2,0,2)]),(4,[(2,0,3),(3,1,2)]),(0,[(1,1,2),(2,5,0)]),(0,[(1,1,2),(2,5,3)]),(0,[(2,0,3),(3,2,3)]),(0,[(1,1,3),(2,5,0)]),(0,[(0,2,3),(1,1,3)]),(0,[(3,1,4),(1,5,0)]),(4,[(3,1,2),(3,4,0)]),(3,[(2,1,3)]),(0,[(3,0,4),(1,5,2)]),(7,[(1,0,3)]),(3,[(2,1,4)]),(0,[(3,1,4),(1,5,2)]),(0,[(3,1,4),(1,5,3)]),(3,[(2,1,4),(1,5,2)]),(4,[(1,0,1),(3,1,2)]),(28,[(1,0,1),(3,1,2)]),(29,[(0,2,3)]),(29,[(3,2,3)]),(28,[(1,1,2)]),(2,[(2,0,1),(0,3,4)]),(0,[(3,0,4),(2,5,3)]),(0,[(2,0,3),(1,1,2)]),(0,[(2,1,2)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,0,3),(3,1,4)]),(10,[(1,0,2)]),(10,[(2,0,2)]),(2,[(3,0,1),(3,5,4)]),(7,[(0,0,1)]),(0,[(0,0,4),(1,1,3)]),(7,[(2,0,1),(3,4,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(3,0,4),(3,5,3)]),(0,[(3,0,4),(0,5,1)]),(8,[(3,2,3),(1,4,1)]),(10,[(1,1,2),(2,3,0)]),(0,[(3,0,4),(1,1,3)]),(0,[(3,0,4),(2,1,3)]),(2,[(2,1,2),(1,5,0)]),(0,[(3,2,3),(1,5,1)]),(2,[(3,1,4),(1,5,2)]),(0,[(3,2,3),(2,1,3)]),(1,[(3,3,4),(0,5,1)]),(0,[(3,1,3)]),(0,[(1,1,3),(2,5,2)]),(7,[(3,2,3),(2,4,1)]),(4,[(0,0,2),(1,1,3)]),(3,[(0,1,3)]),(4,[(0,0,2)]),(3,[(2,1,3),(1,5,2)]),(4,[(2,0,2),(1,4,1)]),(4,[(2,0,2),(1,1,3)]),(4,[(2,0,2)]),(0,[(3,3,4),(2,5,1)]),(4,[(3,1,3),(1,0,1)]),(4,[(3,1,3),(0,4,0)]),(4,[(3,1,3),(3,4,0)]),(4,[(3,1,3),(2,0,2)]),(0,[(0,1,4),(1,5,3)]),(2,[(1,1,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(1,1,3)]),(25,[(3,1,2)]),(25,[(2,0,1)]),(25,[(0,0,1)]),(0,[(2,2,3)]),(27,[(1,0,2)]),(22,[(2,0,2)]),(4,[(0,0,2),(1,4,1)]),(3,[(2,1,4),(1,5,0)]),(4,[(2,0,3)]),(28,[(3,0,2)]),(26,[(3,0,2)]),(0,[(3,1,4),(3,0,4)]),(61,[(1,1,2)]),(7,[(1,1,3)]),(10,[(1,1,2)]),(4,[(0,0,3),(2,0,2)]),(28,[(1,0,2)]),(54,[(3,0,2)]),(6,[(0,0,4),(3,5,3)]),(3,[(2,1,4),(1,5,3)]),(4,[(2,0,3),(1,4,2)]),(4,[(2,0,3),(1,4,1)]),(48,[(0,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,14,15,16,20,24,25,26,42,43,46,48,53,55,61],[0,2,8,9,12,13,17,18,21,22,23,39,45,52,59,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,16384,32768,65536,1048576,16777216,33554432,67108864,4398046511104,8796093022208,70368744177664,281474976710656,9007199254740992,36028797018963968,2305843009213693952]
def stop_QM : List Nat := [1,4,256,512,4096,8192,131072,262144,2097152,4194304,8388608,549755813888,35184372088832,4503599627370496,576460752303423488,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 368 368 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[9,27,10,22,15,17,7,11,24,18,8,19,12,6,5,29],[28,37,13,21,34,31,20,35,48,30,23,25,55,60,40,4],[49,52,16,41,2,26,32,56,43,51,33,46,1,3,42,53],[45,59,36,39,54,73,47,101,0,50,38,113,57,105,14,118],[90,64,44,142,122,146,62,144,61,65,89,148,116,58,158,112],[228,99,67,97,69,127,124,123,93,167,106,70,166,234,72,104],[260,100,107,119,223,164,126,180,79,168,75,165,266,88,68,182],[63,139,154,109,270,78,96,98,199,160,242,71,149,143,264,134],[140,74,369,375,383,171,86,115,207,175,361,241,114,130,87,103],[218,368,371,373,282,351,156,370,380,279,415,110,374,378,190,157],[215,372,125,377,392,416,423,221,494,227,91,384,388,391,393,409],[412,413,418,458,276,508,560,84,183,203,366,248,117,194,189,376],[379,381,382,258,386,387,389,390,396,399,401,403,404,422,426,177],[454,240,475,480,486,493,501,502,531,548,559,561,564,599,674,694],[82,331,335,121,249,92,132,385,229,394,395,400,402,406,407,408],[414,420,421,437,251,459,462,482,487,489,499,500,503,510,511,528],[529,532,533,536,553,562,573,579,584,598,608]]
def stop_d_3 : List (List Nat) := [[w100,w101,w102,w103],[w104,w101,w102,w103],[w3,w105,w102,w103],[w106,w107,w101,w103],[w106,w108,w101,w103],[w106,w109,w3,w103],[w106,w110,w4,w111],[w112,w23,w113,w114]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 10 [4969863886352022319,16088257001259596591,247936]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 8 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w106,w115,w4,w116,w27],[w106,w3,w101,w102,w103],[w3,w101,w102,w103],[w106,w100,w101,w103,w98],[w106,w104,w101,w103,w98],[w106,w3,w105,w103,w98],[w117,w106,w3,w101,w103],[w106,w4,w111,w118,w27],[w106,w4,w119,w120,w27],[w106,w110,w4,w119,w27],[w106,w110,w4,w121,w122],[w106,w110,w4,w1,w103],[w4,w105,w17,w123,w103],[w124,w4,w125,w17,w126],[w4,w127,w29,w128,w27],[w112,w3,w17,w129,w130],[w131,w19,w132,w17,w103],[w106,w4,w133,w129,w27],[w112,w4,w1,w17,w129],[w131,w19,w133,w17,w129],[w134,w131,w19,w17,w103],[w135,w3,w136,w2,w103],[w137,w135,w138,w17,w103],[w138,w139,w17,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 8) (nx := stop_x_3) (decHints stop_P 46 [2284154110271496044,14726713748485006843,7346584311716332796,5721532297577887583,17604436770775090676,1655049872076795716,15058646742837849916,13013970215267675]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w141,w17,w140,w103],[w142,w135,w138,w17,w103],[w143,w17,w140,w103],[w137,w4,w17,w144,w103],[w137,w135,w4,w17,w103],[w137,w19,w138,w17,w103],[w142,w4,w17,w144,w103],[w142,w135,w4,w17,w103],[w145,w17,w140,w103],[w4,w146,w140,w144,w103],[w135,w4,w146,w140,w103],[w142,w19,w138,w17,w103],[w142,w19,w141,w17,w103],[w147,w4,w148,w149,w27],[w150,w3,w4,w17,w116],[w151,w115,w3,w4,w17],[w152,w151,w3,w4,w17],[w3,w4,w153,w116,w98],[w19,w3,w4,w153,w116],[w3,w154,w4,w17,w116],[w3,w4,w155,w126,w27],[w3,w4,w156,w116,w98],[w19,w3,w4,w156,w116],[w3,w157,w4,w17,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 8) (nx := stop_x_3) (decHints stop_P 25 [2579069397679349308,2073585605658360892,57487630245481691]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w106,w158,w4,w103,w27],[w106,w100,w4,w116,w27],[w19,w3,w4,w159,w116],[w160,w4,w1,w159,w103],[w160,w23,w4,w159,w103],[w23,w133,w113,w114,w27],[w112,w23,w4,w116,w113],[w112,w3,w113,w114,w27],[w161,w3,w4,w116,w113],[w151,w3,w4,w133,w113],[w4,w146,w162,w163,w103],[w164,w4,w146,w162,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 8) (nx := stop_x_3) (decHints stop_P 10 [12811645486587932012,3277]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 60 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w4,w165,w17,w123,w27],[w106,w166,w4,w103,w27],[w106,w167,w4,w27,w122],[w106,w168,w4,w103,w27],[w3,w4,w101,w17,w123,w103],[w106,w47,w4,w126,w27],[w106,w3,w4,w116,w27],[w169,w106,w3,w101,w123,w122],[w106,w3,w4,w101,w123,w103],[w169,w106,w170,w101,w27,w122],[w106,w170,w4,w101,w103,w27],[w169,w106,w171,w101,w27,w122],[w106,w171,w4,w101,w103,w27],[w106,w3,w101,w102,w27,w122],[w3,w101,w102,w27,w122],[w106,w3,w101,w103,w98],[w106,w172,w3,w101,w27,w122],[w169,w106,w3,w173,w27,w122],[w106,w3,w4,w173,w103,w27],[w106,w174,w3,w4,w27],[w106,w100,w4,w101,w103,w27],[w106,w104,w4,w101,w103,w27],[w106,w3,w4,w105,w103,w27],[w106,w4,w111,w175,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 186 [14730373660378114987,15623526656017613343,7818801748755211976,2192183801678753068,10181949973242539149,3187578004239650092,1220773597886057847,3585950656326569357,15552836916168746675,7348967236770909383,2295670107724893292,9286208790515337147,1085638852612162037,13472755233788195265,17820498497631285519,17370120965744959350,15048163593856769312,12825351016984673472,14719158105717930015,7419504215070298060,14706206532989603020,15759308235685826523,16267299942256989400,7806132676459613379,13472749317844205791,2447937038557312623,146179496632268]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w106,w176,w4,w119,w27,w122],[w106,w4,w119,w118,w27],[w106,w4,w119,w175,w103,w27],[w106,w4,w177,w175,w122],[w106,w4,w121,w118,w27,w122],[w106,w110,w4,w1,w27,w122],[w106,w4,w1,w118,w103,w27],[w106,w178,w4,w1,w27,w122],[w106,w179,w4,w121,w27,w122],[w106,w179,w4,w1,w103,w27],[w4,w180,w17,w123,w122],[w4,w101,w17,w123,w103],[w106,w4,w105,w17,w103,w27],[w181,w4,w125,w17,w126,w27],[w13,w124,w4,w17,w126,w27],[w23,w2,w17,w182,w183,w122],[w184,w2,w17,w185,w130,w122],[w184,w4,w2,w29,w103,w186],[w14,w185,w130,w48,w27,w122],[w187,w4,w2,w29,w27,w186],[w3,w188,w2,w17,w27,w186],[w3,w188,w2,w27,w186],[w4,w1,w2,w189,w103,w27],[w23,w4,w2,w189,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 93 [13744054668014620139,14472440322044786558,16050473619762363574,12857641682098842803,9581643019651805054,10177128271150232975,13962483458845331679,12957116496340046812,14757556884293800925,12897044830258714101,3399194053625145599,15884474911521987614,1668081294100239]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w3,w4,w2,w189,w103,w98],[w19,w3,w4,w2,w189,w103],[w190,w4,w17,w185],[w191,w165,w17,w27],[w19,w3,w4,w17,w192,w103],[w23,w4,w2,w193,w103,w27],[w3,w2,w193,w27,w194],[w3,w4,w2,w193,w103,w98],[w19,w3,w4,w2,w193,w103],[w3,w4,w195,w27,w186],[w4,w1,w17,w195,w103,w27],[w19,w3,w4,w17,w195,w103],[w3,w4,w17,w196,w103],[w197,w19,w3,w4,w17,w103],[w167,w138,w17,w103,w27],[w167,w4,w17,w140,w103],[w12,w4,w140,w103,w186],[w198,w12,w4,w140,w103],[w79,w19,w167,w4,w17,w103],[w13,w4,w17,w193,w103,w27],[w19,w3,w4,w17,w193,w103],[w79,w199,w19,w4,w29,w103],[w23,w4,w200,w17,w129,w185],[w67,w201,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 165 [7862741691086741133,16839498531565855006,13916662382077274801,6655987943867122163,18286602251424089375,1005744642053663856,7792669758861327550,14324790290802293868,14108594312250768821,13668675315923930051,3180224602536947245,3038419414884768860,2721800175949435122,15340879984026638890,1084828478402777342,15403931274161511453,15059825416960175382,4346521145481092059,2216172806978590418,2169642320346073571]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w115,w4,w17,w29,w116,w27],[w152,w4,w17,w29,w116,w27],[w202,w3,w4,w17,w116,w27],[w203,w3,w4,w29,w128,w27],[w204,w4,w96,w29,w128,w27],[w205,w4,w96,w29,w128,w27],[w3,w4,w96,w128,w206,w27],[w207,w3,w4,w96,w128,w27],[w112,w3,w17,w185,w130,w122],[w3,w200,w17,w129,w130,w27],[w3,w208,w17,w185,w130,w122],[w209,w3,w210,w130,w27,w122],[w132,w4,w17,w211,w103,w27],[w131,w132,w4,w17,w103,w27],[w19,w132,w4,w17,w29,w103],[w4,w1,w133,w17,w129,w27],[w3,w133,w17,w212,w27],[w19,w3,w4,w133,w17,w129],[w112,w3,w4,w17,w129],[w13,w4,w146,w29,w103,w27],[w19,w3,w4,w146,w29,w103],[w3,w2,w212,w27,w186],[w131,w19,w213,w2,w17,w103],[w4,w133,w17,w129,w214,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 66 [17910694323211317612,18099849215340502932,15023735636408192048,14685329954443086584,15483295103351504827,7885153092326899638,16552357622221421611,15777742062040968129,1111611139022065628,20987]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w215,w4,w133,w17,w129,w27],[w4,w133,w17,w129,w211,w27],[w131,w4,w133,w17,w129,w27],[w19,w4,w133,w17,w129,w29],[w19,w4,w146,w29,w103],[w134,w4,w17,w211,w103,w27],[w134,w131,w4,w17,w103,w27],[w134,w19,w4,w17,w29,w103],[w3,w216,w138,w126,w27],[w135,w3,w138,w2,w103,w186],[w198,w135,w3,w138,w2,w103],[w3,w138,w17,w116,w27],[w3,w138,w146,w103,w27],[w3,w136,w138,w2,w103,w27],[w137,w4,w1,w17,w103,w27],[w137,w19,w3,w4,w17,w103],[w217,w4,w17,w140,w103],[w3,w4,w17,w218,w140,w103],[w3,w4,w17,w140,w116],[w219,w4,w121,w17,w140,w122],[w219,w4,w1,w17,w140,w103],[w220,w2,w17,w140,w103],[w221,w4,w17,w140,w103],[w3,w222,w17,w140,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 177 [18207966401318817677,7904096323747273680,1255689074769320719,14756078338487078092,5827395526920565756,14730107928971253758,13602521025619473259,7808257819680505277,6659748922163686492,6691183344045771884,7795269292624993388,13328644834283252828,7848996227289660444,13604474736021868834,1640936191893250589,2142812706533432414,14965776910077660635,15403945549339098837,13915596276034291150,6641784851929025734,4340392596259332396,44204]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w3,w4,w146,w140,w103],[w3,w2,w223,w27,w186],[w142,w4,w1,w17,w103,w27],[w142,w19,w3,w4,w17,w103],[w79,w19,w3,w4,w146,w103],[w138,w224,w225,w17,w27],[w135,w226,w138,w225,w17,w122],[w135,w138,w225,w17,w103],[w138,w225,w17,w227,w27,w122],[w137,w138,w17,w103,w27],[w138,w228,w17,w140,w122],[w138,w229,w17,w140,w27],[w138,w230,w17,w140,w103],[w219,w226,w138,w17,w140,w122],[w219,w138,w17,w140,w103],[w199,w138,w17,w140,w103],[w79,w138,w139,w17,w27],[w135,w138,w2,w17,w231,w103],[w79,w199,w135,w138,w17,w103],[w142,w138,w17,w103,w27],[w79,w141,w17,w103,w27],[w232,w138,w200,w17,w27],[w41,w135,w138,w17,w103],[w135,w138,w133,w17,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 289 [13971773398777097308,1142898312680422604,3437309811550649799,13816142949269666721,1034942868600239831,18247439294853398303,4340457309993778429,11681768031853277711,14053680313052130669,16081841612208006085,5425689571231332897,14250166023216728971,14250166363991258051,3196473759179720131,15259253139114244787,4340380415060532670,154757165689400813,18239065833871425772,10876973487789964748,14755167164186693212,14251309955117597228,7885002446248928213,16570202646903156060,12824879325840826316,15806524444583917266,14249991202323882715,14249639720232867266,4349471583873373938,1098381549890341693,4381019421637199297,18392574207500106956,14468955655027591346,6862620432965522172,4380892122950976462,2219361969270373580,14757438356590884415,11729711]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w138,w17,w116,w27],[w232,w138,w133,w17,w27],[w112,w138,w17,w103],[w138,w146,w103,w27],[w135,w4,w233,w17,w140,w103],[w137,w4,w17,w140,w103],[w137,w4,w138,w17,w103,w27],[w79,w143,w17,w103,w27],[w79,w137,w19,w4,w17,w103],[w219,w4,w226,w17,w140,w122],[w219,w4,w138,w17,w140,w103],[w219,w234,w17,w140,w103],[w79,w219,w135,w4,w17,w103],[w142,w4,w17,w140,w103],[w79,w222,w17,w140,w103],[w4,w17,w218,w140,w103],[w4,w17,w140,w116],[w235,w4,w236,w17,w140,w103],[w4,w237,w17,w140,w103,w122],[w4,w237,w17,w140,w103],[w4,w238,w17,w140,w103],[w219,w135,w4,w17,w140,w103],[w219,w239,w4,w17,w140,w122],[w240,w4,w17,w140,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 257 [4525093760272178907,6646288566288420571,14250458795768503356,6655285595067368899,18357741647451721676,13911370960127126544,14249688066381582588,14249932061028626677,15071557510022679756,16559365484958195967,12619827957507091888,2157802825053296895,1025796902169468834,16046092574975155292,15572881877522302678,17144094164777772319,13672610489934270956,1130684823069597229,14514868901658098882,9358236629376831717,14514868899232803070,6633263218757334469,2458451221790158110,3601506541023113697,17518823107576143820,2139528602820107441,1568874110451916604,2246237299471608862,14033516477722403099,1288611899412106949,12884447781059624642,12753843468889894333,34]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w222,w17,w140,w103],[w4,w146,w140,w103],[w142,w4,w138,w17,w103,w27],[w142,w234,w17,w103,w27],[w79,w142,w19,w4,w17,w103],[w142,w4,w141,w17,w103,w27],[w142,w141,w17,w103,w27],[w142,w241,w17,w103,w27],[w142,w19,w4,w17,w103],[w79,w145,w17,w103,w27],[w79,w19,w4,w146,w103],[w47,w242,w17,w126,w27],[w47,w124,w4,w17,w126,w27],[w47,w243,w244,w2,w123,w122],[w47,w243,w2,w123,w122],[w245,w4,w244,w17,w126,w27],[w246,w245,w47,w4,w17,w27],[w23,w247,w4,w17,w116],[w3,w4,w17,w116,w248,w249],[w23,w115,w4,w17,w116,w248],[w152,w23,w4,w17,w116,w248],[w191,w250,w17,w27],[w191,w251,w17,w27,w122],[w23,w4,w17,w116,w248,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 218 [14036347006938640865,17709808897943061955,17940967754635612003,16221503840036003788,719220383802320309,15784655157492246769,17449231399233150171,7885002636372381617,3405598676362411100,14327577826564315643,12895425192790445253,17709334471577448927,12822000768162684080,12751317957619298783,2237792147119809084,6665878437265284632,18095197616841964588,18215670007822032651,1066495478873407409,6562126579228923935,9037700246270602075,17642997589920799867,5557992598460706642,18121213162541611869,6582875054283709691,2205456963762617180,4534032645156970155,17072103076907392683,8889240265763384429,91]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w3,w4,w252,w17,w253,w27],[w3,w4,w254,w96,w253,w27],[w3,w4,w254,w17,w255,w27],[w3,w4,w254,w256,w96,w17],[w3,w4,w254,w17,w257,w27],[w258,w147,w4,w148,w17,w27],[w259,w147,w4,w148,w17,w27],[w147,w148,w17,w260,w27],[w147,w201,w261,w17,w27],[w262,w147,w4,w201,w17,w27],[w263,w147,w264,w27],[w3,w262,w4,w148,w17,w27],[w87,w3,w4,w148,w149,w27],[w152,w265,w4,w17,w116,w27],[w115,w4,w17,w248,w266,w27],[w3,w4,w153,w116,w248,w27],[w3,w124,w4,w17,w116,w248],[w115,w4,w1,w17,w116,w27],[w115,w4,w17,w266,w27],[w23,w115,w4,w17,w116,w27],[w115,w3,w4,w17,w116,w98],[w19,w115,w3,w4,w17,w116],[w3,w4,w17,w116,w266,w98],[w19,w3,w4,w17,w116,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 73 [10511176958019838300,17859403782484163989,2030615190273319696,10503304987779776739,2058674744881439516,3151828529100405116,13141341515305127532,16628915777634552780,1133999801566702577]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w3,w4,w17,w116,w249,w27],[w152,w4,w1,w17,w116,w27],[w152,w23,w4,w17,w116,w27],[w152,w3,w4,w17,w116,w98],[w152,w19,w3,w4,w17,w116],[w3,w267,w17,w116,w27],[w3,w4,w153,w116,w27],[w3,w124,w4,w17,w116,w27],[w3,w124,w4,w17,w116],[w268,w3,w4,w17,w116,w98],[w19,w268,w3,w4,w17,w116],[w3,w269,w17,w116,w27],[w3,w4,w17,w270,w116],[w271,w272,w4,w17,w273,w27],[w169,w271,w4,w17,w273,w27],[w271,w4,w17,w274,w27],[w271,w3,w4,w275,w126,w27],[w271,w3,w4,w17,w116,w98],[w19,w271,w3,w4,w17,w116],[w276,w3,w4,w17,w126,w27],[w3,w242,w17,w116,w27],[w3,w272,w4,w156,w126,w27],[w3,w4,w156,w126,w27,w98],[w169,w3,w4,w156,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 112 [14177327007121890427,14324768219662239174,14596693367460316614,14323073777737907643,13604472650436363718,13339082962876811191,15788091834888932603,13604473689661529307,13672027745626647771,7736195865428603324,1220773932342074571,14391172099044507005,15477689724269086150,13530642092056367655,3168479197]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w19,w3,w4,w156,w126,w27],[w3,w4,w156,w116,w27],[w3,w124,w272,w4,w17,w126],[w169,w3,w124,w4,w17,w126],[w3,w157,w4,w17,w126,w27],[w181,w3,w4,w275,w126,w27],[w181,w3,w4,w17,w116,w98],[w277,w3,w4,w17,w126,w27],[w19,w181,w3,w4,w17,w116],[w3,w4,w278,w116,w27],[w3,w279,w17,w116,w27],[w158,w4,w1,w17,w103,w27],[w19,w158,w3,w4,w17,w103],[w100,w4,w1,w17,w116,w27],[w19,w100,w3,w4,w17,w116],[w19,w3,w4,w159,w48,w103],[w3,w4,w159,w116,w27],[w19,w104,w3,w4,w17,w116],[w41,w19,w3,w4,w159,w103],[w280,w3,w4,w281,w27],[w282,w3,w4,w281,w27],[w112,w3,w4,w283,w27],[w204,w4,w17,w284,w128,w27],[w285,w4,w17,w284,w128,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 98 [9181815292326311890,14032228789073501174,14709378566441356071,13239389891264413691,7808217474423114959,13577328195501083852,12955290267640712381,18143996824499648207,16552354565611941243,9222190041919158256,14662961361499942167,14635604552840031179,120742202571]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w4,w17,w286,w284,w128,w27],[w287,w4,w17,w284,w128,w27],[w3,w4,w17,w288,w128,w27],[w3,w4,w96,w149,w128,w27],[w204,w4,w96,w17,w289,w27],[w3,w4,w17,w290,w128,w27],[w3,w4,w96,w291,w128,w27],[w3,w4,w96,w17,w128,w249],[w3,w292,w96,w17,w128,w27],[w3,w4,w17,w127,w128,w27],[w3,w4,w96,w156,w128,w27],[w3,w124,w4,w96,w17,w128],[w3,w293,w17,w128,w27],[w294,w3,w4,w96,w128,w27],[w295,w3,w4,w128,w264,w27],[w3,w296,w297,w2,w298,w17],[w3,w299,w2,w17,w300,w103],[w19,w3,w4,w17,w301,w103],[w100,w4,w146,w302,w103,w27],[w112,w3,w220,w17,w103],[w4,w1,w303,w159,w103,w27],[w23,w4,w303,w159,w103,w27],[w3,w4,w303,w159,w103,w98],[w19,w3,w4,w303,w159,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 35 [10055298482378492285,12357171128510143613,17781272160537173043,11664231417796844596,29445024755]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w160,w3,w4,w159,w103,w27],[w160,w3,w4,w159,w103],[w304,w4,w1,w159,w103,w27],[w304,w23,w4,w159,w103,w27],[w304,w3,w4,w159,w103,w98],[w304,w19,w3,w4,w159,w103],[w305,w3,w4,w159,w103,w27],[w112,w3,w4,w159,w103],[w112,w3,w4,w159,w27],[w3,w4,w306,w159,w103,w27],[w307,w308,w3,w309,w103],[w198,w3,w133,w309,w310,w27],[w307,w3,w133,w309,w311,w17],[w198,w307,w3,w133,w309,w17],[w198,w307,w3,w133,w309],[w198,w112,w3,w4,w113],[w3,w133,w312,w113,w27],[w3,w133,w17,w113,w114,w27],[w112,w3,w4,w116,w113],[w23,w4,w133,w116,w113,w27],[w313,w3,w116,w113,w27],[w3,w4,w133,w113,w114,w27],[w3,w133,w113,w114,w27],[w3,w4,w133,w116,w113,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 132 [6645657146142146396,12820935110330014940,7884989072156317399,13525916848196926555,1057176894289853387,14898786755300773821,17879217530878622686,14613013985017143169,16916398924855168958,17875313925004795376,13529342747255537949,14682045718408317883,14682494217572040987,18136733573715194139,12907090014447295537,18142785992014547916,14060163802264182577,2157560652468335099,41370499978]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w19,w3,w4,w133,w116,w113],[w112,w3,w4,w116,w113,w27],[w308,w19,w3,w309,w103],[w307,w308,w3,w4,w103],[w308,w3,w4,w314,w103],[w198,w315,w112,w3,w4,w133],[w112,w3,w133,w17,w312],[w3,w4,w17,w316,w103],[w221,w4,w17,w316,w103],[w4,w17,w316,w103],[w317,w19,w4,w17,w103],[w13,w4,w146,w302,w103,w27],[w19,w3,w4,w146,w302,w103],[w318,w4,w146,w302,w103,w27],[w19,w4,w146,w302,w103],[w3,w319,w146,w103,w27],[w3,w4,w146,w162,w103],[w320,w19,w3,w4,w146,w103],[w319,w146,w103,w27],[w4,w146,w162,w103],[w320,w19,w4,w146,w103],[w3,w269,w146,w103,w27],[w3,w4,w270,w146,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 246 [14032004490148434719,14060011518925154805,13685573664411212248,3599255426988543165,13687842101855985565,10132309706918575517,10141470347537345676,14682223710013878668,16243459576489377723,13968824901290812869,13915661457800152773,15056062565787159750,17493603569021959212,15056591205932555472,15928966059726224493,18234913338408242710,1294254867527564275,14756078340642950348,17577973710404252668,3340578951366732892,6691183344038468716,14754326492295748716,17581979058121848252,4525093760272178907,18213576904632536795,2297669019850891185,18095406260699403723,9363244000176033011,18315877845509742399,1066434385380367233,13604472949316574140,5829786459]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)) (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 stop_l_5_13))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 335 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w106,w321,w1,w2,w27,w122],[w106,w13,w322,w2,w27,w122],[w323,w1,w17,w27,w122],[w13,w1,w17,w126,w27],[w106,w324,w4,w2,w27,w122],[w87,w1,w165,w17,w27],[w106,w4,w165,w17,w27],[w87,w1,w2,w325,w27,w122],[w106,w166,w4,w27,w122],[w106,w12,w138,w27,w122],[w106,w168,w4,w27,w122],[w106,w68,w4,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 379 [7388272898910250219,5225033431283682996,12917708327935506222,10051045392759620686,17276685726510080139,18100497953565965361,3325842228692002483,7725563111498014243,16320477681919290237,14969891244031081265,3595245743994980038,18157262518735062979,14449649679513805000,16385089612324028608,14533647123854800482,14743434546716330431,13602772907837946875,7162600541074673599,7346191987707390771,14470663102396379107,16357971783312656598,11212604368806428608,8557620783613176795,13454146205708399374,16387277666085419702,14472554138679785138,14464076248193349318,13167037373519743423,13821188539770648250,14035960586802547134,14261130672667736511,15472354936450630342,7740839604015332408,10190394220388051820,10231311508384250988,18202419457918819423,15519278542039547035,1028707782799602152,14043212366487798248,268534292016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w138,w322,w2,w27,w122],[w87,w1,w225,w17,w27,w122],[w4,w322,w1,w225,w27,w122],[w147,w138,w2,w17,w27,w122],[w3,w138,w224,w2,w17,w27],[w3,w1,w326,w17,w27,w327],[w87,w3,w1,w148,w17,w27],[w87,w3,w1,w201,w17,w27],[w3,w1,w201,w17,w27],[w3,w4,w322,w126,w27],[w3,w4,w322,w328,w27],[w3,w4,w101,w17,w123,w27,w122],[w106,w3,w216,w101,w27,w122],[w106,w3,w4,w101,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 389 [4747007213370749412,12963644722162926526,12746167976985867059,1024214557720186678,16387509388363042588,13220519805671324848,18209967254351605936,12989426750968351729,4322400178773996291,16947263516667561019,2021046961460321972,2165138817663681587,16725887106147791587,3458991790255968145,4915694676486807744,2021043937267528755,10055187267463646003,17370135806573547763,1221545103768081168,14754655443494321203,3729879630816068412,14108667339533841347,14754691518068540220,14108866395967124417,14065271329826589745,13962217544675504353,3729477203408993331,3535269410144197660,13246973168309093148,1578896712829638614,9037454976813884222,12961745200402568161,8985231926703994554,13020401070004025199,3797461584222316279,14122195743397322571,12915412471270257887,12822647323598373693,14323258241903997403,4435397999670821366,4934428]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w106,w3,w4,w126,w27],[w106,w3,w329,w27,w122],[w106,w3,w138,w101,w27,w122],[w106,w330,w4,w101,w27,w122],[w106,w3,w4,w101,w123,w27,w122],[w106,w47,w4,w101,w27,w122],[w106,w23,w4,w101,w27,w122],[w106,w170,w4,w101,w27,w122],[w106,w171,w4,w101,w27,w122],[w106,w3,w101,w27,w98,w122],[w169,w106,w3,w101,w27,w122],[w106,w3,w4,w180,w27,w122],[w106,w3,w4,w173,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 474 [7947499726220496459,9068960153620363219,15472072949190327659,13101918226711656119,12818403747392329469,14174156790974073652,16999714473276387520,16196000794899135899,14117636083726006705,5441404741047041712,13669758347777270635,5592252464010835636,6758880408624683883,12370012531306732763,13242767958279969740,3994942784430406452,12948397824935449815,13483552008400215101,3878962482114179581,18101250153204463695,1030756199177076659,3336425554261642875,14535855633908727084,15335353911851929836,13168445944112139460,15409021834216914870,9029010805776807895,9042415292761480044,3946117324041165932,12740927114500223963,14472551421462304461,17994615923784603862,15140839103504346896,12857737195380651220,15905788879734036157,8610169831491622576,17994622383497903485,15976468884701417232,3402407718728488439,1222603455209727444,1085637809077534991,14714206734891998401,15784656878167191823,8939150150949810303,17370248508933862268,17567514070516288528,2025630485741093834,8897737147247434876,14755794002005286172,14765926713793454577,12959968622530016204,12744547840112513261,14371485408254021850,9016766890432929654,1147041440637615579,6763067150435601137,14761633653598523164]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w106,w3,w4,w173,w27],[w106,w3,w4,w101,w103,w27,w122],[w106,w3,w4,w101,w103,w27],[w331,w106,w3,w4,w101,w27],[w3,w4,w332,w17,w27],[w138,w224,w2,w17,w27],[w87,w1,w175,w17,w27,w122],[w106,w333,w1,w2,w27,w122],[w106,w87,w1,w175,w27,w122],[w87,w1,w17,w126,w27],[w106,w4,w334,w17,w27],[w106,w4,w335,w2,w17,w122],[w106,w336,w4,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 373 [4229379030326738347,12329744908144126748,9028932029023824668,14399371206078594381,15230388689874738481,15543246468192330181,1096025485079991512,12825615932354146753,13983672109877934111,5255955563074766076,17401676742242668236,14636641873067560120,14740031771338144972,12808739738419511745,13816407863062281421,15626589961195076813,17060695072016225992,16374544988107382321,2203352164127153809,9577782355891002892,16446725705962668830,16357129929824811059,13165918108167059395,7812843875083171517,13164968625228246220,14971166647086269398,14106351411309264575,5434470591936840659,12746134028635958091,3948749530438160058,13610738425847819826,13168454652899275574,7812896512465985078,8208570299217865523,4228932703131446030,12890213135768436028,18116641457594830522,16963911818830899982,14658032876860030222,3523940726516575083,12957672729605783219,11400496196564693478,66230770548028]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w106,w337,w4,w27,w122],[w4,w322,w1,w175,w27,w122],[w106,w138,w322,w2,w27,w122],[w106,w4,w322,w175,w27,w122],[w4,w322,w1,w126,w27],[w4,w322,w1,w328,w27],[w106,w216,w1,w101,w27,w122],[w106,w338,w4,w1,w2,w27],[w106,w4,w1,w126,w27],[w106,w138,w1,w175,w27,w122],[w106,w4,w119,w175,w27,w122],[w106,w339,w4,w175,w27,w122],[w106,w4,w1,w118,w27,w122],[w106,w179,w4,w1,w27,w122],[w4,w101,w17,w123,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 406 [2198007767517837107,14043212297791610380,4373245095850548784,14732179775212210958,14730372561668721611,9436003490471822444,5670952133002838504,9442984144092443406,7714169952171669176,4020438270167404319,2264304499059766123,6788815675694397135,7745571696184884587,13106352793213234045,15472071121547525686,14323337797734024887,13164983844525434572,7725580699121274815,7740680387407294947,16450842864532243228,14648100590384368432,3941509952462291427,6716506877375441678,9037454981860242899,7812475879229778795,3416942791263939788,12812387681859655352,14318850579495304894,6715402286568754369,6767761651286174813,7793471307065643869,7839525595391183819,14657929168626168703,15905790116782051551,13812483014803311477,13901693737345398476,1224054189012208838,15634188346822749131,2157484477191605195,3879515186220813272,16505113117346184812,1008401580521744236,16627500296134446053,6722549597021731056,1129029441940147293,15828933452016708274,13668600635442744235,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w106,w4,w180,w17,w27,w122],[w106,w4,w101,w17,w103,w27],[w106,w329,w2,w27,w122],[w106,w329,w27,w122],[w13,w4,w17,w29,w126,w27],[w3,w4,w340,w17,w126,w27],[w13,w181,w4,w17,w126,w27],[w13,w4,w17,w341,w126,w27],[w342,w4,w17,w343,w122],[w23,w4,w2,w17,w182,w122],[w3,w2,w344,w94,w27,w122],[w3,w2,w17,w344,w183,w27,w122],[w3,w2,w17,w182,w183,w27,w122],[w3,w2,w17,w183,w27,w122],[w3,w4,w2,w344,w103,w27,w186],[w3,w2,w182,w344,w183,w27,w122],[w3,w2,w344,w183,w27,w122],[w345,w3,w2,w17,w27,w122],[w184,w4,w2,w17,w185,w122],[w184,w4,w2,w17,w29,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 434 [12329746008387666859,4230537134328572595,14747945948652778315,15838050326751796172,14825203201705233454,17569630335408065980,17130793273291361305,5425480979979120176,4747720947296586632,4327457925600174878,4326978287532294371,13022300042290738360,16999743060410679492,9493808179826307267,1327486233543324210,4477541441295102450,6731810478860776223,16337971395951313122,14683923619859908289,13529062500945610203,2788410674576947127,8960225859400264573,13178232333459479915,3633294788419108790,3225259226669658850,7724203565047886796,13172121537009730018,65500875098863800,16131845288803688974,9021824830079180323,4256248054556975485,3743546181855313371,16243095294811685089,4320756980185686448,15409545347729576767,14109424361891156949,15860801524283071955,6727704509294558139,15127228737986876223,13822871865937018333,13456714664893209017,12953677142313976778,1247875164394217428,11592067471873104759,2480758945890438682,18316083386644828449,1477011425499161058,3808002271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w184,w4,w2,w17,w103,w346],[w184,w3,w2,w17,w103,w194],[w184,w3,w4,w2,w17,w103,w186],[w184,w3,w4,w2,w103,w186],[w198,w184,w3,w4,w2,w103],[w14,w2,w29,w94,w27,w122],[w14,w2,w17,w29,w130,w27,w122],[w14,w2,w17,w185,w130,w27,w122],[w14,w2,w17,w130,w27,w122],[w187,w4,w2,w17,w29,w103,w27],[w14,w4,w2,w29,w103,w27,w186],[w191,w14,w2,w17,w27,w122],[w3,w4,w2,w298,w17,w347,w27],[w3,w188,w2,w17,w103,w27],[w3,w4,w2,w17,w189,w103,w27],[w3,w4,w2,w189,w103,w27],[w187,w3,w4,w2,w17,w27,w186],[w187,w3,w4,w2,w27,w186],[w348,w3,w4,w2,w17,w103,w27],[w131,w4,w165,w17,w27],[w44,w4,w29,w103,w27],[w190,w4,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 438 [15914646681737653613,13096717151500065996,18115268359283920327,3529613533401434399,16356457843974672315,2223913298843982940,18148623199587151853,3416403489151515131,18036654255335395038,13496650286454054729,15857557314396342715,18288790218341112846,17132187684539718820,17559780214921109200,4255331641647184653,13911298264260469084,7873433491559531261,797993703448447853,18099833178857081709,13813380945633041165,17914082557648510452,14755434880174086925,6751729090066059516,17358510202697849755,12763989473795051280,9203420279829636637,12370152314677814004,13022924251233740381,18247739055565279188,13456415661839003919,3232582817195823354,1097818707563789660,17572416635762625991,12953423236929936471,5425461493619953517,14253274650537384949,16115833220629526005,15860759642666549665,5408353347726924988,17675303998329969628,13673401014141368605,9190736323191622587,13527893452113432006,13898008385016552555,16355472257003353544,14465807902839344988,6757574717703221501,3598306728533089372,14857920295456695139,14473664153115550619,13319639646198701628,15811344537764681165,2201431331534920589,16776437537209635297,17405618784871259330,188791]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w4,w165,w17,w185,w27],[w4,w165,w17,w185,w27,w122],[w4,w349,w17,w29,w103,w27],[w138,w15,w17,w103,w27],[w4,w15,w17,w140,w103],[w191,w15,w17,w27,w122],[w4,w165,w17,w350,w27],[w3,w4,w351,w17,w27],[w3,w4,w352,w17,w27],[w44,w3,w4,w103,w27,w186],[w3,w4,w17,w353,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 319 [13384629792297229308,13970618141382393801,8642844457745434846,2205372333393253905,14470375389232351665,8350067847775965458,15099775783857083079,15090766773803076646,16222683916495540758,4331936282076304065,14755424908260196578,3228183580204910028,3225142620151754162,13098754337324977198,2387486587196792010,3241972697280930062,16290124364805594316,2191248746841506325,11182063953493355435,12370064000584231774,16912039006672169932,13821501930802562764,12365546106541162441,8349988905488196063,16840053436906266894,3594068092198838449,3612415439308458782,2164892358915700450,1233435709161910755,7816867656128324028,2259836750055304028,1017179920898514712,17273479276433439522,139067251615669]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w3,w4,w17,w192,w103,w27],[w131,w4,w2,w325,w27,w122],[w4,w2,w325,w185,w27,w122],[w4,w2,w325,w29,w103,w27],[w3,w2,w325,w94,w27,w122],[w3,w4,w2,w298,w325,w27],[w354,w19,w3,w4,w2,w325,w27],[w355,w4,w2,w17,w185,w122],[w355,w4,w2,w17,w29,w103],[w12,w2,w17,w130,w27,w122],[w167,w4,w2,w17,w29,w103,w27],[w12,w4,w2,w29,w103,w27,w186],[w191,w12,w2,w17,w27,w122],[w167,w4,w2,w17,w27,w346],[w3,w356,w2,w17,w103,w27],[w3,w4,w2,w17,w193,w103,w27],[w3,w4,w2,w193,w103,w27],[w3,w167,w2,w17,w27,w194],[w357,w12,w3,w4,w96,w325,w27],[w4,w325,w185,w27,w122],[w4,w325,w29,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 478 [4340585008250036844,13898427772050733087,8223880445603548699,4159550224095509559,2291684361007973195,3175813215463467441,10164087185488065249,2387231957325652242,7985201075565175073,6705280474210771222,5497781411463764763,13913517928157915801,5408282953683577617,15371238094188268305,3183089554189414676,1018356045536477409,17144584533575105403,15126762258882564641,12747609837540064990,12746839644863839433,11212658024694729145,6203933664960639247,15126831750150499361,12370151838793291006,13454692570705472411,4367344335135028404,12393250780745526427,17072139772034329580,7740522465260133596,6641726497737597660,8138691663191240946,18287611501731588306,15869625485339016560,15266573626548930319,2140269536619060676,12810412659535322987,17710043482042422452,14024170597661006971,8141884298924326349,1085047263947701468,15914836922419008695,2295811254844677164,15897104620646574581,839657294990788367,18202420065827965707,5409276136699763473,15626840789006094606,10221919416292851128,14330134850320919985,2384329247705714386,15976763484886199730,3990921478852024]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w3,w4,w224,w17,w325,w27],[w4,w96,w325,w284,w27,w122],[w358,w4,w96,w325,w27,w122],[w358,w4,w17,w218,w27,w122],[w3,w4,w17,w195,w218,w27,w122],[w3,w4,w17,w195,w27,w122],[w359,w3,w4,w17,w218,w27,w122],[w359,w3,w4,w17,w27,w122],[w3,w4,w325,w103,w27,w186],[w198,w3,w4,w325,w103,w27],[w3,w4,w17,w195,w103,w27],[w197,w3,w4,w17,w103,w27],[w3,w4,w17,w360,w103,w27],[w357,w12,w3,w355,w4,w96,w17],[w167,w4,w17,w29,w27,w122],[w355,w138,w17,w27,w122],[w355,w4,w17,w140,w122],[w3,w355,w4,w298,w17],[w4,w17,w361,w29,w27,w122],[w168,w4,w17,w185,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 469 [4470837529258335027,13550164757867371281,3508551549683700156,1204344249063256243,7714959780347612427,1202662360178954715,3174493198806269361,14464912789157228939,1568880740778640066,13608711581025744561,6664144132872297580,3164882359530863724,15833738039445433276,14685593833507065532,10055318523283771003,7808357589148548284,17108289940818214107,17662991902127778667,11664249212381281805,14604534617768447417,16225498703020801467,17145760880296466896,17427542685361762529,6642453817883057209,16091919761815854268,16122002296966785953,14824668813054429601,16988655091621881787,14745312198015045040,14683630097349326278,16991414949663655371,1018301848653843888,14329261880636484796,6821772267076638427,1042786400069074369,15186743606133858955,3354033332074760872,3182987347563023179,11240311548065639323,3183524591980167650,2161983683947966946,17424698223012811746,12784331630336409040,16623034075601133094,16055732254158533842,17396115710277902036,7740305947976220657,64047860964616977,12731871357319557259,1264223464943780022,1894691199933049963,7055371991117908506,137591538215990966]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w167,w4,w17,w29,w103,w27],[w12,w138,w96,w17,w27,w122],[w12,w138,w17,w103,w27],[w12,w4,w17,w140,w103],[w79,w12,w4,w224,w17,w27],[w79,w167,w4,w17,w103,w27],[w79,w12,w4,w103,w27,w186],[w198,w79,w12,w4,w103,w27],[w191,w12,w17,w27,w122],[w4,w17,w361,w284,w27,w122],[w3,w4,w17,w362,w27,w122],[w3,w363,w17,w103,w27],[w3,w4,w17,w153,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 427 [5904466694266121581,17492586606761263842,10031961903630920788,1038980537172668464,3941549940759358252,3185007240186931982,16099855968514089580,3201052243282243233,7925715615502589132,14253645895918537981,3251354901234573266,18022828336700644158,15928982359113519345,15056313961984022239,801067619344961884,12731873948545523185,1228246144374774585,11173727593496877875,16291140605543461043,6639080881520505536,3240935820473805103,15056345389267115100,2721795619027025167,15038046186745741586,15052664747634644424,14776122315010864590,1014929892159440326,6634185276591447311,6634099518371208689,11212815165199163153,18229634076776332523,5452534905839574683,3214440504326134683,12352085820207504380,3201121914079390571,7742500350039190781,13218311957381869751,7812357135971823888,8699766506831703057,16999834650720038027,13599863909848431659,2505094774395735003,4376439171598597534,4340498331214920765,14466648071240379580,3295984988827067352,15824923560748702494,13594798741100719579,14823818912457891803,45863848907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w3,w4,w153,w103,w27],[w167,w221,w4,w17,w103,w27],[w167,w4,w17,w27,w346],[w3,w167,w4,w17,w193,w103,w27],[w3,w4,w17,w193,w103,w27],[w3,w4,w17,w364,w103,w27],[w12,w3,w4,w311,w27,w186],[w3,w365,w4,w17,w103,w27],[w366,w3,w4,w17,w103,w27],[w3,w4,w367,w17,w27],[w368,w3,w4,w17,w27],[w138,w2,w17,w185,w27,w122],[w138,w2,w17,w29,w103,w27],[w131,w4,w225,w17,w27,w122],[w4,w225,w17,w185,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 423 [15978131368028810274,14328424160300555206,3223541583509379544,14758210358365359244,6641734272894640059,7902166071712242732,7835186639524340333,7794673384233352299,10186136494782836076,10186135395254426765,2264231067611061389,7812545496058348997,15785659533838376812,17777149650355822001,5905278824687299665,16923210124259275231,1259619611674787249,17433781861223292027,13599764000854908362,15914855828105059345,14325631289403512017,17433817251690430741,15546100143649583601,13751388342024849342,14822406057247555286,3417199610969156523,15761112091107458777,4513666487323137742,2237760007189749535,7936224484109786911,2175767158327730699,16365555344885227019,12547786031608488113,11217092329996411057,13308287100404401336,15819659538303027386,7906152194330834091,16779148245037125046,1093862052237313746,15808758074160188971,4267363726756569576,17434247138790809403,13671449759631848411,17437691035665560058,10020943550592315889,12759739783898573585,58802136596]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w4,w225,w17,w29,w103,w27],[w4,w2,w17,w140,w185,w122],[w4,w2,w17,w140,w29,w103],[w79,w4,w224,w2,w29,w27],[w79,w4,w254,w29,w27],[w79,w199,w4,w29,w103,w27],[w47,w4,w17,w29,w126,w27],[w23,w4,w200,w17,w185],[w23,w2,w17,w185,w130,w122],[w23,w4,w200,w17,w185,w122],[w369,w23,w4,w17,w185,w122],[w23,w4,w2,w17,w129,w185,w122],[w3,w4,w201,w17,w29,w27],[w3,w4,w201,w29,w27],[w131,w3,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 427 [15785945665336357485,7354627441079488738,5974122239884599259,1562797453518906101,8591525949117781175,16308183534472682299,13143189345094672915,12732972601167982165,816592523686425021,6782625420560538379,13973184972650658483,3076269393061155525,15051360276616130081,17357589781816614328,7795082322878018097,8868681461242002194,12758358098002895227,7787265500547604764,14634122699472957804,13384347812493046219,7892729438824930185,16554308414905764622,11226099875754389856,13174636081872596379,17704031726339278261,8579772627895937821,1237383149384219057,1252248625500506971,13212381590704207286,13072660119910706569,2060715626705656885,13963725350666048233,2058445040972926865,3611636333617748249,2445949513104225052,3585740588226504988,14327871344915628909,1646926657039552961,3797160355271160257,8889468096876388988,13669800818613931131,15219559552501857718,59001656117]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w3,w4,w17,w185,w126,w27],[w3,w4,w17,w29,w116,w27],[w3,w4,w281,w17,w370,w27],[w371,w3,w4,w281,w17,w27],[w372,w112,w3,w4,w17,w27],[w373,w112,w3,w4,w17,w27],[w112,w3,w4,w17,w185,w29],[w112,w3,w4,w17,w185],[w203,w3,w4,w29,w95,w27,w122],[w3,w4,w96,w29,w128,w27],[w203,w357,w3,w4,w2,w29,w27],[w63,w3,w2,w17,w185,w130,w122],[w170,w2,w17,w185,w130,w27,w122],[w3,w2,w185,w130,w48,w27,w122],[w80,w3,w2,w185,w130,w27,w122],[w99,w3,w2,w17,w185,w130,w122],[w3,w200,w17,w185,w130,w27,w122],[w369,w3,w17,w185,w130,w27,w122],[w3,w2,w17,w129,w130,w27,w122],[w170,w2,w17,w130,w27,w122],[w171,w2,w17,w130,w27,w122],[w3,w200,w17,w130,w27,w122],[w369,w3,w17,w130,w27,w122],[w209,w3,w2,w17,w130,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 428 [2387437127999075103,1638666765276883225,1573944125331438894,13991488952476349215,7818809368418063547,17357395359434195743,2168142036420299549,14821682763248950267,1709030007493230011,14402171549374730715,13599950243416754871,13982281746250386106,12835464249115792855,14251016325853520080,12744846898918121166,2283567795647089852,12744836058490646784,13599939436892572860,18360259567482092751,914828635021232930,13596965326876815600,14668489935585135388,18358837143017164747,17055411936948898736,17055396895374887695,14751839561450244907,17010637624472304830,10444159917938751759,4301464430133231902,18208580619000658323,1854108627733961501,1980312779629703647,15604811688052191464,9869027981269320646,10335037189201181108,4331369871390285304,7868059951703441887,3959158711702618991,9716190813373804792,11199668268879102920,1085640803544534939,13294871695833232321,11185868479783624153,14535480534250520847,1221250719423908274,15968423134778571836,3391475567146360219,4354256884069549787,15258493577991538831,12894056171917250800,15260746255204949564,12894867710094778853,15942246581235629165,1047244545244056797]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w209,w3,w2,w130,w27,w122],[w132,w4,w17,w29,w103,w27],[w220,w2,w17,w29,w103,w27],[w4,w2,w159,w29,w103,w27],[w198,w3,w4,w133,w29,w27],[w3,w4,w133,w17,w129,w29,w27],[w3,w4,w133,w17,w129,w27],[w3,w4,w146,w29,w103,w27],[w3,w4,w2,w129,w29,w27,w186],[w3,w4,w2,w129,w27,w186],[w3,w2,w17,w212,w103,w27],[w3,w374,w2,w17,w103,w27],[w375,w4,w213,w2,w17,w27,w122],[w4,w376,w213,w2,w17,w27,w122],[w131,w19,w213,w2,w17,w27,w122],[w131,w4,w213,w2,w17,w103,w27],[w131,w4,w17,w377,w27],[w131,w4,w2,w17,w378,w122],[w131,w4,w17,w126,w27],[w4,w17,w185,w126,w27],[w4,w17,w29,w116,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 419 [4361802338401638555,12955083547355077948,15262339063269807065,16297438615928492995,2259714050095010288,17662929676146203125,7812739769240938065,17144407962401344909,7894120942712675372,10222005041975057261,6618996622357322637,2259700075582263342,1437177231875998200,2239168264166621983,1230592379242937283,11236768905455319995,13970090249489729745,13095284379012879815,7879992121721467141,13313167975469747900,6610330005563755471,8916049172729899790,13524516439519615932,12391311461765090229,15851296375677641068,1707281850356059387,17704031767594344027,17895997993735928794,6619408053728959706,14246488555207328223,15264315169031906749,4448673026291781059,15861112486011722813,10199841975391018204,4340428030686911451,15979848843811211023,13319629809462920371,4362791757050318784,2441811344669653951,11226965827032117187,9059234436503942627,12320893109109922487,5425707920011295915,3615885496605682859,15807130964947922525,15212932981214600140,3319695765535666677,12762879728531936031,3376325458531143188,16227023745258627020,1291888649772806642,121678]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w4,w379,w17,w29,w27],[w19,w4,w213,w2,w17,w185,w122],[w19,w4,w213,w2,w17,w29,w103],[w4,w213,w2,w17,w130,w27,w122],[w4,w17,w185,w377,w27],[w4,w17,w29,w380,w27],[w4,w17,w29,w380,w103,w27],[w4,w2,w17,w29,w378,w103],[w4,w2,w17,w29,w360,w103,w27],[w4,w17,w29,w360,w103,w27],[w203,w4,w381,w17,w29,w27,w122],[w382,w63,w4,w17,w185,w122],[w4,w383,w2,w17,w130,w27,w122],[w375,w4,w383,w2,w17,w27,w122],[w19,w4,w383,w2,w17,w185,w122],[w4,w17,w185,w384,w27,w122],[w4,w17,w185,w384,w27],[w4,w17,w185,w385,w27,w122],[w386,w2,w17,w185,w27,w122],[w4,w387,w17,w185,w27,w122],[w215,w4,w2,w17,w29,w103,w27],[w4,w133,w2,w17,w129,w29,w27],[w4,w133,w17,w29,w214,w103,w27],[w215,w4,w133,w17,w29,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 387 [828154222592826163,2164839593145178910,7907184982591505377,13817572845058375352,13819787804688763321,15976485743050305049,15787601457311496408,14757654816391803361,15785518213629134546,10182103148099646945,15188058544803728817,12865972773623786774,15623423742730680541,1306445682585575704,18280410925626363425,3232215481864840785,2242142935583964781,12882781066902605077,12758892034434752045,12803999555622022170,9343749983048502810,12358667619999165675,3177775202714175643,13955296439406473518,1102846247648170466,6713789923187240475,16252134338410389036,12804002990689215175,12682667381683831501,11624349669860230324,3232225598908842254,8048199589957262095,615219534882257596,12360282021254900619,9563538636017417656,17994903828630824667,12761144291378536433,1241651731572109592,15785716868604911947,18166943313672870671,15123000628690343345,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w112,w4,w133,w17,w29,w103],[w4,w133,w17,w129,w29,w27],[w222,w17,w29,w103,w27],[w4,w146,w29,w103,w27],[w4,w17,w302,w103,w27],[w4,w17,w129,w29,w388,w103,w27],[w134,w4,w17,w129,w29,w103,w27],[w134,w4,w17,w29,w103,w27],[w374,w2,w17,w29,w103,w27],[w389,w138,w17,w27,w122],[w390,w3,w138,w27,w122],[w3,w138,w254,w17,w27],[w3,w4,w138,w17,w126,w27],[w391,w138,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 377 [10446397570190211343,2716334203335545074,17370983181543214881,16105426556317162416,12957383185613582801,16123413438656091573,17706762908949077432,13479092657692807600,7885024963275395301,1644624672956689468,16243688278402667201,2187566545636300500,1289643444647359201,13318209377579129678,7867250693597479885,1791791489142086417,2142322684520435226,2390763161393635213,2158862355777072562,16509952679732387693,15978128086755623457,14906583586218244312,4470061076864417202,2201023866540334731,2171278948454577122,10024489209226279603,3797461600481883019,12746328836346694456,12747633121411314408,15262330529354004622,3522636304594242691,3076207701079470306,2173462782493467406,4231891745244311219,16333213014570057020,2865166924447378225,7721054784394044174,15196144727451903666,5420015481666100533,13604179124150584499,2171263669609289655,2443236066165948902,1983342]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w392,w3,w138,w27,w122],[w3,w138,w229,w17,w27],[w354,w3,w226,w138,w2,w17,w27],[w354,w135,w3,w138,w2,w17,w27],[w135,w3,w138,w2,w17,w103],[w217,w138,w17,w27,w122],[w3,w138,w17,w248,w27,w122],[w3,w138,w17,w126,w27],[w3,w138,w17,w48,w103,w27],[w393,w138,w17,w27,w122],[w3,w138,w281,w17,w27],[w138,w2,w17,w284,w27,w122],[w357,w3,w138,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 434 [3798989372019379851,12919477900707935051,11173020767732281576,1048101825067814539,16293526735576558491,12745920380431904432,3004149651045289513,17200125397361138446,3594932241860111153,4951295142526628779,17094688077878558991,3372220013286399548,15465232300772281453,4324291332256131574,14764486640807375816,16942132423862899167,4477115388948373643,3594469104484138947,9849902539416580939,13166476591897293707,13297081007585409209,13288868419503622328,10055280128185777844,15784709589949209548,16306142419549073634,12745867603934765616,1030072099561737766,15908364001142496691,13231535346290990629,13669031971960398317,2895483526378795565,14821958562145426312,10055168564234254837,2585082177535249387,2205419916687819582,16297451912484827618,14898719238363292214,18066959697383966165,12370040032421921729,11185450172355059747,1135060181688666548,4288469436807788683,10430557192399669307,13971085821120397321,4843636743146331205,56]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w3,w138,w2,w298,w17,w27],[w104,w138,w2,w17,w103,w27],[w199,w3,w138,w17,w103,w27],[w3,w138,w2,w103,w27,w186],[w3,w138,w2,w27,w186],[w198,w3,w138,w2,w103,w27],[w147,w4,w225,w17,w27,w122],[w3,w4,w224,w225,w17,w27],[w4,w225,w17,w284,w27,w122],[w3,w225,w17,w94,w27,w122],[w357,w3,w4,w225,w17,w27],[w3,w4,w225,w298,w17,w27],[w137,w3,w4,w17,w103,w27],[w217,w4,w17,w140,w27,w122],[w3,w4,w17,w218,w140,w27,w122],[w3,w4,w17,w140,w248,w122],[w3,w4,w17,w140,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 471 [12891567180824357768,4349103403589730308,14424117407459597116,3183713874126683573,17108451210127170604,2766835038147468322,15259817094477431388,15838348440045470659,1093462991478727260,14036635655307009835,2721806729778802924,14251277935902320066,13502906339602228213,15122915981069270971,12809862170390896121,13751124438144431562,12820262177994214845,16912112499107071190,14605706569884162801,16738618557972789377,9360103685463999217,17709784112451795896,3711186392703589395,3703666689656795319,13172097695507854188,1432353372944535728,15857568723743161793,796711287551757835,4268124691283801867,1228177637862630929,1613145237930164447,1233435517302926785,1490997917541010396,13550791102511033102,13532124819788801970,3102750147208981453,13599835069783079874,30271389015340319,12763797876684927153,2449977400403540404,10055157741827694369,6380343594680552348,10022962960799202094,383061423195273393,2071474502415010240,2381877679192435489,2381883800669368606,8024706852003189006,940614665903373079,19567633703612]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w3,w4,w17,w140,w48,w103],[w219,w4,w1,w17,w140,w27,w122],[w219,w3,w4,w17,w140,w103],[w235,w3,w4,w2,w17,w140,w103],[w104,w4,w2,w17,w140,w103],[w199,w3,w4,w17,w140,w103],[w3,w4,w2,w140,w103,w186],[w198,w3,w4,w2,w140,w103],[w79,w394,w4,w254,w17,w27],[w79,w217,w4,w17,w103,w27],[w79,w3,w4,w17,w116,w27],[w79,w3,w216,w4,w126,w27],[w3,w2,w17,w223,w103,w27],[w3,w4,w2,w231,w27,w186],[w79,w220,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 464 [1234639761374872194,3352185715114504482,6564736557569628962,12902822513393867967,17443090197267750399,3976804375273937,1302298896514281986,17432641214163853602,2220523028306787761,17710665117107114529,16322669878162985245,7300587564826699201,6588042574155672862,2388703192032289294,2170100791465089439,2315592010005275103,2387225703824173407,16554331503079043675,801063377429309968,14902945206788015541,14449168171837383669,12890904971134816533,9633451953300937659,13093461316043391256,4565275726174690949,13990917894161666321,13380395575437537827,12880604655926229690,3227991483514997177,14904837865953104098,13173551238576718374,13231519475419914781,15806715628120686013,6686703994904711612,6634324646670654572,15788972814854447390,3714658198432823697,3943348672150981595,3736617944334719758,14110863725659672801,14829736471429444573,14343784922528072900,15884466046622874461,6619408057990145016,16554038006433826367,13899727917912800705,15403966449272808898,14132822524342292734,1906341986029269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w142,w3,w4,w17,w103,w27],[w79,w221,w4,w17,w103,w27],[w79,w3,w222,w17,w103,w27],[w79,w3,w4,w146,w103,w27],[w79,w395,w4,w2,w103,w27],[w87,w138,w225,w17,w27,w122],[w138,w396,w17,w27,w122],[w79,w138,w254,w17,w27],[w397,w138,w2,w17,w27,w122],[w79,w138,w224,w2,w17,w27],[w79,w4,w138,w229,w17,w27],[w138,w233,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 449 [4340691982261662226,16275774454165541212,2720838422245154602,16275751517600813345,13813141269924351531,2861951989231395119,1286649424986611474,1234573191514165730,18157207736469445883,16695155851438834012,1352701417910900160,3183501665081934172,16126506237026485969,1790110207146048721,1043446560747911950,7808234998730715611,3319686948215003345,6636155571437101535,6366832637755374523,12899632428893935032,3607171992941244648,3797066280095387235,17357800796462313999,4471425785426324256,16328693918935464627,10025286242716084401,1093858710657425950,12749939292648980002,3179275408938019618,11181482589120279326,15404241602716809907,12818436046013575414,4272579107896210179,11182655993633326139,14087510570437987140,3328688733238332464,12941408559121953755,1027814951702289225,2797364440162689592,4157635262027021603,12759472570142679707,15838049536299160265,18288094221516459227,14259200312719769036,14823633200505179692,61970833372]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w226,w138,w225,w17,w27,w122],[w135,w138,w225,w17,w27,w122],[w398,w138,w17,w27,w122],[w138,w225,w96,w17,w27,w122],[w138,w225,w17,w103,w27],[w138,w230,w17,w140,w27,w122],[w226,w138,w2,w17,w140,w122],[w219,w138,w17,w140,w27,w122],[w138,w2,w17,w140,w103],[w79,w138,w228,w17,w27,w122],[w79,w138,w229,w17,w27],[w79,w138,w230,w17,w103,w27],[w79,w135,w226,w138,w2,w17,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 430 [3459838636618481149,14296045965444074315,8069884344442732213,16111612338732905165,1062814130372670737,3797857235820787888,16999782813142154607,18239859817367794191,427946559704898459,1090152455398093327,16768224025309132978,18239844481193086464,17501584822208958461,4823621141231952416,13308190273389480755,13668682919549553460,3696115772746829370,12830489410146251279,2160076214484663741,1152113362789686434,2158881027206815218,13771967374258659871,3459018346353991933,13020162377198253035,17493081229092780212,12908156499041922845,14925705291466976058,5425430365815210528,9422310823779427256,9194093287209434398,10082522854957496825,17713780151170403147,16285032381158784441,1018041244290330577,6646378452742946232,17862080012729120047,13320398481239761609,4434791333729065869,13454699665010953021,2158007867080431800,13380206654306159407,2158845763742119097,2480687817158306959,12331613278328065571,12906806079712907490,13453267127770036922,17786340938442824762,1147611699541095344,4412721611981090082,13751414710204312610,10312668990580571869,6739674289863941357,245103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w79,w135,w138,w2,w17,w103],[w399,w138,w17,w27,w122],[w79,w138,w400,w17,w27,w122],[w138,w2,w17,w401,w27,w122],[w79,w138,w2,w17,w227,w27,w122],[w138,w2,w17,w231,w103,w27],[w79,w199,w138,w17,w103,w27],[w138,w254,w17,w27],[w4,w138,w17,w126,w27],[w392,w138,w27,w122],[w138,w229,w17,w27],[w232,w138,w2,w17,w27,w122],[w41,w226,w138,w17,w27,w122],[w226,w138,w200,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 408 [7633861706215191528,17771042973809507935,17108480776434261842,17667489866766019949,12618521419030937426,1048014001581820811,15136381446161048544,3076991201159741407,12914269341572271918,12954814097351293624,13384358045903533784,14900640678449297113,10031961951454899262,12987047670220260032,9279210495346967619,15278665918853280584,5977736153602967598,16342538638665052639,1070605161821251009,6639078936095630566,6639927290866299596,6637456130703150114,2720435518957059884,16999719353957691182,13453130507604636450,12338371071575931962,1023954165242409186,14712799554438226781,13604725638445604445,12919477900707934701,16412194314134965044,17200350797249822385,3594932241860111153,1048032509566825387,4412468000703381596,4349418673894411836,271295427004723679,17361021159328461779,3410061315302514098,6638970530563639435,1045133481145581800,4400284965444533484,4380942766905668352,16999747628238238175,1220725976156326943,4373826219268687151,15564]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w41,w135,w138,w17,w27,w122],[w135,w138,w2,w17,w103],[w138,w17,w248,w27,w122],[w138,w17,w126,w27],[w138,w17,w48,w103,w27],[w138,w17,w402,w27,w122],[w41,w138,w17,w103,w27],[w138,w281,w17,w27,w122],[w232,w138,w2,w17,w103,w27],[w138,w133,w17,w103,w27],[w199,w138,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 393 [1075055459930672816,9804601435756025711,2727032123298645460,1084951724563531202,1025745954488252545,4340489017777601773,9816787843886638022,14920087481846013500,9597032184847256706,15910854493324457263,6763102462169484981,9476567817215553667,12682945635756478091,12919502663610958573,3881194530889643485,207125223935517259,15797743327065009584,14044736901822102747,16092203409790733868,2175487378132414466,2171271643248255819,16288958973463802595,3399698947344949892,3444229578693299755,5660383178635773381,16959730457905578210,17464374817615166131,2543314756063846928,3076991203995029024,13996444501596384803,15842399212949784005,14902661605502608328,4412784760371146981,13989240121727073628,6686932838238850595,14250848702372578015,12836331841988460236,2318786593823665709,6679677378303307612,14249638543831780383,14757385333147684044,15806561766252268741,14755412976808938700,14420439101464167884,237104325]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w99,w138,w2,w17,w103],[w135,w4,w233,w17,w140,w27,w122],[w4,w233,w17,w140,w103],[w79,w19,w4,w233,w17,w103],[w398,w4,w17,w140,w122],[w4,w225,w17,w140,w103],[w397,w4,w225,w17,w27,w122],[w79,w4,w224,w225,w17,w27],[w4,w225,w17,w401,w27,w122],[w79,w137,w4,w17,w103,w27],[w219,w4,w138,w17,w140,w27,w122],[w219,w234,w17,w140,w27,w122],[w79,w219,w135,w4,w17,w27,w122],[w79,w219,w4,w17,w140,w103],[w79,w199,w4,w17,w140,w103],[w4,w17,w218,w140,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 416 [9404339814884195821,2580811498664816109,4462290273501960206,10292992542624640290,1085082947640930396,1307172950274602450,18436839514574819554,12825444557039353901,7413257182476575324,11514803102836313118,1630041447945268422,16073748487944105230,4506729245778771233,13452601877146274635,1288628726725218074,12758172244323774891,1152113362789670333,2475890119158800626,15082605673262342875,3797632739573881631,3703666689651378958,1216170583957637899,11474522110919622065,1206314548348699450,13670049685447785905,5412817750705680656,13668894434589887243,2384199777051194298,2242218681692987740,17501641217890382050,8083383837427687249,5905030946450247260,630161719505191647,206986636634094896,627329377683824409,12371950967963066926,1090627771173765150,3314607200901658066,11502243966280995520,2387236568825983532,18433763300078441197,3243399949560430637,12822348264534843666,6851578512581667167,5629813659025812985,2242544314361444703,13312004649682854144,80786478793080248]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w4,w17,w140,w248,w122],[w4,w17,w140,w126,w27],[w4,w17,w140,w48,w103],[w41,w4,w17,w140,w103],[w235,w4,w236,w17,w140,w27,w122],[w235,w4,w236,w17,w27,w122],[w63,w4,w236,w17,w140,w122],[w4,w236,w17,w140,w103],[w4,w237,w17,w140,w27,w122],[w4,w238,w17,w140,w27,w122],[w219,w135,w4,w17,w140,w27,w122],[w219,w403,w4,w17,w140,w27,w122],[w219,w4,w17,w231,w140,w27,w122],[w219,w4,w17,w140,w103,w122],[w219,w4,w17,w140,w103],[w235,w4,w61,w17,w140,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 379 [2184339303092355557,14941555010814315281,18095284297045863956,3017824003291831601,17427541746406604306,16293563753395577164,13092494013421919824,9377305094794580517,9359908162748175074,135686700027707013,17712564610746429323,11649434241772006385,14635204614840498618,1264257081820650255,1926046525024217856,17447415207868621131,2373714702607901216,17708733319179538429,2390898695341215520,17392041930279542574,1781370064199860561,8003686806698507969,1062480152135647511,10024483678320656620,14033530483156840843,77319794259776990,13898722057195225120,1147301566320943406,17361333694897397234,3374905720065264508,2369211360406072352,7850357033957195790,2220889084915469516,1305993515460796974,1018060966683859441,14398005590598218209,9087942027795889884,12324295002047053293,1217406030613688549,22996653489]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w235,w4,w2,w17,w140,w103],[w4,w133,w17,w140,w103],[w199,w4,w17,w140,w103],[w79,w4,w17,w116,w27],[w79,w4,w379,w17,w27],[w79,w142,w4,w17,w103,w27],[w142,w4,w17,w103,w27],[w79,w222,w17,w103,w27],[w79,w4,w146,w103,w27],[w3,w4,w404,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 321 [1035777465914339816,14939863305552619099,13068133290225638933,6582873846434637237,2288390238343315953,16310667989236184508,1563130674824687093,10804383163098404273,3048401566623996111,10807265944798405282,16221503842082824140,3313735552966440373,16221643828407229184,17518822359762410931,2141146277505752193,2390884426338480354,795762953673378622,2387436340662635483,9363594893095677426,1307664967770247903,12101952633005085217,3310513105233055324,16225903289984361153,17378819350132964668,1018123656007893985,1569538907014554026,14249638114625773358,17879075412546201586,17573360601776853549,17493601502067023917,17789573798998137985,15794174456780140976,4472608461411782942,1289632450672980443,3612268904436653870,2164857724299425506,8456610517135843]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w3,w405,w200,w17,w27],[w23,w90,w4,w200,w17],[w391,w244,w2,w17,w27],[w209,w88,w244,w2,w27,w122],[w88,w3,w4,w201,w27],[w3,w4,w406,w17,w27],[w3,w4,w281,w407,w17,w27],[w408,w112,w3,w4,w17,w27],[w209,w3,w243,w244,w2,w27,w122],[w209,w3,w243,w2,w27,w122],[w209,w3,w244,w409,w27,w122],[w3,w244,w410,w2,w17,w27],[w191,w23,w47,w2,w17,w122],[w411,w23,w4,w17,w122],[w23,w47,w4,w17,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 337 [12912912078014820835,16846727186074897980,17056839747322330640,14258711755916882197,4504697069442283957,16757369644613796322,7371701595484882130,5561538786217593272,10869886871863789645,2241704033009808286,13754589291296461250,2443120264628649911,3076659472135781182,8949515625001847677,2355578391703009219,14770413407438772897,15054603139847093005,2170384341089197760,16969814284436462984,9571513193550107864,17359191321332282584,5570385370883312929,15335055781101653341,14725945000433340901,14755429618077719389,11033407551238817932,13900462566752374456,18229461402268579012,17035828751641738632,8897858919719463966,9037593184084958859,13168439420075291131,18121759202056004127,16315271975693440689,6700068696468406201,482]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w245,w3,w4,w17,w126,w27],[w47,w4,w17,w126,w273,w27],[w181,w47,w4,w17,w126,w27],[w412,w244,w2,w17,w27],[w209,w413,w244,w2,w27,w122],[w209,w47,w243,w244,w2,w27,w122],[w209,w47,w243,w2,w27,w122],[w47,w244,w2,w17,w123,w122],[w209,w47,w244,w409,w27,w122],[w209,w47,w244,w2,w123,w122],[w47,w244,w410,w2,w17,w27],[w47,w4,w17,w414,w126,w27],[w47,w4,w17,w126,w415,w27],[w245,w47,w4,w17,w126,w27],[w191,w3,w416,w17,w27,w122],[w417,w191,w3,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 396 [11708440240957828034,14009690718943841834,7835175299207381542,15162260686495228175,7808219370445258679,14321361514495966044,13178371898418015740,2480112372031141814,15404217013149688333,16302612725499221444,15197553223139139201,7388239913563262596,5561538786217592024,3444161370841385037,15337076007180099464,9634807238724212868,12109604181859207245,13971523839178437096,9593475979208348868,5557999223000408799,15055450901224673823,15335020274229494996,14752372758371687620,16491281081234836750,15336118076367318512,5592079086235472851,17641197518303343071,13302375588351724833,2243329572789388725,14040852689649344291,2383016423468282150,15789918321739542814,13172948380967879394,8897807109276444111,4481000045519461483,14011311962323647339,16094777015804477990,13744634041691265058,11217336574275100916,7781494467348733515,15829024226444798973,12388254676121504683,12343041798839205035,7740559578295610365,7718689674387868669,18260967754358848843,71491671351315307]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w191,w170,w2,w17,w27,w122],[w191,w171,w2,w17,w27,w122],[w191,w3,w200,w17,w27,w122],[w191,w3,w200,w17,w27],[w369,w191,w3,w17,w27,w122],[w23,w247,w4,w17,w248,w122],[w23,w3,w4,w17,w116,w248],[w191,w418,w2,w17,w27,w122],[w191,w418,w17,w27,w122],[w4,w250,w17,w350,w27],[w419,w191,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 400 [4367255777489634248,12393340877838064444,15327086368109952270,7771976676233772431,4389950725350616171,17005026404263029564,15968634043441277800,12392968959442066397,11207687835991207083,2025509789388975240,16411895250278400271,15262086588095585970,14974127632420881357,14825509926746307006,12956507461673796334,13671444887919441085,14898967285203067850,16051900884321423043,14605677940155929536,12353070574329446897,12344063237647281132,16981927040975154156,16913760753003719594,14108296361593070770,16914919677181944782,16413022318703064769,13814712364844698289,13310026688377696543,10050780206456617151,6663921153732283227,3310462109277993423,16221679280902101922,14324862857755373041,13236636956879550389,13817863587161356213,14535538545031614425,16051364219667597758,14899823770470371295,16843408428469501902,13382938624458289088,13384630755673817028,15188044388053401545,1855423397162829519,2099486304445049630,2945651522137926494,5452640799913929643,7804364097187433387,16912680926016512735,4458274029881031]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w191,w420,w2,w17,w27,w122],[w23,w405,w200,w17,w27],[w191,w23,w416,w17,w27,w122],[w417,w191,w23,w17,w27,w122],[w191,w104,w2,w17,w27,w122],[w191,w421,w2,w17,w27,w122],[w191,w23,w200,w17,w27,w122],[w191,w23,w200,w17,w27],[w369,w191,w23,w17,w27,w122],[w422,w191,w17,w350,w27,w122],[w191,w416,w17,w27,w122],[w417,w191,w17,w27,w122],[w191,w200,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 409 [11226379425790397640,18301935083138103310,16129280043470814524,3320820609094307535,18260694603372736971,13817623561572674557,13168484331071125942,15474322964097709236,14902375840054097599,14607911100098197174,14535860132572551871,16129274754569854943,13165346307654989503,15471764498940346326,16841311872963493855,14607911099727200192,11190120830619794111,13963048629816183224,13823918382262961858,13826008772710418873,15585633977813160170,16129280024275572879,14978926965896113871,14327861063998230211,14900650641735468748,17206770620638543567,17204810294301214401,17204567242822825648,14321946825499525574,287927033599410673,13603896501726814875,17059889061222663882,14323350949123387072,14322808864238122700,13022926566777603011,11235526566118865332,17053913098016758637,4371708445534710955,16981855848620682411,2377865221564681131,16911596778888568539,2377256172163612082,1057197661479492605,3363006047575755755,3341105763209595867,18292456194605538891,12338804060113922876,5452534975357140139,12326617088530574555,12383558309207857934,136176848285154364]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w369,w191,w17,w27,w122],[w4,w423,w17,w350,w27,w122],[w23,w4,w17,w116,w248,w122],[w23,w4,w17,w116,w248],[w424,w23,w4,w17,w248],[w23,w4,w2,w17,w425],[w23,w4,w200,w17,w425],[w426,w4,w427,w17,w27],[w428,w3,w4,w254,w17,w27],[w3,w4,w254,w17,w253,w27],[w3,w4,w254,w256,w17,w27],[w429,w3,w4,w252,w17,w27],[w429,w3,w4,w254,w96,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 383 [13469046829554068395,14189352289972826346,13106532554361191100,13452553232023012842,13452558686396006078,16261119152534240958,15476568578772244656,13170132481921759415,8867958557920178671,13237686464016658913,3312062859600335855,16696514774869900210,13092781816180252594,6591895541971543479,17271840805706726267,12961758927178295217,7736640731005783574,2039589738540759505,17036251439272735713,14898343437482617740,7982286108302776014,11320013234743614604,1125126923620281452,1279524500819853588,11186423367133326366,12581683149020490530,12343695110366469021,16333202292409604898,12732275049955916464,12955089980613964010,13454989552170166969,12843173376311018442,14607093210211364394,12955376954360148211,12619715866711341744,16302093298018613936,15195828470386926529,12953424221709218041,14543189412641487319,3310744662438883811,18103411654023486771,13237136196300291388,15837393780719471063,2427195986403509702,11183332841535614731,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w3,w430,w254,w17,w27],[w3,w4,w254,w17,w431,w27],[w3,w4,w254,w431,w27],[w3,w432,w4,w254,w27],[w4,w254,w433,w17,w27],[w434,w4,w254,w17,w27],[w3,w279,w254,w17,w27],[w435,w4,w254,w17,w27],[w436,w4,w254,w17,w27],[w437,w3,w261,w17,w27],[w437,w3,w4,w264,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 291 [17199786404925257698,14106360091838237637,13533573830489129931,3076710247074818745,12870069113679728027,2356154100086532910,11361347845616418059,13564450288499924395,11212744450809568155,11222015464678792093,13667206318910057387,12366213590070181308,13383503899404250013,2167889201018575817,14536425403474192099,12834708349301864891,823634411295292944,801132624845346274,16333287157558141214,2227943429436778933,4376439173745916595,12819975604698526524,801134825366467296,2164892292386775838,12817831550048412450,4472602959578608096,16369192881520582155,1022813204868481239,950490294743047452,3102472980152454460,15475723857405466083,15758325869278279364,2736]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w3,w147,w4,w148,w17,w27],[w3,w147,w4,w201,w17,w27],[w147,w4,w148,w17,w27],[w147,w438,w4,w17,w27],[w147,w4,w200,w201,w17,w27],[w147,w4,w201,w17,w27],[w87,w147,w200,w261,w17,w27],[w147,w4,w17,w126,w27],[w147,w200,w261,w17,w27],[w147,w4,w200,w264,w27],[w439,w147,w4,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 357 [15064397074784183193,15836841258915012247,8897731643403124951,3585878029044233937,10502692419239273244,16365009988908144924,7895313435562152434,13923223026987307241,1116157331640619409,8299557092459452369,16794197415440584931,16797918552805424656,11293216848649338385,2026217287019913486,1266018034283372995,16365023557050113075,1223039622699366801,1218729001185317353,2059039967264125726,3738285206752313615,1361099956333457859,14059837681518579609,3732133354711139121,14716849766949139260,3585764483833556028,4482151193064492060,4474280839885693417,6830621523667988969,17055662985227058355,4380931254387657520,4376569871572614348,3732300139517275851,3585828736394780619,2074771617154666289,12818122622875823121,2167607782547526124]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w81,w4,w148,w17,w27],[w81,w138,w224,w2,w17,w27],[w81,w4,w201,w17,w27],[w81,w4,w17,w126,w27],[w3,w438,w4,w148,w17,w27],[w87,w258,w3,w4,w148,w17,w27],[w87,w3,w148,w17,w260,w27],[w3,w440,w224,w2,w17,w27],[w3,w297,w224,w2,w17,w27],[w3,w279,w224,w2,w17,w27],[w3,w438,w279,w224,w17,w27],[w3,w279,w224,w17,w27],[w441,w4,w224,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 390 [1362533404395536011,10655831805264826851,11185167838082778142,13036576845181372852,4866216778728997070,17446679085593802766,16217065169490087696,4472612220851265075,11396708659381543401,4472612220649545361,1277910347483413899,8970100856749014140,1713559807203245209,3653311810031942523,3312712096061504457,152994101723707827,15217961779404438588,940464368283495926,4337877057917467699,4338898025309225439,14734788631009741933,12817459823721374668,12902612494090029497,893414773440433854,908490437164928061,931096343476911372,11168994408316812606,3529215288605383475,879093816153092876,4404011103242816555,54250301464261587,14682547794016472252,11605701738091000032,14054624620749367564,3594085733554176203,11583796675234438668,3598010016641295116,878730533939645452,845721923219239107,2164839686864101694,8456610517135843]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w3,w442,w224,w17,w27],[w3,w4,w443,w17,w126,w27],[w87,w3,w201,w261,w17,w27],[w87,w3,w201,w17,w444,w27],[w3,w201,w261,w17,w27],[w439,w3,w4,w201,w27],[w3,w4,w201,w445,w17,w27],[w446,w3,w4,w201,w17,w27],[w447,w4,w200,w17,w27],[w3,w448,w4,w17,w103,w27],[w4,w17,w284,w126,w27],[w358,w4,w17,w126,w27],[w449,w3,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 379 [16374547150943601635,13910526382140678321,11223670811474833888,13594046325401172937,12284727125587146698,2166769183817308540,15213708438931446835,13633260235630297915,14754756772242405843,4381091015089393212,1022811634672612291,14106149321284051740,14108876093981314241,15258428371480333507,2447375566565552576,3112897923044384157,15258427732274503891,4166740107787579600,10572642923116861724,2166760083510014750,1088776194178092339,2021286178465104321,14068174041519102989,15640328590727368915,4337213629842559424,2061471916240257852,13894098328788516625,17996326709205529025,3738302777784394651,14670790460848356531,14392316601128849641,14684221617559750587,14824657839729658818,11014615939728069099,9037421059189236510,16326360304250355051,16221563309264070937,12085342769329765667,13372096020623235002,1209355279309]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w247,w3,w4,w17,w116,w27],[w265,w3,w4,w17,w116,w27],[w115,w3,w4,w17,w116,w248,w27],[w3,w4,w17,w116,w248,w266,w27],[w152,w3,w4,w17,w116,w248,w27],[w268,w3,w4,w17,w116,w248,w27],[w246,w3,w4,w17,w116,w248],[w115,w3,w4,w17,w116,w27],[w3,w4,w17,w116,w266,w27],[w152,w3,w4,w17,w116,w27],[w268,w3,w4,w17,w116,w27],[w3,w4,w17,w116,w113,w27],[w450,w3,w4,w17,w116,w27],[w246,w3,w4,w17,w116],[w271,w4,w17,w273,w27],[w271,w3,w272,w4,w17,w126,w27],[w271,w3,w4,w17,w126,w27,w98],[w169,w271,w3,w4,w17,w126,w27],[w19,w271,w3,w4,w17,w126,w27],[w271,w3,w4,w17,w116,w27],[w451,w3,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 490 [13095273514141449083,14249705604258319301,18121250113375942581,13529342278774979420,13916052169500116405,7816961403767209206,16099438678550699884,13094134212993601074,17849374697808836535,7836876861117080109,17784960253576608716,1295906236057519149,1295905494855809915,3385418822505471596,6563916960839203707,12825051952444128379,4818689337669196749,16121862318620276161,4818795482367902274,7808235068225498612,16989198761802357852,3311781485076727232,12815868761466920804,14823518689864771021,15842290979891559371,16131040333868156353,6682317768403306818,12983308465901190236,14967092991218172639,18157313841873943755,1278104082476547009,7783678105341595324,6682317912794754140,13604007978655211372,14636049059713674428,15974515735944453323,1377851689565928411,8868110063630400526,14686156796679930235,13617754686314851836,1569157380394696929,1377850641650273457,13668668620572201404,15974826271507021247,1106878823750597392,14251020626190606257,14965760607972605883,12889982998254050075,7745484572471340582,16289800017495282399,7745465119482767025,12850227630980212418,13281923902278167591,2861688862258048502,2729096630116397675,13671743551091832498,14682223909520787151,14683907084857173947,14320259195339129062,5971655655562791883,3154410702225914826,6736297061062901117,9033494536991308667,963043940017859435,56156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w3,w272,w4,w17,w126,w273,w27],[w169,w3,w4,w17,w126,w273,w27],[w3,w4,w17,w116,w273,w27],[w3,w4,w17,w126,w274,w27],[w3,w4,w452,w17,w126,w27],[w3,w4,w17,w126,w249,w27],[w453,w3,w272,w4,w17,w126,w27],[w169,w453,w3,w4,w17,w126,w27],[w453,w3,w4,w17,w116,w27],[w3,w4,w242,w17,w126,w27],[w3,w242,w17,w126,w27],[w3,w4,w156,w126,w27],[w3,w124,w4,w17,w126,w27],[w181,w3,w272,w4,w17,w126,w27],[w181,w3,w4,w17,w126,w27,w98],[w169,w181,w3,w4,w17,w126,w27],[w19,w181,w3,w4,w17,w126,w27],[w181,w3,w4,w17,w116,w27],[w454,w3,w4,w278,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 495 [6664339521559982717,17710326196752929405,13991490916890471660,17712584490574266603,13100322445550751504,14320804389764255965,14009408898255087285,13247291878463929637,1085637817282315958,2861412708041668273,15978121463967101563,1020001350154266583,15410669379479347931,13102301269232832725,8920641763022771380,2174590375703633275,8965574114106598107,10716615415835753565,13166200734474820427,15842270467399202775,5971529475956719842,14397099540751263675,15842291013982862283,7844417019506445745,6682353926103882588,9037331427019001708,6712254409316568683,14683631196913973202,15910028661714183867,8970082264593849541,15471778719977684162,14398261685959251639,9021323541312092123,13577330039429234027,13577063958410190284,14683648291401113195,2182957046267258566,3313896021714262972,16479210883861635045,15842463763361823681,13793236469035493874,7745485377967941298,2644935128385420395,14013930371346350559,13164974846291868619,5971760109251376828,14755986784488180672,9017945845753261559,13239390918671844818,7734419952463392247,8515734864698696415,17855870706940492923,18139432970198709549,17581199474449120093,16126472155616282157,16130693334838266962,8874258111746785634,17594996125145820098,13559702641503654623,7124525483123133378,15835426408302887464,6758984728293118773,15833737354795572317]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w3,w4,w278,w126,w27],[w454,w3,w455,w4,w126,w27],[w3,w4,w279,w17,w126,w27],[w3,w279,w17,w126,w27],[w3,w4,w17,w270,w126,w27],[w456,w3,w4,w17,w116,w27],[w158,w3,w4,w17,w103,w27],[w100,w3,w4,w17,w116,w27],[w3,w220,w17,w48,w103,w27],[w3,w4,w159,w48,w103,w27],[w104,w3,w4,w17,w116,w27],[w246,w3,w4,w17,w116,w103],[w3,w4,w2,w402,w103,w186],[w41,w3,w4,w402,w103,w186],[w3,w269,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 454 [3797461609289509666,5412946129366795101,13671747289924746270,4308321714246634445,14249921161587340251,2788610856998648892,16383319441069450062,4018116615338802112,6736113786312424601,12928601035771141068,15906963875627283636,13567996246301727941,2791595958347653855,15840804509073903137,1016302215976006139,16076666124099065785,14967092987023135826,18157313841102191819,16695091831141634492,12760323665730411456,1854518908245056460,15837975319291240892,1091312755910078712,2505740773493961255,13092522380054190939,6561388477516921877,14471672770064473964,16586177872164274891,7849085366289849276,14685620239417675724,16057240079695936715,16094578025264691416,17705637690544602978,13604456362185262893,517339718979681212,13599880746118503259,6610365453633875035,13904225867035500302,6583255894937467867,6583062797521566811,13096392742119930812,13092345740470721487,1566634475759204279,12778361471949610972,1854281373437333019,1562996829578969429,2264003690192286075,15798105607408551960,15835716029055752674,14106333806505219011,4448485497781863368,3929902220]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w4,w17,w457,w103,w27],[w41,w3,w220,w17,w103,w27],[w41,w3,w4,w159,w103,w27],[w3,w4,w281,w17,w458,w27],[w459,w4,w460,w17,w27],[w3,w4,w281,w461,w17,w27],[w3,w4,w462,w281,w17,w27],[w3,w4,w281,w17,w463,w27],[w3,w464,w281,w17,w27],[w3,w4,w281,w17,w465,w27],[w3,w4,w281,w465,w27],[w3,w466,w4,w281,w27],[w4,w281,w467,w17,w27],[w468,w4,w281,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 377 [14106902219741053409,14835258692336797403,10164107734976440539,13599869210121460877,17781836161213206236,15625475086410178356,16552907552182750662,3311524194910846401,7937234538182956327,13573141927937416588,12331418779808152747,3369786172342242444,6664620860023645874,9033128541881716125,9015797439462014300,963099057092160542,9055343619741567869,2871799855069716395,8961491514259860558,6749500609985777021,15544102373762981803,13240881610526433285,15040528179187275722,13238259407671926784,14467773979283674570,14400480569127851467,15698361690867943384,14684210618735909333,13098131053221821384,15620955015163140794,14256086036178975417,14749484540637133499,2939364887635868344,14401323954441931442,15620955049783839688,15837128867220805831,13455561517262617273,12747662808560945354,9060149749935159498,16239483142587661452,14401317414653091377,2386357213802313931,801132682558878177,12686112530225029918,480]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w469,w3,w4,w281,w17,w27],[w3,w470,w281,w17,w27],[w3,w471,w4,w281,w17,w27],[w447,w4,w200,w261,w17,w27],[w3,w200,w261,w17,w472,w27],[w447,w200,w261,w17,w27],[w3,w200,w261,w473,w17,w27],[w474,w3,w200,w475,w17,w27],[w476,w3,w200,w261,w17,w27],[w439,w3,w4,w425,w264,w27],[w112,w3,w4,w17,w425,w264],[w112,w3,w4,w17,w425],[w3,w4,w477,w264,w27],[w112,w3,w4,w478,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 429 [12732375974411021227,9018417266042589728,12357047787064257570,6727476018236140413,13453303823728438365,12818243500508089402,13563358506254088890,12338371545372855436,9010307632047786763,2367400800646074635,797736415794433547,14708416894762946827,3729793903452414923,14498090903019402044,15902433492651458844,951016890302517705,14121947628762406158,14105777453888517059,3597447890231225523,953693213293464350,126976223100518611,12741443343898947787,15047599151049269458,16200261004254495680,15839669786835475410,14108600888299042518,4337726260248824579,16406878235751495875,3139775975195360208,1279264946051422401,17369712033960883052,14318837338429133072,17206214380563380424,17352599066923552976,10091857653195873296,10091876329825439083,948871439767357633,13961613957248330636,15116843546396388382,13911893925252897241,14899823778958754033,15411614430798880278,12745515897286474416,13896068657908100626,12759455414166798552,11379502158632763666,1310318049]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w439,w3,w4,w479,w27],[w439,w330,w4,w200,w27],[w439,w3,w4,w480,w27],[w439,w481,w4,w200,w27],[w439,w3,w482,w200,w27],[w439,w483,w3,w200,w27],[w439,w3,w4,w484,w27],[w439,w447,w4,w200,w27],[w439,w3,w485,w200,w27],[w439,w486,w3,w200,w27],[w439,w487,w4,w200,w27],[w488,w3,w4,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 234 [2032001472401684969,16360789225548861667,16414316881674186261,3371874768628608181,16374686620893833629,14681195900480643281,16230633437167137249,16771936157570989623,1386568702818991633,17010961709760975635,16221557058795637790,2176339418412711573,9120318515081977484,3594187835352148427,16396619096047631539,10102451451390452498,1014175313734538467,1242584611638416268,16846698013301574707,14642079875845972754,16365686080287937763,1577258445685516481,46]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w3,w4,w200,w489,w27],[w439,w490,w4,w200,w27],[w439,w491,w3,w4,w27],[w492,w3,w200,w17,w27],[w4,w200,w493,w17,w27],[w494,w112,w3,w4,w17,w27],[w495,w112,w3,w4,w17,w27],[w112,w3,w496,w4,w17,w27],[w112,w492,w3,w17,w27],[w112,w3,w497,w4,w17,w27],[w315,w112,w3,w4,w17,w425],[w112,w4,w493,w17,w27],[w4,w498,w17,w284,w27,w122],[w3,w4,w17,w284,w128,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 328 [10103228860393770691,16226805019868447628,2169811298342017220,10146068917829852875,17072228224368953825,14109429975413547453,13453308617835919832,13745804940272716250,14607648269724994234,3596509383733458664,1290631023454767902,13596384872025296400,10145426867123780364,11352602824579910656,17009756102734941341,1282342094210452657,15906376044857257163,12758920948903629257,14753706487636037148,15125551554553192380,16771943575168084169,1160997245324226241,13600535303474572464,1063004315829718207,17356522021048097968,7722284740243164432,13898544458251570539,13597467618974486984,14752876218907760844,3594156043513146910,1204555329529432862,6995132275395075249,9036241702953562390,4018191761235473119,12807126274020981115,923575]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w4,w17,w284,w128,w27],[w3,w498,w17,w94,w27,w122],[w357,w3,w4,w498,w17,w27],[w358,w4,w17,w128,w27],[w3,w499,w17,w94,w27,w122],[w3,w2,w17,w94,w343,w122],[w204,w3,w4,w96,w17,w128,w27],[w3,w4,w96,w17,w128,w289,w27],[w285,w3,w4,w96,w17,w128,w27],[w205,w3,w4,w96,w17,w128,w27],[w500,w3,w4,w17,w128,w27],[w3,w4,w96,w128,w264,w27],[w357,w3,w501,w2,w17,w27],[w357,w3,w4,w502,w17,w27],[w357,w3,w503,w2,w17,w27],[w357,w3,w4,w2,w17,w504],[w357,w3,w293,w2,w17,w27],[w354,w19,w3,w440,w2,w17,w27],[w354,w3,w4,w505,w2,w17,w27],[w354,w506,w3,w4,w2,w17,w27],[w3,w440,w2,w298,w17,w27],[w354,w3,w505,w440,w2,w17,w27],[w354,w506,w3,w440,w2,w17,w27],[w3,w4,w507,w508,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 279 [9045248936578527721,13101217323557679839,3508516173934096656,1233435517314194449,10441793147973471196,16365677999878478009,6745052184957771413,4410083087220986835,15265430065951497532,16111832669457990595,14636127826518973298,992812789118300895,17987009534653618635,17850552782705907501,589400593045387053,10557246336569368467,15789049337042100091,13581884217918995484,13581585974144019955,3565578879843676393,11077891022553659795,9430514658707282193,1830763799159956373,15856061583353150361,12733045890798133212,16196148293377586624,14073569462413477553,8139664475949920509,3110637430002899932,894997405776265996,893589712834088204,5434522499105426507,5905660894618823499,12329819993069234972]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w3,w4,w508,w298,w17,w27],[w354,w19,w3,w4,w508,w17,w27],[w354,w3,w4,w2,w17,w509,w27],[w354,w19,w3,w297,w2,w17,w27],[w354,w3,w4,w296,w2,w17,w27],[w354,w510,w3,w4,w2,w17,w27],[w3,w297,w2,w298,w17,w27],[w354,w3,w296,w297,w2,w17,w27],[w354,w510,w3,w297,w2,w17,w27],[w354,w3,w4,w2,w17,w511,w27],[w354,w19,w3,w4,w2,w17,w504],[w354,w3,w4,w2,w17,w504,w511],[w354,w510,w3,w4,w2,w17,w504],[w354,w19,w3,w279,w2,w17,w27],[w354,w3,w4,w512,w2,w17,w27],[w354,w513,w3,w4,w2,w17,w27],[w3,w279,w2,w298,w17,w27],[w354,w3,w512,w279,w2,w17,w27],[w354,w513,w3,w279,w2,w17,w27],[w354,w3,w4,w2,w17,w514,w27],[w3,w4,w515,w298,w17,w27],[w516,w3,w299,w2,w17,w103,w27],[w517,w3,w299,w2,w17,w103],[w199,w3,w299,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 179 [17965386040510991633,2246816166077733969,17682453409561924085,7758471463976019229,3816663106379869005,16072234686676249372,12805525715772360578,12343059720388539572,12289228107277929692,13028921121046314251,14029470139488977094,13890421535211110624,14687096255394165936,5553400898683193912,2040686236206386460,5610601569321741805,9812774876135992397,14343873194226742575,14870794350347089507,2315446951959251660,12442544912773917726,34]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w3,w299,w2,w27,w186],[w3,w4,w17,w301,w103,w27],[w199,w3,w4,w518,w103,w27],[w100,w221,w4,w17,w103,w27],[w100,w3,w222,w17,w103,w27],[w100,w3,w4,w146,w103,w27],[w3,w220,w2,w17,w159,w103,w27],[w3,w220,w2,w159,w103,w27],[w519,w3,w220,w2,w103,w27],[w3,w220,w133,w17,w103,w27],[w199,w3,w220,w17,w103,w27],[w3,w220,w2,w27,w186],[w3,w4,w303,w17,w159,w103,w27],[w304,w3,w4,w17,w159,w103,w27],[w3,w4,w303,w159,w103,w27],[w304,w3,w4,w159,w103,w27],[w3,w4,w133,w159,w103,w27],[w3,w4,w133,w159,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 420 [12455954875825266348,18351284959367388286,13990167321020361734,18062111676210332614,12037930470882086768,6574727836924128202,6633287386493214494,15185048493950184642,15479476387697576152,2286636532780155430,12447013394064761311,13550957840685608045,18112171123585912492,6610188923341356236,3311767926128532412,16072884983653162152,15884466102625219425,14472557949559289615,6582979515528889805,13599688586392530285,1057338145347849164,13674915682092682603,14034844647410428614,15905795162140864765,6644212156237025038,13623314916355914924,2160262974420012991,12447012649435970627,14612715974685328095,14324768177333127387,5711441715434012907,14756831136186025411,17423802344455714282,18351284844055957360,17851087716089555974,2065971038869408688,15405832319964328411,7915126878712482008,15922527053708988124,17360756210159830799,13674253043369969965,17786702352335335677,13578624523487206512,15173435792966487836,13813545972542566654,10583258111111295231,13190897603061879989,6583062798343627773,3340297343262743484,10583208211362307004,14380802145242561558,13532115894577903035,13532398494939919797,14653406013914133941,4548104267986877643,13604191109394052534,6565273187406098891,7259]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w199,w3,w4,w159,w103,w27],[w519,w3,w4,w133,w27],[w104,w3,w4,w146,w103,w27],[w307,w3,w2,w309,w17,w103],[w3,w2,w309,w27,w186],[w308,w3,w309,w103,w27],[w112,w3,w309,w17,w103],[w3,w133,w309,w17,w310,w103,w27],[w307,w3,w133,w309,w17,w103],[w3,w133,w309,w311,w17,w27],[w3,w133,w309,w27,w186],[w198,w3,w133,w309,w17,w27],[w198,w3,w133,w309,w27],[w112,w3,w4,w17,w113,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 377 [3367686531420294588,17706971440848933599,7202071322996733469,6781498416953015227,14114770290638331595,13092468990637370555,13960273874282926005,6659827820022973883,12925857864450071660,12956785461870050245,12411019648815767791,12410861321566669981,8139992291959700475,1656950950723345628,3602685762886127394,2070584843318574237,2450769851498152735,11381999079766572576,18003367450982071485,11361645205350164781,3146481294192480140,1125074147200871338,14680567978891402177,18396994452866124747,10583208714787950385,12381216503507897291,16919688235840290062,14545099437131229648,13667507518781585884,16117495957956629215,17711461937772744338,13617525985471409201,7930271375879773966,12450533167079341245,14683359639054040078,14610182875300348357,12442543810295808458,14689278327209831424,13925062956078050250,18141038897790718965,17518911028797095106,16117312117905799469,13573476280357801362,4565730916160621615,16918950121223484865,10113871950476029427,12262100412027747087,17705024915807407915,1224892305867775408,16094481563452595035,12718410932598194066,8108827]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w3,w4,w133,w311,w113,w27],[w198,w3,w4,w133,w113,w27],[w3,w4,w133,w17,w116,w113,w27],[w112,w3,w4,w113,w103],[w3,w4,w133,w116,w113,w27],[w308,w3,w4,w309,w103,w27],[w308,w318,w3,w4,w133,w27],[w308,w19,w3,w4,w133,w103],[w308,w112,w3,w4,w103],[w315,w112,w3,w4,w133,w17,w103],[w112,w3,w4,w133,w311,w17],[w112,w3,w4,w133,w186],[w198,w112,w3,w4,w133,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 437 [16213463384933647135,3310482112498119153,12807158933829565706,1279862523217845778,2004438220314626832,1440078349836491823,17879027823109291868,3601405390785880002,17420751373050519468,3311024355021027629,3148773819260451866,1106578792946375966,11357553495264372939,13555372792533867279,17955277475952177084,6682229898720623803,16121815723604681439,11736306249455355042,11736233491867356118,1241579125227662872,18001505616301898939,2025666770380201777,5745675765096121314,17927099329766087647,2007095665252732148,1921808745178667985,14246498376251911259,12759460486252907275,1217573800873671618,15067843350320764337,18145260578362225129,11736272453128461797,6561201385522190810,6563346706282456497,16310731334634288561,11736272645631035857,2318829043131787467,12284434286002942466,14247998617713316284,13527460826018622961,14060003912928275323,13970461476834888645,1229477415391775690,16076657360826704607,16983322394449064064,16983613804871009728,16986387872875670212,14045514385205152449,13532115159061670833,1133776514689204411,2157712111217417147,18171932876694806438,14049754286713467155,13616965464712367788,115441]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w198,w112,w3,w4,w133],[w4,w133,w17,w520,w27],[w3,w133,w17,w312,w27],[w521,w3,w4,w133,w27],[w3,w4,w133,w522,w17,w27],[w3,w4,w133,w522,w27],[w317,w3,w4,w17,w103,w27],[w317,w221,w4,w17,w103,w27],[w317,w4,w17,w103,w27],[w523,w3,w222,w17,w103],[w3,w4,w146,w302,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 365 [13924870519266467515,18141038888334125765,17359911744505142466,16266100030051364034,14680832895750368433,16265977507529759921,12442339120390129089,18215865190601060833,11736134029617688077,13914656931889024542,12416066963119151818,12411564040757492766,13482702765380345004,14631263640737524908,18071744299002827761,3363339742114262210,2003027687483616443,13560192771712290574,12085333162830054066,13924950535891066555,1438268133898124229,13036456576509820603,3367499490687369963,4412642629724633873,2139521859917306684,10166530666348389087,2140020293464104369,14725920919559199597,14682172373597969452,16074968280570379301,12793907155128664242,14326350834766823709,14822423624181452053,4472617253096766899,17493601500158357979,13177861461011160272,12420640861950245661,15078928897868386043,18157127143448562374,2746627096495193004,15785517170340317215,5906130624779787697,16076953183677702508,12807211889903473842,31135671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w4,w146,w302,w103,w27],[w320,w3,w4,w146,w103,w27],[w320,w4,w146,w103,w27],[w450,w3,w4,w146,w103,w27],[w3,w2,w312,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 335) (nx := stop_x_5) (decHints stop_P 146 [17662979186172473825,12760016256714858369,1017167969833934365,13672286022653500411,1277996843822596031,7808268883401051771,2187643151788895324,13901963181522023137,15788970614723390972,2169524316854804766,3310956463504895836,6682317910133105099,13532135673507396859,16946466762857496511,6610177853752433772,3320755006981152241,4490625521901523432,533394167774892]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24))))) ++ ((((stop_d_6_25 ++ (stop_d_6_26 ++ stop_d_6_27)) ++ (stop_d_6_28 ++ (stop_d_6_29 ++ stop_d_6_30))) ++ ((stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33)) ++ (stop_d_6_34 ++ (stop_d_6_35 ++ stop_d_6_36)))) ++ (((stop_d_6_37 ++ (stop_d_6_38 ++ stop_d_6_39)) ++ (stop_d_6_40 ++ (stop_d_6_41 ++ stop_d_6_42))) ++ ((stop_d_6_43 ++ (stop_d_6_44 ++ stop_d_6_45)) ++ ((stop_d_6_46 ++ stop_d_6_47) ++ (stop_d_6_48 ++ stop_d_6_49))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_25 (LevelN_append stop_l_6_26 stop_l_6_27)) (LevelN_append stop_l_6_28 (LevelN_append stop_l_6_29 stop_l_6_30))) (LevelN_append (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33)) (LevelN_append stop_l_6_34 (LevelN_append stop_l_6_35 stop_l_6_36)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_37 (LevelN_append stop_l_6_38 stop_l_6_39)) (LevelN_append stop_l_6_40 (LevelN_append stop_l_6_41 stop_l_6_42))) (LevelN_append (LevelN_append stop_l_6_43 (LevelN_append stop_l_6_44 stop_l_6_45)) (LevelN_append (LevelN_append stop_l_6_46 stop_l_6_47) (LevelN_append stop_l_6_48 stop_l_6_49))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 758 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w321,w1,w2,w17,w27,w122],[w13,w322,w1,w2,w17,w27,w122],[w13,w322,w1,w2,w27,w122],[w106,w13,w1,w2,w17,w27,w122],[w106,w13,w1,w2,w27,w122],[w13,w1,w17,w48,w27,w122],[w4,w1,w2,w17,w344,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 400 [4255343096445682132,16433075389366133774,292173113691760113,16610654775498662766,4743448447258674097,512933988485360439,5497847791546316740,8680493955542705736,4831298376584049716,13741688080896378952,1075021878528341070,8428463664636095368,885036795270968135,3737061795581292740,4340397755975023928,1017086994213292093,8974403481591067572,7727416426741825643,2227945834638752870,8655486716127700468,7740504046791674636,4425698387739622781,16950490629659114603,14661274458387779563,12958753952852958589,13252813625809613782,9064476379377990638,4340482453811284797,3315775484365475133,15471094027160079876,8698640543015941815,12974309648788880235,8974403900415027279,16342505486641836683,3685085733232817073,16158554630407705373,4019242199428879152,302550623469777911,5491003278772036398,6820171513164]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w524,w4,w1,w2,w27,w122],[w87,w14,w1,w2,w17,w27,w122],[w14,w4,w322,w1,w2,w27,w122],[w14,w4,w2,w17,w211,w27,w122],[w106,w14,w4,w1,w2,w27,w122],[w106,w14,w4,w2,w17,w27,w122],[w106,w14,w4,w2,w27,w122],[w10,w1,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 431 [2179988785260382436,1029147410508788198,7052670430907073510,3691609410782901342,13242768073032432764,5484333273985620793,3535098052997860428,1222118018048144283,14059166850810131324,4934875900504394956,868292568202026611,8302618310305964925,8122090622648335887,14754860265724934092,4903921589264069452,9010591022585531251,8618814608479449827,4232837687388916636,14395717437360596940,14395711342685486135,12819273052202626231,8491485148917258380,16702599283192208283,17803001784633976624,4381096288316077840,3678943552437700548,5071105593912827036,12343023749632521267,868153503330391091,3472027030023715599,2035080793418752876,12338371677140496835,14395315844478464047,17558374918650035255,18066686455038847746,1223483967576779744,16990932942279633590,17860352386620137075,7275526405303028482,6716507382399119155,17567203009046066643,3388100873934588674,16198325194120233712,3325543266314780285,123453]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w87,w1,w15,w17,w27,w122],[w106,w4,w15,w17,w27,w122],[w44,w4,w1,w17,w27,w122],[w4,w1,w165,w17,w27],[w46,w1,w2,w17,w27,w122],[w4,w1,w2,w17,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 337 [14086137287438906291,8950843661948289847,18144047644718022323,14122334040771788027,16392038096314306103,14475550187873236672,13453166566137904326,770651029367370675,2209865599623540967,16102421678993060583,16370146418909671504,5827495927409949362,1059205759629842640,157066533229430606,8949633757396892686,17831073905446631363,9173306750347110343,5827512911146655276,18121635512873876529,3822983725277147616,12969015974382404071,12721276973400202502,2443400772407832584,2172959334302015518,626247236045025504,4590048592217017102,13308383318934479467,12815079730945405704,8102234712708788696,1113527301996179463,10055163615710849663,626004422165770299,12928479940479332491,7361332348317539878,192754]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w4,w1,w2,w325,w27,w122],[w87,w12,w1,w2,w17,w27,w122],[w106,w12,w4,w2,w17,w27,w122],[w106,w12,w4,w2,w27,w122],[w46,w1,w17,w27,w122],[w4,w1,w17,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 386 [11185168230753285344,16713127490265940450,39175636658429473,16352837299971231234,4265818368911127361,3919046159305401147,5708792162558376989,1124717160033895224,11183559598272164083,8949633459269778627,3941613081336754627,16409629709043199180,8623157683543059248,1041303978109640619,14342967382304366195,10177324947662126646,3705111653967261923,3714685479270072399,7841324075807585195,17558374935291655031,14317959185418660817,13627799892991736505,3350316893577373914,5827427557769641487,11185169045432564798,14114559106691578291,15267480570959154354,15933684836711587000,10082152705336408280,2516258660597599211,7727450447290099595,4340381787280319036,3941771396664537312,16963911474721033067,5421904807409170867,11686417785717044199,13164984818348197794,7749552526238802486,7812490958568385419,29104418575]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w87,w12,w1,w17,w27,w122],[w106,w12,w4,w17,w27,w122],[w106,w12,w4,w27,w122],[w68,w4,w1,w17,w27,w122],[w106,w70,w4,w1,w2,w27,w122],[w106,w70,w4,w2,w27,w122],[w87,w1,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 407 [12942215629061601715,14067903400532099011,12942108626307989455,13381317008324180409,11212833440887981753,11240029864262933500,11184321242612740972,11240029864270232620,3941611981571386523,3347149920613985387,7724723066847541683,15129485292110262503,16711582145523903403,14081681249815917748,13381316242608092863,2250026968117648182,13169488118286826173,15933573216355563194,14044274190665042136,14320637559909579199,8605371243141658290,18169476824146765803,2277691783454129307,1009594801886974461,7160165053302181556,12890461464997804862,7053796330816507718,3971689662293895214,5094490869813404779,4930047705507719988,3523842460797400076,3712950096313680103,16209652321979931660,2165139116347240676,886725540211276516,16393962739869189604,4916592150094868675,14070477761376697147,4742541222089438287,13817293779365369988,5497920652117772233,2393375075528904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w131,w1,w2,w17,w27,w122],[w106,w4,w2,w29,w27,w122],[w138,w1,w2,w17,w27,w122],[w4,w1,w225,w17,w27,w122],[w79,w87,w1,w2,w17,w27,w122],[w79,w4,w322,w1,w2,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 359 [12964524885805003223,10282233533990522558,5448931896778997432,13000544892934897015,3513718977882239964,4412415207230702652,5425501527123149000,12978938407207777459,4949667941558289587,5208390147639560883,18065318728807222344,12901754904715166643,18280647291037237114,16933550247856097459,12813883242757964000,16937669725216749710,16954904526335984608,13741019290721864683,4495672012890463854,1025446754245837956,10308233974385797888,3316619781206154550,3797712523659802867,7066090218945835535,3739712785277313086,7718714628702122859,3942834936989639156,1084387590998177423,16445803628507967731,16445343208822840115,13000564481312473984,10319632286147354190,8134753151020179079,1040526021019060404,9813558575162488184]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w79,w4,w322,w2,w27,w122],[w525,w1,w2,w17,w27,w122],[w526,w4,w1,w17,w27,w122],[w391,w4,w1,w2,w17,w27],[w88,w4,w1,w200,w17,w27],[w87,w147,w1,w2,w17,w27,w122],[w87,w81,w1,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 312 [12747190587955363652,2169361266068681440,4491189707457280996,1027864031803634135,4049831191446414395,4612785934887488558,2513068928912093920,4500189003644813536,5630031827258804084,3611448075958361640,4759851704499889699,4499789960853185572,4045431156960102260,3527131257561301810,16210159287750832371,4467823812295200355,18208964457401288675,4747662590834821909,4936477995154072731,4018110074384630796,2093698570773593212,878469173297333448,1027833950685646515,9818986570311582520,3701470382847670708,16472792614563201916,1094639452515238352,4150213202630357187,883603961313198308,34884]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w87,w3,w2,w17,w211,w27,w122],[w87,w3,w138,w2,w17,w27,w122],[w87,w3,w1,w326,w17,w27,w122],[w87,w3,w82,w1,w17,w27,w122],[w87,w3,w224,w1,w2,w17,w27],[w87,w3,w322,w1,w2,w27,w122],[w106,w87,w3,w1,w2,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 424 [16376227633432934116,13972486308725735362,13890007571334705632,3528715721750823729,10734809353304965903,10055201285037339108,7226105067856986180,15284445089287422990,2182474073218671425,9577824809478308328,879188069864911096,12962635453324013855,4970641606203608648,14394485392999755532,10358200108200532799,11063179020957064716,4844060156780143740,234202848740000780,5310865660935667780,12906766907258215182,4914302457120613438,16467486857045247211,16431381801178253747,12941988756157678721,14054776893423786825,12992519371946509105,5310839315008555086,5207432199076584733,3522972986893025476,12978824501427174446,12917184859103067214,9814218851700283534,1027335413643865084,12984144973262519403,16999764693745352942,13321294427553969679,13818058779907083966,12736395017355254201,15042243270646906553,14110837294462522323,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w106,w87,w3,w2,w17,w27,w122],[w87,w3,w1,w200,w17,w27],[w3,w4,w17,w527,w27,w122],[w3,w4,w527,w27,w122],[w106,w3,w4,w322,w2,w27,w122],[w3,w4,w322,w1,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 385 [4743448319066502219,16442909487565943987,11181932377583149301,13972433532162361011,2021046975963869664,14283311648763824179,2034610400449540550,2065166250682741699,14059184648913432959,13898608460509203516,17420798805104050998,2034532040063085568,13963060741222382606,3585922774802046001,14051498988367780972,8493920074229378102,5419154147417683680,16951184730698235571,5472140789433675443,1102078595321549643,8636729579922623,16954728768384507399,5472139538539015164,13205093903015496509,4937058357387472497,9436003352332957467,17615626586915898712,1041307063789320052,4931660448345362035,7723924102343181839,5093786993285313348,9814218851700093124,4376568529832066227,2031665182732634926,13597435463407354083,2074818246360156988,4376570625766854603,14665706065739826028,2375904215637169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w528,w3,w4,w2,w17,w27],[w3,w4,w322,w48,w27,w122],[w41,w3,w4,w322,w27,w122],[w3,w4,w322,w200,w17,w27],[w354,w3,w4,w322,w2,w27],[w3,w4,w322,w529,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 249 [12747768121559106025,1953397975146410418,2169445491008226277,16263030547366691813,12961838994888015441,12819846357855203504,6781025874993889761,4490908759103345637,12804828903331269387,4475239116119626160,16264156447273554917,10849702834110864291,12747754078297745867,10850033055085173916,3524363790285443855,1049841377122425145,13900669743472568619,1049636216461970321,10500453754363715217,12817721608329357579,13106633917913805536,12732768734251210209,16263036183369157488,16527677417009692225,17542612608682899]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w337,w3,w4,w322,w27,w122],[w528,w3,w4,w322,w2,w27],[w3,w4,w322,w200,w27],[w3,w4,w200,w17,w211,w27],[w106,w3,w138,w1,w2,w27,w122],[w106,w3,w4,w1,w101,w27,w122],[w106,w3,w4,w1,w175,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 384 [12804828903331269387,4475239116119626160,16264156447273554917,10683076244967922595,16509792408692699364,16531357482478149187,3739498537239568819,2219027549876924363,10984525554421790767,14664551080506898739,17979198510273000211,17372688111927675778,12915405309323829122,2290975665223316460,4376570625766059186,14108390034679849756,14684895592232205363,1103042347178634027,12338371908028451513,13454429909090373579,13818943379859945148,7749440877713340094,18184949922131581798,11186268143714409371,3380966629876472637,16981683223980272445,4389669242856488206,4340375186466225643,8950837723869690941,14684843325731400555,15409017185698118651,14733481338119982645,6736659903563025533,9037701684556196733,9064758467127359287,7817542089509141868,14684949125003050268,18211633132322102891,14659758563113421792,14685336652038765751,16999904753425894252,8842760059898491407,14636976630648321963,14749869097564752748,7086326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w106,w3,w4,w1,w200,w27],[w106,w3,w138,w2,w17,w27,w122],[w106,w3,w4,w101,w17,w27,w122],[w106,w3,w4,w175,w17,w27,w122],[w106,w3,w4,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 401 [2034532177502023371,14117852926095182620,14691019871849202118,5677669082468323262,13555675222585916620,13023318645735026924,12948381508824249267,5404402078683169859,16955449404522596366,7758465459500591940,9571445731212981355,18356310001473926840,13891499196741121120,13455262320882399920,13020984846656909773,4448097262668670141,13885578655129864971,12876718756350964919,12742005506340244276,16389570408617308404,15471220294563869872,8006897375953925812,3994943400207916601,5408314962062984055,17632915480013649075,3760447736865610551,11244983253872619534,14601991670603714123,12356389975356173117,5565519935034046135,16963893677710331243,3407900293981286379,13456119843235361972,13671435103055951732,16482528888099643642,1030157874311249328,8298809524943630820,5425580032526087347,5032410534290066444,17777761018667289419,926452257766512653,16948253987439344908,16089967566025688139,4517069805713895808,14418289590336178956,36272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w106,w41,w3,w4,w27,w122],[w106,w3,w4,w200,w17,w27],[w106,w354,w3,w4,w2,w27],[w106,w3,w138,w2,w27,w122],[w106,w3,w4,w101,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 471 [5437174899940291403,9821026154498417694,3678961099564927819,18353491482716189879,2734673496159597562,7767377690537184075,12819743689501708139,5097144457358653116,14422212317369092168,1007875909420289456,13962019995240166390,3146662579572225633,14675871962076224540,2052422600438361035,14752863518981307423,12385166277871783089,12835062386127580107,12809112672591983836,2031620144673595196,12952902017627242995,2074783100490074812,14608585634363525916,14830569840820625201,12974390169827589584,13022300042290738356,5407768449242939588,13022915624880616460,7740355392109070468,7758351593593088836,9526296747765681515,17993211691413580676,6989040626566929248,13309465923085355790,4344756804191510778,5592097359591597238,16211192545327889935,12509660129655052399,6729778293777502060,3452921622790138859,4363402260865283024,15759180030931692429,14108297758099227082,12482918983800257201,8950848742106155837,10877120920239456483,8920588391621307260,12744541250844064587,17857632742150090964,10326033007245488900,16109213190785914846,16948148427470396855,13101918106983986643,2032691194267294525,12915183259039302899,13669690733107294669,3433635325]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w106,w3,w4,w175,w27,w122],[w106,w3,w4,w200,w27],[w3,w4,w530,w2,w17,w27],[w531,w3,w4,w200,w17,w27],[w532,w3,w1,w17,w27,w122],[w3,w4,w1,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 398 [5467641203605359435,12340694412922256911,2374718682298380367,15289662795198225227,12356397502697300212,5605821503391201227,14689558776672030667,18355751509594782639,17127721748934176578,18067521130575119089,13473288745470905120,2373977390526296591,2080928889476991772,14682293470763220495,2241890881513590556,14637258105898004940,18208651203925122862,2216330332776418241,13978627661732122571,4748860478097670631,3141575483376198804,2007921201270352171,12732153007754124253,5749857703853708001,13339095545302038940,1049460821558735337,16798086990680013179,16365677403952070161,10024612415395379601,10051045821094067435,12986064226935872636,5170352062882363343,4434713486770805550,4362751758280948731,13741779453246901260,18103884757589734590,5743473939088075771,13893521097514814536,8968344515937185715,7792131920216535598,13551092374805048189,13240831855772250047,14256080676006886454,9059264889481580471,14319545412806732619,17777598741972694998,12928565126750796736,18140770632331899430,7105787]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w3,w329,w1,w17,w27,w122],[w87,w2,w17,w211,w27,w122],[w87,w138,w2,w17,w27,w122],[w87,w1,w326,w17,w27,w122],[w87,w82,w1,w17,w27,w122],[w87,w224,w1,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 283 [12745257377299706080,16184545113643683337,3747751365517041696,16952079971940297539,16955963862688680939,9523470691503671357,13022409140642964100,14043212325417377347,882289792572988976,17921019481040349214,5192166852603798548,3329707190174115358,4747009409768678635,9647869496511398718,12556955043002377278,4966113929659692995,3739146629811010440,4018191684389844936,302954729044477412,16446778480642753252,16946554891259492403,4893264632174864452,5228192633134661828,9359639120363523086,16736760699336975166,33268338736707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w87,w322,w1,w2,w27,w122],[w106,w87,w1,w2,w17,w27,w122],[w106,w87,w1,w2,w27,w122],[w106,w87,w2,w17,w27,w122],[w87,w1,w17,w48,w27,w122],[w41,w87,w1,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 304 [6911721689957126372,16946548302223048269,16360502365220029416,8949572072018493057,14179669972501313475,12890441437817015428,16946539923347752126,2198958061892030131,4055126661538258444,13294841657029051148,15230389648219659262,868186740201616885,3751194220136674364,5670248004304188651,16948148477264390924,4461673105477830670,14054665453013533501,17603242991252919235,882288035821183841,9448064608964174878,305829039513322211,16474434816968143588,16949230660852860604,4847032138144152456,8001786270596236126,18125013262822225866,3761700522508219444,13018500654968376,2165174258700914660,4295206421476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w106,w4,w533,w2,w17,w27,w122],[w106,w4,w533,w2,w27,w122],[w106,w4,w534,w17,w27,w122],[w392,w4,w1,w17,w27,w122],[w392,w4,w1,w27,w122],[w4,w1,w334,w17,w27],[w4,w1,w2,w17,w527,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 427 [3781955495392239709,3795070058642570364,4913681310304644660,6739667917466809213,17525143199919377436,3585777018042696672,16959970418112971580,4374177614719025907,14716986351559684957,12964714548257635356,12964524891888107198,9064843481825143614,15904410474848812491,18209693538194339287,4340569318987969296,8300203055709896140,8208570989298182059,5418929168621888371,16652655504956800375,15263766431761378866,282335034311166168,3941527565775369084,17545035083602422574,4021346008381010887,8409168779329127292,12746307408841096462,12957919015907036726,17853371972767172831,7728092758244898759,18121635512752486067,4350041661292473212,8970809797449218877,8949022855365623019,16104449744964144819,3942535467183337889,4590079025736269116,2178421925279228011,16999736025206169067,4840933292755087472,3593990364608492503,217020565778718813,4404000037654233602,630185022671948]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w4,w1,w2,w527,w27,w122],[w4,w1,w535,w2,w27,w122],[w4,w1,w335,w2,w17,w122],[w106,w536,w4,w2,w17,w27,w122],[w106,w536,w4,w2,w27,w122],[w4,w1,w17,w527,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 391 [16984467279990141920,16149396664077958835,16293587860118859888,4399460280664002049,12957434479886192864,1009336543902872534,8206154735011496932,2443069817188545598,16149382577168580638,18090398825551421490,18424473375510100971,4427569411586255696,9159883900891169255,15051097025588896375,16171019016454190771,3522073788262965282,7743776265542812523,4748818101707450941,8126595941789108084,3738255850523059004,3734395986524189547,3941611981558567740,17514194623272861035,1138121209765678033,14319431083114092222,16662525280002160499,4518213505721775042,3737071470765847531,10174701055875337021,14472550309031022027,12949246127505277891,16999799076347439934,16943173690587213491,8345424420142364135,13165098192945193518,7718646133587393846,7740318026438491406,258706914620]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w4,w1,w527,w27,w122],[w106,w536,w4,w17,w27,w122],[w106,w536,w4,w27,w122],[w337,w4,w1,w17,w27,w122],[w106,w4,w322,w1,w2,w27,w122],[w106,w4,w322,w2,w27,w122],[w4,w322,w1,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 307 [16943226706754187488,15470945686755988199,13989257717888566963,1058362124649329603,7740347654140229299,8408756977784301242,2264161845229600174,4518214246784559933,3942536246575674347,10175521291284212541,4340499778635590507,7769257939280993783,8591860444249811773,6839626629301594091,4674802643981122876,16156347295371354347,7723182852023574562,16293532941840313332,16365604634859004548,4908373969146427058,2181799908063725071,4667000818131814067,898600129115616012,3023120977555386567,13182848710446732788,7778574168053826536,877700759463166692,12920342128004858339,3977626538901995086,882204363886684275,4295742759391]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w41,w4,w322,w1,w27,w122],[w537,w322,w1,w2,w27,w122],[w4,w322,w1,w529,w27,w122],[w337,w4,w322,w1,w27,w122],[w106,w4,w2,w211,w27,w122],[w131,w2,w17,w211,w27,w122],[w106,w138,w1,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 347 [8319050329877070660,7736693653286828083,16736012000470415332,15419958867534143683,10282531305743716324,2175452902433098814,16495336215833101288,9742257094231606967,2157439603435244606,16495352020560176026,877700771015242802,7779607598010876387,16725819528745067492,12919477906761993027,885884800461993140,9131025382033869580,5655033545371190404,879269255491829163,4332027172517411507,16951183871578261565,10283766632770389227,3797465431859445432,13453240812775044171,5208214484439282634,15259857163485711432,12686149580350033027,13744616655696550070,17200447396240414854,16959970495186734912,5470512300839091891,13890172967621815115,14110857163567390384,14318006116044493763,63166131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w106,w4,w1,w101,w17,w27,w122],[w106,w4,w1,w175,w17,w27,w122],[w4,w1,w175,w17,w27,w122],[w106,w4,w1,w25,w2,w27,w122],[w106,w4,w1,w48,w27,w122],[w106,w41,w4,w1,w2,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 430 [3709976776056990588,13605303790725825387,4175368379169158854,1024348150539080163,14320539429162496893,14084787327603685046,12928487299522718769,3402101046442904774,7754472656438304308,13742370147440964111,13102861050886963966,7743578556314416630,2374464952809010931,13167881781635059563,2373896007902000828,13170421721868495980,1059155617399617222,3878557988398756622,13240357369025782365,2376989431358207164,189892401480572363,12908125914182743822,5031050889891310390,12980160339108986126,12890224953282489932,7724832298248310588,16072296194873001092,4676623760097512353,7743573915925013611,13164233670505563831,13741413420543423958,13245302061127978678,9857371842035922742,7745360181645241213,2159125168457501803,14469058910569415626,7743873003507386048,3222263700823782467,4373946265066222402,14643520933275596599,1097949510802550979,14751695364499914302,14108432091183104198,7130160]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w106,w41,w4,w1,w27,w122],[w106,w138,w1,w2,w27,w122],[w538,w106,w4,w1,w2,w27,w122],[w106,w4,w1,w101,w27,w122],[w106,w4,w1,w175,w2,w27,w122],[w106,w4,w1,w175,w27,w122],[w106,w138,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 471 [16624049253231326155,14318834953903958848,4521251957028031520,5461585643458442475,14638373909612409719,5097528782281032555,16728047630001391688,13596895894350249137,1147158692645697222,15473629358341406390,4425870881035040213,18368841936433528171,4336662140022381824,4340711636504223467,1102450548213560094,14451123421700623926,12913709877565639868,17056781837208957750,13104556509046294194,7736442522969097692,4824992251262024179,7740680385269099357,15270356046796709228,8312938326484278581,15409027392351336403,6736643409352971735,3535146887425543261,14755699812037153629,13101918867917227484,14693924747639333430,8986875281403501917,14763065577623768011,14752886939706265547,14654092366232744128,16095139170638220125,13183923074253634977,2375293415041914815,16212412602505718891,15910862015630630347,14653987909505768645,14402784062995217935,17780791646800781564,13808563997291309597,14636964938611695868,16133316619173671391,2375304390264287665,1511156355953648844,2198571012754553011,5431558906713976139,5423719246862724059,881838597434422347,4676059448806271756,882066413072919979,926409706638756531,638117562767683780]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w106,w4,w101,w17,w27,w122],[w106,w4,w175,w17,w27,w122],[w106,w4,w25,w2,w27,w122],[w106,w41,w4,w2,w27,w122],[w106,w41,w4,w27,w122],[w4,w539,w1,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 312 [5408322544320334643,5416455905899399987,17524826540896936734,16378305681136237341,12906994697762616498,5408318146000979124,3799432406418722654,3797461643595869099,12917154150127190771,12337454931403594557,1094914284899185167,5419164829393564850,5382999943765023563,16195481556913269534,5640809405877648961,16725859679699446540,3797436311754190387,868151615956929326,1027739050973213771,4842567943804826803,4471849318986498868,12912032216536463374,3797461982731838973,13295950685331474251,18353491489046185140,17546884289603529501,9548998112413698853,15784134142235263172,8070981039157166088,4892917866533241568,9431133837982595191,482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w4,w1,w530,w2,w17,w27],[w4,w2,w540,w17,w27,w122],[w541,w4,w1,w2,w17,w27,w122],[w541,w4,w2,w17,w27,w122],[w338,w4,w1,w2,w17,w27],[w532,w1,w17,w27,w122],[w4,w1,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 290 [8680492461362923335,16446725705962668830,4890979572190689331,3882176410512646782,16293592955508695776,12948361174455557697,13205713022821990867,10804371491669884,14636208270137639940,2319600374083872836,220117487226726414,8483728880256014,6774539868990344708,856390786835688963,568665222957818398,16738389676535243806,9001425629496962563,14895602680921864132,16999764695076815047,13902259929816675403,882921602395582656,1107317318737411388,12030095627036423676,18121635512194981244,11664159531583806963,1138402919220786364,7725559852155518908,18157318511497265075,790380]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w329,w1,w2,w17,w27,w122],[w41,w329,w1,w17,w27,w122],[w329,w1,w17,w27,w122],[w4,w74,w17,w29,w27,w122],[w3,w4,w17,w542,w27,w122],[w354,w3,w4,w74,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 322 [18068138131063728,16299123200769901012,4517641765297262081,16999958274934261951,220117890015035874,2540947242698539790,16154658428892101934,1009666147743891504,16376270513217080834,4950418192877888289,3755481731265408875,17647035779179060,12839409265901519668,17635742874333000766,2373036930187422493,4412415076297363122,18171515286996925474,2193187031704650731,16632064867756428032,18167068805555086259,2192425422924270863,10059966265354644224,18173126667424874720,15230398452966050611,16882645571769933477,17362759880337848497,14183193185271308778,5570350268457569597,2066706163981831644,10281470830276653546,1295307597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w4,w15,w17,w341,w27,w122],[w12,w4,w17,w341,w27,w122],[w543,w3,w4,w2,w17,w27],[w354,w13,w4,w15,w17,w27],[w13,w4,w17,w325,w27,w122],[w13,w4,w17,w29,w48,w27,w122],[w13,w391,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 292 [2177265526270460672,7164667759506096614,7688457164136800352,17502710725116343134,5425498408901273296,14065839846377665760,18174272137303409471,12380662618088435651,14608850342312852147,4926494954897787583,15052766144244092489,2666692159383985517,16264061905530657566,1035843445465488993,3918807009565027947,3954826991127426534,13033500107340185646,18172201105747832328,12942006892308462643,7725572282766081577,2443412871330017039,121667834067488590,364730753091678212,18125264613007294984,12817007838347798779,6801665134757577255,2171834799950536264,129982408164]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w3,w4,w323,w17,w27,w122],[w13,w217,w4,w17,w27,w122],[w13,w3,w4,w17,w126,w27],[w4,w5,w17,w341,w27,w122],[w4,w74,w17,w341,w27,w122],[w13,w4,w17,w542,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 318 [561194998746300640,2310282703955598350,4019334559168970976,17503915066508156,16293614418653261867,2174410885982059315,1136561093715429120,8349689620781391904,13241563908350839598,16315204114154764239,1019133902204052162,16324174194769858089,6871681781017225136,1019979412196016679,3004427678210002467,4018192460661586702,18121461721157361020,17710040476136176508,16154425123770465216,242634788620918320,7688457164137849710,1093919420319771454,4518008593756200557,16951195727435611827,5621816906632556211,17514001140194176515,18429827885265272272,137026588932766928,627372862097721008,14069178208813632622,16311252609705872191,14461588828570455553,530842088761532]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w13,w4,w17,w341,w48,w27,w122],[w4,w2,w17,w343,w122],[w13,w4,w323,w17,w27,w122],[w13,w4,w17,w126,w27],[w4,w7,w2,w17,w29,w27,w122],[w87,w3,w7,w2,w17,w27,w122],[w3,w4,w2,w17,w544,w27,w122],[w545,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 401 [12683133808799834176,16167432288798773192,16325477972813424705,2892062055836912513,7978385324850080512,16625915391235522590,6916403533150964611,71035115870339084,14378723174092901890,2175159247812394039,12915798064878892000,6871681784034250047,3797180634140701431,14050035608411312370,8961455412481933564,2454730058376117341,1224908390263635891,12890161964574293007,1959940078566575801,7617085332358329099,4268117431969383198,12948750211142294316,14394264389374161715,8943359217576918967,4399517355802608413,4413161766746102683,4430472741915922411,4409934491777186867,4007093388069495612,5635069358193981895,14095188411383278411,14106175468222067385,15191718191350615601,12953430865183229106,16407934865217822003,12877111718516038960,15946011722994365618,5563268500105190621,16418780448722545515,1025655040445199536,3863491470734155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w354,w3,w4,w7,w2,w17,w27],[w23,w4,w2,w17,w344,w27,w122],[w3,w4,w2,w344,w546,w27,w122],[w87,w3,w4,w2,w344,w27,w122],[w547,w3,w4,w2,w17,w344,w27,w122],[w547,w3,w4,w2,w17,w27,w122],[w3,w4,w2,w96,w344,w27,w122],[w63,w3,w4,w2,w344,w27,w122],[w3,w4,w2,w17,w182,w344,w27,w122],[w3,w4,w2,w17,w182,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 466 [3110743491181073997,1038728853870038374,12820124363179845148,11592077673705354033,12789379618414261155,4268140799029113108,699405620414054758,7351564738938088961,2157643553764883259,5049069625779760587,5412537110471850779,804766936669948683,15119625400498719531,1382872331842729137,9064351024309220531,16191200471170091787,12757308768303362737,12804696758366920880,12804819041031336401,3526512783008067761,12948045400688866063,3523137847514222771,4265163056331666251,3110838415612097355,15194777712829655837,16951183744241152978,11212622828576289507,3692158116536050492,4340681948884180796,1948716183189179195,17344447511572712219,12876876880322176013,12804209497106198704,1206912888622486256,10579762294318041867,12876718305553617849,4264146966422925488,5484066471041239853,1282876200470698828,4254577394239853745,3101655501018987793,13020945233468310705,12745525540267168468,1662873997832755158,4547999816849758161,2161641921441537299,12916076005424045324,17490223504352484797,1238229256926669586,1418965089896346321,15987176233664126766,229695964]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w548,w3,w4,w2,w17,w27,w122],[w3,w4,w2,w17,w344,w103,w27],[w547,w3,w4,w2,w344,w27,w122],[w3,w4,w2,w182,w344,w27,w122],[w549,w3,w4,w2,w17,w27],[w524,w4,w2,w29,w27,w122],[w524,w549,w3,w4,w2,w27],[w23,w524,w4,w2,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 336 [15329885730527869377,3142558274452370609,9069367692134494539,15815848132913193293,14822720607976362433,7666872529604783633,7413752808600396046,3403960719524043281,8868408014507422718,6993704478140707306,13536727654199320342,9023918509399334075,13021230007019339211,4544470618614050994,12914555544228228547,15842313229769329460,809464013314227507,3178964364838818173,4549776861939614175,13672281127802886611,15553949532729553074,1494568826110783767,4748724594544202929,1036585384049435796,5773586402724665053,1970582252649820650,16262748603248476254,4496813501800521313,16590790326027815680,16263600094389890520,1054609833279626849,11665482632277386539,6981619424034088238,16581779802369942814,440794100414931026,1510]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w3,w4,w2,w17,w550,w27,w122],[w184,w4,w2,w17,w29,w27,w122],[w354,w184,w3,w4,w2,w17,w27],[w184,w3,w4,w2,w17,w103],[w14,w4,w2,w29,w546,w27,w122],[w87,w14,w4,w2,w29,w27,w122],[w131,w14,w4,w2,w17,w29,w27,w122],[w131,w14,w4,w2,w17,w27,w122],[w14,w4,w2,w96,w29,w27,w122],[w63,w14,w4,w2,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 480 [3248134467279256939,10097024945601195323,16090212604758018845,3119634575232185537,10127485165834611612,4256265908572696801,1246333666850450733,1274606732253444532,4268017677979292081,4467852428939629030,1567779438730655329,10716679691272853089,6995887590844192333,16085184356693664014,1277432477302977440,6998208160419701169,18003456161095425822,11734445088240761745,15955644769494761425,6481777880338657510,10518896791462474470,10520322948605128938,16116936736117408223,11725863500283554976,17404153896063770847,12340057266073164971,795917836698833987,12901542632349735729,12338520689024437048,827955394426646799,17992127595188105998,4157960512349473538,3678153835832671300,15037938052733090225,12948047094471045302,8623043586956135168,3995831087539648381,7407397996108487836,4022856259398744020,13889400096930153486,14712756225148391664,14144905667838939379,2297387021241929906,795954188125417662,8866192983222598415,795978183047064587,5863158820244622333,4290535236328691115,12732075563067050811,13170427197933278544,12329361663990672151,2831]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w14,w4,w2,w17,w185,w29,w27,w122],[w14,w4,w2,w17,w185,w27,w122],[w235,w14,w4,w2,w17,w27,w122],[w14,w4,w2,w17,w29,w103,w27],[w14,w4,w2,w17,w350,w27,w122],[w3,w551,w4,w2,w17,w27,w122],[w14,w147,w4,w2,w17,w27,w122],[w14,w3,w4,w224,w2,w17,w27],[w3,w4,w2,w17,w552,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 486 [2159428814058634071,12338468209852666844,16248231985884088439,16505148036302443856,6583103725967972304,18166953271202946591,12752682174857781471,14033669514314455823,2238635614874312217,6708024718611871518,11206751862760381559,5860605997962131611,15625715534100417301,1016320151866822936,7018122671123096262,17394684507560212059,17429772989130088793,1216553412496304653,1288871921497268070,1924460328574449766,1708406948670804299,2216247061005717845,14322240523574513323,2216019079425891862,13913417722238800247,1011959100520991609,9011996473315531675,16843659083187867919,12746233482199611824,15987178073991483856,1288227280749539511,1084816731930561291,16664220704812609713,12803928044141851056,11273486068758959377,10173832112058382236,849996202980270259,1083972303140392206,836504709189661491,3680937447036492699,1228088083972087004,3101620235752485852,3508597726856832732,8773259154322153651,13699806105343477515,12961908509264513840,13245853691451453920,797965268349032898,4254544006508915979,15190935163760586929,19232290888722]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w14,w4,w2,w17,w284,w27,w122],[w14,w3,w2,w17,w94,w27,w122],[w357,w14,w3,w4,w2,w17,w27],[w14,w3,w4,w2,w298,w17,w27],[w187,w3,w4,w2,w17,w103,w27],[w14,w4,w2,w17,w103,w27,w346],[w14,w3,w2,w17,w103,w27,w194],[w14,w3,w4,w2,w17,w103,w27,w186],[w14,w3,w4,w2,w103,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 431 [12745394416821682996,9050488218598814129,827830049331966731,12735248123177704459,12731982253471093683,12816975395130751408,5482063003663773885,16190652726977687884,795954188125845936,1382054303040999731,12758469804801711883,3525696032677631584,795748499829041963,12732159102962910004,1017181162135949744,1637143376286978315,1518092737673296235,12876092346742202709,3345547862086148370,14826928396092431436,18286206282469647556,7304220424473107741,6976602550720061230,14587430501289455046,8139905442341846477,9015633673108308714,7117496991710568412,3390768268476099622,14826673992684543486,3374828658385478397,13237698760597712322,16599391875954232774,10218156890640072627,15856694964734639068,3439549296345479455,15878815965941577166,17135868707715636444,14578113386318253779,16355138688890564845,13525670722241688940,7761562660306230779,3416926022417371615,1259778426091220846,15126967571866718635,14829152621888781764,15878484871422483965,18036841448175303247,15883031348594367561,16355472255114566684,11888881035684670812,14827151404192090703,15982942946674348493,296025550]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w14,w3,w4,w2,w27,w186],[w198,w14,w3,w4,w2,w103,w27],[w10,w4,w17,w29,w27,w122],[w131,w4,w15,w17,w27,w122],[w44,w4,w29,w27,w122],[w4,w21,w17,w29,w27,w122],[w4,w165,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 299 [15338632094373757153,5571323608880278404,15833173850547143839,16243101451020518612,12810120893145986736,5331629867508873910,2023482628028800785,15335226312230228193,1503573223110978324,13673452445105184641,12389926003921505211,16217141261260533983,3448653065036557760,4468415736349212188,8120888094913424903,806338810460955438,2504812963173965347,4265770597528758046,3668004860558324659,8991281755665439646,9093585328332148542,9070474828444454092,3324192116710773534,3678048918137874335,16328665838716643083,2729308782040453121,8174365518108602592,3678066522704765470,698924001425286923,1202754732067774382,8184995319]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w4,w15,w17,w185,w27,w122],[w4,w15,w17,w29,w103,w27],[w4,w138,w15,w17,w27,w122],[w138,w15,w17,w27,w122],[w4,w15,w17,w140,w27,w122],[w79,w4,w15,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 311 [18202313826086601447,13819787804573539227,8587239581750992505,16707543172894383729,13900252582314750226,16222402630507878610,15626585632038530080,7867250693597482182,2383003960452714786,1162227572902337978,15188355720204652833,64089322644099784,16400858821467767566,8300662088747870640,8551905823929203,7053532432861191683,1012940488418550574,16617100219631975091,6944657618912980993,11487190503346844462,15056062479538855528,364212793663921149,6773833857303994849,16244790693462040673,16096197536870641251,7079210699810824673,16290120056146814486,3320785765308046864,2450523217721315551,15843617284384]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w4,w15,w17,w414,w27,w122],[w354,w47,w4,w15,w17,w27],[w4,w15,w17,w350,w27,w122],[w44,w23,w4,w17,w27,w122],[w23,w4,w21,w17,w122],[w23,w4,w165,w17,w27],[w3,w4,w17,w553,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 270 [1851800446508597504,7926720177771767326,7197049326858690657,6800767932459061550,4472327321445088875,7018335441731871083,8278018699053375790,11186566670045994798,11240030277149179819,1217950447755006439,12544186591087084519,16158372212786651451,3314981409092862068,1009060384915060594,13813098588110041570,16291692148379596727,2161982714418422292,2286069056557425127,1006403552416760290,8350200886819088181,12825015866710091278,8869187928421021631,8975114672348856699,8979155644243227360,796576254776876156,9005928486387518259,129649402398]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w3,w4,w165,w17,w546,w27],[w3,w4,w224,w15,w17,w27],[w87,w3,w4,w165,w17,w27],[w3,w4,w554,w17,w27,w122],[w3,w4,w17,w555,w27,w122],[w44,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 354 [13819787804655346556,7161694771869326896,14537566544409369459,13242765124869258295,3509202082093056736,13813137556671535920,16360223607714399951,2205424860073244593,4157723923763141387,801132624867101454,819849402646200429,7413119935406018742,13141698012884962059,2159705478610497712,1011918467015510862,17553685274867469179,13819787804583670661,11184620541702116320,8970056701776245628,1233435526262127627,16947291817434545147,5620877166980937952,795866631364115580,13900294150659257212,797331446044864697,805623035387228702,12889354918180348446,16190968524226379264,8897759230435396401,11275742002182561315,135683082711431947,16289769062879519246,14407614777359476658,2287742497274663906,13814175798924540923,16256289434679081751,3793205169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w4,w17,w22,w27,w122],[w354,w3,w4,w21,w17,w27],[w190,w3,w4,w17,w27],[w3,w4,w165,w96,w17,w27],[w63,w3,w4,w165,w17,w27],[w357,w3,w4,w15,w17,w27],[w3,w4,w15,w298,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 334 [3316821823598951168,12891466742033932411,2587230987572340671,2860520299351014174,7740339631412882879,16216934553248773035,1216718340733671091,3509202075217762274,12757302730984198929,17014521184335814672,16081794965263221133,2285242240175312081,16363749746130254843,13189742271685639875,1432345940998884208,827548655829890993,13236936047213396147,4470667848870529847,795745680898095889,6994284495154231217,12745604992198579990,16694868767607454777,7724270457682190512,1709029268872301342,13813454510422715441,1228094066550078256,796709471451708283,12818190604656119675,13117684651630922496,5623716037349555728,12767154218022777825,1635206092162512352,495710724243398251,5628005392780759057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w3,w4,w349,w17,w103,w27],[w3,w4,w15,w17,w103,w27,w186],[w556,w3,w4,w15,w17,w103,w27],[w4,w46,w2,w17,w29,w27,w122],[w557,w3,w4,w2,w17,w27,w122],[w4,w2,w325,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 381 [2157833755271683874,6554111851150566141,18095378432893533474,18099048792931970299,2464891763005173627,17703406572667462111,1234535851297451021,7786197619999645628,13168908000989335775,16075834772606596806,2250970748085343440,7852955097528864248,4399438054501240059,1707562615124660767,8138252653109109115,10199922764515697004,8139991536578396086,2861951230639143931,14037965328643659535,13098357841542890950,17879087072612716054,16222524138597052784,12817269892984828149,12948887014619351224,1961513023030473736,7361333013859779047,12713669925830429442,14602688695822748424,12876039655559208226,12813260676859736530,15191970546439205336,2200920797299915218,10087214473517590707,10055187608964217011,15616429451352533171,12919482300860251099,12721277024553088180,3548483762615005192,626247236044579483,12745339837822666510,12745251825469492744,16694313815908673715,33173821926945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w23,w4,w2,w17,w325,w27,w122],[w3,w4,w2,w325,w546,w27,w122],[w87,w3,w4,w2,w325,w27,w122],[w558,w3,w4,w2,w17,w27,w122],[w3,w4,w2,w96,w325,w27,w122],[w63,w3,w4,w2,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 454 [16651901775450767119,10055142275360968883,699404520823495440,4252445576565656334,12721271124507736240,3324185390629391880,1325791888813419297,3510502861103107634,13382926604031979644,3533930749842543421,804792703253787547,3160152762699942699,17514249959435345181,15793081187682161456,804790491073638576,18161657386170551051,13884854984334422283,13970363098532003549,4447780822580246479,1950607960994290955,1094653649871768347,10032678065084281107,10060087789177531275,15208141280483470236,14834257611545829041,3596321314952657075,3668379308685725323,13309134753797761854,1293598213602325464,14110678972429536139,824276577307259699,12760862342220548871,16071993240744312253,13025747932979870945,804749237962877757,12805053917749545739,12767444293584489232,797340271783030960,10579763518648674827,1390225832662797849,12876085010300480299,12732470762111808210,13030797915986807568,12757426069134445334,14177825384148939031,16220641048093638068,15072786118775786931,72082]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w354,w3,w4,w2,w325,w27],[w3,w4,w2,w17,w218,w27,w122],[w3,w4,w2,w17,w325,w103,w27],[w23,w4,w2,w325,w27,w122],[w3,w4,w2,w325,w103,w27],[w559,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 383 [11867845159156861730,12312184058206796331,2173724914921196509,16891715919333270186,15488744757184932529,5409187826042712810,13308451956506279695,12793446403601953720,15695375154220693693,10055163293820116657,10059963028020443313,12793346352565136284,13670879740021635256,1346907430309769944,15981226348455714606,2423678705199861213,1324307596620931754,3177871870836680230,2224448176739631517,7669297144939851535,3103747787505171226,17082622796923775514,13528182029075353931,17363481721016491467,16288958994014142695,12763133074129755649,16180076701154287145,3390979767606042656,16289135753511767870,15861376272747393274,15198132591503613677,14903794540213840814,15068725270378430173,13447999812739927726,15770777562199532210,2371755028537825965,2180271844585284974,33102754356138]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w354,w3,w560,w4,w2,w27],[w3,w560,w4,w2,w103,w27],[w355,w4,w2,w17,w29,w27,w122],[w23,w355,w4,w2,w17,w122],[w3,w4,w2,w17,w561,w27,w122],[w3,w355,w4,w2,w96,w17,w122],[w3,w355,w4,w2,w17,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 421 [11725700287649718754,1054592584063986446,12748032112689107682,2675734809277276641,12258329665145580110,16888036514370752165,12262072415609534593,10032617592549927467,13308448315063732400,172860828251027377,12721263757711412107,12684582828487700488,18311057127860470280,14988578733045164663,31649305277419522,626246769992147431,10019948291632595083,135705821419931824,2162341385953381134,1047951029489284066,10022529467021449393,12815213435382445745,12793472126329729492,13020672580690030824,14463505414291503554,3319408805711231176,15072750992821930827,8867047522042757810,8175924146439771407,15081865818149047665,3179005611445260980,1348483688108634619,15856637415830839595,2670391016504235217,2458589161161140750,14965711070061195743,3309489300192448760,12527503355114332890,18099117042976221917,15757478131614539697,15107935929952313006,3706527454]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w131,w12,w4,w2,w17,w27,w122],[w12,w4,w2,w96,w29,w27,w122],[w63,w12,w4,w2,w29,w27,w122],[w12,w4,w2,w17,w185,w27,w122],[w12,w4,w2,w17,w29,w103,w27],[w12,w4,w2,w17,w350,w27,w122],[w12,w3,w4,w224,w2,w17,w27],[w12,w3,w2,w17,w94,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 485 [11284964864030099255,8534261592542398915,9747899278200894579,13381570054828358855,10173929786864062009,10019150470021134547,1980311817239104267,12956027039350346011,16191403880022215472,15050766830878044865,2246282536256843964,13308332247238806366,7729415058093718288,7812431966845252017,1015482253553615132,8679218701437415788,8176099833801545585,18311057154795600727,14535844022446945719,15625715662156930546,1856267829816081944,10168125031945677854,16241800054628922289,2157543520153118928,6568417739481096894,2157543445528255986,2093941609860239887,1302146883997799021,17757360037268890130,8419310254058291707,8598910272487780728,12763138428526228849,15623215443296037657,12325804558384827928,2216300552206856604,7366546601320870285,11182705275382205201,17080916552193924249,11183305737782364939,807159256855583708,13673122750246273803,797665660115512770,17346090812381913265,4842525302293515805,836382662306612417,1239346466930793230,12911272514225770395,797404362806463248,4454]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w357,w12,w3,w4,w2,w17,w27],[w12,w3,w4,w2,w298,w17,w27],[w3,w167,w4,w2,w17,w103,w27],[w12,w4,w2,w17,w103,w27,w346],[w12,w3,w2,w17,w103,w27,w194],[w12,w3,w4,w2,w17,w103,w27,w186],[w12,w3,w4,w2,w103,w27,w186],[w12,w3,w4,w2,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 493 [12879664977947773404,1204270633542791346,13956863895592284337,6129875940265611453,12901417862930939329,7731978043954762208,11463549560402024120,13029312906193621274,2022428568806305302,7380857393991719979,8008077152125772203,18285215859312044590,11474569648460063417,13595741261080151004,17428680959211251642,8139991613232238024,8060560009047425738,13901047420772083454,15496792245023787693,7363062880813768132,17081638402256678610,14046143567647269613,15198845878884818381,16055947101774994478,13674817164051796526,18116325873459576262,14830035667116678395,15914611383247592333,15979023050482512351,14969348179592335070,14034850097439887285,14906583735462643148,15054910336770703069,13104609972969258934,17125987536500145078,15894036705584151537,8910295915143699693,15914751102748306193,13505094323131898987,6608430866993306811,15856817895291874780,6637678888075914733,14320819847486160321,18288798978286785269,3448873938462956690,2144026632522698233,17139835884277616092,7731954361535917276,1519602812096788494,13455553605611607733,1501582599130572475,1282899974168831665,13167873376724567249,13453607652119984826,469589019437846]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w198,w12,w3,w4,w2,w103,w27],[w4,w46,w17,w29,w27,w122],[w79,w4,w46,w17,w27,w122],[w3,w4,w17,w562,w27,w122],[w557,w3,w4,w17,w27,w122],[w12,w3,w4,w96,w325,w27,w122],[w12,w3,w4,w17,w218,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 442 [7772155317217778709,13528182008706947089,1008474109640777163,13915504651951430798,18285052152644426781,2175485038648615362,13970799105039839975,13035540804918807359,14972701570016202696,7725559083674677807,8802886797927821859,13740729223694396525,15128400886584004110,4594586152103184896,13021006806956849587,3738584226542958772,10024499433051698027,11254085673865177995,10055301217247829643,10030839351934356379,16951183870419766251,3797461600526093195,2200919013502847819,8410247501738425660,10030277999736343435,13669239319677520654,5443597676111118008,15057982490084608843,10087214943578131452,4518213456720297020,12919649702084785131,18281434438766900404,14055183847368965328,12880030549165160114,1635000972020855478,200048198167212737,3200664536427296439,3718843664209570667,2157481974779767692,10046453777628519599,10055157766096859531,1047979077585832779,10020765042379632939,7749405830369995534,10048578275604118411,8978907083739720555,3138018466782186395,15891948604157094763,1814879334]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w12,w3,w4,w17,w325,w103,w27],[w12,w3,w4,w325,w103,w27],[w4,w325,w29,w27,w122],[w47,w4,w17,w325,w27,w122],[w23,w4,w17,w325,w27,w122],[w87,w3,w4,w17,w325,w27,w122],[w558,w3,w4,w17,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 415 [12596918553450225962,17144546388048801185,12764923328540500588,14324216219326112359,14600923840589575894,14320825311103474365,14830035667081808066,17090775888583702450,13992356297273175466,3197044268764835362,10132497651109469933,10155015649246354828,8410675390316211596,11178774971975203870,2471221977118605431,15812739620390434699,16208719000714226303,32616511235732659,2094010462561700362,135719391042809483,12962187594899190030,16352839498994544888,10042592535122081649,13817459453211836903,11208223123174313929,16184568154214759579,7718643555041742608,7812456223764057963,1639924957606284066,12732532666319925424,12757308785281777600,13686966874431987888,795812271039408953,795971218213571452,5407479210198741171,77895661759279371,5407569206714240627,1853429141777157675,13166758110614368961,10055186568080306408,5475404747421485899,13671162321285198622,15614769034056353972,987071942840137907]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w558,w3,w4,w17,w27,w122],[w3,w4,w96,w17,w325,w27,w122],[w3,w4,w96,w325,w27,w122],[w63,w3,w4,w325,w27,w122],[w3,w4,w17,w218,w325,w27,w122],[w3,w4,w17,w218,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 435 [1048190322652689291,16947807027344618675,2228027531266309438,13309461504269216651,10059911870824680244,5421968897329568764,16999750160503586483,5419154074542980787,3683447778937877683,813756733519760240,1012037829708696395,3678045834548308753,12757339070326846219,795748127406406304,1490995700814623921,1093513751901064155,14925763887560854335,3200734745907130547,15810850699001011983,12901682857735056142,16340144884097952820,2279026861399558929,5466045977973616885,13020452970107567887,12775387332080875284,12766320319879969812,2191874555776856308,1110997448598667023,13971492869893435679,12760022320537583890,7718533908332917732,8174186754057407371,5443597479347423408,3800210752047647627,805171866015216539,3119634493866049295,10024365041124346699,16767198881525717774,10077913542297173424,5443563257316970347,16107993887041882955,7749321735445852162,1638668964386619151,3229346812585622799,17492283106656063467,5409584775480204240,5410143988349604139,15789670806719499915,18378979170417041371,8338125296]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w563,w3,w4,w17,w27,w122],[w3,w4,w17,w325,w103,w27],[w3,w4,w564,w17,w27,w122],[w3,w4,w17,w378,w27,w122],[w565,w3,w4,w96,w17,w27,w122],[w565,w3,w4,w17,w103,w27],[w12,w3,w560,w4,w96,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 400 [1048103461450419851,13767376016272952299,12891754837837722344,16768793366039488692,3175367663341604624,1142589482741079771,1094110191573261087,15792575622655190735,2508185799463346881,2238059032711864301,1142748620927334082,15263488259515027229,13974934819001397966,1514018556724572402,1084838710026306271,16130748017093246687,17365230485180053506,8349802216563802346,3797432661042689504,4516757156266783563,17004724904646980787,4408642175210088990,16174643370720756202,11239881536310257524,11176159650139340011,1780242689658317467,16865465065161168049,813800280197866180,12775324494494744335,13186733707094080948,12732574162878533808,1206343066719226672,3360770139121322763,3192675015651664735,16297451925356555298,14544055871326589637,13968783793997027805,17345245287792909853,3101620644568837104,8073554502700174859,12732433379567102737,16192612954774417586,12748013837378171697,18800064]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w12,w3,w560,w4,w17,w103,w27],[w12,w3,w560,w4,w103,w27],[w3,w4,w17,w566,w27,w122],[w12,w3,w355,w4,w96,w17,w122],[w12,w3,w355,w4,w17,w103],[w355,w4,w17,w29,w27,w122],[w79,w355,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 373 [12596865776765311530,7089441132671331598,2516700901386626754,7776891557593403313,14321754367737977873,13673234952481067286,3020487815074553366,6786593557339582162,15859072946667442476,1863873277399785835,16174464786511079889,1030194102252527732,2209491842371871921,4513927210988539435,1103004452771532619,13029677559684603567,5578575475850143410,12877692281662830263,14972429058266542774,15897757222655408335,17125673216261122923,16928237902753361322,2504813021963824672,16057259904215477550,7668126921905854670,14906595662719535578,13382930893067181517,1493141973349943736,12695076363187419319,14044228914099530786,1011535509638422466,3036243276957098721,10037961908518923386,16173517802826809568,12727348524692263412,1048014001580144824,1111100278221709536,16293480164972637213,31642100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w23,w355,w4,w17,w122],[w3,w4,w17,w561,w27,w122],[w354,w3,w355,w4,w17,w27],[w131,w12,w4,w17,w27,w122],[w12,w4,w96,w17,w29,w27,w122],[w12,w4,w17,w185,w27,w122],[w12,w4,w17,w29,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 429 [10059787515057340535,3180257310310894588,7825887245830495228,10046241640326833842,12775457923472780076,1353526789253936312,15819856225713744779,11379239783486501227,1351377353868811537,1237165308485126926,3232210468718979915,10262332351096667569,17777591652592300266,1327272494419337075,15137279111491952907,16056703564582644500,1636690190991584020,16660910561721130783,14537552784577526837,4503238436844233711,11183402345952634699,14095136809784917955,12928487301968574911,14730585593674033974,49803676003905587,827267099684203275,12912021096167575822,13627728705505603760,12757408066264501008,14371292928546353376,8164599453232873074,2290556829545475214,12825296933104622588,12798100512991583001,7715065358417859510,10189625882883856049,2417637561436529350,15793116907281984621,12832920426054888063,6697629090828175581,7812638019687289538,15186919527998346961,7410340503281390278,14470841726620057870,10164954403817321154,58924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w12,w4,w138,w17,w27,w122],[w12,w138,w17,w27,w122],[w12,w4,w17,w140,w27,w122],[w79,w87,w12,w4,w17,w27,w122],[w79,w12,w4,w96,w17,w27,w122],[w79,w12,w4,w17,w103,w27],[w12,w4,w17,w414,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 377 [5426278372256690656,18429589747742721760,11184337571465207761,16617045864362914499,11184542038160636981,7400376483348126508,5421787150509550638,2292881857700558560,3214211805554850237,7722665251282478747,16199993225587061478,3313839320708547763,15057423327277868752,3214212226814431473,7715200716837559583,2190632979780823831,16603917307825491515,11185165422729150402,12731794258463030323,795783291644983480,12746887937471351804,1228932509530387904,4157157476582255771,3311107846221925227,1228193160302900001,795079641507523436,12758892034445979824,12901417871395810070,12731970113030000864,17492234005218637488,17863126558928266969,3293225143876636625,1089061105400209262,15056313940478183117,13966210833717472348,7053020251854810614,5621816919518347278,12802514467685166593,13912403985554848438,7714123832108981858,3192603170282320358,486]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w354,w12,w47,w4,w17,w27],[w12,w4,w17,w350,w27,w122],[w567,w3,w4,w17,w27,w122],[w12,w3,w4,w224,w17,w27],[w12,w3,w4,w96,w17,w361,w27,w122],[w3,w4,w96,w17,w361,w27,w122],[w3,w4,w17,w361,w27,w122],[w568,w3,w4,w96,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 446 [16590815786876428770,8356067031754651312,7716557211321640486,8583332158120259947,17502985858477620511,18206835017777342417,13382933074572394433,11240029271564037622,7714135230997044220,1241704506821360305,7830465311859751851,13384945145180134687,13308340028081486280,13382649361783632568,12819700525959852776,12891748240767695024,4593866133512698041,4159553209979944899,7740292550884039532,1645715112556456715,11186582753245335051,13686966601969790254,3659650858413504953,12734410434052038299,11173761194907201769,3678204409805386651,13176519587714503435,797338167791504832,15063398295318606001,15475134407454013108,822763672393201342,12745390014611460831,15050903570713993399,1011918143560560824,13749690601082399595,795748316625236208,13308441598119471889,207036987487285496,16767105650755418303,16108122359204460992,1095448866559932624,14063669881730543805,3137613847037996342,10046135948155072779,2201047653807603471,795763910259970029,13767235142417083187,8084924963258175664,7714959780414686987,1216168759403940716,76755468120009227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w12,w4,w96,w17,w284,w27,w122],[w358,w12,w4,w96,w17,w27,w122],[w357,w12,w3,w4,w96,w17,w27],[w357,w12,w3,w4,w17,w27],[w12,w3,w4,w298,w17,w27],[w569,w3,w4,w17,w103,w27],[w12,w3,w4,w17,w103,w27,w570],[w12,w3,w167,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 444 [8122137671670085427,13236273586866187019,3678152727876145376,12949732257637272331,12758147353065360144,3508498821102506160,7812638192715216563,17343374296956317747,1499998502008064802,12901417871403515423,12731970113030000864,819856089931706640,16072182605902713099,13885055245338327793,3508501131432080838,3376585962773614091,8355111849863487324,13673129526429791196,14903271034109292822,15919393301337017149,3874999432362661695,13913659238344584203,17434299521303278582,16623171513760133387,4569863992101464848,16624227883746864631,7715075140038126353,12786844277590138731,7399961680657979062,7715065357662885483,5668926780963988138,6265609759462593247,3183520203844562090,11325513062859014626,11366132654214573164,7740769038523723148,12018076344521574703,15870314409075069470,2505531761318875370,14006969868723429932,13174961605921892285,13973857958494191327,14567639176823840429,12599575161782070701,14010375935177186318,15862289365354046157,2287202849853071916,7885200884087512172,11197548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w3,w167,w4,w17,w103,w27],[w12,w4,w17,w103,w27,w346],[w571,w12,w4,w17,w103,w27],[w12,w3,w4,w311,w17,w103,w27],[w12,w3,w4,w17,w103,w27,w186],[w198,w12,w3,w4,w17,w103,w27],[w556,w12,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 484 [3398563989522924994,14875159149245086665,2505710992299600930,10588528070378859612,16641577071196384444,18144175231571143868,9236315222034027053,3229347895363675423,16641577753661877436,14496967335726754860,15136227190144558843,5908404758660260558,13991800224656315074,17090070020116116173,8902820566392558317,7812668527655176402,7885007846745431149,6669035608858258732,14320819335003429932,14470849373183067842,2514853185028772341,7116503600840715366,5905312503016073774,14776190482896844514,14829525833347813618,14335202998246113234,18301946079338255613,2146771083146979631,13550801046282117855,1789720096140956092,18091484015811237420,7772102583762680685,16274902850092493841,207125920656264688,14318850553591815605,7829842126097388278,17781657046742839002,1359924756699971085,7734077793432417991,7405655481997773103,17436020148615335821,13172949611533499823,7772275204954003167,6995997658389596463,1252614218824791675,7925040193236440746,7473642679135248305,6930461405862633233,17433976292263931665,5716467395346898719,15856645556544671253,18287936982216698897,15892407647860326445,18148622681776126822,16101492098532756751,14829717839636668128,14685612478310368957,13674554396326678765,14323072708290985414,1675185120343979005,1915133457325227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w3,w4,w572,w17,w27,w122],[w3,w573,w4,w17,w27,w122],[w68,w4,w17,w29,w27,w122],[w68,w23,w4,w17,w27,w122],[w68,w3,w4,w17,w103,w27],[w574,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 247 [702572278766584032,6791677491846438976,828860914781668330,16442263057798838814,11241156194245029537,801259606950937344,13086433321232151307,16537831333611610338,2208352811998322341,6188072194861302784,16407148347433006054,7290874682467803568,16175573098533412894,12962835834381665877,7054077814330253539,8880720965439677742,16868843364146131690,9432119152004851284,6797820458931774750,3110617413397808358,2187541447894049058,2730604314607243238,777380434]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w23,w575,w4,w2,w17,w27],[w575,w3,w4,w40,w17,w27],[w99,w575,w3,w4,w17,w27],[w576,w4,w2,w17,w29,w27,w122],[w576,w4,w2,w17,w27,w122],[w577,w3,w4,w17,w27,w122],[w390,w70,w3,w4,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 268 [4259930335243829734,16597565001452348942,6774821619532595201,11395990202336805605,13709204106611007016,2356475649627043851,16505141988110360683,16307783095323610627,792827178569281025,4630234909877973472,5971904007935255671,8463701189743501408,12745199041131205094,12745257322360493027,6773888845334069729,12891024085485641829,1011551367570810209,813397383152054315,12990395061493944,2730340295379267076,4662384672693675038,16190972873160461067,868711554004595781,16437729084315264107,16005]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w70,w3,w4,w254,w17,w27],[w578,w3,w4,w17,w27,w122],[w70,w3,w4,w17,w126,w27],[w3,w579,w4,w17,w27,w122],[w70,w3,w4,w281,w17,w27],[w3,w4,w2,w17,w27,w580]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 297 [3526567207811412194,2480283956993573346,16299126346086408715,12906765806128210102,16216911871172353584,4485756794551001267,12829387430113090560,6187975772456627750,16263028348993778144,2525996800311353938,11703565833935682574,2381884893591989026,4121331435700412978,702565807285330526,16165073084069448128,14239349640644309169,2356475704591429721,2692626895151162731,13745516560152493605,12745762137873063462,7935543626046705191,801131329579851313,792882032870681611,2190278176514008606,16983889490824013858,2500108182905753121,2187548429641261746,1842769366]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w70,w3,w4,w2,w27,w186],[w4,w138,w2,w17,w29,w27,w122],[w138,w2,w17,w29,w27,w122],[w4,w225,w17,w29,w27,w122],[w4,w2,w17,w140,w29,w27,w122],[w79,w87,w4,w2,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 341 [1289578591509891925,16221549932709614053,2184782511328876210,12818684992896782824,12967061660304147379,9577831625907287524,1964097250409965188,5148770077871928503,3315777315242777415,16746137390727487539,4557889847949794913,4950782067190326459,337772062016285726,4268966839063366478,16761540958079976462,2191602511694312625,5418027373434022656,17434300238477439819,13177661017104974310,16577944889392316010,16594439791621043377,5208501487907515892,1224991291525321704,8438466656596284896,8463701132536265531,6102912112132823895,18011673808777126623,795745447403277158,1946711283329600331,1966695349546093323,9192322816783634869,795810370937359947,5849365154635]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w79,w131,w4,w2,w17,w27,w122],[w79,w4,w2,w96,w29,w27,w122],[w79,w4,w2,w17,w185,w27,w122],[w79,w4,w2,w17,w29,w103,w27],[w79,w4,w40,w29,w27,w122],[w79,w131,w4,w2,w29,w27,w122],[w79,w99,w4,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 395 [4734474096525685819,17531156762003719348,536456954067268141,16407934712154218675,16432621344330881856,878416885689093252,13020100796518975620,4734490013929157808,121750138204209588,1988714217452997403,6168055269033319243,1491501947890402488,13050089575982834399,2512820248715678641,1754231530420561342,12694522210044695733,4272573659005392208,7329455952780047643,11686269726594323894,15145027642126141542,18011414801713685942,15803738374652069160,6581181966142477282,459900555508995509,9548945447277429950,8614132028527915490,12865389452329782027,16333298742383914792,5411984571516199618,831771385372374046,7393780657869291772,11212832836291439612,14387834962792474620,10019205174772216512,8122113334688025499,6028977067681439883,4552623231717204613,7723]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w79,w4,w2,w185,w29,w27,w122],[w79,w4,w2,w29,w103,w27],[w526,w4,w17,w29,w27,w122],[w391,w4,w2,w17,w29,w27],[w88,w4,w200,w17,w29,w27],[w581,w4,w17,w29,w27,w122],[w47,w4,w17,w29,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 318 [13075387034619289163,13225300359800075444,793408190473243065,8479111579502907879,14246985103852362510,2485535912832645330,14437276829653983788,3292741829387351429,13093594964404391774,288246240508038581,2513103014577838910,2514185554337471259,8463356970360954942,2370182314594591262,16534796767683568281,16649274841403376675,8222195371929120322,5972249084187464306,15268959770033383255,16361176782663134877,21975840361401863,7452902396292948123,14640299878863130942,1217011926460075564,7119259805100926494,1946966846345718862,5777145254311034960,11387505107206348832,16080301832820733877,38937394]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w4,w2,w350,w29,w27,w122],[w23,w4,w200,w17,w29,w27],[w23,w4,w2,w17,w185,w122],[w3,w4,w254,w17,w29,w27],[w131,w3,w2,w17,w546,w27,w122],[w3,w4,w200,w29,w546,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 420 [13279790981147306776,11206566130629899444,4545230758602689355,12327955112032671067,13021407028372257623,13179700709919405492,17056199817123181557,1858597880123875376,64740287996998033,1066222586482311454,16171601151308844027,1138226660834185470,12686494787532036857,5426399114224434364,8482374664735347687,9622039258078058510,9635622709764480923,12880799982460540315,1942796226035126988,13072638219376178609,9452482453213764438,4157556496880393051,3006635241916558627,13992133234070266034,802374355856204050,3527422053654399795,13455261148342643611,14535854579179575728,796616888163682003,12356496052346097841,15119792440861648027,1094643835554879345,8278824794938158643,3333541186584736884,16432524822128411448,15219025174746893440,12370040304898987716,2025554151454593846,1097384910549795267,7869709517921042883,14606048925948095260,12370090079129713329,1097384943341997878,480983737]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w3,w4,w224,w2,w17,w29,w27],[w41,w87,w3,w4,w29,w27,w122],[w87,w3,w4,w200,w17,w29,w27],[w354,w87,w3,w4,w2,w29,w27],[w87,w3,w4,w200,w29,w27],[w131,w3,w4,w200,w17,w29,w27],[w131,w3,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 432 [11172193922680000996,5828145547392523035,4832154657350371614,11038596582765269001,836432777864485717,12803930437694724949,1016408037410718176,13050168332701145856,1953205744599502369,10706479377385689573,258510150522463577,13900642384455004617,2021613494303556337,4121287420985252124,17422935131232481737,2070971665148404528,18091401233453620413,12974476561437397499,4735079474126851984,12993363766024015387,6132525464474553926,5814346423419056911,3920051558788744853,3665668373567052828,7897113754320268698,3611636333624226193,2445710913199731484,3585181098756480017,3950152818207343375,1220970033745959183,7859327883293957148,13454050410913733649,7045439161583258378,12939106809767998358,2242296404490534076,3952667107094752434,7895088025591065547,2058422870220951243,12804859970106210575,3580363577623845697,9779488509399198147,3811289140906732044,16437589015205984055,3665662037088013442,557883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w41,w131,w3,w4,w17,w27,w122],[w131,w3,w4,w200,w17,w27],[w354,w131,w3,w4,w2,w17,w27],[w3,w4,w17,w185,w48,w27,w122],[w3,w4,w17,w29,w248,w27,w122],[w3,w4,w17,w29,w126,w27],[w3,w4,w17,w29,w48,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 488 [3509065739355257899,3513797494284171123,4949528232284864516,12253317909305819163,873281494344053772,4361807449875866654,7149812196842732726,2250693640817680075,1096129949996334257,14734437108283405251,12955505707493570831,12915392512781253820,13604443321651114444,14632743922733125884,14068278710184909875,1221543197583577331,4111523662497128395,4674957840507585308,13132744678376213555,7357661453711260228,7718664289640601627,1031861119022827588,5772297165109245259,9020242860352935195,13281370698156455605,13900854022158424833,1537340068690865170,6561270888679824149,8146541914663237763,6587455443263648113,627554020542151710,6137017037818434896,5814681158210489979,15214761414032684465,2491092266003670711,12856507941396237131,15069346937371539421,14072424457556956855,1430805148634838199,1808514433314599411,16090130987497544523,18281435488453336114,13052876379007947196,2187390529147309661,2173075781789397477,13050969556447361809,2473903073583519671]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w3,w4,w17,w402,w29,w27,w122],[w41,w3,w4,w96,w29,w27,w122],[w41,w3,w4,w17,w185,w27,w122],[w41,w3,w4,w17,w29,w103,w27],[w3,w4,w281,w17,w29,w27],[w112,w3,w4,w17,w29,w27],[w3,w4,w200,w96,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 424 [12684118971530620976,3509183857810231408,8896591732192335134,2700887994193197511,10427998844031750826,16262527948524887625,5411994261076385360,8148517608953619739,8869754481999443735,9321133279474830123,13042905123494421790,5206695217113808465,5428444281520109656,1216634966469420469,3061060872186288930,5972479552061051434,18111316415140442706,16550980810170535864,3686146877737892689,802341882564769746,1116085189079862050,14054383188440715065,4111664378624932535,14898112878333202225,18090832898049309368,796610382377710381,8869753227341402289,14631925873906356139,18090697807885021438,13925939063116465197,1153271188217006286,13334896545541190368,1218522748306914495,3312695622714298609,13334903074082852644,7044125942029680887,13912439399504071529,2018144329504340273,2057050520085973392,1868028056711522577,1629857366425]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w3,w4,w200,w96,w29,w27],[w63,w3,w4,w200,w29,w27],[w3,w4,w200,w17,w185,w29,w27],[w3,w4,w200,w17,w185,w27],[w235,w3,w4,w200,w17,w27],[w3,w2,w17,w29,w94,w27,w122],[w203,w3,w4,w2,w17,w29,w27,w122],[w357,w3,w4,w2,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 480 [2047201505448827955,10444951522522339052,15651930233904247343,10444713474078655286,14898522876204229369,13915773406225900273,12788843119535460846,1924745317176750535,2065775755045677933,2023911849928518321,2048271879717701903,14902060554844708588,14968481644003901921,12811261860759310577,1279531097989956042,2218904602117521787,1808596254875589809,7869708038296444686,15481422562030843603,10445515154820742326,14309784265398829791,13964178898612382830,13452756835450204433,1138263689896316092,2067767728428334265,14657263430614830257,2067593127783391691,17946786356802866123,1279516849204694818,1094639593223944463,13947921889206669545,3399033694727119601,14637528023319651058,10444463176904808719,1256160910746655951,18064185559036465436,3529903718106385200,3155839902622100395,18210603936223382443,14632665415524731681,17414200494811845151,14635217449120502160,795762852149006606,11048812225645714203,11048770293870562075,5887642056865323803,14178822858071980315,12949946476202682708,1966783358022925056,16810613512333904667,4923875378778931264,1016507412396121611,1969513445145556053,48569180]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w63,w3,w4,w2,w96,w29,w122],[w354,w3,w4,w2,w96,w29,w27],[w358,w4,w2,w96,w29,w27,w122],[w3,w2,w96,w29,w94,w27,w122],[w3,w2,w29,w94,w27,w122],[w3,w4,w96,w29,w95,w27,w122],[w56,w3,w4,w96,w29,w27,w122],[w203,w3,w4,w2,w96,w29,w27,w122],[w203,w3,w4,w2,w29,w27,w122],[w357,w3,w4,w2,w96,w29,w27],[w63,w3,w4,w2,w17,w185,w122],[w63,w3,w4,w2,w185,w29,w122],[w3,w4,w2,w298,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 480 [12731874345674191077,13012241559569666529,1988652118343922097,1988633092467399499,7399942727679914207,811803817357194779,12988633230723470603,4735980657773297840,121750138204209588,13050302640209726235,11176539044695086689,795760104246745900,12978015248241593115,4677303002212146001,13382922040835694491,13067674022533415137,12731870664463931833,15039015879067087033,13025707113563863446,9535416866780591449,1964793562013255316,795759564272929563,12804933166523783509,3312691753177010608,11028043468676766036,10759576354690281540,12836697013773146953,13961109099224078263,17635760533160317170,12948904280586125341,12804209488667718577,5886695987778839475,17203944887658139605,810905210007330289,12805354095570721689,4818599860557323073,16538721368610329014,12746644338846291216,6103902615205125765,9746598308190509918,1280624403157424219,11177465562447262417,9563628355631950667,3200892814807972536,12326665177387468844,9825547435549334747,16730402803596833249,13065762094679199745,15956]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w354,w3,w4,w2,w17,w185,w27],[w3,w2,w17,w29,w130,w27,w122],[w3,w2,w17,w185,w130,w27,w122],[w3,w2,w17,w130,w27,w122],[w100,w4,w2,w17,w29,w103,w27],[w104,w4,w2,w17,w29,w103,w27],[w3,w4,w133,w17,w29,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 447 [6167282034518003291,13138782881454785883,9443884963698383713,5860603275044553487,15861103166572574235,12882717289555205019,17703895717362906841,7885007091656268680,13174949493820994415,14535044233876246201,9812424356906035635,3207339089431702572,3232728231386586011,14256302555750023903,16081426478872577490,14082618358875683906,2128071140800590050,12881354649862380443,17785496487001962937,2159957443130548022,13608110623729354783,7912151132219903630,373228894720836319,13742124964683044312,1224088324790863326,2679067643226444511,4984907899832548568,9499550925963117288,16050217528176398008,9683520302222183644,13143002205925746280,16094569527230420581,3467194477509266160,2716517059053489755,7375504369778819628,5601276231901076315,3237229150572272475,14204661986371360812,6609970728956261810,14035141490042583899,13319630874381182386,12881902104158851557,2958625698488235451,3324431552587114767,6566817484593299745,13335153059866980882,6598039423052386559,3038959060672784655,12764027137157108266,17705993054266181045,13525921920974558509,13095541638694679995,36026295]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w199,w3,w4,w17,w29,w103,w27],[w3,w4,w2,w29,w103,w27,w186],[w3,w4,w2,w29,w27,w186],[w198,w3,w4,w2,w29,w103,w27],[w3,w4,w2,w17,w129,w29,w103,w27],[w3,w4,w2,w17,w129,w103,w27],[w582,w3,w4,w2,w17,w103,w27],[w4,w254,w17,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 447 [2167012979741854993,8875624098535527135,1006588662246414257,14921008864935600079,13605288579744599578,12838901478659046607,1709029591160150805,5572637129967634466,13118523281229172059,11172859595414068069,17706377883343185336,2043257770074741517,16072885193838106033,13527506876894657618,6150592571589245787,5829271686203422299,6535033914127726725,5425548284834704142,13297643264246766427,9608600289237566644,5425449603498214840,12775387966135714017,5412861318829656853,6578434948774714142,13068335982952469941,9607785170419090613,5971591884451633950,6177737702970315032,6581542859326642462,5971734008572685356,15878440748831339881,6583097658050347487,13673181035782036310,16130835365659473333,13899713551515569746,14391916008839181757,3311761766532032445,6258989027347553189,13095714410727171419,6579791996876340677,14114090875971456030,13239395134145348813,13674544515629440167,6583010918608421877,15052645992206588892,13971780907727959478,12941992816828016061,13381298038336860345,7857562726000439614,7859222224118328235,797331400313977103,2550502198932161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w4,w2,w583,w29,w27,w122],[w4,w584,w2,w29,w27,w122],[w16,w4,w583,w29,w27,w122],[w16,w4,w584,w29,w27,w122],[w131,w2,w17,w546,w27,w122],[w82,w4,w17,w29,w27,w122],[w585,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 301 [3761424058962281216,3666003627025318723,12745251945527128800,9804650800555892275,12817826309776493387,279924943955689953,12682666644585972144,5972404578527043072,3315544345392710114,3761424069914796035,16293517540081222467,3183527868533754289,3882155672535564770,2179988777276285664,3328690651372880354,2198007800264344811,16360502365354466828,16158919758480727617,12839205489085383090,2169343046766707169,5436375070823829986,12684865404056899131,2184493981205049777,12988860828827817577,12732153010708169908,10759298197976298673,6133500157703270841]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w4,w224,w2,w17,w29,w27],[w41,w87,w4,w29,w27,w122],[w586,w4,w17,w29,w27,w122],[w131,w4,w213,w2,w17,w27,w122],[w131,w4,w17,w26,w27,w122],[w565,w131,w4,w2,w17,w27,w122],[w565,w131,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 336 [4510324369795205444,810114937449422363,13254570564528085790,2180217971897867803,12977996569308896779,16263956323454202289,4924374047646659104,8071546876637548105,941091824528044768,4521547967859929646,12946495292943877116,14609618629578989098,8583347482843587119,18161622240455822147,12336672291512372992,16662670334063686891,14632102315255149376,17559802205538267328,8287154440672065069,16662814975315658748,8494760255137988146,12891349621715232716,8319131190486949069,3204179708538483572,4595780169896387295,12666849008660187915,3184822169328373306,8590473020970974643,12891321173848287211,11239911868769439357,12919477116416442108,13818059589407458100,3797461600533543993,61884420905032523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w131,w4,w587,w17,w27,w122],[w131,w586,w4,w17,w27,w122],[w131,w4,w17,w48,w27,w122],[w41,w131,w4,w17,w27,w122],[w532,w4,w17,w29,w27,w122],[w4,w17,w185,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 242 [17200244432594747059,4520456734894899138,4412575680066436494,12748336971930345020,16982720975679173390,14177264793226526394,4336680830915851455,16951196892778457907,14068457796253168619,4950615134461246515,2165174308029284398,4483392683286761188,2176338330128670476,3513620812211831627,14116603675854287902,9287562068067500512,3474301988286542910,13021846190906598275,16450292919606734404,16725898322502237829,16507188169086086745,16509733703361768983,5972184520637617427,351038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w4,w17,w29,w248,w27,w122],[w4,w17,w29,w126,w27],[w4,w17,w29,w48,w103,w27],[w4,w329,w17,w29,w27,w122],[w4,w17,w402,w29,w27,w122],[w41,w4,w96,w29,w27,w122],[w41,w4,w17,w185,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 307 [6378091273593041381,5777648509808818222,5428161247035462014,7124513265450032731,12939749194618711576,12960012150969676980,13351924832202076477,1258243667138810260,13668733156987718475,6752400172479159901,16509734280915969301,5643821249461596435,9719976683116748889,13189759837936033316,2982191146946232496,16735977528145010866,2186640729558884547,3595348257174391563,13052080779339649826,795745155394793648,6175039493655694114,800245569888277029,16263653958169519390,13050054354627436096,5902282122875052465,16507014115509921854,6046115836766917907,6583788031354005550,6175531432599138789]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w41,w4,w17,w29,w103,w27],[w19,w4,w213,w2,w17,w29,w27,w122],[w4,w213,w2,w17,w185,w27,w122],[w4,w213,w2,w17,w29,w103,w27],[w588,w4,w17,w29,w27,w122],[w4,w17,w185,w26,w27,w122],[w4,w17,w29,w30,w27,w122],[w4,w17,w29,w377,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 361 [2139791623927113858,16507136177670854066,5828364789952341376,1018909859261601205,7124553662742965120,12361082314953719746,17437089358852920008,16504308423545300525,1129025478645911728,805036786235848123,1920628079658594785,16118649227676146446,7002448895043113826,2473921713685602597,1216553412496306417,12747194730513370914,12929868011341352496,801131324304469561,8134515997911430631,14353168873072823155,3323015308609543794,14044365057238473724,16256865026812096018,15789183544747038466,3314004904956890509,12912015351861143510,1241217996660944496,1204457380800338707,1202760928159862961,2010601528958742795,799627398599278001,4157744044155800371,13020108057520313243,7124464198575240368,13317458983122574973,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w4,w17,w29,w26,w103,w27],[w4,w564,w2,w17,w29,w27,w122],[w4,w2,w17,w29,w378,w27,w122],[w4,w2,w17,w29,w378,w122],[w565,w4,w2,w17,w185,w27,w122],[w565,w4,w2,w17,w29,w103,w27],[w4,w564,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 410 [2075518265716486625,15195546655302364206,15811601313648455958,7124516596415520177,3593899826718584319,155852689034644995,1961513010953716494,2765943914765955559,217024905621811248,1225591159179444738,11173989894369586288,76005942289764368,2310593634185007390,1665796063633276960,2308836875624853109,12682948021092225638,3310962752187600394,12682667185237916758,157074804685880836,9043071793519440190,8679218432986194462,8598910007122981233,11173990169985931249,13884891410271416590,2142219056053096626,10164090715480523149,1350549859419562690,1307541570435622322,7859570464390148831,2455044615676498450,1248057513426752033,6805866151603658786,2171750953027355627,17279947725334688764,1011550432068094386,16657817430181754035,15842293690261973538]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w4,w17,w29,w378,w27,w122],[w565,w4,w17,w185,w27,w122],[w565,w4,w17,w29,w103,w27],[w56,w4,w17,w29,w27,w122],[w203,w4,w2,w17,w29,w27,w122],[w63,w4,w2,w17,w185,w122],[w4,w383,w2,w17,w185,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 336 [13384630759924741297,13380646528725139401,1492012050416807881,12835622950628576075,11719033027394219124,3174715730106715655,3346956764912136418,8269988903808786251,11212832863130082094,11212583949506943996,338056607902243836,16666437597715843857,1354947671846608304,12838877574886821261,12888135692922122989,13669228739612323325,15976763434064351949,1353000489452752312,15788970542970098029,10183199223753585121,4611935451019816155,3316160085557883616,1949497760990486962,4747448088863564318,1945615709495144478,8591476224260000539,12804547496333699387,13021229100808908977,1016495977419871568,5858717189941042777,9359956143040780126,1473485348379385477,16552106642206758321,12327127342975595201]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w382,w4,w17,w29,w27,w122],[w235,w4,w2,w17,w185,w122],[w4,w383,w2,w17,w185,w27,w122],[w4,w17,w185,w589,w27,w122],[w382,w4,w2,w17,w185,w27,w122],[w382,w4,w17,w185,w27,w122],[w590,w4,w2,w17,w185,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 366 [10234216868124596992,14605949484569603591,16149383526404508338,14605475694225006096,15524438069710332450,13219603446269820540,9825089364392676981,12779448120932604805,12766767795064359700,6103867722865253818,3210421901561541979,7434868433577841352,1518085539028741617,14336564809735805617,1225010362484703713,3179008138445234603,1351890628453883180,3237552338687110190,17372439926330731281,1949933403627292461,8148438141133570760,6582904586307898961,16225362123596942447,8059174908105462465,1919003005741199132,3191693224843087630,6785819360603791691,1504977620957819615,1165324185080348972,17421877496545088193,13911105376682388561,13199479086076326114,5460383587581694440,9360096457544478949,626434678254135384,12949280171065126956,6176235768311075764,23310]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w235,w4,w2,w350,w27,w122],[w4,w133,w2,w17,w29,w103,w27],[w4,w133,w17,w29,w103,w27],[w199,w4,w17,w29,w103,w27],[w4,w2,w17,w129,w29,w103,w27],[w582,w4,w2,w17,w29,w103,w27],[w3,w138,w40,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 384 [12328637494621329895,9562470542343781048,5410147762133764181,15828933423537263793,6578434510418548145,2727874446766066523,13267548204357003308,17499621600979914517,2387236621210801965,1306362823895490849,1018118898477633826,6582875907196897551,1361697937955918065,6567855410130563419,9430497134269095713,1005905267438325264,2167833502371865327,13092267469006102363,16228771777870892581,6354013602605182453,2168766753081242593,14919857185825552415,1283259755633990604,1564122491102567119,18159040554800262188,13547354736786391069,9430292876068201909,16658249587882470903,6178606523271536475,6618917455091426651,2187582898735635419,9861717255710231992,17707505098342380173,4565483834838833962,13093887930558502612,13093581300361124053,4674994858654809533,9430409105949372896,16177176430766657034,16153006747681687984,3366597625723437746,13022208851538654238,14424451860920841176,135738207228150498]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w3,w138,w2,w17,w546,w27,w122],[w3,w4,w138,w17,w48,w27,w122],[w354,w3,w4,w138,w2,w17,w27],[w88,w138,w2,w17,w27,w122],[w23,w138,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 351 [16450323099652338148,4270455558126650289,2111822216917057764,15292900372716920139,64232435028903105,2021046974878889099,9547881951391597619,2163614712082777700,289360734306033732,2342013211772991664,10033529041585438752,4747502663624246411,11280262641022710811,11711531360853945102,3279428844669894698,14487025298016617090,7224871700733636848,16313874322084226110,9530937205662282817,13021115168210430596,16495293741337695617,12961382749685440752,7232332462151319779,16725877397723710175,6944659880850497121,5196705799516316718,11190888788172446600,5448031098376295664,1011533130702404424,13295708764274098936,6947600535016971881,7698458459991715424,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w3,w138,w230,w17,w27,w122],[w3,w138,w2,w17,w211,w27,w122],[w3,w226,w138,w2,w17,w27,w122],[w135,w3,w138,w2,w17,w27,w122],[w3,w138,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 377 [16972692619145425120,770362549210755552,1011534070041936654,16947589325573459458,17883218748898402846,16080298313781185419,15195896361304072338,12946629866310802979,5746844588881738810,11172318230046326046,868218423039233771,5406770057989262923,13452748837415540912,5421290838568514746,4340708518325356605,13275271661411319099,6745209755351730243,15188873720834514380,14056261367371762106,4399606980239606723,7376029685428564992,13275770541772106557,9208837948925982862,14519490844128695769,10583243879100579022,17199502318027133905,13742927840192738225,5671363253661599928,13741545066803933231,9289155615307192462,14535512763686296475,12695507637386856883,6727600400770853774,17565678828407624159,14110502069756256541,482131709441682931,12817315871572493326,1010093705247196344,17591306576317845000,14894222777699211277,2902641291162933388,10025550112054283038,16319125250252549618,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w99,w3,w138,w17,w27,w122],[w3,w138,w2,w96,w17,w27,w122],[w63,w3,w138,w2,w17,w27,w122],[w354,w3,w138,w2,w17,w27],[w3,w138,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 365 [17332957017765621984,5417421245548003348,3310861775026523787,12325792588888072345,1011850728951525600,4240907264991563266,3325970111713347645,7723165266815406763,16089588730425322995,2180518355591740050,14793960000881476072,10018709082561529359,879188069880957108,14127339341747532335,9529828899227774448,4288751421361961742,10054479718737529659,7387675026461851787,13165054404462919912,14821883214125811386,5447468253963530432,5209181191830942440,5408366607680949128,16573495129370048780,16629873611221808304,12891071138945361474,17586076299052719654,12361856041389398317,2191017040585065604,16072904650367863282,1037287028100590114,2498669208341943007,10005542413260612157,9499177610290871644,10583215278323390637,16802351875732020775,17955276348419921122,9562762289069728479,58910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w23,w4,w225,w17,w27,w122],[w3,w4,w591,w17,w27,w122],[w3,w4,w225,w17,w546,w27,w122],[w87,w3,w4,w225,w17,w27,w122],[w398,w3,w4,w17,w27,w122],[w3,w4,w225,w96,w17,w27,w122],[w63,w3,w4,w225,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 389 [16212150503294893515,4257235032117149810,13164318620551210510,508345897928727830,7723218031029129070,11253948667954340086,11195397474883788939,12588663967051854826,10033328975228341022,4408648773890468382,5420959771060810218,13165909379988567219,4445915814407376445,12910565832420025163,3543834543342602418,809481492634166091,3509346106111930315,3110592111843150635,12746887937471352331,3704478335375375808,807230492162001788,16190756485199868683,76755485622137104,16972812494813830158,16865464996015582859,1107334321760432131,11318000076685655714,11677740044203725290,849837886197674782,1216169470900609759,11736111457744305585,12960005888184093493,17344119396606458034,1923336867169635090,6967263297429172527,797337944701274894,13021227120812155166,10022957451259982131,7256619560589142923,12961653826756744801,5466203688246361526,1202755408228127921,46]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w354,w3,w4,w225,w17,w27],[w3,w4,w225,w17,w103,w27],[w3,w4,w17,w140,w48,w27,w122],[w219,w3,w4,w17,w140,w27,w122],[w235,w3,w4,w2,w17,w140,w27,w122],[w63,w3,w4,w2,w17,w140,w122],[w354,w3,w4,w2,w17,w140,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 391 [11867845159157123942,3311466328513111582,801261105382221434,13454762211655486259,16619380079174159120,17718939887632264691,1860566161381239328,15979351596223041500,6849590271220518681,1301345303527386787,1036357105203066143,5899804436205699200,11109809290616701051,9549073908076925152,5766044935669713796,14463819343951703541,16093809712160094665,5921286689429740450,13627620550038400498,193664342626664712,1054650517244551694,12762639553672579871,2238854168309730823,1707276532009916363,16078165267496100219,12817793026958176162,9133794598329997142,12948100971251151583,15941385149187380611,16221549506707402043,2187445761932465842,12759191309506020744,6175933537495093701,6599381352554653109,3341994756884092345,9443913530422406757,12766062454188311311,459619067489492512]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w3,w4,w2,w17,w140,w103],[w79,w391,w4,w2,w17,w27],[w3,w4,w396,w17,w27,w122],[w79,w389,w4,w17,w27,w122],[w79,w390,w3,w4,w27,w122],[w79,w3,w4,w254,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 380 [2157820603731202278,8043163294231553566,12747066072655357198,1020859307729555045,10006954735946957557,2475954524984487341,2319251413897421535,16095817974676587040,16092402565636640946,16635573366156539058,4985035767702282053,16302557749917574292,2169423174679257521,13898121215480180480,16149910528776122377,1372246633847194291,826612339437349299,12757358684815888267,16172428332614607376,17501115560693202608,9113228354013757649,3512740912955646603,5629793175521631025,13387450219728088351,18354623355530295744,2734785260876970029,13189648228213885835,12773065340623484088,10035158016045288320,16769169203827280747,5093827024404395696,14422212317369092168,16341361819893534128,15051658936058851569,13974918661877117483,12749939244676542690,791140270307406050,16339605776813394722,3544539748938936497,6659992254858070939,1202755503182126111]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w79,w147,w4,w2,w17,w27,w122],[w79,w3,w4,w224,w2,w17,w27],[w79,w217,w4,w17,w27,w122],[w79,w532,w3,w4,w17,w27,w122],[w79,w3,w4,w96,w48,w27,w122],[w79,w3,w4,w17,w248,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 370 [16190973463780607771,2202793993013606066,12684119032152672059,8532480116402109297,13065190668061907780,5886687094098173072,4902155396211388853,6642259226667860751,16437665547973484299,13244817790240235153,10512838711030430129,12747034743623758052,16172432106829428049,17501115559099365808,16684560146570975789,18161678266822770176,801123632813919027,13308667185420439729,5237938065551452104,13293354563264439531,13219040416630354120,12984092697647333560,10035228645299350344,9431677310971119800,4950611695451030540,1084042646115797774,1980769228010534847,16504403104927456107,2472951947680489105,6426065521294072075,13310588311517825931,12747356690175275239,13094415721606340440,8697951394039303048,13165582116833430385,5766948281648723384,1707672791014921653,5967441]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w79,w3,w4,w17,w126,w27],[w79,w3,w4,w17,w48,w103,w27],[w399,w3,w4,w17,w27,w122],[w79,w393,w4,w17,w27,w122],[w79,w3,w4,w281,w17,w27],[w79,w4,w2,w17,w284,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 385 [2172585360355095778,16346705609567768444,14568565225131224496,5425463312007999714,1019696852151183650,5418827806231170593,4477456750885460793,13668732401073461529,18157144226531909165,12841435042919688786,3311591014743038757,1307501522812306138,2676741658068849185,12758229018056124501,13898146198826200565,16771045165750815497,16153005276813373616,12334798692866204336,3678048922433025504,1202754799663256331,504436289897673442,3316687857126447886,16684462714669501727,3745881351583201458,12757323533903924220,16123441794031870480,17009568093503891858,2860034742402203874,13178355091266268174,2236983064564346400,12735831282819396412,12686112585523314378,16476751239506365200,8595733350670590129,8377174977062786843,1040361318497585991,4283963081191633008,7598614586737145207,21878]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w79,w3,w2,w17,w94,w27,w122],[w79,w357,w3,w4,w2,w17,w27],[w79,w3,w4,w2,w298,w17,w27],[w3,w4,w2,w17,w231,w103,w27],[w79,w104,w4,w2,w17,w103,w27],[w79,w199,w3,w4,w17,w103,w27],[w79,w3,w4,w2,w103,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 407 [3310343016212536091,14790787976025316186,12819871018387262532,10760297641275404464,7041731757700395193,16088480864549115222,16072041048026532754,18270714938640034,6637755288904207977,12732832098824182811,2201295806579351121,5412930527929086689,6103953555316048613,17358445681673504814,16598876681526448669,4416948281449276850,12958208272932986844,11719107692401127653,6174683970100771778,17358479742713453659,3199163111296445229,12819139389652046559,16109690283542392309,2388528356041018290,12893012320915404229,6568801181212856565,2478684429156200674,13970864762851634673,12831595344373034492,3310465114836196139,13916441548803936811,1295679834699804146,1308329954301059106,1234309220839533263,2456072989837736735,14253772833803323477,14249903729575505029,13095266730605130941,6583043494216321979,13093005214076394421,14285299226568801205,6579015083252118245,6696108672442657627,9673550976845407672,13899710829647214024,1496322332276149]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w79,w3,w4,w2,w27,w186],[w198,w79,w3,w4,w2,w103,w27],[w4,w138,w233,w17,w27,w122],[w4,w138,w225,w17,w27,w122],[w79,w138,w40,w17,w27,w122],[w79,w87,w138,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 381 [16109971753898901733,13022941499169747106,12343041743681309460,5425524439166307147,13095260129240621535,12329369701385024699,13165909936648403633,12358304764158915764,1536221478020220248,13068121300286524331,1031538579250464085,9640048784525119832,6563366304097608415,12889114954117659579,6176045663571220612,1230597266000427141,12695893701287301461,16599439425992343054,15908354231170698757,4495540220025790949,64090424539505123,12917154129112001294,3405551570601069364,16582522311802036468,2374274736879316997,7065969714593523262,16582520898896311102,10024466006994337793,1011073555410109151,12341516785682538669,16768060477145269419,12834849565534631090,16322316283200855848,4921359020064647890,16736697565742150371,4939194524598657217,882958708919821312,10989991748724703967,613628852807197753]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w79,w4,w138,w230,w17,w27,w122],[w138,w233,w17,w27,w122],[w138,w225,w17,w27,w122],[w138,w2,w17,w140,w27,w122],[w79,w138,w230,w17,w27,w122],[w79,w226,w138,w2,w17,w27,w122],[w79,w135,w138,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 366 [217350956118127840,12890197144623038525,807000913018526521,5418086202435375404,3180223231475551020,14714584563654242306,6774733261678431325,17502759691539603791,3390663718565477421,17925134779011085492,12682671584112152352,14042010791421369860,14712682628606129339,5440595586131689958,16982336421849499723,2191804792312094637,94571391610800896,13007720311152880990,4259953041202513076,3341902780520916494,12321897156443112192,1012679754496856288,3187064964514975234,13021006798366911643,12834848945494079668,12338371139869007656,13462299296387691234,5207208158740439283,14254756895857176808,10101003863942100444,1287892985101233196,14106138111292340947,13900556789869518323,12487687869026746370,9848677683433334364,15769775973197992671,4506654985800357882,2157328736805318751,15603523250687237985,700450888576927226,4950779839938934960,13381820008298238687,2440822184670525577,427947164143001084,48885786685235117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w79,w99,w138,w17,w27,w122],[w79,w138,w2,w96,w17,w27,w122],[w79,w138,w2,w17,w103,w27],[w138,w40,w17,w27,w122],[w16,w138,w17,w27,w122],[w138,w2,w17,w546,w27,w122],[w4,w138,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 378 [17920351151811244512,1011073555410124820,16108121465536176301,1009062179324344274,3087370186285331426,4908407729112187678,16088190214517076707,3400746317071562962,12703322357227511618,4054448316753152840,4937084724939997964,14041979437145687052,2512840144226229863,7697459966049717866,2365198688955586590,14473403174083177970,15613288133904257781,3311802531803115002,2201619045920596669,13741623819406061798,13036551943018310478,12960995015780513982,3229889331819416456,874340753058873010,3318783524833738044,16999753983840346187,16322316214665252532,5412850332367463378,13972492865263385412,4631024827016036832,13709488382147048512,16720816783221067336,12906829142273822211,14131772572631043662,4507737687577542208,3756615895352091148,15937659367575992504,149681895682850]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w41,w4,w138,w17,w27,w122],[w138,w230,w17,w27,w122],[w592,w138,w17,w27,w122],[w138,w2,w17,w211,w27,w122],[w226,w138,w2,w17,w27,w122],[w135,w138,w2,w17,w27,w122],[w138,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 402 [16159724934970163680,4782557001091833906,4950270033483679870,9575249026060551243,3380864934040437218,5470524140449688354,13742932032084693727,16943383121926090424,14605775759847189387,12686270730564936659,2476675380123885060,2171811313934477866,5426473526385095659,13893251600361907275,12899633467795656368,4443798496864167096,13453109928469902211,15325965088973144292,6973274525107166851,2198813009340287819,15615057260707041341,9562220302667088851,14284307708639243956,16999749301910256995,16937632139048774536,14755438259000261867,15265095882859490812,14725992585741860035,4360561776803431144,13312271125929125949,5470545400538119870,1075021019531987947,16971884375806013110,16973698560042961131,15265019304008341534,4336548505470621827,14433524380754756552,10037191737433949123,15806940680842611531,874340752826588450,1030070359067647819,13022356999791370203,9737269554685]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w41,w138,w17,w27,w122],[w138,w61,w17,w27,w122],[w99,w138,w17,w27,w122],[w138,w2,w96,w17,w27,w122],[w63,w138,w2,w17,w27,w122],[w138,w2,w17,w103,w27],[w4,w233,w17,w140,w27,w122],[w79,w19,w4,w233,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 379 [16347835770094021376,16087109323720896008,5206691400904114658,16933567764161842728,2582959352939643104,9380446974681743390,16950857534176158238,3798984968917347211,3310443840149172448,1098183680707965870,12514133614435488289,12746380114094006957,873281257365442382,4629772225714848798,9431696714397614942,9647981715442131172,12898342888041630542,9287564276690106424,12338371678444218443,926367701898527805,9476567884679625996,4938272493459987371,15189582976035342408,3404085998016871811,5633426820859941845,2926827327359679682,3306451144461312735,10006684872894765229,1153174523364738351,18434886781923889376,2189278794850631213,16230517163469701376,3311855355268111977,4301487081381881359,17525145547534880863,12684866698495783746,14064938657971374896,6859296904039482981,301209798177072]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w79,w4,w233,w17,w103,w27],[w4,w225,w17,w140,w27,w122],[w79,w4,w591,w17,w27,w122],[w79,w87,w4,w225,w17,w27,w122],[w79,w398,w4,w17,w27,w122],[w79,w4,w225,w96,w17,w27,w122],[w79,w4,w225,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 362 [7359979637075394790,1018132439353101921,1569539457444856289,16291175794589490990,1216008114569375252,18433813804634688331,136833062688333344,3310725503777637552,1492012313506735663,16577252280121758897,1009622425512845556,16189101492628679659,12890179586930778354,13021230234633149241,12336452425109010616,813777289302911667,12912315870565692127,3509638577815597232,16190441419410288816,15783725127494077200,1372244046943482591,13456105947700442075,2373643892538020020,2374769929616016095,17922268921046692575,2368909395421465376,2373698334683214142,12817843716997648866,13020100806576365364,5465981312952118768,831761902147406643,813756574605553803,1216177223282397451,13020100797182731787,16630718041630335248,16596317050433922595,16294289688038940919,13983431607900166928,2454216541952090357,1102862882835410354,253017021602578]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w386,w2,w17,w27,w122],[w79,w219,w4,w17,w140,w27,w122],[w79,w4,w2,w17,w140,w103],[w4,w17,w140,w48,w27,w122],[w41,w4,w17,w140,w27,w122],[w4,w236,w17,w140,w27,w122],[w219,w4,w17,w140,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 365 [9500426201594915584,7698305750788894392,10016540677730592830,1135715862094807567,1009088933748781552,16180053293836410369,1688760997189071395,17442971321646493963,949690875861188397,6985891308702106086,6228372071172141598,15145008370540720358,12505053435638648362,17862080012732446893,6905653399897947949,16725898314940528091,2486520830969481396,16074792164728520280,2475587818042736114,12759513509725017435,6581193579547274741,3316901187065742303,2184859369814961669,11408147951064967256,1170357915980006370,17442178436640539362,2377850094388048160,12682666656779931934,212477464998391300,17439027450779341358,4629121051871227965,2374006314026009058,278968858500414962,5620800958837627062,2242254969871933835,17392198339748290523,1802529615985631606,15143920953534259886,1309425850927411487,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w4,w61,w17,w140,w122],[w235,w4,w2,w17,w140,w27,w122],[w63,w4,w2,w17,w140,w122],[w4,w2,w17,w140,w103],[w79,w4,w396,w17,w27,w122],[w79,w390,w4,w27,w122],[w79,w4,w254,w17,w27],[w79,w397,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 380 [2173788009940931040,279041573497359104,10022954504924192301,13700758571252534017,17369913070197257829,4464542856997969981,12962895433148618192,16564307554983631700,4264433988288112000,2185345461189432245,16231041163385497688,16552106642206758322,12503549864124797217,17377939999845701805,278982453609234493,2234875220242403861,16158341162796834578,460983310392972725,50630501185367822,13321682890978626224,801117568825865008,16767481452521008779,2374208514895330849,13003212314230960610,5443527333136741556,5443458366384158904,13885917855596425396,18280326444528189616,14042155410667915301,3179328799614303923,2818983963753655055,3102764775377083423,12735088142427828402,12750002942785927866,5422810800283761695,13020716527325556212,2202793598151241200,2164828116240255803,1953219989244412156,1964046300393935333,12747813739320527188,1361]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w79,w4,w224,w2,w17,w27],[w79,w532,w4,w17,w27,w122],[w79,w4,w96,w48,w27,w122],[w79,w4,w17,w248,w27,w122],[w79,w4,w17,w126,w27],[w79,w4,w17,w48,w103,w27],[w79,w4,w329,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 332 [16797940073072090948,13510547502741512369,12978841336617909841,1016566333315817025,4490899927453512677,12989704635689934363,10054439295280016196,1027018681005935496,16437629303547707456,5423528608923403400,6103187498885820644,1953328869191837982,13339189176165931787,3312480576436772496,12761148879361575774,13759305366458682136,9815739554164422072,16502684737777926885,3319456250375262392,15937663713257305061,5413859685787165407,11525519910168634546,10601246188933691699,1230573255314186827,2874105311989185969,12887914623509680360,4464715751081794341,5828364789952406784,16514155660663525758,16161696038806097443,16322140486607626370,16192704849916931651,2180553802001812257,31622370]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w79,w4,w17,w402,w27,w122],[w79,w41,w4,w17,w103,w27],[w79,w399,w4,w17,w27,w122],[w79,w4,w2,w17,w401,w27,w122],[w79,w4,w2,w17,w231,w103,w27],[w79,w4,w133,w17,w103,w27],[w79,w199,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 326 [10233653936156258528,806338625571986949,16158398577081705742,16329539844988816928,16321644300059861587,16742182556854837842,63699474758250065,16171632354615230640,12745222138675202739,13225676887795235000,12912017915955427512,1202754799532978480,3311354372362924770,3310344406484247693,4908521056850627439,122077340182438939,1988714216239926795,10498371278568377147,17750258886007567643,13140147374122799645,17140152580738276197,2440769975919697794,16310663604083762609,16307077840461583792,16310804391074447856,1021225450426201530,1361701305207600561,1360750242260431195,12760299815223384866,16074213343814098453,13631825834089194515,10806422267679137740,2369216326936931569,17357155804424121841,1590860688565460885,17501303003634000414,237363605]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w3,w4,w525,w200,w17,w27],[w88,w3,w4,w593,w17,w27],[w3,w4,w594,w17,w27,w122],[w595,w3,w4,w17,w27,w122],[w23,w526,w4,w17,w27,w122],[w526,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 303 [12913575722670607155,14632513999803224556,11028807647058891103,2446346431266789683,3932503453344116963,1221480586723687182,1581061510442824595,1050350031067494713,10930492817594706300,14640272421378201979,12912121471561799970,13371718420385041980,16158916762566463020,6791677491846438984,828860914781667818,16442262993374329374,3508501884890001057,1021008445795798539,16885649024448725994,16884815368909643345,1041789983734046209,16175590690713903328,2442426705397342294,3361988398005757262,3325946072913013371,16505276711876009509,16101385393538]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w3,w405,w2,w17,w27,w122],[w3,w596,w4,w2,w17,w27],[w597,w3,w4,w200,w17,w27],[w23,w90,w4,w2,w17,w122],[w3,w598,w4,w2,w17,w27],[w3,w90,w4,w200,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 272 [5037090854182273511,13032658469140699966,10428434937847787953,16265117407878058975,6301020657117773393,12747768121559106023,1953397975146410418,12804266033546150885,11033286091563184305,16825797799289354699,1052920009717657841,4508644959327545643,2175776342353851361,15524445843303811993,9236853161781811058,17703953484950398270,16725906389337215293,1046445390830579219,6608288449588761265,7016895184762329390,17011781013672648929,4474640798008947231,17357208261534544331,1305777890405708577,17514101550802364715,4121810372815626017,1843346160957362481,409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w47,w391,w4,w2,w17,w27],[w23,w391,w4,w2,w17,w27],[w599,w3,w4,w2,w17,w27],[w3,w391,w4,w61,w17,w27],[w99,w3,w391,w4,w17,w27],[w88,w244,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 223 [3343252476829598950,16573495127184881799,10242844845162577493,8223135376097571557,2371245843725477719,5947047172953350416,10656965128787939934,15951140006348270446,9936503381904873813,2706144673391437086,2499746468098225502,16311564932532576930,9082396003611586133,3617276373671748069,2176736520555353379,5480463791151798818,16590839792726474976,16077430521537099395,4497000366737361683,130598986216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w88,w23,w4,w200,w17,w27],[w600,w3,w4,w17,w27,w122],[w88,w3,w4,w254,w17,w27],[w601,w3,w4,w17,w27,w122],[w88,w3,w4,w200,w546,w27],[w87,w88,w3,w4,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 305 [2067459752932979169,16599722528899199483,1431878701451779600,1288045758837996729,423688013532241073,4663208517794193806,13014358116004479668,13322806630466587520,12738634443368477768,12731873955640393928,1011956086884495865,3157270401426436879,2381132117234813710,12732284943613506099,12836157316602573344,16191532604478861792,12745268054242639361,16293597921432054530,2166151020116197379,16355717194824164836,10596751339693392689,3330757037727650243,5563690891774618701,16361173801388698641,14043098922882052547,16819028131165114001,13924550738590275938,17503575274595882729,16365011558491724080,1577224360825053632,46]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w88,w3,w4,w17,w126,w27],[w3,w4,w602,w17,w27,w122],[w603,w3,w4,w17,w27,w122],[w88,w3,w4,w281,w17,w27],[w112,w88,w3,w4,w17,w27],[w88,w3,w4,w200,w96,w27],[w63,w88,w3,w4,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 373 [8939244590503512985,12747758303104110818,11034438263268539287,10453436547813157154,279538264985428766,12817380183246770096,135704452913935079,13900283042207564464,16695656156931193641,824353009864224289,14239349640644321463,6570201185931933017,13094420310643127179,795939018077263288,8939094614246209311,2936594064027356683,2381132117234813710,12732282881525887539,801131737385054752,12686956955155161886,1292882675678188000,2170384688166072800,12745492549478650336,4920416286084623,17985935855721513311,10821747687749249424,11059600096024427414,1843677137311023587,1050351424358003486,11033274730604499427,1376991062461080289,4591732154665344030,10930677307636579129,2166775420994466171,3320019255108420035]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w88,w3,w2,w94,w27,w122],[w3,w4,w2,w17,w27,w604],[w88,w3,w4,w2,w27,w186],[w3,w243,w244,w2,w17,w27,w122],[w3,w243,w244,w2,w27,w122],[w3,w244,w2,w17,w605,w27,w122],[w209,w3,w244,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 373 [7933947323763858203,12817736780859367860,5900875023725248992,9359964668065605918,13034909489161232670,9102315488358072811,13487079921658047419,6187152434603025851,6345105743585273309,1434497079401402638,9359920943812830494,4259932325876589854,9531952744432452536,16754509576958834751,628445995011638258,10283343476376781032,11028894528550478815,10029378866382042584,9509827699552042030,9550009448159746952,14424918957834369087,9509024262712226546,161556955232156827,10054486111196095455,6724708250013304879,18354568918320504299,3444386835011943538,4360312437903579271,9741130925044882748,14450280822664015676,11186113013024607924,4389653452325362492,4340693283210550621,14110837347279654204,12953441828187583684,15026325283473245395,14185985539467962548,5585824485934290116,4465489788167845902,161555982121258417,13668680969028255224,2255496328103974109,4351872330576352466,2913815868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w209,w3,w244,w2,w27,w122],[w606,w3,w244,w2,w17,w27,w122],[w3,w4,w17,w607,w27,w122],[w354,w581,w3,w4,w17,w27],[w3,w412,w4,w2,w17,w27],[w23,w47,w4,w2,w17,w350,w122],[w23,w91,w47,w4,w2,w17,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 385 [4467024706396855117,16095105799359291138,5611754347304628771,5720633913994198333,15001380321371421110,17644557550049026292,13695250399886154720,16959970558105727945,4389605507995790141,16001233314438241259,14109231248200553427,12482918983800255955,9566992015715486781,8284512286640144619,16085873694634984648,4332051305687450403,1046481704839776411,5417274754772504124,12889473717624226528,16767198606467874470,1020943424902319794,11666784908182725089,13899882401996148558,15856722203434603741,11990622134135476557,5553442906524525286,16581725096330260813,16470866008869496387,15482546911006829344,2180271848745227885,8443815368393971938,15254487708751491029,13026297776853072306,7745419768046925001,13166186078080630123,16624887171208105144,9616723105083209936,3259328186136031607,10050715282236521261,13093387320071030139,5874251195141427158,6155113719698665742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w23,w47,w4,w17,w48,w122],[w354,w23,w47,w4,w2,w17],[w411,w3,w4,w17,w27,w122],[w217,w47,w4,w17,w27,w122],[w47,w3,w4,w17,w126,w27],[w413,w244,w2,w17,w27,w122],[w47,w243,w244,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 367 [15471548611002304432,135824285074164567,18123925282847951822,2173471394400549045,16312668912215793888,2190356590122874546,63615936861943224,7718651253190185446,9822881569644964690,12684881603776749093,12694242929758089704,3170602477233601400,370384976560177888,8933769155580059680,3324073768487418747,65174062955094572,16184529952856794942,13812786485309342898,1288868951160987577,13904831053910080379,16325797461205958882,2788334154315345328,3310395294019751694,16321676104338301491,13903142543158296048,7852905245011485663,1288868951161003259,7816977646918663035,580406628554935311,16098185466851769134,16767532471844473379,16590843103441591906,5493067989004707460,3174624525001721032,5978598359740352575,5497785190372279512,17924957603278644872,3444274830435209789,1005121522222698120,2287138984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w47,w243,w244,w2,w27,w122],[w47,w244,w2,w17,w605,w27,w122],[w209,w47,w244,w2,w17,w27,w122],[w209,w47,w244,w2,w27,w122],[w606,w47,w244,w2,w17,w27,w122],[w4,w608,w17,w414,w27,w122],[w354,w47,w4,w608,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 367 [9509420082279689352,3423847083330555084,16081373448198128631,16212153677547173681,9980222165199326408,8283197084796765487,6574537603569106312,9832198854537806047,9438639025447972812,3424758212458569676,11182020974397125367,12695229364366495131,15336113662716644104,7375837687631962355,12950116449379880509,4395597961175566467,16117623365233888573,1030495857459711523,5598605422376116472,4465532601919032749,2445987658539548114,17641677102167236429,15337812088627088740,18168611479015971540,17455376925738390077,15265746798137789773,7274674934193012218,16491635708914437932,16209821606085452016,15335843900416609580,7274386724439126243,4412930586114936637,15140906100773072205,4444398887702979828,580554784882086600,16577333259108808832,10145704517805497472,1045917594577504696,1155328065506138971,7053020946459660512,438784398273339422,1361844179586704902,14183196172441806414,16217004921992828117,1612902625452627155,3321090668887151334]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w47,w4,w17,w607,w27,w122],[w581,w4,w17,w414,w27,w122],[w354,w581,w47,w4,w17,w27],[w47,w4,w17,w414,w48,w27,w122],[w47,w412,w4,w2,w17,w27],[w411,w47,w4,w17,w27,w122],[w47,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 320 [13033500108146020096,15055826067349257736,3187755286271060843,2171263945646681105,3391014951978995595,5621816919518347294,13928873970388200961,7115987452372894930,16585647001409829662,3192597783313040065,15402563945707217382,5574346265008129236,16312714321866855633,2239648909301277916,3316909929737089311,5777145254539953413,2164133070351573024,6133380954805624917,9576382486200316555,13296084488865588191,4491749094838111877,208729251151488347,10033466588241899643,3170602482287490999,370384975218000608,8933769147526996000,3324073768487418747,13551098249954386476,16078214765670031151,2584996866208768819,1151549022305763574,17436666154729930684,18162761899926782749,212188824042432]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w354,w47,w4,w2,w298,w17],[w191,w23,w3,w2,w17,w27,w122],[w191,w3,w2,w17,w350,w27,w122],[w191,w3,w2,w17,w27,w122],[w3,w4,w416,w17,w350,w27,w122],[w417,w3,w4,w17,w350,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 453 [9570683263107538523,1034436300631006043,5574353328210822360,6176041537274469211,13080799367995443224,13068139164666518293,16746349541524933054,15689063129318801344,13824291473011198863,13821505173233590233,15688566841053841849,18274478680929615359,2228435182670474139,9871324596088302444,15600521111259577707,9708276124843619761,13380445958565469771,13823447035200658132,5998219361560618166,13823293140400556875,15327080743076477626,13022316466420180159,16942137039723414717,16999870248199756779,10281770196403533917,15262099619112203224,13600778084762328575,9877202179599219386,16129813043322926264,13201141213385399946,13295538667600729033,9848787846467728852,4465657542360214955,10030606724580027299,15327073104435039022,13823447043600583386,2182864469656803094,17635164077059801547,7781494467333324064,2374729425725922219,15804043638541863755,12393233349298572251,15789140894869597147,18301867657911144523,1663817945147602705,15474331819719076683,12757305851493684927,15123504365365693207,8956388945902425791,13670170753064860747,13308441140150749981,1246104339567130551]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w3,w4,w200,w17,w350,w27],[w609,w3,w4,w2,w17,w27],[w91,w3,w4,w200,w17,w27],[w23,w3,w4,w17,w248,w122],[w23,w3,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 381 [14684862672148360428,12379176093682027500,13598244669952695473,17062751322492698316,12370194045742279883,14606334590764106012,4467232317876796094,1927200556079770787,17017884649921956844,14676084309374061548,8869537014746104267,10440632846961522609,15644127602612023993,5048067141203251645,4892349673319041822,4491181407571155774,8903633830438051355,10596704475216320153,10570706891488139563,14645203063535277598,17020015667716004126,11441836734923313379,13812794805321982222,15327638473246867702,10060051579655771319,7745623510363298685,13166226642856054667,2196563914206303928,6596466527435451261,13238260418008673149,5871422151989772223,6592094742673470811,15857010997528001388,13246413310088165047,13166235812460222740,13903293188474283718,2384289227468897275,17448835939306274156,13236685924783611840,18117131846492862143,8897725446204652411,30518575097771713]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_108 : List (List Nat) := [[w23,w4,w2,w17,w566,w27,w122],[w23,w4,w2,w566,w27,w122],[w23,w610,w4,w2,w27,w122],[w418,w4,w2,w17,w350,w27,w122],[w23,w4,w17,w566,w27,w122],[w418,w4,w17,w350,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_108 : LevelN true stop_T 7 stop_d_7_108 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 368 [16651901775450767119,12754493942021387539,1216142652715311049,554257218264830432,9009458424381710,12885591741908787681,65285665181558312,2162257845903886110,12763141694551998716,17501003605033885225,7715212558300406000,353347242422235874,360321307224442654,5827798677554586894,2675804504951218718,6300948296614672158,12763138428526227829,3737824531812449305,7714118539957440030,2216300410438070651,1272829942145970573,8409882189541347191,11239884757287362590,13384638417191697660,1011535509638422473,13164551772865425649,7719851520448131318,2267305960673340523,9016055906387574397,18167467887248370734,16099132387226262379,13819787804544061235,7716549495482289785,12712273093716398443,15119136757451040438,5832]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_109 : List (List Nat) := [[w23,w4,w17,w611,w27,w122],[w23,w4,w250,w17,w27],[w419,w4,w17,w350,w27,w122],[w420,w4,w2,w17,w350,w27,w122],[w235,w420,w4,w2,w17,w27,w122],[w23,w4,w2,w17,w612,w27,w122],[w23,w405,w2,w17,w27,w122],[w23,w613,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_109 : LevelN true stop_T 7 stop_d_7_109 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 359 [8102361045088894839,2287742831535485214,13238260397141242363,8867885057339670463,106814454052807035,17831915964910187233,17502963140980585741,18130361372269869914,13937351255798562737,8897729332537686798,12891293241802880881,16214152688515356538,16218656305134693041,1072154102362390465,16685784046925586091,12760867429021744464,16094558835881114455,15911182100517887281,1709045491756711423,12249810507467451406,1662082779976570641,1518083504778885290,16256613486568452437,14992491763393764529,555938469626596119,11190489926624877216,2440971753381617680,14636119883753066752,8584184567409332525,6046115988384353912,4890727851576387678,8680414632443457043,576493878850254126,2730627095978867502,33145036596510]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_110 : List (List Nat) := [[w23,w596,w4,w2,w17,w27],[w597,w23,w4,w200,w17,w27],[w191,w23,w2,w17,w350,w27,w122],[w191,w23,w2,w17,w27,w122],[w23,w4,w416,w17,w350,w27,w122],[w23,w4,w416,w17,w27,w122],[w417,w23,w4,w17,w350,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_110 : LevelN true stop_T 7 stop_d_7_110 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 404 [1290372446824137703,16509781603792195088,17392640056143974479,12754476717890942013,13598922399361797660,14645174586112153084,9871163627452624049,13381540845701536667,9925892599262656182,15474322904263117723,17779875706805671615,4890746383506293821,15688771720973377493,14319353167576426175,13743226705998694070,11212780665963449049,9921482247688861932,17994614832326357976,13383220208053773117,9386592326429571769,4467527419937732280,12956810239970880834,9360371684932047817,16135531796703522284,14766437229328726083,13166391618704131039,13823439161250208470,2067558475816992726,15474322899850709963,11343196343398028991,16098997536965136235,16129555336204301379,13972065848743349967,16129274994974852790,1139991020784573631,93391742070425390,1216142324399743502,16149391291855235947,2441270819032588400,16246473843675392814,16214842609180981104,15068998997634895554,7781493476367092503,14967361203233796605,7714129399561189052,14318852756657463659,71350]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_111 : List (List Nat) := [[w23,w4,w200,w17,w350,w27],[w191,w2,w17,w350,w27,w122],[w191,w2,w17,w27,w122],[w4,w416,w17,w350,w27,w122],[w417,w4,w17,w350,w27,w122],[w235,w23,w4,w200,w17,w27],[w614,w23,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_111 : LevelN true stop_T 7 stop_d_7_111 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 378 [14685091511749319883,14684862559927716844,2071320257174094561,17076501973198883871,17060197031436271631,17072054102248735711,13892457974124691915,17059299767366762190,1707162014912211984,2210058220447657083,15829458542399894712,16090142434501376030,15293648992322501699,2210100898209246635,9563476334552288843,13668676321833470795,15819700409287819492,9646357161147545819,12956490920680246091,13297683601824646094,12955376476799171290,12487220295762198010,1301310131636783277,16089990325597195083,1291884445906828355,12759277921912688203,1085618962994933994,1174114680106061330,15801904837593597105,377722796615864847,16274757897951474913,16272699474828321969,5443671162872786353,14668501886780760350,14684834225573329678,3371818403031141356,14635780357776783631,14321762147812293809,12811556863843307286,3315178813552401596,6774942193810440199,6796461862501564034,135761467593871842]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_112 : List (List Nat) := [[w23,w609,w4,w2,w17,w27],[w23,w91,w4,w200,w17,w27],[w23,w4,w2,w615,w17,w27,w122],[w4,w2,w615,w17,w27,w122],[w616,w4,w2,w17,w27,w122],[w338,w23,w4,w2,w17,w27],[w23,w4,w17,w248,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_112 : LevelN true stop_T 7 stop_d_7_112 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 302 [3337696648836423259,1154523555421521259,6046195635184816158,14694380041341568766,13915193628622056476,1161841709770846494,12781744608075235009,16270358580568357655,16149500215757246913,9359043105835192337,16163543573873853632,3259334508429828176,9224028643509025581,1360120235574591712,6277545494371501312,16293550533968266160,2161982390055096914,8480395988662023,6774821343933566472,16308188331786788357,16307783094149201419,6115956807587348097,9293195402567671902,5434520299892117355,6587573550875915957,13238260418008673371,1709034149260935103,2683566295514568117,8466787687291]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_113 : List (List Nat) := [[w23,w4,w17,w126,w27],[w23,w4,w2,w17,w264,w27],[w23,w4,w200,w617,w17,w27],[w618,w23,w4,w200,w17,w27],[w23,w4,w200,w17,w264,w27],[w439,w23,w4,w200,w17,w27],[w3,w4,w17,w619,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_113 : LevelN true stop_T 7 stop_d_7_113 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 388 [2286719666271031291,14318850530047904619,7781024944609018102,8933946490335769083,1709029657110772603,13551169081394134031,7714948865136047804,94020049810796769,5621021330697007585,16216900605305044481,14684881674812987060,14640653396735871980,13816116631279758539,15116856327474560716,914246979881451977,1219559385476099182,12745447033862382816,14632108245209890748,2162025565128432816,914477078511668171,15339276599837838110,1065322102212970185,17045153638896240304,13909000078783933643,17072244364154814158,1171205150001122251,14325873249629269149,11318000240819156673,1009948906697528288,17586305976905075729,13839415540519621949,18094531887242285510,1013837754671174081,1066436998133690747,15123454789384147230,16667283323044769305,13220811381341583537,13886721213888699512,4088903323677406015,1202715754381941553,13022387797085958411,15789211117102559480,7978426127]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_114 : List (List Nat) := [[w426,w3,w4,w254,w17,w27],[w3,w4,w254,w427,w17,w27],[w429,w3,w4,w254,w17,w27],[w394,w3,w4,w254,w17,w27],[w3,w4,w620,w254,w17,w27],[w3,w4,w254,w17,w621,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_114 : LevelN true stop_T 7 stop_d_7_114 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 394 [3004502449448727522,16319653208276495630,6043615393820584400,13627375521073282598,13590664777119284635,4376439723501861948,3006630272667852189,12837040006117890971,14022996420787380969,12902702028284438962,4327437977596341945,4335906771445771068,13210147385831562014,13238814587828678841,3034901449232533945,17357606484991599339,16319653208276501821,2577996584622308848,14534173600696379090,17502054350912211379,15337945173690459453,11212609555100447961,845636773078097899,13611353607040375707,13383518676792839835,11212601712336160697,2576667814344112562,13389935458041109403,6817080513234967337,13671869002210294972,2356476819390905404,801834676662278923,14106342486313100255,3509165075612295355,3594068093853437707,827323176689797918,4472884442568919931,7727117245633207819,7858406884639456316,4335481802802858923,14066666679611379099,3509363161695503155,3548471237631718159,3317812255814060860,14689250787961605948,1707217149410087091,3976059]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_115 : List (List Nat) := [[w622,w3,w4,w254,w17,w27],[w623,w3,w4,w254,w17,w27],[w4,w624,w2,w17,w27,w122],[w625,w3,w4,w2,w17,w27],[w16,w4,w624,w17,w27,w122],[w3,w4,w626,w17,w546,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_115 : LevelN true stop_T 7 stop_d_7_115 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 311 [17522338171218285227,12300003345686150192,14605420655784557523,15841325356605420483,14107160570517929017,1861605891366762171,3511614961551530449,4371600006175600819,11329950269158669323,17992074790081442059,812404892882384445,13884794528424734906,16361779415861158067,1202662117337064387,12818101273277621054,16653760833258767072,2442109999489744962,8087057810317574174,8961602163971333749,5035678464474817248,1054599782558917780,3071985178280581853,16437605508387315946,8071576561464938145,13709570826605446112,2180272454757123042,12746167929380254434,4265951954204298804,12964559528836838355,3137663905516702526,1025329548362298035,15327547556459766603,963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_116 : List (List Nat) := [[w3,w4,w2,w17,w546,w343,w122],[w4,w2,w17,w546,w343,w122],[w3,w627,w4,w2,w17,w27],[w628,w3,w4,w200,w17,w27],[w87,w3,w200,w17,w546,w27],[w532,w3,w17,w546,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_116 : LevelN true stop_T 7 stop_d_7_116 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 286 [5443086931387396584,9490412948037022184,6812173590260410427,13297723322441578731,2034689883624900616,13279723889298549675,9851625146547922564,16912101512602716235,12747522026867700674,16653814767139819140,883864929617635141,17349064992030929124,3523006659997852720,1024072705607212600,7145820887620204089,8878759681052438755,14645197930955481587,14685742175236174367,7967398899204534499,15475725021920815388,16365011283626006212,3585763506082364944,3543824834550292750,4943877376716555132,16464095650501870492,10358200535995860149,1027036532286021832,4220058504]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_117 : List (List Nat) := [[w3,w4,w17,w546,w126,w27],[w3,w329,w17,w546,w27,w122],[w3,w4,w17,w546,w629,w27],[w3,w200,w261,w17,w546,w27],[w3,w4,w200,w546,w264,w27],[w439,w3,w4,w200,w546,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_117 : LevelN true stop_T 7 stop_d_7_117 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 416 [12908321363663643516,17502874040747117364,14518616099550657472,14086195047249647559,2177834812743515191,12932991987797254987,854518429623844276,4504132114273657886,12989142465245355532,5353166483297798978,12818101592137384936,5420279287128492848,11212832753750809395,8948102138916732028,796710763035899843,16378217664374059187,4344627509532177584,2025701998828714813,3522311601107287485,2074805091000124188,4310439356853427613,15216321793543549724,4169165418262683440,12910475686041602493,14688786171060868034,2033889518611057619,3585930470513967347,12698977593308958060,12811253080302206138,15219568417449297610,3585163527960342987,3585361248540279567,13452492550014882717,15839409917727542578,3520322539324300249,14606316202024293135,12366228289057688632,4148713530213342265,3330756132544393999,3475849841062190269,16793414774934278595,13633287985681870384,493556450172177]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_118 : List (List Nat) := [[w3,w4,w200,w17,w444,w27],[w437,w3,w4,w200,w17,w27],[w81,w147,w4,w2,w17,w27,w122],[w3,w147,w4,w326,w17,w27,w122],[w3,w147,w82,w4,w17,w27,w122],[w3,w147,w4,w224,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_118 : LevelN true stop_T 7 stop_d_7_118 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 385 [12951522456047436739,13599382600244965834,14183737516154907754,3729212698127446470,1293590564422491325,4229120513444922140,17355695188488545037,2065809397736385344,3587882061970191375,16369224770277067574,3653179274060542865,8878759680113053470,3728150419191247299,2061976973520986908,1144853554315453212,2070844622612934864,1953188068308401421,11181887518881565111,16505159886504172299,266751298848366225,1025690533067759115,12804940345404365595,6128865878186662721,5886689716133296395,824359990188945845,16437736103187542199,16263255504658919601,1966177610471537489,1988750719004136731,824354108618158521,16509663100841717943,3130206008713617041,10512838592433504299,10427329442508720554,12805230939254528459,12734406099494051393,3527518140350194105,11172193922688037113,14630947125817843227,383282835607367913]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_119 : List (List Nat) := [[w87,w3,w147,w4,w200,w17,w27],[w147,w4,w326,w17,w27,w122],[w147,w82,w4,w17,w27,w122],[w147,w4,w224,w2,w17,w27],[w87,w147,w2,w17,w211,w27,w122],[w87,w147,w4,w200,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_119 : LevelN true stop_T 7 stop_d_7_119 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 304 [11040963477692859625,1052923918209507100,2026111597767397777,1089327854133561630,2070867544035309251,17514386171743550748,4123488682835423536,824353018480792001,4486123157742270219,6044306670688149019,1958671542184360254,13189648295974254926,12689738237785436336,800263312996122193,11979004411996614171,13352640036846285545,3317779171026817505,13178821428922686363,11124980745441788385,1963097617006795566,12890598740703044926,18171518999262172414,2165139072689654195,3682832010859187779,11063261295171882676,18114567448632582431,16836212412497118781,16267251564317567251,4463968697359718801,11030128658664711126,33620484854031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_120 : List (List Nat) := [[w3,w147,w4,w200,w17,w27],[w630,w147,w4,w2,w17,w27,w122],[w147,w4,w17,w48,w27,w122],[w41,w147,w4,w17,w27,w122],[w147,w4,w200,w2,w17,w27],[w147,w4,w200,w17,w27],[w354,w147,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_120 : LevelN true stop_T 7 stop_d_7_120 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 349 [14642066539972604137,2291093181234387294,2237949694331002385,13371946973297161777,12795004387350465388,14644787568706288407,1066111570113935819,1808636140342799545,849802703582480139,14633691741069970301,12038129549787495833,795749415943745722,1228088023842540491,13189648144308220900,16437605508093145264,13348200773393166779,12732772559895125904,1948681217955531632,1946031900187333605,6791957867290055088,12818157481531883035,836740309092184556,3508554571599190283,16797926379740147211,10655810910208962737,1011920928223977657,1138056902162297009,17946723348559874873,4465617243267076496,17515505252211684342,4465823737479022992,11029193377635617559,10428382119991349649,16190973091683834654,16263030685724423858,135587260431801921]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_121 : List (List Nat) := [[w81,w3,w4,w224,w2,w17,w27],[w81,w4,w326,w17,w27,w122],[w81,w4,w224,w2,w17,w27],[w87,w81,w138,w2,w17,w27,w122],[w87,w81,w4,w200,w17,w27],[w81,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_121 : LevelN true stop_T 7 stop_d_7_121 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 324 [17600207298277350171,836312783054149936,11187474935559429019,11172193922680001252,10512842009081518875,1974424434953531620,17621253099116759893,12804218294004474900,1963078957608919480,5886234407063643166,1958663914322442558,6337751314847753598,1953325485452595684,13178821428921637787,2202270739986072033,16508818965545464240,1963097616865669555,13309278967542952990,1037033288515978312,4157635288140476612,3594085705326376091,9287611658772628715,9818986570300984371,17983035600733806489,1434678087633854225,17446679085596217577,1218625678647299856,4121612856160367422,16806889452591485230,6620321405415460353,1009336823406768608,16078046650444160539,129473848691]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_122 : List (List Nat) := [[w354,w81,w4,w2,w17,w27],[w3,w4,w224,w326,w17,w27],[w87,w3,w4,w148,w17,w27],[w3,w82,w4,w224,w17,w27],[w87,w3,w438,w4,w17,w27],[w354,w3,w82,w4,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_122 : LevelN true stop_T 7 stop_d_7_122 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 295 [6921505002960994790,1954039995998397710,2169425373702501406,4475341276780073956,2180271870259250149,1986564292621306777,2169396175498896686,2204903303987196393,2157762129966653323,14030529091247279908,4017659165480489191,17370233395753007503,13812840126874217744,14066932361106800927,8949633875849091015,18157125076935219475,16806951892016032017,13342920929522737585,16262693631315589522,16437605438121590354,16508819240490480049,11979008457800016307,4148957726590894569,13626798170874385385,16217065169390607411,16794197411144790835,2202592515963043344,16470863064811151842,12547286030713425568,2169360913817521829]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_123 : List (List Nat) := [[w631,w3,w4,w224,w2,w17,w27],[w632,w3,w4,w224,w2,w17,w27],[w3,w438,w4,w224,w2,w17,w27],[w3,w438,w4,w224,w17,w27],[w633,w3,w4,w224,w17,w27],[w3,w4,w224,w17,w48,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_123 : LevelN true stop_T 7 stop_d_7_123 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 340 [907261954392002457,16194326100871155468,11055666115586674112,16792810696971328283,868796385863985584,16815192953660115214,16072391804826531248,13590091472857778803,2007491678927821723,6564871229274978715,13380451345049082709,14668435958378379673,15878385029424081355,13676500301804952731,17571973658167853232,12747732602894661437,6129875978388741569,2203116785452620193,11028938985005714187,6682228113430974865,662557750936231067,1250693646000914665,16072440239024724827,1049542175186013555,6582874364401586447,878739642640361897,10786659497441923267,8349562718788686094,10511612034669666494,10683065603781212427,4474301208138222366,4487248879764256745,4492818781439111657,16264719397225908548,4490908325930645905,1096342395624219]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_124 : List (List Nat) := [[w41,w3,w4,w224,w17,w27],[w87,w3,w4,w17,w126,w27],[w3,w4,w2,w201,w17,w27],[w87,w3,w4,w200,w201,w17,w27],[w87,w3,w4,w201,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_124 : LevelN true stop_T 7 stop_d_7_124 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 327 [1963169095236656651,16263036183047904011,16437605438121590355,16263594528119828913,2443737426631955089,12819793740991656927,2157369217889419517,12933240248517847380,13169626161069322038,14393820792223088054,4021067390015490455,18091345155922802627,1292727582532506107,2021286247189655051,810103369913987257,4121040744992661683,10426041843243092766,1205007100761270749,3102148434395729419,833369607283223307,2243348535198031001,13659734042718880657,1293408412117080363,1220970414223716623,9502332375461883164,3679190328026275377,17947109398917912846,1223027435945191696,16798355902866591641,2242401617242897905,3103536030562074097,1025289314670023657,10869885000280502559,10440232607713321230,1049637338275353390,2003937]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_125 : List (List Nat) := [[w3,w4,w200,w201,w17,w27],[w3,w4,w201,w17,w27],[w474,w3,w4,w200,w17,w27],[w87,w3,w200,w261,w17,w27],[w87,w3,w4,w200,w17,w264,w27],[w87,w3,w4,w200,w264,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_125 : LevelN true stop_T 7 stop_d_7_125 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 481 [1295859953532256707,17374813772170993421,14540747024240793121,1293130205063025137,955027910904716305,12903371281708319711,1092981813721284818,10505722673988440561,949859366204424435,16109614538366914317,4679470777437508739,15648809323332439449,8869752883660140784,1726021262759956237,17691229029443514655,3312734936792030993,1085926147458408355,1095517325626503444,17586437862876328852,1099143377535957265,8664359132155974036,4679556230771270121,16365011330498278377,1051266826284096464,11039141883796468705,16806889452534829795,7196694850584035377,1093020188202224447,951248940325944817,944696178072690621,15840051778376941779,1138438981349805883,13962227414756084688,17785590608366259155,16357339695854653217,1134081320202334657,14108602258813606352,15258212842789919697,14668255021024474059,4679478792501106972,11230809504120253337,10502897269202141585,14499636082184887836,3526822854176917809,13659719939909030371,1088755241881508121,1085645381816941745,1220773653797520129,13631036049111177485,4679676075516688654,13964485705325461955,7862189908583107537,3679717780053103135,2025547755820216591,15209798544918327539,1223238691207057657,7185]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_126 : List (List Nat) := [[w439,w87,w3,w4,w200,w27],[w4,w2,w51,w17,w103,w27],[w4,w634,w2,w17,w27,w122],[w4,w2,w635,w17,w27,w122],[w83,w4,w2,w17,w103,w27],[w636,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_126 : LevelN true stop_T 7 stop_d_7_126 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 286 [3139870515742814441,3527137854610828697,4466648959352377241,979862306857019671,16794179381870494687,15114585922456007440,11736765668705639963,16725894999876627082,12820150454955028049,2473859493455866786,1025429458724464165,1029176151893541888,9287676153532777446,4892657282447435326,9286563177288623646,360308723981608254,13074483180581447006,7306296968469176547,16900502651388454974,16886994669675224656,6118731818577142449,11594617880844494478,16553919092595157547,1054592240537702049,7973030635115521314,741]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_127 : List (List Nat) := [[w637,w3,w4,w2,w17,w103],[w3,w4,w2,w17,w27,w638],[w3,w4,w25,w2,w27,w186],[w3,w4,w639,w17,w27,w122],[w3,w640,w4,w17,w27,w122],[w217,w3,w4,w96,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_127 : LevelN true stop_T 7 stop_d_7_127 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 350 [11732134693486875106,15770948754241987285,2454077698229150381,10354308869423517221,13414849611932695387,2453993084210559650,6783865859957460520,16984733420819717669,11725732569338416801,2187548429641294522,12325879289950678490,16551824972811971413,9359920958621093457,6562841263132988702,11249561633290080737,10049654056508951415,8950837722276738535,18193675991316659451,10087090695780076523,12928497193841327150,18103500712326228790,8697268489613506743,10049985873094085422,16649398027455032203,18095386060786952368,12798099413469461371,8875730009838393271,8073554672859425933,1202671171844900619,507622749173913265,7714960191037075467,8897759024355966171,13238243963294494987,18264240]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_128 : List (List Nat) := [[w217,w3,w4,w17,w103,w27],[w4,w17,w284,w48,w27,w122],[w358,w4,w17,w48,w27,w122],[w3,w4,w96,w17,w126,w27],[w63,w3,w4,w17,w248,w122],[w63,w3,w4,w17,w126,w27],[w247,w3,w4,w17,w248,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_128 : LevelN true stop_T 7 stop_d_7_128 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 384 [18103781374224436859,16056116428519374545,8897754475188322008,15202793495028968685,2243576368999637704,14966245318040758485,8933995949957259190,12820928734223367021,215682269751416759,16262693631267192347,16806966564341461173,3357859993410420305,413770083542762469,12745220102138239774,4463642429473300961,13342263755033273000,11133988524523773846,8897724643740970078,4121894805235550481,15784713068803226414,8871688405373548969,5843341012802529209,5829827816451689278,9463666891231566971,2187368121738613534,4053160189273027045,12760862763889097560,3608707877512618263,11605349063170515324,17358758688891121889,8867902588627030976,4446072849361867131,13371628883807810523,8868004909773721831,13081573167296380027,10041773087903152056,1043580677078307039,18173114643084180363,8863360576583863266,3349490916321716145,108]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_129 : List (List Nat) := [[w265,w3,w4,w17,w248,w27,w122],[w3,w4,w17,w116,w248,w27],[w3,w4,w17,w116,w27],[w271,w3,w4,w17,w126,w27],[w3,w4,w17,w126,w273,w27],[w453,w3,w4,w17,w126,w27],[w181,w3,w4,w17,w126,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_129 : LevelN true stop_T 7 stop_d_7_129 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 420 [5842713513280961403,6582973527149476747,8896781396823767916,8933853494440066334,8869759966185782139,8897943249444988849,17573396470548036493,16071444912886769725,16081927419349938579,16103697155631857027,12891483254123639379,16695260662950193087,17849935448662506258,12747365906376239421,7124620883009650943,10655254020433325560,7583487363016900083,13906006772444888079,18427621346536853499,13907036192684899264,13236511678955863537,4479972880171142935,10566090199933182572,2480373058408442658,10655476234763559532,13577345085739920938,14501022987735325659,13169056276803326943,13608744743642511046,2869091096578911451,4466922289596885885,17468173766105047721,15975084505421414973,14399898995943911632,1220937152338982583,12745765748420551647,16293578298368949654,15784513118861655472,15543813164090253163,8939123696132302519,1019698255046685346,16315453389757538939,13670327998529547698,4466920816541284022,2171033581788401530,15682624460934573019,14683624535902707120,14673817933180221111,13166762522570712763,13530188369333449910,15725996742837515958,9018416136809002962,12837149901105574507,3344904758352928557,4467188061739670460,7763109810525167610,3115923327427863147,1826340059]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_130 : List (List Nat) := [[w3,w4,w17,w126,w260,w27],[w454,w3,w4,w17,w126,w27],[w456,w3,w4,w17,w126,w27],[w3,w4,w17,w116,w126,w27],[w246,w3,w4,w17,w126,w27],[w246,w3,w4,w17,w27],[w100,w3,w4,w17,w48,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_130 : LevelN true stop_T 7 stop_d_7_130 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 486 [12933314948580076668,15193978616978026989,13551169014275102389,12933280089424449471,15975912506316539853,15274939980730581237,5466142116832074544,13551290659051880371,8933946481861255103,14318564706684337147,15822231651089761979,4232340479291929567,13900306450574848991,1138421125864997115,14059916119220017100,18157318484593065403,15548611176799407980,13245007123299421621,18144356365366451007,11677460067933486016,8880525292647391758,12225667335204618730,7719885809417616142,3716377252425151202,10730443982241543131,15842275472663363985,12825056525790702843,13557460737227231725,4196789427040664683,6641470227116974043,15851475479605787663,14968856582938407419,13551291679088114631,13551186124985847743,13587724957168762807,16121780415789642010,17127444132356889011,13906479791889823664,7713940325648667615,15784484464946557659,10469476378211351803,16631716594897849979,7843882888586793200,1111382899582425869,2287194977514010556,1142783989599042555,2139439757157449660,18283965206098722225,13239932988836536256,18148311327935674061,2276919239407156657,17127746898652221370,1111398979502608145,18121213844154859452,12896951164844095409,16100634920249074981,10672958020899252915,8139606387779839410,6589032513855773484,2344611460063]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_131 : List (List Nat) := [[w104,w3,w4,w17,w48,w103,w27],[w3,w4,w17,w116,w103,w27],[w3,w4,w379,w2,w17,w27],[w641,w3,w4,w2,w17,w27],[w3,w4,w2,w17,w402,w103],[w41,w3,w4,w2,w103,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_131 : LevelN true stop_T 7 stop_d_7_131 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 396 [14645139495175543643,6589036717447116559,8141317723314303967,3325643872867744556,2716389163520486764,16437564380613119579,16950974739077880610,6683618992585842267,14252697781866052623,6609945003572315586,13238249421872029486,15857168926606603701,13093582321726771123,8888834610750144447,1271617475730739195,1709029589538397019,2158842375661358715,2371794066566175493,13180371320046791210,13448279680489229216,12732444296008671922,11579012194295133120,3317761633814186766,838437050888958434,11736583766665244906,1054592309165877803,16365530880718542562,17447754965422124705,16290118992262128257,17436635627531147944,6627991727218228097,3246713994855164636,8897729309421183674,3146342773234200853,2144236977763573213,13524674010542562328,17371997102300445467,12789021980751498301,15914614821355855351,6597149034864663387,6562116150774577166,4544507086694899996,1563166178511664573,85]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_132 : List (List Nat) := [[w41,w3,w4,w2,w27,w186],[w3,w53,w4,w17,w103,w27],[w41,w3,w4,w379,w17,w27],[w3,w4,w379,w329,w17,w27],[w3,w4,w379,w17,w27],[w41,w3,w4,w17,w402,w103],[w3,w4,w17,w402,w642,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_132 : LevelN true stop_T 7 stop_d_7_132 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 356 [12745618028290249905,1539022799762249860,13166293005938805534,13020211435722170758,9823900583705490869,16234084766504499291,2390886669351539026,2404402900312924574,3320774459501240622,1054421352756666733,12748013852679006731,2355639938325723808,810262408621122098,1216178404382073630,16370219518277847870,12835453217256151840,1234180576635464112,16374537659012559122,7929499815420946962,3368325550863081649,7124583738915890155,1320081497315860265,1805379071020759474,858834239178715370,13912272220292103484,11721199332767374835,1054311094009372974,6378660720399621922,1575280995287441176,3740821483360818453,148630912583467184,815680062153765643,12136554840329083,556442155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_133 : List (List Nat) := [[w63,w3,w4,w17,w402,w122],[w41,w4,w17,w284,w27,w122],[w450,w3,w4,w17,w103,w27],[w3,w4,w17,w643,w103,w27],[w41,w104,w3,w4,w17,w103,w27],[w41,w3,w4,w103,w27,w186],[w198,w41,w3,w4,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_133 : LevelN true stop_T 7 stop_d_7_133 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 328 [16518696443097300197,816029294579015859,2164910154428048158,824353009028936676,13709486903521071287,13348136039662754587,11721249501711585505,12275474078120230206,5899471571100482209,6582879177032805922,17704031746891961777,6582874364399658269,5899492439610008033,1234288122218536739,12830212438371675154,1014389503987702565,17429270435645693531,11952935002103144865,2480676472375911054,12851966077951926875,14827191236915232207,6583204880968945597,6566911428696102235,6582931275310805218,1737758182448257899,1563054395991898332,1034451591779169627,17782641205282453425,3340405737265042717,6595590216279087979,9318474867862428552,6175942581070182491,16725825742882885902,12963700855489518353,6437946596649751013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_134 : List (List Nat) := [[w3,w4,w2,w17,w644,w27],[w645,w4,w2,w17,w27,w122],[w3,w4,w2,w646,w17,w27],[w3,w4,w61,w17,w644,w27],[w3,w4,w17,w644,w55,w27],[w3,w4,w17,w644,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_134 : LevelN true stop_T 7 stop_d_7_134 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 317 [3072196079532571426,12086107852875883026,11666487903452917690,11725732579040197390,16896114540564101755,12876048807786882992,4268857195323357159,8481527393434368,2171271246550982779,16263111815039294208,2371755045721681441,16470861113042041774,11725732554189431216,8894224095323595450,1963142461373927658,11718945264537117214,13437350026730934826,8871706332528360103,8908887709552456170,11725868999932289722,18157150198763153963,12856405922740682674,8873982091578552870,13814710423166366331,8876209013868442343,3174874098634385982,12832077274739096591,13904497144140819238,13907042805365820411,8870583500394953723,18282283222358356347,192]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_135 : List (List Nat) := [[w645,w4,w61,w17,w27,w122],[w3,w4,w61,w646,w17,w27],[w354,w3,w4,w61,w298,w17],[w647,w3,w4,w17,w27,w122],[w459,w3,w4,w281,w17,w27],[w3,w4,w281,w460,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_135 : LevelN true stop_T 7 stop_d_7_135 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 338 [4502348413206130611,16695377142060417506,16175590689384439329,12276293283509861154,1056017867199352482,16695378164053295027,16896277349488274337,12963530071103940528,6594872675694471093,16526836336158055454,13915498721585456560,15889127587760432573,6562126567808140728,10049038591374479537,10082305621958818247,3354039273584125710,12747310439444113371,13020821044603870840,12757461041585795376,15801878797206883088,16329276139053588239,2793321445806188480,16324438312974682894,14684209659137358019,16774172297771337928,13839034064545827777,2485402196116316648,14400479513941368716,14014617285134461128,10091737238921357278,14395713069692845148,14898206209587404485,10118195883002480840,13100629130622405995,828077790198626256,10154751283501506786,60556]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_136 : List (List Nat) := [[w648,w3,w4,w281,w17,w27],[w649,w3,w4,w281,w17,w27],[w3,w4,w650,w281,w17,w27],[w3,w4,w281,w17,w651,w27],[w652,w3,w4,w281,w17,w27],[w653,w3,w4,w281,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_136 : LevelN true stop_T 7 stop_d_7_136 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 413 [13990362846966182882,16288128054153121326,7935640661069014960,976415108426048140,14898205867007380493,2315088531251185864,14467777281894825998,13564272362186591182,13550803579682327740,15870118580122848267,3039582161252289724,2869493526709124034,2869493526598043602,14468037866134076812,14319419048918641115,16374680034484995771,13818133324000600241,14681929058743159584,8938306131952650440,801131319273763595,11664526172627264286,13312835161374292747,17010363102941549280,13886489639418648771,16117027096845007550,18357186512164666930,14064973856836948288,12356805052268662968,15209571770651390991,14042426818829009081,10127657957589062088,4680382511731753227,14466313248640053665,15620954948551363262,17854735731645038073,12300473579095329536,3877251337632290737,12325063262783376572,3714497799674137515,14056591175821570956,13887061350904017080,12757308755285186763,801887796630326048,17343564204035214204,16361782004712082240,13745514621824981185,16360224912480353808,795798000701202609,57521]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_137 : List (List Nat) := [[w654,w3,w4,w2,w17,w264,w27],[w3,w4,w2,w17,w425,w264,w27],[w3,w4,w2,w17,w425,w27],[w315,w3,w4,w2,w17,w27],[w3,w4,w2,w17,w655,w27],[w315,w112,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_137 : LevelN true stop_T 7 stop_d_7_137 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 303 [795785504800685232,10596454576833081545,3705126522559869707,4482969304785269611,5417321342505890635,1095699291084894495,13596590496048420020,2047755405415986358,5448529760335645457,2029749115676790603,1238290993718692651,1346771532238731630,5417290155994845515,7723135419620967601,7727639019248337377,1861641690029571569,4680050631976947613,16225080959231505633,7931596374892671673,15326279346589839691,1289913279259024861,16234172712264756014,12817643860086141023,1433470561736856036,1492909376587639694,14684832189760219982,1347339073447649200,14029478957132381051,10118298691714485528,1784517660676819981,10095030638611054876,1860422128073018385,65084478]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_138 : List (List Nat) := [[w3,w4,w2,w17,w480,w27],[w3,w4,w200,w656,w17,w27],[w3,w4,w200,w261,w17,w444,w27],[w657,w3,w4,w200,w17,w27],[w474,w3,w4,w200,w261,w17,w27],[w3,w200,w656,w261,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_138 : LevelN true stop_T 7 stop_d_7_138 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 429 [2517715682735469027,4472567908278515979,16398466111040959243,18289321546078009749,797341221647015186,3101585485012711710,2032036098279542969,16819198130945511651,10440396388957782771,13372048841439417103,15648760957837588882,1218713639829711771,1362648380873107774,13635840557392346301,15248517408763157532,4376862350428146992,14686554005840969020,15051888729326341075,16410460894568628443,11330138831127887248,13455836317346495483,3110788587897187292,13631176924038638507,12811574026030871485,4169163077007956954,12370011802238696893,4167734931966186268,15257416927928900563,12338688413649326907,12366103734186650557,3696679024685865651,14106189860932694784,15221107059672682033,16401438276895097803,4310195245141472194,3520639587367793603,13635793278391796633,3512187297090833677,17563401985817689547,12906926459072552066,15123946485190807762,989962598713381072,10141469953267797693,15839653367679539395,11316909305367432507,676947679699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_139 : List (List Nat) := [[w3,w200,w261,w17,w444,w27],[w657,w3,w200,w261,w17,w27],[w474,w3,w200,w261,w17,w27],[w3,w200,w475,w261,w17,w27],[w307,w3,w200,w261,w17,w27],[w3,w200,w261,w96,w17,w27],[w63,w3,w200,w261,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_139 : LevelN true stop_T 7 stop_d_7_139 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 465 [954231014219853325,11321146820061344704,16200965046615743645,16200504300287349187,15114322039407694784,10105054184527219161,15905536019378506765,13627344003976125627,10092211683030121771,13622559555912043709,2205987685633166781,940615760941595917,2165595615512038845,233796913001774364,993948426385952013,15259184956498051085,4089498069480845520,15259005705061862796,15212153609211925440,16199979046671294966,13898341275195542832,953651774814548177,13658306121744267731,990171505899650000,17049500962440133901,10091736820706217100,940562643738823979,10127484559345651084,1062035936756272141,15049864269960696799,1048227710586712283,15005041285471735053,1084818857596800176,14542352804804608960,15621809327890813139,16051061909655961808,16203609274113777350,16771634641694152896,13898341275205750993,15620957240320116931,16051337908783597769,2034698007809736761,14468041136339337775,3654883144696012350,10093397497829507853,15257523794730537758,14468327951803653424,2057034645581347288,14635589114389906316,13894100424181205788,13894110461818355921,17420416939730784465,17013733582313393152,17013505292708408477,14468674843440876684,15695582095240380865,15620957210406408649,2464834096579017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_140 : List (List Nat) := [[w654,w3,w4,w200,w17,w264,w27],[w654,w3,w4,w200,w17,w27],[w439,w3,w4,w17,w264,w27],[w439,w3,w4,w264,w27],[w112,w3,w4,w17,w264,w27],[w3,w4,w200,w96,w17,w264,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_140 : LevelN true stop_T 7 stop_d_7_140 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 374 [15064307294886739120,1121694460275146992,11228233340751622593,14127529320579543997,2027171657343743686,14605679178185257171,14606232494036138961,15257369753012710193,13623654693439746267,11331322511709441981,18209122782296153245,1221236093731718689,3653326618481521679,15216321922105209289,12954527173594329339,2032180903412825287,3586784791868742845,1088918507853324141,3729296270644462388,14127566754610791357,4310242932177189939,1125263964221722895,3112806744993275188,16793993242087120190,1049587984012753200,3114583418397068945,1221334466171574542,58857767415378707,10128939437854494014,971397707996401036,16334572620199019535,11321096272779542016,18090186681506976157,1021082439507833103,13636323592424754193,12974615103897728015,14629581324022513911,2084072530167056784,4121806530766029585,10101172302385851166,1841000935532335849,1709029317856565449]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_141 : List (List Nat) := [[w3,w4,w200,w96,w264,w27],[w63,w3,w4,w200,w264,w27],[w3,w4,w200,w17,w425,w264,w27],[w3,w4,w200,w17,w425,w27],[w315,w3,w4,w200,w17,w27],[w3,w4,w200,w264,w444,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_141 : LevelN true stop_T 7 stop_d_7_141 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 504 [688185343790203331,3394848578184465180,3741385096334266050,4312632328769843101,3682874743284642063,955030000022664207,10093002234101574540,8869752883621511454,12322353994169101084,13455578232758792637,1228827240057327890,1214486217340201771,14325603033886667441,14609335031794550478,14469714990632192689,11352479826088937937,11318000086365744123,8868082209246462177,13965317982641435073,14898416420853055950,1084538600507056625,1221338589100101844,1221618566388584691,12483398782628184335,1015870863643974699,17995607804476198172,10127630954222849856,14606316587790863403,13236380303846064584,14898402118617272554,13316799670895894209,7980993298807331862,4683405726430579484,6142333812550144449,17586447774731472780,11320318633429797952,1094649398635328271,4682003364490068212,10092900023329037329,3104122814789324587,17924679396832625041,3106518153672527634,1237237057631466511,14315568946550508572,14055641454416149686,1014171508553761009,14899050080660917419,13312876553546682054,2449608284879760150,1084818976503819281,15104417478833914068,944261525208158489,10092919677049227457,3318516640676387009,13452266501095230891,7804012810677848764,1089323188191317517,17573285284275802321,12325804258754389565,13896079524947143437,55992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_142 : List (List Nat) := [[w654,w3,w4,w200,w264,w27],[w3,w4,w200,w425,w264,w27],[w315,w3,w4,w200,w264,w27],[w3,w4,w658,w200,w17,w27],[w659,w3,w4,w200,w17,w27],[w3,w4,w200,w478,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_142 : LevelN true stop_T 7 stop_d_7_142 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 439 [76503043215720719,3151708356146433549,11352621456783511229,1088776809080754060,15117406169658936273,15695642204822114544,16199707146304868809,11366413936981236688,15049852442427576591,2084055695745937627,13901640137475661292,3390626451573099697,10096099410484248786,13663230905216146668,1220774281052483855,14542421838959320477,15184098416491499768,16074174868437385424,13896077380847979219,15053493791667310824,994077031350841552,940595986438347440,14468585470559129021,7848768012557537496,12325695829855505804,976415307636415501,940596650752969758,2201149769517927581,16396495240655736077,15114585932440580962,13912216404979991451,10633248430476923329,1022813180616347875,13344431653882902827,2033687732294454834,4121349810362766227,10596853437729171769,1362691802914557587,2520213420395512291,2202509863617958121,10655849392995689363,14900374786007951641,2024872803065796814,4089764464293110161,3682005038536921871,1014067664641931677,16253738565976047915,8867917102428656068,1842274515232168209,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_143 : List (List Nat) := [[w439,w3,w216,w4,w200,w27],[w660,w439,w3,w4,w200,w27],[w439,w112,w3,w4,w17,w27],[w439,w3,w4,w200,w96,w27],[w439,w3,w4,w200,w27,w42],[w92,w439,w3,w4,w200,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_143 : LevelN true stop_T 7 stop_d_7_143 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 367 [16801684123365339881,1362828438709113521,1022813242396555529,15677796909775396541,10452453078006054384,2176612314773664014,16789950536122938160,1216863664268847920,3718033999375487203,16401328311773553561,4168592839066905553,11366260541175512019,4679547536807608801,13812787661774722528,16072810171174097122,1264400490550922963,15195653120923459980,17983821718977351193,13365444731575789888,10096570738425925266,1842144566137646316,4121049906207994654,16420002028829402009,10489333361534380945,3321705547934438289,16214332079758823107,10127525616331567361,16419863868416248003,16234981814648910099,10487778183140283060,13371220909183675214,13344422092175580828,10570486391391177106,10096561628251679001,279590657573773598]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_144 : List (List Nat) := [[w63,w439,w3,w4,w200,w27],[w661,w439,w3,w4,w200,w27],[w439,w3,w4,w658,w200,w27],[w474,w439,w3,w4,w200,w27],[w439,w3,w662,w4,w200,w27],[w659,w439,w3,w4,w200,w27],[w439,w3,w4,w200,w27,w663]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_144 : LevelN true stop_T 7 stop_d_7_144 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 401 [1014207240873247201,10570244154509570844,18102570241288683806,13962029355180301329,11327082533200104510,2203070769259463452,17355064924403518352,17503540019949337917,3680260088608823682,951137008440369948,4148722475119547875,12899403980664529817,1282348114376863804,3654076318511698369,2021607219785687821,16126151124214157757,17355064924390201059,7897362014768023613,3585764605342332649,6787156849631038734,4148064967166497505,4166835956442085779,15046768058138086192,951019346620127707,3719144471132287203,10384897018552443661,11038579082961938891,10533806388543741709,2175776391010292574,3518210578693557644,13912625927299391822,14117918635177089432,14108387910255251944,17380256361636182216,16419871152711761469,13919234546769604120,3736]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_145 : List (List Nat) := [[w664,w439,w3,w4,w200,w27],[w439,w3,w4,w200,w478,w27],[w439,w3,w272,w4,w200,w27],[w439,w3,w4,w200,w27,w98],[w169,w439,w3,w4,w200,w27],[w439,w19,w3,w4,w200,w27],[w659,w112,w3,w4,w200,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_145 : LevelN true stop_T 7 stop_d_7_145 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 404 [2205044042907582953,16108418402547198208,3548441540791211491,5636469552651865118,15245556726829781473,3573907128358912281,1159888907270351900,15207826024592773134,1374473180031432896,949715061978305201,13654413853485576425,13658360146805588707,3652951375826685117,4310852847575032589,1374596318271254830,16075934432351031779,4315538119596251875,1157475758688693484,14466633193489109006,11317004015667809336,10093324196027479009,257518344446295537,4090160295237794995,14259395318804327182,3321091966524854760,1221351387059559827,11317820548537466563,14752064745060963091,15695284200452186382,14466666587604826304,11366310033719086798,1264406696881080787,11383694454528983436,944663093349982129,10092901947465797004,940561935279134913,13896068687433165964,17405319751556470984,188690]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_146 : List (List Nat) := [[w3,w4,w200,w17,w655,w27],[w315,w112,w3,w4,w200,w17,w27],[w3,w4,w665,w200,w17,w27],[w112,w3,w666,w4,w17,w27],[w618,w112,w3,w4,w17,w27],[w659,w112,w3,w4,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_146 : LevelN true stop_T 7 stop_d_7_146 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 360 [7749723452345163500,7691227556839340721,11335151319138487180,14055607008475843724,15619345162124870136,1264404892374399177,12759455414180613291,10127470696746629815,1783860982180514833,12356496052328369166,15699461215368057131,3426128313818423216,13896068687432564945,16771841023105830424,15053509142012547281,10095339564831922368,10093069004480220173,16112957427954534593,2202797645273407459,4148676808240239585,10572514799941204163,2203027229032642761,11009492089424034091,16180340551660593454,3317119622468331714,14469150503198187660,10127692969474308568,3111427347978449887,14630156558916132509,13745535680236023035,13925939064729246911,976169641879855134,16180425266618437004,16052483497425637618,17045153635215462857,1158567573798554860,3598933623619908575,13897778455885361377,10095030601931866328,11379489044805383137,2384059361]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_147 : List (List Nat) := [[w112,w3,w4,w17,w655,w27],[w315,w112,w3,w4,w17,w27],[w112,w3,w4,w665,w17,w27],[w3,w4,w200,w96,w17,w284,w27],[w3,w4,w200,w17,w284,w27],[w3,w4,w200,w96,w17,w480,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_147 : LevelN true stop_T 7 stop_d_7_147 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 384 [11352603154239425676,14042659646456536716,631045921465876712,13914091839217995404,17928751783297751240,16108423196030438400,10106351104936166387,1707193616395278529,16076725666936753275,12740942917245392115,18130719077957570815,17586379789597347468,10118195743380327741,1243267004308393741,17013504880335228044,1147325822598507548,15695548076938674452,1783860934692936985,10093002438245179020,8015828907973537473,2283779245658407169,4472832522168904638,2026231433745144883,3330855273274348265,14466064244184756681,17422616710850973969,13236529115017345936,11042486759681897239,14632636079311277003,10608734471005713355,1138057154495459571,14684990356369256761,14632510522253036331,1832041155453884687,18211631199205444377,14493421343318552354,10609090050627912142,17431617826936035635,3138051031860177216,10932905089321376025,101866117401]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_148 : List (List Nat) := [[w3,w4,w200,w17,w480,w27],[w63,w3,w4,w200,w96,w17],[w3,w667,w4,w200,w17,w27],[w3,w4,w200,w477,w17,w27],[w358,w4,w2,w17,w284,w27,w122],[w3,w2,w17,w284,w94,w27,w122],[w3,w4,w17,w284,w95,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_148 : LevelN true stop_T 7 stop_d_7_148 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 388 [13894219535625404867,2520305101320033016,17062762815568271084,940464251435291663,17553293268069649715,1085634756819750192,15675918755032805684,1445527999614279568,3102183055733881025,10131060197679482809,13894362598969655537,11374149950840708625,4510008503562265489,3884651760474712348,2218898788994630889,1014171581404721695,2067399804082655775,1589231968291217707,14619189607781939478,1783655081957048782,14330766352016870934,1084825515803664600,16220908238497979411,1237238781403140304,12766313042182005115,16281322657540872466,16264594755612303115,12890458012826040146,794515958638109104,1953219924551506261,12949286616139373371,11176539043558484307,800246111976828443,5520176309824214302,14142641730621804059,2181242153580907604,8121973031721188891,8121082715821740517,10771338528868994716,6168118660994651422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_149 : List (List Nat) := [[w56,w3,w4,w17,w284,w27,w122],[w357,w3,w4,w2,w17,w284,w27],[w4,w17,w284,w95,w27,w122],[w56,w4,w17,w284,w27,w122],[w568,w4,w96,w17,w284,w27,w122],[w4,w668,w2,w17,w284,w27,w122],[w3,w4,w498,w96,w17,w27,w122],[w358,w3,w2,w17,w94,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_149 : LevelN true stop_T 7 stop_d_7_149 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 346 [811786438754896651,3130768957391965723,2185338398365537547,5888739843644473833,10426975071886808320,2164899178257375673,5899911106094046060,3450916316294275509,795853663333507504,16109579544417615447,1953223324724009459,824359989868894987,12807080783315375077,1016568738433669889,17345248050332734437,1288226095747539245,795785883317638833,15037812754132021475,1228087490506047672,8319005255523200107,6131381628465519374,796698088392203441,3538324144426627249,4463274710676846515,2238585931177868159,12627513581994500606,13308896708845957299,797964734257346736,17379132375206772495,796680496092154849,1233435514446798812,4463264520819383067,5484007324243479727,12819871018387260430,10760297641159012528,7041731757700395193,1366]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_150 : List (List Nat) := [[w358,w357,w3,w4,w2,w17,w27],[w358,w4,w498,w96,w17,w27,w122],[w358,w4,w17,w95,w27,w122],[w3,w2,w17,w94,w669,w27,w122],[w670,w3,w2,w17,w94,w27,w122],[w671,w3,w4,w96,w17,w27,w122],[w3,w4,w96,w17,w128,w27],[w672,w357,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_150 : LevelN true stop_T 7 stop_d_7_150 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 422 [6642258724997149161,5972254424556625675,4994974023822666014,5828139236376830132,795786199779983797,1228087964516531743,795785882369130015,3389803902773463811,17387572475478208690,6658021266231795681,1953223312569053451,10657077123114474379,1946031934544943902,16109579544484229147,16472833952205151475,12917181404190494385,14144913914096782128,4903485320282262596,10432672428320377067,4517357486533542089,5495743183223387103,16109007413814029132,16472833938856922867,14088439138877722288,4014880480167740464,12732433398888106867,12784330706363936950,12734129206153393862,14086252941611305848,15037813255742468279,3535527707058032824,11474601819224729918,4818603785764968633,16068929232161418901,1259735834266824964,3330750477327636425,5899450052404018043,16111937261127274135,1842227031414051844,14826991943922726833,15914670001757375984,13958349454611058187,6174911974842883997,10378840073168328117,2187584421796483302]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_151 : List (List Nat) := [[w673,w357,w3,w4,w2,w17,w27],[w500,w357,w3,w4,w2,w17,w27],[w63,w3,w386,w2,w17,w27,w122],[w63,w3,w4,w387,w17,w27,w122],[w63,w386,w2,w17,w27,w122],[w3,w674,w4,w2,w17,w27],[w63,w3,w4,w17,w675,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_151 : LevelN true stop_T 7 stop_d_7_151 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 377 [14340832359782345180,13960526285248938176,6176037840889978781,3359060820341021710,16554606675033778635,4450784433269412017,11367570980893951199,96002422078984671,3139205655040298169,13887317952755833131,4268146572128891165,13279773053047583208,3350831554173601924,12892313594523700043,13167880894805359286,16738640989666326205,5417419936224885426,4272591208871301608,10022957451257885003,1612680868833340299,7723133160916733291,1494559235122244571,13267064310802930478,9839098556601536132,9693581160483408779,12891636527780784824,12383680297690837981,6302099901207472158,1014067542042903015,1721816005851436331,5425463250444688101,8898044898079160497,1011921555331264782,801096147940730547,18089571550307098219,13237164787815414579,16695038093103775671,307552694284464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_152 : List (List Nat) := [[w63,w3,w4,w2,w298,w17],[w556,w3,w4,w2,w27,w186],[w556,w3,w4,w2,w298,w17],[w354,w3,w4,w440,w2,w17,w27],[w354,w3,w440,w2,w17,w27],[w354,w3,w4,w508,w17,w27],[w354,w3,w4,w2,w17,w676,w27],[w677,w3,w4,w507,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_152 : LevelN true stop_T 7 stop_d_7_152 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 358 [10858989172688264677,6349602586320037150,6578451797889667561,12419710099052514062,5430123487797488731,1034620357223756257,7758324133465344712,12432969893066161083,13073592743370642875,900937288536447835,903353878145864027,2204154339887069196,11047867600826030485,14270879817218203285,14174622443448845024,17501201330086841952,13959508108609784914,351093511668478144,10431657138993933100,5408365816303586379,18333315014125620299,17349190335798078209,3388078367083323469,5433112516639894382,2182839878656766182,6995461511133946346,2157757149280403966,7971957239784480661,13093565995067263915,13068131883171186100,13035206619134909269,17515870252124202581,3052214720674455344,12805336699914365482,5418104775992783285,18064189589865828108,10432225378952741197,14607720452868254571,6585961403191970192,374201]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_153 : List (List Nat) := [[w677,w3,w4,w2,w298,w17,w27],[w677,w354,w19,w3,w4,w2,w17,w27],[w354,w3,w4,w297,w2,w17,w27],[w354,w3,w297,w2,w17,w27],[w354,w3,w4,w2,w17,w504,w27],[w354,w3,w4,w2,w17,w504],[w678,w3,w4,w2,w298,w17,w27],[w678,w354,w19,w3,w4,w2,w17,w27],[w456,w3,w4,w507,w2,w17,w27],[w354,w3,w679,w4,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_153 : LevelN true stop_T 7 stop_d_7_153 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 440 [868297861346146457,5619002156885166984,12347556655191902993,40749780939749739,16098232959817374555,15137969664619838468,5066000148935185590,868151351883542774,5578741226679331691,912837278257843307,12257744088803266350,17417216060579097355,13452751354880938317,885960926162104516,13971486285990249652,7713553942557279408,885884268418345835,2209891563430694251,3816823632413018892,885884269057930063,5407779767991344299,6104082130213428043,12818850606910626646,6587459582285276858,17514335516254493517,5899541024296902989,837874801370838459,12347651212225305515,5430016369479497243,6582938136077884251,6582938135810497355,12330410869637451339,5578652942373448494,5425530363374885739,5899646577551728475,12347545590401420795,14175248376081898270,1246239307227811312,6176051506856938411,7752549197745441550,12331431976905690459,13372798517817056347,16088006718517016708,3528206073693429728,6599093869654111051,13093850651237247835,3110744566230038837,1827224125191162777,11725685550512189673,10788670483792997134,17196356232255023646,8603416698939739]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_154 : List (List Nat) := [[w456,w3,w680,w2,w17,w27],[w354,w3,w4,w279,w2,w17,w27],[w354,w3,w279,w2,w17,w27],[w354,w3,w4,w2,w17,w270,w27],[w456,w3,w4,w2,w298,w17,w27],[w456,w354,w19,w3,w4,w2,w17,w27],[w3,w4,w2,w298,w17,w681,w27],[w682,w3,w4,w2,w298,w17,w27],[w683,w3,w4,w2,w298,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_154 : LevelN true stop_T 7 stop_d_7_154 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 417 [4681855951064079947,12819895660436864603,16797922703104185317,12901421160088154113,3110759373565004608,3036097271344941994,2158037451190561387,1993460669936956373,166058550003440435,885884218872314426,3102593983480808249,17349186023429564971,7935600012252287565,16083678852836092523,5619737931823313444,3797567127557433906,6578452128363323467,13448507951927077646,12779897774603441424,17411248375782845972,17304201069611769648,1290933503917155613,5434520569105199387,868088954136868971,7715041203792746888,10596003180843699376,12182569674578508075,16069492158873803162,3871208456699465236,13373077053689098435,13334174194751704726,7714267819330441676,10787622700753442233,5552398294984690825,6582456804895416141,13094663114671741781,10788766924897554629,10956145758163088601,12690036907155478809,13334046412585900300,1844972888622443410,153]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_155 : List (List Nat) := [[w3,w299,w2,w17,w103,w27],[w132,w3,w4,w17,w103,w27],[w3,w4,w2,w17,w518,w103,w27],[w3,w4,w2,w518,w103,w27],[w684,w3,w4,w2,w103,w27],[w199,w100,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_155 : LevelN true stop_T 7 stop_d_7_155 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 328 [4418860139162910694,14611026076199429343,16086203019510928340,5616554022286534436,12415769810417541762,5977646468482802911,16878834369575234732,17648013704008191474,5971542650864494166,15420852195677908581,10591838638221303289,11344600437196521951,8078888046336008189,2255701512113696732,16619954871889551317,16598894272275441074,135008988527195568,17358478065169384893,3034904646039591845,16310630613598763995,12746792992203236784,3268306332508480948,17429675960233777965,14582602945622167581,18041380586494752189,14996412515026194461,5616554022286535263,13495981711581045426,6583037750906543035,5918263235331385951,9684399168190042338,16505276711859019238,7299808467907379842,14590299078004556302,5619027519922822955,13701321551468342482,9389436521649677749,3108855225314442018,12413642389765955858,2214379222778127794,582728620]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_156 : List (List Nat) := [[w100,w3,w4,w2,w27,w186],[w3,w4,w133,w17,w27,w346],[w3,w4,w685,w17,w103,w27],[w3,w4,w686,w17,w103,w27],[w104,w3,w220,w2,w17,w103,w27],[w3,w220,w2,w17,w103,w27],[w104,w3,w4,w2,w17,w159,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_156 : LevelN true stop_T 7 stop_d_7_156 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 346 [5619019929046748859,15861049919493024914,13032216332181233089,13674915771502029515,13988303500705712619,3148627149672115754,3367561324515994686,13484546109895402156,3035472490251661630,2454077698229322272,12302495114823066203,12306345131170130604,11725863500283553210,6583906310297021051,6597327904406380219,2210157643839552486,12748191011942715067,8908888220963122853,1036368554962433258,13608801500570328748,5620251400427285724,15858104420313914371,15624617425962478606,14252421445593711304,1111665336101436866,17135014318237859271,10190428160310079728,14343925420769717389,14902178466393518322,15901274445981625845,3611309429020405596,17572218298871648220,14180372617840508368,4444062149753689290,14750378880955326943,2543968395931172349,8862454273596501164,8860567769792843692,14610861226371820764,14073657216179027402,5617593068274458106,13674536808543805426,7761323690144255317,13165918055083919119,107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_157 : List (List Nat) := [[w104,w3,w4,w2,w159,w103,w27],[w3,w4,w2,w17,w159,w103,w27],[w3,w4,w2,w159,w103,w27],[w104,w519,w3,w4,w2,w103,w27],[w519,w3,w4,w2,w103,w27],[w104,w3,w4,w133,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_157 : LevelN true stop_T 7 stop_d_7_157 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 382 [13849940137848101723,3232666251766713805,14221061249556069596,3199277513964838349,6655155163601145180,15399423163513986139,14685038591931696854,12748484067550223548,14790348753390328022,6583183990063478470,13032210450391742043,6616054783528846053,4746528317305011532,13676785415287272893,13426160651791515125,14248465314292399015,6619266000622839217,13123026742125742862,13093702639639268949,4746614598377063877,14827836981689303757,13093333845284337074,6583070913289110741,14343732202004102956,13673716883710341837,6612443093990752741,1113319285356355372,18211932597568732615,14750895965877539661,17707100264650198525,14718290733497801584,5466338312517367229,6612443094039937503,13094567055331686719,10218035562400242821,15914614682687491016,12890903030506708059,13675418681117880555,14658388149864035045,16505230685319711579,3319689892312363039,16743079960257649452,16267931996625841744,13617525957179031122,3084889649776484268,16094664515260236458,1017851290387331380,13478752181783945900,13523199358055539387,13478752184098860078,6574898506700290994,34]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_158 : List (List Nat) := [[w104,w3,w4,w133,w17,w27],[w199,w104,w3,w4,w17,w103,w27],[w104,w3,w4,w2,w27,w186],[w3,w2,w309,w17,w103,w27],[w3,w4,w2,w17,w113,w103,w27],[w3,w4,w2,w113,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_158 : LevelN true stop_T 7 stop_d_7_158 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 380 [7052579618446650290,12826532924804086728,17423508528314396194,5616493805428319053,2066094690713723587,12745939817719421868,13527605692078177830,15837517407124703157,14612706117032854216,12962023127470962107,12408347137892400059,12920253092758027180,13095001804898392923,12820546114875996965,12424213708973781541,1039113813028517087,13527524357117253297,9131926114848783211,3035964939588804268,14045039435377156206,11725732575549796010,14992288163183960762,13027449025456624601,18086737251537309631,18068946165263818557,12686390409441375053,2495628546978938815,2450523768798450218,4416933733120741793,1086510033165696332,12762820574156230308,11723180079737540263,13092493712450234906,1709031264312040980,3071786092537663829,2309819041535093278,1125235866758025038,12974689922479880660,17410143193172530613,3145116633970364736,5669257506028692154,13527488763508147215,1054984779489940753]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_159 : List (List Nat) := [[w308,w3,w4,w2,w103,w27],[w3,w4,w133,w2,w27,w186],[w198,w3,w4,w133,w2,w27],[w3,w4,w687,w17,w103,w27],[w3,w133,w309,w17,w103,w27],[w3,w4,w133,w17,w113,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_159 : LevelN true stop_T 7 stop_d_7_159 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 344 [5830572318963672354,11721214128302045966,6595537771859206670,13448516133949690088,15861304116548379042,15883030735673318477,9131924401113121052,12462390294749038764,1998386340470319816,14046867888133861051,14253261609851665727,16986503769622519237,3367442019046312643,13481221728057080748,16297438597771045922,2504813021916955137,6660098635802223570,7920826705761807469,2315415365534622317,1006192527256248955,16892136801461558333,1102854203798071844,310184665445747360,4962686390927155114,15838965950822873553,13599672049344772811,11361457037077045471,2066101430783263967,12422139411641458604,12442320909023790303,2495603477876482063,4682154964225942107,11331326842767032570,6610511295031540571,6562846646729969438,12802190361124018714,17703962788874178037,16077387897109193805,12807035967591791428,6591998112430758843,170]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_160 : List (List Nat) := [[w3,w4,w133,w113,w103,w27],[w3,w4,w17,w113,w103,w27],[w308,w3,w4,w133,w103,w27],[w112,w3,w4,w133,w17,w103],[w3,w4,w133,w311,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_160 : LevelN true stop_T 7 stop_d_7_160 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 388 [63616517142389218,4682126174661440738,13536628676333992410,1133882075030175989,11821840562128271828,5617131861613127098,13524808572665314500,2070736343273436603,7791484920072090639,2717273829755790351,12838755534462129586,13092550922768950709,15975410357016353557,16551871415037525427,12758955309061462802,12745568569235936693,1565598298201257397,16887191357861100302,13428350564126011936,13479761573062578597,11721214111048752059,18061040763409662478,15398345905165493325,1563131650512315835,16094644724674387803,70028728294351188,17925939207004491677,16873759309603480909,11718945264520720928,63615415316509226,14561349231348607522,6605655830586986410,13536619469844757932,16106083868792126155,18059809299015576644,12811530742091417613,18137496394200862203,3599255351269745997,2001223088506871644,13321930776069131024,14142674135603551163,17379938500236554746,12401436600740644173,3103859394922396353,1707166287885607409,12769198028335894001,1905809822187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_161 : List (List Nat) := [[w3,w4,w133,w17,w27,w186],[w3,w4,w133,w27,w186],[w198,w3,w4,w133,w17,w27],[w198,w3,w4,w133,w27],[w556,w3,w4,w133,w17,w27],[w3,w221,w4,w17,w103,w27],[w221,w4,w17,w103,w27],[w3,w222,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_161 : LevelN true stop_T 7 stop_d_7_161 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 414 [7718075107764870828,13500403848761947569,12442543874552606798,3367561324523334684,6562243499372425644,13094193590194347195,14392302348590099387,18071476269893140970,6115728568676537421,12699794249164241844,13901398197105638331,11911453373258329018,8915855933279681467,1436999862656355003,1436956500316527663,7227708725776855265,5616236864965676716,6115812488269205924,2214562988130560949,14047078067813162668,16917566252705922747,13503284801305766832,18134876107493978203,6583131651480231515,2214411022542527275,6682405458728980059,6563351805583711339,2025683440790911835,13457226671299763372,13092345769088437179,2371059148689617349,15073477252315123195,2656878716610618056,3180325122001258716,15627405807680912251,16094788152949200323,6674942494877949012,18095382831095249708,18121197904920902509,16291692149418148205,3179457579756736432,2185617826410496735,8010826846835774175,12824893823147030453,14275838796545110735,2240874092836158331,17303357065543777045,17492538534991223821,17388747800386156589,7052404111872676429,4466170181164971952,17852185221413188091,12402725219775219229,18068858948506738604,59070439965]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_162 : List (List Nat) := [[w3,w4,w17,w146,w103,w27],[w3,w4,w146,w103,w27],[w3,w4,w2,w17,w520,w103,w27],[w4,w2,w17,w520,w103,w27],[w688,w4,w2,w17,w103,w27],[w3,w2,w17,w312,w103,w27],[w689,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_162 : LevelN true stop_T 7 stop_d_7_162 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 330 [16072818964924689659,2284133240218262354,6353999821075256287,12760870040314950113,2283641394465546175,18112346698873436989,16217035613285101947,16221538222307415472,18092562385150349732,5616099644803247999,5616329918714797846,9375928402782673890,16105468167206740447,13096381937172330529,13268131700798791167,1469544662702751671,13897952448090307451,12962815587584646797,6594615985404006885,13442584843496282200,7306335396291107607,3266717652677473717,16536797703347475757,17703897714792850818,6214493863938192717,16611075965776190334,9359902966097241688,5629884522775635230,12819529676327118565,12759234848619154117,4490336960233426421,9826385328706707025,3073026710179203148,5665913880563057386,16730408494316028453,65951274571935313]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_163 : List (List Nat) := [[w3,w4,w2,w311,w27,w186],[w690,w3,w4,w2,w17,w103,w27],[w3,w4,w691,w17,w103,w27],[w3,w4,w691,w17,w27,w186],[w692,w3,w4,w17,w27,w186],[w693,w3,w4,w2,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_163 : LevelN true stop_T 7 stop_d_7_163 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 286 [6155029115292226536,9287898534247851341,2214510862613761525,16518846565726884069,12442404239699762098,7672862237751151948,6608581334384204588,15765631342901349646,16984435071403800792,13093576829400959682,12892608167090633660,11721196556994198453,16285264750292181518,13483403513388772276,16909942084453972908,3102596113776944560,12807085033616210858,2210157605739149035,13093289808643174059,13475029227560196884,3367474463105789131,6563070344732979628,12374684202668478139,1015193498690391739,3151135366877093548,13479637711935577772,14405803471978540158,12329365764186221706,16984687525924091569,13455267720577398448,8064735179651541942,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_164 : List (List Nat) := [[w690,w3,w4,w2,w27,w186],[w3,w4,w691,w2,w27,w186],[w3,w4,w691,w27,w186],[w692,w3,w4,w27,w186],[w3,w395,w4,w2,w17,w103,w27],[w395,w4,w2,w17,w103,w27],[w694,w4,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_164 : LevelN true stop_T 7 stop_d_7_164 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 261 [7740424329467006651,13046571111722693035,7727803931569339227,3367403132285594539,12330481975830453932,1923403914496879437,16917961660527520683,13500584138767248512,16986803442388021518,16984968355734743745,3367518229629102791,4561789212987037361,9606265878902131645,6179190666310115614,9566179003666055903,1034324679628793032,3255371062147638726,14680350879584598150,10762402121959979963,14041993096156233349,6046115855835313504,16984170970098875166,7320009360922459731,2495827410334672910,3338270913612549672,12826850011289816616,16599806138235833899,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_165 : List (List Nat) := [[w3,w4,w695,w17,w103,w27],[w198,w99,w3,w4,w2,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_165 : LevelN true stop_T 7 stop_d_7_165 := levelStep_fast (nl := 758) (nx := stop_x_6) (decHints stop_P 104 [2675717220412041250,4520239983877596574,13414867212815729381,13483307700467186338,13095161174702810555,13095161177606675387,2210284321283726267,14611959473438920280,12442462720036626826,22160746712058568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ stop_d_7_16) ++ (stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19))))) ++ ((((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ (stop_d_7_23 ++ stop_d_7_24))) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)))) ++ (((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))) ++ ((stop_d_7_35 ++ (stop_d_7_36 ++ stop_d_7_37)) ++ (stop_d_7_38 ++ (stop_d_7_39 ++ stop_d_7_40)))))) ++ (((((stop_d_7_41 ++ stop_d_7_42) ++ (stop_d_7_43 ++ (stop_d_7_44 ++ stop_d_7_45))) ++ ((stop_d_7_46 ++ stop_d_7_47) ++ (stop_d_7_48 ++ (stop_d_7_49 ++ stop_d_7_50)))) ++ (((stop_d_7_51 ++ stop_d_7_52) ++ (stop_d_7_53 ++ (stop_d_7_54 ++ stop_d_7_55))) ++ ((stop_d_7_56 ++ (stop_d_7_57 ++ stop_d_7_58)) ++ (stop_d_7_59 ++ (stop_d_7_60 ++ stop_d_7_61))))) ++ ((((stop_d_7_62 ++ stop_d_7_63) ++ (stop_d_7_64 ++ (stop_d_7_65 ++ stop_d_7_66))) ++ ((stop_d_7_67 ++ stop_d_7_68) ++ (stop_d_7_69 ++ (stop_d_7_70 ++ stop_d_7_71)))) ++ (((stop_d_7_72 ++ stop_d_7_73) ++ (stop_d_7_74 ++ (stop_d_7_75 ++ stop_d_7_76))) ++ ((stop_d_7_77 ++ (stop_d_7_78 ++ stop_d_7_79)) ++ (stop_d_7_80 ++ (stop_d_7_81 ++ stop_d_7_82))))))) ++ ((((((stop_d_7_83 ++ stop_d_7_84) ++ (stop_d_7_85 ++ (stop_d_7_86 ++ stop_d_7_87))) ++ ((stop_d_7_88 ++ stop_d_7_89) ++ (stop_d_7_90 ++ (stop_d_7_91 ++ stop_d_7_92)))) ++ (((stop_d_7_93 ++ stop_d_7_94) ++ (stop_d_7_95 ++ (stop_d_7_96 ++ stop_d_7_97))) ++ ((stop_d_7_98 ++ stop_d_7_99) ++ (stop_d_7_100 ++ (stop_d_7_101 ++ stop_d_7_102))))) ++ ((((stop_d_7_103 ++ stop_d_7_104) ++ (stop_d_7_105 ++ (stop_d_7_106 ++ stop_d_7_107))) ++ ((stop_d_7_108 ++ stop_d_7_109) ++ (stop_d_7_110 ++ (stop_d_7_111 ++ stop_d_7_112)))) ++ (((stop_d_7_113 ++ stop_d_7_114) ++ (stop_d_7_115 ++ (stop_d_7_116 ++ stop_d_7_117))) ++ ((stop_d_7_118 ++ (stop_d_7_119 ++ stop_d_7_120)) ++ (stop_d_7_121 ++ (stop_d_7_122 ++ stop_d_7_123)))))) ++ (((((stop_d_7_124 ++ stop_d_7_125) ++ (stop_d_7_126 ++ (stop_d_7_127 ++ stop_d_7_128))) ++ ((stop_d_7_129 ++ stop_d_7_130) ++ (stop_d_7_131 ++ (stop_d_7_132 ++ stop_d_7_133)))) ++ (((stop_d_7_134 ++ stop_d_7_135) ++ (stop_d_7_136 ++ (stop_d_7_137 ++ stop_d_7_138))) ++ ((stop_d_7_139 ++ (stop_d_7_140 ++ stop_d_7_141)) ++ (stop_d_7_142 ++ (stop_d_7_143 ++ stop_d_7_144))))) ++ ((((stop_d_7_145 ++ stop_d_7_146) ++ (stop_d_7_147 ++ (stop_d_7_148 ++ stop_d_7_149))) ++ ((stop_d_7_150 ++ stop_d_7_151) ++ (stop_d_7_152 ++ (stop_d_7_153 ++ stop_d_7_154)))) ++ (((stop_d_7_155 ++ stop_d_7_156) ++ (stop_d_7_157 ++ (stop_d_7_158 ++ stop_d_7_159))) ++ ((stop_d_7_160 ++ (stop_d_7_161 ++ stop_d_7_162)) ++ (stop_d_7_163 ++ (stop_d_7_164 ++ stop_d_7_165))))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 stop_l_7_16) (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))) (LevelN_append (LevelN_append stop_l_7_35 (LevelN_append stop_l_7_36 stop_l_7_37)) (LevelN_append stop_l_7_38 (LevelN_append stop_l_7_39 stop_l_7_40)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_41 stop_l_7_42) (LevelN_append stop_l_7_43 (LevelN_append stop_l_7_44 stop_l_7_45))) (LevelN_append (LevelN_append stop_l_7_46 stop_l_7_47) (LevelN_append stop_l_7_48 (LevelN_append stop_l_7_49 stop_l_7_50)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_51 stop_l_7_52) (LevelN_append stop_l_7_53 (LevelN_append stop_l_7_54 stop_l_7_55))) (LevelN_append (LevelN_append stop_l_7_56 (LevelN_append stop_l_7_57 stop_l_7_58)) (LevelN_append stop_l_7_59 (LevelN_append stop_l_7_60 stop_l_7_61))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_62 stop_l_7_63) (LevelN_append stop_l_7_64 (LevelN_append stop_l_7_65 stop_l_7_66))) (LevelN_append (LevelN_append stop_l_7_67 stop_l_7_68) (LevelN_append stop_l_7_69 (LevelN_append stop_l_7_70 stop_l_7_71)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_72 stop_l_7_73) (LevelN_append stop_l_7_74 (LevelN_append stop_l_7_75 stop_l_7_76))) (LevelN_append (LevelN_append stop_l_7_77 (LevelN_append stop_l_7_78 stop_l_7_79)) (LevelN_append stop_l_7_80 (LevelN_append stop_l_7_81 stop_l_7_82))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_83 stop_l_7_84) (LevelN_append stop_l_7_85 (LevelN_append stop_l_7_86 stop_l_7_87))) (LevelN_append (LevelN_append stop_l_7_88 stop_l_7_89) (LevelN_append stop_l_7_90 (LevelN_append stop_l_7_91 stop_l_7_92)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_93 stop_l_7_94) (LevelN_append stop_l_7_95 (LevelN_append stop_l_7_96 stop_l_7_97))) (LevelN_append (LevelN_append stop_l_7_98 stop_l_7_99) (LevelN_append stop_l_7_100 (LevelN_append stop_l_7_101 stop_l_7_102))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_103 stop_l_7_104) (LevelN_append stop_l_7_105 (LevelN_append stop_l_7_106 stop_l_7_107))) (LevelN_append (LevelN_append stop_l_7_108 stop_l_7_109) (LevelN_append stop_l_7_110 (LevelN_append stop_l_7_111 stop_l_7_112)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_113 stop_l_7_114) (LevelN_append stop_l_7_115 (LevelN_append stop_l_7_116 stop_l_7_117))) (LevelN_append (LevelN_append stop_l_7_118 (LevelN_append stop_l_7_119 stop_l_7_120)) (LevelN_append stop_l_7_121 (LevelN_append stop_l_7_122 stop_l_7_123)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_124 stop_l_7_125) (LevelN_append stop_l_7_126 (LevelN_append stop_l_7_127 stop_l_7_128))) (LevelN_append (LevelN_append stop_l_7_129 stop_l_7_130) (LevelN_append stop_l_7_131 (LevelN_append stop_l_7_132 stop_l_7_133)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_134 stop_l_7_135) (LevelN_append stop_l_7_136 (LevelN_append stop_l_7_137 stop_l_7_138))) (LevelN_append (LevelN_append stop_l_7_139 (LevelN_append stop_l_7_140 stop_l_7_141)) (LevelN_append stop_l_7_142 (LevelN_append stop_l_7_143 stop_l_7_144))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_145 stop_l_7_146) (LevelN_append stop_l_7_147 (LevelN_append stop_l_7_148 stop_l_7_149))) (LevelN_append (LevelN_append stop_l_7_150 stop_l_7_151) (LevelN_append stop_l_7_152 (LevelN_append stop_l_7_153 stop_l_7_154)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_155 stop_l_7_156) (LevelN_append stop_l_7_157 (LevelN_append stop_l_7_158 stop_l_7_159))) (LevelN_append (LevelN_append stop_l_7_160 (LevelN_append stop_l_7_161 stop_l_7_162)) (LevelN_append stop_l_7_163 (LevelN_append stop_l_7_164 stop_l_7_165))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1116 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w13,w1,w2,w17,w27,w122],[w14,w4,w1,w2,w17,w27,w122],[w4,w1,w15,w17,w27,w122],[w12,w4,w1,w2,w17,w27,w122],[w12,w4,w1,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 413 [12818588553113701917,8962010361396986339,8551884527171423,16484272216344496223,16950173762824445537,4268141665700351547,5711096153695468400,10516948307484402616,4005936997207611,17544961055716673823,18127542418340019272,8011914459955069926,7565307784670113656,4497160336307256519,3739837030099775712,4259957880719000571,8969183550031462414,18121522774114320607,65021387059559292,16704686030413787831,15199785833561355874,7392928516016207623,7739073355746850592,1134114799840210795,14996175364926668829,4259593378649840641,296687334662987790,2188754980964420622,70942349409008416,18121579948718493564,152668268911904015,4499106778210486030,7070217174309597823,16209283955031933470,2314392876845236928,7282076636376940467,65024567566336550,1058195321339804103,2767186059911954663,11191726277935452383,14537559947835579388,15572881878187357807,13046771878951456631,1103653171974550214,743503461]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w70,w4,w1,w2,w17,w27,w122],[w4,w1,w2,w17,w29,w27,w122],[w79,w4,w1,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 326 [12813554253047872315,3387238765840888755,8337216800194421695,16408930440922795579,4005941292121953,16466537667784609284,17602112495638560352,2191133677772862696,16442185256676492288,3462770165280943713,17938088425183446171,17864497488939807191,3346175375226209307,17632128119524585483,7057394729739151113,17358932245232906711,7712048256475620877,14773989200984174596,16079652085817987843,893481051243132512,6980313842170232023,13316412707305889382,2178363426491052499,3387238757986671901,8337206973309248447,4300158417807085115,1080879558760314382,6986285953823542790,508345897516805108,8412472573266100799,12514689127617096523,482131856252688471,12488033476331089262,486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w88,w4,w1,w2,w17,w27,w122],[w87,w3,w1,w2,w17,w27,w122],[w536,w3,w4,w17,w27,w122],[w3,w4,w322,w1,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 416 [15500578978179543511,8194790992580209,10511127784086010999,8679781511323509690,13515829201345603431,7053911230194647267,8680482565723194398,4035475972827866670,4836978527683216176,5225979334843844142,13806704295996011444,8064626831124022197,9165979857543476154,8029650146365071831,17420171657739177060,17994610844859216712,7780242932271919048,17795628563942818495,12964515186082520588,13793388758088765118,905438771225569783,14255136603257392825,881421258489709540,14317158849830122268,3110648465563860035,11664057139117339312,16335980326647635448,4514680536392204450,17004725764567657468,17503920813266498026,4879497314553686608,15500610654411627835,2194451379649984369,896435710643878900,4878589293080953303,14161216215162232391,308135677064606784,14127339342788314992,4176049000390538928,12985137150903681255,4841863019095307318,9705473004875827272,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w3,w4,w322,w1,w2,w27,w122],[w3,w4,w322,w2,w17,w27,w122],[w3,w4,w322,w2,w27,w122],[w3,w4,w2,w17,w211,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 472 [16663573458838844535,16659632538400537584,16647257949712380658,8664659928726073536,3424120229225331775,904459161659260743,14158309201255283191,7234664209500629815,3346371230540720908,1040453621806692143,14660047482939815801,4373210442310381515,9741018293781852271,15110094873668150388,8577982297997029809,4547258447130490635,8743553226148409784,1953747754020576121,12804889605999682619,1953202258599034433,3110609773026581660,5886998228865495271,1953397975151353371,16076455450052795897,2011453107463110049,16859821110493177115,10511882077451903410,4490284402271694959,4594787742078746484,3420215049954216952,8752815638803084023,4554480561759667227,800247191154738508,2157428463206773215,15926691027972594475,6157248876777168155,16070805201182207755,17703772228345762993,9129050738271425906,1041508486064795406,12614151609930475339,16948429908270124664,5143664885114364404,10180616500153371864,13221799617885975564,11273274214616374386,10015087190553644491,6987206126576875711,5248013823876817143,8275132854527790221,15913326174424051470,147655820]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w106,w3,w4,w1,w2,w17,w27,w122],[w106,w3,w4,w1,w2,w27,w122],[w106,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 435 [2097958147497605995,15470115093824648116,14929288088788615633,13462601543877396151,1042407303635453542,16710874828974748100,7816132190955173553,17780157172396421319,18075126099716402016,4748818101260094816,898124561248056223,15471761062813490359,15477941486761988551,13317397770826667706,10317313605141975270,1152054449997266894,2159437247423946614,13308664438916480123,14297636713484694486,4500907934714230646,1043378154832295311,1041388038077343549,16999959308646774287,13821184486226652156,3350132209752197342,16646132050548387919,12523234249507549936,17523448750771391357,17523362989367728925,13020983148850031922,15308247325721473972,12330281899586204737,5412588929252277051,13385714714443379499,15326003704546139642,3671765045216816522,8377592353192205580,9034024346493179407,5588729606333038391,5407121896342769167,1046995985809847823,3418479263332354775,16577545784491307843,3023620993404243776,13032023451730488708,2158543975807402189,5714700549788595163,3394619749428810176,4841142828438068723,3407773575254571181,14064534031298769091,12480302232861078704,137556168]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w106,w3,w4,w2,w27,w122],[w531,w3,w4,w2,w17,w27,w122],[w3,w4,w1,w17,w48,w27,w122],[w41,w3,w4,w1,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 405 [1084239477671425551,1084911151698895094,11242385184695190782,211721603570859535,18290015138770792365,18306975143688539954,9358364540415211368,16211507169901535485,6800702822633403183,17358578525244100525,18073033132158725600,357123434846490592,15217437673621880335,1040383409797399290,8775764644423235103,8952904782875162524,15986967742021840142,8367254633241345495,16263593773713791886,1948681066785619521,12891934334500726062,18018681097000161,12712392087791230813,13240714603138843718,18090889025417603960,7719380919735315325,8965337208771526880,13005302769538024683,16076561220708399951,2158551017249562017,11285026461654824155,13262937585258175612,2794121519544907711,5210581266226207274,13245007099009371170,8965297468404580582,3319072395407354987,703089218029030919,16153007445428415278,6774027410257872561,1009947638337912836,16150154695559286280,2173066288658934592,7731497391696754356,1111011757882559339,3038256458152379786,8490494525458498]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w1,w200,w17,w27],[w354,w3,w4,w1,w2,w17,w27],[w87,w1,w2,w17,w27,w122],[w4,w533,w1,w2,w17,w27,w122],[w4,w1,w534,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 404 [450905338204807270,6919314567416119392,4752457857946222832,136268759368145948,16121230740316938283,17422386038342287265,14649116671967468317,1009084149627155871,2017876582659526603,4667535763307610127,10431663532717927180,1035866604049288043,7369683526708915051,7400036971830207204,7740394742202263220,5093822327880360166,7731027663694473288,13165909257405718299,6341620993404706292,3616885565324749656,5224152732621357087,2158143821689044971,16483422978732668108,3880905563503004737,18356603771028419563,15122838088164958087,3813154756189113410,4489038596765110751,16487519016063529231,12690303606021426241,13898367032928247054,9005928619666805239,1010792067816874747,15009376884561600605,15217107896203873797,7862710806197984629,11718970789938906071,12908126173611282434,9130799947113962559,14106415290687389367,16968714010238970679,4429146326192089980,15526671948411960295,12911392223529811571,18103692508276157247,16465037]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w536,w4,w1,w2,w17,w27,w122],[w536,w4,w1,w17,w27,w122],[w4,w322,w1,w2,w17,w27,w122],[w4,w322,w1,w2,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 343 [8787895544724843264,16203139968662295007,15122873145218090177,12748351348614237710,9001349592246632462,506388884368358651,15526335624837850887,482131631828770419,16158086447627263246,15195826014033862688,8074518175170371107,16645558264693399031,1009864057189922560,4503232557700419563,16662605373734379999,4353640995585927714,15293164552397286178,4878589450212613441,2158601651729233140,14141379861808669948,1041987236731876087,7233032258423406820,5305033783642632388,896436745590504895,13781939419634404935,1027351831471731790,9277665972813565512,16982544165328122942,9577807217340841023,1142781391969240196,5539954434263348038,8590464353735297096,897279757475327805,17370228677999262919,9741130896008856326,8859404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w4,w1,w2,w17,w211,w27,w122],[w4,w2,w17,w211,w27,w122],[w106,w4,w1,w2,w17,w27,w122],[w106,w4,w1,w2,w27,w122],[w106,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 505 [7058525128513322679,9548787861554114788,4499991536327213252,1041408930795009908,12918418029951061624,8939205655134497590,879271424987184587,5208490001273156547,16666824720069477388,901797204043658176,5052843838959470652,5209942810613546766,12991535494570708040,1138628114847571578,6986411984535390961,15262914694189959839,14829633149021812860,18311071699686969544,15120289582579556331,17852534863788969537,2157258434981381106,15332589090573969199,7809459509557377754,5670954830764356399,6986467585928679091,5206673400144985780,8601063804954217544,18433760452862090739,5438056918674587165,15496472545955642015,4841212235163562954,13519578273807155135,12481791039898962422,10003676691759836956,4326889368460710973,903766874912768964,1147042410397664047,2160672135249354998,12618512047376653711,3673481352937468383,15451675493575638076,16047414807927635637,2158876460242423475,5628928473069090669,8299919353937636669,6718594035771176764,3412950321867067309,4887301956389647091,4272585594617984527,18065027850042040564,9848610844317797164,1095741454150249901,4927206689597354822,4667000817090164239,12682944918067147788,12481791078792441332,12484874478480980751,3390155826559375432,2307809554019059]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w531,w4,w1,w2,w17,w27,w122],[w4,w1,w25,w2,w17,w27,w122],[w4,w1,w17,w48,w27,w122],[w41,w4,w1,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 328 [8576931702650696823,8583911399095218044,16683387408953623540,3471695627249074017,16683384601153783623,16437629303547706949,16149068244683079301,508345880231862337,206889617771987679,17652970225710341638,16149389911659152444,342357194760560880,3310709089796234760,2180355761866276976,5215028686794949858,14929225858425964559,9236318992086093495,2158363593739554740,7729497265379437454,13814809227798497148,17540126421224060607,882921602395615136,7850609571973828603,14396040842698424111,13262961261131133680,16082356266424398031,16172672677534632450,342357194823622704,289142979493760515,16149384085591966528,16085625446154121264,18212486223959441410,288497502146126496,4759744115381240590,33165994238787]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w41,w4,w1,w17,w27,w122],[w3,w4,w74,w17,w27,w122],[w3,w4,w2,w17,w341,w27,w122],[w3,w4,w321,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 356 [12736230318286233392,18387972361636417358,1004479682501996786,1099125257046983321,2470303856028749386,13591700172104791052,13297458033728695796,2631373677965123830,9948208176670116894,12878538892693683003,4309995368109162723,3102482492707639134,18181312899597012779,2192426172111897871,5834099673024892459,1139688947949383211,2190173763249589861,2178406191521009211,2178437031132876016,12813780887618337611,1025445481309057971,1025638801168458676,4903863774473151414,15309056559073740319,1009904198292209601,12726129780474437707,434260011703610114,7843098797459878630,12887100416748112734,14775868197048315092,15196190087904997862,4259626183134786481,16408142017538702109,512034985540178353,16433102059289501760,13879139791472180833,15051505921651027977,7916714507130556850,1949497968778393309,5972251281883289312,130549921254]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w13,w4,w15,w17,w27,w122],[w13,w12,w4,w17,w27,w122],[w13,w4,w2,w17,w29,w27,w122],[w13,w88,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 259 [14932593876563082043,16933567841204298676,13245007079350452448,7867610476971040367,3345382048841752672,12698808576168127903,17718205260662272947,1058346890446977872,18176076263058755390,16617152997001788571,1093922875337625843,2234317266264727141,12746239190417662903,1025487779216286644,1025519871398568885,16965573148211261446,17566108324184535,7843265823208507343,15186672875295619902,7842709571214265468,13203212024462129950,2121727280462644707,819378115411461956,9533122897591024446,1009932633820775910,447791782212560356,16611040030743520774,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w13,w3,w4,w17,w48,w27,w122],[w354,w13,w3,w4,w2,w17,w27],[w13,w4,w5,w17,w27,w122],[w13,w4,w74,w17,w27,w122],[w13,w4,w2,w17,w341,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 364 [121843802901492448,3312591081863683102,1011074669277667441,4614042671781120522,17852796967122170080,1130650402542444725,3333242076195720974,3437648731099663228,17920353453062807614,16080298781686070400,10441065943508330770,5551883797430953142,7714208825517331468,16603415441604118605,16640851175409598241,17358650762972783792,7957191080284513793,9548444978017939044,17506533780587075298,4296766044203137851,1012940488367222622,16644034267440464764,3739908494056615937,12819165330053198843,17560573140492415923,7184284908196180269,14897838164612746811,8566019387805375,1098426475801744095,16596031697874834389,3310178966512579505,6790215674051312545,15052076750865675188,1058352570627580860,13740998045022766094,136942545109982542,819651138081185550,5245920487676497294,14433065786887007448,535244972023748]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w4,w2,w17,w341,w27,w122],[w696,w4,w2,w17,w27,w122],[w13,w4,w321,w2,w17,w27,w122],[w13,w4,w17,w48,w27,w122],[w41,w13,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 298 [5052832494366629680,2261357189471166964,11592036795688699974,5417858998962160817,1004528323966022832,15280215637523326506,14829522472680653964,14829592053147323272,12997213649423093094,1359996164004509155,9431678975865906110,16622045173920163460,12948384035149203523,16408336668009324355,16437366661278743366,16608783807679840720,1025481558716583425,1010467147304190180,9576485574460796420,1359822309274538470,10019206782268409021,1138302089018938079,13241967722960650760,4674749754716257102,8971451592358528251,1007503468133317883,6880574382241144825,16211693061192777979,724848677179231925,17717243400147698222,9520090952786632864,2072874640004]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w3,w4,w7,w2,w17,w27,w122],[w3,w4,w2,w17,w344,w27,w122],[w3,w4,w2,w344,w27,w122],[w524,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 332 [2106449041833004603,4259625949772586475,16406933259704544014,16335650645220233717,4018215785857203888,2268848839773528799,2098091447512100793,3314281758654668075,13339447808518765874,15052879327641187039,16338829711027658093,10517025765766959606,12819093876483421414,6790068409470481331,2254961165640547147,4279033130066232247,3130550065285019195,3972983228223916814,12813728498622546143,2512899679540358644,5412811349098967354,11253980469128883755,1025525364566208043,3742688373964463883,2512837849519369713,11478317634137763325,7745925749019577967,4674488108316506910,3743125567004202962,14029473590507880671,9055885503886439097,12891234447212925759,2178460136236104131,15051509458194373788,13385465318687695537,15110369367535366626,13176808884232671666,12554702825310052193,3106986041600487195,12978038089277682731,17415950496306184625,1974233281074010637,6224456160806810894,486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w524,w3,w4,w2,w27,w122],[w184,w3,w4,w2,w17,w27,w122],[w14,w4,w2,w17,w29,w27,w122],[w23,w14,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 341 [1964045404495362875,11253260279388222132,15983528316143086379,5709222181061713261,3106986090091504568,7513482895858655019,7341634443157580606,2250442172849142574,18433760738749371097,14042982162536299921,12766345520353505977,1954456124454207441,4280351959588146747,17574086656619257659,7184289375767462701,12745953438931291707,8050104892900741631,10518687651300518718,16090905701615296043,3344541608398776626,4269662796680990267,1954064482141171771,4274166394443248047,1025519871321104142,3665702157940813830,17809193614406781755,7683386366883979196,11258443950109810750,12963173865396899335,16073542728091218147,2607005028832927810,16592437457007212311,2267879060786361265,18262268496455798713,16577252273323066079,5480383294601479091,13124297585050270523,12885048905584038371,16408317941385507539,18094613440568950880,17356941613430456241,1361782562614599683,16614331101780999035,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w14,w3,w4,w2,w17,w546,w27,w122],[w87,w14,w3,w4,w2,w17,w27,w122],[w14,w3,w4,w2,w96,w17,w27,w122],[w63,w14,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 438 [13381209467561802876,4269890971113567441,4265950234405229492,1102697964234921027,8970060207348461811,3979831540375067547,15114578253122351727,14055981516840223540,13385714228056521782,3682849601131129650,5583191464001895548,12948333948911339107,1948681380849766579,13219241345304902411,1052728693026436016,8897718118087600907,14830314037998301361,3684557967143851975,12762950221719870749,13914745207942950384,1005163844711945412,8970056872710315211,1202668027184389019,8938374434017710321,8938250513694003979,17357067710888980657,3696465162661464848,4259063091430502220,12948046536962411389,13484585472956096944,1364921833663606960,1366762981479554969,4254559849312991035,1202671325719290359,17344343138723946993,3508507652709463085,804908532094418463,12732169685755993131,795750586246695703,796680496091986811,12733848441113993180,6031358806578684400,4256943666959470929,14182253297850062651,12878546442828589847,7356152648924444599,7731639949560625073,12762113785583482545,13897995531395977553,17387671914437464515,18094360294001280045,12775601573752237307,827267124666568215,504680827]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w354,w14,w3,w4,w2,w17,w27],[w14,w3,w4,w2,w17,w103,w27],[w4,w15,w17,w29,w27,w122],[w79,w4,w15,w17,w27,w122],[w47,w4,w15,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 357 [3523588551398035686,12748049682151460173,4818654863022558818,11989723935506644589,5829376516310492779,14620553451011961062,1005168080655687329,2189043060260137530,1127699536367711820,13478821847373909605,7120984750427074790,2262675280648693293,3342870350008036969,10518905831870644959,10520322948605128938,8933976805437625055,12258704254762989855,12258695633203505950,3311501779884646222,15979988495872745253,17297886425843989268,17073963172602008877,33496189663556371,536685330765623115,11244907759356367583,796639545011032799,17846546423194783921,17996629810530985261,1025441656329385261,12699653786016961247,16410645210691498931,3509202070884577281,16162011818214088497,797333835057865717,12819202967117442657,17560573084666360755,15199650819917888508,8897981602363060448,11814596402640709371,3342088167013877254,33441678713567]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w23,w4,w15,w17,w27,w122],[w10,w3,w4,w17,w27,w122],[w3,w4,w15,w17,w546,w27,w122],[w87,w3,w4,w15,w17,w27,w122],[w44,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 411 [65068479899578231,8134539858785728368,13384624627144656742,11197914581030402847,18032131928594777968,940671811925263917,1709029686902088415,7656018171575823201,1052719384486454262,3318360581322497792,5971559833116806658,4018191761056685573,17580702620345760636,2177422124802826962,4265104435823883132,3214289457166644083,18202420064215170043,827673010545851516,8950837722538015868,251129226664294339,4163507693887396988,7124531943844314156,12901421484207192007,8878761878599437104,3201104092291021235,795794681809890555,12732718142966926199,14396259513420221232,12745381454863708345,821377014915641527,12933359761873744054,836274489933778745,11240029271554199886,14394485706216733948,14066923856677875895,8938294495719964983,13240784944218508811,795866743619113184,16211571053679217532,11244936739356017331,9817222267723790,16099808669800991919,14407926149233378146,797332721619899147,33175986196001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w3,w4,w21,w17,w27,w122],[w3,w4,w165,w17,w27],[w3,w4,w15,w96,w17,w27,w122],[w63,w3,w4,w15,w17,w27,w122],[w354,w3,w4,w15,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 390 [3310392203251887872,4468805442926534789,13813097702731156783,8493933407216631,2729197437599965919,17502727523020552113,6944557879343178403,432451145616453728,3310516120305623775,5827541566907015030,16155834568356616945,12635676080715738614,815416187953819125,809253136778345227,1709029282542979899,12733840770210379457,13240779766376378551,805642645468296160,12685233573221484464,1709029062811367879,3310938332502625915,1043440361760586503,819855663679212299,827298034853404427,8868004455791660667,3724889283609967377,8863103291906646396,12747350895101049756,1612594428385497312,799020860245437233,16623093777318326753,4589376030786026289,3946274206273028019,12788950878475979628,1707272037666263271,8866196213037995953,7471779309536612619,2788761072121064299,1255284999383462064,15705858859475328875,840883105591683875,12732357205464329718,12846222250238741280,12732252179771034400,17502390]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w3,w4,w15,w17,w103,w27],[w3,w4,w46,w2,w17,w27,w122],[w3,w4,w2,w17,w325,w27,w122],[w3,w4,w2,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 376 [5833001350900937414,5971609634592287263,14302205319347095071,15200347838357873650,12884713664044281083,8875803197774755775,3310189416183441951,11813682857730617415,7734701400893403771,16579922525826788849,13843271452505869824,1021081272130013129,17294071815378170544,16335657906846332717,8950835963927640244,3110648892053501891,10028141007996664635,1047961623100861213,10038797011600831199,12524768448773720877,10024497697079929565,3326905642719579691,15342160016583025338,1009227429998563236,16334603281868262955,4268859885770972672,16184815216301750720,13308386161243663858,3311189096930654386,15617483910113719223,1429661952871819441,16337004335037346035,14029753749056567475,13385457527365945529,16337002136094171832,3310340213948951458,8277368789615571431,16107977485786508975,12157663837869879682,11710167235256048910,12694287313997332510,3107100575421825250,17364559780859579166,13384947354913798991,16337004335118009010,15770948518281096096,2105744947885]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w560,w4,w2,w17,w27,w122],[w3,w560,w4,w2,w27,w122],[w3,w355,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 283 [4252436657692476336,3099235966330603968,1954181317657747470,12948607389341588253,12876558530597470642,15110369367535301555,13465109629128823218,1020983075846414241,11665478738676813339,13077938244385909566,16884243170754012642,8626383880167862,16144889004757934219,10028156556465086113,5887641960085990300,4747560069924507882,8659853078301681733,202833519128150506,1020925155418864540,17294071815380202160,12214570678231271469,15053480832848988990,12878545279287210673,13309178903894018504,3106092360986917041,1021097609610193422,18108405839559338891,12661042950446317489,3137634737760119614,13415708216489904942,1115621363679338978,9430437631345617429,11948]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w12,w4,w2,w17,w29,w27,w122],[w12,w23,w4,w2,w17,w27,w122],[w12,w3,w4,w2,w17,w546,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 355 [1025484672973271264,122125604831408608,1011559064385592334,2314392848186674693,4157678979849498848,12903895049206995723,2242237025516381737,13898280496806261239,6919533497514254457,2198564806686613534,16100965028222333195,10583215163234480274,15031939804529043041,13898197443063290882,3313086778491069364,3243386480513638456,136797492287442688,704547263750403954,16656895237566351815,698304378441884592,13240497123704373500,2163612247197626295,16163683908235165759,7068320111561543265,13989980408221142626,11176590336165271495,3117251921018564083,11188220391945974667,7795998203333921868,11186879640679717683,13030949140123040563,827549059240085945,17544954856863379726,3142450148390149645,14065237638902301363,3941630971815866822,14035950252603439886,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w87,w12,w3,w4,w2,w17,w27,w122],[w12,w3,w4,w2,w96,w17,w27,w122],[w63,w12,w3,w4,w2,w17,w27,w122],[w354,w12,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 490 [800386788092488475,12747169619050695451,804784285477483440,3110592734890269852,6967263767445601404,15548611274108308238,17346090812381975345,14177642904902420269,17553744029610384148,8938250512845452232,1124511271096093692,3510486330042420017,827548575482984881,17784909202927947999,12758428413049113361,17636998598097965232,10019254813271460626,12767438977932921643,1232608657274252784,10461782966866349613,13236274121128349177,12732721831320465584,1202670569804999795,795792228915940849,17345548624927078339,3101620282575227728,836590957760351132,16072074982569216924,3392038111038607808,1204633394953105585,6426071247370980107,12735650928548084491,13308515908993093136,13218473596917853016,11246247694867044291,8897752952916787612,8869383609932385035,12804133191552945275,15191012839276076822,12784397091000118034,2170597440086323479,7853146473215323243,1495440369135366508,13236274382543547438,5451904912343111600,12352084267137443498,12014033302491670195,16098980447094989498,7209881270655559314,12820068282735389198,7264563832199589361,7091593175724614242,5594826342339584610,16894113890314685354,1055197917948585648,280038221]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w12,w3,w4,w2,w17,w103,w27],[w12,w3,w4,w46,w17,w27,w122],[w3,w4,w46,w17,w27,w122],[w12,w3,w4,w17,w325,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 404 [7260060232838849194,11854282532855081486,1057133058633626910,11734741450878325471,2760973119444177146,16079722494300431970,2479393081982607762,1126674969408987686,16081504482995714733,1115762256374643090,16907059365297502133,13448305027625689584,1089487113619110562,10583296023708410357,7772325848287882747,6846230856400877489,16337004128959324859,13308386181766101169,724564560051744994,704703406406661902,12060084551343648827,14462160522093407038,16771335643233052863,14602541423685844928,11730306027549742770,540062759874162718,3312126805201041863,8103399631442800873,17004481871459517711,16932668170529729532,16139786357152140977,10087090445408055714,16108156088037131535,1005726847483312608,11893814175058602654,3108592236015472890,10047015694948338446,3137617145574927243,45285285003234062,14383375385309433351,16893812112901552905,13384645082880135107,14537559892421494969,12947685162310609343,13432951975871430886,10028406461386586294,5345193222356396683,490]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w12,w3,w4,w325,w27,w122],[w3,w4,w17,w325,w27,w122],[w565,w3,w4,w17,w27,w122],[w12,w3,w560,w4,w17,w27,w122],[w12,w3,w560,w4,w27,w122],[w418,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 354 [12876557363052555051,1021088629016158904,10033641042117265152,16767440843355978782,12641637850779954849,7651040410675367694,14360577032755573936,622305372667043593,5713743792932069866,733515797709336059,18108897333321326475,3889609588021612528,5465731660855053867,12820301088103382799,17363822645635329524,10063915681037082507,3889600117320577887,12889068122286502751,12889106606053319347,6775434772012524212,11240029517709590183,3191745013812468732,194413353768249931,13308896332305083179,16337007633652823266,12698754327221874850,8710092856343174147,13308341101903524842,13166476579639050184,13432661120418101424,863628673738828712,12889032884881658779,7741308089374829335,3110613677533800122,16172437131253428912,3361348556332327026,3310966631749647499,1093014625155410587,1098363373335339701,6775434772012524213,11240030279260978855,7722665456433798140,33694281020138]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w12,w3,w355,w4,w17,w27,w122],[w3,w355,w4,w17,w27,w122],[w12,w4,w17,w29,w27,w122],[w79,w12,w4,w17,w27,w122],[w12,w47,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 345 [3137649032649780011,10024497696811485966,3137652329946164107,13851669136056433214,3316620322639198985,13380450352348233223,13900561120814416104,13820041638679995058,13821487607085383625,14467457229897080489,12889199648822961842,17998365187470536364,16100497375219380436,8597636115607784882,2443783008727136112,10028479499367033995,3178184508180717356,6265292843515579947,12470236663231204623,6265931138952393418,5832657256914245370,10583300984983430415,8100337408852129550,536100390699823118,14847790068304391671,3183467588189199356,4295139904762715132,7405803203746520846,8207298449949816502,16203782530396905695,14041957809792463564,17502034054805728758,17294072940920015917,12889141625034438957,2264021787322826350,16077395390824721917,3311524976782654146,364510348305360572,4496016768248241982,14712682617498450747,1084869859645795899,5832696078416278221,7909129285972995116,1991951]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w12,w23,w4,w17,w27,w122],[w12,w3,w4,w17,w546,w27,w122],[w87,w12,w3,w4,w17,w27,w122],[w12,w3,w4,w96,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 480 [364633763172960112,8074514920700866679,7426350982763081742,17503047500531031846,8207371494157184045,11240030279261002748,14317724646317451004,7282128143038966630,13821195145907556598,11183774626318234430,18161378976419394227,14535860141035309867,14537559921798597055,11239915515060943926,11203187842013686683,11239907816174754619,18189084089302883324,11212619142462357443,14970980258438396339,13164984243957492543,4159552284052368438,14035127088209894252,3312601733149012454,804784907372661756,13382929027587374139,863842355333772211,11172071789472956827,3312073967623955982,4521559873909820173,13384638318941805323,13817828369204496816,11212833009780640185,11239871531326623663,13912403959768866715,13818971898442791359,3543267204082122688,836381150991850395,7740292940551622833,14055183679790066797,16080959216976351474,12957664463036133842,831770836786344630,13664730278842838891,17777874725106298358,1133550251862454608,16099360883537213109,12921094259107118816,13699798140037018544,17775908988100881907,17492186298841775149,1006192524247372112,4593872524812446861,3733748771415114651,3185948380982459663,1004503612676385803,2261007600275385582,10173067375075470837,7713376515088631473,13929903094032436075,86262]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w63,w12,w3,w4,w17,w27,w122],[w354,w12,w3,w4,w17,w27],[w12,w3,w4,w17,w103,w27],[w3,w4,w69,w2,w17,w27,w122],[w68,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 401 [13021798443661347691,12949738657142222328,18188696492027852563,1636691210917034417,7401303225631313771,7732951824707185686,7776078235669278990,7732951800548340043,7716554088085417006,7799789326769238302,13912394466583441771,3200676911438227138,1517550808061097649,1039041148638817388,15194914705109214902,13166954824407411497,16099144596707830694,7401221126521315778,16663105777300259551,14615322058639402673,5345203401002733810,16089947682096128735,16117589195797428402,18076655043227921362,18208861626253126736,14279877537335264848,14279995424077786610,17738831406163635698,17495656967749119056,1021420956747246800,17357681452602541327,4480504260528381485,12746964798898769771,16407128140087509219,16408986443195855314,5494140039369605124,280927717415394062,12875802057518104619,2108842738829705650,1038153193165309723,7164668515476952797,4964727881028493408,13385746767659787910,11258483733251142323,16336212672073407531,17502042041897139045,16408833216334229037,1954113934989738417,7557848756912542133,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w697,w3,w4,w2,w17,w27,w122],[w575,w3,w4,w2,w17,w27],[w70,w4,w2,w17,w29,w27,w122],[w23,w70,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 320 [12948643691906281019,12875793346859441475,8192804858824268802,6200958724541862613,7916719487227670006,6477220380296852406,9531053933477240379,7927758128967603227,12805170919054008421,7053677044241327697,15928777448266345310,4259958720664858070,13703873170704892414,12684464498988396768,13050114216938135046,2234317252624859363,8337208420713227191,4318439661151140667,7130920300096763150,4747269959418519099,3315124331515627335,1025464331625913863,7310878563860094491,9776535981298443566,13067006785274022008,16408930440919802083,136146198412375232,3246597749503156959,13416049445586021691,5827798702061740515,6188033865683982366,6220287053266290182,486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w70,w3,w4,w40,w17,w27,w122],[w70,w3,w4,w17,w48,w27,w122],[w99,w70,w3,w4,w17,w27,w122],[w354,w70,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 295 [2093615282611351776,16071940365380862432,9244769361527312354,16347820399862456800,4963115087215738891,1093798613378785918,17500742626365374644,16149389629838339617,121601648183084208,1010971118278668464,30153049942662661,16263026418913062404,16262744674557762369,17500742626906989138,17296929514590649891,12733330482243063597,12961938087416302384,342463847421108000,15000661348483599875,17438114675372721410,391255912804830765,2442391508141335838,16575769553148388702,2188764950055654465,12834806001026622437,7281865083540086374,2697200673606755598,6404714887617846046,7707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w70,w3,w4,w2,w17,w103,w27],[w79,w4,w2,w17,w29,w27,w122],[w79,w4,w2,w29,w27,w122],[w88,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 317 [7260056063803314406,7557849011133215262,12819055632643647062,6209728110575627765,16321649430502467686,3337422803708681808,1297634965221346856,6798169203659396322,17500864104479568102,2234317261500441529,5828707895033848759,4278670042375065147,5422082223500166670,13205907803592766539,16610494643174683764,16162143492968750593,5431045240704101048,3311471626735533851,279063080767215615,424384136866373216,16102536839819181552,16172428349756666371,17816308243625950709,16653859539366340531,8583592020524721984,9066840845715441415,8578908034230547726,1953225293350059513,296784457135874484,8103947023798700827,7495080014532072711,7040584286201418246,7362951571970254363,89548119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w47,w4,w2,w17,w29,w27,w122],[w23,w4,w2,w17,w29,w27,w122],[w3,w4,w40,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 348 [4278969531668176443,10393727527677980702,4268034819801943611,6981624019597636533,15513921636903431168,136943455127227516,10235924891486404080,2184496176777529037,8274569904498463462,8993942573719938765,8070986043652244494,16652937560827317022,4264190693374587601,12757273736959653646,13900162842584789129,12756927979533684084,12747157401023900422,12614002069171719431,4300671502303101919,15525796560496682254,8273912353680014844,14797551973182791438,4943555735201369446,13225676855588207024,16433703187179110521,2796906877387549698,2102689409448067084,5208499554551655339,12341183169007193122,13220803488203410331,15053757533970504128,16184542446818967030,14424074182977931328,11719049695470505092,2371793355381675]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w16,w3,w4,w17,w29,w27,w122],[w3,w4,w2,w17,w29,w546,w27,w122],[w3,w4,w2,w29,w546,w27,w122],[w87,w3,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 471 [1011535168845935328,12694248152336883787,698304382636936706,16177176427070620686,2102690703960050096,2902656545337961468,3214195917418717246,11718615389998712008,3509203390479646946,4950664470959750155,13206589594217329691,14524329067937217347,15686517190370725440,13764090400494329153,3768179469417992625,12973471692997321596,12984752989368747012,12737376857881054788,8337354181481452468,17514231240243813661,5224393702768905264,3725371867260768196,4272591425610488828,868189344899832644,4952184790237617148,5312076822431398941,4229106225679976492,14462246646047787900,3464358198094084145,5412514467597720588,14534444798964939595,5200607205548372208,902638325331675576,13218548080283201976,8210257491271070641,13118874724438383387,17949956552571296593,801165260553982269,1989213465793526830,4749360623362306783,2117239057839505844,5283920642103964852,12831845070552107803,6325785823395954865,13380680009239204021,17949971052380887889,1094648851924861245,21907]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w87,w3,w4,w2,w29,w27,w122],[w131,w3,w4,w2,w17,w29,w27,w122],[w131,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 393 [4295197212511320859,13310864451041866811,11176633492374075569,7040931311186104757,17625769294568901049,13817237979126537057,10869930029969629625,13817558451742162889,11206172778809728329,13819225885377120660,17785030956664821696,6168644010464858429,6628226598409182204,12949043495254869397,70944871291815795,1962228017167801340,18187395653252619636,3523992976310931060,4676742188518293991,12749627926456534828,13384632015811557812,16650361790302511049,13120075802113485875,15624309556888336092,3202278608046572728,17825800504537246573,3164639045213439841,3169685985676611523,2108738729765098539,16991514241537723883,6196897908974994783,5151764694396794692,3741633086676136223,17817414601822887799,14784270700624551777,16197009103616675463,17604205144034336624,9549354438447394877,3750480291734537421,6721644293273149277,17374624565485096396,6859297844819648341,4342531477733918789,14775339357675183884,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w4,w17,w29,w48,w27,w122],[w41,w3,w4,w17,w29,w27,w122],[w3,w4,w61,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 326 [1945630342424264000,8121309740128750336,4463195562384754443,661378696003736992,5425505059995347753,3768117913129536324,1963007321416422555,8121314735290012085,17632351960256519324,15784636737104752957,6179288270288691874,12838939964876933899,15790430899745894580,16184562701534965253,193826830705951922,3318893299666370603,123251134070197762,2369011111955399088,1431893188420509920,9312868659556037698,2584814458109068372,2584867441409858384,16330792092585107025,16198618835973193200,24172157016924288,16150155435058728453,5513963199732056096,2906383971410038219,8574901167160614942,2729306657848492720,6688621439360061664,3038256484458878253,31640846]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w99,w3,w4,w17,w29,w27,w122],[w3,w4,w200,w17,w29,w27],[w3,w4,w2,w96,w17,w29,w27,w122],[w3,w4,w2,w96,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 434 [8577962522898378928,13058662906156773872,2282089208672728240,513317571089446775,18090721242924387086,9020765295474696049,16116976035127152845,15552342784381702915,16079451950272274188,14109121551420055280,16153323588814688964,14784380084797189712,1007416317662024405,15402012619101610735,473142256088175148,577550395713650784,13852492324078108144,17419945207646974944,12979252033379840317,16096214661913611260,1009568141162903827,4463320402905849899,16076884137891585874,18210626011119089443,5342359645979217664,12953160718406781726,8336641984260452787,17500737334221584155,4734481577765167550,12805456792559804187,793922489616020545,12732152991478914843,8866209987852087473,13067112623693827595,4463315417911517072,1949603104573599170,1968563552957644281,12806296821978494235,2203717265560690577,3314120753450599509,12807818285316508659,12696737222775067331,18311403118660805043,813973814615063821,3737727372644064052,5495170844040351042,12803955058475815980,12984967389836605616,8866229198388394161,1004918155886245201,845847670632472509,3737896788774605023,15050908720062259030,15360779139068049003,3179149708369866066,365915]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w63,w3,w4,w2,w17,w29,w27,w122],[w63,w3,w4,w2,w29,w27,w122],[w354,w3,w4,w2,w17,w29,w27],[w3,w4,w2,w17,w185,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 490 [4268101233888441269,16502509227370432596,12886897696804418480,7374164295450473171,12784324133539579973,12805171166130674518,6378654374236462673,6103808052484687948,12778255081045628849,16302455723727589829,5430027626495168949,5968066847671448907,5428310120605653339,10038903693800651605,3266432258643024049,7303657592297172283,16090666909762606683,15052710205851766850,13092247650851036756,5512907424553367221,6583005181179643979,1707228725851112888,2584802431930057045,16081246090218461975,13669747430515366195,7303525455443114933,10387905250032241561,15966585306332135947,7730045296999484251,12829465270774031430,7299599292604462694,12991549783925746539,5423542637900676593,2428015416695198687,2674048222160269498,13110609573493254923,5412864080493628241,1217964411879979083,14102811392976835047,14208421096617571250,13212281745995796082,3191983269517935081,6601040294127973919,14033410491067104603,3176136299479313410,9384925753338801067,12804785778923421643,14174150498800874179,8452004763688713714,8434805348522489645,15188621496981667598,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w3,w4,w2,w17,w185,w27,w122],[w235,w3,w4,w2,w17,w27,w122],[w3,w4,w2,w17,w29,w103,w27],[w4,w40,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 507 [16132448555214100360,17830061342969000514,2291616792308549933,3300343770410593790,15187676516034923895,279167614344583036,4897398905743860221,2127256288039021592,15628403289612078380,15590570810857872593,15560309196696804236,18266407828146820063,14029497627658234658,9157451215865123506,2584859418588085469,3183293141520177945,6182691579131778363,17717710962004866015,17599801791101230049,12988149179600427843,16671797837441096917,12877886801545359825,15524672748767386738,16104265186977568634,14767558046044943617,1041651921404236519,16667855141408401357,9627459644125836720,11194688314290821208,6688264724327136533,4464476666316180757,3338576756536095138,15399132831347985243,14802437833403226972,5971512256493385352,6642230638553080171,6125985110286558566,14246674921714218542,15187656767778864626,5513963207817085228,6583010117204626732,17378502955346609592,8870443245058056509,2860149644991274796,2611508350106746352,7844937257437715666,4890685161050846478,16077380859166187348,13500590309439829571,15361035964403408684,5124922597517873858,5208499528565238574,12991489967019574284,13261918999407194298,16136430412089881072,13195278017217214787,885036770853347578,14329568600557535428,634176921669382336]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w16,w4,w2,w17,w29,w27,w122],[w16,w4,w17,w29,w27,w122],[w4,w2,w17,w29,w546,w27,w122],[w87,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 351 [2164617196848810752,220121188687666971,145810695186679054,4842183255327179534,1009666151303885875,1009666147743895044,3761646990748945923,3327274710891413986,16082479575534265037,3518505328323116099,2157449828572870407,13381008273758618145,873175529340771150,14784205018131611872,14829679720174295944,7057620120168353058,16446570471985191748,5423211643857538587,810719077771293467,816703236781130932,1028144814997703731,4666885093191693339,9746832185232410382,4975985872752641368,10774875604446496782,800263052918987608,16266795004173858591,1968321209213206002,1973058426386887950,4819330868453439771,4924374515153167387,6043578959786610249,16806959596401897906,6444118693456753075,1045555518]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w4,w2,w17,w29,w211,w27,w122],[w131,w4,w2,w17,w29,w27,w122],[w131,w4,w2,w17,w27,w122],[w4,w25,w2,w17,w29,w27,w122],[w4,w17,w29,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 464 [5408335745007266612,9038582275417175879,3750443802473821727,8102941627909452619,12935408689246793774,8596099223189830330,882921600394590027,16706963151462912487,12747246226803421376,15784145677920401021,3971906574139199096,12804918180673551371,10149337729012576484,14270875850334258565,5310669419911838816,15490108313463112884,12737531615180179271,12341186014479178573,16101868261912892383,4385612371735836243,6859197006537018680,5206728379250635957,8135889971463851080,6194435259143019469,18262074004041420237,4464707174831221601,16952603111772517525,4326847548896413901,5639596645494876980,886321032077788703,13059862385478811844,6192748336697367748,14126745606393114819,292180702597536976,16263653957354921476,1945637562557300288,364234177588996864,1945743193052722718,1009419867071230944,2679118295829130779,5423658536905480990,6043606721871107039,796656700232320332,10500454043935787851,6043632189507570507,6043572012186907997,17671559449064551774,5792719128922639257,23993]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w41,w4,w2,w17,w29,w27,w122],[w41,w4,w17,w29,w27,w122],[w4,w213,w2,w17,w29,w27,w122],[w4,w17,w29,w26,w27,w122],[w565,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 409 [12685283370368807136,12745275868646868739,4614797645024988672,3761421245761198848,337965548189205827,796574943770964400,1009384662614692064,4476949342600236546,793163580123993361,339090160358613983,16071945514894427915,5422823998571086435,5423658537072849332,16144316458011939807,1966755501018313136,16480171199356965346,15790278067629634080,1011816643013840389,4466083927488672523,1009336720261583685,792663237073767943,434049853167784160,16189154262629265410,12330329161195380770,3038279018353222623,8120888093646929394,4135394273486167854,13219392683555134257,13020101183811006324,16099940287259767984,3349662035963968355,1009329190637658075,16090004688661799903,17429156309465303410,434049809194677821,12912013691631373826,16328698983366995568,8583303097538514433,1011815545287083776,16289714513236856322,3038278412762603377,8089189874]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w565,w4,w17,w29,w27,w122],[w4,w61,w2,w17,w29,w27,w122],[w4,w61,w17,w29,w27,w122],[w99,w4,w17,w29,w27,w122],[w4,w2,w96,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 353 [3311467231777644400,8349523079927490410,17502991787946419972,2521061400671712573,16101690430691795099,4466928314554938739,16158934020952629863,4380510757524111378,89511115005086925,792652090569661198,5827676472619327712,17374329910283210976,2184492251078516849,2171067214995722722,15913566615007448336,923845426750016908,2238694120502265009,2157789989464732151,14829609350364979344,2157832259490401621,14785517469314145168,6102576166134554379,14803879168776317707,17356786036796497675,4385613017446167390,4466122485025945685,6182823655613064496,15400821667878915499,12974337530773986140,12689945564452625217,4463542337623142577,12926420662730234743,12963961518712545457,13050054777348420321,16076473607468572897,4492743166892556018,4084201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w63,w4,w2,w17,w29,w27,w122],[w4,w2,w17,w185,w29,w27,w122],[w4,w2,w17,w185,w27,w122],[w235,w4,w2,w17,w29,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 439 [2185565599449539908,6292570685294594827,6221077532474985845,9531054437062886742,9553353431600104475,1228094791218226459,5839929958270831435,14794801643206587573,4464557437090485531,1746927961035171223,15187410663950698540,3208759177167160460,3208173502423980237,12757136297516157717,13203976589713470144,4465063352174555313,16237515112963766182,18090904362857225424,5425460224747483459,16140670118529380789,13068131881532609539,7328552054675672661,8456868908512757339,6589962367922994391,15401666194281068302,9825971310727552444,6689407701686799749,15365702884727164120,4463585366808870385,14776600914751119335,4896608848182336725,4464700887373125041,6445741051307440920,4597549863663940955,13607007641035716020,4676932200028175573,17633686210754343031,8536026073004486717,8469117757767227611,11206566130641350264,1256076273901456149,12779841055427220941,15525514693653777274,9058934927143681532,6752503109919398670]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w235,w4,w2,w17,w27,w122],[w4,w2,w17,w29,w103,w27],[w3,w4,w138,w2,w17,w27,w122],[w3,w138,w2,w17,w27,w122],[w3,w4,w225,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 406 [12355369910325271767,14356909203891937099,15913694789958481869,6690197887567366236,18217436307004265649,5773035670855606192,15399440293121340133,9622042707476944988,10148962420838157773,17367637119854992597,15437760656563328573,4052660665426539487,15084875058701960159,4466689919122001244,6175942884703841536,8664351418930683678,17739498396707048909,4891948920659131234,16407139772816143887,4306899127972348369,17500739917551890462,15052076750865556408,64094991955321786,1099969609767906062,4676442071490314470,15591730936072325743,13879140684825386602,9129313280688566281,9428476297895601679,7412201305712487213,6947601635556061408,13276036547461000800,16407069800957635286,4311402727599726832,17500739917820325918,12469970149454242745,4278670049102728763,6985330310127814158,2160234546778207759,16117728896635006748,16072791668232184211,6944660112165175955,6430571660731211566,16607373229442331878,11253997772786086833,17500771804192324395,13131154599164896186,1021078231873401059,13348093356136068143,12963084810567349295,13588450164971270370,17442196155308925666,4465030125047966013,124426]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w3,w4,w2,w17,w140,w27,w122],[w79,w88,w4,w2,w17,w27,w122],[w79,w23,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 304 [136154785021496891,13313448647669469919,16408054059353633251,4264254831750501073,4278670037543531822,9800665179771373070,12474279236789096495,1009904225420499117,11241741319372121055,6776161123442623152,12537226771739051693,17679677857812312789,1025512562305157693,16098909507965276390,16347815113588106915,8783070972874908606,8366310908736384571,16151016687670663963,1953283622680191923,288364782692294245,1945623629183982350,7053115192452208096,4274958047959718702,16410417613915241292,16406682719858508993,1025540555889958657,13118488379785034541,327311065216409827,5434467543240607566,14989639883568141495,6363638534686182922,7698587363437569669,15450546721174478944,7786]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w79,w3,w4,w40,w17,w27,w122],[w79,w3,w4,w2,w17,w546,w27,w122],[w79,w87,w3,w4,w2,w17,w27,w122],[w79,w3,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 465 [16179249825412403680,702733736202064337,13898278876686973104,146940993270205444,4542757651897257742,12330303429221752322,15051171655307035615,6986224323946221066,10034550503540920132,5378387895558834955,2932559189065313675,15339968984022492127,4464275719011900970,13241563888373023896,2106447970216173364,9354491252029474589,4666590341758471244,1975736292612977438,13002934715102311499,10432682563422864308,10687290079414468809,9512737882285073460,884411162414550067,17906530253444015179,1293045129226951441,8938250105119876852,11221068050543377419,1094648851924884251,14573075665570700179,12700630008523241243,17415894755341545649,12746905599467658080,16441503606347390865,1989515647321825457,2184722719338077083,5283878231780639209,11029870789473999627,16164856243802732827,17590500028691529204,705305934440366208,16175537894281904284,16150084876565626352,21193215542429360,16108001497713860635,2369011111955402403,13021104444389662944,6123274781753805633,5815236851157557892,5887294927039411483,16297187788496351413,8090500595]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w79,w99,w3,w4,w17,w27,w122],[w79,w3,w4,w2,w96,w17,w27,w122],[w79,w63,w3,w4,w2,w17,w27,w122],[w79,w354,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 443 [13970248773640653248,10655425460170525129,1010810727508483587,2351055892323160109,17296925063945695456,10055143433024765987,4476824701132648629,1011850728588571275,16163422377805028867,5912665620118298704,2173080506377383983,1954046372631945701,14142591317147864091,16282677280771192004,2291518442837368587,16437739711216013758,4299862256112558257,1962297568628521755,17500737334207952699,4734481577765089726,12805439200332865307,12689745934313081153,6132525052692902065,12805156627193985291,13050195035710754401,6031817099773448417,8463058456462677307,9824952198709910299,16074674942893968460,5408310049058897555,12949357017793445365,9602716421720463187,12805229673618669652,1479508783427967825,6102859843185086641,9825615628668613963,2043246532451473797,2185571509546064657,16090909255203148006,6926327209783065475,8040015646242894366,7323942671952536758,16285741984356820630,12961242443653703168,1981138199067766378,4864132905123099366,1993843563653346484,20917]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w79,w3,w4,w2,w17,w103,w27],[w79,w4,w138,w2,w17,w27,w122],[w79,w138,w2,w17,w27,w122],[w4,w138,w2,w17,w27,w122],[w138,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 418 [16607373248453460454,11666189946013926593,7759955470674076639,15433041106747776782,7696905107156948578,2442909425579485198,4463071487547130591,4463320509482100304,3085575771407836875,13094304081655297294,16333858403100941189,2315415369830579696,17633199671984632799,12737269773266578237,1101098982829872309,2035046619275310006,16085515555287604795,4300108867936958706,17356888612077286926,5048328337668042848,9660015333788136523,17356976776875668653,5411994007170473021,15768656501730817054,4497642337190567530,4268038516017366148,16408517654947804687,11470091779190284033,13313730175661051451,11258418552295350499,17637186080193179872,2192061009104841789,17574959162350127872,4463883393381948477,5758749328901531372,16072978050605399537,1099392739961684179,6986399713252261702,314983823640054488,6986806967409852083,4372409785501173263,15266924370815150950,7369560991890853955,15767320430446396914,17641689446368335466,7871718269562777620,18075997359395568255,1508782799717371197,17299727856523924447,924327629571341629,12528237858192254047,17608905518856003501,48772095711371077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w79,w234,w2,w17,w27,w122],[w79,w4,w233,w17,w27,w122],[w79,w4,w225,w17,w27,w122],[w590,w4,w2,w17,w27,w122],[w79,w4,w2,w17,w140,w27,w122],[w4,w2,w17,w140,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 357 [2260309234653543227,6985085099655226294,5404352986081018080,15196979696126055904,4463564068484750954,4283472673687616364,2589571863174962990,16419896851650621664,16583368596588076641,7125784425719861427,8952578557357210398,4300706693877087803,1025522963625271086,13021084159893036800,17595318502298631668,16419946140641912352,5413595822738587238,15052069983389348582,4268231151352430074,9822597820930997165,15411400388744074629,12819123804079210090,15572950035015061987,136146906496754618,4305210293504697311,16408388309071672635,15313795988891435104,12490079953470393055,12555467177416728168,5412011627431985727,13066267794322077003,16098916101558836836,9632364717409201123,6546173019253561432,14861299374241647317,1161616300923829744,364578242282120159,1004978770759691536,6688395062249444830,13093764220203653845,13682181300856680675,15448459289639647957,44378]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w79,w4,w40,w17,w27,w122],[w79,w16,w4,w17,w27,w122],[w79,w4,w2,w17,w546,w27,w122],[w79,w87,w4,w2,w17,w27,w122],[w79,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 380 [18175963719175987440,10016637837804261040,513146740928738271,4674771737935415469,802753491554027566,1467960124717861707,17455865272001366957,802751407716238109,12514672280913592895,59637422342319394,6986174481387888446,3333277298280385280,3085777753484437576,3595030554477282334,4878599837495374603,9819038249549689931,4734378376054999125,4846354665658074139,4631024277259557646,13371401907631305792,883185031100556336,7233032243794600987,9168750178391851204,12390612303778029339,16076546914989945316,4733760298674142450,2169367162189361179,2169416575847635712,5256791006916254566,10683996550737042238,4490899927453511908,280646063388472297,12726396235164896075,5443449731522906948,2315076973961958576,4463987181380912155,1949496522534311071,10529896093709956063,15784636256035487217,17704970325230154719,25151332157]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w79,w41,w4,w17,w27,w122],[w79,w4,w61,w17,w27,w122],[w79,w99,w4,w17,w27,w122],[w79,w4,w2,w96,w17,w27,w122],[w79,w63,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 345 [4470618535877277408,4464158900780982347,1149507718649929967,6060520479623590446,16090839317906317956,13636331021767942148,68644354772490720,2906375955056471358,5921682460861202462,5618434178758664734,14717194929179766800,18066985595348180909,12514665180239441981,13058979570337390624,2589764263278064816,6004201221877600034,6582892862819672965,17644045559481049773,9096693869229432125,3310634809914875675,16263593499346410479,13106630793918421824,1946032498107161345,1994881268209279408,16263956323867288862,16263935434541112160,16517888094713551763,16106200807519245232,5409017813682130643,6570538505096549557,24000693413370777,1016421879083217381,9459823409720874421,9553353429775303963,12776239032148759835,1953248438301800853,6481564619189]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w79,w4,w2,w17,w103,w27],[w3,w4,w525,w2,w17,w27,w122],[w88,w3,w4,w698,w17,w27,w122],[w88,w526,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 374 [8058030096381770454,16079590363167905965,7130609841327700195,7698249778854847926,1314837763855736749,12503602630803400877,3311235422361070936,17375239540894074079,2440690058820472909,4676458616534555358,5148129457772950647,826190018675295775,14444583901316193143,12988858186497685872,4805873596928115121,1957706036702464452,15052220842220049467,14185579960869334338,13067251609623544240,808842555755859504,4733498994839994803,16677375771543963662,16649247831135151936,8112986408547678128,33496033454486535,12962520951287140379,12978849539012903345,834262273033810353,5972249096221642233,505900853386928667,16663573021812879516,1019236786585526336,16148569077345036842,6775452364190179414,2179990383312444935,135764269804401634]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w526,w3,w4,w17,w27,w122],[w597,w3,w4,w2,w17,w27,w122],[w3,w90,w4,w2,w17,w27,w122],[w88,w3,w391,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 359 [3134591046230485803,351085245168852030,3317624462486201017,2209583924580320223,5887306991971025947,16653936509477365019,16699433130655579344,14383543345558442449,16669917578452449145,15009927426308169169,5037090854182273511,12803985064452823870,16109579544433897649,5900200731946688004,15381812905919196494,1979063167368464204,5617527327729061463,15312490646977600496,11284988896174323025,12804531081222140597,15947269230061489779,13273375513790766421,13300424122325644353,17703954584404119889,13050054103749169485,8567283945226064305,4676949791975137038,1036434229310931175,7455276483693990119,1974396768538273396,11025390545600472918,2612719255228114434,12804329954581158683,3322342768895531808,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w3,w391,w4,w2,w17,w27],[w88,w47,w4,w2,w17,w27,w122],[w88,w23,w4,w2,w17,w27,w122],[w88,w3,w4,w40,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 367 [1359923886752691830,7423022310655207030,17827254268700632031,13342803679251804493,10312079441679231776,4705691329161459120,2901797777362272434,2752226154997997323,1972943807944398047,9605189353994932661,4471316888177395031,16597221972972604987,5618256182269310550,2178461167093955441,5827726525172942848,16581782025921779424,15505098700889675348,5480450239520116338,16070821973977691904,8275132449082817028,7651447986136080215,1042714367381321590,1025446828259155568,16610935138787817063,6126390890514698369,16506262628362836736,12989883678674806114,13971324028520264185,654393085364292041,11692615995666523150,507504057074631842,9802225601409451787,13034581078447235104,12838096635988675456,613097047250059488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w16,w88,w3,w4,w17,w27,w122],[w88,w3,w4,w2,w546,w27,w122],[w87,w88,w3,w4,w2,w27,w122],[w88,w3,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 318 [12694252158946640560,3315614714368916994,131418153528787970,11592973853910950926,602924064515826338,2895288874624738334,2108164137696314398,2000710820521853979,1984665832702820788,4878577831828669199,16432677419423908788,12890589542804939185,5616203349298974272,5063315797652511169,2106309252986001478,3322314137754352411,16262692737870666555,12817726243265715030,13898585444329836985,4747285966509105591,2202793609958148532,833699255561770724,1953188204854201849,16159163626452372299,1953243793774928308,12683333111536919202,507507126863659441,10250722381526290517,16508826440474428450,5830229543678970771,348709]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w41,w88,w3,w4,w17,w27,w122],[w88,w3,w4,w61,w17,w27,w122],[w99,w88,w3,w4,w17,w27,w122],[w88,w3,w4,w200,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 321 [3315878592409180928,5404794691660210203,16262744823704063515,155983377337293648,1954005189639004224,16263028348977001499,14253053901347807826,16070253801554991188,1031570790679449364,5954508703789143341,6774994971651034610,16149386979510337029,3324189950816280656,5617408590401643813,824352613550638338,16158441439058660103,17703844413930778800,6108413775794475597,15360949644553883219,6581345547692678738,382809473875842271,3883545576914374736,6134498981346956066,351056606131142128,12889349430237831062,17942606861127192162,28568636684628224,6946380478780147206,16084955748561257984,1581629683814448148,10462510616752814304,4345329]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w88,w3,w4,w2,w96,w27,w122],[w63,w88,w3,w4,w2,w27,w122],[w354,w88,w3,w4,w2,w17,w27],[w88,w3,w4,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 386 [5480347810254363419,12961836644490219035,16263538060945445587,12745066968547177168,4259030905710043570,2202793597344615963,13052802928185815524,800263106960703969,3624827103190789659,1974280997146047209,4877650439590490550,5828138452152254693,1964908354143085925,1966962494804178116,1968866553124050299,9515632941865089877,13372790265932198216,9892601146406865733,12797332718751912421,16470867360922854672,12804830015450091552,13412861100431619249,1016421989896794289,803404780999336373,6204665178242837286,16263653957728097637,6135400343845084736,5500636096874491419,11670996358122235269,16505247353035630517,5617591708969466801,7531801079975044353,6225477042077509256,1045491957232264630,9431960962086331778,1225560031665399122,2656942490943360594,15097431]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w3,w244,w2,w17,w27,w122],[w581,w3,w4,w17,w27,w122],[w3,w4,w2,w17,w414,w27,w122],[w413,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 312 [5616802031113813580,16077294515391450225,5618844027749005348,2183351151752437682,7198093473127783782,12948944883650808894,12876833370016432819,16338537039386071282,5833203537414934774,5833819276101758523,1093478542575287099,17492760571385406157,16596036147410560592,2178476560377504689,4308869452809370864,15254487662975470366,4264129782812488626,4309116066386392334,5827706297954579982,15622225272538235592,12745255563291316929,3101226120493346308,6944670278372557488,16630964790823369518,8409017845061698741,2192356808598606054,16408618106068086075,1016478372885353169,702733736151789597,3250316560626266800,15482774216584670491,12987038835831872365,8509493674621411,2179990383312440836,434129934614397926,7305320071409283814,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w23,w47,w4,w2,w17,w122],[w47,w3,w4,w17,w48,w27,w122],[w354,w47,w3,w4,w2,w17,w27],[w47,w244,w2,w17,w27,w122],[w47,w4,w608,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 326 [16100493875244437037,5497802652255220020,53564625493314619,17862971595086312671,16159162307457336141,705307984930931888,481890884775510172,1011074669182847502,16163666041471295739,7155648825826539441,231055225809566464,8902314333683188238,18121213844369669003,12817903935978078690,16080298779839529207,10441065943508330292,6595069576146216118,1035843445529799515,6926339806579739995,16425224206060363582,16594373122499518950,1035862061008445872,16078385127623892584,7306616395520699842,9822881040970030878,16483708231876105605,14426400896026076080,5616516925639410612,3809960957270351763,7053989642857827836,2183188518128443422,4310775746489795046,3331523865497284654,12745418873724189247,16644032620302152399,434214690522198017,4962736310603944678,510279520]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w581,w47,w4,w17,w27,w122],[w47,w4,w2,w17,w414,w27,w122],[w4,w2,w17,w414,w27,w122],[w413,w47,w4,w2,w17,w27,w122],[w47,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 365 [5616798323513208891,17560577173829836820,17502028585763748688,3229345793630223184,14034640436952485135,5833907876697362674,14808367449885618662,17302332734574698043,4274958062856119373,27271968826576187,5513186059352072236,7518069989837425997,17493634911560589342,4264451864425717972,14183496369856894222,7956968643641564370,9825957790236141261,9823913042336631685,5408916268622335334,2157449691670779056,15352273751520732835,6691458125734415964,7842373021753726133,9605154169622846678,4471316888177393893,16597221835459071547,5618256183124948566,2178425982722915203,136882979972450304,16514242850749023502,1117156720928710243,338971596791746312,4962838203669873995,2314991990520905974,18121219327216974725,17451377876866676751,6566905195497840768,18252949586924015483,5702247956429791188,9291533027649058749,123]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w41,w47,w4,w17,w27,w122],[w47,w4,w200,w17,w27],[w354,w47,w4,w2,w17,w27],[w23,w3,w4,w2,w17,w350,w27,w122],[w3,w4,w2,w17,w350,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 408 [17645245120676689376,5417278461316358304,6162481550368764640,2173566598410214952,1084811183183496710,16145244160659496448,13280371324838828898,5773433364612714533,17726722582995750943,5616657534202316289,17596934843548358196,1334570001799582209,8206968031172227666,18234636248234841943,15518137502888580071,5829646831230900111,8274156205660090599,18262896028211165997,11202061946875622623,5520089792009534619,13246693686309251995,7744792438485014198,14753456808100089919,15255583999423141750,10367240946126664402,4818848885491215736,3312240374736426869,4464394845359890217,3275589542241586096,3291336877653865653,10664483059830074877,17044666127142151607,15120923913972020653,16117728983823725018,13094362532608342596,1490938725405645701,4962733328060773707,5618734401817678524,17072210594684312788,4548290041520978239,13093561768814644857,15327360588556768244,18281153992600671167,13348471234650528659,24383281877]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w23,w91,w3,w4,w2,w17,w27,w122],[w91,w3,w4,w2,w17,w27,w122],[w23,w3,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 356 [8120244422440365399,6591428303306780942,5968069045255386037,7744872273022827323,6031114657760019835,16651927159869607525,16091897278235731728,9622070034248987188,16506233985192761435,15111612062324143536,1962227050256102098,12876268320326949661,12804219457287864753,1958251353646985906,2008004130252725037,16462051153674968029,1979080759360031600,16463323328863893262,12746475453284475315,10428434937847787953,16263956323598619871,8880625545171296144,18116711918876293902,15111067126219873108,11285026406086962039,13414577011001682813,18122749245004646086,7711665252659450107,534653711108519803,12684308855826383088,13283000254983203847,18130361233218206559,5827776815329672059,1111117364425227131,7744902162283843064,13237964015224712206,135704365561270]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w41,w23,w3,w4,w17,w27,w122],[w23,w3,w4,w200,w17,w27],[w354,w23,w3,w4,w2,w17,w27],[w418,w23,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 395 [535931314355503792,12889472686804043566,5189556542374882822,7717855324098137963,11592843791304477515,1011073538244747938,16150999335236067435,2184776356592125216,14627708090470954210,18356689445731615775,351222682274148417,14565731686647987918,432609455172308478,17295526838130835696,16169753683859783741,2025494984146682096,10232195863631949839,5434469179249979407,13093853720724552027,9706864375279040181,6248094559970067035,141498903999673781,1202860939184466795,13021790766260489067,17756404161493816502,2406806124562384897,7302224418306395755,1321354953018507766,14002274555370439976,5478347601912730193,6115692601315184880,384177410981318131,434049848100999408,8101983430101759858,2368909305389741824,12686570447513494178,16355802244150442431,13898112783157497345,1305483338660646402,16307800792857934715,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w418,w23,w4,w17,w27,w122],[w419,w23,w4,w17,w27,w122],[w23,w420,w4,w2,w17,w27,w122],[w597,w23,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 280 [16102347171662594279,1131211995189020500,16668094333682917415,3037411870731750898,18202420065836203130,12882182862771780763,1103653173243619014,16704681042565460517,7124593399186148850,8621382809633640052,4552711877769985327,13240497123704381050,8897733800046346167,4585780110114384657,15494547088069941178,8102786050683277823,16149157157660844029,16181979145371296288,1032695465915581632,10515954620016821518,1011373676725035232,3438418874473323771,6775981602947137566,10516499064319343378,16106970993801458146,8896587613169680212,8464240956476911679,7467801742974181207,6406237916051233655,2199416049670509543,5972096697146350053,222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w23,w4,w2,w17,w350,w27,w122],[w4,w2,w17,w350,w27,w122],[w235,w23,w4,w2,w17,w27,w122],[w23,w91,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 428 [5618091597887307143,6115632593499381605,17633692023264247771,12471397554269268029,10664477426125083639,17906364185756347672,14460331955625690370,9539995335007066836,1012730863707457621,16072996192184086891,12756084967126988132,15084152812243144183,6564107368315932362,15052627892549972460,10661590391589657434,7722920013710846811,17777497071549377595,12472819041925159827,12487265180844743384,9972341311551494872,5410144056113858645,7268551077099600565,1819367365781335324,5945842005888463195,15768709074277950893,13021513723980068186,15513808307152968405,3348346541638946428,16703919174073374576,8993943482929735520,9031088543345047566,14805398449354132254,12794482308286886119,13296130612103191433,6688222241627675525,5620248105062223125,3341426690675290582,6583371736018152283,8685060467559585229,5617492271704405783,16538709137620170019,6319962014518105280,3266153228628451077,6581278181062234837,9432087816194450655,8421549959166383390,16551605996689370640,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w23,w4,w25,w2,w17,w27,w122],[w23,w4,w17,w48,w27,w122],[w41,w23,w4,w2,w17,w27,w122],[w41,w23,w4,w17,w27,w122],[w23,w4,w200,w2,w17,w27],[w23,w4,w200,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 409 [104953942822217979,4468543756525794527,9244766205494158593,13236894103223796928,553953813942362711,11742606085286014222,7927743025306009696,2692630839494336005,1111123535985319461,8553825991459037112,17524877794993470331,13113221440455011200,13814809429742254015,17402190116230772663,13068132732583821216,8887658117438109621,17311674793803124603,285336145680659229,1106613927257587579,1174321359565490104,202908802889335008,18095469901503270957,1216248568243425260,135686353916854288,8933839531040833806,1109536113097595,2162341353156316677,2171053183608781650,9948181161701343600,1085466530802500593,9241913239414103818,13165580884522367503,6251601773863417524,3339998714639254920,6489443662776611298,17294936241167133947,69770733311557635,13813097634010759408,6775512666301511607,17748317753442319,8897723145645985550,8421598597016846577,7268675992936570633,4223163496353277,8421461325280305167,17452479363944203]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w354,w23,w4,w2,w17,w27],[w389,w3,w4,w17,w27,w122],[w390,w3,w4,w17,w27,w122],[w3,w4,w254,w17,w27],[w3,w4,w2,w17,w583,w27,w122],[w3,w4,w2,w583,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 410 [9706864375279344491,18027727913390992219,17870834955464956834,5892591873573808897,140795620770540395,1249842928601384984,11249517013649858325,5618082390238787342,2159232442202187719,16070937443360534705,513541230826650019,18202420065828803039,13046817220084890779,1103653153720939206,8410203246631645733,11259758938569094155,5449620222378045710,13915543065583161823,12750498978435495604,5040617924029444324,14324278519333452303,5336559541541056704,9550462730634020936,1287831658091530767,9948183888991940812,18335526098750923807,16077619705780631373,4466343636128103939,16437925338842193775,4057165491823201785,16175804502789883103,2162487240796725936,4255342769014586867,3133395019104236768,14158270237769904820,5316431004036767047,3133430204012676220,14029225975422108734,5315006987064952777,3326889150044180011,5742991185293730490,15550850117466258227,15770777583895107522,1010987755837787821,12820335739173609003,4514269017132221106,3133551149972196907,16699878181996035118,138199449870391969]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w3,w4,w584,w2,w17,w27,w122],[w3,w4,w584,w2,w27,w122],[w354,w16,w3,w4,w2,w17,w27],[w3,w699,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 308 [9574401020618736640,3099235962630191877,6332259254223888398,12813226656408908266,1016421719867570625,3116105993266348468,3142434591631682333,3246562129047526699,15771004593810124059,1954047015310203821,16265416545068264316,11937383924328438608,3102425726876123166,12820335464265461803,4675501410013525057,11275935031763649660,8942877941204491307,14042988670025060586,11793043615904031415,4191623386829692458,9807902167853609194,13449453428931567372,16884252404942585504,2048611070609842736,11830572780083626730,16172427235557589806,13878983590453567602,13982163946627862025,12263222413122305079,12479231206656047922,554]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w16,w3,w4,w17,w583,w27,w122],[w16,w3,w4,w583,w27,w122],[w3,w4,w17,w583,w27,w122],[w700,w3,w4,w17,w27,w122],[w16,w3,w4,w584,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 315 [8947292367504805419,1020983075884265003,16337386178167581564,883795370092265632,5171394894685208830,13966960401263871100,1020978630806489543,13242248643971363636,7973561313261832143,8947292376094862075,3110716505369357099,16932300980152754874,12892150402277304257,324523609855893167,12715843474147292336,11565515083081642102,14394772095652283434,14602072211593133129,9293265483027505840,14967651857551072932,17855259671294345463,13263006898523668765,12794971930742665919,16337387426651632306,1107327724703908002,5206700499069574826,12694287385376009896,2173973031321027298,45848225170765764,16089075001112940036,14131523683255979331,16335658238966242633,5038115405936987712,16932248924895640334,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w16,w3,w4,w584,w27,w122],[w3,w4,w2,w17,w546,w211,w27,w122],[w4,w2,w17,w546,w211,w27,w122],[w696,w3,w4,w2,w17,w546,w27,w122],[w696,w4,w2,w17,w546,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 332 [14029477836867250987,8935320755332375223,3333203564566135520,16896458810177602684,12969291818735677362,5136156658504059721,13039598656226598532,3595055629916454388,5408321514329355444,1027719843949345867,4878718789854039883,14432995021744261192,9213881605512179952,12988070044326212680,9454377107418989380,6986405614787281635,5192166646507419620,2165174243571272718,14067419906022065128,17603313436883385399,17891409666529053537,16432562960855767117,12818453219321261617,13972433532162358083,64233522048418272,2021046974878889099,9547881951391597619,2107108804855383652,4950689592249725667,912064653352142367,309420937350997022,16437629303547708420,9278651499603354763,62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w628,w3,w4,w2,w17,w27,w122],[w87,w3,w2,w17,w546,w27,w122],[w3,w4,w17,w546,w48,w27,w122],[w41,w3,w4,w17,w546,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 355 [2093738909067505895,3132144112749736631,16662036415113312043,9069636016929600208,8367260968308996061,3335124731514287246,882204368239256588,2179958703954625759,16487066777849803752,11181887148746924467,5719365016606153499,12804271669365327999,13348190175866499249,5480349882604904336,4892248270447713054,16436799726340334740,5422409492501381553,9608581208971133764,1964725306393202888,12947372311324189742,14538433352822954817,5165879646654602313,14425245817820710011,9005033151350930519,3678092384689945657,16431750425994333003,4806638542948877362,10431234717347595307,4950664635950051513,289439034508591540,1949101017850546244,12978123169103888820,1028278949597420353,6383157633234898504]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w3,w4,w17,w546,w701,w27,w122],[w700,w3,w4,w17,w546,w27,w122],[w3,w4,w200,w2,w17,w546,w27],[w3,w4,w200,w17,w546,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 337 [4921106957026508004,10358200569536722883,16494519343971950792,8867098055024447290,3513058449779345332,1823378135395874760,4591577842746930044,4846036885677755166,3514183763657705487,289439034509026334,5192366979302025284,14116546545202382862,2034453654221079351,12906244172179555196,2446812727469105968,4017707280406215675,14394485412950980547,8950837054833934519,3508553819937246259,12811565779692303027,4019395644479889343,8947300830017995531,4163510455307453340,8950835828620379036,4013687062513519374,2031653135125168924,14284315066957304799,2448978391603121137,2247312827560869903,4752173101384027636,2251101482942149663,14069794175471603188,12918942712634887665,5616880561018499522,17298075484106464361,3585740738505339648,1088746253609713679,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w354,w3,w4,w2,w17,w546,w27],[w87,w3,w147,w4,w2,w17,w27,w122],[w87,w147,w4,w2,w17,w27,w122],[w3,w147,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 430 [13345025828674652428,15279673199630762896,806341275947456653,12998586667110610611,1954079025878287940,3754627986946802100,6355786615895638452,5900871380716761269,16112502290268258532,1953227103565625236,5616184112195100427,17949970777559145369,1953341015752121284,18171473771146201524,2169498190005115659,4969146710918861285,18193429222059089181,1953325407891462923,1094648851924851997,13012378940161606803,11210831185042268592,16076473347170079161,801107752686696340,15658436126224192735,17950815198943460891,16088240289975507908,11181887149500747668,2203356628908710683,4923248148406711268,16514166618127535689,16263317434855394195,1041490896943455124,805712512439711263,1043889392058479335,10441530800033818573,13194832359023825127,3110711481571329906,8995691163528425943,15554725366994229037,4907686869192099709,12803955058475815963,14778511284818589648,5619454171767704405,1968561559823948058,13166710135070626229,1557748949]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w147,w4,w2,w17,w27,w122],[w87,w81,w3,w4,w2,w17,w27,w122],[w87,w81,w4,w2,w17,w27,w122],[w81,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 339 [13218809135864618868,4308324125127063408,8753959519559408855,12988863045452296372,800247191154738497,11880226687070323167,15039028583729066420,11880430901338817788,1968561559823514006,11263251725937512885,1971689729627235551,5618717395493435291,1984692271447939961,1968554688133136411,9965895445041492405,2108994095020841755,836398544574941981,2097300404468129179,10596742295653238045,11181887149454608820,2169498188377725707,4734438912194154981,2274517170810565781,1953248438310254993,122752894267528415,135593581565647643,7053117563631559088,4947852872916885942,3317778856874321119,10656974789343386523,5972928979868574750,3322261361161816388,12892057844564333541,17357915185450030305,7943067690174013280,1949502350194260909,5615990824905218884,1958608855178272986,7698598233545003445,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w87,w3,w4,w326,w17,w27,w122],[w87,w3,w82,w4,w17,w27,w122],[w3,w82,w4,w17,w27,w122],[w87,w3,w4,w224,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 311 [2002217239387774491,1964046323403426590,1016541647576173339,10511879001252946357,2158378837372544223,12733858366857798860,16806961988829819321,4984994079669173825,5972256623407719572,814580935771838405,2169491342709528956,17984244519507440613,800263046107486541,1016498369756601244,17949971121250099637,5151911932018236237,1989213463700685279,12804213007937955118,13033294971922473392,4984994079669169810,16509663610242393236,724798125881078451,2209595463836098350,13385791769742879531,13429219109168658882,13050058053301417025,16906788133766752849,13732847082009649585,12806729770386452961,17343891845487991617,12805104879363947085,4187771805951022049,11181887150732131316,10683634727247354651,11048143641630586596,13338284608231628555,3322261361164964577,31568869]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w3,w4,w224,w2,w17,w27],[w87,w3,w4,w17,w48,w27,w122],[w41,w87,w3,w4,w17,w27,w122],[w87,w3,w4,w200,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 397 [16111991940074832372,17345722674933724596,1242414813978507565,13327241850754520031,4620413895828242929,2248424247289222297,7732109111603773872,13033148571325019359,13680209395925592984,12691026446309333233,13453623227805724849,13050026478581849873,4201285270457293649,12977997375622618651,1980191972986499809,1991068565362554126,2158468063824836891,13886779854838424637,4819328691594703031,1953170571237319707,13355360357789342475,16543913409963679632,11177383973618758067,16806960678730720267,13016774474116825523,13059905938388943329,12806578907844923617,15122883813894840209,17416004557948526148,1954161900587263293,12746475870215058478,12733527608430138337,12709405235128171696,16073893186765402288,3141589678986861748,14540289884017097771,833420754471137465,3585846139560753931,1292739602629251964,833481538338032508,1295905368426197279,13241563889966117756,795866632114190272,16794903995961015420,12758901214306955441,13898310518773456831,8939839563594700743,194033931]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w87,w3,w4,w200,w17,w27],[w354,w87,w3,w4,w2,w17,w27],[w4,w2,w51,w17,w27,w122],[w83,w4,w2,w17,w27,w122],[w3,w4,w2,w84,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 370 [11880225672076255081,5616304681604763121,3140169854065247946,18425598177198322911,5616304416735431757,1122556575335787307,2247312775712870160,2166781310597576436,17947395455745867257,17298063389478605133,17590834490673066752,4752379861111273793,10380588178382730271,16109691754666771679,1081128961842410948,10426078446864142736,1954158412808406046,17776184599907291577,2011505903036758605,13708688001794683931,1969165624040989153,7723122566930646286,4490336992032135963,1968886792851665380,12817723810838678299,206884168740762290,16898724177884417540,16336560456460317361,12714207150363865589,13050058032625434115,2208669132192410193,8212564298931583803,12876323192345419323,6060512606549648370,6785556788850845316,16596245231115088447,288263815775087282,16607997244156686,4746858894276439540,6785588605955507680,1028302973136280347,3326784918257841130,6785577610875120413,5314724559856452026,15770777585959841038,12151924161291336365,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w637,w3,w4,w2,w17,w27,w122],[w338,w3,w4,w2,w17,w27],[w354,w3,w4,w25,w2,w17,w27],[w3,w4,w25,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 327 [3985105475442785024,16335070973514302384,1957706414660172226,16337302097088052124,15972822753940055456,12694287313937672925,12876330464185417954,13237235184074369922,13086945193586059863,11897133056179021282,3156649250887411022,5616246973155830334,12745310288061000364,17717348950801580722,6060512606818092877,2673820681324342148,7214197717688992798,5902578269326879658,13432737553654604350,4677646691885784746,2180271844584712778,13449171964289725162,11592971472837373601,14186240586438124198,11934016890783014569,16505314533926668876,8887771989576224689,12820195262038338181,12415849892227599867,5617583223196537322,13448516131910691516,15874614405956018594,1006494003941]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w217,w3,w4,w17,w27,w122],[w532,w3,w4,w17,w27,w122],[w3,w4,w96,w17,w48,w27,w122],[w63,w3,w4,w17,w48,w27,w122],[w3,w4,w17,w248,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 460 [6858558666559655580,2846209952357296899,544074049132814194,8517678020352143479,13817854125430409072,3443494263328456649,7812386816900594098,2458206725231045410,14405739562721481183,12982531989985880519,18354437310818058495,5134630774057497629,16969613967959908331,16124362183554430187,18122751826838028195,5309955920930774011,13262894748284767732,5134630294020684623,882921602394671119,5744357873144625167,3264531071880928062,16090828468756000795,8866210730881429683,13237575554930801419,1964048885187777879,8867103556826674238,1990855686379201659,1986573538473129243,13361647360004524827,5570382142267882327,6320054088486328699,6070945432750869253,12876553643695032334,1016500272028432839,1964106297076503989,8869752721915556325,13372794056895452849,8901281220793749941,12778265290395333763,9293091732951904689,5617422179409548571,16094476761743194973,6159610475611403988,1431968424234318715,13780436189681368572,10182066699977444853,1115627134137630967,16093417521232039416,18124137526472326640,13263095935492669365,13814809429742254015,12788957368239062965,6184813756129704786,16131627718629766491,13239128112594024916,17707574152537247221,17356733281752546176,1981]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w3,w4,w17,w126,w27],[w3,w4,w17,w48,w103,w27],[w3,w4,w329,w2,w17,w27,w122],[w3,w4,w2,w17,w402,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 349 [3312682160059448335,17578358315335999377,16081015061289619773,5619319018097605875,3810024729005580237,6115819007815994871,1150755449778687474,1152162824667745788,1019205411859746300,13906006574107845855,18074316594514154719,13034788680206389184,16132243466907189503,2260230728107028579,2111618813431773114,1111911875718014175,9619961549443268856,1151650065299781115,1115761864168816568,6494086146803349432,2279372797125178715,17705825883475824122,1043569540134304673,17513944862028053023,16622432674684973,792680998145887787,4805539688144836064,4842566641357430315,12813251881571969555,13386881533897022786,15038311564557765056,15748610683293446322,12732206912961895085,796621510573507042,810846540313275947,1009650873021805802,792680998145887787,16868197473582297568,5959019538479637169,2092819992112597771,12964231082780330763,11249476549913653730,5972540293248115381,11665090692296416811,6469336029345133269,3101659220521192315,11581813130557254158,3362751720926602463]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w41,w354,w3,w4,w2,w17,w27],[w41,w3,w4,w2,w17,w103,w27],[w3,w53,w4,w17,w27,w122],[w41,w3,w4,w329,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 352 [15986982277924758202,796756765879738554,1055265771047502058,11109159013638595083,1825384047244914922,2207166380034925026,12964232013178739620,3056345135408950945,16882885190522396906,11725890887395026866,12262636386748340779,16865463899043810801,1054297652934093344,6583131668865525921,18426391546474290171,11725784266524715680,16884533878108854827,5619336606794784529,12748098141753841102,11562394402339946722,4470315882161573386,3544529928467423239,3072036248402698907,12686124628244844018,3117250379837538530,796621510573493035,16082601250943274539,12820083341277399810,3761424928905380066,5314451797563424417,11578953702172592923,12973540026893597195,513887904]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w3,w4,w329,w17,w27,w122],[w702,w3,w4,w17,w27,w122],[w41,w3,w4,w17,w402,w27,w122],[w3,w4,w17,w402,w27,w122],[w41,w3,w4,w96,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 357 [865500281438076592,12716389020903470315,1082252859775794681,1020956609913401482,11597976369754332996,13885736876840646728,17345626750688280761,16075895737583352992,10439074663504716020,17406657805276432449,12694287810155227808,12878059825440813794,16186200987284513010,6378538162991269042,11597589406376691032,16334571426334028266,12732435568481448112,3144606232626287282,143553006387857934,3509442450818408097,2207666873757119499,6168817801688560053,7971620602799412491,1126163989918965665,7196735977886977802,517718176968204034,724975019193468683,808975784939311786,817983506085132815,16092945819111568796,16071955274586018804,12840289354529808945,16077300201197052149,1088475946576557490,4486686107658924472,1967877262731751451,17415459200231473584,1954161900587267645,6791907891889681422,10500735858963197467,16505160006320331547,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w41,w63,w3,w4,w17,w27,w122],[w41,w3,w4,w17,w103,w27],[w3,w4,w2,w17,w55,w27,w122],[w3,w4,w2,w55,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 343 [6468624104347620021,4038392635676733852,1438019718763320648,5412851785910688091,12746669640734999883,2198976687995834593,5643491183495434676,6060583155903732059,1953248438309393492,5616734088709493173,11599760749916519134,11628098501748596504,1918803513005002225,3030818038186374367,2694242340258875919,2879171414794962143,9622039627048311311,11599119862250666075,6602081295815013813,16334803217115161061,4467885302264900352,12820194864263127099,18109733553657327842,16695362512031006643,3116106008912966096,3254830924959546158,3254867210420301099,3133113545686526763,3144043304147712782,13386873024966195982,18049206606781461207,1057745418791333709,13177565680221940347,12964278360219524775,16336730419183075554,15743354938931197874,33705740327597]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w703,w3,w4,w2,w17,w27,w122],[w703,w3,w4,w2,w27,w122],[w354,w3,w4,w61,w2,w17,w27],[w3,w4,w54,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 335 [12817454880958120880,2093640845743993779,11253260288199961899,11248600072892263211,15126073939012037915,933616908490354141,16144889004757672000,12876549905257988529,12804889605999485623,8870717062119548849,12745673334054424107,8910964974779687351,1980206208231932394,3142434591079082875,12524768378180279083,16334603312660200157,13236838732008205824,8876079463598108898,12906790873071246891,11109020916514469301,1885648878853401114,5859483188118399514,3361553008442872257,11862778979971408546,12129659666072903982,1218799474383429950,16565348968329531626,16172427235517558785,11239592718496342133,192018400224981499,11664494618996760688,12872028907728085002,9305734950]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_85 : List (List Nat) := [[w3,w4,w61,w17,w55,w27,w122],[w3,w4,w61,w55,w27,w122],[w3,w4,w17,w55,w27,w122],[w703,w3,w4,w61,w17,w27,w122],[w703,w3,w4,w61,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_85 : LevelN true stop_T 8 stop_d_8_85 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 327 [12694240948304018176,16896099517950984882,5959027235178472113,13900277544910139131,7938472448897300404,8875235298668936059,8867072690632666667,12886973126215658078,16090792452701008599,135866514919634666,11954719323083930478,3133145431516326686,16896149724927523646,5408744052194503425,17327230644460499019,9595658431821282176,1151649923565860347,9293934018988326840,9292469176523623979,13384952877650655909,18396629784876502525,6581199380208017322,554189575216080911,18121161617860199903,13262867235636776571,12886965498348548322,4606930021427655,16144889004757672187,8875234901326553169,8887285828093808171,16336728147950168606,6262922116969183155,8867033168866868138,12892150397660769054,3314898572011052551,12745951873541991035,6785652688901022183,32144298]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_86 : List (List Nat) := [[w3,w4,w133,w17,w27],[w354,w3,w4,w61,w17,w27],[w3,w393,w4,w17,w27,w122],[w3,w4,w17,w704,w27,w122],[w3,w4,w281,w17,w27],[w354,w99,w3,w4,w17,w27],[w3,w4,w2,w17,w264,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_86 : LevelN true stop_T 8 stop_d_8_86 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 372 [16334572813625242080,2513025489201660147,11941325590675725403,5773433365730038059,13979720825370791967,5916646591413004321,6521669790885806578,18320385593224562056,5832292363250296065,8434968715550816007,2193818296094164848,5834258311338161423,14371584690747518983,14537559947735976383,7812386818035921455,2472745642001901234,13056192671690966287,1112587807291560420,13093875134200389882,808975784939312821,11286288239303145999,17705234466582099214,1084060680999760413,13093971683451802970,6582590690786407600,16086961162395015695,3312122507906905349,2656960218988273503,6771168495104033009,12686552592999112592,18067948415322292466,13092909333231635427,6621697175088478901,7731848238310182943,12733137067006847755,3805575976681992528,141107058704038581,16149442436785197087,5619612786507297457,4679436499255438199,13861502732381458227,13137527114842567443,17491368192907591122,16336334717327205661,6769263117471781040,17320268783486885840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_87 : List (List Nat) := [[w112,w3,w4,w2,w17,w27],[w3,w4,w200,w2,w96,w17,w27],[w63,w3,w4,w200,w2,w17,w27],[w3,w4,w200,w261,w17,w27],[w3,w200,w261,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_87 : LevelN true stop_T 8 stop_d_8_87 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 421 [15182408098746708448,15182390873011843773,1251420248214347229,16335083674907117023,12686479633192856320,12876547863798149346,13814712415934939391,13897842556626923746,1157176799305851581,10154751346359761787,17343564134627749643,13333916099155814674,1709029268992500464,827308492834665265,13885454705784195963,8897768370891983767,6769105055546810003,833369525585644321,8897724230173503791,11244252947486521617,11081560410938878731,795760605359749049,12788828190155570043,827273307620880567,2067400035876408955,3103398171366226998,1347122049839128875,13941909265681920689,16190695415085078985,1787593463788477488,2022311675573664540,14542986843752632497,3565469582251269169,13236936903308806940,12745499278455807927,13236372949532610064,12788950878530887447,12731871288812993303,6926020959798341863,2242276947652534496,17590986675524334260,17590851219358015297,13619159962629254221,12979140114805019679,6769778715560835298,16091746279772970817,18000905015497979413,14992202757477219584,12878571029617768921,6770904614413484530,1576155819585953665,1576191003806597371,247793575723261]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_88 : List (List Nat) := [[w263,w3,w200,w17,w27],[w3,w4,w200,w17,w264,w27],[w3,w4,w200,w264,w27],[w439,w3,w4,w200,w17,w27],[w439,w3,w4,w200,w27],[w112,w3,w4,w200,w17,w27],[w112,w3,w4,w17,w27],[w3,w4,w200,w96,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_88 : LevelN true stop_T 8 stop_d_8_88 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 372 [13106635086205465056,135125023388991970,463308785283967774,17501756113040573966,16076796186776513344,5617049623407477652,14237249634483572556,1081530210687336945,2728920093959565796,16081838677272212146,2728972870450590501,17736828019059782085,1081129752500073053,3106930851193815284,2728971315434610718,3106992240348578042,14005616372145839915,3316352631915475983,14186231236736065430,2173851439849545521,17366153945595141625,16117822189564068701,16082694978691840884,3874467398507508884,16074013313510612785,6771499993378501157,17393849511261892931,3881965843329872733,6769679029950963193,16128338028360837922,135866518488350261,1467593236481452830,6926020780856853983,11313315785182372576,17487494031544467471,6079288640597345373,5034897468693038559,193670362326688439,1084851843384748843,1125071059774780080,3142822650531871184,3701380424738922270,10088328021716971051,10690974069425180556,12996819277664092400,17297811409886528991,5616061569118040064,4314464935947071522,2518126900086370319,18394354424986636591,17664208033256805922,68438961989575229,17298097534751805455,3755879008365171037,3463145035055181839,16081105289381216499,16110133632837742677,3409891171061702437,17370400259539591057,6769192745967816448,70088300245815077,2448881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_89 : List (List Nat) := [[w63,w3,w4,w200,w17,w27],[w3,w4,w2,w96,w17,w284,w27,w122],[w3,w4,w2,w17,w284,w27,w122],[w4,w2,w96,w17,w284,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_89 : LevelN true stop_T 8 stop_d_8_89 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 386 [11690766028985275932,68046640381893729,2037137696846791153,1157144665067693535,2445949511054546399,17373887072863071772,1088763905676624461,1081143280458068416,17366145977593827776,14278063505269526784,1085650023602315025,17366145305932792048,822801982212280064,16076691719524307679,13605852494333441365,1964049107687199713,14130918823544903135,6769385992199883844,12732160300507925365,3312029055178551521,11089091506711395149,1953244695825944091,10763032579302952441,1958251296505731885,15192078723213014299,16703022486334335314,1958626801645530608,1043942204801675495,5150163544295018101,15500057427884415755,11045154282454978161,7713376971603512468,3132754490566343963,13605573884544578231,13375486243720002748,15509116010850283708,15472428032552811378,15505186356771475896,9067959869060877938,16263593766799857079,13538976358145989440,800415181693825249,16262693837503586075,10656937035554742450,12804777545965640510,1016565440048929617,1016568738519849933,16728888293]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_90 : List (List Nat) := [[w4,w2,w17,w284,w27,w122],[w358,w3,w4,w2,w96,w17,w27,w122],[w358,w4,w2,w96,w17,w27,w122],[w358,w4,w2,w17,w27,w122],[w3,w2,w96,w17,w94,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_90 : LevelN true stop_T 8 stop_d_8_90 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 357 [4734481387527917748,14165092227751967959,17644834154269946288,14776505986677862836,5696478419077630805,8583704436740656025,10499328144005641183,17356817393398896923,12805367158777018740,12733840744406860993,2009166553551725047,3250222123827983063,801150254091261229,1962282106729930542,2169421507485114171,16509662984724921887,17680553467980291729,12731756693079904692,5828133670004394161,1968321224298696885,5886316723869640219,810161200149630491,1969583704689205038,5972248317702904781,4734424618444646718,12803763832257527323,1946030144655061424,1963169100110433054,1986569139352876334,12962782614063789339,7943067685879468979,4733530242002336685,15338978986445586868,7285506655313026563,17357350017478077742,17429422408436770141,10656855803498795837,2169339856286522142,4509199173333949195,1016489821026991692,13334625913393963449,16483425961587818721,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_91 : List (List Nat) := [[w3,w2,w17,w94,w27,w122],[w3,w4,w96,w17,w95,w27,w122],[w56,w3,w4,w96,w17,w27,w122],[w56,w3,w4,w17,w27,w122],[w63,w3,w4,w2,w96,w17,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_91 : LevelN true stop_T 8 stop_d_8_91 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 318 [1966153224104395487,13309226666266665951,7340645694796090865,1007011573702478916,17415616437926173691,1005398673115590157,18090379958255935483,16076719332261592652,14831723101071122352,6187679923201893568,16076596245683892663,3322305491259994725,6153569706273635083,12974337394669500341,5166890194627861313,12732487254983539470,10439828881460539826,4475306161401957915,834589228862071225,13067611692922723833,814357624504431959,12804219457135293412,1963081156632175024,13498940767407567280,1964481971546495745,4734424617913148718,13055402461436853787,13050054657942724833,194415530295923681,14031461492601073195,17296688083788686009,11598423218107637920,2209091765724623338,5902707235386144027,15983524477247835198,7723122773182009570,2203071374499470875,12746534458364747340,6771456240207836641,1988024435366619429,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_92 : List (List Nat) := [[w357,w3,w4,w2,w96,w17,w27],[w357,w3,w4,w2,w17,w27],[w354,w3,w4,w2,w96,w17,w27],[w590,w63,w3,w4,w2,w17,w27,w122],[w590,w63,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_92 : LevelN true stop_T 8 stop_d_8_92 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 375 [12819790531224945129,5972258106952719249,1980789932287976510,1947347181662232334,16446671819575123742,1964662026131268017,16262693626874802660,13055402324252537009,16111458200898458033,10835090335178463333,3102409613418477867,5773433311221111261,3311273756852232085,6426056892549630916,12961309416085836511,2234336614618886585,9535276290378304320,816561042490067739,5279378288942362655,16497170436162894094,12889497727390562587,17429412261777858998,1954073939388658237,2180221873462293518,801108164986649115,1953245992734494235,9562484887688176053,1707168569160787423,13606865095802047355,2185857246790147924,24072173722618699,6218163964993047381,13072567300909860198,1755143299462291028,6175249900731306725,7340731845808835374,6689335648679173772,16538658583571461451,381551555750520192,16518787089103697125,16238601353264555393,61009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_93 : List (List Nat) := [[w3,w667,w4,w2,w17,w27,w122],[w235,w63,w3,w4,w2,w17,w27,w122],[w235,w63,w4,w2,w17,w27,w122],[w702,w63,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_93 : LevelN true stop_T 8 stop_d_8_93 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 287 [6302099900133593319,3132004467335091943,13198777040481404715,8275178753157967219,9067952073776162605,13296285531605163479,16094476996286156421,5439879635337614165,5410147825692791733,17675411741805621627,6103702800013427517,1537048353710335351,6103984245400921419,16522394977946178024,3337595825663632821,12890809762904655281,5427366738530941780,2187508336382663381,1289519408548472197,16741387306945406283,12798757248685317715,2168981368332426773,17660163303915028811,16501282622386814797,7951120914590250161,6601806361106163035,1073297633742808350]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_94 : List (List Nat) := [[w52,w63,w3,w4,w17,w27,w122],[w556,w63,w3,w4,w2,w17,w27],[w556,w3,w4,w2,w17,w27],[w63,w354,w3,w4,w2,w17,w27],[w677,w354,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_94 : LevelN true stop_T 8 stop_d_8_94 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 391 [8868004841158522133,5871463513691028355,6562161432513074399,5412856954439493087,8898083782402303307,9463570309114357006,2187436032857625374,9476514487451234789,6159585461779987285,6595555034188330363,6583786934793801960,16522315414931660277,16505944495045535104,5902106222502420101,6578452058469193758,1237165379083941304,15712479064014662491,9232123453455048927,6248376606492478827,2263996704574753611,1550742783912608128,12962769238480777553,1035227397837095413,4936197273518018134,1016421921965794725,13335603290245019995,17752615326016295312,5888088223916312708,5887120281055638859,1968444351130482756,7372869457300010213,7166879742203061835,2192759483401368606,1037568765040483834,877754861873991269,2317546970223599513,16110986975290220558,905753949301008245,16323118663117883660,24584624822]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_95 : List (List Nat) := [[w354,w3,w705,w4,w2,w17,w27],[w678,w354,w3,w4,w2,w17,w27],[w354,w706,w3,w4,w2,w17,w27],[w354,w3,w4,w507,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_95 : LevelN true stop_T 8 stop_d_8_95 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 401 [2995496186567825046,894328664462265954,12855158231781131788,13140196846839881958,16835098673197389237,1989986153820463280,10523799802000807353,2717274292774374430,4665985461937331035,5451429199961082699,813922286947732555,13093288692844464971,8493590209176280916,10432191172448837115,12746913503288856777,7401339836245447861,7594395442980005388,10523974612020517709,16671746127460633612,11149419931893310642,14044872629708765531,10788687780245416336,12834806000968263198,7914756449072979558,6973372883482502683,2172342397246550654,17503621955325051369,10706350754083989341,16815137672688275684,10431547352627809345,7725559355899514518,6583005206287062123,2031339671480733897,14149044236109255828,12819787014016162688,5609758428737692656,13013513505072331035,163364906481077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_96 : List (List Nat) := [[w354,w3,w507,w2,w17,w27],[w707,w354,w3,w4,w2,w17,w27],[w354,w3,w680,w2,w17,w27],[w456,w354,w3,w4,w2,w17,w27],[w354,w3,w4,w708,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_96 : LevelN true stop_T 8 stop_d_8_96 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 351 [12352154751781420265,71657258826165099,16196646365259447899,3509325289356313776,920174619267828747,5417280974076561483,12737469032103186633,10994607069810430868,12338371677242049548,7748528281934152811,4842641197039367275,6816277521701739691,6597967927240132063,13164984010383376873,5023123843820329286,13093258556712307017,7641388747885066293,16080205763127077418,17632412785220428677,164484675703728676,12740531474062836450,12555940797333059988,16254816730829499166,1054592309213388688,4121807460818663138,12334982447241748273,13972762003438180633,1054601735678074512,2173427787010485929,7935599974814460522,16864888397016132187,12525612326726082192,12275421311406291677,8210046633]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_97 : List (List Nat) := [[w556,w354,w3,w4,w2,w17,w27],[w354,w3,w4,w2,w298,w17,w27],[w3,w4,w2,w298,w17,w27],[w100,w3,w4,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_97 : LevelN true stop_T 8 stop_d_8_97 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 404 [9681414348998029541,11940648292204078516,1004555305457750193,5430034469986822618,10714280897807943097,10788669884143983497,6600400195791706971,12329369701384811999,6176041867987565233,6365985044947121589,16526826715357451653,11346220089993453457,6367512530917431310,16094508893200781545,5584675504659517813,10851064214620673713,9533546143241574745,14504137822175124309,888630269418509456,13932331409445984920,6174816985275037105,6177128574208563483,3312399656763872661,16098448857048674772,6451509783892564434,2234337005980496863,10385161653015672144,1349256177862940684,139982216522991071,6583657775996465493,17676662987394479583,16098950730599560797,2243327304776182405,6769445394439609962,16743808500668686280,17756056857826963302,7760519040303949418,13898788988342361966,13163946584774044410,4746718881475379435,2730552613010066362,16354925340795084830,16121564758194527732,13525915885947826325,943547]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_98 : List (List Nat) := [[w3,w4,w2,w17,w103,w27,w346],[w571,w3,w4,w2,w17,w103,w27],[w104,w3,w4,w2,w17,w103,w27],[w3,w2,w17,w103,w27,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_98 : LevelN true stop_T 8 stop_d_8_98 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 352 [17594990540693883590,15195014498210702018,7761502838942554990,17360170106049248182,13487907191398775714,13496178380931574926,13484440681333502636,13487079883002713567,6772211161730101774,2286557281635777321,1061533309495274426,3295471348627127221,16621771108670860758,16114414524934546624,13503569483017380757,12422860038717926870,7954964908215314406,12397893837642720955,2498423276868385566,16337687403651261019,13478818399760346036,8859871152698076174,14388908978715596255,8925198974523811012,16092973533557894364,6771326826797987477,12204180737005444249,17760775012282359285,17493718345028381818,13503581461193032765,14320076952243496635,14033968695713374962,14610217853580395210,2859694208134806458,6593074083121723151,2502833015627308834,18136595891817406428,6566844153612792432,13527616556162051003,16072895977114416821,3312081826206314578,13492305228520643481,16086378751325002526,12818587850307323616,345569790698766827]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_99 : List (List Nat) := [[w3,w4,w133,w2,w17,w103,w27],[w3,w4,w133,w17,w103,w27],[w709,w3,w4,w2,w17,w103,w27],[w199,w3,w4,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_99 : LevelN true stop_T 8 stop_d_8_99 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 399 [16891359987398348578,2171724439705233954,18035966595307671072,16883050290769426944,18086737280714277106,18139297537062846385,8863356469329767611,6769374093429968891,12086152482813766186,12258532859548991738,13415002968322366222,16914146541544012450,11952477668136517873,1280629393084586932,2310066173491903355,16114559368420835343,17458272061936839378,2420086369072922701,12686408797053869552,17298045767510921003,18068458885142575709,70843800517061632,12394181927262731195,6771726066864099259,5618990805695192970,1084982662434610015,6629032501220892144,16121736980479190495,13105399098167246757,6610082878340330929,12440290588298469866,6561357693656023274,15193647446777024746,16333468284867980706,2314328705501637280,12748191544512487438,14189645863974845135,13450787227084241850,16914146509776952997,13093912115215989684,18023259536700716987,2268489704204001185,17393429122754523370,8908682712772729693,8897808802995216881,8875188525383752223,18427324360560605727,16079044679128978973,16074759804471342467,2440926112922713989,17663644934966746613,18095376861725676061,13051958918692740795,1563289691487076279,4081284010834811]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_100 : List (List Nat) := [[w3,w4,w2,w311,w17,w103,w27],[w3,w4,w2,w17,w103,w27,w186],[w3,w4,w2,w17,w27,w186],[w3,w4,w2,w103,w27,w186],[w3,w4,w2,w27,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_100 : LevelN true stop_T 8 stop_d_8_100 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 395 [16093139253792216040,13105288383974824117,9504103450495639130,5502191340627477822,9432087844005762245,13105292783790831013,15735002813994203996,13483303662480636859,13065662760591776597,2210288400280018427,3310523055923867128,4890728168121622441,13093472557564540339,13068245137105859803,16959988531096936683,12432967066729499336,13458422240121739976,16984424097863023451,6616897652205008064,6582280095556062705,1363392931842170043,13528038929620864699,12373564933288213419,6772205863365737403,8493713422007621083,13527605722039565136,12886449704259414965,12776013775667813851,16090093929078942486,8236509752955548739,13505139655856508749,1006743983966677947,9823899659328473099,15272230038782393275,6189337680578235889,12876008896953312497,6795740273018321851,16069395143158642107,16917171372090437749,10583410733983542769,10799401812308655035,16986112909589867455,6769732377257949893,15272528494720957258,1007344978558406331,4554597153153015563,13713431163813483517,13487258330911275963,12397017769944932283,13459794443502661855,18139301174518139835,13098120610364411876,138405174544956347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_101 : List (List Nat) := [[w198,w3,w4,w2,w17,w103,w27],[w198,w3,w4,w2,w103,w27],[w556,w3,w4,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_101 : LevelN true stop_T 8 stop_d_8_101 := levelStep_fast (nl := 1116) (nx := stop_x_7) (decHints stop_P 290 [16540698850183042405,13899662387919052641,11914191046482156116,6746638236830582239,16230566053817800157,6148607496114023922,9504036377383191519,16518846459227989310,6482051304105502082,5975063625826245557,16553919120118010174,13500590697186284950,1005124832628267957,4984913783081264602,13525809327840091921,13095153712937610379,13105399437469661899,13573281609915100081,9529037255983439547,6593304138431104603,12781020005170629708,2214545860593408791,2234339813595918565,1617600535182046656,15399247878461513692,13093852758769253300,18286868423779923285,6609977739100849409,9609370995450951867,12809844117935837215,12760311491247955445,6150633897931922197,6608276495431064507,1532738334]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))) ++ (((stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14)) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))) ++ ((stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))))) ++ ((((stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27)) ++ (stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30))) ++ ((stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)) ++ ((stop_d_8_34 ++ stop_d_8_35) ++ (stop_d_8_36 ++ stop_d_8_37)))) ++ (((stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40)) ++ (stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43))) ++ ((stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46)) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ stop_d_8_50)))))) ++ (((((stop_d_8_51 ++ (stop_d_8_52 ++ stop_d_8_53)) ++ (stop_d_8_54 ++ (stop_d_8_55 ++ stop_d_8_56))) ++ ((stop_d_8_57 ++ (stop_d_8_58 ++ stop_d_8_59)) ++ (stop_d_8_60 ++ (stop_d_8_61 ++ stop_d_8_62)))) ++ (((stop_d_8_63 ++ (stop_d_8_64 ++ stop_d_8_65)) ++ (stop_d_8_66 ++ (stop_d_8_67 ++ stop_d_8_68))) ++ ((stop_d_8_69 ++ (stop_d_8_70 ++ stop_d_8_71)) ++ ((stop_d_8_72 ++ stop_d_8_73) ++ (stop_d_8_74 ++ stop_d_8_75))))) ++ ((((stop_d_8_76 ++ (stop_d_8_77 ++ stop_d_8_78)) ++ (stop_d_8_79 ++ (stop_d_8_80 ++ stop_d_8_81))) ++ ((stop_d_8_82 ++ (stop_d_8_83 ++ stop_d_8_84)) ++ ((stop_d_8_85 ++ stop_d_8_86) ++ (stop_d_8_87 ++ stop_d_8_88)))) ++ (((stop_d_8_89 ++ (stop_d_8_90 ++ stop_d_8_91)) ++ (stop_d_8_92 ++ (stop_d_8_93 ++ stop_d_8_94))) ++ ((stop_d_8_95 ++ (stop_d_8_96 ++ stop_d_8_97)) ++ ((stop_d_8_98 ++ stop_d_8_99) ++ (stop_d_8_100 ++ stop_d_8_101)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14)) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))) (LevelN_append (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30))) (LevelN_append (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)) (LevelN_append (LevelN_append stop_l_8_34 stop_l_8_35) (LevelN_append stop_l_8_36 stop_l_8_37)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43))) (LevelN_append (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46)) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 stop_l_8_50)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_51 (LevelN_append stop_l_8_52 stop_l_8_53)) (LevelN_append stop_l_8_54 (LevelN_append stop_l_8_55 stop_l_8_56))) (LevelN_append (LevelN_append stop_l_8_57 (LevelN_append stop_l_8_58 stop_l_8_59)) (LevelN_append stop_l_8_60 (LevelN_append stop_l_8_61 stop_l_8_62)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_63 (LevelN_append stop_l_8_64 stop_l_8_65)) (LevelN_append stop_l_8_66 (LevelN_append stop_l_8_67 stop_l_8_68))) (LevelN_append (LevelN_append stop_l_8_69 (LevelN_append stop_l_8_70 stop_l_8_71)) (LevelN_append (LevelN_append stop_l_8_72 stop_l_8_73) (LevelN_append stop_l_8_74 stop_l_8_75))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_76 (LevelN_append stop_l_8_77 stop_l_8_78)) (LevelN_append stop_l_8_79 (LevelN_append stop_l_8_80 stop_l_8_81))) (LevelN_append (LevelN_append stop_l_8_82 (LevelN_append stop_l_8_83 stop_l_8_84)) (LevelN_append (LevelN_append stop_l_8_85 stop_l_8_86) (LevelN_append stop_l_8_87 stop_l_8_88)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_89 (LevelN_append stop_l_8_90 stop_l_8_91)) (LevelN_append stop_l_8_92 (LevelN_append stop_l_8_93 stop_l_8_94))) (LevelN_append (LevelN_append stop_l_8_95 (LevelN_append stop_l_8_96 stop_l_8_97)) (LevelN_append (LevelN_append stop_l_8_98 stop_l_8_99) (LevelN_append stop_l_8_100 stop_l_8_101)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 446 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w3,w4,w1,w2,w17,w27,w122],[w4,w1,w2,w17,w27,w122],[w13,w3,w4,w2,w17,w27,w122],[w13,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 295 [12889819312511720989,3403531643211773171,17835929864150316815,13106816936032811798,4568126921081508851,2127661522782114261,3098724853643824157,17489458463378283639,17832273822203875110,17845787919435988884,5497819050309209111,6050548088212550975,3443266592470725360,2879276807051080447,17749796521261342822,15268550116679673427,16272490126975037905,15636269186323311349,864286405600051679,10511148576558284687,17506264838520956101,4489230060503167935,5484913694574110015,11249493915949997374,10511167588709186460,9155320758748111802,13025750241319642309,1017078757808001251,136146897761934651,17357917220791105151,16408272375492000757,1017089907581926240,7198091272699900128,8643786602632339552,16069883429664931404,11492046840380240801,12962706225047729074,18113196294520847203,280572686658214429,16486430149016522975,16486430150095343089,3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w14,w3,w4,w2,w17,w27,w122],[w3,w4,w15,w17,w27,w122],[w12,w3,w4,w2,w17,w27,w122],[w12,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 346 [13520333001329413788,4299523413308985571,2178574667091140382,3246598326811795935,15052068657603226939,13208841358363448253,1953982674115346659,4279461651001859643,4259834734826134542,4495130223705979167,4511528268468006556,2274872786803239723,17760822493140688377,17563017597348645661,2159260090416875367,12817028462675966875,7184995999083346811,16124027949155298972,1008720416179355313,1008014410695458756,2157762764253128388,17575792059214502924,2158044194149487629,1005641783083417404,16128531519291389652,1006103303895774657,12813498408039931860,4295340091300912626,11249420955797040028,3246580398989188651,15051800445484477739,4284594759436980925,2157289430325107712,13542388951678991324,3358607372908734011,2158649171902795563,3142564651928456973,1052763892086415004,3107092502153174059,17658421663481437340,4403950950460042525,3102589448979553786,17469229227247522271,16108564392389323600,2159370112228047313,16081035945534499789,3128505494627286737,8484565536409889530,4283453069498906427,11978235932344810687,17658418554515450427,11505279102681570845,12640108663412838649,17004096368013913962,1358606182]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w70,w3,w4,w2,w17,w27,w122],[w3,w4,w2,w17,w29,w27,w122],[w4,w2,w17,w29,w27,w122],[w79,w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 418 [17560049228126817851,11249493915196960285,16275775111743421340,4264080068905776059,15983806952897461037,12950838929023423421,17790271239868876275,68080660987510301,6060653177575774990,7926882759463921284,13050075336704979423,12818947644285380177,2269637444611039731,2159229112699188150,11519114893720501147,18131275753012310968,17560044059506833353,17428786331795296029,7363169212000564153,513321425778443823,16077281669794230751,17806496201473586719,17366688304957872020,17430727146336144737,17302880307765178466,11273266820785582125,14348377282038139335,16100914515042033417,461059170312914178,3312119207994024690,11542155210760506752,3311886314868008495,15192840763877810096,7363212758883463900,206992917380585181,17807059161631094383,7057724316589694796,17856598760216460703,17803537885424918520,17739505195787734369,10461289224332521313,3312150896795325151,18307941524726816705,2512729513538875693,3396327608404505073,7131203044877755126,3615823839001181087,2512760527623540173,17808041951583415797,16586648519686717997,11686264561204323249,16407125616886489823,17488519388443822529,15052074693575819821,1025644434960864178,9579406779244952541,12816965142043364923,17429970566521152442,4315061917690142649,6981634537213897998,6985330102662204987,18072770439591687695,17356941592464698720,16574942191464493869,7364194277734428146,2191057153806229342]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w79,w4,w2,w17,w27,w122],[w88,w3,w4,w2,w17,w27,w122],[w47,w3,w4,w2,w17,w27,w122],[w47,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 366 [3665828039552589627,14943220018777894395,3665652737135018939,4818635422640880127,12845074364977363664,436793029689752419,6986563924106953439,18074651391828574943,3310777998468146784,15655320455447638132,14271327382143123210,15770272049035866726,1006110730090720762,16097787212055240646,8516134211088473184,131756642553164829,11275265034116074283,16406986035940371952,16092161008202866544,7916713034206114642,6137826365307484637,8087192174028453691,4268036920039927867,12642650807288603359,5211472957263274930,13016860824442318320,873245897276075505,16072312290494247088,16514119953087053138,14918437714270292741,5864494971996997231,16575769025002206491,7369628373538234256,4272822358960328847,12813253195340111692,12948897603907076579,13214369508877544946,4264129488900452579,13106818775972044046,13763532331503518179,14919928101393720252,4293669815701463774,2174533061597967886,7124428532524403788,15196840616491032074,14115085399832289762,17310480500005926084,16085703579062228525,17312645362182127458,7184043374283659053,136447068756821563,5708081562188119375,8277594184735777501,16077338211628746340,18356917747937406656,1043158829]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w23,w3,w4,w2,w17,w27,w122],[w23,w4,w2,w17,w27,w122],[w3,w4,w40,w17,w27,w122],[w16,w3,w4,w2,w17,w27,w122],[w16,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 334 [8078664211016453677,11274651733102550827,7434864997608632476,9740720857364787935,7651460545490023135,13106823121501804253,14636118519279459827,12961887200944865083,11473939426719964659,10821572470693343103,17562401829990116909,5484871416658720418,16069952048776660556,15005716861920676466,462871166549230562,7651451042528076530,5493878997651173134,17311827269550006078,9430282730324811523,6354003492217564658,7124463060994499295,2174533060486427353,9430260506324573772,3243711596640873976,3313012943976279870,3360514228475277256,16844555331456303839,12618506652596317682,5513863882624988367,16274251835394076478,5520459832986036681,3358569515178737308,12876887281082768972,2133612462944748211,2967293342617840414,5496975344346799659,1020993630590741774,13385790844630281181,13898210635972536770,2133751976618271716,12819991917347592878,16844800616533453250,14540366941329207985,12962702862081499620,13965705268362927874,17911624379560800729,13343596779684993325,1377523915496919775,16069936183989215930,16088034278246317041,12097181701745461586,18059770815088168477,1045173021]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w3,w4,w2,w17,w546,w27,w122],[w87,w3,w4,w2,w17,w27,w122],[w3,w4,w25,w2,w17,w27,w122],[w3,w4,w17,w48,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 378 [4517637314349841949,16116118407916536287,17605747355063811569,17964816229989655853,16085724470040324397,4488991713263022242,2137817775795253471,2097897811706359710,17528258070494190924,4945760753675083277,6498124454005170399,5373602952536830876,8803968484145777820,1004517715147927775,2183135439954506667,14460856847836246212,3264033369374731760,15338429834706832460,4259066371617190093,18204358634513277663,16134759130251123245,15253442396779954082,11284924650409341361,3310905157386738715,3264033369365552443,15983714407848561740,16075867918992003517,15239932129464931762,13813066771719909857,3238569588770545136,1973753091940217807,10347329054655075039,2111165804966240721,9875814203860834589,10439092677133776047,1799384722400601288,13947378772884435679,8006264279937429988,3166034819229605791,12889067949162410208,3110803365835289275,16095311803422813852,12889068062835124098,12876611307036594877,3142455532435125313,15051788522192166812,2174089827714257586,3313007943278648797,11253104157816429819,5887641974859311934,16869408856192447978,17411443083107598577,206918321458616861,8371614682176368114,16081278890761016031,16105145011442416226,9291456337457052274,17503737684813914847,17874546071750786093,5489318139179015204,2172131137621653519,16079244755007102876,17925134816675219394,8861137391488]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w41,w3,w4,w2,w17,w27,w122],[w41,w3,w4,w17,w27,w122],[w3,w4,w61,w2,w17,w27,w122],[w3,w4,w61,w17,w27,w122],[w99,w3,w4,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 358 [15182673256460794667,11249163024708006577,3254744694582582315,12879682380587261739,1010142225889091026,1359805797954759580,3142420353391746570,17515355689632607900,14030377236692200096,16844222033519882473,6818743477280031409,3107110745908429535,3101522049841769968,10583226011447378655,17353177690233676026,3111193434231090080,17309882010900336863,3310322694322683848,15361212969716473648,18118789485162868208,5345203275805272109,18060254807921129999,18018797603207985421,10439096149127154989,1007299791777500659,194695694614400825,3358607371850693419,4480252598051340331,14177842782862098922,16344377523477727684,11253822629098079425,3133711453842775595,1052889233671511838,3160925690973204011,15342007675001158090,12876329832060021186,15194950124973967810,15194866639431787226,17582861145656470283,16020112652029137453,13970966371575137250,18289927109037175268,18243502454025743661,2157983644369609439,2160086437677162416,135014538371018160,4480287979323121579,14178151604449942684,11253702292730147561,4489066480242057038,17447753441847996895,4480506782124531482,18378625479675474143,2174427507362438732,16717345186283253983,17501399797461215]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w3,w4,w200,w2,w17,w27],[w3,w4,w200,w17,w27],[w3,w4,w2,w96,w17,w27,w122],[w63,w3,w4,w2,w17,w27,w122],[w354,w3,w4,w2,w17,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 391 [12892049511402353120,13385791812457688578,17844070147933006274,4751314382895636289,9092188079152549903,16844229828769967659,14028969861676909233,16069107420326918601,12682897545907604194,8277352021963759362,13583665472665026804,16087417395290713586,4753728486457392610,1099423732377170655,17491948929131868848,2174661041187655469,17578357689307803663,14263708164956311341,17344419753649501156,8011327256810954013,18010703665852576479,14928865360348950317,16100419183951666971,3311609035201837058,4103873074399484852,17637435160804954009,15330768591848988461,5518251780449100993,14984284771510328078,12755283761775685817,14041973009362827713,15114325657538916532,16084880821956703202,16344564751020954866,10345770115884137969,17511085645068361171,2323281138338225976,1004780664609372443,279010066260949291,16091434995137134070,3312964734616991747,5484623738972594144,15194911703724793134,13086506966718717008,16094507309840065234,6619550398026415363,17574385566917448335,3251019815253535517,11502243995822546367,7124514577808829950,14019524612114866898,16484780768219027940,16074968709278331216,2950951584254612690,6563419072241525471,3251667044085469839,16095478998594073902,16086345428868906656,4463652029465489427,17659704035154861873,1431987717362639165,3139358577456837304,2296903954243456733,2288178234260390384,17848291997786281712,17569069791522709475,3665842333313633821,6281953457321946615,15577385355953958943,2258887197453447199,2281968145538887152,13559773599823163872,140423988712963647,5782048950892883999,16509300764703]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w3,w4,w2,w17,w103,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 60 [17699043150097497676,3310374338448973729,18249394394563727344,16132243497387247149,11406560319254691603,17636908477555221471,14042096292262255661,3108114837316382204,4465916194971657183,4480327630446340930,17808322964592187935,16114510556943057469,4466765849364921123,63839284704]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 36 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w27,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 36) (nx := stop_x_9) (decHints stop_P 73 [2122880286289452829,9579560600447075951,18257409212659725455,17329619564940988264,17427118133753077194,15892954290181996456,11252230396810744529,17999144637716590492,15572877701790142458,3377111472655163357,13785199570723197119,132557438417]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11574756821970308096
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 17) (p2 := 25) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_132916__k13

theorem PEqualNP.Outside.V_meta_132916__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574756821970308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574756821970308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132916__k13.upper, PEqualNP.Outside.V_meta_132916__k13.lower⟩
