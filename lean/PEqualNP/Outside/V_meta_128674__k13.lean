import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128674__k13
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
def w1 : Nat := 16204198715729174752
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 12153149036796881064
def w5 : Nat := 14757395258967641292
def w6 : Nat := 1012762419733073422
def w7 : Nat := 12297829382473034410
def w8 : Nat := 723401728380766730
def w9 : Nat := 13889313184910721216
def w10 : Nat := 868082074056920076
def w11 : Nat := 17506321826814554866
def w12 : Nat := 14738254668489084040
def w13 : Nat := 17294086455919964160
def w14 : Nat := 14754017507706719424
def w15 : Nat := 68680942305411316
def w16 : Nat := 17601461820663854148
def w17 : Nat := 18374966859414961920
def w18 : Nat := 4919131752989213764
def w19 : Nat := 18442521884633399280
def w20 : Nat := 4968672104816067828
def w21 : Nat := 14468034567615334600
def w22 : Nat := 67555025218437360
def w23 : Nat := 3673304496252531450
def w24 : Nat := 18422818335611355050
def w25 : Nat := 70369817935872250
def w26 : Nat := 14699973487531969536
def w27 : Nat := 17307597460963651632
def w28 : Nat := 18085043209519168250
def w29 : Nat := 57421771435671756
def w30 : Nat := 790956753599204090
def w31 : Nat := 13890439101997695172
def w32 : Nat := 18226345803934399728
def w33 : Nat := 3377751260921868
def w34 : Nat := 18062524867779689130
def w35 : Nat := 1148435428713435120
def w36 : Nat := 17651002172490708212
def w37 : Nat := 16927600444109941482
def w38 : Nat := 13835269164735971328
def w39 : Nat := 54044020174749888
def w40 : Nat := 3526372316402430192
def w41 : Nat := 17365019232399323388
def w42 : Nat := 922126094231669964
def w43 : Nat := 12320347724212513530
def w44 : Nat := 13892690936171643084
def w45 : Nat := 1080880403494997760
def w46 : Nat := 11574427654092267680
def w47 : Nat := 2459565876494606882
def w48 : Nat := 15914838024376868060
def w49 : Nat := 5787213827046133840
def w50 : Nat := 17005851681654631424
def w51 : Nat := 17050888365133589664
def w52 : Nat := 14988208261797302272
def w53 : Nat := 2373433219341099248
def w54 : Nat := 15046755950319947984
def w55 : Nat := 17072280789786094828
def w56 : Nat := 16195191379033383104
def w57 : Nat := 5832250510525092080
def w58 : Nat := 3472328296227680304
def w59 : Nat := 12249977906276641280
def w60 : Nat := 16915778314696714944
def w61 : Nat := 13902824189954408688
def w62 : Nat := 2497847057451721386
def w63 : Nat := 3458817291183992832
def w64 : Nat := 3674993371882992384
def w65 : Nat := 11529390970613309440
def w66 : Nat := 18216212550151634124
def w67 : Nat := 12288259087233755784
def w68 : Nat := 18432388630850633676
def w69 : Nat := 12731870419501494448
def w70 : Nat := 17361376567555522560
def w71 : Nat := 17673514724614270976
def w72 : Nat := 18432107379212156928
def w73 : Nat := 1138302174930669516
def w74 : Nat := 18067034334333435904
def w75 : Nat := 12288071586141437952
def w76 : Nat := 6144035793070718976
def w77 : Nat := 13775712468136176
def w78 : Nat := 18446462603027742720
def w79 : Nat := 12297641735351828480
def w80 : Nat := 18442520853841248000
def w81 : Nat := 67553994426286080
def w82 : Nat := 1081144286285725440
def w83 : Nat := 379434058310223172
def w84 : Nat := 17347865768670265344
def w85 : Nat := 264913582878960
def w86 : Nat := 12288645574160943626
def w87 : Nat := 1148698280712011520
def w88 : Nat := 6144317044709195724
def w89 : Nat := 17293822573129236480
def w90 : Nat := 768438411859724970
def w91 : Nat := 67818908009165040
def w92 : Nat := 3689292520605548544
def w93 : Nat := 17678035916428738560
def w94 : Nat := 18215934597048041472
def w95 : Nat := 1152640029898506240
def w96 : Nat := 18378908608601456640
def w97 : Nat := 14973342864586309632
def w98 : Nat := 48038393173158570
def w99 : Nat := 18432332555757604044
def w100 : Nat := 18374686483949813760
def w101 : Nat := 14355223815585792
def w102 : Nat := 18389322083230547712
def w103 : Nat := 1085086035472220160
def w104 : Nat := 71776119077928960
def w105 : Nat := 18442240478376099840
def w106 : Nat := 14973571339666640844
def w107 : Nat := 17365598692207165440
def w108 : Nat := 17294102948594384640
def w109 : Nat := 18442505391958978800
def w110 : Nat := 17294087486712115440
def w111 : Nat := 18070969245931993800
def w112 : Nat := 70644695842880250
def w113 : Nat := 375769093996216320
def w114 : Nat := 18422724877122972330
def w115 : Nat := 17365035518915313612
def w116 : Nat := 1083689698654292490
def w117 : Nat := 57702146900819916
def w118 : Nat := 17363904310428629752
def w119 : Nat := 18070693509031526400
def w120 : Nat := 18084954904991541930
def w121 : Nat := 57646071807790284
def w122 : Nat := 56515756674304200
def w123 : Nat := 14128939168576050
def w124 : Nat := 70932570320928972
def w125 : Nat := 38468097933879944
def w126 : Nat := 723666641963645690
def w127 : Nat := 17364755143450165452
def w128 : Nat := 17348130476094714048
def w129 : Nat := 14073963587174450
def w130 : Nat := 18080539541171272426
def w131 : Nat := 18229670572478745804
def w132 : Nat := 17361656943020670720
def w133 : Nat := 3617008641903833650
def w134 : Nat := 18446726485818470400
def w135 : Nat := 281406257299440
def w136 : Nat := 17361640450346250240
def w137 : Nat := 14757451334060670924
def w138 : Nat := 17361377598347673840
def w139 : Nat := 18446727516610621680
def w140 : Nat := 14916149568230969088
def w141 : Nat := 18378344610675883788
def w142 : Nat := 17510262536618963712
def w143 : Nat := 18229723555195321596
def w144 : Nat := 18445635546945163212
def w145 : Nat := 17687611855255045444
def w146 : Nat := 758868116620446344
def w147 : Nat := 18052954572540410504
def w148 : Nat := 13511005043687472
def w149 : Nat := 18432951804142485504
def w150 : Nat := 17673520514230187332
def w151 : Nat := 1084522862180368332
def w152 : Nat := 6144129543616877892
def w153 : Nat := 17308177796944822272
def w154 : Nat := 18446479971875491788
def w155 : Nat := 18216159773593488588
def w156 : Nat := 14973624116224786380
def w157 : Nat := 12250071364765024000
def w158 : Nat := 14974187289516638208
def w159 : Nat := 6158391016886304768
def w160 : Nat := 17577605424812667648
def w161 : Nat := 18388477658300219136
def w162 : Nat := 3472275313511104512
def w163 : Nat := 1148434397921283840
def w164 : Nat := 6172840429334713770
def w165 : Nat := 18398611856975790080
def w166 : Nat := 6124988953138320640
def w167 : Nat := 18398892232440938240
def w168 : Nat := 17207409531920646092
def w169 : Nat := 12288352837779914700
def w170 : Nat := 6148820867675914240
def w171 : Nat := 13455272147882261178
def w172 : Nat := 9982943851654580874
def w173 : Nat := 18388477864458649392
def w174 : Nat := 18388197282835070976
def w175 : Nat := 18388250265551646768
def w176 : Nat := 18436892453817352192
def w177 : Nat := 9570295239278626
def w178 : Nat := 12302333050820930234
def w179 : Nat := 12288822045777242762
def w180 : Nat := 12302614457078229674
def w181 : Nat := 12288259233262643882
def w182 : Nat := 12288221703838402696
def w183 : Nat := 17207390840222969548
def w184 : Nat := 6196671613727866880
def w185 : Nat := 47851476196393130
def w186 : Nat := 15982393049595305420
def w187 : Nat := 18441958926089912302
def w188 : Nat := 3674937296789962752
def w189 : Nat := 14771525306237779968
def w190 : Nat := 14770906264011328764
def w191 : Nat := 14771750482783227084
def w192 : Nat := 6144110854780275916
def w193 : Nat := 18398892597439429360
def w194 : Nat := 18446744073456906480
def w195 : Nat := 6144110854527828160
def w196 : Nat := 72057589758750960
def w197 : Nat := 6148914693847183600
def w198 : Nat := 13479760844509198896
def w199 : Nat := 12254781742995488560
def w200 : Nat := 12249977906108866560
def w201 : Nat := 17216961135392123584
def w202 : Nat := 18374686483698155520
def w203 : Nat := 12297829379609722880
def w204 : Nat := 18374966855304481280
def w205 : Nat := 18441940234389998796
def w206 : Nat := 4919131755850297036
def w207 : Nat := 18422724877111787520
def w208 : Nat := 2852170240
def w209 : Nat := 12297829382461893120
def w210 : Nat := 6124988955990490880
def w211 : Nat := 17216961134889585868
def w212 : Nat := 18441940234137551040
def w213 : Nat := 18446744069414584320
def w214 : Nat := 18432332555505156288
def w215 : Nat := 14411517951750192
def w216 : Nat := 6196766167348039920
def w217 : Nat := 18432332555757604812
def w218 : Nat := 18374686483949817600
def w219 : Nat := 18374873400926539520
def w220 : Nat := 24019196596777200
def w221 : Nat := 6124988955738828800
def w222 : Nat := 4803839319355440
def w223 : Nat := 1229782938769436720
def w224 : Nat := 12302633218929078320
def w225 : Nat := 18374966859163299840
def w226 : Nat := 47851476364167850
def w227 : Nat := 12249977903676133120
def w228 : Nat := 168430090
def w229 : Nat := 18422818335600213760
def w230 : Nat := 15982374358468054220
def w231 : Nat := 15982374358215606464
def w232 : Nat := 6148820870454970890
def w233 : Nat := 18394088758203961280
def w234 : Nat := 18398892597523316720
def w235 : Nat := 18374966859247187200
def w236 : Nat := 14757395258765525184
def w237 : Nat := 18422724876860129280
def w238 : Nat := 12297829379777497600
def w239 : Nat := 6158522369795191024
def w240 : Nat := 47851476353026560
def w241 : Nat := 6148914691162788080
def w242 : Nat := 18014673391583296000
def w243 : Nat := 18422818335432439040
def w244 : Nat := 17654379923751630080
def w245 : Nat := 18422724876944015360
def w246 : Nat := 18288217367648193740
def w247 : Nat := 18446744069583014410
def w248 : Nat := 18377781648021916170
def w249 : Nat := 12297829383652045040
def w250 : Nat := 18446744072266754560
def w251 : Nat := 4042322160
def w252 : Nat := 18085043209350738160
def w253 : Nat := 6148820870539182080
def w254 : Nat := 5787213829741015280
def w255 : Nat := 18374873400926535680
def w256 : Nat := 6148914692657031680
def w257 : Nat := 12297829382304604320
def w258 : Nat := 17207390839987298496
def w259 : Nat := 18374966859179028720
def w260 : Nat := 6148914691152302160
def w261 : Nat := 18446462602775101440
def w262 : Nat := 17726157137961349360
def w263 : Nat := 6196766165990113280
def w264 : Nat := 17216961135460019916
def w265 : Nat := 18374966859414896640
def w266 : Nat := 12614493563099589120
def w267 : Nat := 71777214277877760
def w268 : Nat := 18082228416801733360
def w269 : Nat := 18374702976624234240
def w270 : Nat := 4210096880
def w271 : Nat := 18446744069582359040
def w272 : Nat := 720586935663331840
def w273 : Nat := 9607678634631714
def w274 : Nat := 18082228416633958640
def w275 : Nat := 18374910784321932288
def w276 : Nat := 17216961132607849676
def w277 : Nat := 18432183022176191692
def w278 : Nat := 17169109659274768076
def w279 : Nat := 18393901841228025036
def w280 : Nat := 18432369939152948428
def w281 : Nat := 18432388630598185152
def w282 : Nat := 17207390840155073216
def w283 : Nat := 18374691981507956480
def w284 : Nat := 6124900995060207360
def w285 : Nat := 281470681805040
def w286 : Nat := 17216961134687469760
def w287 : Nat := 18432333655269232588
def w288 : Nat := 18422818335348551680
def w289 : Nat := 3689348814691381296
def w290 : Nat := 12297923203170365680
def w291 : Nat := 93823560642800
def w292 : Nat := 18432332555707272396
def w293 : Nat := 18442521884381737200
def w294 : Nat := 6196766167144350924
def w295 : Nat := 12321755120554519040
def w296 : Nat := 12249977906380451888
def w297 : Nat := 18398892597428943440
def w298 : Nat := 47851476362070666
def w299 : Nat := 6196766167278570700
def w300 : Nat := 14771750701823216844
def w301 : Nat := 1239353233469607984
def w302 : Nat := 3674993371835805744
def w303 : Nat := 18446744073353095872
def w304 : Nat := 1239353233198022656
def w305 : Nat := 6124988955906603520
def w306 : Nat := 18374966859331074560
def w307 : Nat := 17216979899399598320
def w308 : Nat := 18422818334174128640
def w309 : Nat := 18441958925802467020
def w310 : Nat := 14128939168444464
def w311 : Nat := 18070914270182293696
def w312 : Nat := 18432388630565416652
def w313 : Nat := 14468034567480590528
def w314 : Nat := 18014398513508515840
def w315 : Nat := 18014673391415521280
def w316 : Nat := 18422818335516326400
def w317 : Nat := 6144129546192744140
def w318 : Nat := 12297829379778152970
def w319 : Nat := 24206843717939440
def w320 : Nat := 18422537229990629120
def w321 : Nat := 18422724877111791360
def w322 : Nat := 2464369715241300016
def w323 : Nat := 12321848576206500080
def w324 : Nat := 6124895497502064640
def w325 : Nat := 6148820870286540800
def w326 : Nat := 15982374358468054988
def w327 : Nat := 1229782938937866810
def w328 : Nat := 12250071361912897280
def w329 : Nat := 4919131755077746880
def w330 : Nat := 12249977906276600320
def w331 : Nat := 57496538226409676
def w332 : Nat := 6124988955907258890
def w333 : Nat := 23925738276784890
def w334 : Nat := 17207390839702867916
def w335 : Nat := 12250071362164555520
def w336 : Nat := 1229782938803122738
def w337 : Nat := 23925738109010170
def w338 : Nat := 18432332555724049612
def w339 : Nat := 2863311530
def w340 : Nat := 18422724877111790080
def w341 : Nat := 18446744069666246400
def w342 : Nat := 12249977906360528640
def w343 : Nat := 12297829382545780480
def w344 : Nat := 17216961135224348864
def w345 : Nat := 12288221703829489664
def w346 : Nat := 6144110851928114380
def w347 : Nat := 1229782938232557616
def w348 : Nat := 18446744073692839680
def w349 : Nat := 18437117630194499776
def w350 : Nat := 18437117630110286016
def w351 : Nat := 4966983232037777134
def w352 : Nat := 6196766168842283520
def w353 : Nat := 71777217130048000
def w354 : Nat := 18062524867768547840
def w355 : Nat := 18432897713324347086
def w356 : Nat := 17654110543402762240
def w357 : Nat := 14915868088922328268
def w358 : Nat := 17654379923919404800
def w359 : Nat := 18288217367681748172
def w360 : Nat := 14766965554206919918
def w361 : Nat := 18398892593397107200
def w362 : Nat := 1229764174107836416
def w363 : Nat := 18422537229990625280
def w364 : Nat := 18422818331489733120
def w365 : Nat := 17699416607220102400
def w366 : Nat := 6124988955822716160
def w367 : Nat := 18432951588572024526
def w368 : Nat := 68961373420584960
def w369 : Nat := 18374966855136706560
def w370 : Nat := 792364149941864970
def w371 : Nat := 14915868088956014286
def w372 : Nat := 6196766170032435440
def w373 : Nat := 12249977907466793200
def w374 : Nat := 18446650250148904960
def w375 : Nat := 280375465148160
def w376 : Nat := 6148914689804861440
def w377 : Nat := 18373840942092316912
def w378 : Nat := 12297829379611951138
def w379 : Nat := 18374966857988876800
def w380 : Nat := 71777214293606640
def w381 : Nat := 1085102592318504960
def w382 : Nat := 12249790990742650880
def w383 : Nat := 18446557156732764160
def w384 : Nat := 4006407884
def w385 : Nat := 6196766169996521164
def w386 : Nat := 4294901760
def w387 : Nat := 12249977907430878924
def w388 : Nat := 18446744073709486080
def w389 : Nat := 71777218320199920
def w390 : Nat := 1224997794620702464
def w391 : Nat := 18446744073185321152
def w392 : Nat := 4278255360
def w393 : Nat := 12249977903424471040
def w394 : Nat := 47851479048563370
def w395 : Nat := 18446744072850558156
def w396 : Nat := 17207390839652535500
def w397 : Nat := 18446744072648442048
def w398 : Nat := 15996748492736097996
def w399 : Nat := 9799982323893814476
def w400 : Nat := 6196766169426087116
def w401 : Nat := 15996748492165663948
def w402 : Nat := 18446687779573189836
def w403 : Nat := 4957412933946328268
def w404 : Nat := 4919131755279862988
def w405 : Nat := 6148895929387699404
def w406 : Nat := 15987178196928613580
def w407 : Nat := 18432388629994982604
def w408 : Nat := 17207390840189414604
def w409 : Nat := 15987178197499047628
def w410 : Nat := 12297829379620864170
def w411 : Nat := 14757395259538075340
def w412 : Nat := 9799982326175550668
def w413 : Nat := 11529390971971236080
def w414 : Nat := 15996748491963547840
def w415 : Nat := 13416428008381659696
def w416 : Nat := 12297917684137390320
def w417 : Nat := 15420278943567102144
def w418 : Nat := 18429010878532731072
def w419 : Nat := 2449995581493358640
def w420 : Nat := 12249790990490009600
def w421 : Nat := 275951648829680
def w422 : Nat := 3617008641870147632
def w423 : Nat := 18446744070223048752
def w424 : Nat := 12249977903592245760
def w425 : Nat := 23925738108354800
def w426 : Nat := 18398892596081502720
def w427 : Nat := 18374966858559310848
def w428 : Nat := 71777214291247308
def w429 : Nat := 12249977906278869538
def w430 : Nat := 17221746283078545100
def w431 : Nat := 14766965554240474862
def w432 : Nat := 12297829382294118400
def w433 : Nat := 18422818334185269930
def w434 : Nat := 18422818332748043520
def w435 : Nat := 70644695842222320
def w436 : Nat := 18446744073625336570
def w437 : Nat := 6148914694015613690
def w438 : Nat := 18422542727548768000
def w439 : Nat := 18398611856808017920
def w440 : Nat := 18360274961669344460
def w441 : Nat := 6124988954564405760
def w442 : Nat := 6148914692668172970
def w443 : Nat := 1085102592486935050
def w444 : Nat := 12297922838098149120
def w445 : Nat := 18446744072277895850
def w446 : Nat := 6124895497502068480
def w447 : Nat := 15982393049880522444
def w448 : Nat := 9857404095316116684
def w449 : Nat := 18394107449617215180
def w450 : Nat := 6147507297740455920
def w451 : Nat := 12295014589755599520
def w452 : Nat := 12658122847609163520
def w453 : Nat := 17216961134923271886
def w454 : Nat := 1229764174057308160
def w455 : Nat := 3679778519504663344
def w456 : Nat := 18374686483782041600
def w457 : Nat := 12249977906277296650
def w458 : Nat := 17207390840223100622
def w459 : Nat := 71776999529499852
def w460 : Nat := 6196766167077241036
def w461 : Nat := 6196766167143826628
def w462 : Nat := 4293984240
def w463 : Nat := 12297829379610378250
def w464 : Nat := 17216961134923140812
def w465 : Nat := 71777214529539840
def w466 : Nat := 14771750701873549260
def w467 : Nat := 18437117630329244876
def w468 : Nat := 47851476353681930
def w469 : Nat := 12249977906119352480
def w470 : Nat := 17207390840191511788
def w471 : Nat := 18432332555757735630
def w472 : Nat := 71777214446307850
def w473 : Nat := 14771750701856902862
def w474 : Nat := 17207390840239747020
def w475 : Nat := 18446744072350641920
def w476 : Nat := 17216961135476797388
def w477 : Nat := 18432388848836210928
def w478 : Nat := 17216961135426464972
def w479 : Nat := 12249977906287782570
def w480 : Nat := 17207390839989395680
def w481 : Nat := 14766965554238377678
def w482 : Nat := 178916010
def w483 : Nat := 14757395259003424494
def w484 : Nat := 12297829382472379040
def w485 : Nat := 18446744072267409930
def w486 : Nat := 768438411691950250
def w487 : Nat := 17216961132610077934
def w488 : Nat := 66992070667988718
def w489 : Nat := 17149969068802895598
def w490 : Nat := 432070682025656320
def w491 : Nat := 18014673391599680250
def w492 : Nat := 14902075604643794638
def w493 : Nat := 792364149773434880
def w494 : Nat := 17654110543570534400
def w495 : Nat := 17723342341202247680
def w496 : Nat := 18422818331321958400
def w497 : Nat := 18441958925232032972
def w498 : Nat := 71776123356119040
def w499 : Nat := 17709549860191257796
def w500 : Nat := 18082228412591636480
def w501 : Nat := 17726157133919027200
def w502 : Nat := 17207390836216561664
def w503 : Nat := 9570298100361898
def w504 : Nat := 18446744073420992204
def w505 : Nat := 3616445683360346672
def w506 : Nat := 14901512646100307660
def w507 : Nat := 792364149941209600
def w508 : Nat := 3435973836
def w509 : Nat := 2449995581255328256
def w510 : Nat := 18374966856562791680
def w511 : Nat := 14757395259540303598
def w512 : Nat := 18437173778183941836
def w513 : Nat := 12249977905706207232
def w514 : Nat := 18446557156732781772
def w515 : Nat := 12249790989588430848
def w516 : Nat := 12297829381900372104
def w517 : Nat := 6148914690950186052
def w518 : Nat := 18446744072098979840
def w519 : Nat := 18446744073441177600
def w520 : Nat := 67555029245030640
def w521 : Nat := 3688504376876347440
def w522 : Nat := 14754017507505389760
def w523 : Nat := 18422818331333099690
def w524 : Nat := 18446743708637266090
def w525 : Nat := 18445336677098516720
def w526 : Nat := 3679778519452233744
def w527 : Nat := 18398892596656393284
def w528 : Nat := 18398892597261168720
def w529 : Nat := 18446742978492825600
def w530 : Nat := 281406257295600
def w531 : Nat := 17221746282508111052
def w532 : Nat := 12297829383887978240
def w533 : Nat := 18446725308997422284
def w534 : Nat := 18084767257701908480
def w535 : Nat := 18062524867600773120
def w536 : Nat := 281105609588480
def w537 : Nat := 93458488426240
def w538 : Nat := 14829453952567529420
def w539 : Nat := 23925738103767210
def w540 : Nat := 12249977904850556160
def w541 : Nat := 57421772576539852
def w542 : Nat := 18374966858000018090
def w543 : Nat := 18374966859342215850
def w544 : Nat := 18446743854666206412
def w545 : Nat := 14178673876195655872
def w546 : Nat := 17654379923667742720
def w547 : Nat := 17723342345244569840
def w548 : Nat := 12249977907702726400
def w549 : Nat := 12249977906561858304
def w550 : Nat := 18374966859347458810
def w551 : Nat := 14757395259001327310
def w552 : Nat := 6196766167337554000
def w553 : Nat := 9847833801251261098
def w554 : Nat := 56294136361008
def w555 : Nat := 14355442858721328
def w556 : Nat := 14355224671223808
def w557 : Nat := 12249977903592901130
def w558 : Nat := 17216961134891814126
def w559 : Nat := 17207390840225197806
def w560 : Nat := 18446744073708568560
def w561 : Nat := 14757395259017973708
def w562 : Nat := 12295014589587824800
def w563 : Nat := 14757958217544683214
def w564 : Nat := 18442240478124441600
def w565 : Nat := 47851479037422080
def w566 : Nat := 71777218556133120
def w567 : Nat := 4008636142
def w568 : Nat := 18398892593229332480
def w569 : Nat := 18085043205308416000
def w570 : Nat := 4210752250
def w571 : Nat := 18374966855220593920
def w572 : Nat := 70369822130240250
def w573 : Nat := 14902075604610108620
def w574 : Nat := 1012199461189586444
def w575 : Nat := 14974415777431342284
def w576 : Nat := 4289396650
def w577 : Nat := 22518345776558320
def w578 : Nat := 18446744069425725610
def w579 : Nat := 18437173777613507788
def w580 : Nat := 18443929280740126960
def w581 : Nat := 3544386989794013488
def w582 : Nat := 18446744070840669440
def w583 : Nat := 18086450605709127920
def w584 : Nat := 12321755117702348800
def w585 : Nat := 70369817935216880
def w586 : Nat := 1083695196211777280
def w587 : Nat := 360293467999440640
def w588 : Nat := 17721934949137842160
def w589 : Nat := 3688504376926679856
def w590 : Nat := 17294086456171626240
def w591 : Nat := 6148914694083116800
def w592 : Nat := 71777214289019050
def w593 : Nat := 71777217141189290
def w594 : Nat := 18374966859426103210
def w595 : Nat := 3544668469048913968
def w596 : Nat := 68962421576827120
def w597 : Nat := 14973571339616308428
def w598 : Nat := 17365863666171248640
def w599 : Nat := 3689348814725067314
def w600 : Nat := 71777214294262010
def w601 : Nat := 3674993371832659968
def w602 : Nat := 6148914691230946560
def w603 : Nat := 6148914691236189520
def w604 : Nat := 3689348814741713712
def w605 : Nat := 14766965554777353966
def w606 : Nat := 2814792885209610
def w607 : Nat := 720586935663987210
def w608 : Nat := 18377781652132396810
def w609 : Nat := 723401728212336640
def w610 : Nat := 1083695196212432650
def w611 : Nat := 17364456273855836410
def w612 : Nat := 17721934948970067440
def w613 : Nat := 17361641481306831610
def w614 : Nat := 18442521880339415040
def w615 : Nat := 11577242446809702570
def w616 : Nat := 1080880403243335680
def w617 : Nat := 251662080
def w618 : Nat := 11574427654260697770
def w619 : Nat := 1085102592570167040
def w620 : Nat := 12297829383899119530
def w621 : Nat := 17361641481390063600
def w622 : Nat := 17365863670213570800

def s0_T : Nat := 7523377975159973992
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [1,2,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,2,10,1,5,14,3,17,12,13,8,11]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w5,w3],[w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w7,w5,w3],[w7,w5,w2,w3],[w8,w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [7612647031137600]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
def s1_d_1 : List (List Nat) := [[w7,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w9,w5],[w7,w9],[w10,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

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
def s2_d_1 : List (List Nat) := [[w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w2,w3],[w8,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 4 5 15 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_1 : List (List Nat) := [[w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 2 := lowSearch s3_B s3_l_1 (by decide +kernel)

def s4_T : Nat := 4379817468328688840
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (17361641481138401520,2,[1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (18374966859414961920,2,[1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,2,[1,3],false),(18374966859414961920,2,[1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(2,0,1)]),(1,[(0,1,2)]),(2,[(1,0,1)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(0,0,1)]),(1,[(2,1,2)]),(0,[(2,0,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,3,0)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[2]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,64,128,1024,2048,4096,8192]
def s4_QM : List Nat := [1,2,4,16,32,256,512,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 17 17 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2,4,6,8,19,25,9,17,18,45,27,49,32],[34,20,7,21,13,42,22,47,28,23,26,31,36,10,5,44],[43,50,52,11,33,35,37,24,62,30,67,39,41,81,14,46],[82,15,85,51,16,53,56,59,64,29,69,71,73,38,40,12],[61,77,72,48,87,88]]
def s4_d_2 : List (List Nat) := [[w9,w12,w13],[w0,w14,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [34]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w15,w5,w3],[w5,w3,w16,w17],[w18,w5,w13,w19],[w20,w5,w3,w17],[w9,w12,w3,w17],[w21,w5,w13,w17],[w22,w12,w5,w3],[w23,w5,w3,w17],[w9,w5,w13,w24],[w25,w26,w5,w3],[w5,w27,w28,w17],[w29,w5,w13,w28],[w30,w5,w13,w17],[w31,w5,w3,w17],[w7,w5,w13,w32],[w33,w7,w5,w13],[w5,w13,w34,w19],[w35,w7,w5,w3],[w7,w14,w5,w13],[w35,w7,w5,w13],[w35,w7,w5,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 13 [363475328308650274]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 21 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w5,w3,w36,w17],[w18,w5,w13,w3,w17],[w18,w5,w3,w17,w19],[w22,w18,w5,w3,w17],[w9,w5,w3,w28,w17],[w21,w5,w3,w17],[w9,w5,w3,w17,w24],[w29,w5,w3,w28,w17],[w5,w13,w3,w28,w17],[w5,w13,w3,w24],[w22,w5,w3,w28,w17],[w22,w5,w3,w24],[w25,w5,w3,w17],[w9,w5,w37,w3,w17],[w29,w7,w26,w3,w17],[w7,w38,w5,w3,w17],[w7,w5,w3,w32,w17],[w39,w7,w5,w3,w17],[w40,w7,w5,w3,w17],[w7,w9,w5,w13,w17],[w22,w7,w26,w5,w3],[w7,w5,w3,w41,w17],[w33,w7,w5,w3,w17],[w7,w5,w27,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 21) (nx := s4_x_3) (decHints s4_P 119 [5839941722407174716,4611989226319712885,10023628260836553252,9287096273690373304,5928217424930626619,4766020823555265577,2469374547227330772,9583942790913462276,93186019973412803,43]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w29,w7,w5,w13,w3],[w29,w22,w7,w5,w3],[w5,w13,w3,w34,w17],[w42,w7,w5,w3,w17],[w22,w7,w5,w13,w17],[w7,w5,w13,w3,w19],[w7,w5,w13,w19],[w7,w14,w5,w3,w17],[w22,w7,w5,w3,w19],[w22,w43,w5,w3,w17],[w7,w44,w5,w3,w17],[w22,w45,w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 21) (nx := s4_x_3) (decHints s4_P 46 [5838244360243492021,11212970993509353904,14995792434951431461,10113695139324607177]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 36 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := [[w18,w5,w3,w17],[w5,w3,w28,w17],[w7,w9,w5,w3,w17],[w29,w7,w5,w3,w17],[w7,w5,w13,w3,w17],[w7,w5,w3,w17,w19],[w22,w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 36) (nx := s4_x_4) (decHints s4_P 186 [16361043989314474208,12788853550422388917,9286558549818547739,1161596521916052188,16946072549319246316,69172289515813932,1445659951208070195,3679173855797251073,2093664496287468574,9588322029778549163,14072440396579166684,15427957319489494068,8562136450019414994,4039465120702678050,15264902269453521677,3868598737492261735,3128707425668665587,14101257223922365542,41207]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 7) (nx := s4_x_5) (decHints s4_P 23 [8133644825799992032,16986323486622036659,236]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w0,w46],[w8,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w7,w3],[w8,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w5,w1],[w48,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w2,w3],[w47,w5,w3],[w46,w5,w3],[w49,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3224626537093409984
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,2,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(2,0,1)]),(0,[(2,0,1)]),(3,[(2,0,1)]),(2,[(1,0,1)]),(0,[(0,0,1)]),(3,[(1,0,1),(0,3,2)]),(3,[(3,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(0,0,2)]),(1,[(0,0,2)]),(3,[(0,0,2)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(2,[(3,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[6,7,10,11,13],[0,1,2,3,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,128,1024,2048,8192]
def s7_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 19 19 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,4,3,5,21,28,19,22,9,20,23,11,12,27],[24,33,34,26,31,15,13,37,38,39,41,40,7,25,29,17],[10,6,8,42,14,43,30,18,44,47,48,46,51,53,56,16],[32,36,54]]
def s7_d_2 : List (List Nat) := [[w9,w50,w17],[w9,w50],[w9,w51,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w52,w3,w17],[w53,w5,w3,w17],[w5,w54,w13,w17],[w42,w47,w3,w17],[w9,w55,w17],[w5,w56,w3,w17],[w5,w56,w17],[w57,w26,w5,w3],[w46,w9,w26,w17],[w58,w59,w26,w3],[w5,w60,w3,w17],[w46,w61,w5,w17],[w7,w9,w26,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 23 [1971513628280698160,7793569066344675]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 13 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w5,w54,w3,w17],[w47,w9,w5,w3,w17],[w47,w5,w13,w3,w17],[w5,w55,w3,w17],[w57,w5,w3,w17],[w46,w9,w5,w17],[w46,w26,w5,w3,w17],[w58,w59,w5,w3,w17],[w62,w26,w5,w3,w17],[w58,w7,w9,w5,w17],[w7,w38,w5,w3,w17],[w40,w7,w5,w3,w17],[w7,w9,w26,w3,w17],[w58,w7,w26,w3,w17],[w7,w9,w5,w13,w17],[w63,w7,w5,w3,w17],[w7,w61,w5,w3,w17],[w58,w64,w7,w3,w17],[w65,w5,w13,w3,w17],[w7,w5,w3,w66,w17],[w42,w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 13) (nx := s7_x_3) (decHints s7_P 104 [9382903918639592192,1022800639112591286,9603399715848960,1960103985726499723,2940767754513527731,2306740737979599772,11188132768142609154,12379316760132460546,2449555491]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 21 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w47,w5,w3,w17],[w46,w5,w3,w17],[w7,w9,w5,w3,w17],[w58,w7,w5,w3,w17],[w7,w5,w13,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 21) (nx := s7_x_4) (decHints s7_P 126 [5983889922273976544,2964021412976410547,2167834354873589774,2350916259709430572,11588067168850936572,11200699789085513489,8147574882598742829,8419674199401187249,2318424054091337953,8929471738078627008,22256860778859]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 5 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 5) (nx := s7_x_5) (decHints s7_P 23 [2162505038604304864,90383477610615062]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 772379121664133816
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[0,2,1],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,512,2048]
def s9_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s9_d_3 : List (List Nat) := [[w67,w3,w17,w68],[w22,w7,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w7,w3,w17,w68],[w7,w5,w3,w17,w19],[w22,w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 9 [13173409090]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 11 [10751085182327264]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3080509149960743616
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,2048,8192]
def s10_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1248]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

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
def s11_d_1 : List (List Nat) := [[w7,w69],[w37,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w7,w2,w3],[w18,w7,w3],[w7,w9,w3],[w58,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 860200654448102384
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,2048]
def s12_QM : List Nat := [1,2,4,8,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2784]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 182398568089780872
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,512]
def s13_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9845019008500271264
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [32,128,2048,32768]
def s14_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 772631219064598528
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,7,[1,4,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (9838263505978427528,4,[4,2,3],false) := mkSlice (w := 3) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,7,[1,4,2,3],false),(3689348814741910323,7,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,5,[2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(6148914691236517205,5,[2,3,1,4],false),(1229782938247303441,4,[2,3,4],false),(3689292520605548544,4,[0,2,3],false),(14699973487531969536,4,[0,2,4],false),(3674993371882992384,4,[0,2,4],false),(13889313184910721216,4,[0,3,4],false),(12297641735351828480,4,[1,2,3],false),(5787213827046133840,4,[3,1,4],false),(9838263505978427528,4,[4,2,3],false),(71777214294589695,4,[4,0,2,1],false),(71776119077928960,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(0,0,3)]),(11,[(0,0,2)]),(12,[(1,0,2)]),(0,[(1,0,3),(0,4,1)]),(0,[(0,2,3),(1,0,3)]),(9,[(0,0,2)]),(0,[(2,2,3),(1,0,3)]),(0,[(2,2,3)]),(2,[(2,2,3)]),(2,[(2,2,3),(1,1,3)]),(2,[(1,1,3)]),(1,[(0,0,3),(0,1,3)]),(0,[(1,0,3)]),(9,[(2,0,1)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(11,[(2,0,1)]),(0,[(0,2,3)]),(13,[(3,0,1)]),(1,[(3,1,2),(0,1,2)]),(3,[(0,0,1),(1,0,1)]),(13,[(1,0,1)]),(9,[(3,0,2),(1,3,1)]),(4,[(3,0,3),(0,1,2)]),(11,[(3,0,2)]),(1,[(0,2,3)]),(11,[(3,0,2),(1,3,1)]),(0,[(3,0,1),(1,4,3)]),(0,[(3,0,1)]),(1,[(0,1,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,4,1)]),(0,[(0,1,3)]),(2,[(1,2,3)]),(13,[(0,1,2)]),(0,[(3,2,3)]),(1,[(3,1,3)]),(1,[(0,2,3),(1,4,1)]),(1,[(0,2,3),(3,4,1)]),(0,[(0,1,3),(3,4,2)]),(0,[(2,1,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[12,13,14,15,19,20,21,23,25,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4096,8192,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s15_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 58 58 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[9,16,5,2,11,4,13,8,15,1,14,3,6,0,7,18],[12,10,25,27,58,60,21,20,59,61,63,23,62,22,19,64],[65,66,70,41,30,67,68,71,72,73,75,77,86,29,32,33],[69,74,82,83,87,88,17,26,38,31,76,79,80,81,89,90],[91,92,94,49,35,78,84,85,50,93,55,56,45,34,42,57],[39,37,40,43,36,51,28,44,48,54,47,24,52,46,95,96],[53,97,98,99,100,101,102]]
def s15_d_2 : List (List Nat) := [[w70,w71,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [1311]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w73,w13,w3,w74],[w75,w13,w70,w72],[w76,w13,w70,w72],[w77,w75,w13,w78],[w3,w71,w72,w78],[w77,w75,w70,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 6 [700344430124185119]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 6 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w79,w13,w70,w68],[w79,w5,w13,w70,w80],[w81,w82,w79,w5,w3],[w83,w73,w13,w3,w78],[w7,w13,w70,w72],[w75,w13,w3,w72,w78],[w76,w13,w3,w72,w78],[w77,w7,w13,w72,w78],[w22,w75,w3,w72,w78],[w22,w76,w3,w72,w78],[w75,w70,w3,w17,w72],[w76,w70,w3,w17,w72],[w77,w7,w70,w17,w72],[w75,w84,w3,w17,w78],[w77,w75,w3,w17,w78],[w85,w75,w3,w17,w72],[w86,w3,w17,w72,w78],[w87,w7,w5,w3,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 40 [10446579636263144209,16972941168678263569,13316775399020764379,18152757735592017332,2700]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 18 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w75,w3,w17,w68,w78],[w88,w3,w17,w68,w78],[w79,w13,w3,w68,w78],[w22,w79,w3,w68,w78],[w79,w70,w3,w17,w68],[w79,w3,w66,w17,w78],[w79,w5,w13,w70,w17],[w79,w5,w89,w70,w3,w17],[w79,w5,w70,w3,w17,w80],[w81,w79,w5,w70,w3,w17],[w82,w79,w5,w70,w3,w17],[w67,w3,w17,w72,w78],[w90,w3,w17,w68,w78],[w90,w13,w3,w68,w78],[w73,w7,w13,w3,w78],[w7,w13,w70,w68,w78],[w7,w13,w3,w72,w78],[w22,w7,w3,w72,w78],[w7,w70,w3,w17,w72],[w91,w7,w3,w17,w68,w78],[w75,w3,w17,w72,w68,w78],[w75,w3,w17,w72,w78],[w7,w84,w3,w17,w72,w78],[w77,w7,w3,w17,w72,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 18) (nx := s15_x_4) (decHints s15_P 267 [13021236993196276283,5407428126620562355,1271074696382954059,1289350329312955211,13890425821689274779,14173022317643424944,12775475281246074035,11604381048509002932,12775323899284271451,8410009537333113113,12349842948368882555,4630240052208778417,13478775971025455902,13479697251099771195,14417386473812374744,2237742252835084745,15294527868497330457,16429150411519269661,4869715814259728,4674811300601938401,13546903329840065536,13899265223623210845,14730424796395386887,12262224518343081180,35004999044801740]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w90,w92,w3,w17,w78],[w90,w3,w66,w17,w78],[w5,w3,w93,w17,w78],[w7,w3,w94,w17,w78],[w95,w7,w5,w70,w3,w17],[w7,w5,w13,w70,w80,w78],[w7,w5,w70,w3,w17,w96],[w22,w82,w7,w5,w3,w78],[w7,w97,w3,w17,w78],[w7,w5,w89,w3,w80,w78],[w81,w82,w7,w5,w3,w78],[w98,w7,w3,w17,w99,w78],[w91,w7,w3,w17,w99,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 18) (nx := s15_x_4) (decHints s15_P 45 [1419673005729046843,6456492470669359886,11649157482780568421,9271782418275390873]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ s15_d_5_1)
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append s15_l_5_0 s15_l_5_1)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 37 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w79,w3,w17,w68,w78],[w79,w5,w13,w3,w17,w78],[w22,w79,w5,w3,w17,w78],[w79,w5,w70,w3,w17],[w67,w3,w17,w68,w78],[w7,w13,w3,w17,w68,w78],[w7,w13,w3,w68,w78],[w22,w7,w3,w68,w78],[w7,w70,w3,w17,w68,w78],[w7,w3,w100,w17,w68,w78],[w7,w3,w17,w72,w68,w78],[w7,w3,w17,w72,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 37) (nx := s15_x_5) (decHints s15_P 452 [12770867393450429243,12758147830623480243,10037303434139583674,1689146776915506972,6563347438922861451,12799424816380753435,1923401169993666751,13935850703668962862,11579235908921136740,1037995269698228410,3205238216100432652,6586344817452330593,13093753414682523179,8535648728499247973,13899036102722603894,4877933087319312069,13446406181384074299,2180275779643116195,12948382592635244043,576602279130106752,105710142422515984,9228016923794474046,13493910651018153659,9573598241849282987,7867312203888607617,16181680371360874560,135335247416925761,12732716151365297214,8698898156002492595,16495579207532281991,12949062620756264818,594708801597256624,17559553050529497831,15393508083750378400,5972904128567158101,3339138024923467333,18210868156049329751,13436361106514557440,2374541547917045020,10914756583736989876,3842011249]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w101,w7,w3,w17,w78],[w7,w3,w17,w102,w78],[w92,w7,w13,w3,w17,w78],[w90,w5,w13,w3,w17,w78],[w90,w5,w3,w17,w78],[w7,w13,w3,w66,w17,w78],[w7,w3,w66,w17,w78],[w7,w5,w89,w3,w17,w78],[w95,w7,w5,w3,w17,w78],[w7,w5,w13,w70,w3,w17,w78],[w7,w5,w13,w70,w17,w78],[w103,w7,w5,w13,w17,w78],[w7,w5,w13,w3,w100,w78],[w104,w7,w5,w13,w3,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 37) (nx := s15_x_5) (decHints s15_P 403 [13411158822531463653,8090562927860033400,16176492121204465415,6417199896858033777,4281520535202977559,1225273205450649867,90424798662951936,13319567675448765318,1769008989311875971,9662057803912636033,4286369371443356081,15747541440351599966,5262086733247974797,18018883227189632,18132019995597867009,6437084510677783018,3106109361500517721,6366138425107657400,1229068972956604809,11029793442953370395,1766030217270875413,4055287392171531582,1217679501748720387,1243534542775391820,1155684796674870832,6994338719828283682,3684579192810324254,9547878085037557777,9404422160780362000,2310419040794841384,16171019346596954144,70448]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w7,w5,w3,w17,w105,w78],[w7,w5,w3,w17,w96,w78],[w22,w7,w5,w70,w3,w17,w78],[w22,w7,w5,w3,w100,w78],[w7,w106,w3,w17,w78],[w7,w5,w3,w107,w17,w78],[w45,w7,w5,w70,w17,w78],[w7,w5,w89,w70,w3,w17,w78],[w7,w5,w70,w3,w17,w80,w78],[w81,w7,w5,w70,w3,w17,w78],[w82,w7,w5,w70,w3,w17,w78],[w82,w7,w5,w3,w17,w78],[w7,w5,w108,w3,w17,w78],[w7,w3,w100,w17,w99,w78],[w7,w3,w17,w99,w78],[w7,w5,w3,w100,w17,w109,w78],[w91,w7,w5,w3,w100,w17,w78],[w91,w7,w5,w3,w17,w78],[w7,w5,w110,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 37) (nx := s15_x_5) (decHints s15_P 409 [59094241000499995,3611922114358040921,12804332837821014578,13084522655215956402,3618566243083619846,1082107265352412674,556113616345958403,2586473707135331086,6438245699348979742,12804262047930204405,5014073812612985266,2896802893345853765,2189647913428068482,6657923474714083329,5834070617285439604,6985272881485946240,3106100624027168884,3612900104967101227,3528589584145527432,3106183788223994648,9287646777905320166,9376832527805916180,8139272332467305089,1186424783699341444,12067599978363625024,10760356534595486730,2252333950053058901,1112653205557969550,10761662656799248015,139645687002440584,13296798456053857147,12804045087402211255,12817342858092974354,1225000230474354182]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append s15_l_6_0 (LevelN_append s15_l_6_1 s15_l_6_2))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 45 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w79,w5,w3,w17,w78],[w7,w3,w17,w68,w78],[w92,w7,w3,w17,w78],[w7,w5,w13,w3,w17,w78],[w7,w5,w3,w17,w19,w78],[w22,w7,w5,w3,w17,w78],[w45,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 45) (nx := s15_x_6) (decHints s15_P 385 [6564941053531208459,13117593919021603611,4313270564275928016,3269119319827995454,12811064187636724747,831771317285751632,14147288966387006253,13549273731969616710,8462457993350919517,1292789793684223349,4481275190825759755,13144600398552891612,16051310843294563249,13152199823558323078,16124304396606223901,16149950822736565951,276606355602471745,3534622990942453867,68153091389714744,15024146354461024527,3107961059812711944,16149397124765888738,2441068667944118563,3652685508494615042,1946311687735878194,63680417367085200,7072373301972239118,211886940203638880,4469456356900733472,2164489964838781410,5920300234266816738,1018889811389469357,2172617413073249059,4674787133271990278,4477711286480342736,8830958440224]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w7,w5,w70,w3,w17,w78],[w103,w7,w5,w3,w17,w78],[w7,w5,w3,w100,w17,w78],[w104,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 45) (nx := s15_x_6) (decHints s15_P 254 [6564949414332757063,3906228755478226475,2482971537656964075,5834100240708715636,3672420574199942925,4679834990614213411,2500108082842117091,1018063733371605531,16317745630819585568,4931971823764396897,3594471677392868087,9292535782592441906,6564982661741394011,10882674988334188587,5806019079939960656,17354689540789873671,35327902104089218,12689736710865434781,5766025413905099522,16407440413245347708,12979192989980062465,504526786548407813,16357886514699451952,2]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (s15_d_7_0 ++ s15_d_7_1)
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append s15_l_7_0 s15_l_7_1)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 11 = s15_d_7.length := rfl
def s15_d_8 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 11) (nx := s15_x_7) (decHints s15_P 23 [11363682600575807019,3700917635197414238,3157503084]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 4534631067787607790
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,16,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1248]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 1150687262887383032
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,256,512,1024,2048]
def s17_QM : List Nat := [1,2,4,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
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
def s18_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1150945441961540296
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (17361641481138401520,4,[1,3,4],false) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,2,4],false) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (71777214294589695,4,[1,2,4,0],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(3689348814741910323,7,[0,3,2,4],false),(1229782938247303441,5,[2,3,4],false),(12297829382473034410,5,[1,3,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,4,[1,3,4],false),(18374966859414961920,4,[0,2,4],false),(2459565876494606882,4,[3,2,4],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,2,3],false),(3674993371882992384,4,[0,2,4],false),(14699973487531969536,4,[0,2,4],false),(14757170082422194176,4,[0,2,3],false),(71777214294589695,4,[1,2,4,0],false),(1085102592571150095,4,[0,3,4,1],false)]
set_option maxRecDepth 16384 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(1,0,2)]),(0,[(1,0,2),(2,1,2)]),(1,[(1,0,2),(2,1,2)]),(6,[(1,0,1)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(7,[(1,0,1)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,0,2),(2,1,3)]),(12,[(2,0,2)]),(0,[(0,1,3)]),(1,[(0,2,3)]),(15,[(2,0,1)]),(0,[(0,1,3),(0,2,3)]),(1,[(0,2,3),(0,1,3)]),(15,[(1,0,1)]),(12,[(1,0,2)]),(0,[(3,2,3)]),(1,[(1,0,2),(0,4,1)]),(0,[(0,1,2),(1,0,2)]),(1,[(2,1,2)]),(10,[(1,0,1)]),(13,[(1,0,1)]),(0,[(1,0,2),(0,1,3)]),(11,[(1,0,1)]),(1,[(0,2,3),(2,1,3)]),(0,[(0,2,3),(1,0,2),(0,1,3)]),(0,[(0,2,3)]),(7,[(1,0,2)]),(1,[(2,1,3),(3,4,1)]),(12,[(2,0,2),(1,3,1)]),(0,[(0,2,3),(1,0,2)]),(6,[(1,0,2)]),(14,[(1,0,1)]),(1,[(2,1,3)]),(12,[(1,0,1)]),(1,[(0,1,3),(3,4,2)]),(15,[(1,0,2)]),(0,[(3,2,3),(1,0,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,1,2),(1,4,3)]),(1,[(0,1,2),(1,4,3)]),(1,[(0,1,2),(3,4,3)]),(1,[(2,1,2),(3,4,3)]),(0,[(2,1,2)]),(11,[(1,0,2)]),(9,[(0,1,2)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,2,3),(3,4,1)]),(0,[(2,1,3),(0,2,3)]),(1,[(2,2,3),(0,1,3)]),(1,[(1,2,3)]),(1,[(2,1,3),(3,4,2)]),(0,[(2,1,3)]),(1,[(2,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[0,2]],[3,6,7,9,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,4,5,8,10,16,17,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,65536,131072,262144,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 73 73 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[10,4,13,15,5,7,9,16,12,1,33,0,17,3,2,8],[14,6,11,34,24,21,27,77,75,44,29,73,76,79,31,30],[74,81,92,83,80,25,39,91,57,18,78,87,84,86,35,48],[82,109,108,110,85,88,53,122,94,99,132,116,103,22,40,105],[118,93,50,95,98,100,102,134,63,133,123,41,49,97,56,104],[32,28,26,106,36,112,107,115,89,42,90,96,129,101,136,120],[117,131,60,142,144,54,146,67,68,154,113,23,46,55,19,20],[43,51,126,47,64,135,37,38,125,130,52,58,59,141,124,61],[128,143,147,65,137,66,111,149,151,150,153,152,70,114,62,119],[138,139,69,145,71,72,45]]
def s19_d_3 : List (List Nat) := [[w70,w3,w111,w100],[w112,w70,w100,w68],[w113,w70,w111,w17],[w70,w111,w100],[w91,w70,w114,w68],[w7,w3,w115,w100],[w91,w116,w68,w78],[w117,w118,w100,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 8 [348144657568021403]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 8 = s19_d_3.length := rfl
def s19_d_4_0 : List (List Nat) := [[w13,w3,w111,w17,w78],[w112,w3,w17,w68,w78],[w70,w3,w111,w17,w78],[w70,w3,w28,w100,w68],[w112,w3,w100,w68,w78],[w70,w111,w17,w78],[w70,w28,w100,w68],[w104,w3,w111,w78],[w3,w119,w111,w17,w78],[w113,w3,w111,w17,w78],[w112,w3,w17,w99,w78],[w70,w3,w120,w100,w68],[w121,w112,w3,w17,w78],[w112,w5,w70,w100,w17],[w122,w112,w3,w17,w78],[w123,w112,w3,w17,w78],[w29,w112,w3,w17,w78],[w70,w3,w100,w114,w68],[w7,w70,w100,w68,w109],[w91,w7,w70,w100,w68],[w117,w7,w70,w3,w100],[w91,w3,w114,w68,w78],[w124,w70,w28,w17,w78],[w125,w117,w3,w100,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_0 : LevelN true s19_T 4 s19_d_4_0 := levelStep_fast (nl := 8) (nx := s19_x_3) (decHints s19_P 62 [13892121286168783675,12370065076473874868,15747764815539916218,13455535351765780661,10042019649381142185,13528756865835249983,13484896315877667534]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_1 : List (List Nat) := [[w29,w126,w70,w17,w78],[w3,w127,w120,w17,w78],[w124,w3,w120,w17,w78],[w70,w3,w17,w114,w99],[w7,w70,w17,w99,w109],[w91,w116,w5,w17,w78],[w91,w5,w70,w17,w114],[w121,w7,w70,w17,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_1 : LevelN true s19_T 4 s19_d_4_1 := levelStep_fast (nl := 8) (nx := s19_x_3) (decHints s19_P 7 [52859481814174541]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4 : List (List Nat) := (s19_d_4_0 ++ s19_d_4_1)
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := (LevelN_append s19_l_4_0 s19_l_4_1)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 32 = s19_d_4.length := rfl
def s19_d_5_0 : List (List Nat) := [[w13,w3,w28,w17,w68,w78],[w128,w3,w28,w17,w68,w78],[w70,w3,w28,w17,w68,w78],[w70,w28,w17,w68,w78],[w104,w3,w28,w68,w78],[w3,w111,w28,w17,w68,w78],[w3,w111,w28,w17,w78],[w3,w111,w17,w78],[w129,w3,w28,w17,w78],[w3,w34,w17,w68,w78],[w95,w7,w3,w17,w68,w78],[w7,w3,w107,w17,w68,w78],[w128,w3,w130,w17,w68,w78],[w3,w130,w17,w68,w78],[w70,w3,w120,w17,w68,w78],[w3,w120,w17,w68,w78],[w112,w5,w3,w100,w17,w78],[w112,w5,w3,w17,w78],[w7,w70,w3,w100,w17,w68],[w7,w70,w3,w100,w68],[w3,w28,w131,w17,w78],[w91,w7,w3,w17,w68,w78],[w70,w28,w131,w17,w78],[w7,w3,w100,w68,w109,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 32) (nx := s19_x_4) (decHints s19_P 221 [8213094628178785087,2255209243209335286,13452193313208364455,4260021288114567866,14535573031088724795,13309463233714842041,13381523936613452650,12370415706865711284,12393021804714331238,14174158131992591034,14536101780170070694,12368210911174609769,11200703759505406394,5452235426364093813,13977549933119847110,3146343007703511514,795920031275523468,13971821873593130844,16945950885158933499,1032262327988068235,2189700441561679119,17993682678040694555,13410520239955032675,18046199322879161329,15143018402860416]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w91,w7,w3,w100,w68,w78],[w117,w7,w3,w100,w78],[w3,w34,w66,w17,w78],[w95,w7,w3,w66,w17,w78],[w29,w70,w3,w120,w17,w78],[w3,w120,w131,w17,w78],[w7,w3,w17,w99,w109,w78],[w91,w7,w3,w17,w99,w78],[w7,w70,w3,w100,w17,w99],[w91,w5,w3,w17,w114,w78],[w124,w7,w70,w3,w17,w78],[w7,w70,w3,w131,w100,w17],[w7,w5,w70,w3,w100,w80],[w91,w7,w5,w70,w100,w17],[w91,w103,w7,w5,w17,w78],[w7,w5,w70,w3,w132,w17],[w104,w7,w5,w108,w3,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 32) (nx := s19_x_4) (decHints s19_P 80 [6606832866686266251,3895463126115041038,12949178303935899221,2463302673528366699,3616124599604934283,18091235748706204715,10664484401096650457,4399915636675645389,17330737293575781903,24569936912]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 41 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w3,w28,w17,w68,w78],[w133,w3,w28,w17,w78],[w7,w13,w3,w17,w68,w78],[w22,w5,w3,w28,w17,w78],[w7,w128,w3,w17,w68,w78],[w25,w5,w3,w28,w17,w78],[w7,w70,w3,w17,w68,w78],[w104,w5,w3,w28,w17,w78],[w7,w3,w100,w17,w68,w78],[w7,w3,w100,w68,w78],[w104,w7,w3,w68,w78],[w7,w13,w3,w66,w17,w78],[w7,w3,w66,w17,w78],[w7,w5,w89,w3,w17,w78],[w7,w5,w13,w3,w17,w78,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 41) (nx := s19_x_5) (decHints s19_P 437 [7375958974804004411,2256579092954274731,11259828992552318140,5450684570187253323,13383180023201992251,16479484360391042732,9432420961579480769,8409260540801261163,8481387250888162141,6396017210572501477,12804778704906835726,9807550721388097974,13165914767949741375,15696368198539601585,5387543600827163570,16453090025515095326,12948892043980258240,12731877029558139316,12876549894833910006,1111129852317447353,12469705660277318323,17423785619614605115,8455282908840823553,16410099941872034867,4259903611623947203,12878073282638330726,13599105121313033858,67809291341938089,4283974445127938335,6304436702567290699,3811720895197858933,12763178610584367845,5996281214492707704,3842540384596475445,6138658325336569795,12907093713676242515,16374622821511462072,15555985335436648017,6591332659697772398,17754692911055827767,6565762161405126384,12890591397922691874,13189683705275374373,8401346858264408752,5706148198123772686,901489]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w95,w7,w5,w13,w3,w17,w78],[w95,w7,w5,w3,w17,w78],[w7,w5,w3,w17,w105,w78],[w7,w5,w3,w17,w105],[w135,w7,w5,w3,w17],[w7,w106,w3,w17,w78],[w7,w5,w3,w107,w17,w78],[w7,w3,w100,w17,w99,w78],[w7,w3,w17,w99,w78],[w7,w70,w3,w131,w17,w78],[w7,w3,w131,w17,w78],[w7,w5,w70,w3,w17,w80,w78],[w91,w7,w5,w3,w100,w17,w78],[w91,w7,w5,w3,w17,w78],[w7,w5,w70,w3,w100,w17,w78],[w7,w5,w70,w3,w100,w17],[w85,w7,w5,w3,w100,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 41) (nx := s19_x_5) (decHints s19_P 416 [826255474979251441,1162230606928227115,1977916748997818113,3133145293813151515,6577882318133833739,2390849556492620436,13033534998175559201,16310646028151967239,482976829446184448,16437578242537742443,5277733768783115875,13164684878280666697,15318026573822734518,31832021282145521,7372243840305287031,3693223557033064295,12850374316573401691,16451193345036104245,2175771175066213985,7053804364339890500,13533798584101575613,1960140005386715377,2175721646459657107,16600539133658657563,16365618281490816576,17955638800688684609,15501882168538910596,18036777905270063366,1948806806578540353,8616592298846391851,3448942692968566785,12716902870863165306,1274644047582966565,13275733191030518513,6592526014394123511,8992620964302140703,1019731202041525535,6565703504769256783,8917962972449553425,17357949332011284408,17826770]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := [[w104,w7,w5,w70,w3,w17,w78],[w7,w5,w136,w3,w17,w78],[w7,w137,w3,w17,w78],[w7,w5,w138,w3,w17,w78],[w7,w5,w110,w3,w17,w78],[w104,w103,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelN true s19_T 6 s19_d_6_2 := levelStep_fast (nl := 41) (nx := s19_x_5) (decHints s19_P 149 [2717990011217670146,12732441591538540323,5022806726399930545,16213556867302050089,5649878150102979105,2716199755158798817,12732441591545730482,3788820428500414641,1258507705013834079,3101602503156509451,76598943362390811,13844877732194664727,1001857731199021]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (s19_d_6_0 ++ (s19_d_6_1 ++ s19_d_6_2))
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append s19_l_6_0 (LevelN_append s19_l_6_1 s19_l_6_2))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 38 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w7,w3,w17,w68,w78],[w7,w5,w13,w3,w17,w78],[w7,w5,w3,w17,w19,w78],[w22,w7,w5,w3,w17,w78],[w7,w5,w70,w3,w17,w78],[w7,w5,w3,w17,w78,w139],[w85,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 38) (nx := s19_x_6) (decHints s19_P 448 [13059292043838024763,4296986254073118403,4957097550621361075,15474624853531869199,8865248194444677973,17343627133661458608,1085137712995568416,10555038606232629250,5024051227991856219,12835328403500806146,1212267704860433189,1945570569845976343,7712049187229467056,16153005245130126304,2596611096895967781,17294352544948158494,796582709602340081,801688542612992635,148375324298744331,12716775367731372558,8865247920027451399,2676561084184987568,135672794655613006,18306898817750380667,12238712816578752,8865342596762781176,4115018453141751728,12986687663922684404,1387037984766504961,17445589064545788209,72532699260542805,9435341453408600289,16225913862245712911,3593919853333516466,4724524030071627550,1814737414335238624,1756169731898741294,10439697502432858411,1958799833637986065,675267267285987342,16357135088036284336,16213433764025705970,129186599170]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w104,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 38) (nx := s19_x_6) (decHints s19_P 68 [4796908796849651890,1015229672065241666,4439568297090572066,14217345129419122749,1243260549916927272,4846592653]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 8 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 8) (nx := s19_x_7) (decHints s19_P 22 [10431437958206471691,3241689157698542670,670235991469]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 3327647950551526958
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32]
def s20_QM : List Nat := [1,16,64,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 3233633873789201632
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false),(14757395258967641292,2,[2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,128,1024,2048,8192]
def s21_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,6,1,4,9,11,10,8,3,7,5]]
def s21_d_3 : List (List Nat) := [[w7,w9,w26,w3],[w7,w5,w140,w3],[w58,w7,w26,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 3 [1186]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 3 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w7,w9,w5,w3,w17],[w58,w7,w5,w3,w17],[w7,w26,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (decHints s21_P 22 [4774521934178487043,105976450]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 16 [7023809049999049472,1505]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 862452488622050296
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (3689348814741910323,2,[2,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(3689348814741910323,2,[2,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,256,512,2048]
def s22_QM : List Nat := [1,2,4,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s22_d_3 : List (List Nat) := [[w7,w5,w3,w141],[w7,w5,w3,w142],[w10,w7,w3,w141],[w10,w7,w3,w142]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [481]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 4 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w7,w3,w143,w17],[w10,w7,w5,w3,w17],[w10,w7,w3,w17],[w7,w26,w5,w3,w17],[w29,w7,w5,w3,w17],[w7,w5,w3,w17,w19],[w45,w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 4) (nx := s22_x_3) (decHints s22_P 23 [2382986279397827123,18036850]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 7 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 22 [2838713958108512992,3013814568]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12304021926451391168
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 3092331279373970154
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s24_B s20_B s20_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s24_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 772642798296431240
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (281470681808895,4,[0,3,2,1],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (18374966859414961920,3,[0,2,4],false) := mkSlice (w := 8) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_15 : SliceProp true s25_R s25_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_16 : SliceProp true s25_R s25_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_17 : SliceProp true s25_R s25_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_18 : SliceProp true s25_R s25_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_19 : SliceProp true s25_R s25_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(12297829382473034410,5,[1,3,2,4],false),(6148914691236517205,5,[2,3,1,4],false),(2459565876494606882,4,[3,2,4],false),(3689292520605548544,4,[0,2,3],false),(12297641735351828480,4,[1,2,3],false),(11574427654092267680,4,[1,3,4],false),(5787213827046133840,4,[3,1,4],false),(1229782938247303441,4,[2,3,4],false),(281470681808895,4,[0,3,2,1],false),(71777214294589695,4,[0,2,4,1],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,3,[0,2,4],false),(13889313184910721216,3,[0,3,4],false),(3674993371882992384,3,[0,2,4],false),(14699973487531969536,3,[0,2,4],false),(67555025218437360,3,[0,4,1],false),(71776119077928960,3,[0,2,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_19
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(8,[(1,0,1)]),(9,[(1,0,1)]),(7,[(1,0,2)]),(0,[(3,0,1),(0,1,3)]),(5,[(0,1,2)]),(2,[(3,1,2),(3,4,0)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(9,[(0,1,2)]),(1,[(0,1,3)]),(0,[(0,1,2)]),(2,[(1,1,3),(0,4,0)]),(2,[(1,1,3)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,3)]),(9,[(3,0,1)]),(6,[(0,0,2)]),(8,[(2,0,1)]),(6,[(3,0,2)]),(9,[(3,0,1),(3,3,2)]),(8,[(2,0,1),(1,3,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(3,1,2),(3,4,3)]),(2,[(2,2,3),(1,1,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,23,25,27],[0,1,2,4,5,6,8,10,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s25_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 49 49 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[15,5,6,0,3,1,18,2,4,12,10,11,13,9,7,14],[8,19,20,16,21,17,26,24,35,22,33,32,34,30,27,31],[37,45,51,49,50,52,53,56,54,55,60,68,57,58,59,61],[62,63,65,66,46,67,69,126,64,23,79,84,85,86,91,103],[70,71,77,80,81,89,97,110,112,124,127,72,75,76,82,88],[92,96,109,111,113,114,116,117,118,119,120,122,123,180,73,74],[78,87,90,94,95,98,99,100,101,102,104,105,106,107,108,115],[121,132,134,138,151,154,155,157,39,83,93,125,128,129,133,135],[136,137,139,140,145,152,158,160,165,166,179,40,28,42,130,141],[146,147,148,156,161,162,163,164,167,168,169,170,171,173,175,176],[177,181,182,186,187,25,131,142,143,144,149,150,153,159,172,174],[178,47,185,188,189,192,196,43,36,38,41,29,44,183,184,190],[191,193,194,195,197,48]]
def s25_d_2 : List (List Nat) := [[w90,w68,w144],[w3,w145,w68],[w146,w68,w144]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 3 [3406164063]) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 3 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w70,w147,w17,w68],[w148,w13,w147,w78],[w13,w70,w147,w68],[w67,w13,w149,w78],[w67,w13,w70,w72],[w67,w13,w84,w70],[w77,w67,w13,w78],[w77,w67,w70,w17],[w13,w70,w150,w68],[w151,w152,w13,w70],[w81,w70,w34,w68],[w153,w3,w34,w68],[w73,w70,w34,w68],[w90,w73,w70,w68],[w90,w70,w136,w68],[w7,w13,w68,w144],[w146,w3,w68,w154],[w146,w73,w70,w68],[w83,w153,w3,w68],[w83,w73,w70,w68],[w73,w7,w68,w144]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 3) (nx := s25_x_2) (decHints s25_P 21 [15837985596913856971,14395133612033608796,137215007773689]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 21 = s25_d_3.length := rfl
def s25_d_4_0 : List (List Nat) := [[w49,w7,w70,w155,w17],[w49,w7,w156,w70,w17],[w157,w67,w3,w68,w78],[w7,w158,w13,w68,w78],[w58,w13,w34,w68,w78],[w90,w58,w13,w68,w78],[w5,w13,w70,w34,w68],[w90,w5,w13,w70,w68],[w151,w7,w5,w13,w70],[w159,w67,w3,w17,w72],[w3,w147,w17,w68,w78],[w67,w13,w70,w17,w68],[w13,w3,w147,w68,w78],[w148,w67,w13,w78],[w67,w13,w70,w68,w78],[w67,w13,w70,w68],[w67,w13,w3,w72,w78],[w22,w67,w128,w78],[w22,w67,w3,w72,w78],[w67,w84,w3,w17,w78],[w67,w128,w70,w17,w78],[w67,w128,w70,w17],[w67,w3,w17,w149,w78],[w67,w70,w3,w17,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 21) (nx := s25_x_3) (decHints s25_P 45 [194425241704534367,13243328306499128395,13382950714053277620,15856523907977448388,14752855597423251136]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := [[w67,w84,w70,w3,w17],[w77,w67,w3,w17,w78],[w3,w150,w17,w68,w78],[w152,w13,w70,w17,w68],[w13,w3,w150,w68,w78],[w152,w13,w70,w68,w78],[w152,w13,w70,w68],[w151,w152,w3,w17,w78],[w151,w152,w70,w3,w17],[w70,w34,w17,w68],[w7,w153,w3,w17,w68],[w73,w7,w70,w17,w68],[w7,w13,w70,w68,w80],[w81,w7,w13,w70,w68],[w73,w3,w34,w68,w78],[w148,w13,w34,w68,w78],[w13,w70,w34,w68],[w90,w73,w3,w68,w78],[w148,w90,w13,w68,w78],[w90,w13,w70,w68],[w7,w13,w153,w3,w68],[w148,w73,w7,w13,w78],[w73,w7,w13,w70,w68],[w146,w73,w3,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 21) (nx := s25_x_3) (decHints s25_P 76 [2115667611746098380,15190647867384208715,4596881887983975778,13033348315928528829,13241944629820431389,11198123208562419143,13816269584973851933,14822987805987682745,2373821893]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_2 : List (List Nat) := [[w83,w73,w3,w68,w78],[w73,w7,w3,w68,w154],[w73,w7,w153,w3,w68],[w73,w7,w70,w68,w78],[w73,w7,w70,w68],[w7,w13,w68,w149,w78],[w7,w13,w70,w72,w68],[w7,w13,w70,w136,w68],[w7,w13,w84,w70,w68],[w151,w7,w13,w70,w68],[w77,w7,w13,w68,w78],[w151,w7,w128,w70,w17],[w77,w7,w70,w17,w68],[w29,w7,w13,w70,w80],[w7,w5,w13,w70,w160],[w5,w70,w34,w66,w17],[w70,w34,w66,w17],[w81,w5,w70,w34,w17],[w5,w13,w70,w34,w80],[w5,w70,w34,w17,w80],[w90,w5,w70,w136,w17],[w90,w5,w13,w70,w80],[w7,w70,w136,w66,w17],[w7,w13,w70,w66,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_2 : LevelN true s25_T 4 s25_d_4_2 := levelStep_fast (nl := 21) (nx := s25_x_3) (decHints s25_P 31 [18073612879203586523,443037012775296967,17018500928883174414,7506904987340]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_3 : List (List Nat) := [[w42,w7,w13,w70,w80],[w82,w7,w5,w13,w131],[w7,w5,w13,w70,w161],[w82,w162,w7,w5,w13],[w163,w7,w5,w70,w80],[w7,w156,w13,w70],[w124,w82,w7,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_3 : LevelN true s25_T 4 s25_d_4_3 := levelStep_fast (nl := 21) (nx := s25_x_3) (decHints s25_P 6 [6317568]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := ((s25_d_4_0 ++ s25_d_4_1) ++ (s25_d_4_2 ++ s25_d_4_3))
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append (LevelN_append s25_l_4_0 s25_l_4_1) (LevelN_append s25_l_4_2 s25_l_4_3))
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 79 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w47,w7,w3,w17,w72,w78],[w46,w7,w3,w17,w99,w78],[w91,w46,w7,w5,w17,w78],[w49,w7,w70,w17,w68],[w49,w7,w5,w89,w70,w17],[w49,w7,w5,w70,w17,w80],[w81,w49,w7,w5,w70,w17],[w82,w49,w7,w5,w70,w17],[w164,w5,w3,w17,w78],[w152,w59,w3,w17,w68,w78],[w7,w3,w17,w165,w68,w78],[w166,w67,w3,w17,w68,w78],[w7,w3,w167,w68,w78],[w7,w168,w3,w17,w78],[w157,w7,w3,w68,w78],[w169,w7,w3,w17,w68,w78],[w170,w67,w3,w17,w68,w78],[w171,w5,w158,w3,w17,w78],[w171,w3,w17,w68,w78],[w172,w5,w158,w3,w17,w78],[w172,w3,w17,w68,w78],[w172,w5,w3,w100,w17,w78],[w7,w3,w173,w68,w78],[w7,w5,w3,w17,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 111 [11203719452311531524,3115148627118226331,3115148623851810188,1014354115567403703,4014876293870590539,8940042244311945651,1274826303076410977,1950373106393619969,1953237547072205233,5425618790849917696,148370033419]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w7,w158,w3,w17,w68,w78],[w7,w5,w158,w13,w17,w78],[w58,w7,w13,w68,w78],[w58,w5,w13,w34,w17,w78],[w90,w58,w5,w13,w17,w78],[w7,w5,w3,w17,w175,w78],[w67,w5,w3,w17,w72,w78],[w67,w3,w17,w68,w78],[w92,w67,w3,w17,w78],[w67,w5,w3,w100,w17,w78],[w152,w5,w3,w17,w72,w78],[w152,w3,w17,w68,w78],[w7,w5,w13,w70,w17,w68],[w5,w13,w3,w34,w68,w78],[w90,w5,w13,w3,w68,w78],[w7,w5,w13,w70,w68,w78],[w7,w5,w13,w70,w68],[w7,w5,w128,w70,w17,w78],[w7,w5,w128,w70,w17],[w151,w7,w5,w3,w17,w78],[w151,w7,w5,w70,w3,w17],[w77,w7,w5,w3,w17,w78],[w159,w7,w3,w17,w68,w78],[w152,w67,w3,w17,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 145 [3797427495654572383,197538030344778933,12960422673145408299,7604978618931984,1275838227317214225,1277528176715308545,13140144488947141386,7650256687791684623,11170810517825244380,194411436098484992,270463346546899718,12745252070210630096,5896742816099859215,1124875]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w152,w67,w3,w17,w78],[w67,w7,w3,w17,w72,w78],[w101,w67,w7,w3,w17,w78],[w159,w67,w3,w17,w68,w78],[w67,w13,w3,w17,w68,w78],[w67,w13,w3,w68,w78],[w22,w67,w3,w68,w78],[w67,w128,w3,w17,w78],[w148,w67,w3,w17,w78],[w67,w70,w3,w17,w68,w78],[w67,w70,w3,w17,w68],[w85,w67,w3,w17,w68],[w67,w3,w100,w17,w68,w78],[w67,w3,w17,w72,w68,w78],[w67,w3,w17,w72,w78],[w101,w67,w3,w17,w78],[w7,w3,w17,w68,w176,w78],[w177,w7,w3,w17,w72,w78],[w152,w13,w3,w17,w68,w78],[w152,w13,w3,w68,w78],[w22,w152,w3,w68,w78],[w152,w70,w3,w17,w68,w78],[w152,w70,w3,w17,w68],[w85,w152,w3,w17,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 229 [2196368944584438177,13419932059020079329,11171659215167087805,5405639025664241787,12703255764095389789,5444090008195189524,12806460599440310347,10181236536575592961,12689871730946145232,13021547751617442993,140961611856793604,13835954177667996416,5480229857354714591,13654647657132149760,985581526967435700,1966748238593782831,342753721913699086,6634118138634633291,13236215029870578507,3388031489245137671,1030052252807598037,12717016714392312576,1140007779445041927,1010978608156560158,92]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w152,w3,w100,w17,w68,w78],[w152,w3,w17,w72,w68,w78],[w3,w34,w17,w68,w78],[w90,w3,w17,w68,w78],[w73,w7,w3,w17,w68,w78],[w22,w7,w13,w68,w78],[w7,w13,w70,w17,w68],[w13,w3,w34,w68,w78],[w90,w13,w3,w68,w78],[w73,w7,w13,w3,w68,w78],[w73,w7,w3,w68,w78],[w148,w7,w13,w68,w78],[w7,w13,w70,w68,w78],[w7,w13,w70,w68],[w7,w13,w3,w72,w68,w78],[w22,w7,w128,w68,w78],[w22,w7,w3,w72,w68,w78],[w7,w84,w3,w17,w68,w78],[w7,w128,w70,w17,w68,w78],[w7,w128,w70,w17,w68],[w178,w3,w17,w68,w78],[w179,w3,w17,w68,w78],[w7,w3,w17,w68,w149,w78],[w151,w7,w3,w17,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 267 [1613167637671759487,10457092969009648593,4551225087725576422,13351766559194205630,7472801414756524260,2449895093399610143,17370211964334113292,10822035252197418528,5577322170025113195,8284768923471674235,13142945633634576747,17739665698122414009,17955714233687399282,17983787552976080737,3388026656094105506,16479563901378286332,6722637503337063152,17786604665646828363,7731391363138952018,17295147165847088175,2277591022337175616,62376925044906853,14496841970539232635,17329028862708798195,5448030962224205603,3157263945812364173,2368982398327784043,1878277245150215008,11530534571976182529,8860755517690]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := [[w104,w7,w70,w3,w17,w68],[w7,w70,w3,w17,w72,w68],[w7,w70,w3,w17,w68,w80],[w81,w7,w70,w3,w17,w68],[w7,w84,w70,w3,w17,w68],[w151,w7,w70,w3,w17,w68],[w77,w7,w3,w17,w68,w78],[w180,w3,w17,w68,w78],[w181,w3,w17,w68,w78],[w29,w7,w13,w70,w17],[w29,w104,w7,w70,w3,w17],[w29,w7,w70,w3,w17,w80],[w29,w81,w7,w70,w3,w17],[w64,w7,w5,w13,w70],[w7,w5,w70,w3,w160,w17],[w92,w7,w5,w13,w70,w17],[w82,w92,w7,w5,w3,w17],[w91,w92,w7,w5,w3,w17],[w5,w3,w34,w66,w17,w78],[w3,w34,w66,w17,w78],[w5,w13,w70,w34,w17],[w5,w70,w34,w17],[w90,w5,w3,w66,w17,w78],[w90,w3,w66,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 146 [2252065552428919561,17523260919009513719,3742842657058078577,12687099136047006450,18134307171710603268,7833672607503203254,7739836248006777614,12151144141557609,2891135477134349755,7390959728541708347,7834327580057606073,4268020920551917259,13093727668551203359,12907258678359485621,7647026362925673660,2858827323]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := [[w90,w5,w13,w70,w17],[w7,w5,w13,w70,w66,w17],[w7,w13,w70,w66,w17],[w7,w3,w94,w66,w17,w78],[w42,w7,w13,w70,w17],[w7,w3,w155,w17,w78],[w7,w5,w13,w70,w80,w78],[w7,w5,w13,w70,w131,w17],[w162,w7,w5,w13,w70,w17],[w7,w5,w13,w70,w136,w17],[w81,w7,w5,w13,w70,w17],[w7,w5,w13,w70,w17,w80],[w7,w5,w13,w70,w80],[w82,w7,w5,w13,w70],[w7,w156,w70,w3,w17,w78],[w7,w156,w3,w17,w78],[w7,w70,w3,w17,w99],[w91,w7,w5,w70,w17],[w7,w5,w110,w70,w17],[w7,w5,w89,w3,w131,w17],[w82,w7,w5,w3,w131,w17],[w124,w7,w5,w70,w3,w17],[w7,w5,w70,w3,w17,w161],[w82,w162,w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 182 [17783701364979489627,7863103922626324049,7574887125583117583,17433451433757219598,13118699221696624134,7074505094970783339,211892602402132982,17351068844439591680,8571180093250943968,2261387151197820614,15128786772140429563,5736741861102398251,7302037934976448096,13165831571417196140,7074787642745926070,12733478750049776128,795763116942275504,1082751922104971042,1013069265636471311]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := [[w7,w70,w3,w155,w17],[w7,w5,w70,w136,w17,w80],[w7,w156,w70,w3,w17],[w98,w7,w3,w17,w99,w78],[w182,w7,w3,w17,w99,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 79) (nx := s25_x_4) (decHints s25_P 24 [16165325753334937792,57807952099019200]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := ((s25_d_5_0 ++ (s25_d_5_1 ++ s25_d_5_2)) ++ ((s25_d_5_3 ++ s25_d_5_4) ++ (s25_d_5_5 ++ s25_d_5_6)))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append s25_l_5_0 (LevelN_append s25_l_5_1 s25_l_5_2)) (LevelN_append (LevelN_append s25_l_5_3 s25_l_5_4) (LevelN_append s25_l_5_5 s25_l_5_6)))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 149 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w7,w2,w3,w17,w68,w78],[w47,w7,w3,w17,w68,w78],[w47,w92,w7,w3,w17,w78],[w47,w7,w5,w3,w100,w17,w78],[w46,w7,w3,w17,w68,w78],[w46,w7,w5,w3,w100,w17,w78],[w104,w46,w7,w5,w3,w17,w78],[w49,w7,w3,w17,w68,w78],[w49,w7,w5,w70,w17],[w7,w183,w3,w17,w78],[w184,w7,w5,w3,w17,w78],[w59,w5,w3,w17,w24,w78],[w59,w7,w3,w17,w68,w78],[w7,w3,w17,w24,w68,w78],[w7,w5,w3,w17,w165,w78],[w185,w166,w5,w3,w17,w78],[w185,w7,w3,w17,w68,w78],[w185,w7,w5,w3,w100,w17,w78],[w7,w186,w3,w17,w78],[w166,w7,w3,w17,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 427 [12254753194530875443,3593892405964802689,1486497999878756894,12745209253822349642,3693205963902496769,1955155030757044641,12335836024145649715,12086002965429227946,9300750966959733538,6583004560942807131,11173907388071284248,1043455982607905057,16406865305759624427,13106515826267601779,13753077217386226610,14901790822239230668,1416978205453725324,9996209525347183123,8593630405782550647,9489281995082768004,6575564544494831032,2495804988914812987,12758951262739403115,5438963729206174102,13740730573564940667,9833741805583311156,5959717664098761277,4677000562251086635,6564423366741334045,11790759285997234747,13381525525204712738,1924091149091977652,6570209879747585044,6989834416518019870,18199293944185659809,461995304593]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w79,w7,w3,w17,w68,w78],[w7,w5,w3,w17,w167,w78],[w157,w7,w5,w3,w17,w78],[w170,w7,w3,w17,w68,w78],[w58,w171,w5,w3,w17,w78],[w171,w5,w3,w17,w78],[w58,w172,w5,w3,w17,w78],[w172,w5,w3,w17,w78],[w63,w7,w5,w3,w17,w78],[w7,w5,w3,w17,w173,w78],[w148,w7,w5,w3,w17,w78],[w7,w5,w140,w3,w17,w78],[w162,w7,w5,w3,w17,w78],[w58,w7,w5,w158,w3,w17,w78],[w7,w5,w158,w3,w17,w78],[w58,w7,w3,w17,w68,w78],[w58,w7,w5,w13,w17,w78],[w58,w7,w5,w3,w100,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 473 [11653796635535346210,1290757528320872939,1373964346233130561,4916623841872993043,15101492541317987131,8612085032568434965,16406865991266014280,1246735210302672400,2168441567199303385,1014919681461577650,10176792772994640667,1034608631885443297,16552102664680247268,6582926842602566577,13433986635187034897,11652414615655198929,1346957947565910955,3124138739713579994,1106525598662732635,9840616530170542773,10427927404497056185,13311150130002964489,12919511332736267441,6004295770393789748,2237034588456893579,1949567947420175216,13218267979634842504,16180108665623263408,10499361008583476352,13333882013459239694,2357775902157014634,12804332669702441742,15623562292332531233,3833834873980849008,13308334077353538293,13411913819659307920,12806323904959327505,5886685857139351796,3106123865812743451,6132495394815351595,3657861518154989595,4826375253216899979,12910460520886119211,13065130612710452282,8120185519885471987,795]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w67,w5,w3,w17,w68,w78],[w67,w5,w3,w17,w78],[w152,w5,w3,w17,w68,w78],[w152,w5,w3,w17,w78],[w64,w7,w3,w17,w68,w78],[w92,w7,w3,w17,w68,w78],[w7,w5,w13,w3,w17,w68,w78],[w7,w5,w13,w3,w68,w78],[w22,w7,w5,w3,w68,w78],[w7,w5,w128,w3,w17,w78],[w7,w5,w70,w3,w17,w68,w78],[w7,w5,w70,w3,w17,w68],[w85,w7,w5,w3,w17,w68],[w7,w5,w3,w100,w17,w68,w78],[w7,w5,w3,w17,w72,w68,w78],[w7,w5,w3,w17,w72,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 447 [11646620492785324522,12745217326884561338,13024902501969867186,3110600526312570497,10446691567285047201,3321603499277393451,1950536793519665546,410308812346167729,1145070146480763152,4259942688374078992,16359617708936805211,3678887957639144082,1949540913396785434,17418291075435624738,1957574015610632848,12363255319507900199,1120086446285441451,195395452478163377,1011395404575550251,481934196071260347,1099424010527293579,626997927427223562,3099242559784039763,16164827034662789163,268810472282130864,3826682184202191289,17811464603473218387,13986827713590788144,2256849534253534209,43641227306169076,4263566528151859323,2028347028114884016,1098608931718094876,361749160487088399,194217881879203365,2314889448282340139,12907072785433501742,15039536461975329587,2817876310480839679,802521187011314187,2356933968965542668,140403423031]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w101,w7,w5,w3,w17,w78],[w67,w7,w3,w17,w68,w78],[w67,w3,w17,w68,w78],[w7,w3,w17,w68,w187,w78],[w177,w7,w3,w17,w68,w78],[w152,w7,w3,w17,w68,w78],[w152,w3,w17,w68,w78],[w7,w13,w3,w17,w68,w78],[w7,w13,w3,w68,w78],[w22,w7,w3,w17,w68,w78],[w22,w7,w3,w68,w78],[w7,w128,w3,w17,w68,w78],[w148,w7,w3,w17,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 489 [5814722747817672888,12745779698761146885,1385590947112422176,5452093378486479374,14605444205004922826,12896672234040163748,1108448227627743754,3446093946450215163,12808007543401264318,4561022992560161777,1102058420740090371,1953734423264068092,1215990611220427233,9293917948082823585,1272582603330882058,13411456907483590683,2423397507415412241,17371704469776481969,12820374512769634145,3248416373349421543,18352708445086479903,1945768295772397379,1089848080742871067,12695449348533907681,16211165559375642289,5446048024761170833,13332539637047292137,17363265847880898923,5727337074249615718,17994044383399573937,13165914774002401506,13382151363228323175,13524419566574267286,18136201767778465019,5425599093303324740,5425542473574363571,13022445006666118326,7256625334529078884,3523137946365290059,1124627773959485003,11203719755401049268,66340456959897723,11867424047076785083,122072244175876513,155443458846243769,7629533990290608,17373656098359539535,5411921286054129989,1989419995836298767,13021664963971887167,7682288196366772]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w7,w70,w3,w17,w68,w78],[w7,w70,w3,w17,w68],[w85,w7,w3,w17,w68],[w7,w3,w100,w17,w68,w78],[w104,w7,w3,w17,w68,w78],[w7,w3,w17,w72,w68,w78],[w101,w7,w3,w17,w68,w78],[w7,w3,w17,w68,w78],[w29,w7,w13,w3,w17,w78],[w29,w22,w7,w3,w17,w78],[w29,w7,w70,w3,w17,w78],[w29,w7,w70,w3,w17],[w85,w29,w7,w3,w17],[w29,w7,w3,w100,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 479 [11228020602854644250,4581485428183112571,5722873364053340600,14031845053496212403,13859257547623899648,842308901138045696,162018989964700795,7347265505467692976,18137693276913755999,9579362066390007792,12860910285540274400,13979844405745470393,17993740315528267696,13501997768800665651,8212853892825621216,13343638920733168959,13407678661765796388,13372061556308396804,7752089924164433588,3394054179862948130,4967522761688727802,888881019661579855,1016443847680602681,18022027260755319586,17348343923368532759,21112486146022322,1880852843226417954,1873763120942029338,12803904941042940178,2958355585528740609,14320200800769459378,11103935134347006658,7400013324091242778,12919479786000834793,13374021442534617828,7392178940462375140,12799689611137655587,5425590896763452604,4549310922001658473,13961752702136535851,15833264429381961249,14684950539931474891,14121141501340531894,2578841009214078822,7905442683634367454,1880853805051994670,2566436470298217]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w29,w104,w7,w3,w17,w78],[w7,w61,w5,w3,w17,w78],[w188,w7,w5,w3,w17,w78],[w7,w5,w189,w3,w17,w78],[w64,w7,w5,w13,w3,w78],[w22,w64,w7,w5,w3,w78],[w64,w7,w5,w70,w3,w17,w78],[w64,w7,w5,w70,w3,w17],[w85,w64,w7,w5,w3,w17],[w92,w7,w5,w13,w3,w17,w78],[w92,w7,w5,w70,w3,w17],[w92,w7,w5,w3,w100,w17],[w5,w13,w3,w34,w17,w78],[w5,w3,w34,w17,w78],[w90,w5,w13,w3,w17,w78],[w90,w5,w3,w17,w78],[w7,w5,w13,w3,w66,w17,w78],[w7,w5,w3,w66,w17,w78],[w7,w13,w3,w66,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 484 [5449665758686487331,16326309453586937014,6141101311526208640,11063938772251406515,383000315789854720,2542361294922713890,8590252697425447715,660669189765931187,4121050212797207483,626012783930019849,24130982419077427,12733770375742819259,845269540739427110,3220111139782984319,2821224468792354336,5817278713728543490,2355957650266579461,13569188104341427627,12841228395869256482,12691718934917960992,6848698638257566643,3509187158075294969,3076575043675884322,2044523588567588619,10470748252351609113,4293537623175813902,17777314911821196091,3391525262685264852,13093004141786320401,12818291155082667251,16571511574332392885,2664269467817319066,13166673276337041641,12880118373196468917,1128762327981350530,3110680209400745646,6875754978953866075,6021501455184811515,9777791677161828235,12329464423744472196,13989093800260297,6888177613979472693,14531877645146102204,10424614241057171762,11077606476594198030]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w7,w3,w66,w17,w78],[w42,w7,w13,w3,w17,w78],[w22,w7,w5,w13,w17,w78],[w7,w5,w89,w3,w17,w78],[w95,w7,w5,w3,w17,w78],[w7,w5,w13,w70,w17,w78],[w7,w5,w13,w70,w17],[w7,w5,w190,w3,w17,w78],[w81,w7,w5,w3,w17,w78],[w7,w5,w3,w17,w96,w78],[w7,w5,w70,w3,w131,w17,w78],[w7,w5,w3,w131,w17,w78],[w7,w5,w70,w3,w17,w80,w78],[w7,w5,w3,w17,w80,w78],[w82,w7,w5,w70,w3,w17,w78],[w82,w7,w5,w3,w17,w78],[w7,w5,w70,w3,w100,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 515 [13365306124538675323,12803869441911397050,13504900808502348033,7717823930000677776,3200855561685612827,11642265486130657580,7719748760382443945,10055242910568681110,11036963249688236885,13276810186315323787,12901463277784740992,16192986445096860048,12901435486014323040,13164216004241700176,7726887489259352246,7740380626335705915,7740338618754902955,10020076772104301563,10031476487841298005,6569462570339888011,16500431726106598187,12877395194453909291,8027018391480087221,13001887049446004464,4607457361416050431,7446691765972893623,5721526661923861751,1946031902876462959,8578008548325231387,800295225659525899,13020100830013337779,9550077321956341940,13141708980749022820,16192891976306873936,9375183209912732448,3976152563800810628,5888890938293529399,3961209489838125621,9549169773354843991,16768803237560366260,823152177623567216,13210617963654908683,13076014019966989688,4054507061008314544,825661985817948601,10806028407024358667,3115148488255147625,9154412916701342523,13045652025765530407,5827860986908576592,2100503264671243]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w104,w7,w5,w70,w3,w17],[w7,w5,w70,w3,w131,w17],[w162,w7,w5,w70,w3,w17],[w7,w5,w89,w70,w3,w17],[w7,w5,w70,w3,w17,w80],[w81,w7,w5,w70,w3,w17],[w82,w7,w5,w70,w3,w17],[w98,w7,w5,w3,w100,w17,w78],[w7,w5,w3,w100,w17,w99,w78],[w7,w5,w3,w17,w99,w78],[w7,w3,w100,w17,w99,w78],[w7,w3,w17,w99,w78],[w121,w7,w3,w100,w17,w78],[w91,w7,w5,w3,w17,w78],[w104,w7,w5,w3,w100,w17],[w7,w5,w191,w3,w17,w78],[w7,w5,w110,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 149) (nx := s25_x_5) (decHints s25_P 477 [12732251200472955691,18001082208697912912,8625511830036117398,13596398090192489995,12682332311588615090,8754865673581887664,12875871531896862069,50299017853514672,12682635777691136738,9154448171226762028,12877392995379336954,2778451601489375920,16192235855778880523,819855292165025632,4263566531804030475,13170353806900590175,14298685785118215008,817057490722059974,12829350348195572491,17049902561327960288,17730121552139384671,17321454650216127988,6221571618104303752,7674019401972779893,7453191716855310006,13452447983500245062,2631371135222069040,2170931360982741531,12840645941304564560,795835359718538928,802364833762844198,11149428246487763883,10426432090713209231,2846005591425456816,2453109548401078466,16325760520141540107,1018007813138522528,1953216730263314955,6153337004314636467,7609499699596655627,795883029555343115,8506060593935366006,6125144099002811527,9406647582231851803,13167041732947948676,6247912588467810486,7752648489560486069,26123]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (((s25_d_6_0 ++ s25_d_6_1) ++ (s25_d_6_2 ++ s25_d_6_3)) ++ ((s25_d_6_4 ++ s25_d_6_5) ++ (s25_d_6_6 ++ s25_d_6_7)))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 s25_l_6_1) (LevelN_append s25_l_6_2 s25_l_6_3)) (LevelN_append (LevelN_append s25_l_6_4 s25_l_6_5) (LevelN_append s25_l_6_6 s25_l_6_7)))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 134 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w7,w5,w2,w3,w17,w78],[w47,w7,w5,w3,w17,w78],[w46,w7,w5,w3,w17,w78],[w49,w7,w5,w3,w17,w78],[w59,w7,w5,w3,w17,w78],[w7,w5,w3,w17,w24,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 134) (nx := s25_x_6) (decHints s25_P 341 [4482264283960525283,11593484062043726732,12990430006229639396,12835509292282130917,16724214320756694579,16363961672375789584,9548902814625882944,13242240539365682740,12876392435553580466,9635513037061499589,6561328701983970062,4491360438255644904,13592178498730230916,12951727892453857953,4985735562922974915,5120103153876536901,6189122727599946567,2106345785012261150,3290023694845588197,16441381671166751208,11854749916994145920,5208488324189014088,4258893752420734385,3124138231724714913,12948897154838772523,16253015795110207046,3320332581962913235,12949271994258693723,4878557536313271221,280391]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w185,w7,w5,w3,w17,w78],[w166,w7,w5,w3,w17,w78],[w79,w7,w5,w3,w17,w78],[w170,w7,w5,w3,w17,w78],[w58,w7,w5,w3,w17,w78],[w7,w5,w3,w17,w68,w78],[w7,w3,w17,w68,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 134) (nx := s25_x_6) (decHints s25_P 410 [6363841570233922024,9716648622376764088,15124363293628859524,1718706760741848205,12877395190231577002,15398567660311721394,12471667065443562424,4925606780354114020,15844811633827712584,2187427878199696973,4288413001393593147,1045882227934114024,5208492634048358459,3104582423343024200,3124138176418004385,3522963024471308123,4976211805808644324,3347434445156519694,2187375514178679777,3405617524075558327,16380473619013350420,13822027947721159089,3600389484406604026,12766330911266324031,1093870094567680786,2459237959748374064,1880872540440683435,9962316376335587866,12746051275196075841,17524367472236367419,17578990866318549808,1973122034008000559,17449812143272612277,15202096445026873522,13527758787618221615,18387930635664477371,13650959398048186115,18138282412757421068,12988306154747142096,13533863113050272251,6052590560825438435,3083276]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w29,w7,w3,w17,w78],[w64,w7,w5,w3,w17,w78],[w92,w7,w5,w3,w17,w78],[w7,w5,w13,w3,w17,w78],[w22,w7,w5,w3,w17,w78],[w7,w5,w70,w3,w17,w78],[w7,w5,w70,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 134) (nx := s25_x_6) (decHints s25_P 410 [11646767836618226147,15258282660421771681,2460359308033061116,3679221697947935583,4282647908279357743,3697327142756153614,16362169095599823390,5731682920421339380,2956682572323966868,17453480608504752306,17357545800079659664,1880844621209346624,3980677528945813274,3348513668274278158,3124138437077005407,16643100625305814456,13092723543844960591,17552131616203453106,9165616269279780693,17580101255834958128,18005658251567364143,6430954791524576371,1726769368117082398,6575154240318337509,6576865327472621870,18269843616569197236,7800106042091590539,6569444724727773367,13092723560176333285,3425984903948449202,5731680417063358713,10257299285191866548,13270738882167269558,12876832457335778115,17520606631290974899,2442517736390938407,8198615091494648591,10807037165957566254,16556915993825294943,9029564796418499569,12877395202993442606,3124138170842985141,13971826245682273371,6219454531724354289,17669857122172493655,124339]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w85,w7,w5,w3,w17],[w7,w5,w3,w100,w17,w78],[w104,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 134) (nx := s25_x_6) (decHints s25_P 159 [5920891151909869031,3396247636305193758,12834793016010134011,4287624440526416579,8338647502735025908,3959929825643356702,4542783469554955375,3348748423518760742,861584280729465951,8227898936526464661,7729219553153134414,12908458973597315880,8606215407313601520,4317873094022803230,2442986792055159709,12925101268101935787,16498774006978780792,12467761895]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := ((s25_d_7_0 ++ s25_d_7_1) ++ (s25_d_7_2 ++ s25_d_7_3))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append s25_l_7_0 s25_l_7_1) (LevelN_append s25_l_7_2 s25_l_7_3))
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 23 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 23) (nx := s25_x_7) (decHints s25_P 44 [15905777467122108611,3734419970757348588,9069465933249203708,5833777202766633173,397175]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 1076635189099166208
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[9,11,12,13,14,15,20,21,22,23,25,26,27],[0,1,2,3,4,5,6,7,8,10,16,17,18,19,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s26_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,65536,131072,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [143328]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 67254789824507872
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,18,19,21,22,23],[0,1,2,3,4,12,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608]
def s27_QM : List Nat := [1,2,4,8,16,4096,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [122848]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 67553582109425568
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23],[0,1,2,3,4,6,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608]
def s28_QM : List Nat := [1,2,4,8,16,64,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [151520]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1076072969290054314
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,4,6,8,10,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s29_QM : List Nat := [1,4,16,64,256,1024,65536,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1760]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 17213583384201326306
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s30_QM : List Nat := [1,4,8,16,256,4096]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 16918593107414149834
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s31_QM : List Nat := [1,4,16,32,256,1024,4096]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 16918021318417900224
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[3,1,2,4],false) := mkSlice (w := 1) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,4,3,1],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s32_B s18_B s18_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[3,1,2,4],false),(1085102592571150095,4,[0,4,3,1],false),(18374966859414961920,4,[0,2,1,4],false),(281470681808895,4,[2,0,3,1],false),(18446462603027742720,4,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[6,7,9,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,11,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,128,512,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s32_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 5 5 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,5,2,6,3,4]]
def s32_d_4 : List (List Nat) := [[w10,w7,w5,w17,w78],[w64,w7,w5,w3,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 2 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 2) (nx := s32_x_4) (decHints s32_P 10 [1195413475808]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 1079191527864536826
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s33_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 1076376735147101936
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [16,32,64,128,512,1024,2048]
def s34_QM : List Nat := [1,2,4,8,256,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w7,w5,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2784]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def stop_T : Nat := 6191962330880854720
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[4,2,0,5,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,2,3,5,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,9,[1,2,0,5,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,4,0,5,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085086035472220160,7,[1,5,0,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689292520605548544,7,[2,3,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (217020518514230019,7,[4,0,3,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,4,2,0,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,4,2,5,3],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465148160,6,[1,2,0,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,2,0,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121205930,6,[1,2,5,3],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16557098929935,6,[1,0,5,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (217017207094444032,5,[0,3,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,4,0,5,3],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294967295,6,[3,2,1,0,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (225176545447116,5,[2,5,0,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := mkSlice (w := 36) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757170082422194176,5,[2,5,0,3],false) := mkSlice (w := 18) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1080880403494997760,5,[1,4,0,5],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,3,0,5],false) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1085102592318504960,5,[1,4,0,3],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (56294136361779,5,[0,5,2,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,2,5,3],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11574427654092267680,5,[1,4,5,3],false) := mkSlice (w := 5) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,0,5,3],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (9838113388281462784,4,[2,3,5],false) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14699749187159851008,4,[2,0,5],false) := mkSlice (w := 26) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (11574251045037015040,4,[1,3,5],false) := mkSlice (w := 21) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (216176080698999552,4,[4,0,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3311419785987,4,[0,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (13245679143948,4,[5,0,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (868068828377776128,4,[5,0,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,0,5],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (217020518463700992,4,[4,0,3],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3472328295419215872,4,[4,0,3],false) := mkSlice (w := 36) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17361376563513262080,4,[1,0,3],false) := mkSlice (w := 52) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (224300372118528,4,[2,0,5],false) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1085086035219578880,4,[1,0,3],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3674937296789962752,4,[2,0,5],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (16492674420480,4,[1,0,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (37529424241186,4,[5,2,3],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (2314885530818453536,4,[4,5,3],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (150117696964744,4,[2,3,5],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1095216660735,4,[1,5,0,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (858993459,4,[3,4,0,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (2863311530,4,[3,1,2,4],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (264913582878960,4,[1,0,5,3],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (71776119077928960,4,[1,5,0,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (4278255360,4,[0,2,1,4],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (65535,4,[1,0,3,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (4294901760,4,[2,3,0,1],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (855651072,3,[4,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (16557098926080,3,[1,0,3],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (264913582817280,3,[1,0,3],false) := mkSlice (w := 36) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (43690,3,[1,3,2],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (176609055252640,3,[1,5,3],false) := mkSlice (w := 5) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (65280,3,[1,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[4,2,0,5,3],false),(18446462603027742720,9,[1,2,3,5,0],false),(281470681808895,9,[1,2,0,5,3],false),(1085102592571150095,8,[1,4,0,5,3],false),(1085086035472220160,7,[1,5,0,3],false),(3689292520605548544,7,[2,3,0,5],false),(217020518514230019,7,[4,0,3,5],false),(18374966859414961920,7,[1,4,2,0,5],false),(12297829382473034410,7,[1,4,2,5,3],false),(280375465148160,6,[1,2,0,5],false),(3674993371882992384,6,[4,2,0,5],false),(187647121205930,6,[1,2,5,3],false),(16557098929935,6,[1,0,5,3],false),(217017207094444032,5,[0,3,5],false),(17361641481138401520,6,[1,4,0,5,3],false),(4294967295,6,[3,2,1,0,4],false),(225176545447116,5,[2,5,0,3],false),(17361641477096079360,5,[1,4,0,3],false),(14757170082422194176,5,[2,5,0,3],false),(1080880403494997760,5,[1,4,0,5],false),(17361376567555522560,5,[1,3,0,5],false),(1085102592318504960,5,[1,4,0,3],false),(56294136361779,5,[0,5,2,3],false),(2459565876494606882,5,[4,2,5,3],false),(11574427654092267680,5,[1,4,5,3],false),(12297641735351828480,5,[1,2,3,5],false),(3472328296227680304,5,[4,0,5,3],false),(9838113388281462784,4,[2,3,5],false),(14699749187159851008,4,[2,0,5],false),(11574251045037015040,4,[1,3,5],false),(216176080698999552,4,[4,0,5],false),(3311419785987,4,[0,3,5],false),(13245679143948,4,[5,0,3],false),(868068828377776128,4,[5,0,3],false),(3472275313511104512,4,[3,0,5],false),(217020518463700992,4,[4,0,3],false),(3472328295419215872,4,[4,0,3],false),(17361376563513262080,4,[1,0,3],false),(224300372118528,4,[2,0,5],false),(1085086035219578880,4,[1,0,3],false),(3674937296789962752,4,[2,0,5],false),(16492674420480,4,[1,0,5],false),(37529424241186,4,[5,2,3],false),(2314885530818453536,4,[4,5,3],false),(150117696964744,4,[2,3,5],false),(1095216660735,4,[1,5,0,2],false),(858993459,4,[3,4,0,2],false),(2863311530,4,[3,1,2,4],false),(264913582878960,4,[1,0,5,3],false),(71776119077928960,4,[1,5,0,2],false),(4278255360,4,[0,2,1,4],false),(65535,4,[1,0,3,2],false),(4294901760,4,[2,3,0,1],false),(855651072,3,[4,0,2],false),(16557098926080,3,[1,0,3],false),(264913582817280,3,[1,0,3],false),(43690,3,[1,3,2],false),(176609055252640,3,[1,5,3],false),(65280,3,[1,0,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(3,[(1,0,2),(0,2,4)]),(0,[(0,2,4)]),(1,[(1,0,4),(0,2,4)]),(8,[(3,3,4)]),(1,[(0,2,4)]),(2,[(0,2,4)]),(3,[(0,2,4)]),(4,[(0,2,3)]),(45,[(1,0,2)]),(0,[(0,3,4),(3,5,2)]),(30,[(2,1,2)]),(0,[(0,2,4),(1,5,3)]),(1,[(0,2,4),(1,5,3)]),(2,[(0,2,4),(1,5,3)]),(3,[(0,2,4),(1,5,3)]),(4,[(0,2,3),(1,4,1)]),(7,[(1,3,4)]),(9,[(1,2,3)]),(8,[(1,3,4)]),(11,[(1,2,3)]),(21,[(0,2,3),(1,0,2)]),(49,[(1,0,2)]),(10,[(1,2,3)]),(24,[(1,2,3)]),(10,[(1,2,3),(1,1,3)]),(11,[(1,2,3),(1,1,2)]),(2,[(3,3,4),(0,5,2)]),(2,[(0,2,4),(2,5,3)]),(10,[(2,2,3)]),(24,[(2,2,3)]),(1,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(0,2,4)]),(10,[(1,1,3)]),(11,[(1,1,2)]),(0,[(2,1,3),(0,2,4)]),(4,[(0,2,3),(1,0,2)]),(11,[(2,1,2)]),(24,[(0,2,3)]),(3,[(1,0,2),(0,3,4),(0,2,4)]),(0,[(1,1,3)]),(1,[(1,1,3)]),(2,[(1,1,3)]),(2,[(3,1,3),(1,5,1)]),(1,[(2,1,3),(1,0,4)]),(4,[(1,0,2)]),(6,[(0,2,3),(3,4,1)]),(1,[(0,2,3)]),(2,[(0,3,4)]),(3,[(1,0,2),(0,3,4)]),(1,[(1,0,4)]),(17,[(2,2,3)]),(28,[(1,0,1)]),(27,[(2,1,2)]),(27,[(2,1,2),(1,0,2)]),(27,[(1,0,2)]),(0,[(0,2,3),(1,1,3)]),(0,[(0,2,3)]),(6,[(0,1,3),(0,1,2)]),(1,[(0,3,4),(1,5,0)]),(2,[(0,2,3),(1,5,0)]),(3,[(0,2,3)]),(17,[(1,2,3)]),(19,[(0,2,3)]),(3,[(0,2,3),(1,5,4)]),(4,[(0,1,2),(1,4,3)]),(3,[(0,2,3),(3,5,4)]),(4,[(0,1,2),(3,4,3)]),(6,[(0,1,3),(3,4,2)]),(21,[(3,2,3)]),(8,[(3,3,4),(1,3,4)]),(20,[(0,2,3),(1,4,1)]),(11,[(3,2,3)]),(45,[(1,1,3)]),(49,[(1,1,3)]),(49,[(0,1,2)]),(17,[(3,2,3)]),(1,[(0,3,4),(1,1,3)]),(2,[(0,2,3),(1,1,3)]),(1,[(0,3,4)]),(2,[(0,2,3)]),(3,[(0,2,3),(0,3,4)]),(0,[(0,2,3),(0,3,4)]),(1,[(0,3,4),(0,2,3)]),(2,[(0,2,3),(0,3,4)]),(1,[(1,1,4),(2,5,0)]),(28,[(1,0,2)]),(0,[(0,2,3),(1,5,1)]),(5,[(1,0,3)]),(1,[(3,2,3),(1,1,3)]),(2,[(2,3,4),(1,1,3)]),(0,[(1,1,2),(0,5,4)]),(1,[(0,2,3),(3,5,4)]),(4,[(0,1,3),(3,4,2)]),(1,[(1,1,4),(0,2,3)]),(0,[(0,3,4)]),(1,[(3,2,3)]),(3,[(1,0,2),(3,2,4)]),(0,[(3,1,2),(3,5,4)]),(1,[(3,1,4),(3,5,2)]),(2,[(3,1,2),(3,5,4)]),(3,[(3,2,4)]),(3,[(0,2,4),(3,5,4)]),(4,[(3,2,3)]),(6,[(3,1,2)]),(2,[(3,1,2),(1,5,0)]),(0,[(0,2,4),(3,5,3)]),(1,[(0,2,4),(3,5,3)]),(2,[(0,2,4),(3,5,3)]),(3,[(0,2,4),(3,5,3)]),(4,[(0,2,3),(3,4,1)]),(17,[(0,2,3)]),(3,[(1,0,2),(0,2,3)]),(2,[(3,1,2),(0,5,4)]),(4,[(2,2,3),(3,2,3)]),(6,[(0,1,2)]),(12,[(0,1,3)]),(13,[(0,0,1)]),(3,[(0,2,3),(1,5,0)]),(4,[(0,1,2),(1,4,0)]),(6,[(0,1,3)]),(6,[(0,1,3),(3,1,2)]),(28,[(3,0,1)]),(32,[(3,1,2)]),(20,[(0,2,3),(1,4,0)]),(2,[(2,2,3),(3,5,2)]),(4,[(0,1,2)]),(37,[(1,1,2)]),(7,[(1,2,4),(3,5,3)]),(9,[(1,1,3),(3,4,2)]),(10,[(1,1,3),(3,4,2)]),(0,[(0,2,3),(3,5,4)]),(1,[(0,3,4),(3,5,2)]),(2,[(0,2,3),(3,5,4)]),(31,[(3,0,1)]),(5,[(1,0,3),(0,2,3)]),(3,[(3,2,3)]),(3,[(0,2,3),(3,5,3)]),(4,[(2,1,2)]),(4,[(0,1,2),(3,4,1)]),(6,[(3,1,3)]),(6,[(0,1,3),(3,4,3)]),(12,[(3,1,2)]),(13,[(3,0,2)]),(3,[(0,2,3),(3,2,4)]),(11,[(0,1,3)]),(42,[(0,1,2)]),(28,[(3,0,1),(1,0,2)]),(3,[(3,2,4),(3,5,3)]),(2,[(3,1,2)]),(2,[(3,1,2),(0,5,3)]),(2,[(3,1,2),(1,5,3)]),(8,[(3,0,4),(2,2,3)]),(1,[(3,2,4),(1,5,0)]),(11,[(2,1,2),(3,4,3)]),(12,[(0,1,2)]),(13,[(0,0,2)]),(1,[(3,2,4)]),(2,[(2,2,4)]),(4,[(2,2,3)]),(29,[(2,1,2)]),(15,[(3,1,3)]),(37,[(1,0,1)]),(13,[(0,0,2),(1,0,2)]),(33,[(0,0,1)]),(21,[(1,2,3)]),(10,[(3,1,2),(1,4,3)]),(35,[(1,1,2)]),(35,[(3,1,2)]),(36,[(3,1,2)]),(37,[(3,1,2)]),(35,[(2,0,1)]),(45,[(0,1,2)]),(6,[(0,0,2),(1,1,3),(0,1,3)]),(31,[(0,0,2)]),(35,[(0,0,2)]),(2,[(2,2,3),(2,5,1)]),(2,[(3,1,2),(3,5,3)]),(1,[(0,2,4),(1,5,0)]),(2,[(0,2,4),(1,5,0)]),(1,[(0,3,4),(0,5,2)]),(2,[(0,3,4),(0,5,2)]),(2,[(0,2,4),(0,5,3)]),(1,[(0,2,4),(0,3,4)]),(2,[(0,2,4),(0,2,3)]),(0,[(0,2,4),(0,2,3)]),(1,[(0,2,4),(0,2,3)]),(2,[(0,2,4),(0,3,4)]),(17,[(2,2,3),(1,4,0)]),(2,[(3,1,2),(0,2,3)]),(2,[(2,2,4),(3,1,2)]),(3,[(0,3,4),(1,5,0)]),(4,[(0,1,3),(1,4,0)]),(6,[(0,2,3)]),(17,[(1,0,3),(1,2,3)]),(17,[(2,2,3),(1,0,3)]),(1,[(3,2,4),(3,1,4),(0,2,3)]),(29,[(2,1,2),(1,0,2)]),(37,[(3,1,2),(1,0,1)]),(42,[(1,0,2)]),(36,[(1,1,2)]),(43,[(3,1,2)]),(12,[(0,1,2),(3,4,3)]),(42,[(3,0,2)]),(36,[(3,1,2),(2,0,1)]),(2,[(3,1,2),(1,1,3),(0,2,3)]),(0,[(3,2,3)]),(1,[(2,3,4)]),(1,[(2,3,4),(1,5,0)]),(2,[(3,1,2),(1,1,3)]),(3,[(0,3,4),(1,5,2)]),(2,[(0,3,4),(3,5,2)]),(28,[(2,1,2)]),(1,[(0,2,3),(1,5,0)]),(2,[(0,3,4),(1,5,0)]),(2,[(3,1,2),(0,3,4)]),(21,[(0,2,3),(1,4,0)]),(29,[(1,0,1)]),(17,[(0,2,3),(1,4,0)]),(0,[(0,2,4),(1,1,3)]),(4,[(0,2,3),(1,4,0)]),(8,[(1,0,4),(1,3,4)]),(24,[(1,0,3),(1,2,3)]),(44,[(1,0,2),(1,1,2)]),(11,[(1,0,3),(1,2,3)]),(11,[(3,2,3),(1,0,3)]),(28,[(1,1,2)]),(27,[(1,1,2)]),(44,[(1,1,2)]),(8,[(2,2,3),(1,0,4)]),(44,[(2,1,2)]),(0,[(0,3,4),(0,5,2)]),(28,[(2,1,2),(1,0,2)]),(21,[(0,2,3)]),(37,[(0,1,2)]),(6,[(0,1,2),(3,4,3)]),(18,[(0,2,3),(3,4,1)]),(0,[(0,2,4),(2,5,3)]),(11,[(1,0,3),(1,1,2)]),(9,[(1,0,2),(1,1,3)]),(44,[(1,0,2)]),(35,[(0,1,2)]),(0,[(0,2,4),(0,2,3),(1,1,3)]),(32,[(0,1,2)]),(11,[(2,1,2),(1,0,3)]),(6,[(3,1,3),(0,1,2)]),(28,[(2,0,2)]),(9,[(1,1,3)]),(6,[(0,2,3),(0,4,1)]),(6,[(0,1,3),(0,4,2)]),(6,[(0,1,2),(0,4,3)]),(7,[(1,2,4),(2,5,3)]),(9,[(1,1,3),(2,4,2)]),(25,[(3,2,3)]),(25,[(3,2,3),(1,0,2)]),(38,[(1,0,2)]),(49,[(3,1,3)]),(32,[(3,0,2)]),(0,[(1,1,3),(0,5,4)]),(1,[(1,1,3),(0,5,2)]),(2,[(1,1,3),(0,5,4)]),(3,[(0,3,4)]),(4,[(0,1,3)]),(2,[(0,2,4),(1,5,1)]),(0,[(0,2,4),(0,5,3)]),(3,[(0,2,4),(0,5,3)]),(17,[(0,1,3),(2,2,3)]),(24,[(2,2,3),(1,4,0)]),(19,[(3,2,3),(0,2,3)]),(3,[(0,2,4),(0,2,3)]),(3,[(0,2,4),(0,3,4)]),(2,[(0,2,4),(2,5,1)]),(19,[(2,2,3)]),(43,[(0,0,2)]),(49,[(3,0,2)]),(2,[(2,1,3)]),(10,[(1,2,3),(2,2,3)]),(2,[(1,3,4),(0,5,2)]),(1,[(0,2,4),(1,0,3)]),(2,[(0,2,4),(1,0,3)]),(2,[(2,1,3),(0,2,4)]),(3,[(0,2,4),(0,1,4),(0,2,3)]),(1,[(2,2,3),(3,5,4)]),(2,[(3,3,4),(3,5,2)]),(7,[(2,3,4),(1,2,4)]),(0,[(2,2,3),(3,5,4)]),(27,[(1,0,2),(2,3,1)]),(45,[(0,0,3),(1,4,1)]),(15,[(2,1,2)]),(10,[(3,2,3)]),(43,[(2,1,2)]),(43,[(2,1,2),(0,0,2)]),(28,[(3,1,2)]),(2,[(3,1,3),(0,2,4)]),(0,[(0,2,4),(0,3,4)]),(4,[(0,2,3),(0,1,3)]),(19,[(3,2,3)]),(4,[(0,2,3),(0,4,1)]),(29,[(3,1,2)]),(1,[(3,3,4),(0,2,4)]),(1,[(0,3,4),(1,5,1)]),(2,[(0,2,3),(1,5,1)]),(2,[(2,1,3),(0,2,3)]),(1,[(2,2,3),(0,3,4)]),(2,[(3,3,4),(0,2,3)]),(4,[(0,2,3),(0,1,2)]),(57,[(1,0,1)]),(3,[(3,2,3),(0,2,4)]),(4,[(2,1,2),(0,2,3)]),(12,[(3,1,2),(0,1,3)]),(42,[(3,0,1)]),(28,[(1,0,2),(2,3,1)]),(12,[(0,1,3),(0,1,2)]),(42,[(1,0,1)]),(41,[(0,1,2)]),(0,[(0,2,4),(3,2,3)]),(2,[(0,2,4),(1,1,3),(0,2,3)]),(19,[(0,2,3),(1,2,3)]),(3,[(3,2,3),(0,2,4),(0,2,3)]),(3,[(0,2,4),(0,3,4),(0,2,3)]),(44,[(2,0,2)]),(7,[(1,2,4),(1,5,3)]),(10,[(1,1,3),(1,4,2)]),(28,[(1,0,2),(1,3,1)]),(28,[(0,1,2)]),(1,[(0,2,4),(0,3,4),(1,1,3)]),(44,[(2,0,2),(1,3,1)]),(19,[(1,2,3)]),(37,[(2,1,2)]),(3,[(3,2,4),(0,5,3)]),(6,[(0,1,2),(0,2,3)]),(40,[(1,0,2)]),(2,[(2,1,3),(0,2,4),(0,2,3)]),(2,[(3,1,3),(0,2,4),(0,2,3)]),(1,[(3,3,4)]),(2,[(2,2,3)]),(0,[(2,2,3),(0,2,4)]),(0,[(2,2,3)]),(1,[(3,3,4),(1,1,3)]),(2,[(2,2,3),(1,1,3)]),(2,[(2,2,3),(2,1,3)]),(1,[(3,3,4),(0,2,3)]),(2,[(2,2,3),(0,3,4)]),(2,[(2,2,3),(3,3,4)]),(1,[(2,3,4),(0,2,4)]),(1,[(1,0,3)]),(2,[(1,0,3)]),(29,[(1,1,2)]),(1,[(1,1,3),(1,0,3)]),(2,[(1,1,3),(1,0,3)]),(2,[(0,2,4),(1,0,3),(1,1,3)]),(1,[(0,2,4),(1,0,3),(1,1,3)]),(2,[(3,1,3)]),(1,[(3,2,3),(0,2,4)]),(2,[(3,1,4)]),(2,[(3,1,4),(0,2,4)]),(7,[(1,2,4),(0,5,3)]),(1,[(1,1,3),(2,5,0)]),(2,[(1,1,3),(2,5,0)]),(1,[(0,2,3),(1,1,3)]),(2,[(0,3,4),(1,1,3)]),(0,[(0,3,4),(1,1,3),(0,2,4)]),(4,[(2,1,3),(0,2,3)]),(1,[(0,2,4),(1,1,3),(3,2,3)]),(1,[(0,2,4),(0,2,3),(1,1,3)]),(2,[(3,3,4),(1,1,3)]),(45,[(1,1,3),(0,4,0)]),(31,[(0,0,1)]),(6,[(0,1,3),(0,2,3)]),(6,[(0,1,3),(0,2,3),(0,1,2)]),(2,[(2,1,3),(0,3,4)]),(2,[(2,1,3),(3,3,4)]),(1,[(0,2,3),(1,5,1)]),(2,[(0,3,4),(1,5,1)]),(27,[(0,1,2)]),(41,[(2,1,2)]),(1,[(2,2,3)]),(2,[(3,3,4)]),(0,[(3,3,4)]),(2,[(3,3,4),(0,2,4)]),(1,[(2,1,3),(1,2,4)]),(1,[(1,2,4),(0,5,3)]),(1,[(1,2,4)]),(2,[(2,2,4),(1,5,1)]),(2,[(2,2,4),(1,5,3)]),(2,[(2,2,4),(1,1,3)]),(1,[(3,2,4),(1,1,3)]),(1,[(3,2,4),(0,2,3),(1,1,3)]),(2,[(2,1,3),(2,2,4)]),(4,[(2,2,3),(0,1,3)]),(2,[(2,2,4),(3,1,3)]),(0,[(0,3,4),(1,5,1)]),(2,[(0,3,4),(3,5,1)]),(1,[(3,2,4),(0,2,3)]),(0,[(3,2,4)]),(0,[(3,2,4),(3,5,3)]),(1,[(2,2,4),(3,5,3)]),(21,[(3,2,3),(1,2,3)]),(1,[(2,2,4)]),(0,[(3,2,4),(0,2,3)]),(1,[(2,2,4),(0,3,4)]),(0,[(3,2,4),(3,3,4)]),(1,[(2,2,4),(2,2,3)]),(0,[(3,3,4),(0,2,3)]),(1,[(2,2,3),(2,2,4),(0,3,4)]),(0,[(2,2,3),(1,1,3)]),(2,[(2,2,3),(1,1,3),(0,2,3)]),(19,[(0,2,3),(1,4,0)]),(29,[(1,0,2)]),(3,[(3,2,3),(3,5,4)]),(4,[(2,1,2),(3,4,3)]),(12,[(3,1,2),(3,4,3)]),(42,[(3,0,1),(3,3,2)]),(34,[(0,1,2)]),(0,[(0,0,4),(1,1,3),(0,2,3)]),(0,[(0,2,3),(1,5,4)]),(1,[(0,3,4),(1,5,2)]),(2,[(0,2,3),(1,5,4)]),(43,[(1,1,2)]),(2,[(0,2,3),(3,5,1)]),(25,[(2,2,3),(1,2,3)]),(42,[(3,0,1),(1,0,2)]),(30,[(3,1,2)]),(44,[(2,1,2),(2,0,2)]),(0,[(1,2,3),(0,2,3)]),(1,[(1,3,4),(0,3,4)]),(2,[(0,2,3),(1,0,3)]),(2,[(1,1,4)]),(2,[(0,2,3),(1,1,4)]),(2,[(3,1,4),(0,2,3)]),(27,[(2,0,2)]),(1,[(1,1,3),(1,2,3)]),(2,[(1,1,3),(1,3,4)]),(2,[(3,3,4),(1,1,3),(0,2,3)]),(43,[(2,0,1)]),(4,[(2,0,3),(2,1,2),(3,1,2)]),(2,[(1,1,3),(3,5,2)]),(2,[(3,1,3),(0,2,3)]),(2,[(1,3,4)]),(2,[(0,2,3),(1,3,4)]),(0,[(1,2,3)]),(1,[(1,3,4)]),(0,[(1,2,3),(0,5,4)]),(1,[(1,3,4),(0,5,2)]),(2,[(2,2,3),(1,5,1)]),(2,[(2,2,3),(3,5,4)]),(1,[(3,3,4),(3,5,2)]),(49,[(3,1,2)]),(10,[(2,2,3),(1,1,3)]),(2,[(2,2,3),(3,1,3)]),(0,[(2,2,3),(0,3,4)]),(37,[(1,0,2)]),(0,[(3,2,3),(1,5,1)]),(1,[(2,3,4),(1,5,1)]),(1,[(2,3,4),(3,5,2)]),(0,[(3,2,3),(3,5,4)]),(2,[(2,1,3),(1,0,3)]),(2,[(0,3,4),(1,0,3)]),(2,[(1,1,4),(0,5,2)]),(2,[(1,1,4),(1,1,3)]),(2,[(1,1,4),(2,5,3)]),(2,[(3,1,4),(3,5,2)]),(2,[(0,3,4),(2,5,1)]),(31,[(1,1,2),(0,3,0)]),(32,[(1,0,2),(0,3,1)]),(41,[(1,0,1)]),(2,[(3,1,4),(1,5,3)]),(22,[(3,2,3),(1,4,1)]),(4,[(1,0,3),(0,4,1)]),(5,[(1,0,3),(0,4,1)]),(6,[(0,2,3),(0,4,0)]),(2,[(3,3,4),(2,5,1)]),(2,[(3,1,4),(1,1,3)]),(2,[(3,1,4),(0,3,4)]),(2,[(1,1,3),(0,5,2)]),(12,[(3,0,2),(0,2,3)]),(1,[(3,2,3),(3,5,4)]),(1,[(3,2,3),(1,5,0)]),(0,[(0,3,4),(1,1,3)]),(4,[(2,1,3)]),(10,[(1,1,3),(0,4,2)]),(9,[(1,1,3),(0,4,2)]),(0,[(3,3,4),(2,5,1)]),(2,[(1,1,3),(3,5,4)]),(1,[(2,2,3),(2,5,1)]),(2,[(2,1,3),(1,3,4)]),(2,[(3,1,3),(3,5,2)]),(2,[(3,1,3),(1,5,0)]),(2,[(3,1,3),(3,5,4)]),(0,[(0,3,4),(1,5,2)]),(4,[(0,1,3),(1,4,2)]),(2,[(3,3,4),(0,3,4)]),(2,[(1,3,4),(2,5,1)]),(0,[(3,3,4),(3,5,2)]),(2,[(3,3,4),(1,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,9,11,14,25,27,28,29,33,37,42,49,53,56,60],[1,2,3,4,8,10,12,13,19,21,24,26,43,47,48,52])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,512,2048,16384,33554432,134217728,268435456,536870912,8589934592,137438953472,4398046511104,562949953421312,9007199254740992,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [2,4,8,16,256,1024,4096,8192,524288,2097152,16777216,67108864,8796093022208,140737488355328,281474976710656,4503599627370496]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 553 553 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[17,15,19,24,47,14,50,29,30,10,35,32,27,8,43,7],[37,53,9,28,11,45,16,6,20,3,56,46,91,4,21,41],[144,54,36,26,52,23,82,51,113,33,0,169,13,1,12,49],[88,18,127,57,34,25,2,58,38,62,120,124,218,133,95,44],[92,111,298,55,121,125,109,77,31,301,219,5,116,134,39,48],[346,112,129,123,87,378,313,78,281,130,104,119,65,84,126,296],[291,173,251,167,131,90,79,348,42,114,305,68,185,164,285,282],[414,69,331,67,309,292,179,300,226,83,66,189,186,70,274,328],[60,260,306,241,277,117,223,151,557,287,168,405,93,98,368,382],[233,122,89,554,555,560,584,180,105,556,280,559,647,325,59,115],[553,561,562,569,370,466,671,416,194,61,558,565,568,572,585,587],[275,603,627,303,139,243,521,220,567,577,583,588,590,182,595,747],[342,75,316,310,563,566,571,574,575,576,578,580,586,589,488,600],[607,634,737,805,176,150,145,337,153,564,570,579,481,594,596,599],[601,631,633,645,648,650,653,665,673,674,696,703,707,733,753,764],[771,783,786,787,795,159,582,229,593,602,604,605,225,297,615,626],[635,646,649,339,652,655,657,666,668,672,675]]
def stop_d_2 : List (List Nat) := [[w192,w193,w194],[w195,w193,w194],[w196,w197,w198],[w199,w7,w194],[w200,w201,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [2157367020062015967,213]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 5 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w203,w3,w204,w205],[w192,w203,w3,w204],[w206,w59,w207,w194],[w196,w197,w59,w183],[w208,w59,w205,w194],[w192,w59,w209,w194],[w210,w198,w78,w194],[w197,w59,w205,w194],[w196,w197,w59,w211],[w59,w203,w212,w194],[w59,w212,w213,w194],[w197,w193,w99,w213],[w200,w59,w203,w214],[w215,w216,w59,w203],[w216,w59,w203,w217],[w203,w193,w99,w194],[w196,w203,w5,w193],[w203,w5,w218,w193],[w192,w197,w59,w194],[w203,w5,w219,w193],[w220,w203,w5,w193],[w197,w203,w193,w99],[w197,w193,w99,w194],[w196,w197,w5,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 23 [12925296833337179196,16093316292056921592,16104117860902498433,1011091056321753217,3575511135]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w221,w198,w78,w194],[w197,w198,w100,w194],[w222,w197,w59,w194],[w196,w223,w197,w59],[w195,w197,w59,w194],[w59,w203,w224,w194],[w59,w203,w225,w214],[w226,w59,w214,w213],[w227,w7,w205,w194],[w228,w203,w17,w212],[w228,w203,w229,w214],[w228,w210,w197,w99],[w228,w210,w203,w214],[w228,w210,w197,w230],[w228,w210,w203,w231],[w210,w232,w197,w5],[w228,w192,w197,w17],[w197,w203,w7,w233],[w222,w227,w7,w194],[w196,w223,w227,w7],[w228,w197,w234,w99],[w195,w7,w234,w194],[w228,w220,w227,w5],[w228,w197,w227,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 23 [18306910355455081759,7827810716969996181,14974995476151926287,7862720212142780646,61738122767]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_2 : List (List Nat) := [[w203,w235,w17,w214],[w226,w236,w17,w237],[w226,w203,w17,w214],[w238,w214],[w239,w209,w99,w213],[w240,w241,w5,w202],[w200,w209,w236,w202],[w226,w209,w236,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 8 [5899455966637657708,13956557]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ (stop_d_3_1 ++ stop_d_3_2))
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 (LevelN_append stop_l_3_1 stop_l_3_2))
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 56 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w210,w211,w242,w78,w194],[w210,w5,w243,w78,w194],[w197,w5,w17,w243,w78],[w5,w244,w17,w245,w194],[w203,w244,w246,w17,w194],[w203,w244,w17,w99,w194],[w203,w3,w17,w205,w247],[w203,w211,w3,w100,w204],[w203,w3,w229,w99,w247],[w210,w5,w3,w207,w247],[w210,w203,w3,w99,w247],[w210,w203,w230,w3,w247],[w203,w5,w3,w204,w207],[w192,w203,w3,w17,w247],[w203,w3,w204,w99],[w8,w203,w17,w205,w194],[w8,w203,w229,w99,w194],[w8,w210,w5,w207,w194],[w8,w210,w203,w99,w194],[w8,w210,w203,w230,w194],[w203,w3,w17,w248,w99],[w249,w183,w17,w78,w250],[w251,w203,w183,w100,w250],[w183,w252,w229,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 48 [16105150172790585359,10184605231194819776,9293282543840792334,1111410497238699372,9291985714650990280,13907642781614934954,7275218859897190086,15131284874787619295]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w253,w183,w252,w17,w250],[w203,w183,w252,w100,w250],[w254,w203,w183,w100,w250],[w203,w183,w3,w255,w250],[w256,w183,w3,w100,w250],[w203,w183,w3,w207,w250],[w209,w183,w100,w250,w194],[w257,w183,w3,w100,w250],[w7,w258,w3,w100,w250],[w7,w183,w259,w78,w250],[w257,w183,w100,w250,w194],[w260,w258,w17,w78,w250],[w7,w258,w100,w250,w194],[w7,w258,w225,w78,w250],[w7,w258,w17,w261,w250],[w196,w7,w183,w250,w194],[w7,w183,w218,w250,w194],[w208,w203,w183,w100,w194],[w59,w203,w183,w262,w100],[w263,w7,w258,w70,w17],[w263,w7,w258,w17,w261],[w209,w183,w252,w100,w213],[w210,w209,w183,w78,w194],[w203,w209,w183,w100,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 19 [2235418326609546527,6688405232764974541,945705310593621496]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w210,w59,w264,w78,w194],[w206,w59,w203,w100,w194],[w206,w59,w3,w207,w213],[w59,w183,w252,w207,w213],[w254,w59,w183,w207,w213],[w59,w203,w183,w255,w194],[w59,w203,w183,w265,w194],[w197,w59,w183,w100,w194],[w59,w203,w258,w100,w194],[w59,w203,w258,w225,w78],[w59,w203,w258,w17,w261],[w59,w203,w183,w207,w194],[w196,w59,w203,w183,w194],[w59,w203,w183,w218,w194],[w203,w266,w183,w3,w100],[w216,w7,w183,w218,w213],[w59,w257,w183,w259,w78],[w267,w260,w59,w258,w78],[w263,w203,w5,w268,w269],[w263,w203,w3,w268,w99],[w270,w263,w7,w3,w99],[w59,w203,w3,w99,w271],[w272,w263,w203,w3,w99],[w273,w59,w274,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 30 [14870847031292693791,14251376435199538629,6655359216529666293,7061468140788579935,580856054166970172]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w59,w211,w100,w250,w194],[w59,w3,w205,w213,w250],[w59,w5,w207,w250,w194],[w59,w203,w99,w250,w194],[w251,w59,w203,w99,w250],[w203,w183,w3,w275,w250],[w59,w276,w3,w100,w250],[w59,w203,w3,w277,w250],[w59,w211,w252,w100,w250],[w59,w203,w3,w205,w250],[w203,w278,w3,w100,w250],[w59,w203,w3,w279,w250],[w59,w5,w252,w207,w250],[w59,w203,w252,w99,w250],[w254,w59,w203,w99,w250],[w59,w203,w3,w280,w250],[w256,w59,w3,w99,w250],[w192,w59,w203,w3,w250],[w59,w264,w100,w250,w194],[w59,w7,w277,w250,w194],[w216,w257,w5,w100,w250],[w196,w216,w7,w5,w250],[w216,w7,w5,w218,w250],[w59,w2,w281,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 6 [38553893419355755]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w47,w59,w99,w250,w194],[w7,w282,w100,w250,w194],[w7,w282,w225,w78,w250],[w208,w59,w211,w100,w194],[w208,w59,w3,w205,w213],[w208,w59,w5,w207,w194],[w208,w59,w203,w99,w194],[w59,w203,w262,w99],[w273,w59,w262,w99,w213],[w263,w59,w7,w277,w194],[w263,w59,w2,w281,w78],[w47,w263,w59,w99,w194],[w263,w7,w282,w225,w78],[w59,w209,w252,w99,w213],[w59,w203,w209,w99,w194],[w192,w59,w209,w3,w213],[w203,w209,w99,w194],[w59,w3,w252,w205,w213],[w59,w211,w252,w283,w213],[w59,w252,w205,w213],[w284,w59,w211,w3,w213],[w85,w210,w59,w211,w194],[w221,w59,w211,w78,w194],[w223,w210,w59,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 43 [13641355952421077224,7770106618777312758,10199842178138115947,7740680568134659080,17499878108484611692,501799224315201053,3359]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w285,w210,w59,w211,w194],[w59,w203,w3,w205,w194],[w197,w59,w211,w100,w194],[w203,w198,w17,w78,w194],[w59,w203,w205,w194],[w196,w59,w203,w211,w194],[w285,w59,w203,w211,w225],[w59,w203,w211,w218,w194],[w59,w205,w213,w194],[w200,w59,w211,w100,w194],[w216,w59,w211,w100,w194],[w216,w59,w211,w225,w78],[w59,w286,w100,w194],[w59,w286,w225,w78],[w59,w203,w252,w287,w213],[w197,w59,w5,w288,w78],[w289,w210,w197,w59,w78],[w216,w59,w203,w5,w269],[w216,w59,w203,w3,w99],[w197,w59,w99,w213,w194],[w196,w197,w59,w5,w213],[w197,w5,w100,w193,w213],[w197,w198,w17,w78,w213],[w215,w59,w203,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 89 [18148627976430877471,17325167888813416284,15883022666860793712,14251376985400565611,14249875969493919485,18286511485794169333,18287022203099405464,13899997164901766941,14636450761175494909,17564618598655099125,6854034893419799581,2158831401395266035,2192369706928611287,2591]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w200,w59,w5,w207,w194],[w200,w59,w203,w99,w194],[w289,w216,w59,w203,w100],[w216,w59,w5,w207,w194],[w216,w59,w203,w99,w194],[w196,w216,w59,w203,w5],[w216,w59,w203,w5,w218],[w289,w203,w17,w193,w78],[w203,w5,w100,w193,w194],[w285,w203,w5,w17,w193],[w197,w59,w290,w5,w17],[w220,w59,w203,w5,w194],[w197,w59,w5,w207,w194],[w197,w59,w203,w99,w194],[w196,w197,w59,w203,w5],[w197,w59,w203,w5,w218],[w223,w203,w17,w193,w78],[w291,w203,w5,w17,w193],[w197,w203,w5,w100,w193],[w197,w203,w198,w17,w78],[w197,w59,w203,w5,w219],[w197,w5,w100,w193,w194],[w197,w198,w17,w78,w194],[w223,w221,w59,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 85 [17782119707122297964,17910658455937126312,15560343392431314717,16128830559305534511,17901535968519748977,11670446106927542521,13429608042651808223,7844205252850948095,10205705823049113374,7419035759006906911,16123724628533835583,3310288523800080513,17473863138864304083,18271058737069416353,16717238057145630696,860011]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w223,w197,w59,w100,w194],[w197,w59,w17,w99,w194],[w196,w197,w59,w5,w17],[w220,w197,w59,w5,w194],[w197,w59,w99,w194],[w196,w197,w59,w5],[w215,w59,w203,w17,w194],[w215,w59,w203,w194],[w289,w59,w203,w207,w194],[w59,w203,w225,w99,w194],[w196,w59,w203,w5,w225],[w59,w203,w282,w225,w78],[w59,w203,w236,w202,w225],[w59,w5,w225,w237,w194],[w59,w203,w225,w292,w194],[w59,w203,w266,w3,w99],[w59,w203,w99,w293],[w294,w7,w295,w78,w194],[w226,w294,w17,w78,w194],[w216,w296,w7,w17,w78],[w285,w294,w216,w7,w17],[w294,w17,w297,w78,w194],[w298,w294,w17,w78,w194],[w226,w299,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 85 [6688406263795744655,18262624233277927583,16138119289597916701,10190639265445770562,15500825384987752333,718525625905576079,15914714428665203595,14471973018618678207,14827478187346817254,8484640326645051622,17690666766740195420,17782117340308860151,15124977368938802167,2264]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w226,w59,w99,w213,w194],[w200,w59,w7,w214,w213],[w200,w7,w17,w214,w213],[w216,w59,w257,w99,w213],[w216,w59,w257,w300,w78],[w215,w216,w59,w7,w213],[w216,w59,w7,w217,w213],[w301,w216,w7,w218,w213],[w215,w216,w7,w17,w213],[w216,w7,w17,w217,w213],[w59,w257,w17,w214,w213],[w59,w257,w214,w213],[w302,w59,w257,w259,w78],[w59,w7,w225,w214,w213],[w226,w59,w236,w202,w213],[w226,w59,w292,w213,w194],[w7,w282,w225,w78,w303],[w304,w7,w282,w225,w78],[w7,w282,w202,w225,w213],[w305,w211,w17,w78,w194],[w210,w211,w306,w78,w194],[w210,w211,w235,w78,w194],[w227,w7,w211,w100,w194],[w197,w7,w211,w307,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 33 [18003368757346032479,15476270379692957096,18113369270419774920,17987903615200354295,13165006791097327457,0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w197,w7,w17,w205,w194],[w196,w197,w7,w211,w17],[w305,w211,w306,w78,w194],[w228,w211,w17,w207,w194],[w228,w203,w17,w205,w194],[w203,w7,w17,w212,w194],[w7,w17,w212,w213,w194],[w252,w17,w308,w309,w78],[w310,w7,w252,w229,w213],[w7,w252,w229,w287,w213],[w7,w311,w252,w229,w213],[w310,w210,w7,w252,w213],[w210,w7,w252,w287,w213],[w210,w7,w311,w252,w213],[w252,w17,w308,w312,w78],[w226,w313,w314,w17,w213],[w7,w315,w311,w17,w213],[w305,w5,w229,w78,w194],[w210,w5,w316,w78,w194],[w317,w3,w17,w308,w78],[w197,w5,w235,w229,w78],[w197,w7,w229,w99,w194],[w196,w197,w7,w5,w229],[w226,w197,w5,w229,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 29 [7419877609480355595,8013576777368729119,11357375606691928567,2375402089308347679,101142687565512]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w197,w7,w5,w218,w229],[w228,w203,w229,w99,w194],[w215,w203,w7,w229,w194],[w203,w7,w229,w214,w194],[w203,w7,w229,w217,w194],[w197,w209,w5,w288,w78],[w285,w197,w209,w5,w229],[w285,w203,w209,w5,w288],[w285,w197,w318,w5,w229],[w319,w197,w7,w5,w229],[w197,w7,w5,w320,w229],[w305,w5,w316,w78,w194],[w228,w210,w197,w5,w100],[w220,w210,w7,w5,w194],[w210,w197,w7,w99,w194],[w196,w210,w197,w7,w5],[w228,w210,w5,w207,w194],[w228,w210,w203,w99,w194],[w215,w210,w203,w7,w194],[w289,w210,w7,w207,w194],[w210,w203,w7,w214,w194],[w210,w7,w5,w321,w194],[w210,w203,w7,w217,w194],[w210,w197,w7,w230,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 50 [14974995892140427355,17858674743883614198,2375401879006575904,17748523864481513615,5723068365030928136,6875900378217384182,7740717355243062980,1851549699948]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w228,w210,w203,w230,w194],[w210,w203,w7,w231,w194],[w322,w210,w203,w7,w194],[w210,w197,w7,w323,w5],[w289,w210,w203,w7,w323],[w228,w324,w210,w197,w5],[w289,w210,w197,w318,w78],[w228,w210,w325,w197,w5],[w210,w203,w7,w326,w194],[w215,w210,w7,w213,w194],[w210,w7,w214,w213,w194],[w210,w7,w217,w213,w194],[w210,w7,w231,w213,w194],[w322,w210,w7,w213,w194],[w289,w210,w7,w323,w213],[w210,w7,w326,w213,w194],[w227,w7,w99,w213,w194],[w7,w224,w17,w213,w194],[w327,w197,w203,w17,w78],[w227,w7,w5,w207,w194],[w227,w203,w7,w99,w194],[w232,w197,w203,w5,w17],[w228,w197,w328,w5,w17],[w228,w197,w5,w17,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 35 [14325742465652772716,1942953248448327158,373219391287091052,18286534094909054316,8028910123852853032,13820411215301523449,339452]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_12 : List (List Nat) := [[w228,w197,w203,w17,w99],[w192,w197,w7,w17,w194],[w329,w197,w203,w7,w219],[w197,w330,w203,w5,w219],[w331,w197,w203,w7,w219],[w223,w197,w7,w307,w17],[w223,w227,w7,w100,w194],[w222,w197,w7,w17,w194],[w196,w223,w197,w7,w17],[w332,w197,w5,w17,w78],[w228,w197,w5,w100,w234],[w197,w7,w234,w99,w194],[w196,w197,w7,w5,w234],[w333,w197,w5,w17,w78],[w228,w197,w334,w17,w78],[w228,w197,w227,w5,w100],[w220,w227,w7,w5,w194],[w197,w227,w7,w99,w194],[w196,w197,w227,w7,w5],[w228,w197,w335,w5,w17],[w232,w197,w5,w17],[w228,w220,w197,w5,w17],[w228,w197,w17,w99],[w195,w197,w7,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_12 : LevelN true stop_T 4 stop_d_4_12 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 66 [11672695854379163500,12657082802655116559,16275791292030324210,12676754401320206525,12613187222574413299,17749494845134539251,12679354740402812445,5404145689229041524,5332088095191192031,15771432031469556191,13169844173550307018,11670127722615981775,1480902126206223]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_13 : List (List Nat) := [[w336,w305,w17,w78,w194],[w337,w305,w5,w78,w194],[w5,w235,w17,w245,w194],[w203,w235,w17,w338,w194],[w5,w235,w17,w207,w194],[w203,w235,w17,w99,w194],[w228,w192,w203,w17,w194],[w228,w203,w17,w214],[w203,w7,w224,w17,w194],[w226,w203,w236,w202,w17],[w226,w5,w17,w237,w194],[w226,w203,w17,w292,w194],[w226,w5,w17,w207,w194],[w226,w203,w17,w99,w194],[w203,w7,w225,w17,w214],[w339,w257,w17,w214],[w339,w7,w225,w17,w214],[w238,w5,w340,w194],[w238,w99,w194],[w7,w214,w341],[w7,w235,w17,w214,w213],[w267,w342,w7,w258,w78],[w7,w343,w344,w17,w78],[w260,w209,w344,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_13 : LevelN true stop_T 4 stop_d_4_13 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 76 [12640597392065218079,16099484606576709877,9213358075554482400,17680911263827175924,7493637350966828887,9181832934079774572,17931311606117918710,17782116528146448213,13254628933634072621,16630526374938542815,16776725341852710898,12641161033508509377,26306017749]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_14 : List (List Nat) := [[w182,w209,w99,w213,w194],[w345,w209,w99,w213,w194],[w346,w209,w99,w213,w194],[w209,w7,w344,w225,w78],[w241,w209,w344,w17,w78],[w241,w209,w264,w225,w78],[w209,w344,w225,w78],[w347,w241,w209,w225,w78],[w241,w5,w225,w316,w78],[w240,w241,w5,w225,w78],[w200,w7,w236,w202,w348],[w7,w225,w17,w349,w213],[w226,w7,w17,w214,w213],[w226,w7,w236,w202,w348],[w226,w7,w17,w350,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_14 : LevelN true stop_T 4 stop_d_4_14 := levelStep_fast (nl := 56) (nx := stop_x_3) (decHints stop_P 23 [6582888844272652140,7201606672836840223,18113369236009013983,26540588903]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ ((stop_d_4_3 ++ stop_d_4_4) ++ (stop_d_4_5 ++ stop_d_4_6))) ++ (((stop_d_4_7 ++ stop_d_4_8) ++ (stop_d_4_9 ++ stop_d_4_10)) ++ ((stop_d_4_11 ++ stop_d_4_12) ++ (stop_d_4_13 ++ stop_d_4_14))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append (LevelN_append stop_l_4_3 stop_l_4_4) (LevelN_append stop_l_4_5 stop_l_4_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_4_7 stop_l_4_8) (LevelN_append stop_l_4_9 stop_l_4_10)) (LevelN_append (LevelN_append stop_l_4_11 stop_l_4_12) (LevelN_append stop_l_4_13 stop_l_4_14))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 351 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w351,w3,w17,w78,w250],[w352,w2,w3,w17,w78,w250],[w353,w59,w2,w3,w78,w250],[w210,w211,w28,w17,w78,w194],[w210,w211,w3,w242,w78,w213],[w203,w211,w242,w17,w78,w194],[w210,w5,w28,w229,w78,w194],[w203,w5,w242,w229,w78,w194],[w203,w5,w354,w229,w78,w194],[w210,w203,w5,w242,w78,w194],[w7,w3,w244,w17,w355,w213],[w7,w17,w355,w213,w194],[w59,w211,w3,w244,w78,w213],[w59,w5,w3,w243,w78,w213],[w203,w211,w244,w17,w78,w194],[w210,w5,w3,w243,w78,w213],[w203,w5,w17,w243,w78,w194],[w203,w5,w244,w229,w78,w194],[w210,w203,w5,w244,w78,w194],[w253,w203,w5,w244,w17,w194],[w197,w203,w5,w244,w17,w78],[w203,w5,w356,w244,w17,w194],[w203,w5,w244,w100,w17,w194],[w5,w3,w244,w17,w245,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 61 [1140244270142111972,9043790717262976758,1111388517349421560,9291182053502310136,1083972904435059467,6857006684384776445,2245430832323847160,17833497948606924279,7818528639228566541,2063]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w203,w3,w244,w246,w17,w213],[w203,w3,w244,w17,w99,w213],[w7,w244,w246,w17,w213,w194],[w7,w357,w244,w17,w78,w194],[w7,w244,w17,w99,w213,w194],[w7,w3,w358,w99,w213],[w7,w3,w358,w359,w213],[w203,w360,w3,w17,w78,w247],[w7,w360,w3,w204,w78,w213],[w203,w5,w3,w17,w361,w78],[w362,w203,w211,w3,w17,w247],[w203,w211,w3,w100,w17,w247],[w203,w211,w3,w204,w17,w78],[w210,w5,w3,w229,w78,w247],[w203,w5,w3,w100,w229,w247],[w203,w5,w3,w204,w229,w78],[w203,w5,w3,w363,w229,w247],[w203,w5,w3,w364,w229,w78],[w210,w203,w5,w3,w100,w247],[w324,w210,w203,w5,w3,w247],[w328,w203,w5,w3,w17,w247],[w203,w5,w3,w17,w207,w247],[w203,w3,w17,w99,w247],[w203,w5,w3,w100,w204]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 110 [1117164046707390735,15947106602949015289,14703683096483204601,12356606118969830315,16085586265718562155,14582381799994293712,7815556334804248055,8572475588525740351,8034695370270767503,8028934006106421463,1039361370743609590,14324182465403186236,488303556774918582,13870860308704110064,9181808254105645286,8341724305053632205,7544667]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w7,w17,w99,w247,w194],[w7,w3,w204,w99,w213],[w8,w210,w211,w17,w78,w194],[w8,w362,w203,w211,w17,w194],[w8,w203,w211,w100,w17,w194],[w8,w203,w3,w17,w205,w213],[w8,w210,w5,w229,w78,w194],[w8,w203,w5,w100,w229,w194],[w8,w203,w3,w229,w99,w213],[w203,w5,w365,w229,w78,w194],[w8,w203,w5,w363,w229,w194],[w8,w210,w203,w5,w100,w194],[w8,w210,w5,w3,w207,w213],[w8,w210,w203,w3,w99,w213],[w366,w210,w203,w5,w78,w194],[w8,w210,w203,w230,w3,w213],[w8,w324,w210,w203,w5,w194],[w8,w223,w197,w203,w17,w78],[w203,w3,w17,w248,w367,w78],[w203,w5,w3,w100,w17,w248],[w368,w203,w5,w3,w17,w248],[w8,w203,w3,w369,w17,w99],[w370,w7,w371,w17,w78,w194],[w7,w3,w17,w248,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 108 [11343508895457709453,11357234512249253021,15561841963807817021,7799282015343045740,15698042823843462204,17347849134194028553,799386463699168525,2266016439304700015,2245166902261876472,10374598160971426855,10332654816688797387,16858749581060454649,12261049571604873855,1140305664119332635,17572257258392027384,1707402969459636]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w210,w7,w183,w78,w213,w194],[w251,w210,w7,w183,w78,w213],[w263,w7,w183,w17,w78,w194],[w372,w7,w183,w17,w78,w213],[w373,w7,w183,w17,w78,w213],[w59,w203,w183,w3,w100,w250],[w59,w7,w183,w100,w250,w194],[w7,w183,w252,w17,w78,w250],[w256,w183,w3,w17,w78,w213],[w251,w203,w183,w17,w78,w250],[w203,w183,w3,w100,w213,w250],[w203,w183,w252,w17,w78,w250],[w254,w203,w183,w17,w78,w250],[w203,w183,w3,w229,w78,w250],[w210,w203,w183,w3,w78,w250],[w203,w183,w3,w17,w374,w250],[w253,w203,w183,w3,w17,w250],[w256,w203,w183,w3,w17,w78],[w256,w183,w3,w17,w78,w250],[w203,w183,w3,w100,w17,w250],[w203,w183,w3,w100,w250],[w375,w203,w183,w3,w17,w250],[w203,w183,w3,w17,w78,w250],[w376,w183,w17,w78,w250,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 39 [18198959361586340288,12506409432572354520,18342891900050603663,14696440796110143299,13061247821133037183,17358068940222232817,17878802291375452445,860104]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w209,w183,w17,w78,w250,w194],[w209,w183,w3,w100,w213,w250],[w7,w183,w377,w17,w78,w250],[w378,w183,w3,w17,w78,w250],[w257,w183,w3,w17,w78,w250],[w7,w258,w3,w17,w78,w250],[w7,w183,w3,w100,w250,w194],[w7,w183,w100,w213,w250,w194],[w7,w183,w369,w78,w250,w194],[w267,w7,w183,w78,w250,w194],[w257,w183,w17,w78,w250,w194],[w260,w183,w17,w78,w250,w194],[w7,w258,w17,w78,w250,w194],[w301,w7,w17,w78,w250,w194],[w7,w183,w100,w17,w250,w194],[w7,w183,w100,w250,w194],[w375,w7,w183,w17,w250,w194],[w7,w183,w379,w78,w250,w194],[w7,w183,w225,w78,w250,w194],[w380,w7,w183,w78,w250,w194],[w7,w183,w17,w261,w250,w194],[w285,w7,w183,w17,w250,w194],[w7,w183,w17,w78,w250,w194],[w251,w7,w183,w100,w213,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 78 [2160918546022922224,18113340808680398817,15130437586307374903,15127748947568360735,17406177195729470271,13915556734789481517,9353834712830648200,2245590790443629855,15127682269591225805,15128960173876560040,14825799392595740104,2236122706815759349,2375012861]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w251,w7,w183,w369,w78,w250],[w381,w7,w183,w3,w100,w250],[w353,w7,w183,w3,w78,w213],[w353,w7,w183,w3,w78,w250],[w208,w203,w183,w17,w78,w194],[w208,w203,w183,w3,w100,w213],[w208,w7,w183,w100,w213,w194],[w208,w251,w7,w183,w100,w213],[w59,w203,w183,w262,w17,w78],[w59,w7,w183,w262,w100,w213],[w263,w59,w203,w183,w3,w100],[w263,w59,w7,w183,w100,w194],[w382,w7,w183,w262,w17,w213],[w7,w183,w262,w100,w17,w213],[w263,w7,w183,w17,w383,w194],[w384,w263,w382,w7,w3,w17],[w263,w382,w7,w183,w17,w194],[w206,w263,w7,w3,w17,w78],[w263,w7,w183,w252,w17,w78],[w263,w7,w183,w377,w17,w78],[w263,w385,w7,w3,w17,w78],[w384,w263,w7,w3,w100,w17],[w263,w7,w258,w3,w17,w78],[w386,w263,w7,w183,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 21 [17599947151399580063,4103535526742581277,16053311715772986255,3866288]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w263,w387,w7,w17,w78,w194],[w263,w373,w7,w183,w17,w78],[w373,w7,w183,w17,w78,w194],[w263,w7,w258,w17,w78,w194],[w301,w263,w7,w17,w78,w194],[w263,w7,w183,w100,w17,w194],[w375,w263,w7,w183,w17,w194],[w263,w7,w183,w17,w261,w194],[w285,w263,w7,w183,w17,w194],[w209,w183,w252,w17,w78,w213],[w210,w209,w183,w3,w78,w213],[w203,w209,w183,w17,w78,w194],[w203,w209,w183,w3,w100,w213],[w59,w264,w252,w17,w78,w213],[w210,w59,w264,w3,w78,w213],[w59,w203,w264,w17,w78,w194],[w206,w253,w59,w3,w17,w213],[w206,w59,w203,w17,w78,w194],[w206,w59,w203,w3,w100,w213],[w59,w183,w252,w229,w78,w213],[w253,w59,w183,w252,w17,w213],[w59,w203,w183,w252,w100,w213],[w254,w59,w203,w183,w100,w213],[w59,w203,w183,w229,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 60 [2440928274134515376,7070071238675170758,12649068394291998200,15616342955959201012,12672409139706545149,10141949074024888453,9216896735450360826,18428572443148103166,17906540270032531266,66]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w210,w59,w203,w183,w78,w194],[w59,w203,w183,w17,w374,w194],[w59,w203,w183,w3,w255,w213],[w253,w59,w203,w183,w17,w194],[w59,w203,w183,w3,w100,w194],[w197,w59,w183,w17,w78,w213],[w59,w203,w183,w100,w213,w194],[w59,w203,w183,w17,w194,w388],[w197,w59,w203,w183,w17,w78],[w197,w59,w183,w17,w78,w194],[w59,w203,w258,w17,w78,w194],[w301,w59,w203,w17,w78,w194],[w59,w203,w183,w100,w17,w194],[w59,w203,w183,w100,w194],[w375,w59,w203,w183,w17,w194],[w59,w203,w183,w225,w78,w194],[w380,w59,w203,w183,w78,w194],[w59,w203,w183,w17,w261,w194],[w285,w59,w203,w183,w17,w194],[w59,w249,w183,w17,w78,w213],[w251,w59,w203,w183,w100,w213],[w203,w266,w183,w3,w17,w78],[w381,w59,w203,w183,w3,w100],[w59,w203,w183,w3,w207,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 101 [10080513874169885743,17595534254768500895,12618208874336538412,2158807389908091330,16073898751703375074,15898659820105757026,14168073801362247516,2025618137339669233,4824980023060458488,4824532804408582623,6209887945809289951,3310640235368608463,14251786358765137702,6658059625901207029,9287600871645846492,17568327673722146191,10068920675915761730,19753760674543231]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w59,w203,w183,w3,w265,w213],[w294,w59,w7,w17,w78,w194],[w294,w7,w17,w78,w194],[w59,w257,w183,w3,w100,w213],[w59,w7,w258,w3,w100,w213],[w216,w7,w258,w17,w78,w213],[w285,w216,w7,w183,w17,w213],[w59,w257,w183,w100,w213,w194],[w267,w59,w257,w183,w78,w194],[w260,w59,w258,w17,w78,w213],[w267,w260,w59,w183,w78,w194],[w59,w7,w258,w100,w213,w194],[w267,w59,w7,w258,w78,w194],[w59,w7,w258,w225,w78,w213],[w59,w7,w258,w17,w261,w213],[w196,w59,w7,w183,w213,w194],[w389,w59,w7,w183,w78,w213],[w7,w295,w183,w78,w213,w194],[w59,w7,w183,w259,w78,w213],[w59,w7,w295,w183,w78,w194],[w7,w295,w183,w78,w194],[w59,w7,w183,w259,w78,w194],[w59,w7,w183,w265,w213,w194],[w59,w7,w183,w218,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 86 [17347964689299230603,17883574198096104848,6864317608589362733,13875460034697297359,17735164313357742333,3024221986414785745,15921903703329694431,4268200760822433551,4818694311634661775,8139345255986441727,4824871285801483039,3423230241552332939,17618327989917815545,17608219079206717453,17699026644877940269,112347626790875]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w251,w7,w295,w183,w78,w213],[w7,w266,w183,w3,w100,w213],[w339,w203,w183,w17,w78,w194],[w7,w183,w252,w229,w78,w213],[w210,w7,w183,w252,w78,w213],[w254,w210,w7,w183,w78,w213],[w203,w7,w183,w229,w78,w194],[w210,w203,w7,w183,w78,w194],[w390,w7,w183,w377,w78,w213],[w390,w7,w183,w78,w213,w194],[w7,w258,w17,w78,w391,w194],[w7,w258,w100,w17,w213,w194],[w7,w258,w225,w17,w78,w213],[w7,w258,w17,w261,w213],[w392,w7,w183,w100,w213,w194],[w393,w7,w3,w268,w99,w213],[w58,w263,w203,w268,w17,w78],[w85,w263,w203,w5,w268,w17],[w263,w203,w5,w3,w268,w100],[w270,w263,w7,w5,w3,w100],[w263,w7,w3,w268,w99,w213],[w59,w5,w3,w268,w207,w213],[w59,w203,w3,w268,w99,w213],[w270,w59,w7,w3,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 68 [10169004125651717916,12949468168679329291,17343556652945818307,14455851886548114519,3312128570230819286,15608773709309926342,17874740939052998537,14280342738933681632,7753943700838342159,155951033666008]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w59,w203,w5,w3,w100,w271],[w59,w7,w3,w99,w213,w271],[w272,w263,w203,w5,w3,w100],[w272,w263,w7,w3,w99,w213],[w272,w59,w5,w3,w207,w213],[w272,w59,w203,w3,w99,w213],[w394,w59,w17,w78,w395,w194],[w394,w59,w3,w99,w213],[w7,w396,w17,w78,w250,w194],[w59,w7,w274,w99,w213],[w210,w7,w60,w3,w78,w213],[w210,w59,w7,w3,w78,w397],[w210,w59,w7,w78,w395,w194],[w210,w387,w7,w3,w78,w213],[w352,w7,w5,w17,w78,w194],[w251,w352,w7,w5,w17,w78],[w373,w7,w5,w17,w78,w250],[w352,w209,w5,w3,w17,w78],[w352,w7,w398,w3,w17,w78],[w352,w399,w7,w3,w17,w78],[w393,w2,w3,w68,w78,w250],[w393,w264,w3,w17,w78,w250],[w400,w59,w7,w17,w78,w194],[w7,w274,w17,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 88 [16099395302529589983,14943752222433578594,16108239169525743862,9862337280524990496,1118790889319363000,14667626948895670520,12356605358976498444,11357352217599015851,7740288278711678991,18104664895215618299,14862405972795457460,4412716871358024711,43980]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w7,w401,w17,w78,w250,w194],[w59,w211,w17,w78,w250,w194],[w59,w211,w3,w100,w213,w250],[w59,w203,w5,w100,w250,w194],[w59,w249,w5,w17,w78,w250],[w251,w59,w203,w5,w100,w250],[w59,w5,w3,w207,w213,w250],[w59,w203,w3,w99,w213,w250],[w203,w183,w3,w17,w402,w250],[w92,w203,w183,w3,w17,w250],[w59,w276,w3,w17,w78,w250],[w403,w59,w203,w3,w100,w250],[w59,w211,w252,w17,w78,w250],[w210,w59,w211,w3,w78,w250],[w59,w203,w211,w3,w100,w250],[w203,w278,w3,w17,w78,w250],[w404,w59,w203,w3,w100,w250],[w59,w5,w252,w229,w78,w250],[w253,w59,w5,w252,w17,w250],[w59,w203,w5,w252,w100,w250],[w254,w59,w203,w5,w100,w250],[w59,w203,w5,w3,w255,w250],[w256,w59,w5,w3,w100,w250],[w59,w203,w3,w68,w402,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 58 [17640436012733084678,8277466519028307757,16129908349691676916,8643761650834208114,8277583081698454636,17599899315958394356,7757576662043344746,14942088828531685295,10334608850451639797,12675150242834774783,16071145781770792432,13327689184578]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w405,w59,w5,w3,w17,w250],[w59,w203,w5,w3,w275,w250],[w59,w203,w3,w17,w99,w250],[w59,w203,w5,w3,w207,w250],[w59,w203,w5,w3,w99,w250],[w59,w203,w3,w99,w250],[w59,w406,w17,w78,w250,w194],[w59,w264,w17,w78,w250,w194],[w59,w264,w3,w100,w213,w250],[w59,w209,w5,w100,w250,w194],[w59,w209,w3,w99,w213,w250],[w59,w257,w5,w3,w100,w250],[w196,w59,w7,w5,w3,w250],[w59,w7,w99,w213,w250,w194],[w59,w7,w407,w78,w250,w194],[w353,w59,w7,w5,w78,w194],[w59,w7,w300,w78,w250,w194],[w59,w7,w5,w259,w78,w250],[w92,w7,w183,w17,w250,w194],[w403,w59,w7,w100,w250,w194],[w7,w408,w17,w78,w250,w194],[w200,w7,w5,w100,w250,w194],[w216,w257,w5,w17,w78,w250],[w216,w7,w5,w100,w250,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 70 [18140337240301531871,14322360732381861677,13164935628171739382,16098679211860372982,17931312276407710338,17776696050257309650,13169513631521388589,7836577792079413750,11845017491745305311,16127936417177575839,18239527846148486274,14955039565138145107,6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w216,w7,w5,w225,w78,w250],[w285,w216,w7,w5,w17,w250],[w59,w2,w68,w78,w250,w194],[w64,w59,w2,w78,w250,w194],[w47,w59,w17,w402,w250,w194],[w47,w59,w5,w100,w250,w194],[w59,w257,w5,w100,w250,w194],[w59,w7,w5,w281,w78,w250],[w59,w7,w5,w275,w250,w194],[w7,w282,w17,w78,w250,w194],[w59,w7,w236,w100,w250,w194],[w59,w7,w236,w225,w78,w250],[w289,w59,w7,w100,w250,w194],[w59,w7,w5,w99,w250,w194],[w196,w59,w7,w5,w250,w194],[w59,w7,w312,w78,w250,w194],[w59,w7,w5,w218,w250,w194],[w251,w59,w7,w99,w213,w250],[w256,w203,w409,w3,w17,w78],[w203,w3,w17,w99,w250],[w59,w410,w3,w99,w213],[w263,w7,w411,w17,w78,w194],[w59,w203,w411,w17,w78,w194],[w208,w7,w401,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 95 [1287749596274228170,9987568262319766476,10158061683169265771,16116958684104338719,975794776864127874,9006389744102395167,3412722397078315512,13096872181864930802,13170186364725884623,3744381105009313478,12352102105096088731,13455267749835575163,17870484217322385841,789360]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w352,w7,w401,w3,w17,w78],[w352,w412,w7,w3,w17,w78],[w352,w7,w5,w262,w17,w78],[w352,w413,w7,w5,w17,w78],[w208,w7,w401,w262,w17,w78],[w208,w59,w211,w17,w78,w194],[w208,w59,w211,w3,w100,w213],[w208,w59,w203,w5,w100,w194],[w208,w59,w5,w3,w207,w213],[w208,w59,w203,w3,w99,w213],[w208,w59,w7,w99,w213,w194],[w208,w59,w7,w300,w78,w194],[w208,w251,w59,w7,w99,w213],[w200,w7,w401,w17,w78,w194],[w216,w7,w401,w17,w78,w194],[w59,w257,w401,w17,w78,w194],[w59,w7,w414,w17,w78,w194],[w59,w7,w401,w225,w78,w194],[w59,w203,w5,w262,w100],[w59,w7,w262,w17,w99,w213],[w59,w7,w262,w99,w213],[w263,w203,w415,w3,w17,w78],[w263,w59,w416,w5,w3,w17],[w263,w59,w203,w5,w3,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 105 [13632283713210660876,17705540260807555830,17922866263185018666,18135827259424997901,17777615159095453741,7059019641845895098,16936926368869673896,17624025636641722847,7455343661452858653,16139611850185336438,15695861326984687762,13618814598811451641,15624886722307779579,14208641676418781112,110079934390131]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w263,w59,w203,w3,w99],[w263,w59,w257,w5,w3,w100],[w196,w263,w59,w7,w5,w3],[w216,w373,w7,w5,w17,w78],[w59,w373,w7,w5,w100,w194],[w92,w263,w7,w183,w17,w194],[w403,w263,w59,w7,w100,w194],[w263,w7,w408,w17,w78,w194],[w263,w59,w2,w68,w78,w194],[w64,w263,w59,w2,w78,w194],[w47,w263,w59,w17,w402,w194],[w47,w263,w59,w5,w100,w194],[w263,w59,w257,w5,w100,w194],[w263,w59,w7,w5,w281,w78],[w263,w59,w7,w5,w275,w194],[w263,w7,w282,w17,w78,w194],[w263,w59,w7,w236,w100,w194],[w263,w59,w7,w236,w225,w78],[w289,w263,w59,w7,w100,w194],[w263,w59,w7,w5,w99,w194],[w196,w263,w59,w7,w5,w194],[w263,w59,w7,w5,w218,w194],[w59,w7,w417,w3,w369,w78],[w263,w59,w7,w3,w418,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 53 [3312633619104407403,7740512369430457097,5701112883375268575,10583332371936702641,16080705632707546243,2159485200440001426,2159710345974964117,18425568110571550949,68958422397936925]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w7,w414,w17,w78,w194],[w7,w262,w17,w99,w213],[w45,w263,w7,w3,w99,w213],[w419,w373,w7,w17,w78,w194],[w420,w373,w7,w5,w17,w194],[w373,w7,w5,w100,w17,w194],[w289,w263,w7,w100,w17,w194],[w196,w263,w7,w5,w17,w194],[w263,w7,w5,w218,w17,w194],[w210,w209,w7,w5,w78,w194],[w339,w59,w211,w17,w78,w194],[w210,w59,w7,w211,w78,w194],[w210,w7,w278,w3,w78,w213],[w59,w209,w5,w252,w100,w213],[w210,w59,w209,w5,w78,w194],[w59,w203,w209,w5,w100,w194],[w59,w203,w209,w3,w99,w213],[w210,w209,w5,w78,w194],[w203,w209,w264,w17,w78,w194],[w203,w209,w5,w100,w194],[w203,w209,w3,w99,w213],[w59,w211,w3,w252,w100,w213],[w421,w59,w211,w252,w17,w213],[w59,w211,w252,w100,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 153 [7781072315003636491,14754869702720753612,13892249417238282252,16081480286272145870,18103097971210305105,7578985393447689996,5328421755343031298,10583295782231066716,7578985012829537975,3312885844539209912,7767983026006832761,6582904734696176910,13219666784655533675,7718707328287700678,9830068813306443884,14318826686874618731,7767291772134666470,3311771289580956686,8860470592948436153,7426272421570655926,26204]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w85,w210,w59,w211,w3,w213],[w210,w59,w211,w3,w78,w194],[w210,w59,w211,w78,w194],[w59,w203,w211,w3,w100,w194],[w59,w203,w211,w3,w225,w78],[w197,w59,w211,w17,w78,w194],[w223,w59,w203,w17,w78,w194],[w59,w203,w211,w100,w194],[w59,w203,w211,w225,w78,w194],[w285,w59,w203,w211,w17,w194],[w59,w203,w3,w205,w213],[w59,w211,w3,w225,w78,w213],[w59,w211,w100,w213,w194],[w59,w211,w225,w78,w213,w194],[w200,w59,w211,w17,w78,w194],[w216,w59,w211,w17,w78,w194],[w59,w211,w100,w194],[w59,w211,w225,w78,w194],[w59,w3,w205,w213],[w59,w5,w3,w252,w207,w213],[w59,w203,w3,w252,w99,w213],[w422,w59,w252,w229,w78,w213],[w421,w59,w5,w252,w229,w213],[w422,w253,w59,w252,w17,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 261 [3312133545127678687,7426430729119808489,16055084643035559670,1107006957488102140,13411145486380493559,17779592126493077791,15919369033542197244,17770348460909852431,13143139469864889200,11736375595174883583,12007405827547784885,18426120668806837706,12288685101291633197,10046257731527880540,18216794872239143855,13632361978858793948,13165608166159479009,7502114327767396790,3314568746201346783,6659529408927984538,7773483836057305014,11736164634045657083,3313421030516317322,13673436196937785290,18060243728535976838,15914713630599757683,11736217750804917084,6661105005187481037,3310396106006617339,4281617422596054986,1151709789974078175,12821201742971516359,16264393465880031713,1144188783288186545,14323715661373748926,1117164050041392374,15472359303980435144,6925965287376013752,374555]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w59,w203,w5,w252,w283,w213],[w59,w5,w252,w207,w213],[w59,w203,w252,w99,w213],[w254,w59,w5,w207,w213],[w254,w59,w203,w99,w213],[w59,w203,w5,w3,w288,w78],[w197,w59,w5,w229,w78,w194],[w289,w59,w203,w229,w78,w194],[w59,w203,w5,w288,w78,w194],[w285,w59,w203,w5,w229,w194],[w210,w59,w203,w3,w78,w423],[w58,w210,w59,w203,w78,w194],[w284,w59,w203,w5,w3,w213],[w210,w59,w416,w5,w3,w213],[w85,w210,w59,w203,w5,w194],[w221,w59,w203,w5,w78,w194],[w210,w197,w59,w5,w78,w194],[w289,w210,w59,w203,w78,w194],[w285,w210,w59,w203,w5,w194],[w45,w59,w203,w3,w99,w213],[w58,w216,w59,w203,w17,w78],[w85,w216,w59,w203,w5,w17],[w216,w59,w203,w5,w3,w100],[w203,w5,w3,w17,w193,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 167 [3312696288922154843,3312054544539318266,7740523375406147287,17777558067283555981,16658241935825922944,7772366086891052651,2157477886832643358,934045089450782519,17777605554943518315,7732951836493811350,7779737426284951659,4854649964199808798,17930454958778413660,4845747153510599469,2377819998306393180,1090138563288010076,10221251342002756393,17442315535601950943,8033853350311067024,16104288386220619451,12889158636763148722,15778317116719849713,1115603098702771727,3111407408966579912,16102371925201746352,178033]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w289,w197,w59,w17,w78,w213],[w197,w59,w5,w100,w213,w194],[w197,w59,w5,w225,w78,w213],[w197,w5,w17,w193,w78,w213],[w223,w197,w59,w17,w78,w213],[w221,w197,w59,w5,w78,w213],[w289,w59,w203,w100,w213,w194],[w59,w203,w408,w17,w78,w194],[w200,w59,w203,w5,w100,w194],[w289,w216,w59,w203,w17,w78],[w216,w59,w203,w5,w100,w194],[w216,w59,w203,w5,w225,w78],[w285,w216,w59,w203,w5,w17],[w203,w5,w17,w193,w78,w194],[w253,w197,w59,w5,w17,w194],[w289,w197,w59,w203,w17,w78],[w197,w59,w203,w5,w100,w194],[w197,w59,w203,w5,w225,w78],[w285,w197,w59,w203,w5,w17],[w197,w203,w5,w17,w193,w78],[w197,w424,w203,w5,w17,w78],[w223,w197,w59,w203,w17,w78],[w221,w197,w59,w203,w5,w78],[w291,w197,w59,w203,w5,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 138 [8600568474781753098,12889297331604992735,7723093742722199557,14965639629782889183,6891059140141775605,8138722470992397764,17992689383307034475,13348431505432554285,12889225365175628022,16946477718543478268,1945765914099662651,2157438563763849459,3310641464140291910,3311195145302412588,3312994677479709452,14042218625758711580,3312186406670284212,18132044839584238940,12732484289564230367,1957990484443864063,17342286815836439055,4308869472986315821,3310323785591800543,14041972889619266315,2263912033789]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w197,w5,w17,w193,w78,w194],[w223,w197,w59,w17,w78,w194],[w221,w197,w59,w5,w78,w194],[w425,w197,w59,w5,w78,w194],[w325,w197,w59,w5,w17,w194],[w197,w59,w5,w100,w17,w194],[w197,w59,w5,w100,w194],[w289,w253,w59,w203,w17,w194],[w289,w59,w203,w100,w17,w194],[w289,w59,w203,w100,w194],[w59,w203,w5,w100,w225,w194],[w253,w59,w203,w5,w225,w194],[w59,w203,w236,w225,w78],[w59,w203,w5,w202,w225,w194],[w59,w203,w266,w5,w3,w100],[w59,w203,w5,w100,w293],[w59,w203,w3,w369,w99],[w59,w17,w426,w78,w395,w194],[w59,w5,w3,w265,w426,w213],[w294,w59,w7,w427,w78,w194],[w428,w294,w59,w7,w78,w194],[w294,w59,w7,w369,w78,w194],[w267,w294,w59,w7,w78,w194],[w294,w200,w7,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 231 [16135322074953415727,17708385593814597570,3311989614949948528,17930454922870885645,17497292855612739355,4591171325155818797,2102615633264254457,14471423360242638044,8356278746179565413,10168697881344794509,1985367241585929719,14377692192172275547,6877268482391826309,15624613353168829893,12810325919184510408,15195069473777747381,15053178369671022809,3310810228276354936,12830750653340412845,15195005369592782709,16874411344789562300,12949739451028552507,2267381485797052019,3170484519202270715,6566497705134904031,1037717388170162779,13166167937828480763,17874641147351735926,7740451271037655936,7749440878100249499,3437080730262268813,13165074147097432827,15854394108359328177,16348008571578290140,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w294,w216,w7,w17,w78,w194],[w294,w59,w257,w17,w78,w194],[w260,w294,w59,w17,w78,w194],[w294,w59,w7,w225,w78,w194],[w380,w294,w59,w7,w78,w194],[w294,w59,w7,w17,w261,w194],[w285,w294,w59,w7,w17,w194],[w294,w7,w295,w3,w78,w213],[w294,w429,w7,w17,w78,w194],[w294,w296,w7,w17,w78,w194],[w294,w7,w225,w17,w78,w194],[w294,w7,w17,w261,w194],[w285,w294,w7,w17,w194],[w59,w7,w295,w78,w395,w194],[w226,w59,w17,w78,w395,w194],[w299,w59,w7,w17,w78,w194],[w216,w200,w7,w17,w78,w395],[w226,w200,w17,w78,w395,w194],[w299,w200,w7,w17,w78,w194],[w299,w7,w17,w78,w194],[w216,w59,w257,w17,w78,w395],[w216,w59,w7,w225,w78,w395],[w285,w216,w59,w7,w17,w395],[w216,w7,w225,w17,w78,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 49 [7736671739670686476,936991255504020191,16130781357813392095,16091148360870180834,3312412871594667456,14631073562372197166,10245122598348245819,15029952251552141068,462973447664]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w285,w216,w7,w17,w395],[w59,w17,w297,w78,w395,w194],[w226,w59,w225,w78,w395,w194],[w216,w59,w7,w3,w99,w213],[w216,w7,w3,w17,w99,w213],[w59,w257,w3,w17,w99,w213],[w59,w257,w3,w99,w213],[w59,w257,w3,w407,w78,w213],[w59,w257,w300,w3,w78,w213],[w226,w59,w5,w100,w213,w194],[w200,w59,w7,w99,w213,w194],[w200,w59,w7,w300,w78,w194],[w200,w7,w17,w99,w213,w194],[w216,w59,w257,w5,w100,w213],[w267,w216,w59,w257,w5,w78],[w289,w216,w59,w7,w100,w213],[w216,w59,w7,w99,w213,w194],[w196,w216,w59,w7,w5,w213],[w216,w59,w7,w300,w78,w194],[w216,w59,w7,w5,w259,w78],[w285,w267,w216,w59,w7,w5],[w216,w59,w7,w5,w218,w213],[w285,w301,w216,w7,w17,w213],[w289,w216,w7,w100,w17,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 106 [18396939100163477259,5899629736373706740,11329699863936350681,8913451490588203899,8042757740543441821,13380671404892407497,17499925403333924601,12334789707247230509,10344071387193991903,3313466031701199604,13487715455336418782,18222373174757013661,14955185246417448493,17469289198495935990,10186399260424003117,18281756580323123132,864496613534434861,2161533272775975647,62851938]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w216,w7,w17,w99,w213,w194],[w196,w216,w7,w5,w17,w213],[w216,w7,w5,w218,w17,w213],[w216,w7,w5,w218,w213],[w59,w257,w17,w99,w213,w194],[w59,w257,w99,w213,w194],[w59,w257,w407,w78,w213,w194],[w389,w59,w257,w5,w78,w213],[w59,w257,w300,w78,w213,w194],[w59,w257,w5,w259,w78,w213],[w59,w257,w300,w78,w194],[w59,w257,w5,w259,w78],[w215,w59,w7,w17,w213,w194],[w215,w59,w7,w213,w194],[w389,w289,w59,w7,w78,w213],[w289,w59,w7,w259,w78,w213],[w289,w59,w7,w259,w78],[w392,w59,w7,w99,w213,w194],[w302,w59,w7,w259,w78,w213],[w59,w7,w295,w430,w78,w194],[w302,w59,w7,w259,w78,w194],[w59,w7,w225,w99,w213,w194],[w196,w59,w7,w5,w225,w213],[w59,w431,w225,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 160 [9869510437651611576,16101486388141290207,15524698804463137010,1047325332357773528,7818506070593298283,14473692752511864172,18157224577367193821,10199895789930770911,6703060450151029103,16079816802059816205,1142831236012887522,14257322842410593735,17500921038094325211,3313575807162499829,6669052567401652145,14473945577106690783,3310402843642874069,2201571021556780526,14252818992976158223,12823390571221861845,13432949522188495964,15696768044900057537,3313192333757775801,6666958929942797167,20703]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w226,w59,w236,w225,w78,w213],[w226,w59,w5,w202,w213,w194],[w59,w7,w282,w225,w78,w213],[w7,w282,w225,w78,w213],[w59,w7,w236,w202,w225,w213],[w59,w7,w225,w292,w213,w194],[w59,w432,w5,w225,w78,w194],[w251,w392,w59,w7,w99,w213],[w59,w7,w266,w3,w99,w213],[w59,w7,w99,w293,w213],[w59,w3,w433,w418,w78,w213],[w59,w3,w369,w433,w78,w397],[w394,w59,w3,w418,w78,w213],[w394,w59,w3,w369,w78,w397],[w215,w185,w7,w213,w194],[w210,w5,w434,w78,w194],[w339,w221,w197,w5,w17,w78],[w339,w197,w227,w5,w17,w78],[w7,w3,w252,w17,w205,w213],[w211,w252,w379,w17,w78],[w226,w211,w252,w17,w78,w213],[w421,w7,w211,w315,w17,w213],[w7,w211,w252,w283,w17,w213],[w7,w252,w17,w205,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 153 [9164254946806768095,9430395980164030284,12948091726938582523,16118152103966223859,17532290114608692210,3168267904011190061,13391974256226005727,8011340593320898047,13983561375505406976,1021750621150559430,18112628515057540488,10356265759989538667,15203520680612834347,14472838372187417643,15696952117128912333,7739028054210042073,220957517668051963,17640845809733990348,7772153289273916620,1151631373333751478,14829107688484087399,7740523336903020237,13892597474633923644,13]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w435,w7,w211,w252,w17,w213],[w221,w7,w211,w17,w78,w194],[w210,w211,w17,w78,w194,w436],[w228,w210,w211,w17,w78,w194],[w223,w210,w7,w17,w78,w194],[w375,w210,w7,w211,w194],[w210,w7,w211,w225,w78,w194],[w285,w210,w7,w211,w17,w194],[w203,w7,w3,w17,w205,w194],[w7,w290,w211,w17,w194],[w253,w7,w286,w17,w194],[w197,w318,w211,w17,w78,w194],[w227,w7,w211,w17,w78,w194],[w325,w197,w7,w211,w17,w194],[w362,w197,w7,w211,w17,w194],[w197,w7,w286,w17,w78],[w197,w7,w211,w100,w17,w194],[w437,w211,w17,w78,w194],[w203,w211,w306,w17,w78,w194],[w203,w211,w306,w78,w194],[w203,w211,w235,w17,w78,w194],[w228,w362,w203,w211,w17,w194],[w228,w203,w211,w100,w17,w194],[w405,w7,w211,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 204 [13884797524943829820,17734977378069493502,16131030946102107949,13123468418079768560,17356699199925239984,12825910644014446271,12616834015663438748,12807616251326296510,795925445399219057,12822223891337429215,17345245315089595167,7713271342794480653,17852515127787244395,18387624092599061265,807816402974776556,13623119493486199007,13164216014065344704,881416503032755702,17500807892375923468,2323284222927699199,12320572992618020778,16088194470066707707,13784007446127037938,18120194209341045573,4547406033476975530,9015626678775262715,13623195624836161291,14083283372668080368,868186651976185529,220]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w203,w7,w211,w307,w17,w194],[w203,w7,w17,w205,w194],[w196,w203,w7,w211,w17,w194],[w226,w203,w211,w17,w78,w194],[w285,w203,w7,w211,w225,w17],[w203,w7,w211,w218,w17,w194],[w7,w211,w307,w17,w213,w194],[w7,w17,w205,w213,w194],[w7,w211,w307,w17,w194],[w362,w7,w286,w17,w194],[w7,w286,w225,w17,w78],[w7,w3,w252,w229,w99,w213],[w210,w7,w3,w252,w99,w213],[w435,w210,w7,w5,w3,w213],[w210,w7,w230,w3,w252,w213],[w5,w252,w17,w308,w78],[w422,w7,w252,w100,w229,w213],[w226,w5,w252,w229,w78,w213],[w421,w7,w5,w315,w229,w213],[w7,w5,w252,w283,w229,w213],[w7,w252,w229,w99,w213],[w435,w7,w5,w252,w229,w213],[w422,w7,w252,w363,w229,w213],[w7,w5,w252,w438,w229,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 172 [14965465818535427343,18216441221726846157,13165608166160535613,13674621576215920566,13160326390701999552,6655390038509711615,16112949235999235867,3312045342383261858,822976738763697050,15056062105924862128,16190934203611470940,818630516379749872,822763503283362827,13165918436291887327,16874414630552121520,2281669606312196923,15544695105326069195,11347836986058612217,4753003685476631007,14318648776900195359,13607264225601743723,279054663006537398,11546655206640965817,15696934452895383799,14756194828810206713,10086897202988107452,164106123]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w422,w210,w7,w252,w100,w213],[w226,w210,w5,w252,w78,w213],[w210,w7,w5,w252,w283,w213],[w210,w7,w252,w99,w213],[w435,w210,w7,w5,w252,w213],[w210,w7,w230,w252,w213],[w422,w324,w210,w7,w252,w213],[w5,w252,w379,w17,w308,w78],[w203,w252,w379,w17,w312,w78],[w422,w328,w7,w252,w17,w213],[w310,w203,w7,w252,w17,w213],[w422,w7,w252,w17,w207,w213],[w226,w253,w5,w252,w17,w213],[w310,w7,w252,w17,w213],[w226,w313,w315,w17,w78,w213],[w226,w5,w314,w252,w17,w213],[w226,w431,w252,w17,w78,w213],[w226,w5,w252,w17,w439,w213],[w226,w5,w252,w100,w17,w213],[w7,w313,w314,w315,w17,w213],[w7,w315,w252,w440,w17,w213],[w435,w7,w5,w315,w17,w213],[w7,w315,w252,w17,w99,w213],[w254,w210,w7,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 81 [15005417948623668191,279166881109994348,4464228095099944446,14132086683595988928,3674036534710041804,7778332130163815215,10393728169915199452,13310405451229955039,12734448908758539717,18090679593819258352,11374700338048074045,12759788036207743967,1066338220846579958,8940396]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w254,w210,w7,w230,w213],[w254,w441,w442,w5,w17,w78],[w254,w203,w379,w17,w312,w78],[w443,w210,w5,w3,w229,w78],[w210,w5,w3,w308,w78],[w210,w7,w5,w3,w288,w78],[w221,w7,w5,w229,w78,w194],[w210,w5,w229,w78,w194,w436],[w228,w210,w5,w229,w78,w194],[w289,w210,w7,w229,w78,w194],[w210,w7,w5,w288,w78,w194],[w285,w210,w7,w5,w229,w194],[w203,w3,w379,w229,w312,w78],[w203,w3,w17,w308,w309,w78],[w203,w7,w3,w229,w99,w194],[w228,w197,w5,w17,w229,w78],[w197,w7,w5,w100,w229,w194],[w197,w7,w5,w225,w229,w78],[w197,w7,w5,w17,w288,w78],[w285,w197,w7,w5,w17,w229],[w437,w5,w17,w229,w78,w194],[w203,w5,w306,w229,w78,w194],[w203,w5,w17,w316,w78,w194],[w203,w5,w235,w229,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 110 [17061411533545279339,16089850691379967680,18218950264746307105,17442278069064240928,6858650040588025713,1111058663845360120,5043699390508759490,4701186281568399887,17874624173658537912,2840810344796852253,1431981271922620252,17914202299213869447,13336248782693785376,2304444151447429368,8212242576594400967,513282753221949292,17806993504224092155,20797]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w228,w203,w5,w100,w229,w194],[w289,w203,w7,w100,w229,w194],[w203,w7,w229,w99,w194],[w196,w203,w7,w5,w229,w194],[w226,w203,w5,w229,w78,w194],[w285,w203,w7,w5,w225,w229],[w285,w203,w7,w5,w17,w288],[w203,w7,w5,w218,w229,w194],[w256,w209,w5,w3,w229,w78],[w203,w209,w5,w3,w288,w78],[w197,w209,w5,w229,w78,w194],[w289,w203,w209,w229,w78,w194],[w203,w209,w5,w363,w194],[w203,w209,w5,w288,w78,w194],[w285,w203,w209,w5,w229,w194],[w441,w5,w3,w308,w229,w78],[w197,w318,w5,w229,w78,w194],[w325,w197,w7,w5,w229,w194],[w197,w7,w236,w229,w78],[w197,w7,w5,w363,w229,w194],[w197,w7,w5,w288,w229,w78],[w285,w197,w7,w5,w229],[w437,w5,w229,w78,w194],[w203,w5,w316,w229,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 170 [13099211690434043762,16126382893848872437,18116692445495277075,13817393261854725087,18112194837361718729,14417112048842253407,18095733240921596148,2374947174831158464,17823999645590696463,9018756521075200317,17383329498026240860,7740670983601413245,14317196931583732838,4464694305646241462,7808118319110075617,2584841867737948029,16275870466648891200,15122890309250465264,7740293630482316239,7740293630346121695,14009408765361393164,16094776817842833093,16121816007779667475,1432070056324935971,17273309110716025807,13816194223906212800,234031048749452279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w203,w5,w316,w78,w194],[w203,w5,w243,w229,w78,w194],[w228,w203,w5,w363,w229,w194],[w289,w203,w7,w363,w229,w194],[w319,w203,w7,w5,w229,w194],[w285,w203,w7,w5,w288,w229],[w203,w7,w5,w320,w229,w194],[w210,w444,w5,w3,w445],[w210,w7,w5,w3,w207,w194],[w210,w203,w7,w3,w99,w194],[w210,w7,w290,w5,w17,w194],[w289,w210,w253,w7,w17,w194],[w228,w210,w197,w5,w17,w78],[w289,w210,w197,w7,w17,w78],[w210,w197,w7,w5,w100,w194],[w305,w203,w5,w17,w78,w194],[w210,w437,w5,w17,w78,w194],[w210,w203,w5,w306,w78,w194],[w210,w203,w5,w235,w78,w194],[w228,w210,w203,w5,w100,w194],[w289,w210,w203,w7,w100,w194],[w210,w7,w5,w207,w194],[w210,w203,w7,w99,w194],[w196,w210,w203,w7,w5,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 149 [13899359693027032564,2304643150221373947,2271487892159262647,6648991754192120871,6649001585288667036,9363023070201180687,1108156438473286623,1151789006423287489,13330573874622281417,3414000728094662651,16069142030670651641,17705639090240680370,17808323135186132896,18426406733416226586,6985382069732249360,17730544180798650052,10537853647467835181,17706785803343886495,7405824640967230013,7751326077150481422,14729975024619103199,18143995807956495467,16114510585183592396,17736265621613444387,5043952571888939581]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w210,w7,w444,w5,w194],[w226,w210,w203,w5,w78,w194],[w210,w203,w7,w5,w218,w194],[w210,w203,w7,w411,w78,w194],[w210,w203,w7,w230,w3,w194],[w210,w203,w7,w230,w194],[w210,w203,w7,w323,w5,w194],[w324,w210,w197,w7,w5,w194],[w228,w324,w210,w203,w5,w194],[w289,w324,w210,w203,w7,w194],[w210,w197,w318,w5,w78,w194],[w210,w325,w197,w7,w5,w194],[w228,w210,w197,w5,w78],[w289,w210,w197,w7,w78],[w305,w210,w203,w5,w78,w194],[w305,w203,w5,w78,w194],[w210,w437,w5,w78,w194],[w210,w405,w7,w5,w194],[w446,w210,w203,w7,w5,w194],[w210,w7,w3,w99,w213,w194],[w196,w210,w7,w5,w3,w213],[w289,w210,w7,w100,w213,w194],[w210,w7,w99,w213,w194],[w196,w210,w7,w5,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 169 [1111207803259785062,17455387160786793905,9222075678544588029,7812562739881967538,16126541221111688044,17452538254728343603,4464795523893441341,16092274008281578307,7810424686692398627,11598670849367734799,17740768630879626207,7805650732306084669,8304065803874267567,15294698787742044060,9456979840939717095,16128499740826525967,1088447308788462337,13767769796726618065,2584891299605478392,12758553769538485060,6987283074888749295,17271602668557564740,7737456636569573328,2584803337497022220,8907448868746247678,1102362614213600504,13165926475073011190,4467496930486570118,17590889706419380147,300531295037]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w226,w210,w5,w78,w213,w194],[w210,w7,w5,w218,w213,w194],[w251,w210,w7,w99,w213],[w210,w7,w230,w3,w213,w194],[w210,w7,w323,w5,w3,w213],[w210,w7,w230,w213,w194],[w210,w7,w323,w5,w213,w194],[w289,w324,w210,w7,w213,w194],[w446,w210,w7,w5,w213,w194],[w251,w210,w7,w230,w213],[w251,w441,w442,w5,w17,w78],[w441,w442,w447,w3,w78,w213],[w251,w203,w379,w17,w312,w78],[w441,w442,w5,w3,w17,w374],[w441,w442,w5,w3,w308,w78],[w441,w442,w203,w447,w3,w78],[w441,w442,w448,w203,w3,w78],[w441,w442,w203,w5,w3,w402],[w203,w3,w379,w17,w449,w78],[w203,w3,w17,w308,w312,w78],[w203,w5,w3,w255,w379],[w317,w203,w3,w379,w17,w78],[w450,w7,w3,w99,w213],[w451,w203,w3,w99,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 136 [10190397994732319775,9830070236789231611,17654637533847483423,7740399548245626720,18427819414004747340,2262210875410600765,16137310029721320948,17312927628352020019,7275090189891640464,17629938103855312076,4561353794400416979,13975827378806725875,4557992407725767983,13215421247425831348,8341729401313341921,15471754523063696887,7714245013159925433,8893337590735530893,13166794481136101391,7749968735413647544,528142]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w203,w7,w452,w3,w99,w213],[w45,w203,w7,w3,w369,w99],[w7,w5,w3,w225,w17,w237],[w203,w7,w3,w225,w17,w292],[w203,w7,w3,w225,w17,w99],[w227,w7,w5,w100,w213,w194],[w197,w7,w17,w99,w213,w194],[w196,w197,w7,w5,w17,w213],[w226,w197,w5,w17,w78,w213],[w215,w203,w7,w17,w213,w194],[w203,w7,w99,w194,w348],[w223,w203,w318,w17,w78,w194],[w289,w197,w203,w318,w17,w78],[w223,w253,w197,w7,w17,w194],[w228,w223,w197,w203,w17,w78],[w227,w203,w7,w5,w100,w194],[w228,w325,w197,w203,w5,w17],[w197,w328,w7,w5,w17,w194],[w197,w7,w290,w5,w17],[w228,w253,w197,w5,w17],[w197,w203,w5,w235,w17,w78],[w228,w197,w203,w5,w100,w17],[w220,w203,w7,w5,w17,w194],[w197,w7,w5,w17,w207,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 171 [1119382068158533533,13983566052172814264,14754372491038226876,4890772678467903266,14173637045578879217,11671675700918006758,17798478303039715511,11671698418699019325,14325043097487462319,7767291810619508412,13748024479021034603,3737714787068218864,17344382426080399607,17837903979536331837,7733874579422052141,3737930502145197023,12514790072921046392,2003571817294708959,6591351837800117151,16663572739930570615,17817329803855656641,4890722241657167765,7817625821535401672,18107898736936967260,4917357245336308255,279087103571320717,214488753]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w197,w203,w7,w17,w99,w194],[w196,w197,w203,w7,w5,w17],[w226,w197,w203,w5,w17,w78],[w197,w203,w7,w5,w218,w17],[w197,w203,w7,w5,w218],[w223,w197,w203,w318,w17,w78],[w197,w203,w318,w453,w17,w78],[w366,w197,w203,w5,w17,w78],[w291,w329,w197,w203,w7,w17],[w197,w203,w7,w5,w219,w17],[w197,w203,w7,w5,w219],[w454,w223,w197,w7,w17,w194],[w223,w197,w7,w286,w17,w78],[w223,w221,w7,w17,w78,w194],[w223,w227,w7,w17,w78,w194],[w223,w325,w197,w7,w17,w194],[w223,w197,w7,w100,w17,w194],[w228,w221,w197,w5,w17,w78],[w228,w197,w5,w17,w234,w78],[w455,w197,w7,w17,w78,w194],[w197,w7,w5,w100,w234,w194],[w228,w425,w197,w5,w17,w78],[w197,w7,w334,w17,w78,w194],[w228,w197,w227,w5,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 149 [16092555498323238764,2584891629895533425,7795161699460333047,2248977190056353787,4464675882667210970,17880380623054913312,4464676371325549613,1043180867215662225,14539659584038355167,12289634499495053529,2159862691841236747,15050932036854603726,17359021374645859773,13212217683159768077,16085159966355352005,15059548831648447811,8013583519733298015,18356866380092989626,16072200146157833517,808957723169324867,4464686470819501023,6043572580748812276,867917934496806594,16133615656564080818,4464566824012215123,16101844147504596837,146501179778899]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w197,w227,w7,w5,w100,w194],[w197,w335,w7,w5,w17,w194],[w228,w325,w197,w5,w17],[w228,w197,w5,w100,w17],[w220,w197,w7,w5,w17,w194],[w197,w7,w17,w99,w194],[w196,w197,w7,w5,w17],[w336,w437,w17,w78,w194],[w305,w437,w5,w17,w78,w194],[w305,w437,w5,w78,w194],[w337,w437,w5,w17,w78,w194],[w337,w437,w5,w78,w194],[w203,w5,w306,w316,w78,w194],[w305,w203,w5,w306,w78,w194],[w253,w203,w5,w235,w17,w194],[w203,w5,w456,w235,w17,w194],[w203,w5,w100,w235,w17,w194],[w228,w328,w203,w5,w17,w194],[w228,w203,w5,w17,w207,w194],[w228,w5,w17,w207,w194],[w228,w203,w17,w99,w194],[w289,w328,w203,w7,w17,w194],[w215,w203,w7,w17,w194],[w289,w203,w7,w17,w207,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 241 [17965949578615509471,18038006695912269341,14212785107539309885,7790804832930887367,9203041233380232383,16083829806761733150,14325761158749222995,1006216721922389878,5561375253497404556,4434935086552339423,7196652415072067389,15195019578507083248,7822026937569455602,7816235570271572959,13204426623977753997,17677718752786202104,8562151295441941821,1602712641279605415,8559683847465185508,17370378429457851359,15294523381351964512,16120590683570507591,4571716238402612343,2253202180438113779,2088491257700609975,8558844781649994719,18105101577671328271,5061469166509289743,17570624887505280887,2251867943814001725,5782050467010985463,8211160281085066860,7799492444166735647,11618708587158953758,17826337285792736223,17782128137856652349,13170434491567322909,15892601197903421296,12843696312883645726,15195001304173304351,14325323426326698200,45592155342913013]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w203,w7,w290,w5,w225,w17],[w226,w253,w203,w5,w17,w194],[w226,w203,w236,w225,w17,w78],[w226,w203,w5,w202,w17,w194],[w226,w203,w431,w17,w78,w194],[w226,w203,w5,w17,w439,w194],[w226,w203,w5,w100,w17,w194],[w203,w7,w236,w202,w225,w17],[w7,w5,w225,w17,w237,w194],[w203,w7,w225,w17,w292,w194],[w196,w203,w7,w5,w225,w17],[w203,w7,w225,w17,w99,w194],[w457,w203,w458,w17,w78,w194],[w203,w7,w17,w99,w293],[w267,w7,w379,w312,w78,w194],[w339,w7,w3,w225,w17,w292],[w339,w7,w3,w225,w17,w99],[w339,w302,w7,w259,w17,w78],[w339,w257,w17,w99,w194],[w339,w215,w7,w17,w194],[w339,w7,w236,w202,w225,w17],[w339,w7,w225,w17,w292,w194],[w339,w196,w7,w5,w225,w17],[w339,w7,w225,w17,w99,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 114 [17638681422495349535,17351839347343601042,14284849999458575933,8251122055525327839,2160355519997240287,3168955100223446872,16120140084723803103,7196747172314742482,14253721156908297724,16590697784464602308,14738300526563873503,7744492337458104335,17931098870775287659,5208430015664818737,18126299237049986075,521844451134344812,13888273784232545900,13092499342048542957,12786809423982444021,99823830463]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w339,w459,w7,w3,w17,w407],[w339,w7,w17,w99,w293],[w376,w209,w264,w17,w78,w194],[w460,w342,w7,w17,w78,w194],[w460,w7,w17,w78,w194],[w299,w7,w225,w17,w78,w194],[w226,w7,w17,w439,w395,w194],[w461,w457,w7,w17,w78,w194],[w461,w7,w17,w78,w194],[w462,w7,w99,w194],[w463,w7,w3,w99,w213],[w238,w7,w5,w3,w340,w213],[w238,w7,w3,w99,w213],[w238,w464,w17,w78,w194],[w366,w238,w5,w78,w194],[w238,w5,w100,w194],[w238,w5,w3,w340,w213],[w238,w3,w99,w213],[w7,w99,w341,w194],[w394,w45,w7,w3,w99,w213],[w215,w7,w3,w225,w17,w213],[w209,w7,w264,w3,w225,w78],[w226,w209,w5,w3,w225,w78],[w209,w264,w3,w225,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 229 [14416017989510679756,10444059037294080502,2129690234943429645,7740681002163433664,9830069820304747372,7812477191891819933,7812755223597653355,1111099988213787499,15695300342009353416,10205207302479224457,17908800074884324972,18087264420423560375,12153116061551523624,9028609979787543082,14398263424045879165,14011788384467322836,3980606755030593764,5512675083994165736,11542156310265752606,17907654357778656332,3312963635771402368,9804106049266614176,9181747290235169806,4465474619634214603,16113068585124030519,16730482595035995394,15353579945703999953,14449306051647670217,14449735313615759495,1546451079]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w209,w5,w3,w225,w316,w78],[w240,w209,w5,w3,w225,w78],[w465,w7,w466,w3,w225,w78],[w226,w7,w3,w17,w292,w213],[w226,w7,w3,w17,w467,w213],[w226,w7,w3,w17,w99,w213],[w257,w209,w264,w17,w78,w194],[w241,w257,w209,w5,w17,w78],[w468,w469,w5,w17,w78,w194],[w469,w7,w470,w17,w78,w194],[w468,w257,w5,w259,w17,w78],[w302,w257,w7,w259,w17,w78],[w7,w17,w471,w213,w194],[w7,w235,w17,w338,w213,w194],[w7,w235,w17,w99,w213,w194],[w472,w7,w473,w17,w78,w194],[w228,w302,w7,w259,w17,w78],[w7,w474,w17,w78,w475,w194],[w263,w7,w474,w17,w78,w194],[w342,w7,w258,w17,w78,w213],[w267,w342,w7,w474,w78,w194],[w7,w343,w476,w17,w78,w194],[w260,w209,w264,w17,w78,w194],[w215,w7,w369,w17,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 83 [14246223998159552975,15592577086611202181,13238848147380942777,6858410795853177850,14321641114005198367,2165053778045819350,7196566653257409503,18190566576095099350,18285969419684306017,10589686715070537584,3744589019562275807,16099291916319276538,52293681]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w289,w469,w7,w259,w17,w78],[w468,w289,w7,w259,w17,w78],[w215,w7,w225,w17,w213,w194],[w394,w7,w5,w218,w213,w194],[w7,w17,w407,w477,w213,w194],[w7,w218,w407,w213,w194],[w209,w7,w99,w213,w194],[w209,w99,w213,w194],[w432,w7,w264,w17,w78,w194],[w241,w7,w264,w17,w78,w194],[w209,w7,w344,w17,w78,w194],[w209,w7,w264,w225,w78,w194],[w241,w209,w7,w5,w225,w78],[w285,w241,w209,w7,w5,w17],[w200,w209,w5,w225,w78,w194],[w226,w209,w5,w225,w78,w194],[w285,w209,w7,w5,w225],[w432,w209,w264,w17,w78,w194],[w241,w209,w264,w17,w78,w194],[w209,w344,w17,w78,w194],[w209,w264,w225,w78,w194],[w432,w209,w478,w17,w78,w194],[w241,w432,w209,w5,w17,w78],[w347,w241,w209,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 175 [7052551210336902984,11273937993828675060,12131603510321775242,16631714812803768220,18112628428375710160,16629174278946778107,8349493787180791939,2192244828321543867,12819564974689774699,18052609698174864880,16116889914332645181,6682368782390119539,1130735533528421368,12745128731283404226,11943552509254770939,2373655099681168828,18053427567645560764,9806339692325492541,14246501301628027167,6677421243090492581,6622329923315610106,14037626542410587227,16116140460556855429,406677706636659]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w241,w209,w5,w225,w78],[w285,w241,w209,w5,w17],[w209,w5,w225,w316,w78,w194],[w240,w209,w5,w225,w78,w194],[w285,w209,w5,w225],[w465,w7,w466,w225,w78,w194],[w410,w7,w99,w213,w194],[w479,w7,w5,w218,w213,w194],[w469,w7,w5,w259,w17,w388],[w7,w480,w17,w78,w194],[w302,w469,w7,w17,w78,w194],[w468,w302,w7,w17,w78,w194],[w468,w7,w481,w17,w78,w194],[w200,w7,w236,w202,w17,w213],[w200,w7,w17,w292,w213,w194],[w7,w236,w225,w17,w439,w213],[w226,w7,w236,w202,w17,w213],[w226,w7,w17,w292,w213,w194],[w226,w432,w5,w17,w78,w194],[w482,w7,w431,w17,w78,w194],[w226,w7,w17,w467,w213,w194],[w226,w7,w483,w17,w78,w194],[w226,w7,w17,w99,w213,w194],[w484,w99,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 159 [13092571082584001024,9502340393256566261,6603092584525618082,12786246607859912539,1054248990926424248,1440151183850074575,5502138438287121228,12744949717179359008,2207297845319110140,1084986849961032283,6667784482171109602,7740431945614191723,13386787624978246508,795989295118598368,10175951462611276023,17637367036807869583,17500807675027184592,16096979439894019575,7196628157104510595,17914607100304571900,10184958720104963629,2206037102176332574,65371040429927531]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_41 : List (List Nat) := [[w7,w458,w17,w78,w485,w194],[w263,w7,w458,w17,w78,w194],[w251,w209,w7,w264,w369,w78],[w251,w209,w7,w99,w213],[w251,w209,w99,w213],[w251,w410,w7,w99,w213],[w486,w7,w3,w99,w213],[w394,w7,w5,w218,w293,w213],[w7,w218,w407,w293,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_41 : LevelN true stop_T 5 stop_d_5_41 := levelStep_fast (nl := 351) (nx := stop_x_4) (decHints stop_P 70 [7812769452604375048,7812613969411029887,13256004553309645676,14320179091518534111,7714222749106222790,9830350194190609260,8897878789316111211,11375844142430514027,17019651784159308701,236]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)))) ++ (((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14))) ++ ((stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17)) ++ (stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20))))) ++ ((((stop_d_5_21 ++ stop_d_5_22) ++ (stop_d_5_23 ++ (stop_d_5_24 ++ stop_d_5_25))) ++ ((stop_d_5_26 ++ stop_d_5_27) ++ (stop_d_5_28 ++ (stop_d_5_29 ++ stop_d_5_30)))) ++ (((stop_d_5_31 ++ stop_d_5_32) ++ (stop_d_5_33 ++ (stop_d_5_34 ++ stop_d_5_35))) ++ ((stop_d_5_36 ++ (stop_d_5_37 ++ stop_d_5_38)) ++ (stop_d_5_39 ++ (stop_d_5_40 ++ stop_d_5_41))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14))) (LevelN_append (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17)) (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_21 stop_l_5_22) (LevelN_append stop_l_5_23 (LevelN_append stop_l_5_24 stop_l_5_25))) (LevelN_append (LevelN_append stop_l_5_26 stop_l_5_27) (LevelN_append stop_l_5_28 (LevelN_append stop_l_5_29 stop_l_5_30)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_31 stop_l_5_32) (LevelN_append stop_l_5_33 (LevelN_append stop_l_5_34 stop_l_5_35))) (LevelN_append (LevelN_append stop_l_5_36 (LevelN_append stop_l_5_37 stop_l_5_38)) (LevelN_append stop_l_5_39 (LevelN_append stop_l_5_40 stop_l_5_41))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 993 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w351,w59,w3,w17,w78,w213],[w393,w2,w3,w17,w78,w250],[w59,w2,w17,w78,w213,w250,w194],[w59,w2,w17,w78,w250,w194],[w251,w59,w2,w17,w78,w213,w250],[w59,w2,w3,w369,w78,w250],[w59,w487,w3,w17,w78,w213],[w208,w59,w2,w17,w78,w213,w194],[w208,w251,w59,w2,w17,w78,w213],[w263,w59,w2,w17,w78,w194],[w392,w59,w2,w17,w78,w213,w194],[w267,w59,w2,w78,w194],[w251,w392,w59,w2,w17,w78,w213],[w488,w59,w3,w17,w78,w213],[w209,w2,w17,w78,w213,w194],[w209,w2,w17,w78,w194],[w479,w2,w17,w78,w194],[w7,w489,w17,w78,w194],[w251,w209,w2,w17,w78,w213],[w360,w28,w17,w78,w213,w194],[w210,w211,w3,w28,w17,w78,w213],[w203,w211,w28,w17,w78,w194],[w203,w211,w3,w242,w17,w78,w213],[w211,w3,w242,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 436 [6265778056517599924,4490018134505290564,18106791863376430447,5094779747918278884,5638432945848926990,14144623098471588596,4938404781858012299,9470996061250895036,18157185760296725436,3140681180207100900,7730068392299494443,4930310655874103359,5094815030004944491,15346893450994027460,15411247231263458997,10071257333155356597,4939880637934109828,3333197889063151709,3110656739896321117,4939284718715356299,4843777361188260747,12267981350936884394,12268344466244937892,2518127897953944296,5743365769004760315,13567845719068113755,13585824933268879611,9818103084984483067,10354308107429513188,5031347308848339195,6718887442575280260,13284921642792759780,4074572588951917295,13306597902576367027,2178594377323712128,2457817622822718444,18253060659734055852,4904116865602808416,8970321050029800572,16703234993457450863,17419166783234511344,2169402479667518272,12442456743040724604,12804876250249278479,33314817985]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w210,w5,w3,w28,w229,w78,w213],[w203,w5,w28,w17,w229,w78,w194],[w203,w5,w3,w242,w229,w78,w213],[w203,w5,w28,w229,w78,w194],[w203,w5,w3,w354,w229,w78,w213],[w210,w203,w5,w28,w17,w78,w194],[w210,w203,w5,w3,w242,w78,w213],[w210,w203,w5,w28,w78,w194],[w203,w5,w242,w17,w78,w194],[w490,w203,w5,w3,w242,w17,w78],[w203,w5,w3,w242,w369,w78],[w490,w7,w5,w242,w17,w78,w194],[w267,w7,w5,w242,w78,w194],[w7,w5,w491,w17,w78,w194],[w7,w492,w3,w356,w244,w17,w213],[w7,w492,w3,w244,w100,w17,w213],[w185,w8,w492,w3,w100,w213],[w393,w7,w492,w3,w17,w78,w213],[w263,w7,w492,w3,w17,w78,w213],[w59,w203,w492,w3,w17,w78,w213],[w59,w7,w492,w3,w369,w78,w213],[w210,w7,w492,w3,w17,w78,w213],[w203,w7,w492,w3,w369,w17,w78],[w7,w492,w100,w17,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 317 [15019382655220053186,6882046067345985015,16102637518678146122,17640143301937827424,17358046811750293392,17603375656173810694,2181553925907217281,9020670263840209852,13904423567926124767,503945177564693612,5704823957953922927,502106755769743325,4764577826411857876,16438687498319405300,14107472436110800848,13848838300941395443,527187102858639303,17488568581073883376,13989240375710382880,14123365065229542067,12817314941657003975,6627938567151362293,16119997994464298075,2259415168694732836,16179282266678640676,6593467828840503361,2383483596154462344,15978122600959242242,1983687043371997425,17586305268274923291,13524833828279622464,16167093334639859915,13459293424882069936,8119053760616709585,13390293226419325726,796574947821338032,125049560027]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w394,w7,w492,w3,w17,w78,w213],[w59,w203,w5,w3,w244,w78,w213],[w7,w211,w3,w244,w17,w78,w213],[w7,w5,w3,w17,w243,w78,w213],[w203,w211,w3,w244,w17,w78,w213],[w211,w3,w244,w17,w78,w213],[w203,w5,w3,w17,w243,w78,w213],[w5,w3,w244,w17,w243,w78,w213],[w203,w5,w3,w244,w229,w78,w213],[w210,w203,w5,w3,w244,w78,w213],[w253,w203,w5,w3,w244,w17,w213],[w203,w5,w244,w17,w78,w194],[w203,w5,w3,w356,w244,w17,w213],[w203,w5,w3,w244,w100,w17,w213],[w406,w3,w244,w17,w78,w213],[w7,w5,w356,w244,w17,w213,w194],[w493,w7,w5,w244,w17,w78,w194],[w7,w5,w244,w100,w17,w213,w194],[w7,w357,w3,w244,w17,w78,w213],[w7,w5,w3,w358,w100,w213],[w7,w5,w3,w494,w358,w213],[w7,w183,w3,w17,w78,w213,w247],[w59,w203,w5,w3,w17,w78,w247],[w7,w360,w3,w17,w78,w213,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 206 [3804010099522702539,17788008723867503515,8956302577978031272,18075185769492118335,1005401999853510597,18258709751597391707,4592563142261993855,5532094886537470193,13329161206209961887,5502004623859310461,8995928941428452172,2879973894762264687,10312688721816531679,6561166178630172796,13094071399116754575,13247619294300194293,8480523556570183093,3173626580634991711,2803465910595803,4419207701412432972,13477568007284448044,13391976583227340653,13020713232975114989,11357506491530047492,8897706433078570715,16069032272258124731,9161373581344895696,129422515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w7,w5,w3,w17,w361,w78,w213],[w185,w203,w5,w3,w17,w78,w247],[w185,w7,w5,w3,w204,w78,w213],[w203,w7,w211,w3,w17,w78,w247],[w203,w7,w5,w3,w229,w78,w247],[w210,w203,w7,w5,w3,w78,w247],[w203,w7,w5,w3,w204,w17,w78],[w203,w211,w3,w17,w78,w247],[w203,w5,w3,w17,w229,w78,w247],[w203,w5,w3,w229,w78,w247],[w210,w203,w5,w3,w17,w78,w247],[w210,w203,w5,w3,w78,w247],[w253,w203,w5,w3,w17,w247],[w203,w5,w3,w100,w17,w247],[w203,w5,w3,w204,w17,w78],[w7,w5,w100,w17,w247,w194],[w7,w5,w3,w100,w204,w213],[w7,w183,w3,w495,w17,w78,w213],[w8,w59,w211,w3,w17,w78,w213],[w59,w7,w5,w3,w248,w78,w213],[w370,w59,w7,w5,w3,w78,w213],[w8,w3,w17,w496,w497,w78],[w8,w203,w360,w3,w17,w78,w213],[w185,w8,w210,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 362 [3264280692704129439,9165281568133701565,4286436301345782451,12772506656656048508,18061627467374595570,8970955213888229360,10312023430358124535,18379186843622033392,15011305784959229720,18234527330389423823,4546656361244327356,4592753463135269361,4971407864533840369,18242658497193578493,4107017984968977422,18433672517390754015,18248441795629342522,1224715151292375024,9066855521838776189,7815853658133578877,3312049821598534847,8482349513805070421,12818853670736163615,10329971176607430073,7290750687787224560,6590799248669740652,7812701877356781403,6583026216746113883,6578058875855992731,373221747742383963,11677552831475593743,17705022583414086430,17823940323461697312,13670443762926253889,12734448933158386141,2237732326604847573,14825205325115538868,6578929964408287938,13744892973376976031,17707506963307672042,3243383574885030705,9998197725720150107,12718036823138155373,1957733295235829201,9848436001699732347,1982067768179768091,4259197926509489324,2742318016432923]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w185,w7,w5,w3,w248,w78,w213],[w185,w8,w3,w369,w407,w78,w213],[w185,w8,w3,w407,w78,w213],[w203,w7,w5,w3,w17,w248,w78],[w8,w210,w211,w3,w17,w78,w213],[w8,w362,w203,w211,w3,w17,w213],[w8,w203,w211,w17,w78,w194],[w8,w203,w211,w3,w100,w17,w213],[w8,w210,w5,w3,w229,w78,w213],[w8,w203,w5,w17,w229,w78,w194],[w8,w203,w5,w3,w100,w229,w213],[w203,w5,w3,w365,w229,w78,w213],[w8,w203,w5,w229,w78,w194],[w8,w203,w5,w3,w363,w229,w213],[w8,w210,w253,w5,w3,w17,w213],[w8,w210,w203,w5,w17,w78,w194],[w8,w210,w203,w5,w3,w100,w213],[w366,w210,w203,w5,w3,w78,w213],[w8,w324,w210,w203,w5,w3,w213],[w8,w210,w253,w5,w3,w213],[w8,w210,w203,w5,w78,w194],[w8,w197,w203,w5,w17,w78],[w203,w5,w3,w17,w248,w78],[w8,w203,w5,w3,w100,w369,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 278 [1954154254494800708,17419343774544003512,17415625639020574784,15050827578766122855,13375422595214594294,8970282017069206432,16098115835802659500,17856508575056052656,934435142787078925,9153830914751574239,17441595088781952508,13560010407608798232,16105423808038375327,4818695986291535970,16075086449298314239,2751124106000715874,16121808880013606397,1135183926601171554,14920409012273895920,18143808837085200891,13793447912964830765,5491627324977648637,10313788571889216427,5056968021599813883,6209885787741190671,2869214377007276767,17559430453848419197,10821574621130610221,18378984062503070635,16284487800298807280,14951283355278178575,2279085360762716403,7124620230237082690,2449694249974735097,2243341473450879503,16086298282036338930,3529241969997778226,17359108266990039287,9002967444800726832,17298061578126422256,3133516173115438637,6613023619711496432,6871303557310766939,33926543804]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w370,w7,w5,w17,w78,w194],[w8,w7,w300,w17,w78,w194],[w7,w3,w17,w248,w407,w78,w213],[w498,w7,w5,w3,w17,w248,w213],[w7,w3,w17,w248,w367,w78,w213],[w7,w5,w3,w100,w17,w248,w213],[w368,w7,w5,w3,w17,w248,w213],[w394,w8,w3,w17,w407,w78,w213],[w394,w498,w8,w5,w3,w17,w213],[w394,w8,w5,w3,w100,w17,w213],[w7,w3,w499,w17,w78,w213],[w370,w7,w371,w3,w17,w78,w213],[w59,w7,w183,w3,w268,w100,w213],[w7,w183,w3,w500,w17,w78,w213],[w270,w7,w183,w3,w17,w78,w213],[w7,w183,w3,w268,w100,w17,w213],[w7,w183,w3,w17,w78,w213,w271],[w7,w183,w3,w501,w17,w78,w213],[w394,w7,w183,w3,w17,w78,w213],[w7,w183,w274,w17,w78,w213],[w210,w7,w183,w3,w78,w213],[w393,w7,w183,w17,w78,w213,w194],[w251,w393,w7,w183,w17,w78,w213],[w59,w203,w183,w3,w17,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 213 [38293307299720171,6738529897172196157,2449995582972592130,17008721544375664824,15890980564472949771,2238267072008669122,13767430590010621115,13887802586874056187,12714470740288321247,17497810270497276411,1951138431543006765,16099131907548855564,12804490967822024193,14393706451597967025,12736126697767883191,17923039590055195057,13505595652640077357,2572486933116325552,13524339967956583113,13275205132908069820,12948746958298396371,12358074961838849459,17398213833342537131,859087115167419724,11921836411724887935,3312135703126525135,103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w59,w7,w183,w17,w78,w250,w194],[w59,w7,w183,w3,w100,w213,w250],[w203,w7,w183,w3,w17,w78,w250],[w203,w183,w3,w17,w78,w213,w250],[w203,w183,w3,w17,w78,w250],[w339,w7,w183,w3,w17,w78,w250],[w376,w183,w3,w17,w78,w213,w250],[w209,w183,w3,w17,w78,w213,w250],[w7,w502,w183,w3,w17,w78,w250],[w384,w7,w183,w3,w17,w78,w250],[w7,w183,w3,w17,w78,w250,w194],[w7,w183,w17,w78,w213,w250,w194],[w7,w183,w17,w78,w250,w194],[w251,w7,w183,w17,w78,w213,w250],[w381,w7,w183,w3,w17,w78,w250],[w7,w183,w3,w100,w17,w213,w250],[w7,w183,w3,w100,w213,w250],[w375,w7,w183,w3,w17,w213,w250],[w7,w183,w3,w369,w78,w213,w250],[w7,w183,w3,w369,w78,w250],[w267,w7,w183,w3,w78,w213,w250],[w7,w183,w3,w379,w78,w213,w250],[w410,w7,w183,w3,w17,w78,w213],[w208,w203,w183,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 239 [7709531218097731066,12617844201131584284,14344492212483710886,17712492339113444346,8277553640422723380,589407995103227389,14088067948030821087,411436228361319363,17599865230979970288,4715176567984541578,4583240078230550955,16071851171513374452,11149170918309936002,4340549718969809850,15761138008824753648,10583400910363930500,12264695633530567920,12646608920991104863,6904568615383150073,10583189804113311167,16127943950775954933,16107349454822766738,17343570864866456210,18117841381931079981,16500538042141902953,10701361864736730940,12370114039712299867,4578742240821901595,17358068793023742964,16117531623752196381,4605773736252928146,17599974622056104948,17342428688149756268,14606545572761284540,13029171788141732803,777632069595295978,18206871253508330207,1655549080370600634,456037606111]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w208,w376,w183,w3,w17,w78,w213],[w208,w7,w183,w17,w78,w213,w194],[w208,w251,w7,w183,w17,w78,w213],[w208,w7,w183,w3,w100,w213],[w208,w267,w7,w183,w3,w78,w213],[w59,w7,w183,w262,w17,w78,w213],[w263,w59,w203,w183,w3,w17,w78],[w384,w263,w59,w7,w3,w17,w78],[w263,w59,w7,w183,w17,w78,w194],[w263,w59,w7,w183,w3,w100,w213],[w263,w7,w183,w262,w17,w78,w213],[w7,w183,w262,w17,w78,w213],[w263,w413,w7,w183,w17,w78,w213],[w263,w7,w183,w3,w17,w383,w213],[w263,w382,w7,w183,w3,w17,w213],[w263,w203,w7,w183,w3,w17,w78],[w339,w263,w7,w183,w3,w17,w78],[w263,w7,w502,w183,w3,w17,w78],[w384,w263,w7,w183,w3,w17,w78],[w384,w263,w7,w3,w17,w78],[w263,w7,w183,w3,w17,w78,w194],[w263,w7,w183,w17,w78,w213,w194],[w263,w7,w183,w17,w78,w194],[w251,w263,w7,w183,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 163 [3313364051162953647,13304441493888299098,15478909163814329850,17772013007963159222,3312295132495851805,17988185296683913098,11736268676065634861,3311284944122900235,2160218050401681354,9489306713713729377,12913930153979934079,9273953626412134883,4692176314075882207,15361628729860701243,11816247802793692662,11736331132497535711,12434916717181661373,4254840816489652027,12889035756628996313,3313030101344769237,11814827346303332107,2159391219392196480,6281941757369273682,12685247191739993357,18420530666528255472,13487712105197673261,12889244056882364612,16072271682213719549,13747246105784873410,208]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w381,w263,w7,w183,w3,w17,w78],[w263,w7,w183,w3,w100,w17,w213],[w375,w263,w7,w183,w3,w17,w213],[w263,w7,w183,w3,w17,w213,w388],[w386,w263,w7,w183,w3,w17,w213],[w59,w7,w183,w252,w17,w78,w213],[w59,w203,w7,w183,w17,w78,w194],[w203,w209,w183,w3,w17,w78,w213],[w59,w203,w264,w3,w17,w78,w213],[w206,w59,w203,w3,w17,w78,w213],[w59,w203,w183,w252,w17,w78,w213],[w254,w59,w203,w183,w17,w78,w213],[w59,w203,w183,w3,w229,w78,w213],[w210,w59,w203,w183,w3,w78,w213],[w59,w203,w183,w3,w17,w374,w213],[w253,w59,w203,w183,w3,w17,w213],[w59,w203,w183,w3,w17,w78,w194],[w59,w203,w183,w17,w78,w213,w194],[w59,w203,w183,w17,w78,w194],[w251,w59,w203,w183,w17,w78,w213],[w381,w59,w203,w183,w3,w17,w78],[w59,w203,w183,w3,w100,w17,w213],[w59,w203,w183,w3,w100,w213],[w375,w59,w203,w183,w3,w17,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 234 [16874417960507101944,3312031247288219832,11815290352509509099,12733223718017020095,4692184768237646586,17902617265350323979,2025678771745667885,3183476025975322927,14041967442682560408,17980272828198170100,4681706079394692141,12406847163845442217,18190847225745883871,4601603482890234925,10192454700153712124,11417433882599874808,3314043189025700127,8277365375177592589,17920336250380496383,17497293644902369325,15931534250030873901,13681390156336710367,16073893662795050490,13962745298865419730,9020130434144506609,16076808530019537631,13963624908202935714,16107138558422343553,3311503482001682898,3312243309943119773,3311323491995934653,17357681392692158445,16347853539447594873,3314103454359143412,16347935547620253534,17491868302501404567,17972227811992008992,10013137388588314578,1050481905393640159,18429538830630240991,17415899210779954733,17857581063773359936,15960244663544180013,71263719108088847]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w59,w203,w183,w3,w17,w213,w388],[w386,w59,w203,w183,w3,w17,w213],[w339,w59,w7,w183,w17,w78,w194],[w59,w183,w3,w17,w426,w78,w213],[w376,w59,w183,w17,w78,w213,w194],[w251,w376,w59,w183,w17,w78,w213],[w503,w59,w183,w3,w17,w78,w213],[w59,w7,w183,w377,w17,w78,w213],[w59,w7,w17,w78,w504,w194],[w59,w378,w183,w3,w17,w78,w213],[w384,w59,w7,w3,w100,w17,w213],[w216,w7,w183,w3,w17,w78,w213],[w59,w257,w183,w3,w17,w78,w213],[w59,w7,w258,w3,w17,w78,w213],[w59,w7,w183,w3,w100,w213,w194],[w267,w59,w7,w183,w3,w78,w194],[w200,w7,w183,w17,w78,w213,w194],[w216,w7,w183,w17,w78,w213,w194],[w59,w257,w183,w17,w78,w213,w194],[w260,w59,w183,w17,w78,w213,w194],[w59,w7,w258,w17,w78,w213,w194],[w301,w59,w7,w17,w78,w213,w194],[w59,w7,w183,w100,w17,w213,w194],[w59,w7,w183,w100,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 203 [15194935104648728459,13309068782692347384,14136581648552001992,3313593091296967370,17785523357258198862,14127523937560682464,17802505794881072632,14898107813245894627,59830873040482494,14276380024912343248,13895224237486035437,17960634395455885869,13528752492654844673,11218250708507656947,9430268497006224095,16087735219846327806,14856801031809727970,15952064279233093403,832084299347877771,17354753039913768831,4120217239584501293,4319219082470880059,3399652314454148083,16126047878940324911,4531429622992991634,5705482587397149407,14407823826517095135,3314001573426623032,8731901135541440461,4475500447038091999,10583187742360857692,13962791219638185464,17090588646001800645,1027648590912353327,6655318546695838940,2158932723248264239,97]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w375,w59,w7,w183,w17,w213,w194],[w59,w7,w183,w369,w78,w213,w194],[w267,w59,w7,w183,w78,w213,w194],[w267,w59,w7,w183,w78,w194],[w59,w7,w183,w225,w78,w213,w194],[w380,w59,w7,w183,w78,w213,w194],[w59,w7,w183,w17,w213,w194,w388],[w386,w59,w7,w183,w17,w213,w194],[w59,w7,w183,w17,w261,w213,w194],[w285,w59,w7,w183,w17,w213,w194],[w251,w59,w7,w183,w100,w17,w213],[w251,w59,w7,w183,w100,w213],[w251,w59,w7,w183,w369,w78,w213],[w251,w267,w59,w7,w183,w78,w213],[w251,w386,w59,w7,w183,w17,w213],[w7,w266,w183,w3,w17,w78,w213],[w381,w59,w7,w183,w3,w100,w213],[w267,w381,w59,w7,w183,w3,w78],[w59,w7,w295,w183,w3,w78,w213],[w7,w295,w183,w3,w78,w213],[w339,w203,w183,w3,w17,w78,w213],[w203,w7,w183,w252,w17,w78,w213],[w7,w183,w252,w17,w78,w213],[w254,w203,w7,w183,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 201 [18243502372082013231,14136532303388331835,15901979357537578481,6648037489635095599,14276161088662060828,3310642909701923277,3428075512675821807,16089125010184027129,13097258661987611776,940739894869306867,14136602539117179615,3312148333974510833,9200630777190211469,3513616783174129967,17595422104450425567,16134477656631795500,4480505477321699778,16107156285385595931,18360825934135748113,1144187950479892460,16132173286675983870,17643694108640673696,3313015313506652132,10236647803793120415,279219583857849373,16134977100579880434,10960882974907037666,6884739291911864078,1170370697762909695,12089279522849472351,4827230996032142840,61884067342400315,16131010145521711931,14268493830447936529,15003838]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w203,w7,w183,w3,w229,w78,w213],[w210,w203,w7,w183,w3,w78,w213],[w203,w7,w183,w17,w78,w213,w194],[w203,w7,w183,w17,w78,w194],[w251,w203,w7,w183,w17,w78,w213],[w203,w7,w183,w3,w369,w17,w78],[w392,w203,w7,w183,w3,w17,w78],[w339,w7,w183,w17,w78,w213,w194],[w339,w7,w183,w17,w78,w194],[w339,w251,w7,w183,w17,w78,w213],[w339,w7,w183,w3,w369,w17,w78],[w339,w392,w7,w183,w3,w17,w78],[w384,w7,w502,w3,w17,w78,w213],[w7,w502,w183,w377,w17,w78,w213],[w7,w183,w377,w17,w78,w213],[w390,w7,w502,w183,w3,w78,w213],[w390,w7,w183,w3,w78,w213],[w7,w502,w183,w17,w78,w213,w194],[w384,w7,w183,w17,w78,w213,w194],[w7,w258,w3,w17,w78,w213],[w7,w258,w183,w17,w78,w213,w194],[w7,w258,w17,w78,w213,w194],[w301,w7,w17,w78,w213,w194],[w7,w183,w100,w17,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 267 [1287991610398999519,279029929028369911,11581010699722863830,13827441458014248732,9273120281021373445,13259687476415446522,14104797991823146432,4268136170437980989,14181706042089260079,17990820223940620478,13096428158654876512,13261706207674698563,4824397226345476912,13395099132305816540,13261894569567456915,4265765417891413491,17008700512521673483,279100851107182603,1048175281895054841,10066422551747202013,3318005723466805469,12732730237645737920,12731870685789606622,809252701877612723,4308761004577975307,12749333220435962910,17709778262181146848,3814746036455067709,12732714901661760267,13740692129230013232,13098102418273710270,13177188185662340800,811479366054899888,13547917343926913821,9637950273800290480,62390213660]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w375,w7,w183,w17,w213,w194],[w7,w183,w369,w17,w78,w213,w194],[w392,w7,w183,w17,w78,w213,w194],[w7,w183,w225,w17,w78,w213,w194],[w7,w183,w17,w213,w194,w388],[w386,w7,w183,w17,w213,w194],[w7,w183,w17,w261,w213,w194],[w285,w7,w183,w17,w213,w194],[w251,w7,w183,w369,w17,w78,w213],[w251,w392,w7,w183,w17,w78,w213],[w7,w183,w17,w293,w78,w213],[w392,w7,w183,w3,w100,w213],[w7,w396,w3,w268,w17,w78,w213],[w505,w393,w7,w3,w17,w78,w213],[w393,w7,w5,w3,w268,w100,w213],[w7,w401,w3,w268,w17,w78,w213],[w263,w203,w5,w3,w268,w17,w78],[w505,w263,w7,w3,w17,w78,w213],[w270,w263,w7,w5,w3,w17,w78],[w263,w7,w5,w3,w268,w100,w213],[w59,w211,w3,w268,w17,w78,w213],[w505,w59,w203,w3,w17,w78,w213],[w59,w203,w5,w3,w268,w100,w213],[w505,w59,w7,w3,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 261 [6336827198337190667,14231105836944186588,3425000625023950478,16071428885892219065,2111375139588324611,14037371832644721693,16192801251207857602,13967741590564449520,3389861352876064205,12948888873601831673,16085462636191333821,818630765047758339,3173643470845818415,1012050081661905964,16144027093011471645,14251323016449601712,17050823630381102293,3593850559706036235,6691182594277717243,809306016224861184,10055325335353472216,2159123677434178925,15831520142338788275,16121599712247472374,2246660761904346161,18139569117545680307,4463074771385443853,7891920134354747153,5977736126098694075,10084363505028568031,1006493224278496223,267909267139148774,10085168298057390256,1042323688889646607,14519088]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w270,w59,w7,w5,w3,w100,w213],[w59,w7,w3,w268,w407,w78,w213],[w59,w7,w300,w3,w268,w78,w213],[w263,w7,w506,w3,w17,w78,w213],[w59,w203,w506,w3,w17,w78,w213],[w59,w203,w5,w3,w17,w78,w271],[w59,w7,w5,w3,w100,w213,w271],[w272,w7,w401,w3,w17,w78,w213],[w272,w263,w203,w5,w3,w17,w78],[w272,w263,w7,w5,w3,w100,w213],[w272,w59,w211,w3,w17,w78,w213],[w272,w59,w203,w5,w3,w100,w213],[w507,w59,w7,w5,w3,w78,w213],[w272,w59,w7,w300,w3,w78,w213],[w394,w7,w5,w3,w17,w78,w250],[w394,w59,w3,w17,w78,w213,w395],[w394,w59,w5,w17,w78,w213,w194],[w251,w394,w59,w5,w17,w78,w213],[w394,w59,w5,w3,w100,w213],[w7,w396,w3,w17,w78,w213,w250],[w59,w7,w396,w17,w78,w213,w194],[w251,w59,w7,w396,w17,w78,w213],[w59,w7,w5,w274,w100,w213],[w210,w7,w5,w3,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 197 [4701183781135561307,17445780905279362015,6705221499290958630,46178654483493088,12852054192830354399,2855631781381619189,13764058671316012219,16112739116182680057,8975060188402924563,9582867538101800763,11238089803592621979,5439807251919273487,1986565024711342875,1431877484242465403,13041282394315968191,15110056913207888974,4908354848706312378,12322479677496045227,4467513349579209643,1235076785987386130,8844985879869733731,12347563593881594795,16117103197959975927,16087678871204966947,13030740748118782080,315882]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w47,w210,w59,w5,w3,w78,w213],[w210,w59,w7,w9,w3,w78,w213],[w58,w210,w59,w7,w3,w78,w213],[w210,w59,w7,w3,w78,w213,w395],[w508,w210,w59,w7,w3,w78,w213],[w210,w59,w7,w5,w78,w213,w194],[w251,w210,w59,w7,w5,w78,w213],[w352,w7,w5,w3,w17,w78,w213],[w393,w7,w5,w17,w78,w250,w194],[w251,w393,w7,w5,w17,w78,w250],[w352,w7,w5,w3,w17,w78,w250],[w352,w7,w5,w3,w17,w78],[w393,w5,w2,w3,w17,w78,w250],[w47,w393,w5,w3,w17,w78,w250],[w393,w209,w5,w3,w17,w78,w250],[w393,w7,w5,w3,w68,w78,w250],[w393,w59,w7,w17,w78,w395,w194],[w263,w59,w7,w5,w17,w78,w194],[w372,w59,w7,w5,w17,w78,w213],[w59,w373,w7,w5,w17,w78,w213],[w7,w5,w274,w100,w17,w213],[w7,w401,w3,w17,w78,w213,w250],[w263,w7,w5,w17,w78,w250,w194],[w59,w7,w5,w252,w17,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 172 [18432179804510467084,17446940842894045757,14150941117181131872,7240969262015965983,13493203728056891551,17808322598705343484,11611370191132000829,16072616048925105021,12371305172888443171,16116990043683158111,5977736052767324963,2160227723499187021,4598806272662273252,14131729654874419128,17856249015977244624,18380279716212105171,868616651104312457,3314565816412986400,17349399445835615303,11374926592217289277,13390813412208140203,13091979225165119981,1963907949621119845,2584903849400810992,9740712391200527945,36682778]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w59,w211,w3,w17,w78,w213,w250],[w256,w59,w5,w3,w17,w78,w213],[w59,w203,w5,w17,w78,w250,w194],[w251,w59,w203,w5,w17,w78,w250],[w59,w203,w5,w3,w100,w213,w250],[w203,w5,w183,w3,w17,w78,w250],[w509,w203,w5,w3,w17,w78,w250],[w403,w59,w203,w3,w17,w78,w250],[w59,w203,w211,w3,w17,w78,w250],[w404,w59,w203,w3,w17,w78,w250],[w59,w203,w5,w252,w17,w78,w250],[w254,w59,w203,w5,w17,w78,w250],[w59,w203,w5,w3,w229,w78,w250],[w210,w59,w203,w5,w3,w78,w250],[w59,w203,w5,w3,w17,w374,w250],[w253,w59,w203,w5,w3,w17,w250],[w256,w59,w203,w5,w3,w17,w78],[w256,w59,w5,w3,w17,w78,w250],[w59,w203,w5,w3,w68,w78,w250],[w64,w59,w203,w5,w3,w78,w250],[w59,w203,w5,w3,w17,w402,w250],[w92,w59,w203,w5,w3,w17,w250],[w59,w203,w5,w3,w100,w17,w250],[w59,w203,w5,w3,w100,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 138 [17416321217433826923,17452538863069186682,3737780149053632483,13100790322843773429,18311481319822188389,4567562566135415613,18060347071212237811,8061757730762842397,17778641449050652145,16137310051799913277,14352398072793768003,3764431236883496442,6070283674861192159,2237197355415663327,12385811567552194524,13555663620703027935,13453171138739318266,4048171051899870978,17889388037082988026,16083475904697596609,16106066308178618675,9430443284511193667,16094558417640617652,16221394867138197106,17527436225122415583,17673214846921950175,4890876145217553469,2298029862940851703,7848444]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w375,w59,w203,w5,w3,w17,w250],[w59,w203,w5,w3,w17,w78,w250],[w59,w406,w3,w17,w78,w213,w250],[w376,w59,w5,w17,w78,w250,w194],[w59,w264,w3,w17,w78,w213,w250],[w59,w209,w5,w17,w78,w250,w194],[w59,w209,w5,w3,w100,w213,w250],[w59,w257,w5,w3,w17,w78,w250],[w59,w7,w5,w3,w100,w250,w194],[w59,w7,w5,w100,w213,w250,w194],[w59,w7,w5,w369,w78,w250,w194],[w267,w59,w7,w5,w78,w250,w194],[w7,w5,w183,w17,w78,w250,w194],[w509,w7,w5,w17,w78,w250,w194],[w403,w59,w7,w17,w78,w250,w194],[w200,w7,w5,w17,w78,w250,w194],[w216,w7,w5,w17,w78,w250,w194],[w59,w5,w2,w17,w78,w250,w194],[w47,w59,w5,w17,w78,w250,w194],[w59,w257,w5,w17,w78,w250,w194],[w260,w59,w5,w17,w78,w250,w194],[w59,w7,w5,w68,w78,w250,w194],[w64,w59,w7,w5,w78,w250,w194],[w59,w7,w5,w17,w402,w250,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 174 [12402809398717381663,4463898727790403428,4464951999219740499,12091906880282288098,2683571219152059894,11223517088916552367,13883382850787693535,17486124931485089267,2689738736654042429,3405633911696429791,13565049843795063234,17893891085635638239,10583359334818747709,6043780110040286370,13183932900294308027,13676248374564665356,12489571985424089286,11593740920314379357,16110497157186228959,17393991403736981331,17538107027387000381,9380872463701722685,7196712992526470090,14939529623920046214,3154163937986810363,17527801048081928927,2463295214114962129,4466761049427174367,16106389451997050950,35171]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w92,w59,w7,w5,w17,w250,w194],[w59,w7,w236,w17,w78,w250,w194],[w289,w59,w7,w17,w78,w250,w194],[w59,w7,w5,w100,w17,w250,w194],[w59,w7,w5,w100,w250,w194],[w375,w59,w7,w5,w17,w250,w194],[w59,w7,w5,w379,w78,w250,w194],[w59,w7,w5,w225,w78,w250,w194],[w380,w59,w7,w5,w78,w250,w194],[w59,w7,w5,w17,w261,w250,w194],[w285,w59,w7,w5,w17,w250,w194],[w59,w7,w5,w17,w78,w250,w194],[w251,w59,w7,w5,w100,w213,w250],[w251,w59,w7,w5,w369,w78,w250],[w381,w59,w7,w5,w3,w100,w250],[w59,w7,w3,w407,w78,w213,w250],[w353,w59,w7,w5,w3,w78,w213],[w7,w5,w183,w3,w369,w78,w250],[w59,w5,w2,w3,w369,w78,w250],[w47,w59,w5,w3,w369,w78,w250],[w353,w59,w7,w5,w3,w78,w250],[w59,w7,w300,w3,w78,w213,w250],[w59,w7,w3,w312,w78,w213,w250],[w203,w7,w211,w3,w17,w78,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 176 [14421353710208545327,1006761279301607309,16117366978219597716,15952839617991657106,17790335163234852341,12674253323125014499,6043780090500731382,16133369408766981564,1018647374544957539,8520232354298614751,14826098668657832495,1018655071136005629,18207810245353235423,13599827218852360163,48293708260471775,14284838376946361311,14617824722488250927,5529519488369646635,10583203204210765581,4565730994680798382,12353177367967825347,17073760961193323457,2827686784998005755,2518391022992118751,1966794571235602095,18134673559202869199,17923273043414480011,12363856473038473773,1819999985482]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w210,w203,w7,w5,w3,w78,w250],[w203,w211,w3,w17,w78,w250],[w203,w5,w3,w229,w78,w250],[w210,w203,w5,w3,w78,w250],[w253,w203,w5,w3,w17,w250],[w256,w203,w5,w3,w17,w78],[w203,w5,w3,w100,w17,w250],[w7,w5,w100,w17,w250,w194],[w59,w410,w5,w3,w100,w213],[w263,w7,w411,w3,w17,w78,w213],[w59,w203,w411,w3,w17,w78,w213],[w59,w7,w411,w17,w78,w213,w194],[w251,w59,w7,w411,w17,w78,w213],[w47,w59,w5,w3,w510,w78,w213],[w208,w7,w401,w3,w17,w78,w213],[w208,w263,w7,w5,w17,w78,w194],[w208,w251,w263,w7,w5,w17,w78],[w263,w352,w7,w5,w3,w17,w78],[w208,w263,w7,w401,w3,w17,w78],[w208,w263,w412,w7,w3,w17,w78],[w208,w263,w7,w5,w262,w17,w78],[w208,w263,w413,w7,w5,w17,w78],[w208,w59,w211,w3,w17,w78,w213],[w208,w59,w203,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 300 [8983021770761183084,4368745406933936074,7055452227323521852,8057193502287249846,13618266709492067179,14297537264918906556,12350747106451132006,15913107255532705451,14105527705599848679,12907068435057239747,13165726346459657834,3980601570226566581,458072195166658570,6982186911282171552,1034471558358365622,7739073895837166699,6590837027090750299,7812720177465498459,17358476213754262063,6560587963314367715,2453999367155813211,5430034154147024475,12347563594896616363,13382933070279482139,13503669285108447926,464960436621360138,810920009975827344,15886234326191173835,2158597459113527055,8232008870450215876,2584933411236246495,12051062453987655880,912908867606377439,8349628895200900063,18263186159624384714,8349510185664694077,304968507730640382,9502567992058553055,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w208,w59,w203,w5,w3,w100,w213],[w208,w59,w406,w3,w17,w78,w213],[w208,w59,w7,w5,w100,w213,w194],[w208,w267,w59,w7,w5,w78,w194],[w208,w251,w59,w7,w5,w100,w213],[w208,w59,w7,w300,w3,w78,w213],[w59,w7,w401,w262,w17,w78,w213],[w413,w59,w7,w401,w17,w78,w213],[w263,w59,w7,w401,w17,w78,w194],[w59,w7,w401,w3,w17,w78,w194],[w59,w7,w401,w17,w78,w213,w194],[w59,w7,w401,w17,w78,w194],[w251,w59,w7,w401,w17,w78,w213],[w381,w59,w7,w401,w3,w17,w78],[w382,w59,w7,w5,w262,w17,w213],[w59,w203,w5,w262,w17,w78],[w59,w7,w5,w262,w100,w17,w213],[w59,w7,w5,w262,w100,w213],[w263,w59,w7,w5,w252,w17,w78],[w58,w263,w59,w203,w3,w17,w78],[w85,w263,w59,w203,w5,w3,w17],[w263,w59,w203,w5,w3,w100],[w339,w403,w263,w7,w3,w17,w78],[w263,w59,w7,w17,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 248 [3311759945870085963,17402999638079200106,5353304070954100797,6591631522805870838,7517597635661824991,7253380662180698204,4467489159985991183,1207044131169351256,17348936434956727263,14991372499301045053,13996942117631881392,1761997152968576013,854571665215208294,12989664509867978928,17469296094834773696,15304998134242074406,9502330079116393692,1106944592663526857,3310357777444883911,268424731471121626,4265866583542031152,9502443610863363899,4464870008520832891,2223498361349043912,17762109963502050139,9502590214173341757,16073276366576926653,1045924987191477170,16138717387948113395,13555664658025873555,16072898161143146937,18099520223856475042,5095455277092399974,54287030405529724]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w263,w59,w257,w5,w3,w17,w78],[w263,w59,w7,w5,w3,w100,w194],[w508,w263,w59,w7,w17,w78,w194],[w263,w59,w7,w5,w17,w194,w388],[w386,w263,w59,w7,w5,w17,w194],[w263,w412,w59,w7,w17,w78,w194],[w263,w59,w7,w5,w17,w383,w194],[w263,w382,w59,w7,w5,w17,w194],[w263,w59,w373,w7,w5,w17,w78],[w59,w373,w7,w5,w17,w78,w194],[w263,w7,w5,w183,w17,w78,w194],[w509,w263,w7,w5,w17,w78,w194],[w403,w263,w59,w7,w17,w78,w194],[w403,w263,w7,w17,w78,w194],[w263,w200,w7,w5,w17,w78,w194],[w263,w216,w7,w5,w17,w78,w194],[w263,w59,w5,w2,w17,w78,w194],[w47,w263,w59,w5,w17,w78,w194],[w263,w59,w257,w5,w17,w78,w194],[w260,w263,w59,w5,w17,w78,w194],[w263,w59,w7,w5,w68,w78,w194],[w64,w263,w59,w7,w5,w78,w194],[w263,w59,w7,w5,w17,w402,w194],[w92,w263,w59,w7,w5,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 163 [2157949758024007152,12889287006451130293,17802646710279749833,4668459162508987642,18104698800467461723,10537847035949610092,3314283167984825055,13929432702946594747,17366074457057090861,18078257094569126205,17348085202555544695,16197691805432417352,1084255701840741104,14050157075899936973,16937063197855440875,12889034167269426143,11042246605395522813,10215303254002799583,9502349787475448799,15853846701381871064,875421444750573492,12738687998510076895,16107311619375231663,17932360631105485715,4211894589]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w263,w59,w7,w236,w17,w78,w194],[w289,w263,w59,w7,w17,w78,w194],[w263,w59,w7,w5,w100,w17,w194],[w263,w59,w7,w5,w100,w194],[w375,w263,w59,w7,w5,w17,w194],[w263,w59,w7,w5,w225,w78,w194],[w380,w263,w59,w7,w5,w78,w194],[w263,w59,w7,w5,w17,w261,w194],[w285,w263,w59,w7,w5,w17,w194],[w47,w263,w59,w5,w3,w369,w78],[w263,w59,w7,w9,w3,w369,w78],[w58,w263,w59,w7,w3,w369,w78],[w7,w401,w17,w78,w194],[w7,w5,w262,w100,w17,w213],[w339,w263,w7,w5,w3,w17,w402],[w339,w375,w263,w7,w5,w3,w17],[w45,w263,w7,w5,w3,w100,w213],[w263,w7,w5,w3,w100,w17,w194],[w373,w7,w5,w17,w78,w194],[w263,w7,w5,w17,w402,w194],[w92,w263,w7,w5,w17,w194],[w263,w7,w236,w17,w78,w194],[w289,w263,w7,w17,w78,w194],[w263,w7,w5,w100,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 329 [4665909394435989376,18171985095449224159,16085237145207626541,13741290751728664145,15923428823433983590,14568571285746425595,14501027548721812447,5349713122080848891,18102849760214847227,482095328979690463,12872377751598284274,17636198791054566623,18157320661991640176,14042045363914187743,8295056428144378609,2159682932529058271,5978708684709289924,5603006476816489995,6776679655234647260,12819474546837276252,15698039630433213885,13669201957195732409,12859847708486141373,14673817662310291917,17883737409354905010,4463268782220895517,15970854907939589066,14361772577539890675,18348754898930432457,795743538982499869,923502634475685900,3390308974685374287,4398958679529473724,10101517252572269580,8426455358127517896,17348086269041446139,13892776918384351805,14537831546759205104,17345004637382889696,11295859374152420177,1080966718140566575,17714099691657843197,2158866704545872445,795837710242635106,4464863974027647846,4464950611577076714,12360861797626]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w375,w263,w7,w5,w17,w194],[w263,w7,w5,w225,w17,w78,w194],[w263,w7,w5,w17,w261,w194],[w285,w263,w7,w5,w17,w194],[w210,w209,w7,w5,w3,w78,w213],[w203,w209,w7,w5,w17,w78,w194],[w339,w59,w211,w3,w17,w78,w213],[w339,w59,w203,w5,w17,w78,w194],[w59,w7,w211,w252,w17,w78,w213],[w254,w59,w7,w211,w17,w78,w213],[w210,w59,w7,w211,w3,w78,w213],[w59,w203,w7,w211,w17,w78,w194],[w59,w7,w211,w17,w78,w213,w194],[w59,w7,w211,w17,w78,w194],[w251,w59,w7,w211,w17,w78,w213],[w59,w7,w5,w252,w229,w78,w213],[w210,w59,w7,w5,w252,w78,w213],[w254,w210,w59,w7,w5,w78,w213],[w59,w203,w7,w5,w229,w78,w194],[w404,w210,w59,w7,w3,w78,w213],[w210,w59,w203,w7,w5,w78,w194],[w59,w203,w7,w17,w78,w395,w194],[w59,w209,w5,w252,w17,w78,w213],[w210,w59,w209,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 291 [15692454923806205516,7052463457019060780,7710702818580887219,1012127169344543948,6758845090585444556,14255529910967729147,14112532750352043228,14754271624846689017,702771276829545676,2158866694040574400,13021266473956367714,6630059373544257460,4907476964478762488,4680282208332853755,1097539079688438800,12818285879026503603,927086350475756479,17351737856985087476,8141879978181278525,7184115111538176947,15875104795899715387,13262116705242497974,13448787245817443251,1025519871414482611,7058863749383076813,14343959711747661020,4467487510181953469,279218090359406912,9034288974154441205,14251742657959296321,15204086763187319620,9240808864804975121,864972691796702175,3311055507527606044,4463743167834901036,16098066013392620395,2067658690]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w59,w203,w209,w5,w17,w78,w194],[w59,w203,w209,w5,w3,w100,w213],[w210,w209,w5,w3,w78,w213],[w203,w209,w264,w3,w17,w78,w213],[w203,w209,w5,w17,w78,w194],[w203,w209,w5,w3,w100,w213],[w59,w211,w3,w252,w17,w78,w213],[w59,w211,w252,w17,w78,w213],[w254,w59,w211,w17,w78,w213],[w210,w59,w211,w3,w78,w213],[w59,w203,w211,w3,w17,w78,w194],[w59,w203,w211,w17,w78,w194],[w59,w203,w211,w3,w100,w213],[w59,w211,w3,w17,w78,w213,w194],[w59,w211,w3,w17,w78,w194],[w59,w211,w17,w78,w213,w194],[w59,w211,w17,w78,w194],[w251,w59,w211,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 492 [16080203943701770758,3907871230682056627,13097276181095953375,17850213296753970021,17992970796342783808,13237921585082108733,13167635489800747879,16621446978618850518,843263493006720161,7359557478236595840,453838142776718303,12748001920236106719,13095539588378659493,12869239041452350981,6983031862208885221,7737436735939181435,17705258406059958124,2281773034767108925,2007826133768001201,8965378428013633339,13161711444639855546,18103904051253350902,882142260180141627,2284165936129897446,6982468677746973793,1953344095869865979,17777892320816782806,2035060605759972157,14564187937880327135,16094758906705127367,16073893664282493635,16094851070940804291,4268123321674411635,16072895999302646698,12825361571560973251,13166122562757606902,7389349257095691766,10046057284794696671,3737824142536176607,18353258539184369519,13176935466540600381,1084835199956611304,5493812876122275316,14779524784186998262,14114247094455724847,12763069522256263356,4268122974001951667,12762984995129921244,2295775038084430691,6655441695536112561,3737815839279947323,13165726415114943986,7909411641430029235,14797822143869738814,2079654852830219622,15982655850153536476,12741773216263716348,13100345409475632230,15869343424813845718,14799342806796914012,4268054816003311196,6691288273940960710,14272464876836352287,16212877356604606597,486]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w381,w59,w211,w3,w17,w78],[w59,w211,w3,w100,w213],[w59,w5,w3,w252,w229,w78,w213],[w253,w59,w5,w3,w252,w17,w213],[w422,w59,w203,w3,w17,w78,w213],[w59,w203,w5,w3,w252,w100,w213],[w59,w5,w252,w229,w78,w213],[w253,w59,w5,w252,w17,w213],[w422,w59,w203,w252,w17,w78,w213],[w421,w59,w203,w5,w252,w17,w213],[w59,w203,w5,w252,w100,w213],[w254,w59,w203,w5,w100,w213],[w59,w203,w5,w3,w229,w78,w194],[w59,w203,w5,w229,w78,w194],[w58,w210,w59,w203,w3,w78,w213],[w85,w210,w59,w203,w5,w3,w213],[w210,w59,w203,w5,w3,w78,w194],[w210,w59,w203,w5,w78,w194],[w59,w203,w17,w78,w395,w194],[w45,w59,w203,w5,w3,w100,w213],[w289,w59,w203,w3,w17,w78,w213],[w59,w203,w5,w3,w225,w78,w213],[w216,w59,w203,w5,w3,w17,w78],[w197,w59,w203,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 430 [4268154859844025147,7930833874457781942,2225052591779330230,16083266821496212363,1984710345063362419,12806188622921304859,1108422833315362993,1089094845015777534,13599778560875618558,8903894471067891378,16099061410551549323,2237730165970107233,4463603084563437745,8490375245368709099,5461677487142443790,7871718963349306868,18218862277612189366,7767933581801979197,13673737089456262414,7737436717923114614,8956617761705481183,7871712839394898207,11330477353814512607,3582564987542827232,13745794619951985631,7738973457227839350,16139608928121045983,13636336406974851795,1048484826692676459,12840310533868915958,6580953085483605797,16139509555480192603,13678522764181269715,17946664357314938550,3310821027379907984,7333749964948138765,13185763388876967214,13118490869449414326,16126653472017109247,8205314400467153635,16095370240273125620,4465268588579108579,15136472445960654620,16081296504024670711,12746933203969635555,17766205708489980774,15194976553436347197,7188835082610136753,17358769444173897518,1009311971080515133,9351830208087569336,12742437323266642406,1294416405469728111,13094017390830744103,4259182376853616824,3099619149850652896,17559771018968186352,17488330142846415648,16140406279496523325,9736205151323205875,821588447]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w59,w203,w5,w3,w225,w78],[w197,w59,w5,w17,w78,w213,w194],[w197,w59,w5,w17,w78,w213],[w289,w59,w203,w17,w78,w213,w194],[w59,w203,w5,w225,w78,w213,w194],[w200,w59,w203,w5,w17,w78,w194],[w216,w59,w203,w5,w17,w78,w194],[w197,w59,w203,w5,w17,w78,w194],[w197,w59,w203,w5,w17,w78],[w197,w59,w5,w17,w78,w194],[w289,w59,w203,w17,w78,w194],[w59,w203,w5,w225,w17,w78,w194],[w59,w203,w5,w225,w78,w194],[w380,w59,w203,w5,w78,w194],[w59,w249,w5,w17,w78,w213],[w59,w203,w266,w5,w3,w17,w78],[w59,w203,w5,w17,w293,w78],[w59,w203,w5,w3,w100,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 473 [2373400556114939394,16408236180660989995,1090694910210858800,12747172885569789810,6661403433092658739,2251226628050924738,16126675854677963743,4464958937514245729,4495119976381013855,13165710781509873142,8530679690122671990,2241699704693630822,16148632778171170299,4557072378712833521,680570351402052365,17671900332283601183,4289663294653856829,17353459615722689247,16127176942974644029,4464106406370213363,16077296298568703868,8783109977061701315,350999630810444767,16082440017659579889,351117164092978180,468460109571313142,7383421117752005343,7363666549702880107,9797721413803115743,5617611313927633723,7480564686066152112,4268005291908214259,5618205685565337831,3313026049060861936,4277430351571434189,16393349055359543054,9803841586874748416,21937545646105567,16390605987579514355,7718648325978403249,126680675403036621,3678881497784119822,16085622284134637312,17445852307956937427,3604251073377177149,1503977647425141563,3924694623696319285,12949579711156008718,17441880839162390387,8337207187369638777,3310147801577321318,3895056448068205390,8519512731546237726,5618924628778841359,14420236498240113,12949667753427526582,1504050762971247411,12830556719305406328,13158211459344610742,16481405021789776056,1504197239977195952,16097994821010372281,107440148]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w59,w7,w511,w17,w78,w194],[w59,w3,w17,w426,w512,w78,w213],[w59,w3,w17,w426,w78,w213,w395],[w59,w5,w17,w426,w78,w213,w194],[w251,w59,w5,w17,w426,w78,w213],[w59,w5,w3,w17,w426,w213,w388],[w59,w406,w17,w78,w213,w194],[w251,w59,w406,w17,w78,w213],[w376,w59,w17,w78,w395,w194],[w513,w59,w7,w17,w78,w395,w194],[w513,w7,w17,w78,w395,w194],[w294,w59,w7,w17,w78,w395,w194],[w294,w59,w7,w3,w427,w78,w213],[w428,w294,w59,w7,w3,w78,w213],[w294,w59,w7,w3,w17,w514,w213],[w294,w515,w59,w7,w3,w17,w213],[w294,w59,w7,w3,w17,w78,w194],[w294,w59,w7,w17,w78,w213,w194],[w294,w59,w7,w17,w78,w194],[w251,w294,w59,w7,w17,w78,w213],[w381,w294,w59,w7,w3,w17,w78],[w294,w59,w7,w3,w100,w17,w213],[w375,w294,w59,w7,w3,w17,w213],[w294,w59,w7,w3,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 235 [12950285506776283996,12947852986340524211,13277753249508309827,17775965847701929907,11623216444933251405,13381056376678851855,4890684050398858737,3918386089020340079,18221018601218061939,13164926325660824093,9845235969465711462,15861180269396299323,13165908145105516139,16100647695220998627,7713734809852168930,851445040785968399,15050111522163330060,13962200872864763328,16123253862986272192,12974801591989288212,1088584480663387057,373531644972370868,16099078992468708411,13164264552303296020,3755430548555562438,18288492532765322091,1318975045525364592,16118940655596301276,16100640312490062372,5617718126768419876,13477834282447855474,5616464625118448411,266209]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w267,w294,w59,w7,w3,w78,w213],[w294,w7,w17,w78,w395,w194],[w294,w429,w7,w3,w17,w78,w213],[w294,w7,w3,w17,w514,w213],[w294,w515,w7,w3,w17,w213],[w294,w7,w3,w17,w78,w194],[w294,w7,w17,w78,w213,w194],[w294,w7,w17,w78,w194],[w251,w294,w7,w17,w78,w213],[w381,w294,w7,w3,w17,w78],[w294,w7,w3,w100,w17,w213],[w375,w294,w7,w3,w17,w213],[w59,w516,w17,w78,w395,w194],[w517,w59,w17,w78,w395,w194],[w59,w7,w369,w17,w78,w395,w194],[w59,w7,w369,w78,w395,w194],[w267,w59,w7,w78,w395,w194],[w200,w59,w7,w17,w78,w395,w194],[w200,w7,w17,w78,w395,w194],[w216,w59,w7,w17,w78,w395,w194],[w216,w7,w17,w78,w395,w194],[w59,w257,w17,w78,w395,w194],[w260,w59,w17,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 481 [13837575172273790892,1089059468172329905,14826062027594719437,14826061933004767437,13673154696666206413,3182948841876746674,3387252411161472365,12736656627977994683,6993513887592722865,15932571867585843423,868608748730309900,5978827035605120303,17354259103427071452,868592964472221618,877124457482489100,940140488446167822,7713658369286724620,868083177058208875,16072463114495069453,14826068435853691172,5616200770065821936,7740471896944271266,13100338949936590556,7713940150311894470,16130783207138130495,3437074245518015780,3182932232007368923,14631082944929450764,13740694413553503435,15479349943951405822,13312024905173031094,15963883108725138424,2007913960667028445,2047848111637736492,30118768394600672,13483721339906934891,14317179326100321203,9638756288787699389,991323766837269432,4484193710912858894,14335307205748723713,17353408266302288125,15346925317167767885,12741840337274347072,4268253896299827423,17710547184204624100,3457428404876079437,13773378760722149307,12692514896819912131,17357913328966651379,17055361367992507856,5617172767824891376,2895548734138891027,16085471719562993421,38057255904343348,17424951490757278523,13272050390129979344,16072849074229923516,3809829385085892660,17353411392278946745,9490549922139415117,11813192196431860664,11767330660150204991,4281581623398611003,14969877213952859166,65256909]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w59,w7,w427,w78,w395,w194],[w428,w59,w7,w78,w395,w194],[w59,w7,w225,w17,w78,w395,w194],[w59,w7,w225,w78,w395,w194],[w380,w59,w7,w78,w395,w194],[w251,w59,w7,w100,w17,w213,w395],[w59,w7,w295,w3,w78,w213,w395],[w216,w59,w7,w5,w3,w100,w213],[w301,w216,w7,w3,w17,w78,w213],[w216,w7,w5,w3,w100,w17,w213],[w59,w257,w5,w3,w100,w17,w213],[w59,w257,w5,w3,w100,w213],[w59,w257,w5,w3,w369,w78,w213],[w267,w59,w257,w5,w3,w78,w213],[w289,w59,w7,w3,w369,w78,w213],[w59,w7,w3,w407,w78,w213,w194],[w59,w7,w300,w3,w78,w213,w194],[w59,w7,w300,w3,w78,w194],[w226,w59,w5,w17,w78,w213,w194],[w59,w7,w408,w17,w78,w213,w194],[w216,w200,w7,w5,w17,w78,w213],[w200,w59,w7,w5,w100,w213,w194],[w267,w200,w59,w7,w5,w78,w194],[w226,w200,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 310 [17297696908243594091,15869379124137804109,1151616233911356892,13897476049430757831,2088539084034273741,5616235973110996188,1070746053655776721,5616053607509187597,13773379007104807090,12745252070519587267,3809764064294203603,13420511055880369078,13961404859247997139,12842934575811322801,13965591748110156723,23166666116673989,7713296368762829773,2657031980825817848,16419973726842699198,2158271162684231167,17652338941446070098,13021512597881304287,5466045977987337716,10159484930040324831,1957163638593967071,15510286734050686747,12721815234758790648,10202656400954679080,6740490962186779661,15987013545798861451,11389564953691442675,10498247931413229810,17477839178966508059,17637436291947851558,14000615679284403238,4261748639137055780,12732044638899086559,17572826478789606908,16105703409624088008,17421910332107764020,16113666154293099507,5732313002440115012,2543956803211593153]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w200,w7,w408,w17,w78,w213,w194],[w7,w408,w17,w78,w213,w194],[w200,w7,w5,w17,w78,w518,w194],[w200,w7,w5,w100,w17,w213,w194],[w216,w59,w257,w5,w17,w78,w213],[w289,w216,w59,w7,w17,w78,w213],[w216,w59,w7,w5,w100,w213,w194],[w267,w216,w59,w7,w5,w78,w194],[w216,w59,w7,w5,w225,w78,w213],[w285,w216,w59,w7,w5,w17,w213],[w301,w216,w7,w17,w78,w213,w194],[w289,w216,w7,w17,w78,w213],[w216,w7,w5,w100,w17,w213,w194],[w216,w7,w5,w225,w17,w78,w213],[w285,w216,w7,w5,w17,w213],[w59,w257,w5,w100,w17,w213,w194],[w59,w257,w5,w100,w213,w194],[w59,w257,w5,w369,w78,w213,w194],[w267,w59,w257,w5,w78,w213,w194],[w267,w59,w257,w5,w78,w194],[w59,w5,w17,w297,w78,w213,w194],[w267,w260,w59,w5,w78,w194],[w289,w59,w7,w100,w17,w213,w194],[w289,w59,w7,w100,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 366 [13599939418992348107,12731936390233899955,13745185923916673203,15577701182108254432,960478340239708336,5617454246711391551,5619071625665503076,16082274069893012356,16097076712652632163,14684625261783021892,9524063038927556091,15298155384424717660,5619634574983421755,16347839818828668771,17572833880199525311,9438627022566018557,4962698350382998239,15577734569355164863,8576346772488368593,1535149982133984525,8736742818804946143,10662324311129320332,6115657893526322493,4275454825636122099,17650511661091839853,16072567646042672940,6568657874886834484,6049811000940426786,16101478018695884215,13670634054044989283,1110011370166046205,10188635463154081397,8614697206365491085,8452679282973505743,2157462080546770189,11911450201780370583,14213286017713100240,2159718119448595965,16095112971546869574,5617638205641862228,4921392456669224308,2188119374037253167,2158648790456058683,15880242850631404727,13194971164757177060,3311786525159474628,6727549892832276287,17346132048994963195,5619858620576159053,2056838884216653573,15518451524521925916,15914847306271017176,13646996615191447324,5616250106542945717,2399846803256694660,17921946673288368615,2016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w289,w59,w7,w369,w78,w213,w194],[w267,w289,w59,w7,w78,w213,w194],[w267,w289,w59,w7,w78,w194],[w59,w7,w17,w407,w78,w213,w194],[w59,w7,w407,w78,w213,w194],[w389,w59,w7,w5,w78,w213,w194],[w389,w59,w7,w5,w78,w213],[w386,w59,w7,w5,w369,w194],[w392,w59,w7,w5,w100,w213,w194],[w59,w7,w295,w5,w78,w213,w194],[w7,w295,w5,w78,w213,w194],[w59,w7,w300,w78,w213,w194],[w59,w7,w5,w259,w78,w213,w194],[w59,w7,w5,w259,w78,w213],[w59,w7,w295,w5,w78,w194],[w59,w7,w300,w78,w194],[w59,w7,w5,w259,w78,w194],[w59,w7,w5,w100,w225,w213,w194],[w226,w59,w5,w225,w78,w213,w194],[w59,w7,w236,w225,w78,w213],[w59,w7,w5,w202,w225,w213,w194],[w59,w7,w5,w225,w78,w519,w194],[w251,w59,w7,w17,w407,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 495 [1005795810087207460,5618482211956318091,7057388868248544262,10199839640026619100,6655408691382017308,16094818393110365652,10055163979361059968,5743837861045308253,8448176429168406331,6115694452904572074,2567578754855197767,16209823931303263044,5618255139457417698,16095342395923385589,9566991979917642226,12834695664931997772,14177562911453744891,17358122973200880372,5603618630176911901,8481620330661824271,17448719526784660071,16306957953145876269,4952908784685826143,13532125130154253437,14826380749577682255,14065946967198129985,9351805255104218308,15923396566380822980,2021514019568828450,7052631575538722015,744183678005801505,2036836821882758158,1027314325729273055,2158626261262524411,17500737789491299350,5461672480822378957,18143811873175026876,5497800155390035533,2444259300464180412,2255208857234163726,8009357563966284278,4955305513818803698,15873874632047873275,14419431463552060868,7058484354337787329,15836294351486395100,5494890542557056501,14255542452593974604,14573398651860545761,1607210923357229505,2471374613504118575,17824081685459524957,2046408787109028941,7268580273213534423,17970734374315004664,13136423439882495565,4464566637032693563,16083395688279367878,12913250456363563364,2616324456570581939,15784404332761636667,17732043538230107099,8524734503353050701,17748118508669935839,9489283229688061724,4019]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w251,w59,w7,w407,w78,w213],[w251,w392,w59,w7,w5,w100,w213],[w251,w59,w7,w295,w5,w78,w213],[w251,w7,w295,w5,w78,w213],[w251,w59,w7,w300,w78,w213],[w59,w7,w266,w5,w3,w100,w213],[w381,w59,w7,w300,w3,w78],[w59,w7,w5,w100,w293,w213],[w59,w9,w3,w369,w433,w78,w213],[w58,w59,w3,w369,w433,w78,w213],[w520,w59,w5,w3,w433,w78,w213],[w520,w59,w5,w433,w78,w213],[w394,w59,w9,w3,w369,w78,w213],[w394,w58,w59,w3,w369,w78,w213],[w394,w59,w5,w3,w407,w78,w213],[w394,w59,w3,w407,w78,w213],[w394,w59,w5,w3,w369,w78,w395],[w394,w498,w59,w5,w3,w213],[w59,w7,w3,w407,w293,w78,w213],[w59,w7,w407,w293,w78,w213],[w520,w59,w7,w407,w78,w213],[w521,w59,w7,w3,w369,w78,w213],[w47,w59,w5,w369,w293,w78,w213],[w59,w7,w5,w407,w293,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 269 [4225430124202168200,4970813956525264692,5617778410050872923,16348334997950872583,5496789341014100032,5497825930344799298,4716640387495756767,12836601204959224258,8842173256865528506,2051250327138252572,12810342607355174827,12409473002079172479,3394333261068455412,1737810571332531133,2160278328644022043,9358283948632956696,1056994946224496113,5495533574207632100,5617524614231667788,16115038329467166567,11149422644526428593,16914919678532066121,8902397425777657042,12343710482603488286,3595028217971466046,12949162964767005362,13453197891279170227,5596643698857362682,12302348210408173796,12343710905929764426,14102139926048082612,3874374546262072821,183414598477]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w59,w7,w522,w369,w293,w78,w213],[w521,w59,w7,w369,w293,w78,w213],[w59,w7,w5,w369,w293,w78,w395],[w498,w59,w7,w5,w293,w213],[w59,w7,w295,w430,w3,w78,w213],[w59,w7,w295,w5,w3,w213,w388],[w7,w5,w523,w78,w213,w194],[w7,w17,w497,w78,w194],[w251,w7,w5,w523,w78,w213],[w7,w5,w3,w523,w524,w213],[w7,w17,w497,w525,w78],[w7,w360,w252,w17,w78,w213],[w203,w7,w360,w17,w78,w194],[w339,w7,w360,w17,w78,w213,w194],[w339,w7,w360,w17,w78,w194],[w339,w251,w7,w360,w17,w78,w213],[w526,w7,w17,w78,w213,w194],[w7,w360,w17,w213,w194,w388],[w285,w7,w360,w17,w213,w194],[w7,w17,w527,w78,w213,w194],[w251,w7,w17,w527,w78,w213],[w185,w7,w369,w78,w395,w194],[w7,w17,w528,w78,w395,w194],[w185,w7,w225,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 424 [1094419295729152832,2259746379502311646,15180415319057124491,5383408701047882948,2182873137212497678,17922276702535260492,4928905080586595077,4268154726696287739,828864689327529483,829709322303879179,16351494972534469198,13989524176898625090,10021624141394541892,9807779296769876619,9491401664482819643,9489712793445211340,4313546898726980648,4279461666191258430,16582881902535105339,821356224991101872,4284909218696508939,9531933953895172894,17560439510728225320,4284958698750294872,14033413460641450782,1025444189006901426,17036392872509442952,1066720781320161389,13025750164210888940,16191055024376390112,13957131212251320784,14330109690316385294,3108572859593924,13889350568436764428,922406744938835120,868788727920136141,922053801365212160,12746377971670337036,2027377394518094079,9259465958524730171,2115597861545254670,4255493439959666461,2021618274854398779,16747756695756406812,2758018315184]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w526,w7,w3,w17,w528,w78,w213],[w185,w7,w3,w407,w78,w213,w194],[w526,w7,w17,w528,w78,w213,w194],[w285,w7,w5,w17,w528,w213],[w185,w289,w7,w100,w213,w194],[w185,w289,w7,w369,w78,w213,w194],[w185,w7,w407,w78,w213,w194],[w285,w185,w7,w5,w225,w213],[w251,w185,w7,w407,w78,w213],[w7,w3,w523,w407,w78,w213],[w7,w5,w523,w293,w78,w213],[w520,w7,w5,w523,w78,w213],[w7,w5,w3,w523,w529,w213],[w185,w7,w3,w407,w293,w78,w213],[w185,w7,w407,w293,w78,w213],[w185,w520,w7,w407,w78,w213],[w185,w521,w7,w369,w293,w78,w213],[w530,w185,w7,w5,w369,w293,w213],[w7,w531,w17,w78,w194],[w5,w252,w17,w434,w78,w213],[w210,w5,w3,w434,w78,w213],[w5,w3,w17,w434,w374,w213],[w203,w5,w17,w434,w78,w194],[w392,w203,w5,w3,w434,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 386 [17478725551969729571,14414769733223964429,6643779388158320245,13174654910919292243,6650774678669078771,9288424219749387820,10199910426187511899,1042726007395552732,18264501639412419981,7235186393570923044,12988988317683132958,2472045795943583567,342357354603099351,12950961899966250544,9952537929786377427,12308071634902412083,15197601030158436536,13143391388756334269,9567937120224563167,2200874782873142814,13680115031826187298,7719789517014219441,16765639483760556046,15296114069833181345,18240283246540456527,810149983197891420,6776575408128015134,12747214359773257275,18250349814706551619,7740556823230826291,9749717122040324091,7226824141562606564,4675779006247408628,3765544971957827086,8520881083763290895,18301862201327497984,7780930721350136548,16644971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w166,w211,w252,w17,w78,w213],[w254,w166,w211,w17,w78,w213],[w166,w203,w211,w17,w78,w194],[w166,w211,w17,w78,w213,w194],[w166,w211,w17,w78,w194],[w251,w166,w211,w17,w78,w213],[w166,w5,w252,w229,w78,w213],[w392,w166,w203,w5,w252,w78],[w392,w254,w166,w203,w5,w78],[w166,w203,w5,w229,w78,w194],[w166,w210,w203,w5,w78,w194],[w166,w203,w17,w78,w395,w194],[w392,w166,w203,w5,w78,w194],[w251,w392,w166,w203,w5,w78],[w392,w166,w532,w5,w3,w78],[w166,w209,w5,w78,w213,w194],[w251,w166,w209,w5,w78,w213],[w339,w7,w211,w17,w78,w194],[w339,w7,w5,w229,w78,w194],[w339,w210,w7,w5,w17,w78,w194],[w339,w210,w7,w5,w78,w194],[w203,w5,w510,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 469 [13243463228559424636,7366555161285014451,4302063233922974820,4270650958203118606,4928174097817035700,7726847719649893627,13118488074843286391,7369687669912547811,4878441075951598404,7738991062149779003,16410501000982830955,17862321606536581043,7738325709315093683,14318146376347969131,7073976023372510907,9029669176698226246,13165921352057580356,10448268111202623999,5095470819789007684,6700026130315593230,7764459468665635044,9045284088143663030,13814423585227695204,4270451553872179430,12949836824477990918,7369652736875772739,13245340215175271140,5084845129962346463,13168444706317354086,7256632505003179366,13990393582196676278,2052880296986823745,9029642261744062203,5514695414382394180,808978102398273612,17072032701155095307,12961257722294700811,12661727186760479667,15347438777931780026,5461111870270850127,18427546393352192319,4933341977622936339,4900184954962513915,11284913408539951030,4914452479388515835,6585354102432089179,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w339,w197,w5,w17,w78],[w362,w7,w211,w3,w252,w17,w213],[w7,w211,w3,w315,w17,w78,w213],[w7,w211,w3,w252,w100,w17,w213],[w211,w252,w17,w78,w445],[w7,w211,w252,w17,w533,w213],[w362,w7,w211,w252,w17,w213],[w7,w211,w315,w252,w17,w78,w213],[w7,w211,w534,w252,w17,w213],[w421,w7,w211,w252,w17,w213],[w7,w211,w252,w100,w17,w213],[w375,w7,w211,w252,w17,w213],[w392,w7,w211,w252,w17,w78],[w210,w7,w211,w3,w17,w78,w194],[w210,w7,w211,w17,w78,w194],[w375,w210,w7,w211,w3,w213],[w443,w203,w211,w3,w17,w78],[w203,w211,w3,w379,w17,w78],[w7,w452,w211,w3,w17,w78,w213],[w362,w203,w7,w211,w3,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 491 [10902636264251657984,6590790411633352550,1106665112610204251,9222153480103638899,15870072619161993660,4265786194780752652,4463555963559570875,8421498267685912555,14393707525435357867,894822560704407491,8983129694501919900,15896694102263900830,2196818171146401734,13164742837345680554,17518734324865458678,11501522523075144497,908718924341435561,11095194705142090859,13582851034353134540,14321693989345932982,13164233645440745664,8979276519097978355,8992627647186423281,15842602591301913980,15908909333845887707,13884799741381617612,12519388736896093383,14602868417646853324,4463550748340368185,7885095115951979515,14395701735265938556,18142750788714741998,7381671348869545462,14702086731611709291,8138432098380635084,11271215374580190731,7361412637760736668,11327101854008763935,4296686983405427869,4352350578627700682,809353242892528444,7493532297393306748,18378613039989703647,12731881083955985318,13749145429508579603,17747346886209588720,5210088095946783805,1037381382733237260,18218881618817638300,2158930005281441869,18378616572574656000,14106338129969958390,12090699119025703626,13464304605991276315,8965200941532781473,14127540442208433375,13464303703828837315,1129466838773123009,14680268153137721780,17560047178368118047,796253177446538253,29020372987]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w203,w7,w211,w3,w100,w17,w194],[w203,w7,w211,w3,w225,w17,w78],[w7,w211,w17,w374,w194],[w253,w7,w211,w17,w194],[w197,w7,w211,w17,w78,w194],[w203,w211,w17,w78,w194,w436],[w228,w203,w211,w17,w78,w194],[w203,w7,w211,w17,w533,w194],[w362,w203,w7,w211,w17,w194],[w223,w203,w7,w17,w78,w194],[w203,w7,w211,w100,w17,w194],[w375,w203,w7,w211,w17,w194],[w203,w7,w211,w225,w17,w78,w194],[w203,w7,w211,w17,w261,w194],[w285,w203,w7,w211,w17,w194],[w7,w211,w3,w225,w17,w78,w213],[w7,w211,w17,w533,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 487 [14986584674961657611,4299113413072403952,11664065490928295004,17067593953446063818,17204921547006204958,2021551911547617459,7333650331103669996,825250211559010284,16081804178298550046,8139986995258636932,8139254632980826911,2242242550686736564,9574436934335012715,12731873718203101372,5619794005054737907,13749149294459030504,13419384850762379536,4255048761706442659,8005515521714853087,18105461021524341690,9061969088483484892,11787292264934322103,11653656788798313695,11931406566730342190,18285334977786613566,8586388602560175144,11713714531638613215,14317161678398931146,13166958560204945856,922125271181098438,17351465335644777436,16126382889839107085,923502634519808404,14969829779923733611,15856164171788236464,12738392503921881322,13079824805569624739,2236894219626008000,14343870510662546357,13185239758465512381,16576355387738710198,7389349219592130034,12199684896030253051,16126383967919918284,17036777776168749972,7910235867246610102,7387274541724132971,13969157967996938863,6663161366620462869,13385788573164485407,15907253577886321862,17052594995422092492,4309156750382795724,4268229887039032379,16112926105254284748,8774050832523905668,4309075464599226332,11279351001909936618,1991070125005943611,5616467786079646138,13491554322355272665,17349755484570782573,2098126622754135137,867905048389819659,14407219914874841963,3595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w362,w7,w211,w17,w213,w194],[w223,w7,w17,w78,w213,w194],[w7,w211,w100,w17,w213,w194],[w375,w7,w211,w17,w213,w194],[w392,w7,w211,w17,w78,w194],[w7,w211,w225,w17,w78,w213,w194],[w7,w211,w17,w194,w388],[w7,w211,w17,w261,w213,w194],[w285,w7,w211,w17,w213,w194],[w7,w211,w17,w533,w194],[w362,w7,w211,w17,w194],[w223,w7,w17,w78,w194],[w7,w211,w100,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 389 [2165011010294582795,894927496099632351,13888273516308790267,3522009276118778032,12731872687278829747,4277470427069984958,6677251566400678459,7884991559163972363,15870112220006018540,11880226485774037222,13884798521197191344,2190369964733542590,7841592456531164683,17013768077357489934,11578950247336577821,837972655267801659,6970060054285175532,14114033457305138870,16866174882718378766,5029903685837047232,13745182801260108870,859321164869906112,14253543081626037259,13605888006546039534,15974465492474704051,837865040555073713,12252900184858348811,3173678788368932363,15267408263526542347,12804783377801920977,11579281040976428737,6673396336692063597,7059030357907333306,7061017630926048220,13097277720396520971,12029315496545731040,12800601429745917451,18116691972613796576,16081804495758810332,13165647569631621796,12818288816564473824,13745514600246522336,16194595580414698416,14294939648532739525,13814527954588651445,859129848254036704,437119638574]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w375,w7,w211,w17,w194],[w7,w211,w225,w17,w78,w194],[w7,w211,w17,w261,w194],[w285,w7,w211,w17,w194],[w7,w5,w3,w315,w229,w78,w213],[w7,w5,w3,w252,w100,w229,w213],[w7,w5,w3,w252,w363,w229,w213],[w422,w210,w7,w3,w17,w78,w213],[w210,w7,w5,w3,w252,w100,w213],[w324,w210,w7,w5,w3,w252,w213],[w422,w210,w7,w3,w78,w213],[w226,w203,w5,w3,w17,w78,w213],[w5,w252,w17,w229,w78,w445],[w422,w7,w252,w17,w229,w78,w213],[w7,w5,w315,w252,w229,w78,w213],[w421,w7,w5,w252,w17,w229,w213],[w7,w5,w252,w100,w229,w213],[w375,w7,w5,w252,w229,w213],[w392,w7,w5,w252,w229,w78],[w209,w7,w5,w252,w229,w78,w213],[w209,w5,w252,w229,w78,w213],[w7,w313,w252,w229,w78,w213],[w422,w7,w252,w229,w78,w213],[w7,w5,w252,w229,w402,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 461 [17009545951369178860,14830002488325381934,18286338370435151461,13898086511037639777,13140489751431659697,881363217580147427,16085568538509249547,795925449207428004,14250433808266190060,4259854646566888373,13448790689896971039,842724950731710643,810344515150522939,859077070875978782,4299299626763938827,17008754302693149676,1638116450994220043,12831880932130277647,15821423412462455701,2395910446068235227,4752458214359480684,17730510910781098875,13669759391477203485,71149006037851638,1138419281086963627,12356542519369071280,15424560859252383595,3413992545817813236,17730446273466491123,13577006710084660001,4930206412718171830,1036139955812026044,1039417711251242908,7871729020057214908,4583061314602778812,14602041374376329169,14685012288089147067,16577174221089295865,11880367981794415583,4610348856682609611,5617872088612955569,17360476771619466138,12819157839446272589,16630893596495272805,1438375572678869488,6981285267571174246,18260802355167891758,17611042451594452075,13185813370994736256,7075116354369279670,13599758221478203244,11244939321419787115,7748650676332994060,135033273778375787,13925020234608066754,13533277073683762121,18036353402119175112,2235457501507862847,13924864019357463032,908719459300277440,789611]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w92,w7,w5,w252,w229,w213],[w7,w5,w535,w252,w229,w78,w213],[w7,w5,w534,w252,w229,w213],[w421,w7,w5,w252,w229,w213],[w7,w5,w252,w363,w229,w213],[w536,w7,w5,w252,w229,w213],[w422,w210,w7,w252,w17,w78,w213],[w210,w7,w5,w315,w252,w78,w213],[w421,w210,w7,w5,w252,w17,w213],[w210,w7,w5,w252,w100,w213],[w375,w210,w7,w5,w252,w213],[w324,w210,w7,w5,w252,w213],[w537,w210,w7,w5,w252,w213],[w210,w7,w313,w252,w78,w213],[w422,w210,w7,w252,w78,w213],[w210,w7,w5,w252,w402,w213],[w92,w210,w7,w5,w252,w213],[w210,w7,w5,w534,w252,w213],[w421,w210,w7,w5,w252,w213],[w203,w5,w252,w379,w17,w78],[w422,w253,w7,w252,w17,w213],[w422,w203,w7,w252,w100,w17,w213],[w253,w7,w5,w315,w252,w17,w213],[w226,w203,w5,w252,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 392 [14320534228436782284,1012302123892715712,7781453456258236895,15839086002202189004,13550992715022127036,18288217371117931708,1052942690234977484,17999986977738457567,14538779630471749441,18301429207013248953,10069076299174681788,1441081309778397215,11880332120365688847,4752458149752784575,14761051108959243298,17776242581376536172,16096144018284880403,14317705036393673140,17997545037629553100,6578999709483678541,6583096544597891931,5426271056366460779,7214553734617960140,6993926835610098795,14729952728369777694,4752458033058025230,7740780008261512038,14294723646211333276,874244650803048640,4470985853858745500,13033307443357278431,6985680473244504311,12835014791380727311,1084260236652884166,11249442783657509057,16203894339643624460,14703140344119222467,13987936286283993037,17590851210488629708,11258451446838075136,18108215011767536796,1090423130711793659,14397010612010469830,7540397465526469575,8135693030540732222,18047983055206906894,14267930347657223233,13194169731480705904,4465160746847650289,5906201661771212685,818453700763688283,5618703288913147103,8300661450339645211,16068968107917292767,8265477138676956532,4043999]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w421,w203,w7,w5,w315,w17,w213],[w7,w532,w5,w252,w17,w78],[w392,w253,w7,w5,w252,w17],[w422,w7,w252,w100,w17,w213],[w226,w5,w315,w252,w17,w78,w213],[w226,w5,w252,w17,w78,w213],[w7,w313,w315,w17,w78,w213],[w7,w5,w314,w315,w252,w17,w213],[w490,w7,w5,w315,w252,w17,w78],[w7,w5,w315,w252,w100,w17,w213],[w254,w210,w7,w5,w100,w213],[w254,w324,w210,w7,w5,w213],[w254,w442,w5,w17,w78],[w254,w203,w5,w379,w17,w78],[w210,w5,w3,w229,w78,w445],[w210,w7,w5,w3,w229,w78,w194],[w210,w7,w5,w229,w78,w194],[w443,w203,w5,w3,w17,w229,w78],[w375,w203,w5,w3,w229,w445],[w203,w5,w3,w379,w229,w78],[w203,w5,w3,w17,w308,w78],[w203,w7,w5,w3,w100,w229,w194],[w203,w7,w5,w3,w225,w229,w78],[w203,w7,w5,w3,w17,w288,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 424 [2273446234070135263,14131736313108230851,8970145145955225191,7740451981905737216,15824905113194740892,1053256607915249309,796815576471100251,5620409730859064283,5618024052920997644,3691738880251736876,16084821233986946271,2164191748076130228,14684846080019879308,16072306893445098347,13169897343309182404,15401403288345369357,15815601713391656820,1151644337259830030,2259415486746918090,5619584903441427555,1110436153695980684,14324840363450236856,7811155782888453820,13707846762793059526,2253570872961836202,12253866270095701875,14059590328054559,5617732500217814588,1094926667097434812,17770094039792562675,14802096795913947149,7837634477218558431,17466890432108617486,6953803554132881281,7714226180610455823,8053807782979233297,5617794905970750431,13166776840818581261,14799906856426622454,5617045043811767519,11269886000685129676,7718726438442616502,17779119713012356086,13039814170503814931,13607258700979229919,13041531458849326774,7399667742937822788,7909692304706035644,7740367707271160335,17777604209466070239,4807077708600182452,16139636567718363062,8723328777195991138,1085443126362670535,5502532664268981705,9960343655391]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w197,w7,w5,w17,w229,w78,w194],[w203,w5,w17,w229,w78,w194,w436],[w228,w203,w5,w17,w229,w78,w194],[w289,w203,w7,w17,w229,w78,w194],[w203,w7,w5,w100,w229,w194],[w375,w203,w7,w5,w229,w194],[w203,w7,w5,w225,w229,w78,w194],[w203,w7,w5,w17,w288,w78,w194],[w285,w203,w7,w5,w17,w229,w194],[w203,w209,w7,w5,w229,w78,w194],[w203,w209,w5,w3,w229,w78,w250],[w203,w209,w5,w3,w229,w78,w194],[w203,w209,w5,w229,w78,w194],[w203,w209,w5,w3,w363,w213],[w203,w5,w3,w229,w402,w445],[w443,w203,w5,w3,w229,w78],[w536,w203,w5,w3,w229,w445],[w203,w5,w3,w308,w229,w78],[w203,w7,w5,w3,w363,w229,w194],[w203,w7,w5,w3,w288,w229,w78],[w7,w5,w229,w374,w194],[w197,w7,w5,w229,w78,w194],[w203,w5,w229,w78,w194,w436],[w228,w203,w5,w229,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 506 [2255179917595466882,13318515398463536632,13595608544893029878,2088778384611866509,18428119306424341727,18252516909353590641,9723287323591980016,10182066045562254911,17896327919101404383,13550836477576621389,3744616671871295280,16081903249562976182,18115092556901497300,14717286380354004191,16126383950026206156,14420360832269907172,1438563202715207348,428095438107470696,9637808117651021670,5392180172939873777,16492072762236855519,5617332080118564294,17855671568624246717,10254126564506369613,15339062797190678743,17513305859928444404,16492107542394257203,18106091954725846279,13572860982537281405,13823427756136402702,16599368184748772966,13165918077457419760,17782127012868439254,16126667769963273805,7809972622966157284,13118576042063587343,7812353787955668919,893646002507770731,14754016813017492238,13195478711652041200,14920262201061587398,18143911894119597131,17014443247677730288,2288386895989666288,14757623749593908839,17502802329500513254,16631069691278135117,18143814011946710704,13979092174591809204,13169478449498288742,6695812449934151935,14250528937576648180,5315598156892063168,12737882068959053855,890811180404818118,14725746090115957215,7430769813443167836,14015758173307166668,14186158902019575291,17996489235385678799,428664175504331137,5619296946001779868,16070520177904323647,5619306828619564532,16461219261798282351,17273309527431990208,17644947208116358080,18140762856662294344,16988252876406801459,16104103419956907504,13614662113941385684,17645029381186316063,3166466555]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w203,w7,w5,w229,w402,w194],[w92,w203,w7,w5,w229,w194],[w203,w7,w236,w229,w78,w194],[w289,w203,w7,w229,w78,w194],[w203,w7,w5,w363,w229,w194],[w536,w203,w7,w5,w229,w194],[w203,w7,w5,w288,w229,w78,w194],[w203,w7,w5,w229,w261,w194],[w285,w203,w7,w5,w229,w194],[w289,w7,w229,w78,w213,w194],[w7,w5,w229,w194,w388],[w285,w7,w5,w229,w213,w194],[w441,w203,w5,w3,w17,w78],[w443,w210,w203,w5,w3,w17,w78],[w375,w210,w203,w5,w3,w445],[w210,w203,w5,w3,w379,w78],[w210,w7,w452,w5,w3,w78,w213],[w210,w203,w7,w106,w3,w78,w213],[w221,w203,w7,w5,w3,w17,w78],[w210,w253,w7,w5,w3,w17,w194],[w210,w203,w7,w5,w3,w100,w194],[w210,w203,w7,w5,w3,w225,w78],[w221,w203,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 489 [17996602573959806732,8211951839181933697,11271109024210274079,889493846470803551,15123030837090372620,2157442684498718924,2157437320530979789,2237280822983658701,17645028633583558135,16198264539097120963,14682269954273757632,14758822769445946827,1134059434383508985,2259806410637135345,13604897268072141303,4592752453915827982,14755594202707655619,16492023183447109221,1066345681171494509,17645046632728026987,11271245388610694253,2190633154729592524,429732160144302175,17644923283432260831,17999980333879000389,14829452372757770061,13608682822102404300,1066233790860152015,2246905667544464572,16081963724171176392,14252707327190294516,17645029244558768585,14069171550322314742,17527935206203051963,6673310301229477709,13961418062246190236,10069048150818147265,15043645688410520715,5752501196791533535,894892840470561996,18274495672974376445,14721419789077367820,14538407178149842012,17590794734263880740,5486031038358445121,18301498298252197196,18274635029873933468,12830581681245961308,13165848460762824710,13149892332859342038,11204147679244771839,11196247611902582701,14318737643610424987,6985899320019835337,12805529309153726315,11212664223230575553,14186093578860325302,15471749349476343405,13248695166253315772,1088381070274450628,18065302664307609849,2374156431436156768,8482143917351096847,5056979092379771127,14186059554324078587,9574508497729548622,7750200149212417522,527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w210,w253,w7,w5,w17,w194],[w210,w197,w7,w5,w17,w78,w194],[w210,w203,w5,w17,w78,w194,w436],[w228,w210,w203,w5,w17,w78,w194],[w289,w210,w203,w7,w17,w78,w194],[w210,w203,w7,w5,w100,w194],[w375,w210,w203,w7,w5,w194],[w210,w203,w7,w5,w225,w78,w194],[w285,w210,w203,w7,w5,w17,w194],[w210,w7,w532,w5,w3,w78],[w210,w203,w7,w411,w3,w78,w213],[w208,w210,w203,w7,w5,w78,w194],[w208,w210,w203,w5,w78,w194],[w210,w203,w7,w538,w3,w78,w213],[w537,w210,w203,w5,w3,w445],[w441,w210,w203,w5,w3,w78],[w210,w203,w5,w3,w402,w445],[w443,w210,w203,w5,w3,w78],[w324,w210,w203,w7,w5,w3,w194],[w221,w210,w203,w7,w5,w3,w78],[w324,w210,w203,w7,w5,w194],[w537,w210,w203,w7,w5,w194],[w221,w210,w203,w7,w5,w78,w194],[w210,w197,w7,w5,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 427 [851451322065319741,13386518415399522059,4829512249610192566,4638134430270395124,17298158549848844591,17370276276863391821,1112492419202371677,9574380154129925729,1224901058536230387,70719514413237727,17619453343485517693,1135010413044243789,15339111703620636145,12555461841259617778,16600533276710269199,18113732131093329328,8096892579479420102,17320277672425021435,6772513364765297868,6995743241589777921,17358604062698358454,1220728834676405776,17835625684661136142,14317530214113951053,11254598792141404620,5616024963460044255,17370311461101166472,16086402736131018592,7754244643514085504,18065301302762241485,1576025939691036512,4464893813412843716,7399667614419221931,15472065832731176044,2447908556617344700,1222181258075099951,14539501986281801420,4688072347050994905,17776288118059966708,18115304449900678945,14802043130294988319,7754190359504907133,891979773439817231,1108160145018260684,15552128116233937137,17370350760504348151,16280811591007436065,5863107297432927502,16139670676883030031,1116071287811193186,7767830151484435650,16605156590437668319,16100287768087152320,1576096666694432789,11271121587691875530,6993824586695888284,4887776759555088655,7745624345980747791,17876439559887544847,1130788300375680528,1085667660057739504,1224158723334797265,17370120923685821596,13911585567563264029,1112521]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w210,w203,w5,w78,w194,w436],[w228,w210,w203,w5,w78,w194],[w210,w203,w7,w5,w402,w194],[w92,w210,w203,w7,w5,w194],[w210,w203,w7,w236,w78,w194],[w289,w210,w203,w7,w78,w194],[w210,w203,w7,w5,w261,w194],[w285,w210,w203,w7,w5,w194],[w210,w7,w17,w78,w395,w194],[w210,w7,w106,w3,w78,w213],[w289,w210,w7,w3,w17,w78,w213],[w210,w7,w5,w3,w100,w213,w194],[w221,w7,w5,w17,w78,w213,w194],[w289,w210,w7,w17,w78,w213,w194],[w210,w7,w5,w100,w213,w194],[w375,w210,w7,w5,w213,w194],[w210,w7,w5,w78,w194,w348],[w210,w7,w5,w225,w78,w213,w194],[w285,w210,w7,w5,w17,w213,w194],[w251,w210,w7,w5,w100,w213],[w210,w7,w411,w3,w78,w213],[w210,w7,w538,w3,w78,w213],[w324,w210,w7,w5,w3,w213,w194],[w289,w210,w7,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 445 [17392322386916857055,6770115110938762740,12990588942548012818,17858036155068961007,4908498086861438268,17370262120633062623,18236727998113845008,12738064205471485456,869459477495070950,1013574632808094734,14743677907629820940,135050869179419755,17352282256796862131,3467192052477538333,2191858891127196779,15042235025821826316,2166496269013403607,14537918235625258303,17370240534958698688,2238561521100628317,9042631420422345205,15424565897773248783,14969064510222818508,1116325139673313516,16847052576539077825,134877763763068401,11262743991286352323,14400754653726838653,18426431762436133113,9250658682972540688,13623139411715756091,14296852251884630019,1111120054240461001,3362866625613839033,12343681523274066765,13118706567259037115,2159111146121248189,16117113821651258370,7745380687286285605,6769756660837600637,14293118314423062370,13814469864790043746,16099186471430126790,2729124639772821029,14539508821151846248,7714931035768360553,7401280016336990438,12961186777276704726,15552819272241034858,6770052314707683292,14181852392708603282,6112240277053522418,18426307265726648189,7328964771104935072,12852706841907611180,9042468489669299404,16912377862392032077,13029809969801376978,18066137196498411002,7731690183487115869,6985300792478540255,17730392585665908557,15424603288727064370,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w324,w210,w7,w5,w213,w194],[w537,w210,w7,w5,w213,w194],[w221,w210,w7,w5,w78,w213,w194],[w210,w7,w5,w402,w213,w194],[w92,w210,w7,w5,w213,w194],[w210,w7,w236,w78,w213,w194],[w289,w210,w7,w78,w213,w194],[w210,w7,w5,w261,w213,w194],[w285,w210,w7,w5,w213,w194],[w251,w324,w210,w7,w5,w213],[w441,w442,w5,w3,w17,w78,w213],[w441,w442,w5,w3,w78,w213],[w539,w442,w5,w3,w78,w213],[w251,w442,w5,w17,w78],[w203,w5,w379,w17,w78,w194],[w251,w203,w5,w379,w17,w78],[w203,w3,w379,w17,w312,w78,w213],[w441,w442,w203,w5,w3,w17,w78],[w441,w442,w203,w5,w3,w78],[w539,w442,w203,w5,w3,w78],[w540,w203,w5,w3,w17,w78],[w442,w5,w3,w17,w374]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 410 [1066476104979367628,7380540374840141782,16099237700406371916,11285012881274265653,17776005758838227174,1124998311412037136,11271116147424722192,869459440054307947,17350610973526789324,14755688805147909136,18089847460498030816,7713554147153100556,899890947048541198,9042396874607037596,14537918238373916428,1222675686265581760,17858478281434059023,14757677830874804064,14400208048810359756,17590950884782227692,4543740881097056065,15337509757128927693,1108158048699406788,10447447403989628886,14324941130116872406,7811155780859459260,17754362956200854726,17597216612874400605,5384814632942992851,7233313702575592436,13168444720935986222,5377350594708103094,13219670623667482858,3527931083358678693,11558050729140378487,537352731062046330,16097468047297479470,1106583731514025269,738865574854374835,5617225325600633264,8313069247831334828,16470611582861164788,6769724957784301810,16640033466764688291,13168444710617624129,16457279123735510966,18116692653609514677,6769445989355250191,6781138672880477283,14617228408642805421,191187]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w442,w203,w5,w3,w17,w402],[w375,w442,w203,w5,w3,w17],[w404,w203,w3,w379,w17,w78],[w203,w5,w3,w379,w17,w308,w78],[w203,w5,w3,w379,w17,w374],[w203,w3,w379,w17,w312,w78],[w541,w203,w3,w379,w17,w78],[w203,w5,w3,w379,w17,w402],[w375,w203,w5,w3,w379,w17],[w450,w7,w5,w3,w100,w213],[w451,w203,w5,w3,w100,w213],[w203,w7,w452,w5,w3,w100,w213],[w45,w203,w7,w5,w3,w100,w369],[w223,w197,w203,w7,w3,w17,w78],[w227,w203,w7,w5,w3,w17,w78],[w253,w203,w7,w5,w3,w225,w17],[w226,w203,w5,w3,w225,w17,w78],[w203,w7,w5,w3,w202,w225,w17],[w203,w7,w5,w3,w100,w225,w17],[w223,w197,w7,w17,w78,w213,w194],[w227,w7,w5,w17,w78,w213,w194],[w325,w197,w7,w5,w17,w213,w194],[w289,w197,w7,w17,w78,w213],[w197,w7,w5,w100,w17,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 430 [13417876367478659995,868253165936554214,13383222211772231597,15112627541651997641,7040928806390186954,12401636166996270967,15126125730716204059,16920853822455859914,16128223759096793795,13561991185489160372,8510609169031283126,12804217094541304607,4332024896244789686,12525458320571210556,3882028446904541101,16076479535039586556,13419667691588927029,1088535180675771073,14611571421467488692,14614438908600239050,4516317877743635146,2004936023887293612,13460467281866500012,13459783405437370801,3430506224181737913,15112627541029092061,3600453839569011658,16652934193962775014,3201417063092042161,16105143535274341062,8410291084256001845,10055259999984900939,7743764636896181687,12747275377674418191,11274116013801069429,8410669965798098399,16262695936516808555,8939076137965974448,16112555983091404587,3773438209852905184,4342699234917305420,6079281220861189239,4317838284816168764,12732696089420512011,5034860612292956876,8123666060131091670,16114428531565098813,1043323163405760192,2097958183061463264,2162627169560083632,12813522821571377695,16101149621201781712,17777754878389220083,8600568537464750241]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w197,w7,w5,w225,w17,w78,w213],[w223,w197,w7,w17,w78,w213],[w221,w197,w7,w5,w17,w78,w213],[w197,w227,w7,w5,w17,w78,w213],[w289,w203,w7,w100,w17,w213,w194],[w203,w7,w5,w100,w194,w348],[w7,w532,w5,w17,w78,w194],[w226,w203,w5,w17,w78,w213,w194],[w285,w203,w7,w5,w225,w17,w213],[w197,w203,w318,w5,w17,w78,w194],[w223,w197,w203,w7,w17,w78,w194],[w227,w203,w7,w5,w17,w78,w194],[w325,w197,w203,w7,w5,w17,w194],[w253,w197,w7,w5,w17,w194],[w228,w197,w203,w5,w17,w78],[w197,w203,w7,w236,w17,w78],[w289,w197,w203,w7,w17,w78],[w197,w203,w7,w5,w100,w17,w194],[w197,w203,w7,w5,w225,w17,w78],[w285,w197,w203,w7,w5,w17],[w197,w203,w318,w5,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 479 [4557072476462231948,13897883113010265280,5904223198713979382,7870593240497131002,6862910920910912365,11502750496877312543,16090634762221271715,612293198840985331,15050932433090751007,2020810718826248660,6591004721500530143,6686832156995175920,16094733732420104422,12996822030043430067,16174497518965214412,6574517755342907970,6584274361969672253,17839424375180145120,6633168036835595357,16150175777337203852,16070916109943300004,17848150092022787204,15302659516621949965,6771738915533353743,16455583971045478340,1169240593430084127,15586379745936015647,14371565876618377519,13190822435409158009,3408658540043718133,17536758967470659039,16112884672644988321,8585371588038810849,1004556966977992604,1139688752767909260,18234805561950335165,4465161908542786706,17311968107424835583,16114407598961254448,3363924656961486661,1148691498153344783,1093949292391980543,7304269110653083519,5905261138209082887,4254776243480390459,5617871939771077855,7724714807949790271,5906307337709401011,1025221972314438570,2293561399371002810,1031870634962678202,5904474066612782559,10019936849850533087,6770728136331431787,6187791894452329221,5617965518142961880,7752205646172257040,8159246702041942559,6769889719573368304,14396915629976510389,3347220654615518713,16083164426302936543,1088493670622279104,17996634497916870898,17526261281238011213,8939064781273509965,1010425756246758879,16136677906839371535,1008619258641872320,13897833975701102460,1094646794570117365,6032883]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w329,w197,w203,w7,w17,w78],[w223,w197,w203,w7,w17,w78],[w221,w197,w203,w7,w5,w17,w78],[w197,w227,w203,w7,w5,w17,w78],[w291,w197,w203,w7,w5,w17],[w197,w203,w7,w5,w17,w402],[w375,w197,w203,w7,w5,w17],[w223,w197,w7,w17,w78,w194],[w221,w197,w7,w5,w17,w78,w194],[w197,w7,w5,w17,w234,w78,w194],[w425,w197,w7,w5,w17,w78,w194],[w197,w227,w7,w5,w17,w78,w194],[w325,w197,w7,w5,w17,w194],[w228,w197,w5,w17,w78],[w197,w7,w5,w100,w17,w194],[w437,w203,w5,w17,w78,w194],[w437,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 425 [4254017019499061051,1004560258026060595,12256086735794695036,3331374457673157644,8799886473184885279,2298346513686543163,11670268210681868730,2279373387213174047,14105519480991857146,351165656987560828,13411443733814113975,14361150156108188787,8799768085429984380,15053060056635793198,17415813244014948586,13212190155829091129,17431041955113068997,12080683873826724877,7743570978257255180,8554425689879034683,12943181897201149799,1005200925341932405,7340720536749989740,16085637458461324213,6655306903002855104,17008701089424827871,16085540588519082607,10835091412579760644,16097990437682526831,12704084105858249601,9177293865829950943,6772399950986075912,3158395037259632086,6772293297031095752,10590045058262495974,6771399188079904895,16108686535346740999,17837956983511637217,4416920662866474333,17347038729971294013,5517750734533920349,9008570407963930444,16154675778170511150,16120175246251597485,16660888662042345061,16665392264312725153,8354954409030939329,17931311373818912523,17450716141135419229,351245921427003229,16108658935960911487,6771035864229795445,16104975571271841655,16115182251763712037,5619881965413900948,16650474096468903039,724643098387347266,16077475532991659952,17629162592370927733,16668094128665376605,742656238902513409,15036813277500864318,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w203,w5,w306,w17,w78,w194],[w203,w5,w306,w78,w194],[w203,w5,w235,w17,w78,w194],[w228,w253,w203,w5,w17,w194],[w228,w203,w5,w100,w17,w194],[w289,w253,w203,w7,w17,w194],[w289,w203,w7,w100,w17,w194],[w253,w203,w7,w5,w225,w17,w194],[w226,w203,w5,w225,w17,w78,w194],[w226,w203,w5,w17,w78,w194],[w203,w7,w236,w225,w17,w78],[w203,w7,w5,w202,w225,w17,w194],[w203,w7,w5,w100,w225,w17,w194],[w285,w203,w7,w5,w225,w17],[w457,w203,w5,w17,w78,w194],[w203,w7,w5,w100,w17,w293],[w7,w5,w542,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 446 [9249830499439056095,5834308167683362292,1089319217027220239,16153977622673424501,1055131901073623763,8493588738320326132,3526407512419098110,8435088035764706976,11931407247115542558,12708578589305731183,11594241632076520951,1755823342740173280,16662627088333217287,7839630889049349616,17811438521865854734,16657842013729146205,6194583499968110069,7812699021990135263,8526967486798750943,14233027853765866975,836786195728856774,8138212204958842047,1040556634876481291,12805733870217846669,2283882597991128949,8076325725910621685,17801446131280841486,17835907699654364501,9826281934197972821,17907126717182205069,16073714270363177053,14733321635496882708,2081190458310385564,9646562170906014028,18124137481199767034,13656566636717000797,14505513919996456963,6770917252215922491,17524545082208149416,5617034027345639517,9707140559121627962,13285041911459441422,16653813563656107699,2267200713286222768,14437967621198011899,8112635672540878047,17802207908423359991,7730813533966825565,3429594433620139895,4312563811453712255,1102357305466609422,3607185785850056178,12912399715818147630,6439569187108028849,7184285682762789691,8517216253539415586,7335449988956642099,16681700215701774862,16702949870930806449,11581581764195326533,13812544265439455835,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w267,w7,w5,w379,w78,w194],[w7,w379,w17,w312,w78,w213,w194],[w7,w17,w312,w78,w213,w194],[w7,w379,w312,w78,w213,w194],[w251,w7,w379,w17,w312,w78,w213],[w251,w7,w379,w312,w78,w213],[w267,w7,w3,w379,w312,w78,w213],[w7,w511,w3,w225,w17,w78],[w7,w511,w225,w17,w78,w194],[w7,w511,w17,w261,w194],[w285,w7,w511,w17,w194],[w7,w511,w17,w293,w78],[w7,w5,w3,w225,w543,w17,w78],[w339,w7,w5,w3,w202,w225,w17],[w339,w7,w5,w3,w100,w225,w17],[w339,w7,w17,w407,w78,w194],[w339,w7,w300,w17,w78,w194],[w339,w7,w5,w259,w17,w78],[w339,w257,w5,w100,w17,w194],[w339,w289,w7,w100,w17,w194],[w7,w5,w225,w543,w17,w78,w194],[w7,w5,w543,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 410 [15399033472297917604,12283952744039596104,4827365861538966107,11795828696026682847,3183169660517092875,16194593181356056587,6819351107625598657,12277358906861655519,2440893081977219804,5707156933708783630,8959894871497715374,12716298364855713962,1009862812618703795,838764300737830972,13749138586904469690,13096567773497001408,801079848287318496,16149357606024032350,3381089562908164274,2178594376952578224,2089879962143273696,11664424197774823904,2187375037482957948,561398138258892746,6558846090490043166,14525761533692646879,795906646223622515,13221950373102825656,12144531489850203823,14027059993283441698,1233607493129650992,4637315643064976544,18134407637777753162,14365199568354409307,7834396341242371702,6587769756694472556,14827757381660031067,8558933747297770998,8205408850551467102,11862232880553655052,767223868128510993,13812544273525232702,7910776483845]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w339,w7,w236,w225,w17,w78],[w339,w7,w5,w202,w225,w17,w194],[w339,w7,w5,w100,w225,w17,w194],[w339,w285,w7,w5,w225,w17],[w7,w5,w542,w17,w293,w78],[w339,w7,w17,w407,w293,w78],[w339,w375,w7,w3,w369,w17,w407],[w339,w7,w3,w369,w17,w407,w544],[w339,w7,w5,w100,w17,w293],[w7,w545,w546,w17,w78,w213],[w493,w7,w5,w546,w547,w17,w78],[w548,w7,w17,w78,w395,w194],[w376,w209,w5,w17,w78,w194],[w376,w209,w264,w3,w17,w78,w213],[w549,w7,w17,w78,w395,w194],[w428,w517,w7,w17,w78,w194],[w394,w7,w17,w78,w395,w194],[w479,w7,w17,w78,w395,w194],[w342,w7,w17,w78,w395,w194],[w429,w7,w17,w78,w395,w194],[w200,w7,w225,w17,w78,w395,w194],[w226,w7,w225,w17,w78,w395,w194],[w226,w7,w17,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 451 [3521955699542133296,9049384220063375011,10799450882077028831,18122368212583144958,17832831614780830299,1010435805656119645,342520356708938207,14123318235255531278,13240591459042181399,9299939551370266565,2161643398317230024,14967570364374990047,6772835358458378183,6582997073303919386,9292966138599646642,16383664502403671519,13970320039536921600,12748759103246824792,5574273723970467510,1089059468128813115,13899146404892246221,14584907660517969004,7329096413615655589,6920525960965676528,16072740932030750811,15929015533769569189,894809410739696081,14321359832018564239,17348081147321956016,16144009387561585736,13672944749956358337,15928959753168748774,17582194507524403665,5408554925796159805,266028073965260795,4669405006381773744,5532817277981869056,14968216680412234764,15929015533769568805,6769157475650302417,16406617521217539146,13295720929269104560,14776060916322775043,15316474680222682560,14826075222200864768,12839130116277719245,4288356991926993843,15253757449542448351,18101338247397242569,15055683103755657156,1115307146889822687,5617026708868726973,4301204283748727794,78]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w457,w7,w17,w78,w395,w194],[w462,w7,w5,w100,w194],[w463,w7,w5,w3,w100,w213],[w238,w7,w464,w3,w17,w78,w213],[w366,w238,w7,w5,w3,w78,w213],[w238,w7,w5,w3,w100,w213],[w238,w464,w3,w17,w78,w213],[w366,w238,w5,w3,w78,w213],[w238,w5,w17,w78,w194],[w238,w5,w3,w100,w213],[w7,w5,w100,w341,w194],[w394,w45,w7,w5,w3,w100,w213],[w394,w257,w5,w3,w17,w78,w213],[w257,w7,w3,w17,w407,w78,w213],[w479,w257,w5,w3,w17,w78,w213],[w257,w7,w300,w3,w17,w78,w213],[w289,w7,w3,w202,w225,w17,w213],[w289,w7,w3,w100,w225,w17,w213],[w394,w289,w7,w3,w17,w78,w213],[w209,w7,w264,w3,w17,w78,w194],[w209,w7,w5,w3,w225,w78],[w209,w264,w3,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 393 [17424951490757278600,903637964378868944,13607771066099934687,15697365161132406451,2475621190268050313,11357376693257362395,17127446499670488095,13309880714619483577,17782099950118325096,18191640777819142749,1221817675151759484,13900567670476908322,14360886466904440244,15735001814907968372,16752414009158234760,8631133477424580593,16887929117893919455,1004554266732045288,9567018757396581454,2520430260410026060,16289113745316662397,16293465737035144690,13105318939087660930,16310667990009916960,6561265387549541568,13105277065863788379,16288215787198635650,819077280276014513,13105277065864524514,5489364499609820803,17744089269609316059,14677531145121685393,1854178527403068922,13105248406758247922,12743811461478724549,15797602051965047037,5456893929066716088,9784000820239175455,2343760625482292722,2161983717634497980,2187549282062287375,2453901082589924866,13987766784664034124,14116720341340555207,10042457684466714759,43656]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w209,w5,w3,w225,w78],[w226,w7,w5,w3,w225,w78,w348],[w465,w7,w5,w3,w225,w78],[w7,w431,w3,w225,w17,w78,w213],[w226,w7,w5,w3,w202,w17,w213],[w226,w7,w431,w3,w17,w78,w213],[w226,w7,w5,w3,w17,w439,w213],[w226,w7,w5,w3,w100,w17,w213],[w394,w257,w5,w17,w78,w213,w194],[w257,w7,w17,w407,w78,w213,w194],[w389,w257,w7,w5,w17,w78,w213],[w257,w209,w5,w17,w78,w194],[w469,w7,w5,w17,w78,w213,w194],[w479,w257,w5,w17,w78,w213,w194],[w257,w7,w300,w17,w78,w213,w194],[w257,w7,w5,w259,w17,w78,w213],[w469,w7,w5,w17,w78,w194],[w479,w257,w5,w17,w78,w194],[w257,w7,w300,w17,w78,w194],[w257,w7,w5,w259,w17,w78],[w7,w5,w550,w17,w78,w194],[w267,w7,w5,w306,w78,w194],[w7,w551,w100,w17,w213,w194],[w7,w5,w456,w235,w17,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 382 [1090680412804865928,16554047737819782642,16149492325834162689,2187425997780213793,6770668384075233372,2345168001925205371,6593516318439004928,9508704934130884744,13462878524597549826,7204833476573050813,15834003022590170108,17369274075119070027,17411100142383215536,13583384814269498893,16554038320566021066,891132938750462913,16166607577812414698,15054140529417433265,6115626752792136981,11911440547515599529,12881947900164043488,16446369497703837920,15408872215768167665,4689889690833081333,3405885002570685726,4565908689227064316,12734115264363634165,17072032549353897856,15903703374862500875,15884474897268384988,6566830299338857728,6049974521251578971,14258329306389042399,12767137798991626996,1892745355216576991,11579892686447971905,4421194792535370331,2157324278611775508,6582856014178083955,13402750578896008628,5550035654541314725,4470768613635174887,12745199103892065181,13672283883859459504,12882201345848638896,392123112205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w7,w5,w100,w235,w17,w213,w194],[w472,w7,w5,w17,w78,w194],[w228,w7,w300,w17,w78,w194],[w228,w7,w5,w259,w17,w78],[w342,w7,w474,w17,w78,w213,w194],[w7,w474,w17,w78,w213,w194],[w342,w7,w5,w17,w78,w475,w194],[w263,w342,w7,w5,w17,w78,w194],[w267,w342,w7,w5,w78,w194],[w7,w343,w5,w17,w78,w194],[w260,w209,w5,w17,w78,w194],[w552,w7,w5,w17,w78,w194],[w260,w479,w5,w17,w78,w194],[w289,w553,w17,w78,w213,w194],[w554,w555,w7,w17,w213,w194],[w394,w289,w7,w17,w78,w213,w194],[w389,w289,w7,w17,w78,w213],[w289,w7,w100,w369,w17,w213,w194],[w289,w209,w7,w17,w78,w194],[w289,w209,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 449 [12694589054011934175,13314293465481946557,15830398273165762784,6602283469773018067,12167776239558262954,11579123127221358091,4567770015150509804,11555395424201067974,15726576152287961180,16116795001226110421,14258338537332390832,4826950465906040314,14034258446031635935,1011967459890954418,7858231508238884076,9999643786175442029,5602562883115062257,17635045968410559967,2476215495739890785,17274734243062072799,348418556942472656,17032033299196781614,1053846521085824523,6565691569603652187,13586175122384892912,14258127872688996130,410442195948740271,810845918905522974,5701070956160417803,18155417154278715327,2370120520433622286,6705573709901749570,2158861324417760093,4259854646610967411,6655453885040954348,7920826159792385035,2357006449511439883,14468028966709014706,1025659828208448194,9275384162628976874,14640641497293070144,12447018984977304754,1049150554961022628,13308383335737586144,2206963656771178117,1119159936454929348,2187549336789897469,12155368355333784032,746294241070308382,12817277918850325512,12721435331167748549,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w302,w7,w17,w78,w213,w194],[w289,w479,w7,w17,w78,w213,w194],[w289,w7,w259,w17,w78,w213],[w302,w7,w17,w78,w194],[w289,w479,w7,w17,w78,w194],[w289,w7,w259,w17,w78,w194],[w289,w7,w259,w17,w78],[w289,w7,w202,w225,w17,w213,w194],[w289,w7,w100,w225,w17,w213,w194],[w285,w289,w7,w225,w17,w213],[w394,w7,w5,w17,w402,w213,w194],[w394,w7,w5,w17,w78,w395,w194],[w394,w7,w236,w17,w78,w213,w194],[w375,w394,w7,w5,w17,w213,w194],[w285,w394,w7,w5,w17,w213,w194],[w7,w100,w17,w407,w213,w194],[w375,w7,w17,w407,w213,w194],[w7,w225,w17,w407,w78,w213,w194],[w7,w17,w407,w544,w213,w194],[w556,w7,w17,w407,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 448 [805030717184226059,2079553134186261259,9980485576314301148,7884991559163972363,17712696966469152236,12163038541014326353,2019387210973469454,2115317100151047455,14245387870766373917,5623688812924775937,14451419813575003016,820212231347155393,13745796096387219640,6648541504072846144,1139674596712930460,15114579346683450845,12808435976940075189,13050139397499008,6560567059184077661,6593271803072777487,6748017046635721200,11945176272613188042,15411138830597250139,6709387174253544914,17708162652739165020,13266509785338698673,2157274746798965189,3311752940422021339,13096500545040277249,15974793160171421885,2120408015487167921,5786616310092537197,13970318900930400261,12735248188324232373,633687793679240368,14183488235670277132,18426987772645786078,13889020366879317936,840496499835056318,795824276466326542,14604823812521469981,2092914236776567022,725289274945185821,15856060536041786786,16190687804370066717,18059963030484144592,13406665926321430301,13886497288741683424,17357067443339505856,60319075280]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w386,w7,w17,w407,w194],[w7,w17,w407,w261,w213,w194],[w285,w7,w17,w407,w213,w194],[w557,w7,w5,w17,w78,w213,w194],[w209,w7,w264,w17,w78,w213,w194],[w7,w264,w17,w78,w213,w194],[w209,w7,w5,w100,w213,w194],[w209,w264,w17,w78,w213,w194],[w209,w5,w100,w213,w194],[w209,w7,w264,w17,w78,w194],[w7,w264,w17,w78,w194],[w432,w209,w7,w5,w17,w78,w194],[w241,w209,w7,w5,w17,w78,w194],[w209,w7,w5,w225,w78,w194],[w285,w209,w7,w5,w17,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 444 [8140590169460370955,8120191386210733924,16193267636356821482,16919192211738836913,2089682879497944256,17008838001216764427,14327603376029436683,13898311494317293746,13900953005458669005,15481698824284251353,6040115110313647814,7060146460509015825,2018639438052802042,18063306718494575371,12685232822851218529,12734112788562774944,14322054358594797248,2088418698072539065,4464685388757648584,14399661039013485515,13093865059622696646,12302494915640197669,720758208954869215,11946546401298393692,5512900453159558174,16554304102197914732,7820735908497091717,13266579232164179020,16302568221856990645,17072032504625241728,2066411135205498635,6637329604921770436,6628276082853666590,6769404770187075419,1045082184812010701,15861127153011137564,1005394224871776170,12113714056095730475,11339492511057109176,17710438570512146186,14258321911396871517,16069104458404323072,14473828064384822485,16122039346125257899,12748034688723697893,169996523591994021,12267342620986989326,818544649961847387,17104090863095122924,5497870463194021024,12685130791618011324,534220951751432]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w209,w264,w17,w78,w194],[w432,w209,w5,w17,w78,w194],[w241,w209,w5,w17,w78,w194],[w209,w5,w225,w78,w194],[w285,w209,w5,w17,w194],[w200,w7,w5,w225,w78,w194,w348],[w226,w7,w5,w225,w78,w194,w348],[w465,w7,w5,w225,w78,w194],[w285,w7,w5,w225,w348],[w7,w558,w17,w78,w213,w194],[w410,w7,w5,w100,w213,w194],[w479,w7,w5,w17,w194,w388],[w285,w479,w7,w5,w17,w213,w194],[w7,w300,w17,w194,w388]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 413 [16555726772105232616,9350570000146914801,14250996456646623688,2025595485473889781,9981636895555305928,9224996885843893276,2684014168216364511,6769049181893278658,9105698869631646254,16166607577812414698,13584486563843836067,17329391709690871586,569106928760405597,6598881807548082702,17319469819843512639,16116313673263787613,13532443729475796949,12153678164797555173,126241590008851082,5621057371178490670,12892150263223021659,14600770072237947557,17501195187846385317,626153446674443869,17896229656489558543,16114211518536441235,6722848973848435474,1007874888689384384,12602724724356505019,15409731450096802560,13776229905554103205,16870021640542543909,14602274042470442417,17302370104285925035,629000617521634909,14036047048838499630,17008805015857070258,8528510422358953483,4493293746602227303,16552618415758470251,936760864652811104,14717997523843435716,17448580753612194004,13814118963875024733,13884807420436265423,12893455995128565198,17008947952615472832,2517162452713212908,11668460]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w285,w7,w300,w17,w213,w194],[w468,w7,w5,w17,w78,w213,w194],[w302,w7,w259,w17,w78,w213,w194],[w469,w7,w5,w259,w17,w78,w213],[w468,w7,w5,w259,w17,w78,w213],[w302,w7,w259,w17,w78,w213],[w7,w559,w17,w78,w194],[w469,w479,w7,w5,w17,w78,w194],[w285,w479,w7,w5,w17,w194],[w285,w7,w300,w17,w194],[w469,w7,w5,w259,w17,w78,w194],[w468,w7,w5,w259,w17,w78,w194],[w468,w7,w5,w17,w78,w194],[w302,w7,w259,w17,w78,w194],[w7,w408,w225,w17,w78,w213,w194],[w200,w7,w236,w225,w17,w78,w213],[w200,w7,w5,w202,w17,w213,w194],[w200,w7,w5,w17,w78,w519,w194],[w7,w431,w225,w17,w78,w213,w194],[w226,w7,w236,w225,w17,w78,w213],[w226,w7,w5,w202,w17,w213,w194],[w226,w7,w5,w17,w78,w519,w194],[w226,w7,w431,w17,w78,w213,w194],[w7,w431,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 427 [17072122456324180780,14829723762696528050,15118793688202463913,7920826162252734145,14749535870655441564,13479186819259372498,12824748164363892748,17716971774337899612,17716895957349270977,13098866594238189332,14079624075945555397,6660175113765212657,2025643513422310765,9549895154572860584,16192833961735359304,2053843937976606195,9638072553352954312,14539248816210703076,12735828725806186725,18155406339180187663,18112717169872362845,15616431643766513147,13884794389774321845,14898101900667826926,12311823223879945677,2161376796694464031,5524330061805390680,17717008040854505564,3899548910843944435,6709340830597232732,6770306482030495199,15115733761468194605,15145358217051069941,17371461128216888563,5718829446442468451,2301898304855070172,14255542427723355615,9634824362373006405,17651259926346325774,16090338861668163425,14898113311987059141,17906806660299411141,859074617941187761,12698124565886098524,16101766103634877942,6772503271349205522,842505117716832127,9677660379878192331,15795536825587974328,9646594188343047647,12745171526356026619,16115654034287221628,17436237773410270341,13840637856419918047,17711730304944659963,14684844033888735069,12685281343148088331,16194593197010237440,11583168]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w226,w7,w5,w17,w439,w213,w194],[w482,w226,w7,w5,w17,w78,w194],[w226,w7,w5,w100,w17,w213,w194],[w432,w7,w5,w225,w17,w78,w194],[w484,w5,w100,w213,w194],[w7,w99,w213,w194,w560],[w7,w561,w100,w17,w213,w194],[w457,w7,w458,w17,w78,w213,w194],[w7,w458,w17,w78,w213,w194],[w457,w7,w5,w17,w78,w485,w194],[w263,w457,w7,w5,w17,w78,w194],[w380,w7,w5,w218,w213,w194],[w251,w209,w7,w5,w369,w78],[w251,w209,w7,w264,w17,w78,w213],[w251,w209,w7,w5,w100,w213],[w251,w209,w264,w17,w78,w213],[w251,w209,w5,w100,w213],[w251,w410,w7,w5,w100,w213],[w486,w7,w5,w3,w100,w213],[w381,w209,w7,w264,w3,w17,w78],[w381,w209,w264,w3,w17,w78],[w375,w394,w7,w3,w17,w407,w213],[w394,w7,w3,w17,w407,w544,w213],[w394,w562,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 352 [16095300494224542764,16122708483647186399,8919033518187478773,6769548915988683581,2720543271535632376,16138172059285961761,13723047899628960417,495187025391525595,4529387065612082560,10164100912857951835,3358958606783179550,12747958264631631245,15697443740576040646,15755244738650640009,15172872383135379689,17127708400201818289,15819979849898786993,13670918404770740363,10799405436551327228,12881073060966086085,9866273026525040128,495265031463365643,7923452434820350369,16054982828896357408,12881898871374855601,15696205226102863301,1010422313979073977,2162224998192100383,12990778814274668255,2039105372501329333,13989786701064435915,6565769000728769732,16717511627103324190,2197762896088800416,6565769000729305770,13107815148649768990,6566923864966394341,17777596719726095195,13022067808215611185,8101402637978504820,11800495472063769451,6582892794902774216,886570318686376424,68860]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w394,w521,w7,w3,w17,w78,w213],[w394,w562,w5,w17,w293,w78,w213],[w394,w7,w522,w17,w293,w78,w213],[w394,w521,w7,w17,w293,w78,w213],[w394,w7,w5,w17,w293,w402,w213],[w394,w7,w5,w17,w293,w78,w395],[w375,w394,w7,w5,w17,w293,w213],[w530,w394,w7,w5,w17,w293,w213],[w394,w7,w563,w3,w17,w78,w213],[w394,w7,w411,w3,w17,w78,w213],[w562,w7,w3,w17,w407,w78,w213],[w7,w3,w100,w17,w407,w293,w213],[w556,w7,w3,w17,w407,w293,w213],[w562,w7,w17,w407,w293,w78,w213],[w7,w100,w17,w407,w293,w213],[w375,w7,w17,w407,w293,w213],[w7,w17,w407,w293,w544,w213],[w556,w7,w17,w407,w293,w213],[w7,w17,w407,w564,w293,w213],[w530,w7,w17,w407,w293,w213],[w392,w7,w3,w100,w407,w213],[w410,w7,w3,w407,w78,w213],[w392,w556,w7,w3,w407,w213],[w209,w7,w3,w407,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 312 [615938467954998188,5905354120126991372,13889320628224131551,495227874404500936,18157111558765334456,14677459659573551004,15144117395116462287,13513099724976602041,13814346224906593480,12347932971956158698,2489002450962065354,12090681449259752299,2159101808518876587,14450316940069791967,17428662672431992206,2237739592516753885,909055377543999987,13240840237628387551,13167041699624485066,14608182726175539407,4592177043002672324,14605428449464536259,12379269537953856949,12343607550712449660,8983429693700638431,1960011749919279740,8956848754711632923,17049502822640151917,10869638750953450476,11738837537243171721,12012989075257993867,13310404690663155898,10054473742413499304,45291884665940510]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w498,w521,w7,w17,w293,w213],[w521,w7,w100,w369,w17,w293,w213],[w521,w7,w100,w17,w293,w213],[w209,w7,w264,w3,w369,w78,w213],[w565,w566,w7,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 993) (nx := stop_x_5) (decHints stop_P 68 [10055271355288338936,10164161517260409691,154000944556366733,17518737145254840496,15789182884303969585,4751544290668940062,16111869034243873755,4221088518]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ (((stop_d_6_7 ++ stop_d_6_8) ++ (stop_d_6_9 ++ stop_d_6_10)) ++ ((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ stop_d_6_14)))) ++ ((((stop_d_6_15 ++ stop_d_6_16) ++ (stop_d_6_17 ++ stop_d_6_18)) ++ ((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ stop_d_6_22))) ++ (((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)) ++ ((stop_d_6_27 ++ stop_d_6_28) ++ (stop_d_6_29 ++ stop_d_6_30))))) ++ ((((stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33)) ++ ((stop_d_6_34 ++ stop_d_6_35) ++ (stop_d_6_36 ++ stop_d_6_37))) ++ (((stop_d_6_38 ++ stop_d_6_39) ++ (stop_d_6_40 ++ stop_d_6_41)) ++ ((stop_d_6_42 ++ stop_d_6_43) ++ (stop_d_6_44 ++ stop_d_6_45)))) ++ ((((stop_d_6_46 ++ stop_d_6_47) ++ (stop_d_6_48 ++ stop_d_6_49)) ++ ((stop_d_6_50 ++ stop_d_6_51) ++ (stop_d_6_52 ++ stop_d_6_53))) ++ (((stop_d_6_54 ++ stop_d_6_55) ++ (stop_d_6_56 ++ stop_d_6_57)) ++ ((stop_d_6_58 ++ stop_d_6_59) ++ (stop_d_6_60 ++ stop_d_6_61))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_7 stop_l_6_8) (LevelN_append stop_l_6_9 stop_l_6_10)) (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 stop_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_15 stop_l_6_16) (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 stop_l_6_22))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append (LevelN_append stop_l_6_27 stop_l_6_28) (LevelN_append stop_l_6_29 stop_l_6_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33)) (LevelN_append (LevelN_append stop_l_6_34 stop_l_6_35) (LevelN_append stop_l_6_36 stop_l_6_37))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_38 stop_l_6_39) (LevelN_append stop_l_6_40 stop_l_6_41)) (LevelN_append (LevelN_append stop_l_6_42 stop_l_6_43) (LevelN_append stop_l_6_44 stop_l_6_45)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_46 stop_l_6_47) (LevelN_append stop_l_6_48 stop_l_6_49)) (LevelN_append (LevelN_append stop_l_6_50 stop_l_6_51) (LevelN_append stop_l_6_52 stop_l_6_53))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_54 stop_l_6_55) (LevelN_append stop_l_6_56 stop_l_6_57)) (LevelN_append (LevelN_append stop_l_6_58 stop_l_6_59) (LevelN_append stop_l_6_60 stop_l_6_61))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1379 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w393,w59,w2,w3,w17,w78,w213],[w59,w2,w3,w17,w78,w213,w250],[w208,w59,w2,w3,w17,w78,w213],[w263,w59,w2,w3,w17,w78,w213],[w59,w2,w17,w78,w213,w194],[w251,w59,w2,w17,w78,w213],[w59,w2,w3,w369,w17,w78,w213],[w59,w2,w3,w369,w78,w213],[w392,w59,w2,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 455 [17888547619751612116,12974498108747469878,6865806962474633657,13813736673151491656,5827588585517162063,9510511430987139009,13906006440868283892,6898585525149209273,13813529118543701497,1093046774130836479,18099898703843922620,18364229827096747969,9455315109283841155,5729697731876335844,17602257335238886386,17358143966029561731,5746512240190369667,3110740836841665268,3110654113865413769,11187199673245604169,12890573112678761627,18105727193845997055,14055259123796206843,6910203390792769073,14142401280684289866,4485197383727641025,17884760926944556007,8036733953290729526,1026742063589685379,15345166323089813736,3978705434367182447,9534041761634792500,1151765977869090943,9509705475515783539,13443043345164318900,17619000388142864562,16468406269150229302,11212798752379870096,10020109011358682009,9507205326486694365,13678193216862642399,5238219590920427704,3137676517987366027,13678527780125679243,15268571723486247103,11077083622112016829,3165339279506005262,5202652295627060267,17960893643773287241,11022762460600352643,62358864591892607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w267,w59,w2,w3,w78,w213],[w567,w7,w3,w369,w17,w78],[w7,w2,w17,w78,w213,w194,w348],[w7,w2,w17,w78,w194,w348],[w392,w7,w2,w17,w78,w213,w194],[w267,w7,w2,w17,w78,w194],[w251,w7,w2,w17,w78,w213,w348],[w251,w392,w7,w2,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 398 [13540401663845339033,13284877284063943097,9360934885287412200,15125533844215645652,4806547931072956605,13310588485733401268,13094415739400236549,12268962655817647544,5023118474811537988,9990173871283675146,15040514357075421770,9496751011629486257,18108899079451622414,9331208549873396676,6579676079986592712,1061805713871100923,13599888115538115720,13594886212544088232,14673342262500129724,13016585603342060424,12915404310345535952,11548836631080925868,16466825177079081472,1029088219518526592,12990707941530439583,11465113580543953104,6576858425948260494,9644735196597345604,14568722607092250717,4291794236502391995,12121495573205039160,9952253538009226884,3524779922100630475,17424951491013327427,5023125760755493072,62957158560]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w488,w7,w3,w17,w78,w213],[w209,w2,w3,w17,w78,w213],[w479,w2,w3,w17,w78,w213],[w7,w489,w3,w17,w78,w213],[w360,w3,w28,w17,w78,w213],[w5,w3,w28,w17,w568,w78,w213],[w185,w5,w28,w17,w78,w213,w194],[w185,w5,w3,w28,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 391 [16937561784926403652,3281766832205772980,10321760737571867613,5609436461339818170,15926432494144921374,10033542640530328571,5608261219623941150,16801690495267957131,10027463213683618480,10018451291193119246,9204416587581927913,10682146661158361085,9531884660450036526,12818404022474937017,9849910452306219496,1029220898949308043,11513901863387313641,16437728653468798921,10024624303229548721,10028124986197880203,5196744439248816939,16769127985100485725,12807868878942682577,6781046794000976577,2485791426007407394,1993998540683811694,12732205792861363116,5512889846084174369,13992320014813249768,12746396700544077348,4767540437057413810,2581164080052011596,1042619473672262610,1113020442974138616,15252903916400165413,1965854423823691306,2919474421898641844,1028160198877651524,21464845206733979]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w203,w211,w3,w28,w17,w78,w213],[w211,w3,w28,w17,w78,w213],[w203,w5,w3,w28,w17,w229,w78,w213],[w203,w5,w3,w28,w229,w78,w213],[w5,w3,w28,w229,w78,w213],[w210,w203,w5,w3,w28,w17,w78,w213],[w210,w203,w5,w3,w28,w78,w213],[w203,w5,w28,w17,w78,w194],[w203,w5,w3,w242,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 377 [11578952684992703660,2004996788964946971,16414154720869093166,11652993674506850737,17854464164374519323,18071286260442209240,2011732039937825600,4331245322389678862,800245572277411355,8938250315535948574,13457242557886696971,13457242502633013473,14602853491848362689,15629194888538612151,1102508956577637423,13551097341564418297,17871051715748594175,2469377480717559309,4936507816424239332,18234788476797340748,17635082389986197428,5480650146542732297,16725845991386906548,2731516799192580338,16356315341508493554,11394639550529791174,12876849126259379276,9151592837748538073,15346011053062233934,9017587435577606078,17430163105435942836,2183718032994471680,18428646116358601231,16480346696296954624,14590757859347025619,13543460972634586119,5621353274292468575,9173278033278969802,10339703887496732163,4328505132714619325,11238716248763384034,1953155048801213275,11171664532878564220,11181077779815858463,11194557358077501531,170484507279887]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w203,w5,w3,w28,w369,w17,w78],[w133,w7,w17,w78,w213,w194],[w133,w7,w3,w369,w17,w78,w213],[w7,w5,w242,w17,w78,w213,w194],[w7,w5,w569,w17,w78,w194],[w570,w7,w5,w17,w78,w194],[w267,w7,w5,w28,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 388 [2500108038317336516,14394663313042711595,6565689902498301367,17442162854668188031,14684932144735969351,10149739775275027435,630744933533035549,15788808695572587854,15120008757747245104,15781146753355333041,2112700414344421405,14679925130498856221,16769940156751464394,12702600846894173698,13308383587654651996,11231148565790924296,39140452383886235,4517724726486076467,5765591602514571826,13901962138676153525,4412772209761459720,10312681558970784556,15803410046527623440,1012664857687883995,135457861333801813,72358744777498161,4492557153473184225,5860259404974002193,1504341165887262683,16158121625509216480,15816147870864331729,6396498719143093534,4791357134955600702,1796972539518573698,181272347043577088,9635552592424075300,6557278441550515720,599234111625984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w490,w7,w5,w3,w242,w17,w78,w213],[w7,w5,w3,w242,w369,w78,w213],[w267,w7,w5,w3,w242,w78,w213],[w7,w5,w3,w571,w17,w78,w213],[w570,w7,w5,w3,w369,w17,w78],[w394,w5,w3,w28,w17,w78,w213],[w572,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w491,w17,w78,w213],[w7,w492,w3,w244,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 455 [13668472158182027954,1566338492124492873,5452534299449016240,5023117474333897394,13241069651802212336,395206293880944577,12694240306914002347,13383203720341957378,12838391309894531765,148143945163678386,12747509293225486768,9635484412631206692,13024413004280770056,336409956458962437,13820136289510095902,4389608768689298347,13533844904535262699,12877123787500348117,12686641378759455922,14573653549390245384,11942037682976926467,16954529517686874,16952704701277647963,17449682408377175732,2252011191588036593,18428647151501373375,1029840748391955299,12773551045596585805,13525642276142587582,5408459239556075467,3255358357673689163,16161101614968163261,2259450249007708098,12691399111602057231,13092578410032213684,5458305297967488517,13108622473984063675,3098503962737893470,6570116052127796043,63633903432052013,14644242217511432974,13670692314588877023,14468865742368755725,16558430366088621496,12816043594747958531,12705462818903806429,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w185,w8,w492,w3,w17,w78,w213],[w59,w7,w492,w3,w17,w78,w213],[w203,w7,w492,w3,w17,w78,w213],[w7,w492,w17,w78,w213,w194],[w7,w492,w3,w369,w17,w78,w213],[w7,w506,w3,w17,w78,w213],[w185,w8,w5,w3,w244,w78,w213],[w59,w7,w5,w3,w244,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 402 [9496825993431674040,9489357143019041739,15769102423612949219,9061093136732844986,13370123769825767671,3958916121432461548,13482965551310228427,12804493688787960495,4247769301424718642,12804220664561121683,1963835213120212531,13838947821225697051,5821901478929674680,10028105407808986894,17357385043010576267,3653177620121238336,15109588577634463488,1963833334249405146,15974799212094031023,16771938404367446481,14822122434768002481,2110496849491942920,12690675095461157661,5896651538509464029,12419514636504207051,13315332424972194527,16770200805650970811,13502037747176353793,13677680389302509660,626247238142180283,2188691951162473392,1035763171990417891,4520256932938693628,13505484647416355760,3810624431227384288,1006326789909308194,16652933880966230986,13230339081630322560,4299567981132755193,3460090509085291859,13778564783390538510,12741722277399962174,8626568879027466787,2876550011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w185,w7,w5,w3,w244,w78,w213],[w203,w7,w5,w3,w244,w17,w78,w213],[w203,w5,w3,w244,w17,w78,w213],[w376,w5,w3,w244,w17,w78,w213],[w7,w5,w244,w17,w78,w213,w194],[w493,w7,w5,w3,w244,w17,w78,w213],[w7,w573,w3,w17,w78,w213],[w7,w5,w3,w358,w17,w78,w213],[w7,w5,w3,w358,w78,w213],[w59,w7,w5,w3,w17,w78,w213,w247],[w185,w7,w5,w3,w17,w78,w213,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 390 [2177490566706962994,2499765469697952546,2531738839239039771,9172834392416680780,13452852403102701766,15686935717008884941,8999649972484767770,4541367807219331196,7124428672078951419,237665168601232818,16153051769582615566,6581498422321622515,2375004914274140687,2576906932845294560,1009775961469828110,16095305084749463783,3594008570946943936,316060123081158323,13901970814175851856,4433281400154365448,2162076556054965309,13430542360074871519,5788548348094062093,5765268103548054335,14742021002424700123,14680538292092404059,14203809978772561503,3295277368536206943,2010047726708964283,4337949523584347061,14681670265747487819,12761161671278906303,13672272425694653278,1492012802631392045,4472898773300796331,2166774244017328611,2168699745750008293,2223606334055848933,12692205383808055265,2563026144654652270,517341914022458127,16134995273166603660,4114923156866543986,2175747611373810]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w203,w7,w5,w3,w17,w78,w247],[w203,w5,w3,w17,w78,w247],[w7,w5,w17,w78,w247,w194],[w7,w5,w3,w204,w17,w78,w213],[w7,w551,w3,w17,w78,w213],[w7,w5,w3,w235,w17,w78,w213],[w59,w7,w5,w3,w495,w17,w78,w213],[w8,w59,w7,w183,w3,w17,w78,w213],[w8,w7,w183,w3,w17,w78,w213],[w8,w393,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 389 [16085747708579733248,3530186278336066930,16069902163582859779,193715494225657698,12817421453729378347,11592383050762334210,1097802990641163770,3311781734837615359,969082453748046791,16188767729613426179,8277434880875474959,9083605275628648318,12686271723745425379,10110259137741737998,12718974430384539104,1009879570107466221,16135005889909555261,17834161251164528736,13528744977608077418,11939300705278348218,16167557412610289674,13536653558246915029,6564046990315140436,14680538292092526683,14203792386586517087,3295277368536206943,2214452420295016123,1061455037946968941,18182439290883322083,16933688594357025979,15842496586476052149,13019911727470534066,1060811579590577594,5452489952285864720,12364800560849451949,9515871864904998171,14635515288062991131,7862083920189959340,13718772862569614094,13459791213962472947,4259138621955554993,16960192306027891467,14635557473148256943,41654607541]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w8,w263,w7,w5,w3,w17,w78,w213],[w8,w59,w203,w5,w3,w17,w78,w213],[w8,w59,w7,w5,w3,w369,w78,w213],[w267,w8,w59,w7,w5,w3,w78,w213],[w8,w5,w3,w17,w496,w78,w213],[w8,w5,w3,w17,w496,w78],[w8,w7,w360,w3,w17,w78,w213],[w8,w7,w5,w3,w17,w568,w78,w213],[w185,w8,w203,w5,w3,w17,w78,w213],[w185,w8,w7,w5,w3,w369,w78,w213],[w8,w360,w3,w17,w78,w213],[w8,w5,w3,w17,w568,w78,w213],[w185,w8,w5,w3,w369,w78,w213],[w8,w203,w7,w211,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 413 [2074401049532513355,11181570758204895837,17756350767901826831,11675289761328156651,11185167103910940416,13031926945939804895,5443437641233345319,4790576116705377295,4157072191955612509,13194281091392545310,13297669409968144617,3004742482278661809,3102588140301188398,16405521195679324971,11177428371173489344,14923711447940314011,2515743745813220038,12897498072289811294,10529672901225554409,3084044129522138059,796694148888704178,1973615069136386939,1957590412673358795,17356621274270512098,12835261973721428406,10021982901065423651,6679329794249847931,8076907002981985515,2561527072164999323,14958916004541594031,11176574365149662023,5629977596314563000,16085462636424862475,1021950355504871152,2429722243617645291,1948664372461765886,14631979942983011087,5512889780304720420,3108306089682202856,2493671416544748075,1090713324156668687,17416023119991088267,1046181034087079850,5543665032403389199,1876616532094786459,13408468293781666331,265960527026501580]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w8,w7,w211,w3,w17,w78,w213],[w8,w203,w7,w5,w3,w229,w78,w213],[w8,w7,w5,w3,w229,w78,w213],[w8,w210,w203,w7,w5,w3,w78,w213],[w8,w210,w7,w5,w3,w17,w78,w213],[w8,w210,w7,w5,w3,w78,w213],[w8,w203,w7,w5,w3,w369,w17,w78],[w8,w203,w211,w3,w17,w78,w213],[w8,w211,w3,w17,w78,w213],[w8,w203,w5,w3,w17,w229,w78,w213],[w8,w203,w5,w3,w229,w78,w213],[w8,w5,w3,w229,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 452 [14680551417771137803,9190592832168839963,1998385133502184374,12807306817267937706,4048157424491805376,1991074557913227035,14684860886504172523,1949508038810082059,3313745259759995675,4956246493423980887,11004749248326597647,1048138575376593444,2443233377235204940,1152110392486137636,3153127239881654236,14538038515130498350,1081130126087237116,2676564240387858938,13031929041198142175,16283239360925205178,931401774737832463,15712965933672756751,15123644718162747636,15713026054952916951,17122965970823885566,68450159217790991,12645440281632698383,3099247068307058884,840497036254494763,1043723471889218172,16699552648109960698,18185471519605103089,17419573377636436922,16085798056176061424,12250046270627566000,661457157766478972,1948838717362909407,3349567735390215115,12732167360656331487,12732167287760136128,12731924295588036273,16190916412593713585,13745462932428403123,12735829760992257984,18104190551229014448,18144773169423867770,2249880008717716609,17490858040419545336,10583456118646489701,14265431084542062548,7348695759976565855,1089451048261583090,1045393733118641359,3314609536627769823,1117445293243956569,14187113922296868831,15839120036004353220,10367953216425451055,982739371200]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w8,w210,w203,w5,w3,w17,w78,w213],[w8,w210,w203,w5,w3,w78,w213],[w8,w203,w5,w17,w78,w194],[w8,w203,w5,w3,w369,w17,w78],[w8,w406,w3,w17,w78,w213],[w267,w8,w7,w5,w17,w78,w194],[w7,w5,w3,w369,w17,w248,w78,w213],[w7,w5,w3,w17,w248,w78,w213],[w8,w5,w3,w369,w17,w433,w78,w213],[w394,w8,w7,w5,w3,w17,w78,w213],[w394,w8,w5,w3,w369,w17,w78,w213],[w394,w8,w5,w3,w17,w78,w213],[w8,w7,w3,w369,w17,w407,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 451 [17465767641750680560,18144926964383330908,18207922649002336240,71159830479310752,17446840452363812110,14925483166274649377,2300671987017527259,68151033304396530,18018885590927339535,1095202547484716508,1081142717819515104,1058398598804119792,13105552078911105806,14590727073022287362,1105965703365652727,16081929389155626495,8982370145756186369,16676862367887770855,13186274993085840897,65248382953779424,2517779038741903743,14397743030443818767,3317322298771883447,3730014427211042651,11186082631490682028,14117566702592570267,2205386868540631866,3596601366412008364,12284864797114229659,2306365209073064828,15142175079941505629,9799934494017332179,5501991766426918944,9825587759686094849,10051186640782631424,11736199553576197897,17618890160282777780,8001154000536464252,14678817642299268619,560634071818946511,13743862224060071600,6587127933935758850,15538226916365155584,15064751880008940507,2493778073554174388,6556877991440203445,2462080196948914239,5760658776798335244,12804878257889095164,11212603164899732289,4629433175398878242,17643589646207859380,18383628743032639920,16096980247655419889,18226543759292955298,3310635939470553468,13599194656045445002,177]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w8,w7,w3,w17,w407,w78,w213],[w370,w7,w5,w3,w17,w78,w213],[w8,w479,w7,w5,w3,w17,w78,w213],[w8,w7,w300,w3,w17,w78,w213],[w59,w7,w183,w3,w268,w17,w78,w213],[w7,w183,w3,w268,w17,w78,w213],[w272,w7,w183,w3,w17,w78,w213],[w393,w7,w183,w3,w17,w78,w213],[w59,w7,w183,w3,w17,w78,w213,w250],[w7,w183,w3,w17,w78,w213,w250],[w208,w7,w183,w3,w17,w78,w213],[w263,w59,w7,w183,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 483 [12804220521868747192,1998395566160593131,13266093480042237549,12804211734015345633,1985734156218380722,3182949454056196988,13744618873562057499,16986630977439353636,16943301221064440960,1021573559211046379,2309928885988212044,6593798012422465711,5899752898924109960,1956735670171683819,16983559227036317131,13236725040862173568,12802070968464893649,16292653576867721905,13960805565396529585,12644997439056622274,4052020907719990830,3736349357152457362,12837000206243937083,13672562037584636195,15581192173720416269,13459449173035934452,18137920754075548595,3311200857298299437,2198902169014730507,1039552766207212491,17560013093943884603,9800074523376298797,18066951706678538043,13454687650697657133,13452455132529372659,12325909814509776378,17946576518770310075,16090705116216929168,12343710906686764722,2662260336277659130,11181867344410156975,1287935561331028703,14640634709322833399,16109586883914085087,4340357312631574722,14042042611462435407,11218672898975915777,16076710816345997248,3312048840557589698,4897878858797398140,18065134014028169951,15865612750926363693,3312868742878387995,7906998460594736604,18068374493313330619,13275269752409760797,2664648523506236090,15194878158902267818,25715014504793025,12339069075008212395,6714287510326009771,3312708806140472141,12325469390836739949,3312629383250703531,46084054941]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w263,w7,w183,w3,w17,w78,w213],[w59,w203,w7,w183,w3,w17,w78,w213],[w59,w203,w183,w3,w17,w78,w213],[w339,w59,w7,w183,w3,w17,w78,w213],[w376,w59,w183,w3,w17,w78,w213],[w574,w59,w7,w183,w3,w17,w78,w213],[w59,w7,w502,w183,w3,w17,w78,w213],[w59,w7,w3,w17,w78,w213,w504],[w384,w59,w7,w183,w3,w17,w78,w213],[w384,w59,w7,w3,w17,w78,w213],[w59,w7,w183,w3,w17,w78,w213,w194],[w59,w7,w183,w17,w78,w213,w194],[w251,w59,w7,w183,w17,w78,w213],[w381,w59,w7,w183,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 517 [2589828930535606985,13606182871909660825,18136481248707095539,13528763661105884461,8786772320611646139,15195953615807379503,2158599569045073392,16347888723857366866,11398039885240479222,16090705795816809183,11149130703460760802,2159773086959984556,15112595334429335410,10669025515532300989,7740439619934679775,12889244056981281563,16806298919520513533,5705484527400332784,18291073976448185055,12807636839168966445,15770147606302233073,16113648505386561744,16081778948793301746,4467556396056900319,1170357624977493760,5307486360950670303,12877937491926764217,1963637545850854385,9164292636194605851,5976790035917302474,1084553518023187227,4680933120357036468,11041490314751905563,12950327029168416920,17350587720355798320,13187629955835436077,1993852390800748760,12952356658879926237,14988221138224263601,13308613752977564656,15110336176041545953,940566492897923517,1016559029089700642,12365102384604360157,17492789827012148729,292468012270435885,1020924094252620045,1953345822155153933,13482399853979667339,3310392072786898285,13310584089151999373,15794039165577715153,1127012679991292112,12735259659836903636,13453908909713568691,16113648516680512435,2008673538334113027,11146430928051562031,4308602593570724829,17776515921497295675,16094789697580014381,3312084026020197074,14086120212626923390,10589002594648267829,3313227519740475695,4465529381895651263,278956942464638017,17731761697913159897,1432005309616845117,11236975618927051513,18308222999972287455,17303920015725289362,9668971054715834941,3414557690615006767,5749722924359809158,12889033770758038782,10245112814354836983,5731082260362237427,16090224650333789694,17352606301751211523,16087488945991922237,7079087552709129745,2584850072985801183,15112197242279867320,16085136993619410109,730673383761567218]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w59,w7,w183,w3,w369,w78,w213],[w267,w59,w7,w183,w3,w78,w213],[w203,w7,w183,w3,w17,w78,w213],[w339,w7,w183,w3,w17,w78,w213],[w7,w502,w183,w3,w17,w78,w213],[w384,w7,w183,w3,w17,w78,w213],[w45,w7,w183,w3,w17,w78,w213],[w7,w183,w3,w17,w78,w213,w194],[w7,w183,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 479 [18066975719840395753,10037040039434632237,15986312691995822484,13455289701413007917,17640857819371591866,18292138161064616253,16119014158842566976,10038120811964582947,16130818482364978191,1047969321024656850,4465810517570140173,15964031691151105985,11653643001199928287,17563796513457585656,16794835582310679357,13525913729595817456,12442526283440645841,13457242216639179547,12482918980123488689,3692375214069317805,12974654280185426911,4679722921233694193,4734425123698582495,7907102247274918840,2584832177714543469,782170323024530125,4465376064400212208,16076514710374309779,10499033243221621555,9276240120501745947,795997206518576095,12701240627899707576,13505656937518480888,13528025889345571646,7885164179122681563,10069261375204039611,12964659059586763531,10068654258594233265,16986790403166145467,7885164179391117011,13527890484024589243,13526994261991275452,9491401892174030552,3236834602581216203,9489621767062814764,4268018041776475033,16936820195946543883,805067825164979179,13493978500359565536,4254559194550352651,820482755390533816,809252906259415224,859074358024046828,17036479045376391947,14644311580030568557,13749138590422776143,4464109790535302640,12733297804780494723,4463263771426611379,793552584404831012,4254604490252214027,17042814993952923403,2063842633352208364,14140724219654430492,4890887252522842939,16072200160237629629,794109073665478467,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w251,w7,w183,w17,w78,w213],[w381,w7,w183,w3,w17,w78,w213],[w7,w183,w3,w369,w17,w78,w213],[w392,w7,w183,w3,w17,w78,w213],[w393,w7,w5,w3,w268,w17,w78,w213],[w263,w7,w5,w3,w268,w17,w78,w213],[w59,w203,w5,w3,w268,w17,w78,w213],[w505,w59,w7,w3,w17,w78,w213],[w59,w7,w5,w3,w500,w17,w78,w213],[w270,w59,w7,w5,w3,w17,w78,w213],[w59,w7,w5,w3,w268,w369,w78,w213],[w267,w59,w7,w5,w3,w268,w78,w213],[w505,w7,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 441 [858921710564114616,834556678929167336,16499079483308428043,3737957957529181707,805033876082386170,13262550050234305324,9391095394548551360,12442384802033437451,4326617900987976507,14680249979487849275,13598772713084741342,50316739072996284,17008701077931428622,12442206668264835976,17740769212793860831,10068795029526328125,9849373384604629930,4254682853517798203,11146782772717025464,16842261789586328507,16117447020608461491,4268155411753385922,7893523424975100600,16101281239732435821,13297722455932152883,16108129381153783288,1143222775263630419,12835043594995056123,15443932790690542797,6043551927528381108,16090476522236958920,9437948186561018195,6043748502605712477,6043713318207078924,16518630275209448493,17671547936050983199,12878270401505037499,12804783575489690002,13505571507718673208,10030542480522761183,1953188116439183795,12710247825054327539,12682572963073872312,1132579243370950926,13453573818415783602,16070317421531888343,1602704580040145747,7196633797396324098,13586600842817322480,15171380698542203871,13743788401368807349,12886183642621410395,16505335296988208059,13510325955188170289,844092790462932333,1012282407710]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w59,w7,w506,w3,w17,w78,w213],[w59,w7,w5,w3,w17,w78,w213,w271],[w59,w7,w5,w3,w501,w17,w78,w213],[w272,w263,w7,w5,w3,w17,w78,w213],[w272,w59,w203,w5,w3,w17,w78,w213],[w267,w272,w59,w7,w5,w3,w78,w213],[w394,w59,w7,w5,w3,w17,w78,w213],[w394,w59,w5,w3,w17,w78,w213],[w59,w7,w396,w3,w17,w78,w213],[w59,w7,w5,w274,w17,w78,w213],[w210,w59,w7,w5,w3,w78,w213],[w393,w7,w5,w3,w17,w78,w213,w250],[w393,w7,w5,w3,w17,w78,w250],[w393,w59,w7,w3,w17,w78,w213,w395],[w393,w59,w7,w5,w17,w78,w213,w194],[w251,w393,w59,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 511 [18198091416315937675,7906969694101366067,3653655007144426349,16082833154757040939,1994440486099170659,1088616992004586267,3314035492150948276,3596970972374469659,4463692969528419295,12889156642786749302,13126624026372782274,13814715804810421137,12811786616494224330,5538061452260012074,16078596404713972703,4465803158915298659,16111132818096129638,7196688698938501987,10058986219103976397,13338277469101040251,17743602261276097204,1495129870020841025,13453576673152250292,283938890810963895,10516375356131949327,1057023936832356831,8349477633451389919,12930924883514703345,13338285008076226794,6142330173182819227,13505571507935054763,12876269285781487089,1972824820159722161,15967824386565479202,1984793576595513115,13677916655285548047,12949171500445568058,15842380235895523523,4255392688618122007,4268020697881293027,8841144633654489319,1926053322187830239,13021237693276486731,13239096054348100026,3311851805967299250,18064535874848926555,9745217687346129664,5292820200071211947,13203985058096393131,15509830266327575373,5618027223242984875,14247088770556092331,868646133588049398,15759497146332709855,12302350898880494260,12359915807280521387,4464056652335373147,7511432841909892168,3410058864168659636,940877722245676533,8349396695218236173,18289606767583359184,17336674869799095587,16662742156999333693,16120703012336280311,4464827652958635698,2827680883882130328,5545056439359665119,18104796223503839967]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w7,w396,w3,w17,w78,w213],[w7,w5,w274,w17,w78,w213],[w263,w7,w5,w3,w17,w78,w213,w250],[w59,w203,w7,w5,w3,w17,w78,w250],[w59,w203,w5,w3,w17,w78,w213,w250],[w59,w203,w5,w3,w17,w78,w250],[w339,w59,w7,w5,w3,w17,w78,w250],[w376,w59,w5,w3,w17,w78,w213,w250],[w59,w209,w5,w3,w17,w78,w213,w250],[w59,w7,w5,w3,w17,w78,w250,w194],[w59,w7,w5,w17,w78,w213,w250,w194],[w59,w7,w5,w17,w78,w250,w194],[w251,w59,w7,w5,w17,w78,w213,w250],[w381,w59,w7,w5,w3,w17,w78,w250],[w59,w7,w5,w3,w369,w78,w213,w250],[w59,w7,w5,w3,w369,w78,w250],[w267,w59,w7,w5,w3,w78,w213,w250],[w59,w7,w5,w3,w379,w78,w213,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 453 [6781291547179400123,12748492883554803387,1998387516336827326,15126379386430562241,16265714457936534454,16221643830567714359,16252451858290589265,9502554938600562259,785946238092701117,15448555821417038908,12370056650495488192,12723758652124749664,17348414089081110778,10311340948718275373,16098976742655261366,15048096317144167315,16098466511385395296,14603084379769929138,13093877334660071427,18056021180320999109,16129991695426107709,4463247413078785683,4464526638912364314,17442259103973105466,3410052647617814304,9961395162938471221,18063985572321010655,16946470055557704253,11808370036328952138,12710460791815028219,877634715874360001,15725995985985323258,4465753525170599567,13836124701814153194,1004500487996746515,4674495555089522580,15758687998999531001,17300646089489309476,4464074244156946493,3115914458221976778,940481887631291359,12961248874380656191,8880525292651425269,16099343216167140522,39193131224005251,18329557291126862815,13611002048546650941,2436064627106445615,18281201376438297567,16072289338622208829,15979268318184733248,17493071513850494448,14114038191855975485,2484929204788674037,14114153954879517663,18141589654845310153,17628992057848492562,7082260047179294781,3530474524145219597,1908450905739443202,13559761218267304636,940476049987470346,1008458730116610318,7564563809899372420,12370205299222765483,16088172177731370044,2209935718941651923,1057023937257600303,12343538283627482507,17785805373267238670,337139810888811533,5398740582323427508,13246176948982333611,83199895927489]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w203,w7,w5,w3,w17,w78,w250],[w203,w5,w3,w17,w78,w250],[w7,w5,w17,w78,w250,w194],[w7,w5,w3,w369,w17,w78,w250],[w59,w410,w7,w5,w3,w17,w78,w213],[w59,w410,w5,w3,w17,w78,w213],[w59,w7,w411,w3,w17,w78,w213],[w59,w7,w5,w3,w510,w78,w213],[w208,w263,w7,w5,w3,w17,w78,w213],[w208,w263,w7,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 404 [12952881026412968448,9745220844730171642,13905508227142848091,17610845460562313450,193702074521639872,13555621618858912270,12250547636663992821,17754248423599166431,17502603145017474365,7972744549903686973,15267021338808805979,11736427908649182655,16427949207396985802,12168756986998840252,12961372225959254894,16146495510034660853,12745445734481920981,13154922110662654542,12892305590747613956,5621548830526671525,64663037623864923,5403244181886880587,13751665435696765792,13020183620027919206,13162629733020601018,15544935752069658801,10445732866388638388,7267321476086553270,15424453920167738038,11221206180996627124,13482399853979696155,12890391752438672749,13308613754900099506,1953192363798950113,16419873402637757869,12804876251497905652,12370062980631018161,16477264397363822667,13022926557779213808,15110057439664556730,13237280910866442932,4463212227398513847,12338748616409615406,10249613106704201136,18066951706762666975,1057055861087645245,13708379930672381708,16060926841749038047,16912376899914975924,180008145]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w208,w59,w203,w5,w3,w17,w78,w213],[w208,w376,w59,w5,w3,w17,w78,w213],[w208,w59,w7,w5,w17,w78,w213,w194],[w208,w251,w59,w7,w5,w17,w78,w213],[w208,w267,w59,w7,w5,w3,w78,w213],[w7,w411,w3,w17,w78,w213],[w263,w59,w7,w401,w3,w17,w78,w213],[w59,w7,w401,w3,w17,w78,w213],[w263,w59,w7,w5,w262,w17,w78,w213],[w59,w7,w5,w262,w17,w78,w213],[w263,w413,w59,w7,w5,w17,w78,w213],[w263,w59,w203,w7,w5,w3,w17,w78],[w263,w59,w203,w5,w3,w17,w78],[w339,w263,w59,w7,w5,w3,w17,w78],[w263,w59,w7,w3,w17,w78,w213,w395],[w263,w59,w7,w5,w3,w17,w78,w194],[w263,w59,w7,w5,w17,w78,w213,w194],[w263,w59,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 484 [766701856341876555,2305348186109170399,4463616845059848889,15194915610915773225,4273421223697777825,16070148396946308596,4463296976571988195,5214673545664388927,7420212408064660191,9050183687910847455,17584970147082728415,18211356212358500157,13483216446207144416,13487505435867921387,2214396677332056877,16193656863898602416,13728061343516048305,1985874095851409848,13708377874860153739,16983322378234707446,9601094628977353712,15482163520748413919,12789728155122211766,6981063967241319089,1953345822172848667,4466150120062030265,17573009728352804799,6979765282397075646,17572892030118346227,7268314954132696575,15195017832665088991,10127534790080852918,1153341233357010259,16096770198995185891,15253946179484790788,5617976987129623472,16096494198643259168,12123114942906009843,5743865115364606655,1021748329449698480,16100285425796833036,351053061083040419,13245894775647942192,6801642030537981430,7767983041267687275,351275707250232683,17843033760838891110,3390396403984658509,941887701816941254,4463635129787878413,3409820809783354031,16095209396416927192,17883552194167503108,16082922556763725698,14428963862884891635,4467434349457236703,13476141727156167822,4466731764471952463,16076832685368270840,351242078614571507,16136483178486579790,7067518980666474516,3311013101694742726,16072310565427797886,5619588303612560916,1504000055049018737,14791620295485519609,1504133341234126797,5192086410548563453,17376258463293014239,4777755924592796237,2656950392313947359,10053973331447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w251,w263,w59,w7,w5,w17,w78,w213],[w381,w263,w59,w7,w5,w3,w17,w78],[w263,w59,w7,w5,w3,w369,w78],[w7,w401,w3,w17,w78,w213],[w7,w5,w262,w17,w78,w213],[w339,w263,w7,w5,w3,w17,w78],[w45,w263,w7,w5,w3,w17,w78,w213],[w263,w7,w5,w3,w17,w78,w194],[w263,w7,w5,w17,w78,w194],[w392,w263,w7,w5,w3,w17,w78],[w203,w209,w7,w5,w3,w17,w78,w213],[w339,w59,w203,w5,w3,w17,w78,w213],[w59,w203,w7,w211,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 432 [4464791987550913503,14475377673925441759,12327002774408781584,3310971725403554783,5240136814315179166,2209942207904566030,5616528271845748964,16912382996238360498,13525079045913097427,13483234038460297915,13487523028053965803,18211184431484091181,12761994981803157681,7862927737447833360,15789112204268659131,15789211542882476318,6824619875594505294,1476637440619110363,12370083348348144654,3103261678678226132,2656933518185337131,16139584947999066575,13889771811524227124,12884435469779803337,12763504044502472375,1062481046463713456,15302462275429929937,14256196697127214405,11285164113067344624,6704773483924365791,11277854343515498543,2543954470454139997,17714017249317797711,16071955164648528397,15195493817055583524,14713053326833742099,5315598062473961280,13890984465326789725,16126435943682100729,3390187300593911092,11270316203307126268,14293697567662879967,3809936212394987004,1273217743426624188,5412790951897407147,16912376900322857291,5413494633961010385,12689667894892377311,5409100106156082242,5616282108406278980,12797827499052048371,5616425507479466408,17920461592169675251,16072813995338970189,4256836]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w59,w7,w211,w3,w17,w78,w213],[w59,w203,w7,w5,w252,w17,w78,w213],[w59,w7,w5,w252,w17,w78,w213],[w254,w59,w203,w7,w5,w17,w78,w213],[w59,w203,w7,w5,w3,w229,w78,w213],[w210,w59,w203,w7,w5,w3,w78,w213],[w59,w203,w7,w3,w17,w78,w213,w395],[w59,w203,w7,w5,w17,w78,w213,w194],[w59,w203,w7,w5,w17,w78,w194],[w251,w59,w203,w7,w5,w17,w78,w213],[w59,w203,w7,w5,w3,w369,w17,w78],[w392,w59,w203,w7,w5,w3,w17,w78],[w59,w203,w209,w5,w3,w17,w78,w213],[w203,w209,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 455 [10500630283690908555,7907103425706097675,3106123763413007213,4048157383109323547,13131963991341116443,12469934251547250161,4962750305253530541,13309182830243499509,2148701580920832241,4962703442943275264,17839969752624079793,17162647273255134032,4091735438239457083,10655261476428768085,4255392655667564032,8337201825865491171,8434996787408616206,149521553124979983,9386872799433539057,3527520065054592498,1386533336231124918,2901689906967288847,5617889733833886635,5616440820554767284,1861076413490244563,17961727248074753247,4962807174071690317,10821882774802729245,12745673813585064927,3692372252166475250,16076790003076759578,5616238534826360435,17420333458861716228,3313019923065529165,4297476055987338238,17511206957198993203,17560579778966930509,17833485824591836237,12746096460880344912,4264406606767595059,5834220847756273467,744006468743979895,17581898872571317745,17632917432854070348,12991560198858236733,17632914028499255986,5406270006131061565,4962853221914702559,4321125434962955055,6115654829176174187,11100963414605123057,7353898143542160905,8890361531598066911,5056135712452052603,767213830611787819,6115707286956859198,3764762038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w59,w203,w211,w3,w17,w78,w213],[w59,w211,w3,w17,w78,w213],[w59,w203,w5,w3,w252,w17,w78,w213],[w59,w203,w5,w252,w17,w78,w213],[w254,w59,w203,w5,w17,w78,w213],[w59,w203,w5,w3,w229,w78,w213],[w210,w59,w203,w5,w3,w78,w213],[w59,w203,w3,w17,w78,w213,w395],[w45,w59,w203,w5,w3,w17,w78,w213],[w59,w203,w5,w3,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 473 [13802318876249909430,11042247606977152691,5617790518851091962,6115626569002442613,15971257374122489449,1953398806292246966,13464310094656249707,16099054610022192742,17786208013989604436,17981496249889711680,8986438240975445777,7544006257621971231,12806186743505195999,12817729087803535800,12806180947358757304,16098319941366567656,5616099648387022420,3913054295631666966,16767378276021636747,16086296833910419893,7371817978663401300,14805106547058925419,5616749068990755103,4552565338587586438,7353827971275358315,17753505352811601771,3721747890333718093,7743776193394302827,3946268437757545830,1013859563898535862,17731218326821140150,13038729200322897603,7738877136227660870,7371373214119318751,13167635490664762444,5426395980561583718,7736953213904090294,15267041743682731517,16096596659675764331,8891832338293323108,1111094413613918390,15449236493913141689,6950425794466255100,12982521382395681550,13158281580188579426,7364878484680603241,4463664411411149535,5617872090523629289,13144523755071071909,7380110944385846774,5617738393111027661,1953155484296013383,1049592060637667341,7737661063827975638,5617692647588458975,1109028318053361239,483764686868520548,3718725306665607723,3539666009429049419,5489418313874699487,16099026221378484351,2158088395002009460,37429263052627815]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w59,w203,w5,w3,w17,w78,w194],[w59,w203,w5,w17,w78,w213,w194],[w59,w203,w5,w17,w78,w194],[w251,w59,w203,w5,w17,w78,w213],[w381,w59,w203,w5,w3,w17,w78],[w59,w203,w5,w3,w369,w17,w78],[w392,w59,w203,w5,w3,w17,w78],[w59,w7,w511,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 491 [3539613386993176066,16072785095390397184,13786889806825781620,2519286739566289843,12055562746481308895,4284082076041229235,3702823054870636347,8534848020890481463,13208480605063770591,7759471200622985699,68643611394045491,2370589185778516064,7150079363584385564,8554225578079450335,7184777283389077175,7430376121260963510,8205390738025739238,1294493651083685087,17421424050778230262,17500922128422145853,8632571712660816891,1751319919880101837,1607210899987196731,2338739738979317190,9183366814280578598,9574415648125214669,7726985048008183283,4597346721418427455,15385667672369001404,8603878551477231100,16098202582957126111,8205409558171170692,17730128571829023542,2238848464885356621,5094907226383728481,5617878112387284468,14179131278625924646,16603482981246111332,5617048554617831344,4548128416792263848,13687247549824710204,12948804263557148675,8337204381684491827,13220178027930139406,3098594332919221092,1038282807076127414,1037152508701461291,7767983039831412587,15429599966487602027,7406255347824234748,12818989903260615344,17077767576277240580,6981900926072876758,15471761200291736334,11221029751687123196,12442385842231687611,1957728852091170235,12433061001952959275,15767579149028563739,9574445763485938362,13310587208241724237,3537]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w339,w59,w7,w5,w17,w78,w213,w194],[w339,w59,w7,w5,w17,w78,w194],[w339,w251,w59,w7,w5,w17,w78,w213],[w339,w59,w7,w5,w3,w369,w17,w78],[w339,w392,w59,w7,w5,w3,w17,w78],[w59,w5,w3,w17,w426,w78,w213],[w59,w406,w3,w17,w78,w213],[w376,w59,w3,w17,w78,w213,w395],[w376,w59,w5,w17,w78,w213,w194],[w251,w376,w59,w5,w17,w78,w213],[w513,w59,w7,w3,w17,w78,w213,w395],[w513,w7,w3,w17,w78,w213,w395],[w294,w59,w7,w3,w17,w78,w213,w395],[w294,w59,w7,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 499 [12120276506329354256,5742318519118401537,310168940280136711,4268242901176468467,18029474130159606820,4225418483424246619,17357782389656591987,3691560209658995544,1157458327770199311,4904607133971261510,17634044775471493903,1030193127165178685,5387217684070185142,12399832490722700525,7618316931412611295,17357349610214198774,1004779152786319437,1517149595636767509,10727303067788763035,8906828071977661617,13459485313844595579,4471888741274859697,16096403489126485790,1994033357888813987,11208223188128111532,4085762237923044366,17551899073400479387,11208103341778591712,1052588438359804827,16265191721833651995,777645036989520738,5617742573431337392,2169399052405552729,4236421401474159631,2536534701631378655,9574428249555406386,910816960790412793,4268020961962362382,1114134287312571894,9796282699973289845,967016046367559158,17777424401725328845,7371379167279335757,7740385951485395935,7450696508273748855,15110058538011704182,13309989434441802749,2002917711931296945,13528198516704000795,1955672404680047643,14381364752953367835,16266387990370169056,15112299259194618049,9893835220928540877,1949229234530129119,1955172927524289307,16117729652817695967,940499125394840724,14830830476732773679,15112031622955847888,5617448143587556829,11880488455405625305,16087124658899013104,6507126025577624484,3341]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w294,w7,w3,w17,w78,w213,w395],[w294,w7,w3,w17,w78,w213],[w59,w516,w3,w17,w78,w213,w395],[w517,w59,w3,w17,w78,w213,w395],[w59,w7,w3,w17,w78,w395,w194],[w59,w7,w17,w78,w213,w395,w194],[w59,w7,w17,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 452 [11073448788073626553,13528198516704000795,13678243167562693659,1949509339411693777,10023635679919672347,944378289749482779,3106123765300005915,5976488768201794783,16076686748794166251,11118822136950741156,13055668121459493900,3322402098799292625,15616430921829128972,14831812741283642832,5619266240616722640,16883415344106900938,814572853350686603,944592137738718347,12684876102965595613,10499785996075270577,13677680243835280142,1949613453714305233,1975705966554782603,122078974063512347,15470123868412889792,4281563484597236157,15932481068180642667,3425177374253849517,7129202264639323318,17424951490761182155,997914489385717200,13295720870044148959,13127727085596156915,3448776233163403715,1025463652394542006,2962870532105828927,12813251885078569625,3659230827003376,16072785016724653279,936763816315768468,7945721717592909371,10727402448537089247,9880317937266669237,5617179841426767867,962448656211713099,3390381156893081374,12740920509549477323,1016724101845611443,15979296772661907003,8740913571053662449,10727307955855941596,14577578756860890616,265777778789889247,2034285194902025439,13673978639140207374,13673968284034970099,16409627063141223923,14826350317074599408,14826356525493940465,18108409729529892337,17432801684410350395,2161098572870836131,12881550491192729]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w251,w59,w7,w17,w78,w213,w395],[w381,w59,w7,w3,w17,w78,w395],[w59,w7,w3,w369,w17,w78,w213,w395],[w59,w7,w3,w369,w78,w213,w395],[w267,w59,w7,w3,w78,w213,w395],[w59,w7,w3,w427,w78,w213,w395],[w428,w59,w7,w3,w78,w213,w395],[w200,w7,w5,w3,w17,w78,w213],[w216,w59,w7,w5,w3,w17,w78,w213],[w216,w7,w5,w3,w17,w78,w213],[w59,w257,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 435 [940557628571585995,2098062749031606607,16072785016723086607,14792219049243754660,12809608891665704653,18099699778068390911,1423569019888400306,2198798651566537532,15122259870860640459,1895435863275131121,13606421775195102988,15050959251600291507,8349421972538589200,15110620046288803472,985177818929953693,1966600399696511200,15794118663224548036,15298114562460802880,18136827841867235581,12964082308648855885,12684828575502406808,976018942258204152,10078364520417021428,12685163418973497630,1953344637833558961,940438533697154187,13308385048682869983,2169570753787478257,13351232388575899881,12199671860705626513,15802551447175306779,944379183321189645,16986099791699712795,13452504144624468912,16981697412225291070,12741722277451770638,5429854038437858867,13547917618000804139,3423572947111215859,4272556136436878840,14680526168004492540,5416681924462984895,13740971939822644043,4255470842038051614,17546858807352572685,5428157890328584066,1294031984300782773,4108654011303059251,8897763439483755278,15253946179486165803,17828710722856432560,11262931767569906765,215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w289,w59,w7,w3,w17,w78,w213],[w59,w7,w5,w3,w369,w78,w213,w194],[w267,w59,w7,w5,w3,w78,w213,w194],[w267,w59,w7,w5,w3,w78,w194],[w59,w7,w5,w3,w225,w78,w213],[w200,w59,w7,w5,w17,w78,w213,w194],[w200,w7,w5,w17,w78,w213,w194],[w216,w59,w7,w5,w17,w78,w213,w194],[w216,w7,w5,w17,w78,w213,w194],[w59,w257,w5,w17,w78,w213,w194],[w260,w59,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 496 [10140729478280350907,1986566353291782939,4373992644156304654,2142362998128439525,10030450886404193053,1953188086928060851,17415899210998047475,5616904478655229005,989751733570958476,10179530644198804985,15908085783626190114,946399981609174264,14018433561990957976,2942195134240782379,2726316596973740637,15331592737279991172,1046180976591513045,15331419442324972125,13054716327291957797,4255403229269666642,9749716186608382643,12840975452289594591,4268019619908710833,13453465075228814003,12354696126559647671,3401272995886157301,4464106354569133553,16082588324506951563,5616504266350784644,13030285685730631469,3732300170660761072,16964301069883288637,16360818719176580878,13237450452670025330,4563262965007201203,12908784720225832565,13774967404929039859,5618263485759484855,16108617141885809421,5619037541980043444,3842376759124484029,17347536869118430011,3182986335892501565,16970406382452137789,4255467216441307627,12912862166786182459,10662006370990350131,3678612358224017727,2370357416394284855,17357096430819588287,12746186736356536653,2178686015100822323,5616221504051559227,16101464740068015019,6049811348709668068,15053056897076094175,4267412294219199280,4341295095813972451,987378154454728179,1041373530368040718,3725527702276225851,4581274039262597363,3823290496716169033,219306343123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w289,w59,w7,w17,w78,w213,w194],[w59,w7,w5,w369,w17,w78,w213,w194],[w59,w7,w5,w369,w78,w213,w194],[w392,w59,w7,w5,w17,w78,w213,w194],[w267,w59,w7,w5,w78,w213,w194],[w267,w59,w7,w5,w78,w194],[w59,w7,w5,w225,w17,w78,w213,w194],[w59,w7,w5,w225,w78,w213,w194],[w380,w59,w7,w5,w78,w213,w194],[w251,w59,w7,w5,w369,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 494 [17731761398578121739,8134540941476000829,1022813249131657998,16157857686102331863,3707392633440718320,3746236173753643237,6363021626458731292,8628419662265053667,16131416616021583071,12905965288330313444,72086886754247409,13827422385503859521,17652741247736696307,232531290675431058,2157756386132226830,6795356772521751610,4187771788347788740,4950827371958570747,18090481299075243508,5616539450025986607,16139563293667443759,3406464048589391521,7606316208689640058,16089442942393905366,5616485935497475572,5616240124056757375,17590105708990619535,13971297389475023677,14154336380184710209,5213846704457052081,2158626428983046596,13989765800861650010,2054277234210763201,10169629456901398300,2063485159122017356,4463568668910214940,17637720964521794753,4939275472151063885,4955301551595757340,6721592616867876091,14479901566546365940,5616490512543499457,2158847950526041326,16069781597821591386,17027533161776503348,17424062879963673027,16269217704766011298,16515752151544349904,3901488428579282736,17357782321152188245,5620339361971433293,4268020961962484600,17644875619792903949,17615727649229763391,15053054987797794909,2531272875886998320,14135162546179781555,17563497445863834657,16381124898709347389,2177636514810770352,4254861444697534695,17420525001192715067,17514288948419499325,14933797851118053181,700582080436]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w251,w59,w7,w5,w369,w78,w213],[w251,w392,w59,w7,w5,w17,w78,w213],[w251,w267,w59,w7,w5,w78,w213],[w59,w7,w266,w5,w3,w17,w78,w213],[w59,w7,w575,w3,w17,w78,w213],[w267,w381,w59,w7,w5,w3,w78],[w59,w7,w3,w17,w407,w78,w213],[w59,w7,w5,w17,w293,w78,w213],[w7,w5,w3,w369,w379,w78,w213],[w59,w5,w3,w369,w433,w78,w213],[w394,w59,w5,w3,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 493 [4968079470637633314,16154680702016287268,2157756445515570992,4921392279852430408,1593698411857530383,4921324180208553723,4711292218590302028,4467358952205648132,4638133810692638757,2433120426358940173,16105474114230486495,17448109404949718789,5497919089005847101,9384926906489013448,9249823106871980858,14466600954389644171,12813263977709919416,1961514668047532059,4148302180769174371,1984751398997602062,16325651969685381853,4738429213831910596,14448819233353572940,14454622447816811716,13901400051682084807,12257591844744643002,3106123763689402001,9379513248010083099,13338290309485092635,11148972697565903249,15112270256339532203,4266384339022430765,13670453815437724731,12746050796761297277,4288798362384343859,953420679367340979,8619993005097696059,11865703048527749803,13456760860721818539,12297953635878419121,271274672599902811,11212743776795335502,12876049376466821291,18088109406809666234,12370292698197573725,16912380754943220652,17558192103648599536,5596635156886311005,13452510312095066948,13022919714937682361,13236847538271980356,17299979767075039927,15761105652953059677,16911267501456812724,12340247747578053840,43844]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w59,w7,w3,w369,w407,w78,w213],[w59,w7,w3,w407,w78,w213],[w59,w7,w5,w3,w369,w293,w78,w213],[w59,w7,w5,w369,w293,w78,w213],[w520,w59,w7,w5,w369,w78,w213],[w59,w7,w295,w5,w3,w78,w213],[w7,w295,w5,w3,w78,w213],[w59,w7,w300,w3,w78,w213],[w7,w17,w24,w78,w213,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 432 [1993593920388049817,1993717684174982827,10036469798212074164,16117065155556007380,3077952920736560661,16265521746395060914,1057023858164226736,4466076498138862731,16265527279014095654,16263811870404508337,16263255687800402611,16121846476951994620,6781087356446372084,5707188500644633497,17876440127327126772,5383164616489413444,5381813318858288043,12946506095506349838,13120639017653500602,13032315472200989370,4970479635568390378,12329812060104761003,2498166225196082253,13452318315597472324,12989650020260818954,1102340309005655546,12343710906522139326,12370064425665814286,3335948249736470348,2371640250225278457,5178030447303769276,17849939728033663819,12877963667130937693,8904395875564622482,6771994229918792642,10512729397367127120,10512596128930677310,13903771463964148254,10585633389155357821,17645028743738981150,8898404208139951910,16078106974453910286,16087394099497136995,13371954290789054163,10511880812966386466,16078386895995697950,5618228302478965956,8903719767750079167,7366590698599365406,2106309600607962756,9224410010480216923,12986974204845886481,4284812993742232655,35776571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w7,w17,w24,w78,w395,w194],[w251,w7,w17,w24,w78,w213,w395],[w7,w3,w17,w496,w78,w395],[w392,w7,w5,w24,w78,w213,w194],[w7,w5,w17,w496,w78,w194],[w576,w7,w5,w17,w78,w194],[w251,w392,w7,w5,w24,w78,w213],[w251,w7,w5,w17,w496,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 361 [2053658900801796923,4289318467181017915,9355016392438154168,1025554331196996363,13814263452425796360,10139998082644108214,4677060934130329803,2126210009517687608,9223584244747569181,1993999007939475268,12817594810079444251,13957423536399301313,1954016949518111418,11426109559104790968,1953345195324904417,4766604070905857197,14194517457484081966,12746591107992667852,16227351387312369631,17368995638605132033,1433054314538017373,2531910786569396513,16158407562674181073,275528967615348754,2658226650687225118,742663078165884466,4963668288369444670,2603754323890349582,2793571105209090628,2649470991516963086,17452437258574569950,1288653153248731696,4477670429010982974,993]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w251,w576,w7,w5,w17,w78],[w392,w7,w5,w3,w523,w78,w213],[w7,w5,w3,w523,w78,w213],[w392,w7,w5,w3,w496,w78],[w7,w3,w17,w497,w78,w213],[w7,w5,w17,w525,w78,w213],[w7,w3,w17,w496,w497,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 324 [2537835021044044512,9288541748390737694,18258189470063738408,5439076635409429682,8867199358601129291,3335775872181756446,7133118988097066934,8889703123425906388,13127942467563796859,17443107660088680935,8881764733648384605,1043706445454789390,16479512584363853037,17096260772558923696,13108041704572911085,2443119102600648631,12806761455926972027,13527603719509295281,16797883364152163250,15198451081009871793,2166836010706607030,13525114192002792425,16374553867871587995,1161385466497675812,1784812709251654284,12834373961368273153,6824894133888429501,1993998494895005365,13957184379198820123,13959682968369869498,16236142897283538586,1982060689536786865,1994265720164116766,1776557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w7,w5,w17,w496,w525,w78],[w577,w7,w5,w17,w496,w78],[w203,w7,w360,w3,w17,w78,w213],[w339,w7,w360,w3,w17,w78,w213],[w7,w360,w3,w17,w78,w213,w194],[w7,w360,w17,w78,w213,w194],[w251,w7,w360,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 386 [16361610514031297763,1523869324603302533,3319734821742437150,16222267635642344227,4052713144024556404,16300557978612937603,2585497256819441169,11595557074182070590,2478024493759160985,1084924525044610230,17416179224330876852,4371976754240271894,7183720857161542972,7210011654340683231,12948580382754847003,7889059652459634467,1957705860883708781,14271374582910869275,17296877921927019210,10546858743914240832,17417987745551885791,2572258128482257728,13741234785350466334,578761123565349006,5632790079278389392,2572183406484972043,12731885881450973966,2800894648058884279,2432450364600683394,16096074863427568562,13341315222169958181,12882595162133529315,800656329449453696,2751349777862881464,17008700665634759266,859328744492115423,16344229346417757999,14666003858404290231,15050856097414040456,14424053369639427570,13884797635606351490,57534]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w381,w7,w360,w3,w17,w78,w213],[w203,w7,w5,w3,w17,w78,w578],[w339,w7,w5,w3,w17,w568,w78],[w7,w3,w17,w579,w78,w213],[w7,w5,w17,w580,w78,w213],[w185,w7,w5,w252,w17,w78,w213],[w185,w210,w7,w5,w3,w78,w213],[w185,w203,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 408 [13901402351680138299,8873415842896001427,14637397507304222188,14037366767583617739,801117026331426946,13882548943193836524,46168930096401251,16861524295420699718,6620843090285077936,4677186198366650715,17997557475705113419,11285055230997290897,18086847528335053051,4508578980016757023,2214411727081814971,16986377040689009121,13528412928388968123,18201785781595090190,2185127963478040521,6395719230244855515,16514154551168654142,16213260868994059697,14079344656985579088,14466604022944971624,17825508697261167928,3702490378236068176,2464378720457538363,13453455452091518838,2261703168174547146,7267137773892538210,13453583257947742123,12877962300956455348,13334995110098555970,16614057023146087638,7693260186418811169,3691724311827439419,13129734554446684903,8536398144155661763,16661976316048717388,136083603382809520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w185,w7,w5,w3,w510,w78,w213],[w339,w185,w7,w5,w17,w78,w213,w194],[w339,w185,w7,w5,w17,w78,w194],[w339,w251,w185,w7,w5,w17,w78,w213],[w7,w3,w17,w527,w78,w213],[w185,w7,w3,w17,w78,w395,w194],[w185,w7,w17,w78,w213,w395,w194],[w185,w7,w17,w78,w395,w194],[w251,w185,w7,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 484 [18362562791901997995,5454126211607362449,12806620918863680587,4610354489668243953,73259036911842374,102591591863298113,4620821842036667152,4878442673519071760,6411495908390158562,8303128855311671099,3725321544658128686,8337204384504319774,3996117239801789198,11699774873987452958,1982986143956125114,10028139279597812495,13479021948601838363,10082305623867465361,18090828555007146123,13396252801688461917,13308930414805037496,13308621482803317144,39613996197854680,9286934704396402696,4251550944786955535,9490465655120704440,4288467542600727310,2971033816106334300,12814442138751034009,576567509823218133,6769128003471151456,13142545734831179490,17586116423262646515,12751497164164170589,13166105069264227686,2025531446987312502,15117687538862229839,10511132273634280881,2055267266335546503,2025515226618691643,12951723319127761848,15590561608503456694,2025642058792508556,12751574868496102879,14826892014507617229,16774655935489189557,16272042109721255013,1011199953625485184,13273098250507645128,8554226193211607183,136]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w185,w381,w7,w3,w17,w78,w395],[w185,w7,w3,w369,w78,w213,w395],[w7,w5,w3,w17,w528,w78,w213],[w185,w7,w5,w3,w369,w78,w213,w194],[w185,w7,w5,w3,w225,w78,w213],[w7,w5,w17,w528,w78,w213,w194],[w185,w289,w7,w17,w78,w213,w194],[w185,w7,w5,w369,w78,w213,w194],[w185,w7,w5,w225,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 445 [10137616727237968833,13837322847238626590,9489621230938784688,16810047927114998286,12991419048586832128,242618995872108104,16851779164335448644,3612794624919066802,2525995141662716130,3701391269944084732,16943255041786046395,13052291689160291637,8276450447055801172,5413589201641614637,12750875677462353095,10050710703595989177,3459328435281011250,1955422207546143267,3612881619746088731,5439072605875351778,6004197442688863010,17346934189240136163,4268020993942836061,2033440356671814415,16082105947688084787,12808586075151975379,3724741767335059694,16772443716449591095,8134376904367059392,2057141664175993303,12890240245106245660,2033413174489674211,6771011638040576739,12749944751786854531,17586103973468904243,17612227134919938653,17586112322508985181,4956270623614829405,17603520651590694084,2031618408434367474,16380999357635703611,18090743353002144691,3401093171432334173,1041143074961821567,9749773119863567]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w251,w185,w7,w5,w369,w78,w213],[w7,w5,w3,w369,w523,w78,w213],[w185,w7,w3,w369,w407,w78,w213],[w185,w7,w3,w407,w78,w213],[w185,w7,w5,w3,w369,w293,w78,w213],[w185,w7,w5,w369,w293,w78,w213],[w185,w520,w7,w5,w369,w78,w213],[w581,w7,w3,w17,w78,w213],[w7,w5,w17,w78,w582,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 362 [4675372209602839266,3712092130536269279,16738769906096359492,4954558706978949184,16500425169463914975,1052775646026174465,17653311832425216406,4790508621924586333,13778164355586897076,12991560543422951911,11105485486335568791,16106151116566473460,2620519394259714117,1984833551183086116,16798017153101716750,11097149383678744753,12745674591198649102,2169480347479290290,3881972268288663032,13677961697539529547,16324299904105205713,4676614016338699456,5094473053076534751,7724902575014757855,4954558705487793485,4926374702600090820,16383519361126777892,4937110821074501666,4677071838223130440,13496234892366990472,1035763847001746363,13487642871637916668,12410446258146881550,2214452420130381499,1061455037946968941,742656241049865187,16149474023026199342,16959997438676099090,962784]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w7,w5,w3,w369,w17,w78,w582],[w7,w531,w3,w17,w78,w213],[w7,w5,w583,w17,w78,w213],[w7,w584,w5,w17,w78,w194],[w392,w7,w584,w5,w3,w17,w78],[w203,w5,w3,w17,w434,w78,w213],[w166,w203,w211,w3,w17,w78,w213],[w166,w211,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 341 [12297938604942633892,12889368164507363931,13495963565429537461,1993998609665436603,13523213586752281516,13740741667532693790,13914921850555782379,13173569534381128735,13483237724233183515,3595348287256489246,2201202839267498782,13108745223495503579,1206421462824508254,1532876486763098083,1428717371642482766,17815734027988908849,3579001794676778832,12802342034219905299,10445730867409792536,15761110020056222891,3788084482570054324,13206207093867431391,13382930377951888050,4904027931152921266,3788756490073905920,11843891306572759104,1953291485125553707,4948519323001727686,6772076024818949947,12974639746733618372,15767579168776834513,17598689934779199930,1973732502475691101,13959683002846594063,13457242532700338887,13459797905246370497,4268077509671760360,6772076783463187935,10024480104844573445,119673854750]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w166,w203,w5,w252,w17,w78,w213],[w254,w166,w203,w5,w17,w78,w213],[w166,w203,w5,w3,w229,w78,w213],[w166,w210,w203,w5,w3,w78,w213],[w166,w203,w3,w17,w78,w213,w395],[w166,w203,w5,w17,w78,w213,w194],[w166,w203,w5,w17,w78,w194],[w251,w166,w203,w5,w17,w78,w213],[w166,w203,w5,w3,w369,w17,w78],[w166,w203,w5,w3,w78,w213,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 457 [13570378773684035,7220461230196913076,16379863731011671519,8517483594866429553,3509417306555893316,16433134831129392819,14149736858229343074,3802379785033621732,17610277839422584499,17430166751817250141,6187871407246457280,12974460716617704513,18426115859953239991,4928701906923338896,17817892985537621318,7225573378278745121,12370056302972813012,1116324721449462596,12683292267408383809,12806430018183933025,12974640371456491761,1975738034806539185,1994321616884053007,14464366123199771,4315677644206125059,3823402664219911227,16087108217899905859,5063813322372265557,16375993430536836575,280283054089723376,16085683994069545731,4775326292145061701,1095798776546058082,17815734027988908851,12746114106460858192,6981720960575181046,1026915133105898243,7724601676317606114,6187741672617831287,7217865800630148680,3102499841600174260,12990931552602207412,1151571528584183734,13309841444233467465,15424344628119712840,16469944997509052094,248923745]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w392,w166,w203,w5,w3,w17,w78],[w392,w166,w203,w5,w3,w78,w213],[w392,w166,w203,w5,w3,w78],[w166,w7,w17,w78,w213,w395,w194],[w166,w7,w17,w78,w395,w194],[w251,w166,w7,w17,w78,w213,w395],[w166,w7,w5,w78,w213,w194,w348],[w392,w166,w7,w5,w17,w78,w213,w194],[w392,w166,w7,w5,w78,w213,w194],[w251,w166,w7,w5,w78,w213,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 484 [7369071404186251952,1038282807791585005,1110997558761311076,15471761200252348089,2304551150917056103,17610278422854817390,8882377795511051968,7740556822695344964,16089061831356102324,5743294958459672405,16097251983086648189,15455622429883300181,18362415778885401447,17099838392521499741,2446698448997273524,18105409345327093215,6986980916481409503,18357199163687833451,9078097962418007009,940755323493348879,16625968913128715,4254776001650425915,16087899929873103616,12746228417899509333,13674330640179023311,4269944301067990095,4254559783897772603,12686142119771716381,4252436048348199683,4313373377746902110,17423810914479307646,18425950088837405793,15297804192787086177,17392700009662888071,54324795312774608,3705070853999313088,9203061051922186164,1244142232397423240,5484336463759559620,11915946014479082572,13532125130154253380,2458116285725441359,4684446982901662148,4718958843889440356,1027321953635287361,5175780855993617727,15296289075893353791,12990588942548012871,5514695422968154079,14179730786552648012,9567935570709188164,606227528]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w251,w392,w166,w7,w5,w17,w78,w213],[w251,w392,w166,w7,w5,w78,w213],[w394,w166,w5,w3,w17,w78,w213],[w166,w209,w5,w3,w78,w213],[w166,w410,w5,w3,w17,w78,w213],[w392,w210,w7,w5,w3,w78,w213],[w392,w166,w410,w5,w3,w78,w213],[w339,w7,w211,w3,w17,w78,w213],[w339,w7,w5,w3,w229,w78,w213],[w339,w210,w7,w5,w3,w17,w78,w213],[w339,w210,w7,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 450 [13124123763713183760,9026477529557241343,18106234204916579618,4905762243761791613,9610105756075245377,15346939117896023876,5452523112005045831,17350879202667639988,11825882108372364208,12341074276878560077,2587615179060196523,2443517549824068623,5178030447303769276,12819828922648080873,17484484464216842727,12747359407423403357,6981061011397345386,13239092893252367540,13030791210945655479,12350644427814756586,12342872457023763998,12351885773785230006,1926056364487703979,12356605979331873611,2209945722694578555,12350747323413946701,8902362657859483198,5568398876265392973,12398879598044847787,804766833067211563,7885164443606846378,11651290191539317947,4328429905386616031,11653645796350171964,1878480496405863921,3153691354942097694,8902362449977850143,11260285496293329940,18428652476537180481,2304455242431970403,4921109665906499353,4900684788667212971,17083526539131575798,6985333762538824875,5569462339235692740,17083526539123102891,11300640958553314292,17680553233413307292,481]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w339,w203,w7,w5,w17,w78,w194],[w203,w5,w3,w510,w17,w78,w213],[w339,w203,w5,w17,w78,w194],[w7,w211,w3,w252,w17,w78,w213],[w7,w211,w252,w17,w78,w213],[w254,w7,w211,w17,w78,w213],[w210,w7,w211,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 402 [505533472224332288,12254793068469886471,6187684021132431121,5834151045381840382,5616239015484395265,11594268765859308292,3110645982351063808,16188852557052140356,12875838896583630325,16108814021997910882,7340586123283791973,6574704192205041313,3710409421024711135,1980647306533174331,8941830777337785514,4385517010180377617,4376281383089998908,2764644737447157739,11514762818215342561,12789123196559075273,14395959289537568275,1997019707027995575,1005540625498550652,8970101392062005531,16074558679049290675,13604043924479129684,1541883723112495555,14109152868358360094,13143156948866894944,17573457367021760717,10835094213482022493,1418941515658402940,11271214504301436463,16273297597000345055,16194575583231140020,795762874148499736,5616627413259324363,16221415845852898453,1202657641210634417,1206614920981585073,13523291235911771774,13119279818791914683,4747281560886500283,17740890575501209076,13891651478128862541,3674041291480815280,1036143911667394015,129125179292]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w203,w211,w3,w17,w78,w445],[w45,w203,w7,w211,w3,w17,w78,w213],[w203,w7,w211,w3,w17,w78,w194],[w203,w7,w211,w17,w78,w194],[w392,w203,w7,w211,w3,w17,w78],[w45,w7,w211,w3,w17,w78,w213],[w7,w211,w3,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 416 [16237268825205222417,16263554754980983229,14031739664760683220,1991074590576718522,12787372026932997166,13957347796586283249,16073833925060967114,1948962543604581237,831771186793485327,2169074842553236604,17391794212082629500,795749468431574621,4307965463485428657,12410712544555749244,15869342841066791354,5142538417197759548,13603750923928025915,6295452921154739363,1228985063462514911,16238869834129757663,8601310972020678128,8493526695338357217,4921857406208815305,14791473997337613535,4298507658542564284,894822560703411679,6772506796100018076,6772784591392410839,9646600929383795943,16126373989135540064,1601132994841784965,12254641186105240266,10021026344953029025,12953415102283530465,13900296936268084662,1061486889421948874,10068794273618929842,14635187766762868333,10082410638493813707,849996753291480043,4286313171159551627,849996203038542603,6115618962953472892,841234987887498174,3173889757198150635,2067359747567323948,13478072660397324811,16193267554117712907,12889595774825991072,13441917081140993728,12734967056798124824,3121370818655963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w7,w211,w3,w17,w78,w194],[w7,w211,w17,w78,w213,w194],[w7,w211,w17,w78,w194],[w251,w7,w211,w17,w78,w213],[w381,w7,w211,w3,w17,w78],[w392,w7,w211,w3,w17,w78,w213],[w7,w5,w3,w252,w17,w229,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 353 [4254506621200977419,11795455953694840031,13741573997650293690,16191483962507976894,16216067639160648624,12950843657967231152,14672935053039682272,17561288695241589983,12745481532635604061,14103765164144058131,3195407224762581168,796598948319669259,16352782576000289739,9646441538450930187,13898402674081976008,12301685672275992341,1202962881300925974,18356881871085701902,4254507312687999069,4277358713078432991,16406823237717018079,17896725342152865217,13704421714046159627,10799362635035882416,10799362772475760322,17030746754301277108,13741855437817375755,16352863923436695728,4962908562688510731,794144213534395895,12880491492932706590,13970361530021122224,797641886316499134,7268593598705049135,12745396620941714355,12442496611650625726,1205452565559098054,13505571303162887073,12838100869457744267,6769377234294215144,18239042691726512552,17779015869109498621,14212441672057928080,13228724790901067091,10050731123610993844,15799190271499525618,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w7,w5,w3,w252,w229,w78,w213],[w210,w7,w5,w3,w252,w17,w78,w213],[w210,w7,w5,w3,w252,w78,w213],[w422,w203,w7,w3,w17,w78,w213],[w203,w7,w5,w3,w315,w17,w78,w213],[w7,w5,w252,w17,w229,w78,w213],[w7,w5,w252,w229,w78,w213],[w210,w7,w5,w252,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 451 [13569305870702724284,13914943977707809730,13369951208080460736,134998709853797320,6903099846209958162,17429436771255175622,10050763043950512997,11051255011379743676,16950516814003902495,12686477264774481227,14781366344446729718,6770276635303915535,7689370754243760057,17582327890964248235,14064473663940391969,14271681764208148720,14560095117829431536,71142865076681161,17429436337462710172,1102714457334721313,13491725158829660858,12682614506238307132,122125699014007553,5904412810446693662,18056583824038999327,12974604913257208157,2162702323193756603,4679243311827586563,6396067904483565339,13228725682143237967,1635063254449044922,18249729927831302623,5064690166644662269,2001340068741340662,867609192337216991,11271220743222243526,18142295513948580764,2000343565147030786,11269759292888456722,6511626034648229343,18283971115266350945,15122877275187568961,6770315127989977292,13931286515283255146,14458207422416985164,6974287875695046859,14540616726733417228,6769439905471580608,14541461152480388810,6772503314231352825,16077311957836351226,14318786010594284965,13046719170625229768,16088016840656935789,6972053669328341316,16073746865445366540,1420287329636344501,6771661650578623585,4068955]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w210,w7,w5,w252,w78,w213],[w203,w5,w252,w17,w78,w445],[w422,w203,w7,w252,w17,w78,w213],[w203,w7,w5,w315,w252,w17,w78,w213],[w392,w203,w7,w5,w252,w17,w78],[w422,w7,w3,w17,w78,w213],[w7,w5,w3,w315,w17,w78,w213],[w422,w7,w252,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 363 [67772479604802079,17998191012249739766,3467195621026724701,5315598044568293132,17348463398021546465,6771655487300517389,1996748079693077675,6771665395790105630,16237268825406557403,1114889368913371395,14188446211149529365,16069379280362339847,8974685100268457653,13870097550398995516,3102399634436263543,16071761527598870704,16076546602202954149,6770970659997055413,3593937807066661883,14258115151465132256,1785789260939730800,16076265136620048431,3196978613664461493,1167494290264082096,72076483354740191,16096147513162987457,8954780997194225061,13240585472312624640,16986376420685498309,18211182914890886075,1061492421498326715,13483269197163903979,208693609788203038,13527438941398100917,12339497851178511280,13545795461552901355,16567336255757204476,15974801876102856368,15975072565550207060,12329361469083472594,10113049789347332315,2185336804780858142,15481094161153503715,17129095797998104150,32257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w7,w5,w315,w252,w17,w78,w213],[w585,w7,w5,w252,w17,w78,w213],[w254,w7,w5,w229,w78,w213],[w254,w210,w7,w5,w17,w78,w213],[w254,w210,w7,w5,w78,w213],[w254,w203,w5,w17,w78,w445],[w392,w254,w203,w7,w5,w17,w78],[w210,w7,w5,w3,w229,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 394 [14107743396392989923,13901967021939053288,1142696449942052872,1277999687694216629,14258120777225098837,6205551490509049276,1153292030197029646,4491778279893325107,16222265130606451552,16293480176109624962,1432740693717814913,17298060872547963422,14992313838904240896,12952950723042054396,3187771598550642876,4962760210357863110,14539509317365417546,14298301956968486585,69348462853267705,864955076745052175,14537636966201094159,9020164760578818297,14258339298991457860,3404934492183305326,11244395443507740867,16227310350822394383,1424193271359586568,12046759317651325694,17518787175104815335,15411102635115116336,1289085032706606016,4323752515041738800,6561201639559069998,3845500430545130271,7257866785073571258,3154254268338686795,8902362370303047185,13618462050122877713,7689407445586490591,6971873308414345439,6921869472675097356,17378649861385953782,15442247164235955549,529285490909428]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w203,w5,w3,w17,w229,w78,w445],[w45,w203,w7,w5,w3,w229,w78,w213],[w203,w7,w5,w3,w17,w229,w78,w194],[w203,w7,w5,w17,w229,w78,w194],[w392,w203,w7,w5,w3,w229,w78],[w203,w209,w7,w5,w3,w229,w78,w213],[w203,w209,w5,w3,w229,w78,w213],[w203,w5,w3,w229,w78,w445],[w586,w203,w7,w5,w3,w229,w78,w213],[w203,w7,w5,w3,w229,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 480 [4476461342795411681,1084836245845925366,13458638901106505404,17601960469897263809,5750256423409575604,2291313052540190971,18162848373403141740,11212668676188958045,6772304886439270061,15112991157337336701,12879375866203279183,1133940595577305274,17498137196086003144,7268573601137118337,7378577410573405135,10186571775064685756,6771036406008379423,9301559069276836013,14776698768576626200,4953218456125968732,17745942252408751327,3842942046480319837,927000438809507376,11285012876385235142,16126371150772005739,6770614886583398357,8603934659705554462,4494025999241862646,7354866838771484182,6773362270307717617,1781368796093747546,13751253759509903281,2262655278408911302,13633767329041977849,16564076767275448248,15432019029847404468,6115719116926639615,15449519039273723827,13636326131911380959,18218950264746324198,1038050986798997392,6771691172892368748,919002474930561309,894822560830524604,18215302140784926620,14297609132109466817,18215740651893554379,14620337785161184448,13904510210384773628,1111279996023662047,14194532121011571916,8902246414860164297,1570561654792982460,2270360864323347006,13549637776319450648,5460304345341026236,6849055894320975804,14685343243283759606,13590962886484059643,2296376150156795804,63299280376]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w203,w7,w5,w229,w78,w194],[w7,w5,w3,w229,w78,w213,w194],[w7,w5,w229,w78,w213,w194],[w251,w7,w5,w229,w78,w213],[w210,w203,w5,w3,w17,w78,w445],[w45,w210,w203,w7,w5,w3,w78,w213],[w210,w203,w7,w5,w3,w17,w78,w194],[w210,w203,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 444 [16081815238551658257,16284556622872581077,922426432692379123,6770146633749685727,2260231677538520133,14317160971376123836,14743673145321716160,917713281152775647,17717104237789106655,7635254385171209319,11298577842175788732,1288800238800991711,9567941948430662844,2935160281398546702,16222283705784355918,18236417061173727776,13586088539892513553,4765302945946804619,6187697487663615004,14540014506547133469,16220858771123767745,5534745760097901696,2022610880344408604,2158876891087449026,6771659885771705374,2443222658849051119,13900393380738649150,16222494989737860740,13836125413471600996,13464310077105856787,3110688544232828265,3319669555778906902,14318826429930630125,14781366377810147785,7935285781254368637,495375506652133830,12335480261606983234,17423472858926162417,13028930360552934160,14051812410586243578,16070258402216099843,6948476800485883493,1221448427375557567,67852400164081645,1222734856379107039,12012971795691889174,7923651880029046289,16098994647129784464,15195494091495186277,16088177755126001148,6770676349630639428,14271010490028580693,7923721503475414704,16112866749648258784,14799126760186142742,136927]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w392,w210,w203,w7,w5,w3,w78],[w208,w210,w203,w7,w5,w3,w78,w213],[w208,w210,w203,w5,w3,w78,w213],[w587,w210,w203,w7,w5,w3,w78,w213],[w210,w203,w5,w3,w78,w445],[w210,w203,w7,w5,w3,w78,w194],[w210,w203,w7,w5,w78,w194],[w210,w7,w3,w17,w78,w213,w395],[w210,w7,w5,w3,w19,w78,w213],[w45,w210,w7,w5,w3,w78,w213],[w210,w7,w5,w3,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 477 [7986118415982990865,7986118422864748815,11271139870751452438,7925549053734906780,17781497730953055297,5867617390175288609,9037454745143770436,7811125109053060622,12350747106450990700,9065019735718717099,3489711258061371005,17423472635646178429,13028930360552963088,2116112454983295482,14276963310680891585,18363006839991755260,18311309449487028589,891977459666054400,18215302140788137884,14539832702812818657,7926006509914081241,9012500960697961649,13938066974488719631,16248161790258444815,67852022460645618,3310162291728515316,3670649741441320153,17523396871650807564,13839452579935883058,17411181206439723257,5050469572972461405,14703244946846342644,16100112342530791135,2257956053932007462,14051757781584109470,2480907323411549376,7924576968227287311,14206288144471202882,3467192000122613232,14743802689008117471,12685708421725872028,17302653982790607132,16072390134620863233,16075549597183011955,17996637621260982822,7731854878704750093,13743500316353056107,1222646465316155066,14281747902177391716,12370098781258737328,7268281668164194253,13454048027978895181,1129078297510144798,13455391052546095793,16913847906223173834,16972812567545242096,8911352058778201003,13031463949025480555,14992239020064690922,12754972455959706292,16099098736058586298,71162726428245030,7689854650248196111,81442475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w210,w7,w5,w17,w78,w213,w194],[w251,w210,w7,w5,w17,w78,w213],[w210,w7,w5,w3,w78,w213,w348],[w208,w210,w7,w5,w3,w78,w213],[w210,w410,w7,w5,w3,w78,w213],[w210,w7,w5,w3,w588,w78,w213],[w587,w210,w7,w5,w3,w78,w213],[w210,w7,w5,w3,w78,w213,w194],[w210,w7,w5,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 502 [15425333447023592224,99427926711387091,4464270465316024801,891939594429555943,7922231329454582635,16126386578454679970,1591480881384939574,9035125609077028575,1086553744949956886,17775724225998057136,17946788444111900560,2067346553418416384,1428418188231392609,14270858626290631710,14727077243688236720,4473940274474989279,8892277983919426379,7869159742304791313,15336655408567899359,15640945890533885620,9035910737758183191,17748030057528863505,17730579010551460256,15758991252565746541,8349529873559124663,13901123378253351608,7690667395949587126,13031121355874677974,17782018258833683530,14297535373470099169,1102654788180516704,18361569435332601050,9065019604722214433,17430807428478710502,884473353210175297,13454139763044298950,5612042248360361178,12350583636857255126,17730579009193554958,7688540720317821805,15123633914621398699,12322114570816527031,13030803484955647915,14992239020064690922,9470496217151634100,4616025475865106959,884908952424366623,17999139551551996719,17349571325994142770,1138285876185365856,17373972635762883008,16282723439595286784,68012465246284621,16126278021031543933,16073746428485986870,14302706974524838454,1485146367914532672,14158544336728743710,14743673147805792704,16084288362338203359,14717218528882323655,2625028815780398815,3857]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w251,w210,w7,w5,w78,w213],[w442,w5,w3,w17,w78,w213],[w203,w5,w17,w78,w445,w194],[w251,w203,w5,w17,w78,w445],[w203,w5,w3,w379,w17,w78,w213],[w442,w203,w5,w3,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 278 [4615978576262881295,864955075871698959,17423302131221270476,13890990265009164544,2168097265258098172,16233722712490701836,14743673146959315137,12304313687903965999,17745667831463014880,4468664509039666285,16841944846991891372,16256589383147208210,13092502540114587906,16221573336677424665,16187317079396909103,16178176639492231031,215627767407972495,12253866270100057584,17319537359464018912,12818999404746806381,13448995264839989685,122688644453212593,16068989078202260254,16840698460627470662,43799470364276144,13957811570914037403,16119629859963026506,5568383614164270150,16085923361019807455,7924560301217685445,4340344399584992244,6259893097554779052,13972893090701306288,170516341254579]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w443,w203,w5,w3,w17,w78],[w203,w5,w3,w379,w17,w78],[w203,w7,w17,w78,w395,w194],[w450,w7,w5,w3,w17,w78,w213],[w451,w203,w5,w3,w17,w78,w213],[w589,w203,w7,w3,w17,w78,w213],[w462,w203,w7,w5,w3,w17,w78],[w203,w7,w452,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 410 [4336404464935123968,6769397052631718811,18378974772767496983,495379444423150941,65785548533493232,13230338873484880958,8280343035395310313,18068919399311191195,17564297335439893869,7482131776517049693,7410074395372024335,12994819634239663606,13457815340977471721,13958439613750406641,17994609163036111290,16888757082617197,4332070332048358460,13283049885836127131,16072803640238217657,12759209408578066982,4962686482909830640,7304262134669987326,136713139212263003,14972146915841279918,6827095281737886655,13646447206559312720,13020675986836368829,13900215647423640244,7923907636423429639,3696053074406700949,13900560575209614080,13148177809642247431,8939214010195130295,7456367650822697952,11218954552090538208,16189626665763089195,13021819446952791217,13237221758041029476,224620458855686199,12694243402160226544,10055238208024609458,15813842858516997386,14559697805133428238,2452270873792876035,12401508955114899167,17550798984369122577,46445]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w203,w7,w106,w3,w17,w78,w213],[w45,w203,w7,w5,w3,w369,w17,w78],[w289,w203,w7,w3,w17,w78,w213],[w203,w7,w5,w3,w225,w17,w78,w213],[w197,w203,w7,w5,w3,w17,w78],[w203,w7,w5,w3,w225,w17,w78],[w197,w7,w5,w17,w78,w213,w194],[w197,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 468 [10127606064759933952,18067523308111155403,2801145786458499472,13527477309062364091,256969075159931651,1994440541705712414,1080916694403440667,10443848776590356916,1082749898565878028,13527892764905532921,4323485514498620337,7632856188375472,17663060337316745419,16123570515495258961,13493049336279054646,3593933477739627451,12974589257699279072,10108432656285848049,13028274573593485605,270225275708071410,3315121684502232080,7922873810432174849,495135036176798165,2166233014464769525,3679161495346995504,14101798811473620464,12747223300917408563,8341638217840987635,8493507916420333791,16333814749704807350,16072830118683241968,3652422868372781062,5616568395666743083,4255465980278027191,17815171127358611761,8243521846098460823,13599950497175130347,18210170811308207600,6227902582390710893,77637352602484029,1425193514012109803,11594292803676471312,30414624630243585,6604139121794826,1224996785328909809,93465018590498567,16627535760239686430,16097736909368225264,14177577329978297190,4265930425256063260,3527272709538123571,1611709434204075831,1041669479893542561,17830612719579107276,50677360774157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w289,w203,w7,w17,w78,w213,w194],[w203,w7,w5,w17,w78,w194,w348],[w392,w203,w7,w5,w17,w78,w194],[w203,w7,w5,w225,w17,w78,w213,w194],[w197,w203,w7,w5,w17,w78,w194],[w197,w203,w7,w5,w17,w78],[w197,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 455 [9646519021251250955,11736557545778461879,17716910597429202442,319191691033702860,4354828141195894135,4500467558674092528,369150475737510880,1946030058884256240,2384797933277085952,1250693450692425233,28225167876508763,3472281174780294367,6587078092356169962,12682435642361997023,16074156793559060229,1876318852003794534,11601587124874276865,6570208431538079199,8457186448972455727,16094563292184373760,14665373081639697377,3953910756687289368,7412705526170189235,107178954140896767,2164400765814235152,12950728562311654899,16117949718036180467,8392140384812558598,6769949347165402383,16122145531055706519,1235921096611533045,5616891944932284273,7452877060453753640,3708553709601099379,16103032645061833531,17542421113984989814,17523773541629146989,2294423428774944560,17829174499193364986,16102392854806454118,1253653472589169030,1095284225602361294,3978702617704943091,8252529055282476603,16102392854848982030,16994037631659565958,5219095483446967019,7923387414475038475,17836627212370834024,1014385132183591021,220122104539772131,13035453220837295839,2196497537541604147,60680104194051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w203,w5,w17,w78,w194,w436],[w228,w203,w5,w17,w78,w194],[w289,w203,w7,w17,w78,w194],[w203,w7,w5,w225,w17,w78,w194],[w380,w203,w7,w5,w17,w78,w194],[w7,w249,w5,w17,w78,w213],[w251,w392,w203,w7,w5,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 353 [14798252294435889066,2480916076196656607,9718486731079086823,16187317079622737676,16748309633658326905,16189608162070392304,16143555254979068664,16136662355757890214,15018940773034753493,16069290830735812319,11882499859596379766,13249623581230330848,18335806697240240307,8807813516824811869,17662851670611322683,2040677943006457181,7922930648132486879,16083347600581261113,5291156930820978052,3581209431033000423,5286649481383575579,2385812888069684027,17445856327708470769,18388045094431691117,10871523946493355885,231800000895382327,17526667308099582880,1115088267276159341,6918508240979766901,2748903501468743475,4268194835853618737,6918484569652883466,7455161790523726907,232081475764446407,16357925376275189360,1577271755098230274,4296974036541236030,8435088038288061370,216575207899914526,1306291973560209678,16097068638608775950,6282100320341]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w203,w7,w5,w590,w3,w17,w78],[w203,w7,w5,w17,w293,w78],[w591,w7,w5,w3,w17,w78,w213],[w7,w532,w5,w3,w17,w78,w213],[w392,w7,w532,w5,w3,w17,w78],[w203,w7,w532,w5,w3,w17,w78],[w267,w7,w5,w17,w78,w445,w194],[w7,w5,w379,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 435 [16222579470117216513,6918289626397655857,13911630306135491043,16213265850763838403,5617365178167202736,14102955038850868152,232866062373434295,3675836592719525680,13528743235257938144,12775320293021237195,15191439457243616788,4926949273959183035,1272929963057684182,16238673907462574336,738637940737639601,13545719447661462624,16479000801284193467,15192245575360064272,11529976665290251218,16073593429705775886,1564363288444214886,720881664756089089,339089708134629648,6953803453850222815,6993610184500794847,97777415764967515,3320496386874597633,3110686713424473590,54313969057546928,6587425110069285163,15898060066947623771,7921859050619338977,11941857436092334569,1026640373669355658,6557341250986415839,7921882533087556576,16071779100950388868,1040870325281927590,4407946776297479690,5832254980735573505,16072853518245384439,403846336406]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w7,w5,w379,w78,w213,w194],[w592,w7,w5,w78,w213,w194],[w251,w7,w5,w379,w17,w78,w213],[w251,w7,w5,w379,w78,w213],[w251,w592,w7,w5,w78,w213],[w593,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w542,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 302 [1054588742326422499,16149472722490008807,2534928949284793842,128114487803889699,11882569508950597122,1058380961326081504,17523771274725613803,14627854789601456944,849962829617749771,15186916199631385322,6589627564110708755,11761719965433857463,17309364385259654963,8208455107052953648,411927306356526714,4043684779873142670,16683446144616313731,13041321387264706688,66241091577094379,13631601936971378763,4860547030526795,1567165877644338618,16232146558799029278,14626771623806501120,13108588808450583487,3098791651943964766,15191446191095171883,1567169874901027611,14745857]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w267,w7,w5,w3,w379,w78,w213],[w7,w3,w379,w17,w312,w78,w213],[w7,w3,w17,w312,w78,w213],[w7,w3,w379,w312,w78,w213],[w339,w7,w511,w17,w78,w194],[w7,w511,w3,w17,w78,w194],[w7,w511,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 381 [12439190336897725108,6600869936602734764,5450493241825955501,11942039498051683403,16189034356805001230,13457242502784464307,16115126251491080897,12087863438105228630,12024359920280783484,7907190779447766512,12401536285570481005,12330322795533963180,11650824171011104682,1993998540683848731,3151318160783420443,2201042077752172219,7867432220204198843,12745382275723234235,13514073127809112043,16983125576275144123,13457242502619444944,13457242502633013681,13457242502649790898,13958848206847720129,2169505430106124723,12440251550140915626,6516130226070493966,12686107630656887579,720646316542008065,12745446490400228366,4270455035624316416,16188091273085722203,270249012349756851,14042256671241878574,12708608303440989875,16157804972380720652,135304664972133313,11582326656714843871,859321161904010443,837874168764751936,13033593291454229518,13749138629062609664,14186351118483588096,28174]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w7,w511,w17,w78,w194],[w251,w7,w511,w17,w78,w213],[w381,w7,w511,w3,w17,w78],[w7,w511,w3,w369,w17,w78],[w392,w7,w511,w3,w17,w78],[w339,w7,w5,w17,w594,w78,w194],[w339,w7,w5,w510,w17,w78,w194],[w376,w5,w3,w510,w17,w78,w213],[w7,w5,w510,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 326 [13097520519708717242,11794931481733677235,14630788689054185995,13837211857027132427,12024589017169129653,2160567746191633929,16486283006198877180,805086650861478065,18303756850142645036,12961425896102813445,12690593024445383136,16192657679765409294,10024524312549124273,16768060895963135070,19081641498510278,271271767509811260,13681969254011669278,425785740929736200,288767727569373982,6558371553115899040,13846032422929840,12996257256153920234,17604014278949949685,16158955105631077981,11530414901457585584,411927297766611758,2180798455190649630,13249777414241797211,4832954220361245362,12735249422034530318,15123265535013003452,5769465028299375299,351381105135057669]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w251,w7,w5,w510,w17,w78,w213],[w339,w251,w376,w5,w17,w78],[w339,w7,w5,w3,w225,w17,w78],[w339,w7,w5,w369,w17,w78,w194],[w339,w267,w7,w5,w17,w78,w194],[w339,w257,w5,w17,w78,w194],[w339,w260,w5,w17,w78,w194],[w339,w289,w7,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 313 [1304428575860896224,6602484520991065154,5579758508302506,8389626669572669361,16266440441154509792,3527931083358678701,479316289460591479,3678880204956557070,724640698438200107,4340377142333357070,1260346949532835584,12682956159033672864,16076179417459212293,1157436811141820070,1010424454413621105,16149917609677029601,1446519560613507136,8147041005236314017,4663159660934967575,6627892008287470666,11542934959121503456,8193982260830332702,215624705082253342,4470471831282977763,779313492244517111,2017665464325562571,11809505909098444256,4469227837389776670,12689874921684954615,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w339,w7,w5,w225,w17,w78,w194],[w339,w380,w7,w5,w17,w78,w194],[w339,w251,w7,w5,w369,w17,w78],[w339,w7,w3,w17,w407,w78,w213],[w339,w7,w5,w3,w542,w17,w78],[w7,w5,w3,w369,w542,w17,w78],[w339,w7,w3,w369,w17,w407,w78],[w339,w7,w5,w369,w17,w293,w78],[w339,w7,w5,w17,w293,w78],[w339,w520,w7,w5,w369,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 406 [13177284052922638384,32053112764853747,16071835134736729571,8435091154887640502,17357004591195328302,1058355493950914648,16150154952179720718,17502958608363749489,8070981620243429208,1504300094914038286,410073994417424897,4905444739235311934,1567165878072883729,13378956069408647809,13505571510057757617,1232599481710653723,1290965127762951228,13464304596819227663,1154224289488154897,11817492888655606785,6627938740793419194,1878348749249134916,13092334512787469451,4340363500140433333,18425550648145674497,1963825299893522792,14105584880630350913,13505731993666198179,8935458000978360031,1712496624895331844,79564432123629891,8147029420235143104,16144859331047043351,4098315108746131392,16175988448139796606,9058673380692872819,1217032531918184478,5351336011919801378,2304454333180911841,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w339,w7,w300,w3,w17,w78,w213],[w7,w406,w17,w78,w213,w194],[w251,w7,w406,w17,w78,w213],[w392,w7,w406,w3,w17,w78,w213],[w595,w7,w3,w17,w78,w213],[w7,w5,w3,w546,w17,w78,w213],[w595,w7,w547,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 384 [3072186812248209681,1980296778146428090,1274996645799571889,1994440542481289499,1085924335285287441,16082410358141751732,4259896387843273620,13199050780751641355,16362082245498941715,3522197612175626099,806447674247274782,16936643927837716659,3508639508205096459,3905910463156727984,13199499781672760079,12811352304115282624,12096963184331262748,3511342866641595179,7893523286995308723,5240143362829032301,11644424671031586187,13483241483394552203,2188685351608593339,3295433355620515003,3595486498669661883,13251030472206238636,13505484647406917339,16947906019243831776,13839054499714347819,13820350735746981720,3121767154991558075,15974801877290953707,15975072565550207060,12329361469083472594,5993073032719098075,283085545186837932,138972513088693566,5777650852708032003,138546748067803]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w7,w5,w546,w547,w17,w78,w213],[w596,w7,w5,w547,w17,w78,w213],[w548,w7,w3,w17,w78,w213,w395],[w548,w7,w5,w17,w78,w213,w194],[w251,w548,w7,w5,w17,w78,w213],[w376,w7,w17,w78,w395,w194],[w376,w7,w5,w17,w78,w194,w348],[w376,w209,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 409 [14609692802106997811,13069084239059274440,13550751721777053933,16077289485508516763,6115239467844444086,12876848931085749744,11172963024645172274,3328441710093410011,280736142493332816,14627915409188064694,2241387420244512529,1988650507093869040,1963836286832848044,1088581455907254587,13461560216064680372,849808154833899953,3202837599610850059,16381054062090599724,17382552120023298834,1690274235484802157,1384029052233518614,16082622352070504115,15912292665762690001,2067346553449750832,1428418188231392609,8605089586220229406,1662222098061726059,895636750545588270,1228094140004291041,12818288615431536912,136716640289948133,2414234832860154110,72439199119905121,14330185486131160799,13159765133453336577,10045646230161264645,13021630815430875662,7473642280228453220,7112418219749305840,16090799525191394016,7328970811478376902,373216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w516,w7,w17,w78,w395,w194],[w549,w7,w3,w17,w78,w213,w395],[w517,w7,w17,w78,w395,w194],[w517,w7,w3,w427,w17,w78,w213],[w428,w517,w7,w3,w17,w78,w213],[w7,w369,w17,w78,w395,w194],[w267,w7,w17,w78,w395,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 351 [872690596545872096,2115543982168369948,10511133095013248091,15852893943728454407,13888472015346709727,13885688621161299662,13518082440895184590,13680469798567066043,13475315576457001915,4547346554089576849,12948339116306254530,10023723298589535734,1984709865897725467,12442510202457939227,7922082097129566432,801055922000169788,12685708636824252427,17072032511924325875,859321163292323851,15998389927728247520,13342926662979861435,13175481721618534833,13308614850133473681,1989390074361524658,13105646008009600365,1957688266403723442,13524837564872010523,700794312460450235,1984695569926044446,10023606053233331053,10016089606398679835,6660244659892248603,16097073766302277393,16213264185836650549,10511132223436337617,503842294325117207,78468704841740513,1228094140004291041,4740185619691208976,9351075778057477723,2779959693695835]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w257,w7,w17,w78,w395,w194],[w260,w7,w17,w78,w395,w194],[w7,w427,w17,w78,w395,w194],[w428,w7,w17,w78,w395,w194],[w7,w225,w17,w78,w395,w194],[w380,w7,w17,w78,w395,w194],[w394,w7,w3,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 343 [2021618683510763744,2133894358781082427,12745410200826022747,15398338991994387203,11357334146373761497,16407107001640804443,11321377710384377328,16198054438580738845,12818295349940257712,12889367202384959957,16072228858265983445,14100987886480246676,854659645733293557,13745180370814102764,17344981410066575829,914454054095059229,16148850536765898928,17420970347613421615,15572862620668038253,14631264865520496817,12808739326168865792,344207810214416064,6610723229567290142,12950018126022310368,17560585834878234099,6769406943055309645,13321748430269922083,51142519871361205,15397837972647758606,8717526441707026905,17420970348133516000,15572775759249460333,1012378402411296177,4259428934014320668,11350678411071561051,914530065861848584,12690864455464586416,11046119030314832283,13914368304838848756,17415700271866102848,16139759767652490349,17387830473787511425,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w479,w7,w3,w17,w78,w213,w395],[w429,w7,w3,w17,w78,w213,w395],[w589,w7,w17,w78,w213,w194],[w462,w7,w5,w17,w78,w194],[w463,w7,w5,w3,w17,w78,w213],[w7,w106,w17,w78,w213,w194],[w7,w597,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 370 [142903430883625881,3151265793897639967,10020944077564458171,14330191062306960523,16798016565782126870,17302754033532931249,3151142167322409729,1988660231535910843,17352599953236233243,15932496478280191085,12962372494199429915,14821859578660893164,3612799860346719666,2184773794690571739,5921673700148321499,2113627614837846046,13898164387967619541,16158086494335749640,2471982174965552081,10099536071438233011,12812094313421790092,16562882347357990397,13821487946046357513,5425537841989702926,13536648461373133078,2162677812919841970,16102057740521760682,15789096024620367558,14636225862334881053,16150519717510107678,153634562782864677,2098116528055407150,14658462323826302293,16513498871251057422,16572210756141653553,13525114192069902272,13497778817537655067,33851927838]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w238,w7,w5,w3,w17,w78,w213],[w238,w5,w3,w17,w78,w213],[w7,w5,w17,w78,w341,w194],[w7,w561,w3,w17,w78,w213],[w7,w5,w598,w17,w78,w194],[w394,w45,w7,w5,w3,w17,w78,w213],[w45,w7,w3,w17,w407,w78,w213],[w257,w7,w5,w3,w369,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 344 [18194801703484652544,5414149097228659708,13898908607318515470,4049724205224942548,9384942467853458947,15483219389118972135,16730149104832744993,13212221474273897984,9766106540754623349,348711225112690919,2318832462942904862,216715605351217120,10101048282441897695,2467507252744703707,16506502073091022811,16955577624415976707,13527602425115881701,13050870881979670098,13487523028340203467,7907052503043062573,2165025058600583909,135457843631406011,72358744777498145,1433706326698893793,2672109222024569089,12370204600742503742,7205678310582010335,1953291741552761119,13527893799941540248,13511052700648519868,12747864503955915195,8943739329436367038,14463889167991016344,11002497010425705154,5618476789235655185,9168291506286358668,581049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w267,w257,w7,w5,w3,w17,w78,w213],[w267,w289,w7,w3,w17,w78,w194],[w289,w7,w3,w225,w17,w78,w213],[w289,w7,w3,w369,w17,w78,w213],[w394,w7,w5,w3,w17,w78,w213,w194],[w7,w3,w17,w407,w78,w213,w194],[w209,w7,w5,w3,w17,w78,w194],[w209,w5,w3,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 430 [16117659533835547467,1840720845460786134,795745727054368240,917806061504939480,5364614541870042752,602091056548290620,16892657695195196,16144983414741401660,13485250995865454768,10092244670522047435,4380610853805633760,64524681471049957,2142512538732287791,580624605977058779,1012667930447304415,13597154231483144378,5904465602001222443,2273099887743430131,16166994454144994053,13524317579942020032,10018463786103529944,14630820837250359435,1459820153711318507,18090894816111548127,13771992266242973443,14186069980525341183,13391136425475530235,858916542711798689,11581019545928403947,16216081344766195723,836150765319798960,10561238866386955308,12731969792335657403,1647973160632168635,16944935129995669512,9224449357170782720,161568844489148604,148058165653910242,2306408160478070818,1039751032464220672,144370405467521504,4468184365988504110,5621029287986717186,16150504208146238978,639562196801568290]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w7,w5,w3,w225,w78,w348],[w479,w7,w5,w3,w17,w78,w213,w194],[w7,w300,w3,w17,w78,w213,w194],[w479,w7,w5,w3,w17,w78,w194],[w7,w300,w3,w17,w78,w194],[w226,w7,w5,w3,w225,w17,w78,w213],[w226,w7,w5,w3,w17,w78,w213],[w7,w5,w225,w17,w293,w78,w213],[w257,w7,w5,w369,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 396 [16121948911432154248,64984443885630438,13035737300775134943,5621095830038519429,16162976990748167259,8426532549928202420,946401158427329835,4086929599112579992,12255082171181333539,16999718301653102065,13265401272304841352,13527049219739454652,1013504401057131440,2644195864736567826,827273699455447371,1234388635092741499,12852515492531276676,9644535386698141710,9809505592617063464,5493870174619336930,16743622681921110242,5616238234055740961,15900564254683685596,16351421405549751074,805617366079336065,16636275231033270497,12335399845246449861,16090583353772604083,14099431700566079206,18229510326150131199,15545674623875765739,21319245089337570,10799477127421049675,16373875430927044158,16406885545447256560,13901966987567729670,3448538309793156616,2370319616071364031,6115238367201385387,3463588183102320864,13721887927493650143,17351927316977922188,151]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w257,w7,w5,w17,w78,w194,w348],[w267,w257,w7,w5,w17,w78,w213,w194],[w267,w257,w7,w5,w17,w78,w194],[w599,w7,w17,w78,w213,w194],[w267,w7,w5,w17,w78,w194,w436],[w7,w5,w306,w17,w78,w213,w194],[w7,w5,w306,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 363 [2684014169827297280,211875941170133954,16193910696479469792,1053857598040427456,14989586219659209307,16636036520324304389,15820036556164882238,16073348744350195597,6048718122820437732,6724988967310516061,14192777413098993375,4559364607088575229,6876422502307676661,6050733252483078144,15124297403874434338,19656896627561461,17714306805286028020,10105573806373461843,3232418143276948254,14631734173141352667,12818684912646074851,2185867462004396285,391064210735238576,5023114519313518149,11848810023272849243,9226369004972409060,8205378181231411328,6557276379396103947,409832790305218032,9718490794949804124,12891779027428528142,5832695382383575277,89276138784570685,13046679979217248030,13194969527938142461,6128851200608529904,3467450098224125403,2201202843559947760,15798162149761371867,6338498914264397071,12492338738565591070,1285]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w600,w7,w5,w78,w213,w194],[w7,w551,w17,w78,w213,w194],[w7,w5,w235,w17,w78,w213,w194],[w228,w267,w7,w5,w17,w78,w194],[w342,w7,w5,w17,w78,w213,w194],[w260,w7,w5,w17,w78,w194,w348],[w267,w260,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 396 [3295986817354052146,12962237489503804635,14190193598523441645,6044071509713772040,12818312387739471950,12819709529105301997,6775891807217828077,17789178718302549388,15781146753354558904,208046168466150368,14751765658555422431,17430491993431141816,3183160019696590701,16077376854542909757,987785093526174454,862121659712165134,5693122224895688797,14989322819597611009,48078817294874069,94366640695630683,11547235860626667231,6138412551198779995,13832488547869654194,15186916205471249328,1227194674704801555,4255465913582834993,17524548176925625659,5278099966484608848,15219087070505076703,11864884951768870202,13555372619413047484,10662908768838992864,290445942562274492,12839657949447786144,410741284695719941,3333017013197226286,4612897431657777119,14448673905165213454,16110488633609817669,16455384229429428743,17311852678147445744,4610381301774244802,126572515356601]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w601,w289,w7,w17,w78,w213,w194],[w555,w289,w7,w17,w78,w213,w194],[w289,w7,w369,w17,w78,w213,w194],[w289,w7,w17,w78,w194,w348],[w267,w289,w7,w17,w78,w213,w194],[w267,w289,w7,w17,w78,w194],[w289,w7,w225,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 437 [17559729436306934795,15883926554989588605,12748759124480741553,10091313444290239648,796728163476179852,13887428047995177995,859074327194902190,10091279839952473099,832194217044053003,10119319030098238731,10091349316607871755,17344462504230176655,13315105778639339645,14467829921605198051,14327877586636423352,13599405274154436312,729031575885099552,18222935428286067999,2115296604823978845,13843158091763228123,13476986290330161649,10018455147268279813,12141962689079881472,914244674544884574,9075562620097693724,9351076879945035968,627372660284218203,12739276844134609035,14846079935458495392,2115296548643271473,2018118885338521051,16187538955963563504,23065339723974786,3316253376246389853,14558870995215253595,2053949151789194369,828908765887711325,2073609324701686875,5358229665869192988,6603901902266344541,16491931209230408795,15408421492430588046,14419500719793360901,13092116996653023233,14751765673373382088,14234785545156669672,8060125559538077233,17055146897236144604,15808054658739208640,5827898831363228128,32357558159105461]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w380,w289,w7,w17,w78,w213,w194],[w394,w7,w5,w17,w78,w213,w194],[w7,w17,w407,w78,w213,w194],[w389,w7,w5,w17,w78,w213,w194],[w389,w7,w5,w17,w78,w213],[w7,w5,w369,w225,w17,w78,w213,w194],[w209,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 431 [13669922281714600844,632471737595703773,14066179852192500508,3858492003695046888,5892993156580069390,5803835578124393230,917806384499968785,1449617925991551010,4464206617034183184,12568967396026237975,1720370232738020852,16114299416114290457,1014875283527809287,16136944753190089211,5275368159380897764,17072032591474002700,13721889628836978955,1720106367465866410,2022410770775461581,17343563010316038881,2873027371079565949,869699527344435473,805601224496255711,17019804414503976433,2531217690708667403,14631677095125002207,3180319601421145579,4675277282751888684,58104723066015224,36170703015795588,9254598666084104,409832790297739538,1576823361237488351,16078106067827629745,16234451204440990452,2585381220634861089,13164176679632494910,73672511122823950,16072047988451574992,1013806671197157159,2176609973753888052,9197617441587080705,6187695483429620397,6146833925486536122,16869923207833699296,6565123056351225264,148057786418735071,8450515127697436]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w209,w5,w17,w78,w213,w194],[w602,w5,w17,w78,w213,w194],[w209,w7,w5,w17,w78,w194],[w209,w5,w17,w78,w194],[w7,w5,w225,w78,w194,w348],[w410,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 364 [2432538259451535272,6115608905177751324,3037710941641715205,6775666646644861096,3037642056095448586,16150717624663300955,2462966383451702708,16681940079101215459,2842365598839988388,2873046424707146464,13963422862812246203,14246490722789297697,9074753454546482132,1725384208363122658,13970759902986509340,14178670719193629131,4647147200636153339,9633698472465144872,567348007584681051,9075248151172072652,6557508194514632946,9349815732793259999,5502091752210832412,2028928248121014239,5502138368336075906,14180999458703132700,18997300736842529,4026036651526828482,18142249582655687301,9075562620097688445,12153670444129317106,126241590008851082,17294387605322816366,664244685662880637,13405988477103164350,3196215505419771068,5769638962932209166,12748069892398687237,4026037059937241765,5622094187572082107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w479,w7,w5,w17,w78,w213,w194],[w7,w300,w17,w78,w213,w194],[w7,w5,w259,w17,w78,w213,w194],[w7,w5,w259,w17,w78,w213],[w479,w7,w5,w17,w78,w194],[w7,w300,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 470 [4376570898320509713,4702061281883181824,13971386426545201409,17371580999066722881,2026542633530490477,17329272752832278001,9075310775033208059,9375711434384690371,2485791220094251787,15856629749716661276,5377569393020136945,805162202066092584,2069435625520554268,855822402033753217,1279339920456860188,4025970405652701633,859328744494533406,16636196010694533100,1281543333411807038,14676303198313902336,16176350727571753739,2019883124843521466,17720515888049752576,4407946905384730098,97702801328484369,1153204216563568641,4746518785998914993,4776031430654590992,13990982956492212191,7922360937587887169,4935366608435314955,5502138368336101928,5476414267766608156,1246375723597676335,6566746065405602588,17391844106973549084,5178870485414380573,5494407083585483205,16097129454329902141,14143643131657929462,4747388053236778737,15294063762178290764,2025643614268809029,9642708301038522159,2039041860245643036,5502821452763439554,17422187302624943964,17072032502813736781,15911056945221918475,9273413059462332968,2432766373887729419,16135284677277692444,2119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w7,w5,w259,w17,w78,w194],[w200,w7,w5,w225,w17,w78,w213,w194],[w226,w7,w5,w225,w17,w78,w213,w194],[w226,w7,w5,w17,w78,w213,w194],[w7,w5,w225,w17,w78,w519,w194],[w484,w5,w17,w78,w213,w194],[w603,w5,w17,w78,w213,w194],[w604,w7,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 401 [17962571231492691416,13005826485512908653,14254387793946942557,26861025391654324,14414645941159982815,2486294719126958257,9350816121921231752,16082774221746454556,3408115171034514455,5477535987942020063,13987154743298941245,12708048944599532033,4093006659522000325,5616866480520224515,5179109326211964733,15436051799443234687,17509348097700232692,16136201696992686850,9075412817287181974,8322073009221138229,13067158907679727437,2723493854130306544,4428584282139082066,1155269919727767357,3741451091732804946,8206536459342503735,4304436268919110414,1509074732729709371,18067385208347357415,6772222346376512893,14631011059727539216,2162220995231201803,15186918265027026735,152565698399440931,3460119503760110094,16509636590804607566,14190201173311236289,18280618535007575560,2513249581575353725,16379677966908195813,13971629357158576676,10114531455015633448,3315454009909556197,3820430438597402194,3232332032145263678,13064389193452280795,3467449771517218396,3295986339310096864,5644101989259616992,80]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w7,w5,w100,w213,w194,w560],[w7,w561,w17,w78,w213,w194],[w457,w7,w5,w17,w78,w213,w194],[w285,w380,w7,w5,w17,w213,w194],[w251,w394,w7,w5,w17,w78,w213],[w251,w7,w17,w407,w78,w213],[w251,w7,w5,w369,w78,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 362 [3123211000223742951,9075913910871190962,17129960828664666309,15799176036337168933,15806468171129691982,2223509589649639135,1070482923583561776,6396765741326850860,15383730889047788428,986321654904790747,12836672280055768382,12735994886715964924,15186916205882293427,1254216272475315987,7149220538897093937,15254730869525223135,2818183796326428144,6690990196786007666,13316497391179975215,13668671324996092653,14218383855342183261,15374166263407074308,10112142598862810676,13042676705441745077,18424488993323215694,4674935197418856291,4407946775829203915,4788416298088448481,1295801515687090628,12733940090428739579,13294835797680926336,16077953959566817408,3508502792190329605,13261726589855664907,12961798160921594752,12758892026124222688,126384042741451548,136710943873992830,6561326710556682207,85787158643176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w251,w209,w7,w5,w17,w78,w213],[w251,w209,w5,w17,w78,w213],[w251,w602,w5,w17,w78,w213],[w251,w410,w7,w5,w17,w78,w213],[w251,w479,w7,w5,w17,w78,w213],[w251,w7,w300,w17,w78,w213],[w486,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 322 [16125983013909475563,16222752882763203687,9295451426824376896,6769545629053718404,9825596691114253237,16069092331566248448,7484850759754711911,2187541459129994886,16149492312948220384,144927136576549411,519939130923356670,4469964362064454174,14676684388674962402,1594909561593061558,89295053948040145,11939299899562435600,411437697242718218,12759191829571889950,15132143937025783884,2919603723159388867,2454893134058144962,10245322115987411233,423095957966668065,16725843316856004135,2067656980099269312,16985040380317537250,5419496480874232992,15840864327836193611,4229939718144084763,4484636245806169102,531920851558262]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w381,w209,w7,w5,w3,w17,w78],[w381,w209,w5,w3,w17,w78],[w381,w479,w7,w5,w3,w17,w78],[w381,w7,w300,w3,w17,w78],[w520,w7,w5,w17,w433,w78,w213],[w375,w7,w5,w3,w369,w17,w433,w213],[w394,w7,w3,w17,w407,w78,w213],[w394,w7,w5,w3,w17,w293,w78,w213],[w394,w7,w5,w17,w293,w78,w213],[w394,w520,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 413 [9973185219810936800,5205383891491981323,2187375174860311496,12538619533528171008,13149939732276502556,4468104857493831912,16320484197110022882,829821294299196947,9548824442150054792,12961674361924230696,2199974453924639004,2441146584677610210,13700486757767766763,12748482161670102516,4666040719272582654,1924409635036741828,810855402410429761,5570181079207032011,18425387313467757051,16230177200627860013,12377033046966264129,1099491801451050651,9784008692357370358,12879086136027552420,10455594088584157515,12979758932410641908,17433738534380126410,7484977160206139167,16283693874394558748,82520457119697985,18180966761399574340,11528073751915126531,632971647301239066,1499062835069919266,13453391473262203934,17384142283620187642,5564054344986204029,16139509170685606733,16242089118280512887,1011986864882601649,3182986365122690228,7205672469884166461,5569469171659705361,18424542412075376401,4548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w392,w394,w7,w5,w3,w17,w78,w213],[w7,w605,w3,w17,w78,w213],[w606,w394,w7,w5,w3,w17,w78,w213],[w208,w394,w7,w5,w3,w17,w78,w213],[w7,w3,w17,w407,w293,w78,w213],[w7,w17,w407,w293,w78,w213],[w520,w7,w17,w407,w78,w213],[w392,w7,w3,w17,w407,w78,w213],[w392,w7,w3,w407,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 408 [10065826325474751664,16987491668540982457,12889790040942297024,13524839310250074552,15830948649630755774,16770194156670741426,810842253199272881,7907119310636497678,8610317784694066875,12746410448424398911,5720661159837163364,14396302528657178698,16083203495860494151,8983410297259800951,1712032134183266246,16090666345064016769,9077473076351322608,13516024730065362855,18283975605905730489,15833450953995761533,12761250379616147398,14605531892303355386,14397013909276312384,13177284134761179975,7478168596951509786,16680764274799796139,17518422845332132267,17833679319589485692,13911768643678178523,17642782854564490773,9275176119390972029,9275304989189466926,17908306493656928440,1288227603285222493,13886861595029015326,12880491475752968590,1991965197680578736,13527585027762325019,11073113139094326125,10052644157716204459,4070683114227731217,10029113527754525593,11855689935439915294,11144360347917064478,13677652763889232398,1056297222127081656,2159679104048860043,1842277395886476255,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w7,w3,w407,w78,w213,w348],[w562,w7,w5,w3,w369,w17,w78,w213],[w521,w7,w3,w369,w17,w78,w213],[w521,w7,w3,w17,w78,w213],[w562,w7,w5,w369,w17,w293,w78,w213],[w521,w7,w369,w17,w293,w78,w213],[w521,w7,w17,w293,w78,w213],[w410,w7,w5,w3,w369,w78,w213],[w209,w7,w5,w3,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 358 [9790704512066620072,4472611782708117142,5662116952859521513,9075645962954312593,15976325445875916774,2489570958501263304,5904221210527314619,2273052677463506419,1010226279700516869,15052957105187228555,12745340374721739709,6607549979634151432,12886183642802546172,13743788354929089467,16509635395800211035,7862927952484686775,16072989779199910075,17327563493466423392,14256388399824684925,10097770257344920647,17533058731563532412,17529663146207422333,13093565763538706513,128220507782901997,16148797781577293596,5902182691897915568,16374529614708323724,2184773791532129873,2030562602522238939,7340955552569545701,11838638945658096490,9076057133659538432,4326285830935079496,16162890589551309280,17636370642845873328,17600077877506753728,16089401041434133696,689060700786431623,6591922394160462652,8453758848635]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w566,w7,w5,w3,w78,w213],[w209,w7,w264,w3,w17,w78,w213],[w7,w264,w3,w17,w78,w213],[w209,w264,w3,w17,w78,w213],[w392,w7,w558,w3,w17,w78,w213],[w410,w7,w558,w3,w17,w78,w213],[w7,w558,w3,w17,w78,w213],[w267,w410,w7,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 371 [8871530417888135135,1050632968478612254,8863903331977245152,16695100114710542715,1043453816430754561,13483381994827006441,9577216500003728749,6115640401855020156,39278000653335204,9076485941994846392,17359589298577858482,11095759638863915133,1954205165735229948,12820036262801685278,13475592188468583355,795883376483217897,10439547081721325535,9288971904591051646,6115640402391891068,2371341514626169508,2204706128743936489,16077408642448013451,18043247461538855207,13442015533740963453,12253040849613185457,13311434157549206027,16767510991917984152,2200868960748538768,1972778705348444906,13308624767819691547,14108271747355263416,13522654274433430963,801108556013894843,1954205026310888219,4520465099511282462,13518602179403692845,795935836502433419,16767442032594139103,5680799361103805361,13093019710757596446,7330277859998522181,16188852569943329611,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w7,w559,w3,w17,w78,w213],[w607,w479,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1379) (nx := stop_x_6) (decHints stop_P 66 [12819810919837727897,12748492883554841067,13487642264142028446,16983612659892693774,6088290599550301905,13505657271510687928,10106776353265347342,381989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20))))) ++ ((((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25))) ++ ((stop_d_7_26 ++ stop_d_7_27) ++ (stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30)))) ++ (((stop_d_7_31 ++ stop_d_7_32) ++ (stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35))) ++ ((stop_d_7_36 ++ (stop_d_7_37 ++ stop_d_7_38)) ++ (stop_d_7_39 ++ (stop_d_7_40 ++ stop_d_7_41)))))) ++ (((((stop_d_7_42 ++ stop_d_7_43) ++ (stop_d_7_44 ++ (stop_d_7_45 ++ stop_d_7_46))) ++ ((stop_d_7_47 ++ stop_d_7_48) ++ (stop_d_7_49 ++ (stop_d_7_50 ++ stop_d_7_51)))) ++ (((stop_d_7_52 ++ stop_d_7_53) ++ (stop_d_7_54 ++ (stop_d_7_55 ++ stop_d_7_56))) ++ ((stop_d_7_57 ++ (stop_d_7_58 ++ stop_d_7_59)) ++ (stop_d_7_60 ++ (stop_d_7_61 ++ stop_d_7_62))))) ++ ((((stop_d_7_63 ++ stop_d_7_64) ++ (stop_d_7_65 ++ (stop_d_7_66 ++ stop_d_7_67))) ++ ((stop_d_7_68 ++ (stop_d_7_69 ++ stop_d_7_70)) ++ (stop_d_7_71 ++ (stop_d_7_72 ++ stop_d_7_73)))) ++ (((stop_d_7_74 ++ stop_d_7_75) ++ (stop_d_7_76 ++ (stop_d_7_77 ++ stop_d_7_78))) ++ ((stop_d_7_79 ++ (stop_d_7_80 ++ stop_d_7_81)) ++ (stop_d_7_82 ++ (stop_d_7_83 ++ stop_d_7_84)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25))) (LevelN_append (LevelN_append stop_l_7_26 stop_l_7_27) (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_31 stop_l_7_32) (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35))) (LevelN_append (LevelN_append stop_l_7_36 (LevelN_append stop_l_7_37 stop_l_7_38)) (LevelN_append stop_l_7_39 (LevelN_append stop_l_7_40 stop_l_7_41)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_42 stop_l_7_43) (LevelN_append stop_l_7_44 (LevelN_append stop_l_7_45 stop_l_7_46))) (LevelN_append (LevelN_append stop_l_7_47 stop_l_7_48) (LevelN_append stop_l_7_49 (LevelN_append stop_l_7_50 stop_l_7_51)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_52 stop_l_7_53) (LevelN_append stop_l_7_54 (LevelN_append stop_l_7_55 stop_l_7_56))) (LevelN_append (LevelN_append stop_l_7_57 (LevelN_append stop_l_7_58 stop_l_7_59)) (LevelN_append stop_l_7_60 (LevelN_append stop_l_7_61 stop_l_7_62))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_63 stop_l_7_64) (LevelN_append stop_l_7_65 (LevelN_append stop_l_7_66 stop_l_7_67))) (LevelN_append (LevelN_append stop_l_7_68 (LevelN_append stop_l_7_69 stop_l_7_70)) (LevelN_append stop_l_7_71 (LevelN_append stop_l_7_72 stop_l_7_73)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_74 stop_l_7_75) (LevelN_append stop_l_7_76 (LevelN_append stop_l_7_77 stop_l_7_78))) (LevelN_append (LevelN_append stop_l_7_79 (LevelN_append stop_l_7_80 stop_l_7_81)) (LevelN_append stop_l_7_82 (LevelN_append stop_l_7_83 stop_l_7_84)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 771 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w59,w2,w3,w17,w78,w213],[w567,w7,w3,w17,w78,w213],[w7,w2,w17,w78,w213,w194],[w251,w7,w2,w17,w78,w213],[w7,w2,w3,w369,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 288 [16335522539158812971,6887684293497317808,16839971892903273150,3962410329490274033,8042190582058794863,11212686510815553008,14033149036637830767,11177387478030680767,287715371683360155,16840613337978483168,16839130097264463617,3172502526804159664,2194628521267966659,16417859973029030388,13109050404871552625,1066010525289987262,15506160908613645071,3679215560978346449,3476836304934846935,5219416830071610635,2103445692081970443,17600824787742900457,10055373646468898566,10035190625581982941,12878253824325891115,13094415688002738504,13009660106290803784,1005231481221759820,13312567726206589366,13681607896947101176,14996858124606851257,16828712318200945485,10037912841662041664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w7,w2,w3,w17,w78,w213,w348],[w392,w7,w2,w3,w17,w78,w213],[w267,w7,w2,w3,w17,w78,w213],[w185,w5,w3,w28,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 365 [2200921667545104617,10572684983052880548,10524502386124860174,11004980033891502878,16769306175940389163,11637161249023445633,4893506014401051068,2277055095980471529,13037263334097751696,12878252981969824674,13419102686190424760,2272912604718042700,17124875779547184592,15964007089429911151,10051061482211946196,13094415688003066034,11135995524204457288,10352223757560096713,16808727631932977066,3107088678548921665,3107081868325075243,13390096663391156523,17647860688079763868,11077088787150413569,10912103803847240009,1047976082795301678,12721268069413522322,5031789520208207512,15125537804213587327,16946531440987613373,1052468108536492258,3115978085164575154,3358429377778082366,12838385445675932588,2493632663942536738,16842304486336507535,13380725453730061091,245084409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w203,w5,w3,w28,w17,w78,w213],[w133,w7,w3,w17,w78,w213],[w7,w5,w28,w17,w78,w213,w194],[w7,w5,w3,w242,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 339 [1953166896812465068,13740534269249354924,6065768839947469502,1052635046875544562,16335646624861559643,13243320352253262531,11177374280843133673,4031250097847775278,12876035611352543712,2162993400724449714,13744067630848842651,13817303965290512060,17992673163578424011,13887694681689421837,13381580675941002426,16077458207597458668,11212708530089475968,16946705909565942192,217266538098582286,6335636572824535935,138684574550765711,5890960207958699184,1537384205819597509,16502646918894011103,2174201723728804338,3171627885011923680,17501745641198634284,3164670765591910669,2585838810768813035,16335012344098393643,14677723538138681889,12804326561187741642,16189366007838128561,6135414187400831409,698391760571315538,13380443760252426485,3311264697599908825,1346327806132198189,4105798217730309787,65777851944333824]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w7,w5,w3,w569,w17,w78,w213],[w570,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w28,w369,w17,w78,w213],[w267,w7,w5,w3,w28,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 425 [13703304737303801387,13907602869353207040,11176716135100972063,1539867001849871515,13043837800018549663,2252608046295089641,15686060253832418641,11212605841770092987,11194574950066011581,3102587728096723425,193703073031121694,18158719309370609600,16207053185438444288,11212649353062319280,12885590848764100029,22002329060555737,11212586123281563733,209897892037716410,23326162010455195,5971502306895181136,8953413003946696198,4912093159473677326,6583110308011881647,628543557757861636,14662817804738933407,558693179060878363,12745291076593540784,3099234179628994037,4105787709345537856,12684308842133368907,5971507028650874360,13381335976502820886,1017815775034978345,2427918260196520491,16999717386606918834,5416505625620557899,12830240945983565570,4620939649622223289,13333198196356526562,9655947718331144,13019989239269297599,1709319124770336772,12348956928]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w8,w7,w492,w3,w17,w78,w213],[w7,w492,w3,w17,w78,w213],[w272,w7,w5,w3,w17,w78,w213],[w8,w7,w5,w3,w17,w608,w78,w213],[w8,w7,w5,w3,w244,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 398 [10020048156827074251,1004818513852625125,6026062297101573494,1066043510392508430,12813266221674263011,16937699462174608829,3178746231603797644,1066044609968245979,990143007848194011,13820628828392791342,4085886303432854716,14641203280778960315,13514382796030659580,12885311831368736187,13524556777109720571,16121495559988967916,11509923074939147168,5895417528883654661,16502928443648754981,13644940259255898049,6619118629091618133,16515698388517146638,4491179813988590129,10110259610186728076,13520052214411711456,16202594377166097917,4492786311568396887,13077267004737604427,14064829973952551101,12838613677423875384,6125137227605028530,5767071450088125131,2688664726089678517,12881071381078024194,14222015282727435785,2370383383546629624,16130580881088557797,6004768089148776080,3164812273565969387,5768475267297125155,630765325796297909,17676679470350778032,3183160021279828237,135349782828933275]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w7,w5,w3,w244,w17,w78,w213],[w609,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w17,w78,w213,w247],[w228,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 388 [14487503567530701708,12390048188779024947,7124601475186737131,15802131788356062754,388118010419004379,14466165987829014320,13523179987486182911,15837204948003070604,8943595584701308174,2689259613209714354,13764072830056866389,13536657818795122266,5489093931100386013,5483241256744233917,12334674245567025375,6036333894114681312,18167056228054423036,6103698995219064316,15399546529263867211,13672177696918132059,2223404040685760853,10110259137741738465,12740929478893392865,361196388194587117,4423343234481077253,3310398811095809463,16934292072476958966,12162687676722315952,14186525541023800204,842450274908945167,3310239206085756165,16933582284598345735,13668936001772019376,5404727330696705469,3245917596775919840,3667387000333075152,14970498755159482309,13643513597937794655,6619118629091618133,17127720705481499397,14190193614191410689,12541959491327180296,132128475]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w7,w5,w3,w495,w17,w78,w213],[w8,w59,w7,w5,w3,w17,w78,w213],[w8,w5,w3,w17,w24,w78,w213],[w185,w8,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 412 [2211554734034924428,3905873079663767851,382807075912007095,2288387231795248144,13244445247373035713,1348242384106410221,361698325430186283,1014806219767218256,3255277609375019339,16094473481031324369,1170396823479499744,5425534306484565294,4593420077292761835,12335610837668641171,13384257855036744415,8277401035479693241,16076539149853797156,16518848001896199794,3214210226700620528,3136526174414412588,11181068856924519182,11200929126891892523,16839292376114203918,4236118534421191536,12910481067750960142,9088795174883670450,12407024970561498667,16945671153092721947,3004497553215138603,16328682161570982686,16090846464085536721,11212606463097568370,13744619149394504119,1958136417002372788,16514344402243449567,16339793007776361248,3111832169641732528,2462109558282853177,11184605436829699659,15433259209748880267,16335134378465343587,16081117506046929698,8192296399467098242,16839577600326045339,2734629347892000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w185,w8,w5,w3,w17,w78,w213],[w8,w203,w7,w5,w3,w17,w78,w213],[w8,w203,w5,w3,w17,w78,w213],[w8,w376,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 371 [16105684717159756002,16338693185824760450,2583292240300980656,13295584840641601326,17841891057294254306,1097487653591555341,16761006348790435371,12817978043153297648,16325282540335865385,11177411469688551856,3452942974698893559,12119581318471344,3110829534220439323,11887726872364970080,1225232183619296923,13958571812284314288,16934362415451913399,9003428969625071595,12745969367035804335,3133426907156230377,9430303951798054955,3099007305802953392,1011533109288960014,12684863381647765507,3115944145037492990,12745357739898888206,17855116724095888905,8980379754563570618,14983755992919838384,16082090098552286714,8482419514157167250,63811092411899803,1042521309384788542,16184562712974490779,9155248159881506289,12817342593341545335,12961407018115641353,700791752800207074,3310340213844217499,16999731984604212073,194421933363833643,13230338873484880974,4470297750646162153,12725935725379788443,233]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w8,w7,w5,w17,w78,w213,w194],[w8,w7,w5,w3,w369,w17,w78,w213],[w267,w8,w7,w5,w3,w17,w78,w213],[w59,w7,w183,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 410 [16514133263204945643,14109511901866442443,3310179098804639458,3107011712643097863,13971026735093559989,16514141912467440098,5632911092548457136,2158004251106746059,16535298028032896176,12818024282957537985,11024910812452094190,417419225175758080,10018181181397274885,8953437636055272799,3156164305314119694,17491298017959711455,6577557773585609321,14636141967366016859,14662818473627016987,13240829729736195099,12961463868448264286,11212574517562099129,12682714918237101826,5785723363850865492,14689319983929560613,5830978215885861298,1021237051644621326,628446289132632498,10018171932560460176,1045978612009468043,16166615472417997312,34108997649324929,17346387762922520802,3412090222482219004,13173516808963076278,16098730372904113873,17988185789521852322,12876268229078526509,3310627514796118712,15928698681444342615,15721499650690977307,3457126180268990235,13369816961578375974,16076633629209271185,17560343273618387378,3449101566124706605,3311887203871863222,17848573889361403739,16203741443445984250,18065081171751934877,13680443491534609197,125503616739839473]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w7,w183,w3,w17,w78,w213],[w59,w7,w5,w3,w268,w17,w78,w213],[w7,w5,w3,w268,w17,w78,w213],[w272,w59,w7,w5,w3,w17,w78,w213],[w393,w59,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 454 [16076456474372258587,7906943916148110962,14640623752113535853,10082357849870764827,16121529573040896921,845285516471156146,3417507964140961689,12809045533598464950,16000721791952367088,17963783564601194201,13532769284194393133,13821419773832847583,12361409263250845171,13201153378741326578,8948071946484940221,3119634768245010659,4265534206693028387,14041996834763248370,3691558866856948665,3103810355992929195,18073850991692434251,4306249637190138854,3312240578689843679,4090081058689834956,13063639276861674323,4491179813988590142,13899793313207350668,2937064853010234207,2185337137427877004,5777644637950726447,13642858331967804085,1566499310870386109,18280464792186847461,2873537551764952093,4594479877885669042,4013378930727598483,15194924929897099181,4299684261580169008,5992260047075648223,13248424016633342645,2536565504901771274,4268042677840197426,12767478597490553063,5561376780792749946,3311784959089371831,12329586041139411309,17486132456535536281,15760269736353180434,4587896416498476794,3310781104984386226,18064256822233770858,3311529699060706349,16087168733261520813,16912215351370379841,2158141073080055394,18217868696763607844,17090583064396637213,5566707185106267051,171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w393,w7,w5,w3,w17,w78,w213],[w59,w7,w5,w3,w17,w78,w213,w250],[w7,w5,w3,w17,w78,w213,w250],[w208,w59,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 395 [15195069353689104145,16091676693373918751,356099649902547170,1355914634409611343,2440744341625101265,7253969343439913153,16072254270230277035,17375414080308637985,17643619758587458589,16203858331709599245,16203858736952589855,12961830241473713375,13754239190407450106,8803968175299329562,12260190509043937871,13093865086726701116,13534125765095503557,13903027606023434250,18162776445343363663,16347973926543331176,6786349468762385906,3119725902728454879,16079243436923759435,17460259273683827008,17352854407570459940,9515527365195279149,18006200061930193119,3617180147503836717,17888543409459183839,16009727915346326541,16081226367890285279,18315564307958640882,5585604793442717003,1128903410448051579,13904458288392572588,13763534532101863055,337852701762313987,6588384587590971435,1012097138962334186,4552571740971057404,16094546663670985440,17306871040759412800,337817262677315373,3245917047288541227,12329372198718213072,17418438395972416223,12331755840252641069,13239134674664742827,2440858265927230714,17076152897777143,12347563597351332668,12623020152119296014,15501917227575271405,17636024869876055774,12343710660309626706,18298933760634981646,16912794372224577325,735747976688]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w208,w7,w5,w3,w17,w78,w213],[w263,w59,w7,w5,w3,w17,w78,w213],[w263,w7,w5,w3,w17,w78,w213],[w59,w203,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 437 [16121480373507055360,1058624071706279939,13620945616240313605,17125515976929772240,13339642226328600810,11940989426377015002,6581181779348021278,17843153983946182879,12876554581668749348,1954630346545029012,3748084736835818047,5416470535806976991,12491311873971762356,12356605698052382319,16078970672076580523,3396823261041130402,4936775129057996280,13231313659807702220,17455753087705624058,16117164010293575653,17762265061480424963,4561386720724528931,17455710233130116082,16113947591906912781,4466730664959277827,16098695209921077216,5569464821906126240,1491058069532418271,18136312089446363435,1291160695343219005,12820599223847304693,15067866961259088658,13898598544776696530,3311415610711471168,1485146383502800007,874809105239752478,13890984465330795071,1314994586813998073,14465393240713609006,14240627885477596668,16235826238038339868,6489117268688895169,11591999453860404758,13192133247010287125,18069205088549735092,12101660050642946605,12876551921884606380,16069897914505171433,4465648339604542979,11072083990413253521,15077475138799901682,17358207856358920946,9581331047600877885,12877963667802320795,2245936839475246770,12745950067387200177,3134854924726809273,5700179938900606734,17994834908718098872,4463669621668311825,2584955706413790002,10687208791876]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w59,w203,w5,w3,w17,w78,w213],[w339,w59,w7,w5,w3,w17,w78,w213],[w376,w59,w5,w3,w17,w78,w213],[w59,w7,w3,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 456 [17633602307941875190,3313100574687280941,3310462007353442266,1020929464045793420,4480508352114741147,13775933960133862111,13268694579546414944,17773445727638404600,4463383250724692541,5432665774959322818,7516452233884614134,12745951895020953499,4746532283503060982,17994835360437200567,3390640664481566340,2263761864309470902,9579472633028540001,16074259624388325663,1293716026692596275,1007036325601555423,13281059650970557231,9456985715660253625,7129444069171583414,12775387251550194352,1966248890329194266,12331755838484591583,13238598147120358580,12406170070088661433,16076666693018886879,3110645939344951937,4463313925826485915,13439268015002349952,1431911151978017250,17415900448878027448,3430349890903561757,3737903294512881461,4465799937473289020,12878519037834687699,4890780613330812402,13106236545230824112,11736129581729624759,3474667124658192831,3311868227284076528,4423062240497496174,13957142111470951340,11193448357252149690,2160251468527676462,9159929349296560983,4465458824172759480,11212600905891951412,1052480146641629670,3386935677448024297,140099487352863926,15117790083397197595,4917351969975176448,12734819847648920543,4465112182299687857,1949244325624012676,1016649193555399097,944614894700060637,1991785043475029787,7132369060651277099,7129675081149386137,15293657278055255517,16072771192026448863,17920053931168288851,1121486325897498569,17946160979063946740,17950103827768882493,1949457262093096253,16838144324910558478,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w45,w59,w7,w5,w3,w17,w78,w213],[w59,w7,w5,w3,w17,w78,w213,w194],[w59,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 392 [16945685708637386037,2965917364005256882,2860484276002271721,12379070786842074747,1032428000124668921,8875517873695407794,1030085410828517547,12834857630186321843,12746509180415228308,2159393223791552439,12837430798467156953,12731890409800412668,3842674301945560243,14034293130257313621,278957133249057746,3914717944337391386,9601097665499976533,16083325285179830499,10754017443081744691,3680270181456851755,12948103170270360123,4123392061715902675,1365455978381652409,3396579396622153507,17844089531661365025,14212782266955823010,3800567353775576031,8878769901652980555,12745681925125625779,16110773015126801587,14669617863482208706,3202841351799497675,16113367030625982303,17356642014684187362,17659703875266916413,4464533087558038845,5734475628911255318,8300382336106951613,16073978152702392159,16083537202977305123,17520196567271602739,2034296888536282685,8500328332582435151,5734476206535209191,10733131535681338873,6214391011927341838,6879146139176859487,13963238980829704423,17970452249969049073,3730737491244721725,6879071916198715164,6877905031469920487,922359]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w251,w59,w7,w5,w17,w78,w213],[w381,w59,w7,w5,w3,w17,w78,w213],[w59,w7,w5,w3,w369,w17,w78,w213],[w59,w7,w5,w3,w369,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 489 [17379368014802255538,1364923981640167954,1365190123372816418,6850803168627018786,13236887540322536999,12781075766795054576,14933722286248754364,2221083020611089394,2090759907327280271,1585107733920552440,1084843108134256991,5545056213551296755,17514309001404473164,6856787873347126077,17579817586442762273,17939031322622254924,18392460213794987797,16137509019395958045,17439976195738173027,16090503846292100925,2827684169397826129,3110636913321915708,3718059279726523283,18073925705200777055,18085525789905466342,6826538615136435979,16074423228966321845,1022631592365788386,7151142484169601851,15254730870011666995,17451697300081819120,5151926519090765586,13020136214479369250,9545187629575060,12685147815374035634,770430526156385042,10407700067481088735,12348076273857379001,13239090749929607903,3737832925702536695,3356716501768415597,1530653288974338891,3434881419915768473,4463766156310457137,13454421125943779174,16103480608390113015,13452503564617561584,7052514853494509796,12323570388509076976,3146797077401223903,8875375553100084191,3314054351097146283,2158430849421979886,10403841831568301830,16081029033188672756,12878809991737423987,5733615019620124599,16110588924665404916,11201542607592337505,1005665775151768031,17969096395773791567,17952823592225801757,8349580276928874013,12386937419626659324,5696478298653122427,4969550526296224891,17356780035747308511,5448083822421195444,1006471988372142862,1119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w392,w59,w7,w5,w3,w17,w78,w213],[w267,w59,w7,w5,w3,w78,w213],[w7,w3,w17,w24,w78,w213,w395],[w610,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 350 [1347332937999911600,3313154963726315947,12331755311633456991,17850775681767628619,14042112283032386534,8929876834494062229,7007022312235643166,8911249597727701485,16374516721864187771,11028630387425587862,13020033926595211899,1030105279659449847,4467416758252960589,4465668998084381448,16090037224882457368,16837602181755745520,16695491628542123808,10669013082122149697,12852415863096539465,13365411709022258151,16695100233544733415,18254179752903605025,4716358607944259133,8915189887132791775,13379346885881109262,13457242502756777617,13957423536399301313,12726241165224874682,2899741688310143873,12948891832103961567,13475331461781068577,10385021437116128415,1049340814896787742,13677961730598168859,3102587419530809569,10562524190650280939,3336018464354401310,15542717078354885611,1031340102361003954,6815602864769589937,11037895628283831477,2861244245124779664,556115271920772475,3707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w7,w5,w17,w24,w78,w213,w194],[w251,w7,w5,w17,w24,w78,w213],[w392,w7,w5,w3,w24,w78,w213],[w7,w5,w3,w17,w496,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 346 [4044936358494586339,9490464556383875787,13274428013478361915,8584361381271056611,2531700555866972738,3184937921173861155,3469887032035365420,2681087847209099011,215649291988844147,4049725067908670187,3978687344179089187,9424642230345413684,16737696124312123512,4412698781361876512,17375517531854480066,1348896189969508413,16057386887511144268,5417784317896909902,2196587003883848671,16056495856333585405,15284789751375933406,8904430866039493710,8871610910652217723,16079684517621117470,13065188239639005571,13236893761702663396,14352400140502286295,215657378709457707,16076056031021179625,10932410716404883331,4509655595982859899,1194543607985544779,16247617359729045995,12123110898004783408,9502345507328903953,3255284201204004030,1030125561302429051,17587217269595771]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w7,w5,w3,w17,w496,w78],[w576,w7,w5,w3,w17,w78,w213],[w576,w7,w5,w3,w17,w78],[w7,w360,w3,w17,w78,w213],[w7,w5,w3,w611,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 308 [12962682154224942635,4465760916942525922,5417403293325388057,1410716447899857182,16734797755015372411,16697009716906905163,16937971033784574640,15544092632948953168,8875799951705619419,3107003798192540605,13365411689189796254,12818568252714029799,16179249774686044647,2196558472617147888,2162265611898354432,13250355020730932811,12818566352489066980,2196382551524480951,3443459078219937714,2486796128263900955,17416708245446934091,5470482247244798269,11059483317005679390,2860382227471732368,9889326959320011743,1006475033594926047,16511619635914636093,8871611788896941346,11514011640816328734,13238663479920557070,7947461981633411991,13042958312951590523,15841332243972013748,13653556368071907259,16103547679514092821,1043436224295254449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w7,w5,w3,w17,w78,w213,w578],[w7,w5,w3,w17,w568,w78,w213],[w185,w203,w7,w5,w3,w17,w78,w213],[w339,w185,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 403 [17090680228154043801,2158034188957130363,5405138873925939269,65634777934838062,11514011617916338921,13033552569722594489,16103547679445550350,16478774712829524657,3277421092452939701,12886975393987801808,16129910487617474788,1014405795186343794,2166767650401939755,14492103264236704735,11514011671775353247,16794179396315887545,15653933213948175537,1707460723731013297,15094866912091196222,13536650288971625170,12775320689808224484,1253320433644467812,5277640105228825270,3115365303739663899,6998202003846765355,13155777647255043568,16806856989222222001,10655347454962442851,8897876581165000639,13131981256971464235,1052552702091916978,3893992955543788390,12725875554498514587,1193999276085036212,4735730397293726539,17586076372355461785,13238816778242744209,17417987858157925042,17076279389673789,13094700936954850108,16075914490018730473,13339575178526899091,2159791642019214050,12749947526385965988,16080733535043434783,10516162086164100003,701170973718159259]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w185,w7,w3,w17,w78,w213,w395],[w185,w7,w5,w3,w17,w78,w213,w194],[w185,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 372 [11290780494097371033,13517837925520252750,13483373826126290079,1088610673816706704,7053122017835462891,12804211688362151707,9851819561736412818,4465217735516617487,10063924446671796362,17575732512370569650,1984713701972359741,1984870336895486859,17882865174322158475,3368326159675844925,13996381613595120213,1153486731920351458,17520327785533715019,2171835572244695613,2535775265371513635,7655550985725442078,3810761280386054536,12817088624447336674,11808212697894220331,8884492059265410238,13961766546976749491,10655266152327050737,15146499160725265447,15115420388582759539,2018211187239592691,18031834312096203286,13898989991082832696,11808210228374369137,14421021349230820850,14319226128209921921,14275435156268006897,14177529398314605697,2027120297775157489,17357367907899358710,16101710904222165821,4552989633667189937,60879396723]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w251,w185,w7,w5,w17,w78,w213],[w185,w381,w7,w5,w3,w17,w78,w213],[w185,w7,w5,w3,w369,w78,w213],[w7,w5,w3,w612,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 365 [2432137187921112754,2923926333282194162,14033818773200030494,144698192257231906,3527130010140772370,2759085835862271170,9918016264008230958,16086346260504388110,14542368715566883763,2644672645451526372,11042254732250141259,4405342139782515490,144416717280436930,3714092250174763792,15238814122639106969,2171634591489800378,16098258599823946531,2159210090071624355,13021244521510609420,17632682837046922740,5300988207562479677,3310571099274879209,4748960819368444488,16094525798251424030,10585633389155358387,8880520253518634766,2196430280165209055,17445605741135079346,8880005485784480573,12952879724732762926,13742420596139143399,2441712627784791218,5900472174155344683,6608465166902623310,13382930911789233119,12390825528666548669,6125429423457546725,13381706003232100575,3255356730350754777,2205449904859757979,1052445631079029723]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w7,w5,w3,w17,w78,w213,w582],[w7,w584,w5,w3,w17,w78,w213],[w166,w203,w5,w3,w17,w78,w213],[w166,w7,w3,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 393 [5416429448016821803,13457846724966682155,16154020066691758785,12817450215828819908,16193604994205417961,6565856078595428018,8439168324058607771,16839130098019730608,12887538352380296145,10368047963971040226,2170088368960044048,2212357381469371644,1491055544373260565,3249835149764789489,3151883790250253101,16076632680352951310,17994609201807806144,17009519516123356189,1268867264672281443,16077458273442455315,12758913107659175617,14114047221131057593,16336894707995239089,12881384669155568388,13970073801547595249,14114197614739977033,7256507686911342149,12402343516338373599,16117272746370207387,13459782500824660672,11212870130645187265,2160259714864884782,4548243330915310492,12411350767761574331,16077458366263065407,14114119345722997441,15267198605006724973,10442082552878177088,14635303234286889998,140099474273803035,13842687341815144364,13460047288227404554,10498377547601994171,13457242502632905486,1993999162919481777,9014847097302395918,4269942085187746713,16104077586620211003,12833881394685129683,9049017743797449137,1963835389309063609,256929743744270]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w166,w7,w5,w17,w78,w213,w194],[w251,w166,w7,w5,w17,w78,w213],[w166,w7,w5,w3,w369,w17,w78,w213],[w166,w7,w5,w3,w78,w213,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 370 [17527078339817026019,1386320074141586293,4463404796820189235,6787969051337483259,14114171547101131548,17429973887591616058,4481613461408652605,15266952169499611383,16365033021757013492,2535795847968276081,2526306853088071659,2486596944910233843,3522393478315589160,17514441229487258571,15504823448436289328,17514274106087850291,1094642108223929136,5491916300492934691,9378800045370654196,9443850568538840952,3030351066206216415,2603538941150819524,3013998373364028383,5436705994695374668,12333972560199936331,1273158610327822251,12326888419411053483,11045431143993916912,12483409393874578347,16088119537325288235,3355668503558638787,12331888438478966395,13750820845641218751,12962681236309392055,1090971782358975674,17631889689607123532,1099510049440484288,17358241022441585452,5457586444779342784,16802503151318067502,18141197634553111729,12818568889406475581,13750867010721929143,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w392,w166,w7,w5,w3,w17,w78,w213],[w392,w166,w7,w5,w3,w78,w213],[w339,w203,w7,w5,w3,w17,w78,w213],[w339,w203,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 368 [770121011200963248,15758344387793433265,13452871257658572286,16480846797098575796,2196432441621749393,10667969725500099249,17112406716612057581,5425591353032326646,13022925334328015769,10177561023258016436,2159393234724289355,12356554863854439372,17125787500696297387,16135742075656909227,9055501582495309523,8898457191786970539,17125988845022166603,13454424442134256313,17098688753456101306,5681779241920681105,15310966930022053101,5680236308761165310,16090652700095609325,1125371571332242369,5167833108050326678,13014626632841027453,295830509084726487,3107091493234428608,12304150651794559246,16109922409209987089,12890391879445713123,13406700551184030489,16080949849631727842,3142153110468868115,1155649465596117070,11173454562790204383,11190950288967863851,1850996906397506304,12820127462787750670,2162820365165116073,6790848800172925083,11172968309626352097,309723407647201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w203,w7,w211,w3,w17,w78,w213],[w7,w211,w3,w17,w78,w213],[w203,w7,w5,w3,w252,w17,w78,w213],[w203,w7,w5,w252,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 413 [16284139877913845521,801104051192086001,4463315218077377503,18136525273029534110,12804492067302631181,12649203493531939505,7041417460515205563,17373499648576315163,12736658861648358973,11885247565910819777,4473887383383514029,1005445926568225183,16073699988875189095,17586308183631011043,16231248274707408653,13820335271959215601,17784445486678131131,10537853666371299373,15482165797859330843,16936665818498538422,13514101316485057467,1007595598315671310,12732235673437450599,15452096320025524408,16073133703553152726,17344474729829757427,8133425469789916989,4465514450022487766,7425868138218852719,10092969452342677521,16933819304062869900,16073786041377742609,1286862987545410035,3692389719740915191,4189437454396338219,558446555787497488,16069318520399904815,6918357928345762803,1157428364114589440,13380201145618603539,1373645833835827209,2166257216841233073,13970586323759603216,16077321461812017656,18392122405934726643,1612816273770546399,4017458765039472414,4465810726447887283,3546364032173958066,52345282768162289,8965396268289679228,17573531716195695095,17800303664496128077,13970697044618143261,16241776718568103420,20958957041]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w7,w5,w3,w252,w17,w78,w213],[w7,w5,w252,w17,w78,w213],[w254,w203,w7,w5,w17,w78,w213],[w203,w7,w5,w3,w17,w229,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 420 [16567427270937105379,14199850857136012976,14196178957846458200,5617602130147146847,2162163566426098768,2184297557796003409,1031376932820758491,5428531756906057297,15371583489067340981,6824619550818783954,5046446480939819,5828567435326906385,13204153744491798325,14221135672265227709,13400684577357319672,13400971885691263884,10398237046080609793,7358316322005843381,7052444558626305301,5927905775173047,4375793507903856657,4340347371486184180,4324286624975537098,3391546917417852732,12762270316359462672,2169816592665165296,16118468767626841586,1351409930967260164,3102404317229077457,17610414014420213578,1086548330383432765,12014031633532641043,14060135915935626015,15933168974933200380,17429327141768655647,10055158707720937549,16086286070828865809,5617700351502262801,1264257054266057200,16117521733284625275,4464833377712696851,195664551227940716,1225346274341074475,1994086435925856107,6850374828590570412,14772862566926251622,16226836630433822991,2159975662685768801,13120134562818430637,3105718269423311289,4832998351528235]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w203,w7,w5,w3,w229,w78,w213],[w7,w5,w3,w229,w78,w213],[w210,w203,w7,w5,w3,w17,w78,w213],[w210,w203,w7,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 376 [10439778350995332881,2170440211945615841,360011851332865522,12817716358711154609,908915633810184119,10583202891988682335,17610307430377643840,17420188657805716541,908915619680842061,16112767220733494879,11321482981732370897,18214831642628190689,5616301848640920677,2160815096049037713,16077312652547311293,13545718417546155028,1290197613097580975,2182872052749171727,2182872060692888443,5619107908482637435,13238864032004174529,453480438941162999,13957142080488432304,12509763231197168586,1590530094305442518,12759229766548677087,17370471084043681270,16069108589995728701,15195690835357080324,2283570936909860340,17383316849356698689,15547515960895356406,864962369029463838,17372276888901693638,16069121505516021248,16126371091967840292,2168178715883106224,2235156635329027862,16088056671433449291,17726432869578729411,17998348998326768205,1013913406812908301,3390665501181141983,16213044398762434067,18018653739822285041,2283571172595591949,6863502376409762830,5315598050803023099,3390117699959856849,14537707128786841795,71144866326563264,8236504399314132124,33848184305]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w210,w7,w5,w3,w17,w78,w213],[w210,w7,w5,w3,w78,w213],[w203,w5,w3,w17,w78,w213,w445],[w203,w5,w3,w17,w78,w445]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 357 [4980407567798460587,12392898724374183083,18064186506522351339,16117025907121453837,13126616165018427056,5759520543016794804,13752497844588041904,13804622949960723962,16135582403905896154,1111037739709174243,3413815804966928624,16487765430803692211,7751343630585232048,7648483670854668367,14992390466840473615,16123535316291220692,16117008835184491812,11599794556637413296,13740728345668149163,16117242108130222586,18068073228173974995,16135813638386744077,17523230105289290036,17298101103622414080,1007134650829692897,15942178789788622827,17077929957636518641,15713039179818173151,3670450270113885470,17316236058588934959,3388097823435067040,1081138852916104979,17668992718244782320,12745082427801919232,11169487962920444414,16080966559784874395,11176716135103858484,1157442756867111579,12690751353193148688,16073373685445037593,6565855743448258868,3809811161810002331,12892028999306568378,13956160403536548578,4328246072723774970,8164445671925810399,17994614055626690033,13489652159903120925,13959685240495784898,3358328653413462458,4332070331989376555,17431670767982881691,16338273156283973149,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w203,w7,w3,w17,w78,w213,w395],[w203,w7,w5,w3,w17,w19,w78,w213],[w45,w203,w7,w5,w3,w17,w78,w213],[w203,w7,w5,w3,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 449 [13596896140423008273,2168805236172983836,11509811972711510047,4464158496517008924,14114029863835000578,3098509597968818616,16379012406814190336,12805107989945909729,4472602264784450993,16768813523569136864,16960808048136075200,1883876173567190763,16070615106160209936,4014877764815929140,3099688137587163952,8970044772029498032,1463089452734935212,13836005860310499559,11169040836172150275,16145696834905243803,5616078139389398512,12694255372405330484,13836259680210399922,5741255767607010042,85814756702269450,13827141072242736304,211921033945200584,17358193567002782699,3204235426943201613,229744843199471374,3388891778286566896,7124831012081090560,16275727784501801184,16164630687803105143,12758965883630301200,12778142959328238780,5616299986764504766,15064026267277123522,16157846561341969363,1157426216953574339,4324514132136755891,4532249001212928,16069318520399905025,16954470307186244,3319204671373982780,523788716518965471,12725775828147831136,441387737]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w203,w7,w5,w3,w17,w78,w194],[w203,w7,w5,w17,w78,w213,w194],[w203,w7,w5,w17,w78,w194],[w251,w203,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 452 [4463274917612949728,1238748356774244639,17443812579854004028,2656844838968922445,15265092634141998359,217083513693069107,17524566710114517887,3459521162619593533,4268339530567466027,4273480340122644284,17564883174548504627,8341725370663055362,16683600174338211887,3674970487597096753,3404156371477401617,1503951716221759969,15083485326634589724,3403895774352949523,4230091687300378138,3689537789188322227,16074212881700478774,1577349571030226996,16354723891395026993,17429758360843763943,63888283103519565,17832144423274958330,16077081969587288077,1014999815298293316,17802189531605163799,3391623995760609293,14419951940961975792,17573013851100668657,3552761638119419667,17376258573952750815,1087479532242436685,382236624199093749,4265818303457481951,4463985588988796723,16072844832384348938,13704237287059960660,5832416479441314547,6115671913029418543,8650842556178845941,8598743000393053455,3393322541446103263,211672429621468944,13235963935326255,2174974939456603568,16235263285666820353,16271872630948936881,1242173488574385649,1014387236004768812,17520092485044270154,6614868926979658557,2168822828257711195,11939800035474455146,16126332615704693851,2168073162698635361,1310282975]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w381,w203,w7,w5,w3,w17,w78],[w203,w7,w5,w3,w369,w17,w78],[w203,w7,w5,w3,w17,w78,w213,w348],[w392,w203,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 403 [16279125833424825105,2175018585273053872,796592180445896494,2212078767199089631,3734560380856177166,3905710715249376318,11797808402250087518,14105340019790374715,2197723492957043715,13394139659550973713,5408280755196703922,14736023464114525361,10583350223265431360,16080962367901077829,14717187869583995939,14415452306345149644,891928099904126732,13891859379480431723,6115627786084154569,14723478802508226075,16073853498164889983,11272088616047614305,1264257059921952991,1029935769206133145,1264257054514929505,742061355378506619,17370402300886402144,193702553642365245,774929909824487467,16145919570321736112,78168344420637537,5695604031301989089,960637882867773466,12394381587451489038,12745377829290578400,1256290959399850249,16478974227165221273,6596392183285132048,7225463356830481169,16861494665798468575,1153204079365367216,7031612090930749200,1156886024541036379,4311748622]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w392,w203,w7,w5,w3,w17,w78],[w7,w5,w17,w78,w213,w445,w194],[w251,w7,w5,w17,w78,w213,w445],[w443,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 364 [3125514998603140598,3472286350872095488,1216071956474891792,2160191909675655019,351065352636924380,7255663261260838430,14778951264126510303,12520534652054299103,3737857895763557613,16135339729831259496,271285620821512403,2158836567914038208,4370213460164369302,14772866433117062080,3933364265707790815,207447621784121790,726170368526641726,8349850503096754379,454284179884897551,14042265754323537392,1432269055223717633,17789266923002528720,16934947534468597789,4179598899808341984,3978704936179282851,11736662736572068081,12687168030252705582,1106490282583207436,7268529423475128179,7268530720281517828,4396287554611240982,16946530736881402560,18229478736937705413,12953842730318237227,11181764068167498713,16937563616293272987,3326967489250000427,13382930948799775717,5902444384791751101,701912734261962139,1003690367774]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w7,w5,w3,w369,w17,w78,w213,w445],[w267,w7,w5,w3,w17,w78,w213,w445],[w7,w5,w3,w379,w17,w78,w213],[w7,w5,w3,w379,w78,w213],[w592,w7,w5,w3,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 363 [16213206341433602468,11649715755302981632,13333203603860531803,16145686223942324248,11212575134900138001,16214576827809595617,12703252359898139312,9358200249275363604,13912096098029873951,11169274526116682442,17297791504107625169,63332837279172173,652468960635804576,16145693070926416057,5616104119645618097,8867042630726339478,16335885032136161200,3809943365146031280,14106329580256289469,7268711177464692682,13482647326199630539,1953344718584392876,775439049222495131,5830820460802874142,2205356701232675900,7268529856348986172,11181764688483330820,7562071864940272429,12747920270687116107,7268643711661587962,359772361966860729,16076632669533781052,11212585723888323684,1954011120586256863,43694723537551420,2205362373324334303,11212720958752650207,1144671249930185136,11037895628283850384,5615997196927962768,8865256359760621622,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w339,w7,w511,w3,w17,w78,w213],[w7,w511,w3,w17,w78,w213],[w7,w5,w3,w613,w17,w78,w213],[w339,w7,w5,w3,w17,w594,w78,w213],[w339,w7,w5,w3,w510,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 360 [1011261392795206656,12745392614376782596,12978814138342093233,13424669407014951745,7790158750292897,2165497908231843883,12805950632462326619,17564042737588355019,7885164249567957821,13478075989094302907,13487452657710500843,4376138753660074797,843236152922801088,526357540190440944,7906956786473061872,8421450065737202541,6044795021826963636,4517363225137964348,14266363841752259358,2201200682470215263,4385290337448120027,16522392795316814565,15360983747887094737,18284250734846667611,10018618973489950493,4631025010093916299,11817580699592380895,12397851222966710500,16104321024431729691,12978815969229931892,17386627650494847417,4674756971879725085,3315951167376516063,409927750565889204,16158920147542415936,16188852560717789888,13464313393974824439,1347332941429993801,1040473083]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w7,w5,w3,w510,w17,w78,w213],[w339,w376,w5,w3,w17,w78,w213],[w339,w7,w5,w3,w17,w78,w194],[w339,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 349 [4323521932765819978,12343147237210800555,12329235070061179615,22023169239636907,4340344399590804980,13456697118078926794,8439171458854887339,2164671342525659739,271639517793792970,17356939192344756284,15758623511598368589,13455588773323789755,17428837422676847364,16189221916684694967,16080949873853094721,12819979526887835444,13457242512000327650,2162819836364306865,8421467618391629467,16839488539079908122,17343608661798924304,16951002259693561421,16934608685359825408,13852578492600812208,12118842448555523,4324515435052707883,13898174755943379434,3315708988132957699,825529830993305079,17748116587849769342,17356903810554704352,4396287481542117197,11761971783623684576,3977421600071081779,26526754151461175,12253866270096490801,9358298872714420385,2165234022349125501,1504302407886523889,28167]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w339,w7,w5,w17,w78,w194],[w339,w251,w7,w5,w17,w78,w213],[w339,w381,w7,w5,w3,w17,w78],[w339,w7,w5,w3,w369,w17,w78,w213],[w339,w7,w5,w3,w369,w17,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 437 [18018391240968758239,17295878654804350541,6290949220131863581,12714735315104940060,4265945346760967125,3977703075064569651,17820166485781115703,16103460623311707642,18075230042808286337,17658341794942876701,16091639103324936221,15572874838995370372,16946498600276195072,104953929687302369,5616235167146035998,16158074062470631575,16072965173540679855,1233523698311318579,13036416024578158848,16725794732185296549,76807726095736411,16071955092140327198,2309978138952467060,12766298930451567072,128385518358495490,16158405293906313232,16187317079460830769,10018557668688519031,16178704409629921284,12721397548070929584,1014509157649891591,12414258070783262992,1157426210898944417,16073364667573993729,1850998380372757620,6627910636625025965,2166249017264050192,335711923816936608,12972201871481369630,16088165945734089476,4806488417729031409,13813826437754254001,17382834633451521461,2085694013031042845,17878716277392577018,17294114068528216667,12127617418421831757,14105340261383027713,18424780358109175299,17705251650651490589,16513053]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w339,w392,w7,w5,w3,w17,w78],[w339,w267,w7,w5,w3,w17,w78,w213],[w7,w406,w3,w17,w78,w213],[w7,w5,w3,w547,w17,w78,w213],[w7,w5,w547,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 358 [12108579222530816,321127261779091935,193702535501990798,16928373757880426430,10520090825518423552,6579376288612216301,16551170494062002666,10055140563638677761,12991560033666898176,1243752920663132343,4972820971183899,1250783647365316625,1462068448246995867,1215991322769359120,16213264046564930783,16080994625199268528,13460061620787130435,17994620197091856059,12797993386282688541,11184886534934024139,14433459672558133022,134860165408415499,11212589253303933370,13744109412291314143,15489476012646772962,6901199482245399269,14614045410691775502,1362828967638780616,17358516686762480096,11229437277998110166,670456785901262235,13672255135219930293,6618517745994247579,13668963309233498961,3102587659377246233,17925838284750849790,11212586123281570125,16073874916897649119,16077458503041503892,16840624830022270961,11212573296367181297,59824]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w548,w7,w5,w3,w17,w78,w213],[w376,w7,w3,w17,w78,w213,w395],[w376,w7,w5,w17,w78,w213,w194],[w251,w376,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 386 [2016676172052253483,6047116026393074619,15841897333621962323,3255258303121512891,12760028929558953371,13457667310483443682,1993998540686040561,1362813888644225819,12758748299403779867,1852054628000806458,7587989029910040051,1268778145108191665,11168977626464328374,12817526090894414094,1483055476199267516,13479557294327865118,17416510779253726367,12401536424907379773,12682893019018538011,2168365431370382850,135422566200357856,76580629701189918,12817746251599649969,6435064292211301564,4400346770006152145,6115660824700656175,3666315141636378168,13035453220836728881,3683407473400852755,5616289895501214464,1087388494175723913,2120934914105815829,8012167830118810847,8074231778673467405,12762270061397367552,1016895088063172080,3175386379469131282,4183302904340463916,3905539927738364851,16074208185584677647,8412969820813175412,8291070005992213518,12973404358184439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w376,w7,w5,w3,w17,w78,w213,w348],[w392,w376,w7,w5,w3,w17,w78,w213],[w516,w7,w3,w17,w78,w213,w395],[w517,w7,w3,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 411 [4953375238723841,13135675290395156497,63467638265449239,13904376078833374431,196351744468258833,1272929963057786923,10727311392131558416,6583068541398679832,698228426943631377,14217284581430701467,13842664662128308448,1011860457844186634,2199128306576593051,12745534395696355729,1565196015224179476,46326951523628977,12748001764245857350,2259506359418555045,12686282938142537150,10499372731807247884,17417350208088553755,13482575526573907713,1945853835536829599,16265387629715784368,12734840591353306033,13483227192990826731,845467132556603872,16193567041939110832,13474975696905026482,12745217435627479227,12806773559029072107,13527609650156514449,12690982130044312429,18162947000549224891,14646795721504829456,844098219246535098,12734820454212770638,16077300578366725643,13478723588450028692,16081804177291269135,13732846357990587796,12685436991182712843,247036781463995]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w7,w3,w17,w78,w395,w194],[w7,w17,w78,w213,w395,w194],[w7,w17,w78,w395,w194],[w251,w7,w17,w78,w213,w395],[w381,w7,w3,w17,w78,w395],[w7,w3,w369,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 350 [4890851793299312331,2097845351237940156,12686300405181046795,13600515389590798828,13596591488630508300,132539577391713036,17004689501691117597,4890886981699750908,2107112483874946557,16073875811931856475,10511220239766521748,17374341544514020791,6563117238799305293,4524778432187345920,18321733912902700720,16081577982520408125,10727408414817105553,17294285325141405706,2158831392130017869,16089758311983144809,6557341569583678884,7574480284697091931,71718857681342128,14694062285921134064,17988466838018671583,1153215199252790589,15119150056024896224,130918853815350705,3178712316997803278,2737257059476115147,5677631879815168257,809427741101282271,13742994511633259805,50051765327805628,1274766213541535022,6043572580736541919,13310588486516865426,1160997704739855893,1504370505597176592,1242432617262739713,1225525564247318032,10593275062941163451,651211119320980363,16036147510809]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w267,w7,w3,w17,w78,w213,w395],[w7,w3,w427,w17,w78,w213,w395],[w428,w7,w3,w17,w78,w213,w395],[w451,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 356 [14670657064088482025,2255912797611819161,11285945457051238896,6043709619869620505,10677473832933727891,16215859105801429022,16158372205911686657,6070281315617249460,16107998297339927323,13174959316273828947,978652260348931595,842341415939793099,12961423834017217310,142064405275741115,11509946907983532063,10068692655740289292,13478870028939474649,13527406708908595470,16797088060913269504,14631791242176515568,13371221997518976233,11032126525287287291,7906947197485159136,5616194394251115373,17429136295643441641,9119802146229865037,13474975696916532880,12747873855720186043,14970503068351500516,16937558721845127983,3277421491084061515,10462389784746339707,4488718721604991289,16803774653137108603,3349437563221723938,12834831358090973337,17849089912975930631,16694979588724047917,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w589,w7,w3,w17,w78,w213],[w7,w5,w17,w19,w78,w213,w194],[w7,w5,w3,w17,w614,w78,w213],[w462,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 337 [1066223688073423769,15671168868584180732,2182872304036255666,11442292060273450619,13238301078215894239,3525390296190712583,216703585014207266,14602041486338024734,16958001687600870626,16340469980524719118,3193830474549177858,16069376825232640559,3192593235179363236,1074986111773884478,16221485394025157529,135422978150109872,115400969011867281,16697512864247488457,6823268218427215506,13069078792065113877,5428260410589118951,8907640585914673934,13236879417836403645,12686894897240464343,11880217297686495719,18199204486689311132,5470471673787181824,8897788278242798350,12885590711323049405,6125151926677191639,163500685767337136,10932410228943284510,12962681241779908219,839040644515824103,5431391692520731984,33513630759822]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w615,w7,w5,w3,w17,w78,w213],[w7,w106,w3,w17,w78,w213],[w616,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w17,w78,w213,w341]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 378 [2502633304587247845,16943867033390611708,3157844831582760626,3540357153177129517,3736821336012378686,9059210888414896896,5931946460630683355,17807886050762302754,15789065177693057069,10529076365115964338,307616669308402473,14750075806571809584,3250804129474407615,15342844398903435963,13478934873237679286,12690505554608659858,14210311833392585995,14970499430849688927,13642464706468712031,6619118629091618133,2223425967451530005,15820057576781971937,13050276331236985934,1157756871977741821,2170828492708744302,17364277018819935671,193702123151559501,15820163498455159298,842450542398598584,5908811475463502862,5616082215865550080,16933617468970434587,3171342670132633264,1058428438934724654,13619677115012407371,3844934608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w617,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w598,w17,w78,w213],[w45,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 295 [13069381475803246821,3341617880212655611,5968726553884710703,2530552275141385173,14212324547396295474,15820173697736257107,16518110899897142350,1360046749910289844,15793488040748252593,5779107026674131680,8206168819055517957,13907209108313070555,16290078540488096543,13033848393981343937,5430973823877991262,16074843849091993680,5410144675611874228,1355914634409615025,1161387615532604369,13046588581402961230,3174733442283359740,13033137932426462574,6102629537960500817,1066012517986552606,2184773791520666147,14627725448238087883,1359854133505607070,6146021862599221954,16340515390539089227,61108]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w45,w7,w5,w3,w369,w17,w78,w213],[w257,w7,w5,w3,w17,w78,w213],[w289,w7,w3,w17,w78,w213,w194],[w289,w7,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 400 [6103699009967824928,1058886117827472209,2306157998486092619,5617021796850012416,2202352911579263819,14671801474517540016,6825645662294086841,13236330750996048720,3196283922837306119,1359940913808177934,14055267901754172595,14974401947207709503,16948106820031045299,15051957069322468851,194707235072564667,6004358108665524459,15793623975624653838,4347447244528563163,13248336916224117820,14212412509871894765,238782923224701779,8636737783403597871,2163833720644482271,6682988614893429723,12819723657915708875,13669213982651701453,17059282156355760364,4376572822737960897,5899769229499816734,13046588718967893587,14651877225638089452,15842288127935624651,16544903373075116768,13497800318709860530,17662305565014869749,13525070246935525661,1065987504283105474,15884120623875406844,14680377958316757713,6043600678323743691,5619280474967083834,17648682065378607204,17424950805710949157,13308148670843844893,7796883931]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w381,w7,w5,w17,w78,w213,w194],[w7,w5,w3,w369,w17,w78,w213,w194],[w7,w5,w3,w17,w78,w194,w348],[w267,w7,w5,w3,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 405 [13046588629337751781,13899581857184134092,18176223789788357315,2174145915591576523,5632911091669467617,1005082746499964619,13971588881156287574,17199777788382155746,13496710924450646592,5616021325001080305,13851946811646017643,14635780374069820595,10416985436293061537,5863319390632407179,13836113845508026859,3391229227276698563,15262996194609077783,1178582035590095123,8863366730010569486,9800349493243873200,16551540267769981116,1059717062301003265,6565830313476227646,2162306172987507176,16941995013936651778,18108393697998540464,16158086447711134688,17379673446332174000,12759195683551644749,12778142959328238780,15262996194609077950,16077853437599944211,4613855213403581523,1159823929907347970,2931996810435166464,1156879892497956896,338350518506237458,12716766429869834571,25888951]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w267,w7,w5,w3,w17,w78,w194],[w7,w5,w3,w225,w17,w78,w213,w194],[w7,w5,w3,w225,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 362 [16105471691600302625,2382983306487665604,2455064127661326002,1046480563556465981,17357569152060747810,15331860294404330813,9647414639262552069,2933214998239402766,135754509744923138,5502028754737750348,14218923074780093184,6141876090239471155,17129666276784063804,6157253624563894464,16567402636833060236,13899581857364954800,6142025150966210131,4459440985095729232,16933883333830192189,15844540850867671566,6751143073233052128,950786589919687135,18064594665016080581,14186141248908387645,4463681118447282997,16101580277517349866,17445858326720022852,13200046711644116344,10124699767758899403,10120425988391645147,6191085198266888944,5894845680869360863,5571556722089940261,3388834819842460962,13536657410773229143,5489093905599017693,12748542049092611005,18280923555250352686,1131774606239257373,941101527584]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w380,w7,w5,w3,w17,w78,w213,w194],[w257,w7,w5,w17,w78,w213,w194],[w7,w5,w17,w78,w213,w194,w436],[w228,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 389 [16999730363817996850,16339689837293151205,16999697376413039904,226065441279374625,1070490178655761747,13081995487349956748,5919227590779921704,12835786849856390405,13077061394965547860,14641735689131752279,7196537510719369955,12884151818721693232,1058595438006710989,3703049051713748659,16069703292373687086,14103236847882026612,14102757094003884984,3727291754579245832,9060596018490586451,5616143001706057207,1010903451263360924,211737031491705607,240061884167731427,17127726791543567662,14653786185552234692,15833616106945032421,6684713135618503951,3341324437185421102,16518655537039930652,3195918922686487987,17655606230601454549,17925835825130833197,2021655248244116813,14034715988554805477,16070350004280437842,216715631134658674,16772868347112215775,12962921437957778865,5616798108427886077,5786654796429780269]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w260,w7,w5,w17,w78,w213,w194],[w289,w7,w17,w78,w213,w194],[w7,w5,w369,w17,w78,w213,w194],[w7,w5,w17,w78,w213,w194,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 421 [12890211690514428133,15221408012579900988,3464179826786749875,9096760057037646827,64136554132825055,3523237949193782030,15816000617153018053,3048356659140474638,13046773318381976064,16086942866106449341,15782598844305716692,1083911403998499803,10118829668571495219,3232395933954594015,171040865522933723,16077511933893004267,4448913426715981155,9574371699193562335,15836626141675082544,15339252763084316635,5619037539505856264,6619532743524278205,15784995606156513759,2159156842664325083,16088160707560988665,2221645789134104594,4464834574859779569,5616517899825759259,17423041575730934215,14635768590539784493,12799757200695912977,3310447687547771813,1359983604411527553,1427923763015426056,1886793912854692545,2183666260130208782,1881930380045574092,1585317981156613142,16094478179780996910,3391520710365020833,13987091696503618183,15298148621930544625,16491950974846308832,16491903856639532803,1056194900644766341,12745410481495531649,12875261325785545228,13916404399809963445,410194827433557505,13852231055252143438,5830759703283510274]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w7,w5,w17,w78,w194,w348],[w392,w7,w5,w17,w78,w213,w194],[w267,w7,w5,w17,w78,w213,w194],[w267,w7,w5,w17,w78,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 387 [13988674982797373896,39492210423870657,16076846050853573855,14421021340616099812,9350816121921231745,9231262807913791516,16076761902786300956,17704144649609808100,14111389387201380594,16933792991757455361,914404781947105760,13836131182419054090,126347342210318338,16909040429151834347,4464870695922712048,4962704992698097501,2208372308937084430,8799459399868431873,1153223757421207387,7926685013318172956,2067625353716773089,2070725511802122689,1237384625292300545,5619618082253844285,10826074905561549022,1014653200277707810,5616302598103524575,6565222997052096668,5616301057060947384,5618803607519461642,2369212011954064557,13898425116948959681,17703897852055445269,2383407916787976461,14420214703786672577,13987197212901110209,15115418576644542913,2053910669167469299,3054530284117675391,5617332088438112706,15339028668823691180,9480322527445656197,16076867439091797020,2432537862043126740,6650792218555892252,233695]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w7,w5,w225,w17,w78,w213,w194],[w7,w5,w17,w78,w213,w194,w560],[w617,w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 311 [4463617945175274380,3692755925352788742,4463563961911698399,16137609074536313643,14075212389896160852,8718046145927511224,18282575755299309455,10306707166866627448,14467690245403238151,5618453588466432241,17572537633969595853,14036930451108322210,5616009509538231026,2022610801141738319,16130728258864885534,16069336250543361329,13899546962417420516,12750518343978824129,5610171038435245501,3419059856659526111,2162574366492216887,17668436485620445925,15820173697736273741,13099650084321135694,13255465175626747484,3295986830863610317,368237790458208475,14241214615354859739,5788538583979998546,14651069763457623263,14684864381680847957,14207779669060063061,1967492862827550034,5899768420944982245,14258550690568637470,18280926455312780376,211032646319067437,4471423870257404974,22621433286734821]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w380,w7,w5,w17,w78,w213,w194],[w251,w7,w5,w369,w17,w78,w213],[w251,w7,w5,w17,w78,w213,w348],[w251,w392,w7,w5,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 424 [12875595560431858114,15136137346233277580,2039053259099983283,12830386023035449149,3714476772406947518,3585478160308515643,16068972448162102711,13314930283906282116,2020077505413493197,5893173185748815344,14821940440085690565,2025531316275119649,342520190234378469,13784952989878836187,517758859217207840,1001170307850436736,1670577832531591682,17379655812396545096,17743617811807326029,5502091752874696482,1202965850304147937,2486300019227751647,3408199647874734984,13912693492770074903,13898457257532461762,1298195533693328884,16076811898031759122,16934027866782175297,2371171559878340832,72077272367226670,1093811784714810591,9633736362742374147,914477886857937182,1302352767749567016,14993011191655101663,3171308455893941507,17361342388694331872,796204887199244336,13852295099307569376,18050673859144892418,10970190380262918790,1289641187951328754,9980718399376413919,6602609110777617322,13092766888931205599,1432163514936548133,91]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w251,w267,w7,w5,w17,w78,w213],[w618,w7,w5,w3,w17,w78,w213],[w7,w575,w3,w17,w78,w213],[w7,w5,w590,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 405 [9572486178795809,2386910002068594690,423072365015863745,12817596786811194131,1351855129019620540,16737769720005857580,6582938972626083616,2199358504024793420,1032697754498769889,14678290819467508796,4332004017955652547,14068202058327932139,2005160516554439635,4340976021483466987,77647353014895077,12160778671111782672,119080251018496652,15804201695658098974,2512856017717761340,1288048185519750576,2218914781248338748,12813263979026805727,14970225469896589339,15191699117541936051,14753736015131423441,3313436481536322751,1225009554779872530,14067613062920908829,3115453406685343971,15842382773641487698,18175423911688462099,6134671513036307260,15829511445191756834,12871584619272248590,13635839804186959454,4336171755626159037,12952716486833516989,1522869944253230782,17447753312047465413,2243672065391648561,5031438776926483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w381,w7,w5,w3,w17,w78,w348],[w267,w381,w7,w5,w3,w17,w78],[w7,w5,w3,w369,w17,w433,w78,w213],[w394,w7,w5,w3,w369,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 355 [4999342201045249,16770428843587539457,423058976039640576,2198568667741282054,66302785309763675,15051097028660437227,5629132211078696963,16253594375149848031,16230146301259292338,1319011268439561170,4463665373883172926,154465671449797191,144711697576771104,4666926323917266978,12340620728278830324,1014668988418388959,1275011404537126676,10706262174021561371,2161645172329471883,16076726827920515339,2018140377202170373,12473194428714839310,4464381222744428973,423333190689639287,1709319157673191675,16234342089272413003,4755846924471940241,13453576673307935409,17384258822519437495,14935075750671022109,10898142324543720989,5693659614886578868,17367001690218184476,1170930737562775811,17437381263047909150,17357420519366876657,18424536824963727709,16254048095175823389,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w394,w7,w5,w3,w17,w78,w213],[w7,w3,w369,w17,w407,w78,w213],[w7,w3,w17,w407,w78,w213],[w7,w5,w3,w369,w17,w293,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 426 [1576184299563249889,13772004345937331185,1576237076748039502,8439169882170635267,12807466443856985595,283796368193235780,17433503443766492996,17643183573724777204,16089425532803833133,1489002328824462035,287191535298090049,286716365555890974,11880218675715747903,2274879795680445431,2281635199064952313,15339184799293895167,135102615630377470,10516463312359625213,16139680605264680415,5661833190224895233,18064250391902662881,12739194280126031677,2150671947515333448,1447308175606079262,1252385461240141279,876153202379823531,11461090099005022173,10958910946276663773,16280545598864751630,10058984282524613553,17302258816898693305,134979945528955113,1225293527659361727,13182511870912663947,16112110618633559835,12807026484567979699,9574401138658565042,13740682251557473044,7899047646084381627,18209424503542439789,13369812856330779981,134946979386997659,16100753467221447071,12889022718996617237,11514491490658923227,2160530461018626556,16082706143922372865,16103533047078395141,17518422540928682517,16075530644845788160,10056696922713408533,1187961134094835184,1180131468214472766,1185279788335454977,12762565487459569710,5405650726719987189,8897706455264633311,1490995731025070848,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w7,w5,w3,w17,w293,w78,w213],[w7,w5,w369,w17,w293,w78,w213],[w7,w5,w17,w293,w78,w213],[w520,w7,w5,w369,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 404 [6004180331430892515,1009670454063981867,6395927253161970769,14266375310534455775,13552984238629588575,8283681102314915053,2186268763069989093,1031340055963578331,2161093063188633391,6134199565680489210,13642198034918260157,2162092166265656501,1014572276268681153,15509828330353712915,58931601554530148,9574404432879532724,1519365716667473432,13242408167257534860,1576114734516533194,6592245015646681038,16220872879336710059,16130519607628730628,16283360384555818657,13808563859638366656,3319647344460166581,1054369369978691419,7439369562861652449,17383258731291292099,2057047188269217101,17925823784939166860,17131308015397171549,126627464127314384,14219769335997395214,2161092026959917809,16130517345872452842,16956438121365069729,2823515216040517296,3360212087662453378,4937037221160230718,16076168275424479023,16078667873051025157,1496073800637921715,17369007934864154398,9378765788056478045,5490442314225496568,4401077733446194991,1428715385287093265,2158102880582585358,2383548932]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w392,w7,w5,w3,w369,w17,w78,w213],[w392,w7,w5,w3,w369,w78,w213],[w7,w5,w3,w369,w78,w213,w348],[w209,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 353 [12690716168787943488,6773081323436997383,10416855301536526593,11046005174531645209,4327960348278197883,12788834291568823041,3312311646749701559,12776232049179315026,2164261715038907911,16480836939096526411,16279687048738785936,653055033150388144,16255766902953541776,1160142798842406832,8880561567964032537,13065188238773248379,16810126615078482148,2196364756947901952,16806953401651081697,8871696635182246146,12819778976392657275,3321316895172202980,1043461046657146640,2728982439433267121,12776231718463453106,6771498893935677924,5787384111752669506,13653589987451780786,1432071543268781435,1084965896648000183,12835786850398080924,16698172999408350692,1089316010524229109,13343685359265467900,5408419190102792119,15802550583356717854,18396624409423242463,4746648095589162480,8876114457851651263,15183995]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w209,w5,w3,w17,w78,w213],[w602,w5,w3,w17,w78,w213],[w619,w7,w5,w3,w17,w78,w213],[w392,w7,w620,w5,w3,w17,w78,w213],[w392,w410,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 368 [5413329013754421145,8232001671494098734,10584780937442418432,12747730746806467451,13033136375483314660,423065569576504830,2159393234605170432,12747351314695867380,12839364388559566306,10419410321259606500,17295988737924025102,13250909587972841037,3121751989558118327,18229479006613260581,13653765279378513483,15544089278380430715,4151950404175485915,16149480683836690665,13365412189984611985,16695939692067656423,5425518267348450130,556114172428083067,16095973587850104443,11170103599493219409,46194923151601051,13310703188776273067,6995231837751730328,1619989145064274811,11529579306619068895,6584791111761025806,3126026319389113887,16096674998690799840,2163329673668198437,16184152236205509481,13678522420412331537,1620024180625421751,12596932418305876447,499123280860850944,2164558009797241406,432446012055745974,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w410,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w621,w17,w78,w213],[w392,w267,w7,w5,w3,w78,w213],[w479,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 388 [18138007665777615072,14971973830270419549,7020746527891960783,356123979610999789,15191857462786220111,13672177631050782130,16058195132797354678,4331904078540058110,17108847807427900127,7842374148898938861,7655059438331257312,6604285721541288671,5899659830384415199,4340348265064161445,16071628391912293312,16132445072213737989,16282277497783301457,6598439715194691062,3122053256544891360,216715610719170789,6899767501232858398,13315106205556000187,6035357366420554989,2188386491276021950,13642198034918260157,16130745239408959157,3295986774492166178,16089959264317268187,16149513701734351397,5471080024046167985,5428260283575744830,2196382232535994699,3349437563070747105,16247582175319888105,10440665444801111987,14970503519926831612,13741145631279606575,12886965498383152612,5301038801420884951,16479474728577869817,12839359103857059763,16111960250255913444,12834831358090975396,16491949073717583639,6769244894980361722,13119794385931619200,231]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w7,w300,w3,w17,w78,w213],[w7,w5,w3,w622,w17,w78,w213],[w7,w5,w622,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 771) (nx := stop_x_7) (decHints stop_P 214 [12892382630839397273,12762773764053679604,13740739661078744561,8875885876366258660,8871611465627113851,4345395043341152798,4638130365305447647,16103600674957188593,5931497142700455698,16479428484822880814,14494130136998340529,16479332529173298335,1049507138098411441,8897749148459830859,3336018657779180821,8875886495475137515,13108660595294655189,1043436224312030558,8871610939629015961,8871610929277567262,16478927263877282171,6823212170656999345,254745171951179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ (((stop_d_8_7 ++ stop_d_8_8) ++ (stop_d_8_9 ++ stop_d_8_10)) ++ ((stop_d_8_11 ++ stop_d_8_12) ++ (stop_d_8_13 ++ stop_d_8_14)))) ++ (((stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17)) ++ ((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21))) ++ (((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ stop_d_8_25)) ++ ((stop_d_8_26 ++ stop_d_8_27) ++ (stop_d_8_28 ++ stop_d_8_29))))) ++ ((((stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)) ++ ((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ stop_d_8_36))) ++ (((stop_d_8_37 ++ stop_d_8_38) ++ (stop_d_8_39 ++ stop_d_8_40)) ++ ((stop_d_8_41 ++ stop_d_8_42) ++ (stop_d_8_43 ++ stop_d_8_44)))) ++ (((stop_d_8_45 ++ (stop_d_8_46 ++ stop_d_8_47)) ++ ((stop_d_8_48 ++ stop_d_8_49) ++ (stop_d_8_50 ++ stop_d_8_51))) ++ (((stop_d_8_52 ++ stop_d_8_53) ++ (stop_d_8_54 ++ stop_d_8_55)) ++ ((stop_d_8_56 ++ stop_d_8_57) ++ (stop_d_8_58 ++ stop_d_8_59))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_7 stop_l_8_8) (LevelN_append stop_l_8_9 stop_l_8_10)) (LevelN_append (LevelN_append stop_l_8_11 stop_l_8_12) (LevelN_append stop_l_8_13 stop_l_8_14)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17)) (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 stop_l_8_25)) (LevelN_append (LevelN_append stop_l_8_26 stop_l_8_27) (LevelN_append stop_l_8_28 stop_l_8_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)) (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 stop_l_8_36))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_37 stop_l_8_38) (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append (LevelN_append stop_l_8_41 stop_l_8_42) (LevelN_append stop_l_8_43 stop_l_8_44)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_45 (LevelN_append stop_l_8_46 stop_l_8_47)) (LevelN_append (LevelN_append stop_l_8_48 stop_l_8_49) (LevelN_append stop_l_8_50 stop_l_8_51))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_52 stop_l_8_53) (LevelN_append stop_l_8_54 stop_l_8_55)) (LevelN_append (LevelN_append stop_l_8_56 stop_l_8_57) (LevelN_append stop_l_8_58 stop_l_8_59))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 245 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w7,w2,w3,w17,w78,w213],[w7,w5,w3,w28,w17,w78,w213],[w8,w7,w5,w3,w17,w78,w213],[w59,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 381 [8010719748487319292,12890058730710950581,17501760819576356540,9652026209032154369,17302772367137950507,6902775728200993537,18252978247381785406,1004337470268010486,12879376499003333574,16335381249683010284,13217830977384703729,13820632242406207970,14670742678593847532,12748758222765960222,17649240548599578302,13020663532911258601,14689566274811507890,13534094040936661714,14029484142608754930,14442762632842889650,13820615895741477346,14970506926671788540,15217085344818314943,14687027352244106571,1005079877324559042,17719396142258437628,3371836900301795576,17487652239503462123,4480004073407337517,16940838311784086367,12686300736957369150,3174733481711153388,11457167287015948511,18431278666014122690,6124687545217421140,16938882416327497039,3397951280997487327,3307607880154398385,17559316126447623791,17626889888364188973,6266001503389925210,17487810690513433935,3110595683641142025,17762050882589653883,18006849205482499067,17634146660757360468,6121886659605252948,6123018591262449263,13020240039644206495,16640871951719869940,3310479410499288687,17537825171403104022,1007029784367810093,17993216627880708868,5421477115627263533,13776757443217875679,61992078839]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w7,w5,w3,w17,w24,w78,w213],[w185,w7,w5,w3,w17,w78,w213],[w166,w7,w5,w3,w17,w78,w213],[w203,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 435 [12877113726139858475,12839364388606620644,8904953198410711780,16831691207278573947,17635727687327868080,3311033797016528429,3313211936659600054,5417069205089307606,16090037370093382987,8277367951731850850,16103600455905914352,5428232507787557041,18167040740831218684,12746514602727787516,12885595356570707134,17358205416633578196,3140542617503876909,13544135160419760427,13237401686159572863,13163787957979756466,13365412189984403090,16478927803349832423,2783078276604749745,16103547681429648847,2183075036756490448,16478925813217983355,1020993432039965360,16338622800986844156,3151722958078262960,16072832211605072685,4479683247758032754,12876042804495958495,3105282464280982196,5447876824420579614,13374367210034149707,16110082711810062265,13237006518151394497,9430320738825138409,5448083639698959347,14937185372780748667,2159959483138119414,16116966687539690380,8050234861798824065,18178496424934743284,12465544716034683388,13533038697616806623,10583222926682562238,6426061285601703091,13299938361133667039,1356385585323113433,16337893804728097581,17488238692591723248,17488462197526833922,16081060341500329831,14623437277267341698,16353329711813557455,17307129950536922223,5114317244497948642,8042099617135129711,5115578699125911316,13660225823709266673,1851031832469897977,3448348632787358431,18050673167557585648,3310598278465867684,11736215899577966410,16112639277649599255,6784]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w7,w5,w3,w17,w78,w213,w445],[w339,w7,w5,w3,w17,w78,w213],[w376,w7,w5,w3,w17,w78,w213],[w7,w3,w17,w78,w213,w395]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 388 [5632821144596971051,12401695373599456316,14044953664839981851,18171509908541480458,4324514411292916779,9956878275647236528,12745959570088275440,17428682736871011006,13592671819574147507,12879911063723322866,11239346340493320884,12885567997446041755,3136790068682996690,3313237571867965391,2157254105817538315,1058624074782997176,5328016811235652319,17632401004403339999,12884848405953338157,9358246017081981913,12740449161460232891,14928196001438853874,14107159554138286839,16117118489000656899,13428476376193284993,273063758259943861,43694849849405500,16071573420306313951,10961191652644817586,14640632534499547995,12736156853760537311,3169441409321775113,2173844636710330155,14041989630793612540,3164881677963767281,15182126011508280078,12876585950088704699,9091438280972164050,13703298276712952223,17418449836906558175,16112642635001998550,14178139884290160641,12958813082305437178,17708962088935158249,134860165295038422,12793651183602309561,57155481572866489,17902617304860303307,14551164489427789869,14042025923349025503,12739323989452663561,12739278101784808204,14042166661033942796,14698673796608294077,5268644899170595051,16125687748614025247,203470249602842834,2237726199524437488,3243138052301911472,3836]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w7,w5,w3,w17,w19,w78,w213],[w45,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w17,w78,w213,w194],[w7,w5,w17,w78,w213,w194]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 374 [16479214955178216395,2174160197944946162,18180692216835476943,5461683256557305035,14627951851342254815,16954904617978620686,14173606407325278046,3179061048655093234,3255025203217808715,16480873217875848237,8871577017868168688,3310756310247011628,12478907987370232733,2227957917598621387,3255026302719933740,16072171551962419756,13600539779971112146,12709966422278589244,3462585175499355316,3188209800358608619,12749322125744982862,18243506971586326196,2158012098350419691,5405639941204880585,1066012517953707564,16999760377885429483,16077336337433322207,17525673145795018386,3380843497259185529,3179201720635616203,3371995651505048398,14685108150453718012,16073042772423271135,3381074319029221074,16347889536529787692,6980346661738299060,7939266005412471492,11398039885240479216,13010666181027881695,6980505944862220996,14038507094539422676,17969122805461988050,7124455114305162021,3183098203400530427,12648973071024978479,14856800963089083903,13826860020047667935,2734472990250706428,17464901243937689132,6902852943947685669,2737258795263373538,14034448852420981471,17500772622704971250,6858407131519856114,17938646003095106271,14569042518267109165,6980477142865153522,11741663098856207044,1025211686700]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w251,w7,w5,w17,w78,w213],[w381,w7,w5,w3,w17,w78,w213],[w7,w5,w3,w369,w17,w78,w213],[w7,w5,w3,w17,w78,w213,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 367 [16572328203101077227,14971704534598880971,3314278919918071285,2218986186145456026,17059286701807717932,17500739854871163584,3237857225827372027,12956450763785232158,13820632406341462866,18167181148759569356,17664805166284532732,4464127938584689965,3183250179373214736,14631891439529503789,5056963964079748043,1139148896392916467,13973741581589229040,17059568176568513762,3174733508354174641,2323276942403080671,15706633570632449808,1726901595366096207,12971456796009099407,16080971100343778802,8277417427339179362,17400736869481417469,16126033449522776621,18275499122775104946,4466902164069544733,2291663692632416112,1069032861774618015,18275495553749734905,2134457319563648985,279117889951490027,15005429596201958907,17632919856727585259,1069035780543548973,16101199621047316859,12817081803250539506,1356389841473623986,16482008992267074349,13645760960794589104,7781661462476222692,16103700176798698315,2306422037102008928,6498115814872264267,5409172748712992512,16828813480942679999,3349437563221723938,18162537894194876569,34658701141129547,284535120205374175,16482810362884719807,8884277433502842544,5404669149839421919,13534637289299999566,12886130956021578708,82648558252756]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w392,w7,w5,w3,w17,w78,w213],[w267,w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 245) (nx := stop_x_8) (decHints stop_P 230 [16080949871202224624,12817156344242894355,16072978719004811012,18303719511020210195,3268414574163746667,17946364842305465600,2159840088260823837,3311469328670407755,6582991185737894870,16068977808287915899,14107811471889923762,12817126568318946195,13094597632300791732,649839817738886647,14389083595954920954,356592513676229635,1005342715234087647,3106911673436462933,13168490392167964491,12716758503528460772,11618707478726894773,2183009939403570251,1431945995969363196,5470724687725149692,3263752027520089374,11339865175420128075,12838065368973551097,17374459782488272372,2182876828794866221,2102611010400123771,17400538864281759977,16095634140226879021,16480288551076833010,13443490609148018169,231]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w7,w5,w3,w17,w78,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 56 [9655349194985045244,8067914302083742047,10337720954061447888,17276605246976749513,18352309129080269299,18266577128486940072,3295841053943261975,14482787910723276574,767368749]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6191962330880854720
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 9) (p1 := 13) (p2 := 15) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128674__k13

theorem PEqualNP.Outside.V_meta_128674__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962330880854720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962330880854720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128674__k13.upper, PEqualNP.Outside.V_meta_128674__k13.lower⟩
