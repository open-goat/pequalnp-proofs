import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130701__k13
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
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 70932776479359228
def w9 : Nat := 9404222468949967490
def w10 : Nat := 18229723555195321596
def w11 : Nat := 18374966859414961920
def w12 : Nat := 18375529817958448898
def w13 : Nat := 3038287259199220266
def w14 : Nat := 4340410370284600380
def w15 : Nat := 13889313184910721216
def w16 : Nat := 17072280789786094828
def w17 : Nat := 14902075604643794638
def w18 : Nat := 144680345676153346
def w19 : Nat := 3472328296227680304
def w20 : Nat := 12153149036796881064
def w21 : Nat := 868082074056920076
def w22 : Nat := 17294086455919964160
def w23 : Nat := 940140767623253260
def w24 : Nat := 3689480167726754474
def w25 : Nat := 18374686483949813760
def w26 : Nat := 71963766199134890
def w27 : Nat := 14757170082422194176
def w28 : Nat := 71776119077928960
def w29 : Nat := 940319584291696558
def w30 : Nat := 3689292520605548544
def w31 : Nat := 12613649821153931182
def w32 : Nat := 17207128280282169344
def w33 : Nat := 1012762419733073422
def w34 : Nat := 1080880403494997760
def w35 : Nat := 18432107379212156928
def w36 : Nat := 18446650250148948650
def w37 : Nat := 18370182884321394688
def w38 : Nat := 18432388630850633676
def w39 : Nat := 281251638476748
def w40 : Nat := 17149969068787297792
def w41 : Nat := 17348130476094714048
def w42 : Nat := 1084258154755919628
def w43 : Nat := 18446556353573901636
def w44 : Nat := 6144129543616877892
def w45 : Nat := 17149970090989514478
def w46 : Nat := 18446462603027742720
def w47 : Nat := 187647121205930
def w48 : Nat := 17164062608835411968
def w49 : Nat := 1296755218007916544
def w50 : Nat := 1084434772401106862
def w51 : Nat := 12659248767391674286
def w52 : Nat := 17213020425657839328
def w53 : Nat := 13527593556008217258
def w54 : Nat := 18085043209519168250
def w55 : Nat := 18442240478376099840
def w56 : Nat := 14757357729543400106
def w57 : Nat := 18374874131071019690
def w58 : Nat := 193161859215278
def w59 : Nat := 18370463191067066096
def w60 : Nat := 18446654665375329966
def w61 : Nat := 14547286163173038
def w62 : Nat := 12587190073825341102
def w63 : Nat := 18432196714531934528
def w64 : Nat := 18086362279875422890
def w65 : Nat := 18085236379968318122
def w66 : Nat := 14901472917652810410
def w67 : Nat := 723015387482466986
def w68 : Nat := 12249978636421081770
def w69 : Nat := 18374592656094243498
def w70 : Nat := 17207390986251857646
def w71 : Nat := 5833094248260653136
def w72 : Nat := 18374123533996261376
def w73 : Nat := 18374403900871474942
def w74 : Nat := 1282419562063335884
def w75 : Nat := 1296755948152357034
def w76 : Nat := 17216698429492559872
def w77 : Nat := 18432126070909833472
def w78 : Nat := 17216886076613765802
def w79 : Nat := 18374873400926579200
def w80 : Nat := 18442521884633399280
def w81 : Nat := 18442428082547632800
def w82 : Nat := 17365775344212091050
def w83 : Nat := 18432294880304474760
def w84 : Nat := 93750546158916
def w85 : Nat := 17149969360845073988
def w86 : Nat := 14542870936791722
def w87 : Nat := 72526716152687274
def w88 : Nat := 17221671151218961066
def w89 : Nat := 262705969688302
def w90 : Nat := 18432369939152957132
def w91 : Nat := 18302909256770322174
def w92 : Nat := 14355223815585792
def w93 : Nat := 1282399994192330752
def w94 : Nat := 13546733854428998314
def w95 : Nat := 17149988636658302924
def w96 : Nat := 18441865175543753386
def w97 : Nat := 1225260350568464332
def w98 : Nat := 17365598692207165440
def w99 : Nat := 12321754755499010730
def w100 : Nat := 17213039186074992624
def w101 : Nat := 1229764173535182848
def w102 : Nat := 12658122850304700330
def w103 : Nat := 1233704823210049536
def w104 : Nat := 17207390840222969548
def w105 : Nat := 57421771435671756
def w106 : Nat := 1084821113299406606
def w107 : Nat := 3692670280456405006
def w108 : Nat := 1225260496597352430
def w109 : Nat := 18441696220120224000
def w110 : Nat := 67272442140098542
def w111 : Nat := 17357137812790505696
def w112 : Nat := 17221483504097755136
def w113 : Nat := 18374967881617178606
def w114 : Nat := 1296773909705593088
def w115 : Nat := 14973571339666640844
def w116 : Nat := 4972721726401194
def w117 : Nat := 18442259238793253136
def w118 : Nat := 6147507294877799760
def w119 : Nat := 3688504376926679856
def w120 : Nat := 17164325314805100270
def w121 : Nat := 4952832591842246400
def w122 : Nat := 13527405908887011328
def w123 : Nat := 57702146900819916
def w124 : Nat := 3674993371882992384
def w125 : Nat := 4409771772848810
def w126 : Nat := 4557374594662468620
def w127 : Nat := 14757451548809035774
def w128 : Nat := 432069586909594880
def w129 : Nat := 14754017559246326988
def w130 : Nat := 14177547976355923140
def w131 : Nat := 5814146020777393920
def w132 : Nat := 49258120935833600
def w133 : Nat := 15910372838935953356
def w134 : Nat := 12659337080509235200
def w135 : Nat := 5787213827046133840
def w136 : Nat := 5836471947981967440
def w137 : Nat := 12299236757356915370
def w138 : Nat := 14758239683897969868
def w139 : Nat := 5791435951697776720
def w140 : Nat := 18422537230001766400
def w141 : Nat := 281105609588650
def w142 : Nat := 14757451480089559022
def w143 : Nat := 12316969972951591662
def w144 : Nat := 19421696088145902
def w145 : Nat := 18441677820480323652
def w146 : Nat := 18427322304606961664
def w147 : Nat := 12587191173336969134
def w148 : Nat := 17506603301791331058
def w149 : Nat := 14902357079620570830
def w150 : Nat := 18446556061516125440
def w151 : Nat := 15982393049595305420
def w152 : Nat := 12321567108377804800
def w153 : Nat := 17578572591318409890
def w154 : Nat := 14757320200119158920
def w155 : Nat := 3689330050029789730
def w156 : Nat := 18446655764886957998
def w157 : Nat := 17506514997263704738
def w158 : Nat := 71776849222369450
def w159 : Nat := 17506601094178140400
def w160 : Nat := 15982149181352181760
def w161 : Nat := 2464313421675560960
def w162 : Nat := 11719107999768421026
def w163 : Nat := 17506336180595261440
def w164 : Nat := 71776170617536524
def w165 : Nat := 14902354872007380172
def w166 : Nat := 15982374357897628876
def w167 : Nat := 3689311212303225088
def w168 : Nat := 7364454993940958412
def w169 : Nat := 15982242639840564480
def w170 : Nat := 8589302374813881600
def w171 : Nat := 6124988953138320640
def w172 : Nat := 17362485906068730096
def w173 : Nat := 14758277213322211054
def w174 : Nat := 18216215848686518220
def w175 : Nat := 18216213649663262156
def w176 : Nat := 6148820867675914240
def w177 : Nat := 18429010879589711808
def w178 : Nat := 18230514997409074380
def w179 : Nat := 18013299002048256
def w180 : Nat := 14757451334060670924
def w181 : Nat := 18428730504124563648
def w182 : Nat := 18428729679490842624
def w183 : Nat := 17732923536900096
def w184 : Nat := 17221746210067443438
def w185 : Nat := 18086450584403049210
def w186 : Nat := 18014123635769280
def w187 : Nat := 12303740356985334442
def w188 : Nat := 13853071357505437440
def w189 : Nat := 14771750482783227084
def w190 : Nat := 14970193588405718976
def w191 : Nat := 4341201812498353164
def w192 : Nat := 882437297872505868
def w193 : Nat := 18428941610357145792
def w194 : Nat := 1085102528146640640
def w195 : Nat := 17802192769466112
def w196 : Nat := 13907115377680187328
def w197 : Nat := 13907046108447621312
def w198 : Nat := 3332433025156722222
def w199 : Nat := 287952199776928512
def w200 : Nat := 12586998011477753856
def w201 : Nat := 12591783086082949120
def w202 : Nat := 2464350951099802146
def w203 : Nat := 5908441237509046272
def w204 : Nat := 12538212680541974016
def w205 : Nat := 13777547003287547392
def w206 : Nat := 18423663129908871168
def w207 : Nat := 281122789457838
def w208 : Nat := 18397485957068685312
def w209 : Nat := 18446551663469613312
def w210 : Nat := 192062347587246
def w211 : Nat := 12609797484596625408
def w212 : Nat := 12609989546944212654
def w213 : Nat := 5836754178872987904
def w214 : Nat := 8301067600548548864
def w215 : Nat := 5859656653897576110
def w216 : Nat := 13816954247360523950
def w217 : Nat := 18389322083230547712
def w218 : Nat := 3689348595698578176
def w219 : Nat := 18432299295530856076
def w220 : Nat := 17361656934430736126
def w221 : Nat := 18374967606739271598
def w222 : Nat := 18374775544391684352
def w223 : Nat := 5859464591549988864
def w224 : Nat := 18446551938347520320
def w225 : Nat := 12538213427866283694
def w226 : Nat := 12591975148430536366
def w227 : Nat := 72056494543077120
def w228 : Nat := 17564038550834380800
def w229 : Nat := 17578393774649966592
def w230 : Nat := 17365863605790044400
def w231 : Nat := 933369923478224640
def w232 : Nat := 17564306556793713600
def w233 : Nat := 18446479095702163200
def w234 : Nat := 3674937296789962752
def w235 : Nat := 17732975076507660
def w236 : Nat := 14700029562624999168
def w237 : Nat := 12303740374165203630
def w238 : Nat := 4543019370846882828
def w239 : Nat := 11741907472887292578
def w240 : Nat := 17202343205676974080
def w241 : Nat := 3746713415867891712
def w242 : Nat := 3732358192052305920
def w243 : Nat := 18398611856975790080
def w244 : Nat := 3732415143318664140
def w245 : Nat := 18446481586783195460
def w246 : Nat := 1093828449995198254
def w247 : Nat := 1098602349095486724
def w248 : Nat := 12302426809957023744
def w249 : Nat := 12302520560503182660
def w250 : Nat := 17207315781374487176
def w251 : Nat := 18370458793020553968
def w252 : Nat := 17149894301996591616
def w253 : Nat := 18379471558555009024
def w254 : Nat := 17149987760484974336
def w255 : Nat := 17149895032141032106
def w256 : Nat := 3689309064819576588
def w257 : Nat := 18446479147241770764
def w258 : Nat := 17362220992485851136
def w259 : Nat := 17207315197258934784
def w260 : Nat := 12297641735351828480
def w261 : Nat := 18374779942438196480
def w262 : Nat := 14757450457887342336
def w263 : Nat := 12288259087233755784
def w264 : Nat := 17578658688232845552
def w265 : Nat := 14754073788958179312
def w266 : Nat := 4268016110923352586
def w267 : Nat := 18374950366740541440
def w268 : Nat := 71777149870080240
def w269 : Nat := 11719105800745164962
def w270 : Nat := 4268016102333417992
def w271 : Nat := 12659055605532459008
def w272 : Nat := 12297834897211043758
def w273 : Nat := 12297818352997015714
def w274 : Nat := 363671219092587788
def w275 : Nat := 13489312229022214656
def w276 : Nat := 1084247125279900932
def w277 : Nat := 18374967589559402410
def w278 : Nat := 12302614457078229674
def w279 : Nat := 1095235627310583552
def w280 : Nat := 1098613378571505420
def w281 : Nat := 72057370716405708
def w282 : Nat := 3689345503322124336
def w283 : Nat := 18230289820863627264
def w284 : Nat := 216176080698999552
def w285 : Nat := 18446462749056630818
def w286 : Nat := 18436892453817352192
def w287 : Nat := 12288259233262643882
def w288 : Nat := 18374967735588290508
def w289 : Nat := 17362237536699879180
def w290 : Nat := 14757183328101338124
def w291 : Nat := 3689295819140432640
def w292 : Nat := 18374702976624234240
def w293 : Nat := 71792663291957004
def w294 : Nat := 14757398557502525388
def w295 : Nat := 3399706644117860142
def w296 : Nat := 18446500132451983906
def w297 : Nat := 15986934255957377024
def w298 : Nat := 14757432788391882478
def w299 : Nat := 12249977906276641280
def w300 : Nat := 230531304514585344
def w301 : Nat := 363671184732849412
def w302 : Nat := 14901512646100307660
def w303 : Nat := 17348147020308742092
def w304 : Nat := 18389041707765399552
def w305 : Nat := 18083072850321996530
def w306 : Nat := 14974412466062085324
def w307 : Nat := 17506612132244093690
def w308 : Nat := 2464501068796766890
def w309 : Nat := 71776995251257548
def w310 : Nat := 12299236774536784558
def w311 : Nat := 3689517697150995660
def w312 : Nat := 4952646405009921450
def w313 : Nat := 879062845146468096
def w314 : Nat := 12587471548802117294
def w315 : Nat := 9857441333823449770
def w316 : Nat := 1148435428713435120
def w317 : Nat := 14757451540219101180
def w318 : Nat := 14757398763660955644
def w319 : Nat := 12299142912321475920
def w320 : Nat := 281406257299440
def w321 : Nat := 14758292666614545660
def w322 : Nat := 5764695828904038480
def w323 : Nat := 14758295965149429756
def w324 : Nat := 4503530908942320
def w325 : Nat := 5788621201930014800
def w326 : Nat := 17208235273743232718
def w327 : Nat := 1081128824403456240
def w328 : Nat := 720763587668257450
def w329 : Nat := 18084954904991541930
def w330 : Nat := 868085372591804172
def w331 : Nat := 1085350949055099120
def w332 : Nat := 14758239890056400124
def w333 : Nat := 18062442404407586730
def w334 : Nat := 18216163072128372684
def w335 : Nat := 17361376567555522560
def w336 : Nat := 724985712319900330
def w337 : Nat := 14902392401431621358
def w338 : Nat := 1085086035472220160
def w339 : Nat := 18215951141262069516
def w340 : Nat := 49258851080274090
def w341 : Nat := 5813959833945068970
def w342 : Nat := 15910335455540600268
def w343 : Nat := 18428994386915291328
def w344 : Nat := 18216159979751918844
def w345 : Nat := 12299242254915055530
def w346 : Nat := 14758242982432853964
def w347 : Nat := 14754004365106790604
def w348 : Nat := 922336375830531084
def w349 : Nat := 12316969680893815466
def w350 : Nat := 17348130682253144304
def w351 : Nat := 13907098885005766848
def w352 : Nat := 12320347380615129770
def w353 : Nat := 14758295758990999500
def w354 : Nat := 14754073634339356620
def w355 : Nat := 18216216054844948476
def w356 : Nat := 922128568132833036
def w357 : Nat := 18216212756310064380
def w358 : Nat := 922125269597948940
def w359 : Nat := 922392450923560716
def w360 : Nat := 18083072884681734906
def w361 : Nat := 12264333860236667562
def w362 : Nat := 15042252350691528912
def w363 : Nat := 12307399531683424938
def w364 : Nat := 17208235411182186222
def w365 : Nat := 12254200761072724650
def w366 : Nat := 18018896589976763130
def w367 : Nat := 5768917953555681360
def w368 : Nat := 7364342405668234854
def w369 : Nat := 6489504932168686170
def w370 : Nat := 17298309611363758320
def w371 : Nat := 18217057181240392956
def w372 : Nat := 66992066674950382
def w373 : Nat := 14355369844473890
def w374 : Nat := 18389228770771053090
def w375 : Nat := 18432387754677305088
def w376 : Nat := 18432388338792857480
def w377 : Nat := 18389322229259435810
def w378 : Nat := 280366875213566
def w379 : Nat := 72339069031481344
def w380 : Nat := 1012746966440738816
def w381 : Nat := 17433715636587003904
def w382 : Nat := 17433892245642256544
def w383 : Nat := 18441677528422547456
def w384 : Nat := 1224997790627664128
def w385 : Nat := 17433700174704734704
def w386 : Nat := 18374388447579140336
def w387 : Nat := 1229951820656388778
def w388 : Nat := 17433980550169882864
def w389 : Nat := 1229501458975559952
def w390 : Nat := 14974414673675275982
def w391 : Nat := 18432332555757604044
def w392 : Nat := 17420189169661047232
def w393 : Nat := 17365582190942810366
def w394 : Nat := 18446742978492890880
def w395 : Nat := 18374705175647490304
def w396 : Nat := 4222124651642880
def w397 : Nat := 1080863910820577280
def w398 : Nat := 6148909172203540560
def w399 : Nat := 17216945682169913568
def w400 : Nat := 18432372086636605632
def w401 : Nat := 12659524727630441130
def w402 : Nat := 18422724877122972330
def w403 : Nat := 18442505391958978800
def w404 : Nat := 17216960113260031488
def w405 : Nat := 17216699451694776558
def w406 : Nat := 18432108255385485516
def w407 : Nat := 18427509951728167594
def w408 : Nat := 18446481294725419264
def w409 : Nat := 18389303537561759266
def w410 : Nat := 1287185944970854604
def w411 : Nat := 1229782865232859392
def w412 : Nat := 17216979827159924718
def w413 : Nat := 13522827173100698538
def w414 : Nat := 14771525306237779968
def w415 : Nat := 3684788843667718126
def w416 : Nat := 18441958926089912302
def w417 : Nat := 15982167873049858304
def w418 : Nat := 18441940234392235758
def w419 : Nat := 1296756094181245132
def w420 : Nat := 18379695858927127552
def w421 : Nat := 18389303391532871168
def w422 : Nat := 3746714438070108398
def w423 : Nat := 5859552896077615184
def w424 : Nat := 71495735022846206
def w425 : Nat := 4557376802275659278
def w426 : Nat := 18378907569219370766
def w427 : Nat := 3940709804408846
def w428 : Nat := 4554000141936430848
def w429 : Nat := 16208139425533583598
def w430 : Nat := 16204214169021509358
def w431 : Nat := 67253750442421998
def w432 : Nat := 18446181128050966528
def w433 : Nat := 18374967950336655358
def w434 : Nat := 18375248334391738112
def w435 : Nat := 18374402809949781504
def w436 : Nat := 18442521953352876032
def w437 : Nat := 18157293974023023274
def w438 : Nat := 17433980618889359616
def w439 : Nat := 1080597889136135694
def w440 : Nat := 1291989857302614510
def w441 : Nat := 1296756240210133230
def w442 : Nat := 18379733242322480640
def w443 : Nat := 281397667364846
def w444 : Nat := 17361658042532298752
def w445 : Nat := 18446479155831705358
def w446 : Nat := 18441942373285949664
def w447 : Nat := 17357154365594468334
def w448 : Nat := 18441678550624764142
def w449 : Nat := 17361922956115177712
def w450 : Nat := 17365317217230389248
def w451 : Nat := 18379735510065213456
def w452 : Nat := 1148137452472303854
def w453 : Nat := 17294102948594384640
def w454 : Nat := 17433434161610227712
def w455 : Nat := 1230026879504871150
def w456 : Nat := 71777141280145646
def w457 : Nat := 18379751934020157184
def w458 : Nat := 1225259474395135744
def w459 : Nat := 18441957903887695616
def w460 : Nat := 1229764104815706096
def w461 : Nat := 17288772516221685504
def w462 : Nat := 1230044549000331008
def w463 : Nat := 18446725308997431022
def w464 : Nat := 18442503124216245984
def w465 : Nat := 17365846005014061294
def w466 : Nat := 6124989245196096836
def w467 : Nat := 18432388776879521774
def w468 : Nat := 18422743568820648874
def w469 : Nat := 18432351247455280588
def w470 : Nat := 1080880463624539918
def w471 : Nat := 1081127716301893614
def w472 : Nat := 72038825047617262
def w473 : Nat := 2238586982975475456
def w474 : Nat := 15986896717943201244
def w475 : Nat := 14758014507352522752
def w476 : Nat := 17216979904469336064
def w477 : Nat := 18445242875265067690
def w478 : Nat := 14973342864586309632
def w479 : Nat := 17288756023547265024
def w480 : Nat := 17289019829028581358
def w481 : Nat := 2238570490301054976
def w482 : Nat := 12658117352746560170
def w483 : Nat := 18389322289388977968
def w484 : Nat := 2531904945526088226
def w485 : Nat := 58266196366000332
def w486 : Nat := 57646071807790284
def w487 : Nat := 6147501797319659600
def w488 : Nat := 12659530225188581290
def w489 : Nat := 5787219324604274000
def w490 : Nat := 57420895262343168
def w491 : Nat := 9857403804399208584
def w492 : Nat := 18394107449893519172
def w493 : Nat := 19420965943705412
def w494 : Nat := 13474975696904305408
def w495 : Nat := 13474770088229863424
def w496 : Nat := 18427602680072109824
def w497 : Nat := 52635820657147904
def w498 : Nat := 4900196771185098496
def w499 : Nat := 4919337945779208140
def w500 : Nat := 280375465148160
def w501 : Nat := 4919131752989213764
def w502 : Nat := 4919337361663655748
def w503 : Nat := 8594069049779176516
def w504 : Nat := 4933486976804799556
def w505 : Nat := 18393901841219077188
def w506 : Nat := 4971767573646361668
def w507 : Nat := 18378344610675883788
def w508 : Nat := 360293467831665920
def w509 : Nat := 361419384918639876
def w510 : Nat := 17577817561837401072
def w511 : Nat := 17578660895846036210
def w512 : Nat := 93802085766480
def w513 : Nat := 4222167601315850
def w514 : Nat := 18379188984066604800
def w515 : Nat := 18379189027016277770
def w516 : Nat := 14829453952533974476
def w517 : Nat := 18086174632754216960
def w518 : Nat := 14829734327999122636
def w519 : Nat := 18442516387075259120
def w520 : Nat := 68398419356614656
def w521 : Nat := 18443365278771576576
def w522 : Nat := 17578660955975578368
def w523 : Nat := 18085048732847112192
def w524 : Nat := 18432383116112624328
def w525 : Nat := 18070974760670003148
def w526 : Nat := 17577549349719638016
def w527 : Nat := 18156824851925041152
def w528 : Nat := 18446687779573189836
def w529 : Nat := 18442465603381939392
def w530 : Nat := 18445055228143861760
def w531 : Nat := 18445280387509439688
def w532 : Nat := 18086395411253151948
def w533 : Nat := 795740797412248074
def w534 : Nat := 361695345157406720
def w535 : Nat := 14756325631722061818
def w536 : Nat := 3977528394382509312
def w537 : Nat := 18446556405113509200
def w538 : Nat := 281449206972410
def w539 : Nat := 3689067335470166834
def w540 : Nat := 18445336677350834170
def w541 : Nat := 14757676733944417484
def w542 : Nat := 724809103264647690
def w543 : Nat := 22798717204627280
def w544 : Nat := 18397485201154441040
def w545 : Nat := 14757451402780147676
def w546 : Nat := 5836383643454341120
def w547 : Nat := 12610271374108307200
def w548 : Nat := 12682047493186236160
def w549 : Nat := 18446550907555369040
def w550 : Nat := 18374774788477440080
def w551 : Nat := 12610078959573401600
def w552 : Nat := 18424224980350795520
def w553 : Nat := 5764887899841560320
def w554 : Nat := 12655308057587265440
def w555 : Nat := 67835400683585520
def w556 : Nat := 12659529495044140800
def w557 : Nat := 12297922840961417130
def w558 : Nat := 18446744009285042160
def w559 : Nat := 12659530182238908320
def w560 : Nat := 12297923184558800890
def w561 : Nat := 6868077737866711120
def w562 : Nat := 18062530365337829290
def w563 : Nat := 18397292786619535440
def w564 : Nat := 5787406241581039440
def w565 : Nat := 10127662680237715340
def w566 : Nat := 18229726870910074880
def w567 : Nat := 216739039242486530
def w568 : Nat := 18422818335611355050
def w569 : Nat := 18423944252698329006
def w570 : Nat := 1083695196212432650
def w571 : Nat := 18423676375588015116
def w572 : Nat := 868349951167233966
def w573 : Nat := 18441678404595876044
def w574 : Nat := 57702292929708014
def w575 : Nat := 3708432819026329600
def w576 : Nat := 3703704257600828262
def w577 : Nat := 19140590478557252
def w578 : Nat := 18393827074428371012
def w579 : Nat := 17578112299673190400
def w580 : Nat := 3684563667122271010
def w581 : Nat := 18441958634032136106
def w582 : Nat := 18441902704967994572
def w583 : Nat := 17362995890485575876
def w584 : Nat := 18427603410216550314
def w585 : Nat := 14738310889611001770
def w586 : Nat := 4556251984700313354
def w587 : Nat := 19365474966228172
def w588 : Nat := 14974134298210127822
def w589 : Nat := 17362783942439403520
def w590 : Nat := 1152656565522599690
def w591 : Nat := 18424225710495236010
def w592 : Nat := 17339139675023015850
def w593 : Nat := 24206478635564970
def w594 : Nat := 868085381181738766
def w595 : Nat := 57421917464559854
def w596 : Nat := 17363048856022282480
def w597 : Nat := 15042252281972052160
def w598 : Nat := 18301782248761654780
def w599 : Nat := 15982299299049146504
def w600 : Nat := 15114310975538385344
def w601 : Nat := 1225222967173111244
def w602 : Nat := 243868243123660
def w603 : Nat := 18301502989988003840
def w604 : Nat := 18446476948218514700
def w605 : Nat := 15982378704404533440
def w606 : Nat := 15042266627162824140
def w607 : Nat := 14699974363705298124
def w608 : Nat := 8589208916325498880
def w609 : Nat := 9857404096456984780
def w610 : Nat := 17221708680643202252
def w611 : Nat := 17721934948970067440
def w612 : Nat := 17721664537829048320
def w613 : Nat := 3544386989794013488
def w614 : Nat := 724798065198694400
def w615 : Nat := 17721841146884300960
def w616 : Nat := 17721880866741863616
def w617 : Nat := 14177602041404257776
def w618 : Nat := 14757449341195845116
def w619 : Nat := 17721929451411927280
def w620 : Nat := 6124895494649937920
def w621 : Nat := 17578482835091837184
def w622 : Nat := 18086439546337095920
def w623 : Nat := 225176545447116
def w624 : Nat := 18446727516610621680
def w625 : Nat := 6125083141771143850
def w626 : Nat := 9857253686702243840
def w627 : Nat := 4900141572265397452
def w628 : Nat := 14177556806808685772
def w629 : Nat := 12609810730275769356
def w630 : Nat := 11741728656218849280
def w631 : Nat := 12321792284923251916
def w632 : Nat := 6125160408232816880
def w633 : Nat := 1085097073538173450
def w634 : Nat := 6704836252929907980
def w635 : Nat := 15982392757537529224
def w636 : Nat := 17866717609357169920
def w637 : Nat := 12307399677712313036
def w638 : Nat := 13474957005206628864
def w639 : Nat := 52636550801588394
def w640 : Nat := 6849787018337015040
def w641 : Nat := 6182409848400663808
def w642 : Nat := 6139344176953906432
def w643 : Nat := 6129211077789963520
def w644 : Nat := 1248904471955963904
def w645 : Nat := 6144035793070718976
def w646 : Nat := 6129680569255133184
def w647 : Nat := 6147413492792033280
def w648 : Nat := 6148633211964773716
def w649 : Nat := 18445618178097414144
def w650 : Nat := 18445805816628685480
def w651 : Nat := 18230475268961577130
def w652 : Nat := 6126114870225294596
def w653 : Nat := 4557412124086709806
def w654 : Nat := 17197820544983690922
def w655 : Nat := 17197558131071778816
def w656 : Nat := 3746751529407685290
def w657 : Nat := 17723060866057041396
def w658 : Nat := 17362397610131038370
def w659 : Nat := 17348135990832723396
def w660 : Nat := 57515229924054476
def w661 : Nat := 17362485914658664690
def w662 : Nat := 12316782033772609536
def w663 : Nat := 3746751821465461486
def w664 : Nat := 5859272520612467024
def w665 : Nat := 17577728157798146720
def w666 : Nat := 14771675569963632810
def w667 : Nat := 6144129251559101696
def w668 : Nat := 6129774027743515904
def w669 : Nat := 17197839236681367466
def w670 : Nat := 14699992179229646080
def w671 : Nat := 14754036268123872720
def w672 : Nat := 4554035472337415970
def w673 : Nat := 12299049110235709440
def w674 : Nat := 14757414019384794588
def w675 : Nat := 14758239692487904462
def w676 : Nat := 4991190446555546948
def w677 : Nat := 1152657252717367210
def w678 : Nat := 14771750628812115182
def w679 : Nat := 4991470822020695108
def w680 : Nat := 6126396328022201600
def w681 : Nat := 17294091953478104320
def w682 : Nat := 6144110851919201348
def w683 : Nat := 17365863648739717370
def w684 : Nat := 18394107157835742976
def w685 : Nat := 4919056694140731392
def w686 : Nat := 15983500206265126080
def w687 : Nat := 15987159432502824140
def w688 : Nat := 15050397515652120780
def w689 : Nat := 12370168451504515754
def w690 : Nat := 18302909265360256768
def w691 : Nat := 13522808481403021994
def w692 : Nat := 23925373025976320
def w693 : Nat := 17709544346275344576
def w694 : Nat := 18014678889141436160
def w695 : Nat := 18360331036795928524
def w696 : Nat := 6148539392699138048
def w697 : Nat := 6076763273621209088
def w698 : Nat := 12369888076039367594
def w699 : Nat := 12288352837779914700
def w700 : Nat := 5787406997495283712
def w701 : Nat := 6871665152251203340
def w702 : Nat := 5859183116573212672
def w703 : Nat := 5788532897402388480
def w704 : Nat := 281200098869184
def w705 : Nat := 54324395639898048
def w706 : Nat := 18446743803126611904
def w707 : Nat := 16933440775000140458
def w708 : Nat := 4539697694678990592
def w709 : Nat := 4539628425446424576
def w710 : Nat := 18392699782951862016
def w711 : Nat := 4557361348983324672
def w712 : Nat := 13835338433968537344
def w713 : Nat := 69269232566016
def w714 : Nat := 13889382454143287232
def w715 : Nat := 4557430618215890688
def w716 : Nat := 16933511418622241514
def w717 : Nat := 3044198233711520298
def w718 : Nat := 217017207094444032
def w719 : Nat := 18230567980125650172
def w720 : Nat := 18445899635894321148
def w721 : Nat := 12297923210328604672
def w722 : Nat := 281457796907004
def w723 : Nat := 18446368775172172458
def w724 : Nat := 12298110857449810602
def w725 : Nat := 144302835230616234
def w726 : Nat := 6148632112453145684
def w727 : Nat := 217020505629328128
def w728 : Nat := 12370169551016143786
def w729 : Nat := 6076575617910068564
def w730 : Nat := 18229726853730205692
def w731 : Nat := 18374685375848251134
def w732 : Nat := 144961820652929538
def w733 : Nat := 6076855993375216724
def w734 : Nat := 48977393283367086
def w735 : Nat := 5854768852264571200
def w736 : Nat := 18423855192256458414
def w737 : Nat := 6148914326164296960
def w738 : Nat := 5859553651991859456
def w739 : Nat := 12587279134267211694
def w740 : Nat := 18446653918051020288
def w741 : Nat := 18446463350352052398
def w742 : Nat := 12577619778586062476
def w743 : Nat := 10127661726754975406
def w744 : Nat := 12320441208470700032
def w745 : Nat := 18392699834491469580
def w746 : Nat := 14703407313885921036
def w747 : Nat := 18423850777030077098
def w748 : Nat := 12320628855591905962
def w749 : Nat := 12609985131717831338
def w750 : Nat := 12321754772678879918
def w751 : Nat := 864971504121609984
def w752 : Nat := 868350080016252876
def w753 : Nat := 17509995355293351936
def w754 : Nat := 6147788426257192192
def w755 : Nat := 1519124864887489540
def w756 : Nat := 2097846247592102924
def w757 : Nat := 1081724828425326336
def w758 : Nat := 3473119738441433088
def w759 : Nat := 18378077429350272012
def w760 : Nat := 868349255382531852
def w761 : Nat := 936480493413534732
def w762 : Nat := 17564250481700683968
def w763 : Nat := 13889369260003750848
def w764 : Nat := 13791380508835632
def w765 : Nat := 18388477864458649392
def w766 : Nat := 12317251155870591658
def w767 : Nat := 3530540633703776256
def w768 : Nat := 13474676260374293162
def w769 : Nat := 14916149568230969088
def w770 : Nat := 14987925687308898048
def w771 : Nat := 18433232179607633664
def w772 : Nat := 14974187289516638208
def w773 : Nat := 3472555895134682928
def w774 : Nat := 14974414888423640832
def w775 : Nat := 3530593616420352048
def w776 : Nat := 13474693921279818426
def w777 : Nat := 10002365625052138122
def w778 : Nat := 1244138381106221380
def w779 : Nat := 1248923163653640448
def w780 : Nat := 17221745918009667242
def w781 : Nat := 14700030438798327756
def w782 : Nat := 47851476196393130
def w783 : Nat := 56951266358220
def w784 : Nat := 14699973487531969536
def w785 : Nat := 1085091550210229508
def w786 : Nat := 1225072849476146500
def w787 : Nat := 4919150444686890308
def w788 : Nat := 1085102579686248204
def w789 : Nat := 12297923133019193326
def w790 : Nat := 17722790437736153088
def w791 : Nat := 71776411135705156
def w792 : Nat := 14757413950665317836
def w793 : Nat := 18374910784321932288
def w794 : Nat := 6144124028878868544
def w795 : Nat := 12302603487731753136
def w796 : Nat := 6867801708908467524
def w797 : Nat := 5782715673436247364
def w798 : Nat := 19234048966939972
def w799 : Nat := 6144036085128495172
def w800 : Nat := 66991774617174186
def w801 : Nat := 1225072557418370304
def w802 : Nat := 3675218548428439500
def w803 : Nat := 11574990612635754658
def w804 : Nat := 6148895926524396612
def w805 : Nat := 17362432923352154304
def w806 : Nat := 4557377893197352716
def w807 : Nat := 18443366309563727856
def w808 : Nat := 864707621330882304
def w809 : Nat := 17564303258258829504
def w810 : Nat := 3732359068225634508
def w811 : Nat := 18226349102469283824
def w812 : Nat := 3688448095675219968
def w813 : Nat := 722838769837279752
def w814 : Nat := 1084241610541891584
def w815 : Nat := 16544214028044
def w816 : Nat := 9838301035402668714
def w817 : Nat := 18446743854666219468
def w818 : Nat := 6148914618222073156
def w819 : Nat := 17362485699910299840
def w820 : Nat := 12659243252653664938
def w821 : Nat := 1152656574112534284
def w822 : Nat := 9570295239278626
def w823 : Nat := 18446468117765752068
def w824 : Nat := 18446465901562626816
def w825 : Nat := 6148826382413923588
def w826 : Nat := 2459565876494606882
def w827 : Nat := 48038393173158570
def w828 : Nat := 17362484875276578816
def w829 : Nat := 1080880455034605324
def w830 : Nat := 13527611216913742522
def w831 : Nat := 18441953411351902954
def w832 : Nat := 12302614525797706426
def w833 : Nat := 12649672957414386312
def w834 : Nat := 6144411018593654084
def w835 : Nat := 18433233055780962252
def w836 : Nat := 18080545055909281774
def w837 : Nat := 12317063431439974382
def w838 : Nat := 3688501078391795760
def w839 : Nat := 14635599280733952
def w840 : Nat := 18441865467601529582
def w841 : Nat := 12307399385654536840
def w842 : Nat := 17197820837041467118
def w843 : Nat := 14636475454062540
def w844 : Nat := 6148627697226764368
def w845 : Nat := 18085324684495944442
def w846 : Nat := 723683203357542922
def w847 : Nat := 5787495302022910032
def w848 : Nat := 11574990604045820064
def w849 : Nat := 13546734146486774510
def w850 : Nat := 3746714292041220300
def w851 : Nat := 1248904764013740100
def w852 : Nat := 12321755047556786926
def w853 : Nat := 12264333276121115170
def w854 : Nat := 17651014318658224128
def w855 : Nat := 795460421947099914
def w856 : Nat := 12587279486454530048
def w857 : Nat := 18157012499046247082
def w858 : Nat := 12587467133575735978
def w859 : Nat := 5859271421100838992
def w860 : Nat := 18230554734446506224
def w861 : Nat := 18374680960621869818
def w862 : Nat := 1013039479483468298
def w863 : Nat := 2450145844981181098
def w864 : Nat := 6076851578148835408
def w865 : Nat := 220398205350642432
def w866 : Nat := 1224979098929987584
def w867 : Nat := 1229857632023565568
def w868 : Nat := 17216979535102148522
def w869 : Nat := 57701270727491328
def w870 : Nat := 3675161597162081280
def w871 : Nat := 18389322959403876300
def w872 : Nat := 14356099988914380
def w873 : Nat := 14699805262252880640
def w874 : Nat := 3675162473335409868
def w875 : Nat := 6147488534460646464
def w876 : Nat := 5788603558204358724
def w877 : Nat := 1085099281151364108
def w878 : Nat := 4222176191250444
def w879 : Nat := 17365810674613076172
def w880 : Nat := 18379189035606212364
def w881 : Nat := 17365863657329651964
def w882 : Nat := 12299199245112543372
def w883 : Nat := 18445317916933680874
def w884 : Nat := 12657929705625354240
def w885 : Nat := 18086432940677393134
def w886 : Nat := 1152657398746255308
def w887 : Nat := 17294089754454848256
def w888 : Nat := 18374911660495260876
def w889 : Nat := 6124970553498420292
def w890 : Nat := 6147506195366171728
def w891 : Nat := 5788621219109883988
def w892 : Nat := 18374742559042843392
def w893 : Nat := 14580400361032908
def w894 : Nat := 12321829814347493102
def w895 : Nat := 4900009854208333056
def w896 : Nat := 13524497288314006176
def w897 : Nat := 4918024596319393104
def w898 : Nat := 13815829429785178026
def w899 : Nat := 12734949026290180266
def w900 : Nat := 17510259238084079616
def w901 : Nat := 12586065256249995178
def w902 : Nat := 6147788769854575952
def w903 : Nat := 1084254856221035532
def w904 : Nat := 14714384786440584960
def w905 : Nat := 12658404325281476522
def w906 : Nat := 4923916827594409028
def w907 : Nat := 868926498987248652
def w908 : Nat := 6075449700823094608
def w909 : Nat := 14771805681702928128
def w910 : Nat := 13527312081031441066
def w911 : Nat := 17215853978792427514
def w912 : Nat := 8607317116924941648
def w913 : Nat := 18445843354642861260
def w914 : Nat := 1518000047312143616
def w915 : Nat := 13455535961953512106
def w916 : Nat := 4899991454568432708
def w917 : Nat := 18216212550151634124
def w918 : Nat := 922126094231669964
def w919 : Nat := 1152656522572926720
def w920 : Nat := 1152640029898506240
def w921 : Nat := 1148417905246863360
def w922 : Nat := 17523466571760
def w923 : Nat := 17365862574997893120
def w924 : Nat := 18086450240805665450
def w925 : Nat := 15986652780980600832
def w926 : Nat := 1085091533030360320
def w927 : Nat := 22611800227861840
def w928 : Nat := 13527124433910235136
def w929 : Nat := 13527330841448594362
def w930 : Nat := 17217167551590541994
def w931 : Nat := 13567080136717104
def w932 : Nat := 4487038234521840
def w933 : Nat := 14754073582799749056
def w934 : Nat := 6124989296735704400
def w935 : Nat := 18374967890207113200
def w936 : Nat := 6148914669761680720
def w937 : Nat := 6148614451547620420
def w938 : Nat := 18432388837009063932
def w939 : Nat := 17217242610439024366
def w940 : Nat := 2459847351471383074
def w941 : Nat := 12295014632705272490
def w942 : Nat := 18378908608601456640
def w943 : Nat := 67555025218437360
def w944 : Nat := 12321755099096394490
def w945 : Nat := 12254200073877957130
def w946 : Nat := 6148826365234054400
def w947 : Nat := 15914876661902671872
def w948 : Nat := 2531624570060940066
def w949 : Nat := 12682048223330676650
def w950 : Nat := 13455348314832306176
def w951 : Nat := 17288943670668470954
def w952 : Nat := 14987926563482226636
def w953 : Nat := 18446655747707088810
def w954 : Nat := 18374667714942725870
def w955 : Nat := 3617272455975084578
def w956 : Nat := 18446743708637331370
def w957 : Nat := 6076838332469691460
def w958 : Nat := 384218840857642240
def w959 : Nat := 1104805776520974080
def w960 : Nat := 67834369891434240
def w961 : Nat := 18442520853841248000
def w962 : Nat := 1152920405363654400
def w963 : Nat := 1081144286285725440
def w964 : Nat := 1081127793611304960
def w965 : Nat := 18379190014858756080
def w966 : Nat := 4223155443794160
def w967 : Nat := 17293839065803656960
def w968 : Nat := 6129774096462992656
def w969 : Nat := 18374951397532692720
def w970 : Nat := 6124983799177564240
def w971 : Nat := 6144128444105249860
def w972 : Nat := 14757448241684217084
def w973 : Nat := 264913582878960
def w974 : Nat := 72041032660807920
def w975 : Nat := 12321843060026637050
def w976 : Nat := 12610265876550167040
def w977 : Nat := 5764700982864794880
def w978 : Nat := 12317251447928367854
def w979 : Nat := 17298325073246027520
def w980 : Nat := 6072071949562172740
def w981 : Nat := 17365879067672313600
def w982 : Nat := 13889382505682894796
def w983 : Nat := 13889365961468866752
def w984 : Nat := 17294087486712115440
def w985 : Nat := 12682042725772536490
def w986 : Nat := 12317044739742297838
def w987 : Nat := 14411298908615424
def w988 : Nat := 12659247667880046254
def w989 : Nat := 18389097782858429184
def w990 : Nat := 67818908009165040
def w991 : Nat := 3472275519669534768
def w992 : Nat := 3472331594762564400
def w993 : Nat := 17361640450346250240
def w994 : Nat := 12321848213987393450
def w995 : Nat := 24018831514359040
def w996 : Nat := 14771806557876256716
def w997 : Nat := 67817877217013760
def w998 : Nat := 17293823603921387760
def w999 : Nat := 14974415764596969420
def w1000 : Nat := 57645195634461696
def w1001 : Nat := 14699750063333179596
def w1002 : Nat := 17365880098464464880
def w1003 : Nat := 4238617326063360
def w1004 : Nat := 5859553995589243216
def w1005 : Nat := 17361657973812822000
def w1006 : Nat := 67553994426286080
def w1007 : Nat := 14757170958595522764
def w1008 : Nat := 17294103979386535920
def w1009 : Nat := 4502500116791040
def w1010 : Nat := 11596945652234363040
def w1011 : Nat := 3473172721158008880
def w1012 : Nat := 15910334424748448988
def w1013 : Nat := 12681855078651330560
def w1014 : Nat := 1085102571096313610
def w1015 : Nat := 1013043894709849614
def w1016 : Nat := 18374967151472738116
def w1017 : Nat := 13546546207307792384
def w1018 : Nat := 6849693559848632320
def w1019 : Nat := 3617290116880609842
def w1020 : Nat := 10145638595844410508
def w1021 : Nat := 18374967203012345680
def w1022 : Nat := 14714329587520883916
def w1023 : Nat := 18302908165848628736
def w1024 : Nat := 18446462594437808126
def w1025 : Nat := 17366145149486297344
def w1026 : Nat := 18446478056320077326
def w1027 : Nat := 4785074605195264
def w1028 : Nat := 66991044472733696
def w1029 : Nat := 18446463625229959406
def w1030 : Nat := 1085101488764554766
def w1031 : Nat := 18374948167717285376
def w1032 : Nat := 1229781834440708112
def w1033 : Nat := 17289300204493729518
def w1034 : Nat := 18393826782370594816
def w1035 : Nat := 280667522924356
def w1036 : Nat := 4971692514797879296
def w1037 : Nat := 18446537661876225092
def w1038 : Nat := 13513256877861419912
def w1039 : Nat := 13527611517561453312
def w1040 : Nat := 18446738554676574970
def w1041 : Nat := 18157101903085501434
def w1042 : Nat := 361699760383788036
def w1043 : Nat := 18157382278550649594
def w1044 : Nat := 1407374883880960
def w1045 : Nat := 3689347710935314994
def w1046 : Nat := 71777192819753210
def w1047 : Nat := 18376374234298842880
def w1048 : Nat := 18445331179792694010
def w1049 : Nat := 361700842715546880
def w1050 : Nat := 18085048707077308410
def w1051 : Nat := 18397204482091909120
def w1052 : Nat := 280719062531920
def w1053 : Nat := 71776462675312720
def w1054 : Nat := 17555862178641408930
def w1055 : Nat := 14738254668489084040
def w1056 : Nat := 18446462895085518916
def w1057 : Nat := 17578380520380888050
def w1058 : Nat := 3684507446000353280
def w1059 : Nat := 14761955157027389440
def w1060 : Nat := 3684788551609941930
def w1061 : Nat := 18422762114489437320
def w1062 : Nat := 23925665083752516
def w1063 : Nat := 18422818627669131246
def w1064 : Nat := 18422593451123684130
def w1065 : Nat := 1083678660588339200
def w1066 : Nat := 18446479138651836170
def w1067 : Nat := 18422801799987261600
def w1068 : Nat := 23925716623360080
def w1069 : Nat := 18445320141726740720
def w1070 : Nat := 3689348741727466274
def w1071 : Nat := 14757170374479970372
def w1072 : Nat := 17361658016762494970
def w1073 : Nat := 14762180333572836556
def w1074 : Nat := 270411141019120
def w1075 : Nat := 17361646978696541680
def w1076 : Nat := 12321717518132545740
def w1077 : Nat := 6125139362893061580
def w1078 : Nat := 12321744061030441200
def w1079 : Nat := 217019414707634690
def w1080 : Nat := 17510262536618963712
def w1081 : Nat := 3674974680185315840
def w1082 : Nat := 3675217672255110912
def w1083 : Nat := 3675068138673698560
def w1084 : Nat := 1080874905936857600
def w1085 : Nat := 13475050463695011584
def w1086 : Nat := 940421143088401420
def w1087 : Nat := 62206846040867020
def w1088 : Nat := 3544667365259161648
def w1089 : Nat := 17723336826295808240
def w1090 : Nat := 68962400102318320
def w1091 : Nat := 360287970273525760
def w1092 : Nat := 18398892232440938240
def w1093 : Nat := 3679778446488187648
def w1094 : Nat := 1082287778378878720
def w1095 : Nat := 17207409531920646092
def w1096 : Nat := 18082233914359873520
def w1097 : Nat := 4923841768745926656
def w1098 : Nat := 12295108391841366000
def w1099 : Nat := 6869413300897386240
def w1100 : Nat := 13906834177581318144
def w1101 : Nat := 18446531872260308736
def w1102 : Nat := 71776943711649984
def w1103 : Nat := 844424930328576
def w1104 : Nat := 71777201409687804
def w1105 : Nat := 18375811284345290496
def w1106 : Nat := 18445896337359437052
def w1107 : Nat := 18378064183671128064
def w1108 : Nat := 18134583561346022314
def w1109 : Nat := 936467247734390784
def w1110 : Nat := 18446475848706886668
def w1111 : Nat := 18388197282835070976
def w1112 : Nat := 280581623578416
def w1113 : Nat := 58265320192671744
def w1114 : Nat := 71776325236359216
def w1115 : Nat := 3459044890090995456
def w1116 : Nat := 18388250265551646768
def w1117 : Nat := 18446725016939654826
def w1118 : Nat := 3746769490960921344
def w1119 : Nat := 14771749606609898496
def w1120 : Nat := 14355429974016048
def w1121 : Nat := 18445883091680293104
def w1122 : Nat := 17361658025352429564
def w1123 : Nat := 18446650542206724846
def w1124 : Nat := 18446463479201071308
def w1125 : Nat := 13522620834281816064
def w1126 : Nat := 268212117763056
def w1127 : Nat := 868913253308104704
def w1128 : Nat := 17577814263302516976
def w1129 : Nat := 6148839559373590784
def w1130 : Nat := 18446518678120772352
def w1131 : Nat := 1085089334007104256
def w1132 : Nat := 17361644779673285616
def w1133 : Nat := 14771737443262513392
def w1134 : Nat := 4543906625191097088
def w1135 : Nat := 13522901939891404714
def w1136 : Nat := 3689572896070696704
def w1137 : Nat := 56281251459888
def w1138 : Nat := 1080877104960113664
def w1139 : Nat := 18446691078108073932
def w1140 : Nat := 12659529142856822446
def w1141 : Nat := 72001295623376076
def w1142 : Nat := 18442518586098515184
def w1143 : Nat := 18422799643913678506
def w1144 : Nat := 18446740762289765628
def w1145 : Nat := 68399450148765936
def w1146 : Nat := 18158794077250846464
def w1147 : Nat := 18442241509168251120
def w1148 : Nat := 3689348801857008432
def w1149 : Nat := 14757170133961801740
def w1150 : Nat := 18446463633819894000
def w1151 : Nat := 14973568041131756748
def w1152 : Nat := 12297834880031174570
def w1153 : Nat := 1085366410937368320
def w1154 : Nat := 17361656943020670720
def w1155 : Nat := 18432385332315749580
def w1156 : Nat := 18422812838053214890
def w1157 : Nat := 14771750688941657340
def w1158 : Nat := 3675837796813320960
def w1159 : Nat := 19215357269263428
def w1160 : Nat := 3684544975424594466
def w1161 : Nat := 1083689698654292490
def w1162 : Nat := 13527612247705893802
def w1163 : Nat := 17578661986767729648
def w1164 : Nat := 17361377598347673840
def w1165 : Nat := 93458488382720
def w1166 : Nat := 12250071364765024000
def w1167 : Nat := 18446674533894045888
def w1168 : Nat := 18446515585744318512
def w1169 : Nat := 18446686903399861248
def w1170 : Nat := 56075093029632
def w1171 : Nat := 12297904441321516782
def w1172 : Nat := 18446726485818470400
def w1173 : Nat := 16492674420480
def w1174 : Nat := 14757394382794312704
def w1175 : Nat := 18446744069414584320

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,14,1,5,3,2,17,12,13,8,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 179583775372345982
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(71777214294589695,5,[0,1,2],false),(12297829382473034410,4,[1,2,3],true),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(3,1,2),(3,3,0)]),(0,[(2,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,2,3,4,5,6,9],[0,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,512]
def s3_QM : List Nat := [1,128,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 11 11 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,1,0,3,7,11,12,15,5,13,14,16,17,19,8,21],[4,20,10,9,25,18,6,30,27,22,37,38,31]]
def s3_d_2 : List (List Nat) := [[w8,w7,w0],[w9,w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w7,w0,w10,w11],[w8,w0,w3,w2],[w3,w4,w2,w12],[w8,w7,w3,w4],[w13,w3,w10,w11],[w14,w3,w10,w11],[w8,w3,w15,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 3 [24805]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 7 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w3,w4,w16,w2,w11],[w7,w0,w4,w2,w11],[w0,w3,w2,w10,w11],[w3,w4,w17,w2,w11],[w18,w3,w4,w2,w11],[w7,w3,w4,w10,w11],[w7,w19,w3,w4,w11],[w13,w3,w4,w2,w11],[w3,w15,w10,w11],[w20,w3,w4,w2,w11],[w8,w3,w4,w2,w10],[w8,w3,w4,w2],[w6,w3,w4,w2,w11],[w6,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 7) (nx := s3_x_3) (decHints s3_P 32 [8102438693445718099,5431818455609487536,951269931]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 14 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w3,w4,w2,w11],[w7,w3,w4,w2,w11],[w3,w15,w4,w2,w11],[w3,w4,w2,w10,w11],[w21,w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 14) (nx := s3_x_4) (decHints s3_P 107 [1234086503944031760,1187262758962946320,1948794067964037153,2358517372923089032,1635015282990787376,16429206268375937047,63332070353224224,2018184045189401851,8073440]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 5 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 5) (nx := s3_x_5) (decHints s3_P 16 [8832088928647453461,385643]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 2015954544226868218
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s4_QM : List Nat := [1,4,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [45024]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 2305315235579174910
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s5_QM : List Nat := [1,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 12 4 16 18764998447377 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [49120]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3386195639074172670
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s6_QM : List Nat := [1,256,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,3,1]]
def s6_d_3 : List (List Nat) := [[w4,w1,w2,w11],[w3,w4,w22,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 16927037485566454504
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [992]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12172289627275438316
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 264027556895392682
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,256,512]
def s9_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12316407014408104684
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 89983679450820526
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,7,[4,1,3,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (217020518514230019,5,[0,3,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (18446462603027742720,5,[3,1,2,0],true) := mkSlice (w := 16) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (6148820867675914240,4,[1,2,3],true) := mkSlice (w := 16) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SliceProp true s12_R s12_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SliceProp true s12_R s12_T (1229782938247303441,3,[4,3,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,7,[4,1,3,2],false),(3689348814741910323,6,[0,2,4,3],false),(1085102592571150095,6,[0,1,3,4],false),(361700864190383365,5,[1,3,4],false),(217020518514230019,5,[0,3,4],false),(71777214294589695,5,[0,4,1,2],false),(18446462603027742720,5,[3,1,2,0],true),(6148820867675914240,4,[1,2,3],true),(14757395258967641292,4,[4,2,3,0],true),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(67555025218437360,3,[0,4,1],false),(3674993371882992384,3,[4,2,0],true),(3472328296227680304,3,[0,4,3],false),(23925738098196565,3,[4,1,2],false),(1229782938247303441,3,[4,3,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(4,[(1,0,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(5,[(1,0,1)]),(3,[(1,0,1)]),(3,[(0,0,1)]),(0,[(0,0,1)]),(3,[(0,0,2)]),(0,[(1,1,2),(2,0,1)]),(0,[(0,0,1),(1,1,2)]),(0,[(0,0,1),(1,1,2),(2,0,2)]),(3,[(2,0,2)]),(0,[(1,1,2),(2,4,3)]),(1,[(0,2,3)]),(0,[(1,1,2),(2,0,2)]),(0,[(1,1,2),(0,0,2)]),(0,[(1,1,2),(0,4,0)]),(0,[(1,1,2),(3,4,0)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(2,1,2),(2,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(2,0,1)]),(0,[(1,1,3),(3,4,0)]),(4,[(0,0,2),(1,0,2)]),(4,[(0,0,2)]),(4,[(3,0,2)]),(0,[(2,1,3),(3,4,0)]),(1,[(3,0,3),(3,4,2)]),(4,[(2,0,2)]),(1,[(3,0,3)]),(0,[(0,0,1),(2,0,2)]),(0,[(2,0,2)]),(2,[(3,2,3)]),(3,[(3,1,2)]),(4,[(3,1,2)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(4,[(3,0,1)]),(3,[(3,0,1)]),(5,[(0,2,3)]),(3,[(3,1,2),(1,3,0)]),(4,[(0,0,1)]),(0,[(0,1,2),(1,1,2)]),(3,[(0,0,1),(1,0,1)]),(4,[(3,0,2),(3,3,1)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(3,[(2,0,2),(1,3,1)]),(3,[(2,0,2),(3,3,1)]),(1,[(3,1,3),(1,4,0)]),(4,[(2,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2),(3,3,0)]),(3,[(2,1,2)]),(3,[(3,1,2),(3,3,0)]),(4,[(3,1,2),(3,3,0)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,1,2),(3,4,0)]),(0,[(3,1,2),(3,4,0)]),(0,[(0,0,1),(1,4,2)]),(0,[(2,0,1),(1,4,3)]),(0,[(2,0,1),(2,1,3)]),(4,[(1,1,2)]),(0,[(2,0,1),(1,1,3)]),(3,[(1,0,2)]),(0,[(2,0,3),(2,0,1)]),(4,[(1,0,1)]),(4,[(0,0,1),(1,0,1)]),(0,[(0,1,2),(3,4,0)]),(0,[(2,0,2),(3,1,2)]),(4,[(3,1,2),(1,3,0)]),(3,[(2,0,1),(3,3,2)]),(4,[(3,0,1),(1,3,2)]),(3,[(3,0,1),(1,3,2)]),(4,[(3,0,1),(3,3,2)]),(3,[(3,0,1),(3,3,2)]),(4,[(2,0,2),(1,3,1)]),(4,[(2,0,2),(3,3,1)]),(3,[(3,0,2)]),(3,[(3,0,2),(1,3,1)]),(0,[(0,0,2),(1,4,1)]),(4,[(2,1,2),(1,3,0)]),(3,[(2,1,2),(1,3,0)]),(4,[(2,1,2),(3,3,0)]),(0,[(2,0,2),(1,4,1)]),(2,[(0,2,3),(1,2,3)]),(0,[(2,0,1),(0,0,2),(1,1,2)]),(4,[(3,0,2),(1,3,1)]),(4,[(0,1,2),(1,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,7,8,9,10,11,13,15,16,17,18,19,20,21,24],[0,4,6,12,14,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,128,256,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576,2097152,16777216]
def s12_QM : List Nat := [1,16,64,4096,16384,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 107 107 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[5,4,7,1,6,8,3,10,2,12,11,0,9,15,51,14],[53,13,54,68,19,29,16,52,20,50,18,49,43,69,32,47],[88,37,80,28,38,31,33,57,17,55,30,71,35,76,58,36],[25,45,74,24,22,75,100,23,79,48,56,90,84,1776,26,39],[2553,98,44,34,108,109,111,59,163,67,87,107,132,138,141,110],[119,227,86,460,102,78,367,118,120,131,181,103,258,588,116,121],[123,126,137,140,183,251,256,304,368,21,82,1508,1509,1934,112,113],[117,125,127,128,133,134,139,142,182,200,283,308,342,349,492,594],[753,1503,114,122,129,135,136,143,27,164,180,184,192,222,280,394],[525,527,638,668,1668,115,124,144,40,147,156,175,193,216,242,244],[263,278,281,317,341,343,364,453,472,490,524,542,543,568,571,584],[761,1504,130,92,145,148,150,153,154,167,177,190,73,195,204,221],[226,228,229,231,232,233,240,241,243,259,264,267,284,292,300,302],[303,322,335,359,363,391,416,417,483,491,495,497,502,509,532,534],[535,538,541,554,555,558,559,564,570,583,585,673,683,688,906,921],[937,1935,1982,1994,2122,2317,2479,2583,104,146,149,152,165,173,174,176],[178,179,191,194,197,201,206,208,223,224,234]]
def s12_d_2 : List (List Nat) := [[w23,w24,w25],[w26,w23,w27],[w28,w29,w27],[w29,w30,w25],[w28,w31,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 5 = s12_d_2.length := rfl
def s12_d_3_0 : List (List Nat) := [[w33,w34,w35,w36],[w2,w37,w38,w36],[w39,w40,w41,w36],[w42,w40,w35,w36],[w1,w41,w25,w43],[w44,w45,w41,w46],[w47,w48,w2,w38],[w42,w49,w3,w35],[w50,w40,w38,w46],[w28,w42,w3,w32],[w51,w52,w38,w46],[w53,w54,w38,w55],[w23,w24,w11,w46],[w23,w27,w25,w36],[w23,w56,w11,w46],[w26,w23,w4,w46],[w23,w4,w57,w46],[w29,w27,w11,w46],[w47,w28,w23,w27],[w58,w23,w30,w11],[w29,w30,w11,w46],[w47,w23,w30,w25],[w58,w28,w23,w4],[w29,w4,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3_0 : LevelN true s12_T 3 s12_d_3_0 := levelStep_fast (nl := 5) (nx := s12_x_2) (decHints s12_P 11 [18018780033505685535,2234335305240547216,4]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_d_3_1 : List (List Nat) := [[w28,w29,w4,w46],[w42,w24,w3,w25],[w26,w42,w3,w27],[w59,w38,w46,w60],[w61,w62,w2,w11],[w28,w62,w2,w63],[w21,w34,w64,w35],[w42,w27,w65,w25],[w42,w66,w11,w46],[w67,w42,w30,w25],[w50,w30,w3,w25],[w42,w30,w68,w25],[w42,w69,w11,w35],[w28,w31,w70,w46],[w28,w42,w68,w32],[w71,w70,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3_1 : LevelN true s12_T 3 s12_d_3_1 := levelStep_fast (nl := 5) (nx := s12_x_2) (decHints s12_P 3 [47507896847]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_d_3 : List (List Nat) := (s12_d_3_0 ++ s12_d_3_1)
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := (LevelN_append s12_l_3_0 s12_l_3_1)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 40 = s12_d_3.length := by decide +kernel
def s12_d_4_0 : List (List Nat) := [[w2,w72,w11,w38,w36],[w2,w73,w11,w35,w36],[w33,w34,w38,w46,w36],[w33,w2,w11,w35,w36],[w2,w59,w38,w46,w36],[w74,w2,w38,w46,w36],[w49,w2,w38,w46,w36],[w75,w2,w38,w46,w36],[w40,w41,w38,w46,w36],[w42,w40,w38,w46,w36],[w40,w2,w35,w38,w36],[w39,w40,w2,w38,w36],[w76,w2,w25,w38,w36],[w1,w2,w11,w77,w36],[w78,w2,w79,w38,w46],[w52,w2,w38,w46,w36],[w1,w2,w35,w80,w36],[w1,w2,w38,w55,w36],[w1,w2,w38,w81,w46],[w1,w2,w82,w38,w46],[w34,w1,w2,w35,w36],[w1,w41,w11,w35,w36],[w39,w1,w41,w11,w36],[w1,w41,w11,w83,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 11 [4754129506699178015,724800208480826399]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w84,w1,w41,w11,w46],[w42,w1,w11,w35,w36],[w45,w2,w38,w46,w36],[w85,w2,w38,w46,w36],[w86,w1,w2,w11,w35],[w87,w4,w2,w72,w11],[w4,w2,w37,w11,w36],[w4,w76,w88,w2,w11],[w89,w4,w88,w2,w11],[w78,w2,w11,w90,w46],[w89,w28,w44,w4,w2],[w28,w42,w3,w4,w76],[w28,w3,w4,w2,w77],[w89,w28,w42,w3,w4],[w1,w41,w11,w46,w43],[w1,w2,w25,w38,w43],[w44,w1,w41,w25,w46],[w28,w44,w1,w41,w46],[w44,w45,w2,w38,w46],[w28,w44,w1,w2,w35],[w28,w3,w2,w72,w38],[w3,w2,w91,w38,w46],[w33,w34,w3,w35,w46],[w92,w33,w34,w3,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 10 [3742749741764547615,1023537983]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := [[w3,w2,w37,w38,w46],[w93,w3,w2,w38,w46],[w3,w48,w2,w38,w46],[w47,w74,w2,w38,w46],[w49,w94,w2,w38,w46],[w49,w68,w2,w38,w46],[w3,w95,w2,w38,w46],[w47,w49,w2,w38,w46],[w49,w3,w41,w38,w46],[w42,w49,w3,w38,w46],[w49,w3,w2,w35,w38],[w39,w49,w3,w2,w38],[w39,w3,w40,w41,w46],[w47,w42,w40,w38,w46],[w42,w3,w40,w35,w46],[w40,w2,w38,w96,w46],[w28,w76,w78,w2,w38],[w97,w3,w41,w11,w46],[w28,w97,w3,w2,w38],[w3,w76,w2,w98,w38],[w28,w3,w76,w41,w38],[w42,w3,w32,w11,w46],[w28,w42,w3,w76,w38],[w99,w76,w2,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 17 [16361001575482591503,1006360405640011675,3419626433846841315,13043]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_3 : List (List Nat) := [[w28,w99,w76,w2,w38],[w28,w3,w1,w2,w77],[w3,w100,w2,w38,w46],[w101,w3,w2,w38,w55],[w102,w1,w38,w80,w46],[w103,w3,w2,w38,w46],[w42,w3,w52,w38,w46],[w51,w1,w38,w80,w46],[w3,w45,w41,w38,w46],[w1,w41,w11,w96,w46],[w42,w3,w45,w38,w46],[w28,w42,w3,w104,w46],[w28,w42,w3,w1,w35],[w99,w1,w2,w11,w35],[w99,w45,w2,w38,w46],[w105,w99,w76,w2,w11],[w106,w3,w27,w25,w46],[w107,w3,w2,w11,w46],[w106,w30,w3,w25,w46],[w28,w106,w30,w3,w46],[w99,w4,w2,w72,w11],[w28,w108,w3,w4,w2],[w28,w106,w3,w4,w76],[w28,w3,w4,w2,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_3 : LevelN true s12_T 4 s12_d_4_3 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 7 [17523281839882458102,50]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_4 : List (List Nat) := [[w89,w28,w106,w3,w4],[w110,w3,w4,w111,w46],[w106,w4,w65,w11,w46],[w3,w4,w112,w2,w113],[w114,w99,w4,w2,w46],[w28,w102,w4,w76,w2],[w28,w3,w115,w76,w2],[w116,w4,w76,w2,w11],[w28,w3,w4,w2,w117],[w89,w28,w118,w4,w2],[w89,w28,w119,w3,w2],[w89,w4,w2,w64,w11],[w102,w4,w52,w11,w46],[w3,w120,w2,w11,w46],[w121,w3,w4,w2,w46],[w42,w3,w122,w25,w38],[w42,w3,w122,w11,w35],[w123,w3,w122,w2,w25],[w21,w54,w11,w35,w36],[w4,w54,w35,w80,w36],[w4,w54,w38,w55,w36],[w124,w4,w54,w55,w36],[w125,w4,w54,w11,w55],[w126,w53,w54,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_4 : LevelN true s12_T 4 s12_d_4_4 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 0 []) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_5 : List (List Nat) := [[w28,w23,w3,w4,w46],[w53,w54,w38,w80,w46],[w30,w3,w54,w38,w55],[w53,w4,w54,w11,w55],[w28,w118,w4,w54,w55],[w99,w4,w54,w11,w55],[w118,w127,w2,w11,w46],[w128,w99,w4,w2,w46],[w99,w129,w54,w11,w46],[w99,w130,w54,w11,w46],[w131,w3,w4,w2,w46],[w132,w3,w133,w2,w46],[w28,w3,w134,w133,w2],[w135,w99,w4,w11,w55],[w136,w99,w4,w80,w46],[w135,w137,w4,w11,w55],[w135,w3,w138,w11,w55],[w139,w137,w4,w11,w46],[w30,w62,w2,w11,w140],[w141,w30,w62,w2,w11],[w62,w142,w2,w11,w46],[w42,w30,w3,w11,w140],[w141,w42,w30,w3,w11],[w141,w30,w143,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_5 : LevelN true s12_T 4 s12_d_4_5 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 2 [60447]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_6 : List (List Nat) := [[w106,w30,w3,w11,w140],[w141,w106,w30,w3,w11],[w144,w30,w3,w2,w11],[w30,w3,w2,w11,w145],[w3,w142,w2,w11,w146],[w118,w142,w2,w11,w46],[w147,w142,w2,w11,w46],[w99,w4,w148,w11,w46],[w99,w149,w2,w11,w46],[w23,w4,w11,w150,w36],[w151,w78,w2,w11,w150],[w23,w3,w27,w11,w150],[w23,w99,w4,w11,w46],[w23,w3,w152,w27,w11],[w151,w2,w153,w11,w46],[w23,w27,w11,w46,w36],[w27,w151,w2,w25,w36],[w23,w30,w11,w46,w36],[w23,w154,w11,w46,w36],[w23,w155,w11,w46,w36],[w23,w4,w11,w46,w156],[w23,w4,w157,w11,w46],[w23,w4,w25,w46,w36],[w28,w23,w4,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_6 : LevelN true s12_T 4 s12_d_4_6 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 9 [17514448363642287391,5701652782914]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_7 : List (List Nat) := [[w23,w4,w79,w46,w36],[w158,w23,w4,w46,w36],[w4,w159,w11,w46,w36],[w4,w148,w11,w46,w36],[w62,w160,w2,w11,w46],[w161,w62,w2,w11,w46],[w28,w62,w151,w2,w46],[w23,w151,w78,w11,w46],[w151,w78,w2,w25,w46],[w28,w151,w78,w2,w46],[w47,w23,w27,w11,w46],[w23,w3,w27,w25,w46],[w28,w23,w3,w27,w46],[w23,w30,w51,w11,w46],[w23,w30,w162,w11,w46],[w47,w23,w30,w11,w46],[w23,w30,w3,w25,w46],[w28,w23,w30,w3,w46],[w23,w4,w11,w96,w46],[w51,w4,w163,w11,w46],[w58,w23,w4,w11,w46],[w28,w23,w51,w4,w46],[w164,w23,w3,w4,w46],[w23,w4,w65,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_7 : LevelN true s12_T 4 s12_d_4_7 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 20 [2261919923623473846,9508540771174671357,10733819382325950527,2383]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_8 : List (List Nat) := [[w47,w23,w4,w25,w46],[w28,w23,w99,w4,w46],[w28,w23,w68,w4,w46],[w28,w23,w162,w4,w46],[w47,w28,w23,w4,w46],[w47,w4,w159,w11,w46],[w165,w2,w11,w46,w36],[w149,w2,w11,w46,w36],[w166,w78,w2,w11,w46],[w167,w62,w2,w11,w46],[w78,w2,w11,w38,w150],[w42,w3,w27,w11,w150],[w99,w4,w159,w11,w46],[w99,w165,w2,w11,w46],[w168,w3,w2,w11,w46],[w42,w3,w152,w27,w11],[w4,w169,w2,w25,w36],[w170,w62,w2,w11,w46],[w171,w68,w4,w172,w46],[w62,w2,w11,w35,w36],[w62,w2,w11,w83,w46],[w21,w34,w3,w35,w36],[w21,w34,w3,w83,w46],[w44,w27,w2,w25,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_8 : LevelN true s12_T 4 s12_d_4_8 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 7 [18311500811660883839,200547]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_9 : List (List Nat) := [[w42,w24,w3,w11,w46],[w42,w3,w27,w25,w36],[w42,w3,w27,w79,w46],[w42,w3,w56,w11,w46],[w42,w30,w3,w79,w46],[w158,w42,w30,w3,w46],[w42,w3,w154,w79,w46],[w42,w155,w3,w79,w46],[w158,w42,w155,w3,w46],[w155,w3,w2,w38,w55],[w42,w155,w3,w25,w46],[w28,w42,w155,w3,w46],[w42,w4,w65,w11,w46],[w26,w42,w3,w4,w46],[w42,w3,w4,w57,w46],[w3,w173,w2,w11,w55],[w158,w3,w2,w174,w46],[w158,w3,w2,w175,w46],[w176,w62,w2,w11,w35],[w21,w34,w176,w3,w35],[w42,w176,w3,w27,w25],[w34,w4,w64,w177,w46],[w34,w3,w178,w177,w46],[w179,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_9 : LevelN true s12_T 4 s12_d_4_9 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 4 [162698714280223]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_10 : List (List Nat) := [[w3,w180,w2,w181,w46],[w3,w180,w2,w182,w46],[w183,w3,w180,w2,w46],[w99,w184,w2,w177,w46],[w99,w4,w185,w177,w46],[w186,w3,w4,w2,w46],[w187,w184,w2,w177,w46],[w187,w4,w185,w177,w46],[w3,w188,w4,w2,w46],[w34,w3,w189,w190,w46],[w34,w191,w3,w11,w46],[w192,w34,w3,w46],[w3,w180,w2,w193,w46],[w194,w3,w4,w193,w46],[w195,w3,w4,w2,w46],[w3,w196,w4,w2,w46],[w3,w197,w180,w2,w46],[w198,w99,w2,w11,w46],[w28,w42,w3,w10,w35],[w99,w2,w10,w11,w35],[w42,w30,w3,w25,w46],[w28,w42,w30,w3,w46],[w199,w68,w4,w2,w46],[w28,w3,w200,w2,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_10 : LevelN true s12_T 4 s12_d_4_10 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 4 [10042685]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_11 : List (List Nat) := [[w3,w201,w2,w11,w38],[w202,w62,w2,w11,w46],[w4,w59,w11,w46,w60],[w62,w59,w38,w46],[w30,w62,w59,w11,w46],[w203,w62,w2,w38,w46],[w204,w2,w38,w46,w60],[w62,w205,w2,w11,w46],[w106,w30,w62,w11,w46],[w30,w62,w2,w11,w206],[w207,w30,w62,w2,w11],[w62,w2,w208,w38,w46],[w30,w62,w2,w11,w209],[w28,w62,w4,w2,w209],[w167,w62,w2,w11,w209],[w210,w211,w4,w2,w11],[w30,w62,w211,w2,w11],[w211,w212,w4,w2,w11],[w161,w62,w211,w2,w11],[w210,w28,w213,w4,w2],[w214,w62,w2,w11,w46],[w215,w4,w2,w11,w46],[w28,w200,w62,w2,w38],[w92,w200,w62,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_11 : LevelN true s12_T 4 s12_d_4_11 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 9 [4583187719542252534,34810]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_12 : List (List Nat) := [[w30,w200,w216,w2,w11],[w200,w62,w2,w11,w217],[w218,w200,w62,w2,w11],[w62,w2,w11,w35,w60],[w62,w2,w11,w219,w46],[w30,w62,w220,w11,w46],[w30,w62,w2,w221,w46],[w30,w62,w2,w222,w46],[w62,w2,w11,w63,w46],[w210,w28,w62,w2,w38],[w210,w92,w62,w2,w11],[w210,w62,w2,w11,w217],[w210,w218,w62,w2,w11],[w210,w212,w4,w2,w11],[w223,w62,w2,w11,w35],[w62,w2,w11,w38,w224],[w62,w201,w2,w11,w38],[w42,w62,w11,w35,w46],[w225,w2,w38,w46],[w62,w2,w25,w217,w46],[w30,w226,w2,w11,w46],[w30,w62,w172,w11,w46],[w194,w30,w62,w11,w46],[w30,w212,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_12 : LevelN true s12_T 4 s12_d_4_12 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 14 [70456382906657359,2694598781278335]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_13 : List (List Nat) := [[w30,w225,w2,w11,w46],[w218,w62,w2,w25,w46],[w227,w62,w4,w2,w46],[w28,w62,w180,w2,w46],[w202,w212,w2,w11,w46],[w42,w3,w228,w11,w46],[w42,w3,w229,w11,w35],[w3,w230,w229,w38,w46],[w231,w3,w4,w2,w46],[w34,w44,w3,w232,w46],[w39,w34,w3,w232,w46],[w3,w51,w232,w11,w46],[w21,w34,w3,w35,w233],[w21,w34,w64,w38,w46],[w21,w34,w3,w98,w35],[w34,w234,w126,w3,w46],[w235,w3,w236,w2,w46],[w30,w237,w2,w11,w46],[w235,w34,w30,w3,w46],[w34,w30,w238,w3,w46],[w192,w3,w236,w2,w46],[w192,w34,w30,w3,w46],[w42,w4,w64,w11,w46],[w239,w4,w148,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_13 : LevelN true s12_T 4 s12_d_4_13 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 4 [40583507773]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_14 : List (List Nat) := [[w3,w240,w2,w11,w38],[w241,w68,w2,w38,w46],[w42,w242,w3,w11,w46],[w241,w3,w2,w243,w38],[w42,w241,w3,w11,w35],[w244,w3,w2,w11,w245],[w244,w3,w240,w2,w11],[w246,w3,w4,w25,w46],[w110,w3,w4,w41,w46],[w44,w3,w112,w41,w11],[w78,w2,w11,w38,w43],[w247,w3,w4,w11,w46],[w3,w4,w41,w25,w43],[w42,w3,w248,w27,w11],[w42,w3,w248,w4,w25],[w44,w53,w41,w11,w46],[w44,w53,w2,w11,w35],[w3,w249,w4,w2,w11],[w42,w3,w250,w11,w46],[w78,w251,w11,w38,w46],[w78,w251,w38,w46],[w49,w78,w2,w38,w46],[w42,w252,w78,w38,w46],[w78,w2,w253,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_14 : LevelN true s12_T 4 s12_d_4_14 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 8 [10861573218719821839,107]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_15 : List (List Nat) := [[w78,w112,w2,w11,w38],[w42,w250,w78,w11,w46],[w254,w78,w2,w38,w46],[w42,w78,w25,w38,w46],[w42,w78,w11,w35,w46],[w123,w78,w2,w25,w46],[w255,w2,w38,w46],[w42,w256,w3,w11,w46],[w42,w3,w27,w25,w257],[w42,w27,w65,w11,w46],[w67,w42,w27,w11,w46],[w42,w3,w27,w258,w25],[w42,w3,w259,w11,w46],[w28,w42,w260,w3,w27],[w50,w3,w27,w11,w46],[w42,w3,w27,w261,w46],[w47,w28,w42,w3,w27],[w42,w3,w262,w11,w46],[w3,w53,w2,w38,w55],[w42,w263,w53,w11,w46],[w42,w3,w53,w11,w35],[w30,w147,w2,w11,w46],[w3,w98,w264,w38,w46],[w28,w3,w180,w41,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_15 : LevelN true s12_T 4 s12_d_4_15 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 12 [12966461020411573433,52069397023]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_16 : List (List Nat) := [[w28,w42,w3,w180,w46],[w28,w3,w180,w2,w35],[w42,w3,w265,w11,w46],[w42,w30,w3,w11,w55],[w42,w30,w3,w35,w80],[w42,w30,w3,w38,w55],[w34,w42,w30,w3,w35],[w42,w266,w3,w11,w46],[w42,w30,w3,w267,w46],[w268,w42,w30,w3,w46],[w42,w30,w3,w25,w35],[w28,w42,w30,w3,w35],[w235,w42,w30,w3,w46],[w42,w30,w147,w11,w46],[w42,w30,w269,w11,w46],[w42,w270,w3,w11,w46],[w42,w30,w3,w271,w11],[w58,w42,w30,w3,w11],[w42,w30,w3,w25,w257],[w164,w42,w30,w3,w46],[w42,w30,w272,w11,w46],[w42,w30,w273,w11,w46],[w42,w30,w65,w11,w46],[w67,w42,w30,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_16 : LevelN true s12_T 4 s12_d_4_16 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 3 [137301627]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_17 : List (List Nat) := [[w42,w30,w3,w258,w25],[w274,w30,w3,w11,w46],[w42,w3,w275,w11,w46],[w42,w30,w260,w3,w25],[w50,w30,w3,w11,w46],[w276,w30,w3,w11,w46],[w42,w30,w3,w277,w46],[w42,w30,w3,w261,w46],[w47,w42,w30,w3,w25],[w28,w42,w30,w3,w25],[w42,w30,w99,w11,w46],[w42,w30,w68,w11,w46],[w28,w42,w30,w99,w46],[w28,w42,w30,w68,w46],[w123,w30,w3,w2,w35],[w4,w2,w64,w11,w35],[w39,w4,w2,w64,w11],[w34,w99,w4,w2,w35],[w34,w4,w2,w64,w35],[w42,w3,w4,w98,w35],[w34,w278,w4,w2,w35],[w279,w3,w4,w172,w46],[w280,w3,w4,w25,w46],[w281,w3,w4,w41,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_17 : LevelN true s12_T 4 s12_d_4_17 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 10 [17023344852381857839,160903056]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_18 : List (List Nat) := [[w227,w3,w4,w41,w46],[w99,w184,w41,w11,w46],[w4,w2,w65,w11,w35],[w39,w4,w2,w65,w11],[w4,w172,w65,w11,w46],[w67,w4,w172,w11,w46],[w28,w42,w282,w3,w46],[w42,w69,w11,w38,w46],[w42,w3,w283,w11,w35],[w28,w284,w42,w3,w35],[w42,w4,w65,w11,w35],[w39,w42,w4,w65,w11],[w42,w3,w4,w25,w285],[w42,w3,w4,w25,w286],[w42,w218,w3,w25,w46],[w281,w42,w3,w4,w46],[w42,w278,w4,w25,w46],[w42,w287,w4,w25,w46],[w28,w42,w234,w3,w35],[w42,w3,w180,w288,w46],[w3,w51,w4,w258,w25],[w28,w42,w3,w271,w4],[w58,w28,w42,w3,w4],[w42,w4,w69,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_18 : LevelN true s12_T 4 s12_d_4_18 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 3 [163904591]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_19 : List (List Nat) := [[w3,w4,w289,w11,w46],[w3,w4,w258,w25,w257],[w42,w3,w290,w25,w257],[w42,w291,w3,w25,w257],[w42,w291,w3,w292,w46],[w164,w42,w291,w3,w46],[w42,w291,w3,w25,w46],[w28,w42,w291,w3,w46],[w293,w42,w3,w4,w46],[w293,w42,w3,w4,w257],[w272,w4,w258,w11,w46],[w28,w42,w272,w4,w46],[w28,w42,w3,w294,w46],[w28,w42,w273,w4,w46],[w42,w4,w258,w65,w25],[w42,w4,w65,w25,w46],[w28,w42,w4,w65,w46],[w67,w42,w4,w258,w25],[w67,w42,w4,w25,w46],[w28,w67,w42,w4,w46],[w227,w42,w3,w4,w46],[w42,w99,w4,w25,w46],[w42,w68,w4,w25,w46],[w295,w3,w4,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_19 : LevelN true s12_T 4 s12_d_4_19 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 4 [841704731167]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_20 : List (List Nat) := [[w42,w3,w4,w25,w296],[w42,w3,w4,w297,w25],[w50,w3,w4,w25,w46],[w42,w3,w298,w25,w46],[w42,w299,w99,w4,w46],[w28,w274,w3,w4,w46],[w28,w300,w42,w3,w46],[w42,w68,w99,w4,w46],[w28,w3,w31,w4,w46],[w28,w301,w3,w4,w46],[w28,w42,w3,w70,w46],[w28,w68,w31,w4,w46],[w28,w301,w68,w4,w46],[w28,w42,w68,w70,w46],[w28,w42,w3,w302,w46],[w28,w295,w3,w4,w46],[w28,w50,w3,w4,w46],[w28,w276,w3,w4,w46],[w28,w42,w3,w298,w46],[w272,w4,w303,w11,w46],[w39,w278,w4,w2,w25],[w99,w184,w2,w11,w35],[w28,w99,w112,w2,w38],[w28,w3,w180,w2,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_20 : LevelN true s12_T 4 s12_d_4_20 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 5 [684483356103209759]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_21 : List (List Nat) := [[w99,w4,w305,w11,w46],[w4,w88,w148,w11,w46],[w149,w88,w2,w11,w46],[w306,w88,w2,w11,w46],[w151,w78,w112,w2,w11],[w99,w4,w307,w11,w46],[w308,w184,w2,w11,w46],[w308,w4,w307,w11,w46],[w309,w3,w265,w2,w46],[w30,w310,w2,w11,w46],[w30,w278,w2,w288,w46],[w30,w3,w172,w288,w46],[w311,w278,w2,w11,w46],[w311,w3,w172,w11,w46],[w312,w3,w4,w2,w46],[w313,w3,w4,w2,w46],[w4,w264,w64,w11,w46],[w30,w314,w2,w11,w46],[w3,w265,w189,w2,w46],[w315,w184,w2,w11,w46],[w316,w3,w317,w11,w46],[w316,w3,w318,w11,w46],[w3,w319,w4,w2,w11],[w4,w2,w64,w11,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_21 : LevelN true s12_T 4 s12_d_4_21 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 1 [61]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_22 : List (List Nat) := [[w320,w4,w2,w64,w11],[w3,w321,w2,w11,w55],[w3,w2,w174,w55,w46],[w227,w3,w4,w2,w55],[w28,w3,w180,w2,w55],[w99,w4,w185,w11,w55],[w322,w99,w4,w11,w55],[w28,w3,w317,w2,w55],[w3,w323,w2,w11,w55],[w324,w3,w323,w2,w11],[w324,w3,w317,w2,w11],[w320,w137,w317,w2,w11],[w320,w3,w323,w2,w11],[w137,w317,w2,w11,w46],[w147,w317,w2,w11,w46],[w325,w3,w129,w11,w46],[w99,w326,w2,w11,w46],[w4,w172,w64,w11,w46],[w138,w2,w64,w11,w46],[w327,w4,w2,w64,w11],[w4,w148,w64,w11,w46],[w149,w2,w64,w11,w46],[w328,w4,w172,w11,w46],[w227,w4,w2,w329,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_22 : LevelN true s12_T 4 s12_d_4_22 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 0 []) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_23 : List (List Nat) := [[w330,w180,w329,w11,w46],[w331,w3,w332,w11,w46],[w331,w4,w333,w11,w46],[w331,w3,w334,w11,w46],[w147,w180,w335,w11,w46],[w336,w4,w230,w11,w46],[w99,w337,w2,w11,w46],[w336,w4,w185,w11,w46],[w336,w337,w2,w11,w46],[w331,w137,w4,w11,w46],[w331,w3,w138,w11,w46],[w331,w3,w174,w11,w46],[w338,w3,w339,w11,w46],[w340,w3,w2,w174,w46],[w341,w3,w4,w2,w46],[w340,w3,w342,w2,w46],[w28,w3,w41,w174,w46],[w28,w330,w3,w174,w46],[w28,w99,w2,w174,w46],[w28,w68,w2,w174,w46],[w3,w180,w2,w343,w46],[w227,w3,w2,w344,w11],[w227,w345,w4,w2,w46],[w227,w3,w346,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_23 : LevelN true s12_T 4 s12_d_4_23 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 1 [61]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_24 : List (List Nat) := [[w227,w3,w347,w2,w46],[w227,w3,w2,w344,w46],[w227,w348,w3,w2,w46],[w28,w147,w4,w2,w46],[w28,w349,w180,w2,w46],[w28,w278,w180,w2,w46],[w28,w3,w180,w172,w46],[w28,w3,w180,w350,w46],[w3,w351,w180,w2,w46],[w28,w147,w180,w2,w46],[w28,w352,w180,w2,w46],[w28,w137,w180,w2,w46],[w28,w3,w353,w2,w46],[w28,w3,w354,w2,w46],[w28,w3,w2,w355,w46],[w28,w356,w3,w2,w46],[w227,w3,w2,w357,w11],[w227,w349,w4,w2,w46],[w227,w278,w4,w2,w46],[w227,w3,w4,w172,w46],[w227,w3,w4,w350,w46],[w227,w352,w4,w2,w46],[w227,w137,w4,w2,w46],[w227,w3,w138,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_24 : LevelN true s12_T 4 s12_d_4_24 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 0 []) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_25 : List (List Nat) := [[w227,w3,w129,w2,w46],[w227,w3,w2,w357,w46],[w227,w358,w3,w2,w46],[w28,w345,w4,w2,w46],[w28,w3,w346,w2,w46],[w28,w359,w3,w2,w46],[w68,w4,w148,w11,w46],[w99,w4,w360,w11,w46],[w361,w184,w2,w11,w46],[w361,w4,w360,w11,w46],[w99,w120,w2,w11,w46],[w99,w189,w362,w11,w46],[w363,w184,w2,w11,w46],[w99,w184,w350,w11,w46],[w99,w364,w2,w11,w46],[w365,w4,w185,w11,w46],[w365,w364,w2,w11,w46],[w99,w4,w366,w11,w46],[w367,w99,w4,w11,w46],[w99,w129,w185,w11,w46],[w368,w3,w2,w11,w46],[w47,w4,w148,w11,w46],[w368,w99,w2,w11,w46],[w99,w362,w184,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_25 : LevelN true s12_T 4 s12_d_4_25 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 2 [15677]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_26 : List (List Nat) := [[w369,w99,w4,w11,w46],[w99,w130,w185,w11,w46],[w68,w70,w172,w11,w46],[w68,w4,w360,w11,w46],[w71,w68,w4,w11,w46],[w3,w370,w371,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_26 : LevelN true s12_T 4 s12_d_4_26 := levelStep_fast (nl := 40) (nx := s12_x_3) (decHints s12_P 2 [15466175]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_d_4 : List (List Nat) := ((((s12_d_4_0 ++ (s12_d_4_1 ++ s12_d_4_2)) ++ (s12_d_4_3 ++ (s12_d_4_4 ++ s12_d_4_5))) ++ ((s12_d_4_6 ++ (s12_d_4_7 ++ s12_d_4_8)) ++ ((s12_d_4_9 ++ s12_d_4_10) ++ (s12_d_4_11 ++ s12_d_4_12)))) ++ (((s12_d_4_13 ++ (s12_d_4_14 ++ s12_d_4_15)) ++ ((s12_d_4_16 ++ s12_d_4_17) ++ (s12_d_4_18 ++ s12_d_4_19))) ++ ((s12_d_4_20 ++ (s12_d_4_21 ++ s12_d_4_22)) ++ ((s12_d_4_23 ++ s12_d_4_24) ++ (s12_d_4_25 ++ s12_d_4_26)))))
set_option maxRecDepth 16384 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_4_0 (LevelN_append s12_l_4_1 s12_l_4_2)) (LevelN_append s12_l_4_3 (LevelN_append s12_l_4_4 s12_l_4_5))) (LevelN_append (LevelN_append s12_l_4_6 (LevelN_append s12_l_4_7 s12_l_4_8)) (LevelN_append (LevelN_append s12_l_4_9 s12_l_4_10) (LevelN_append s12_l_4_11 s12_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s12_l_4_13 (LevelN_append s12_l_4_14 s12_l_4_15)) (LevelN_append (LevelN_append s12_l_4_16 s12_l_4_17) (LevelN_append s12_l_4_18 s12_l_4_19))) (LevelN_append (LevelN_append s12_l_4_20 (LevelN_append s12_l_4_21 s12_l_4_22)) (LevelN_append (LevelN_append s12_l_4_23 s12_l_4_24) (LevelN_append s12_l_4_25 s12_l_4_26)))))
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 630 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := [[w4,w40,w2,w38,w46,w36],[w42,w4,w1,w11,w46,w36],[w4,w1,w2,w11,w35,w36],[w4,w1,w2,w11,w83,w46],[w2,w73,w11,w38,w46,w36],[w33,w2,w11,w38,w46,w36],[w40,w1,w2,w38,w46,w36],[w40,w2,w38,w46,w36],[w372,w1,w2,w38,w46,w36],[w76,w1,w2,w11,w38,w36],[w76,w2,w11,w38,w46,w36],[w89,w1,w2,w11,w38,w36],[w101,w2,w11,w38,w46,w36],[w78,w2,w11,w38,w46,w36],[w1,w2,w38,w80,w46,w36],[w34,w1,w2,w38,w46,w36],[w1,w41,w11,w38,w46,w36],[w42,w1,w11,w38,w46,w36],[w1,w2,w25,w38,w46,w36],[w28,w1,w2,w38,w46,w36],[w1,w2,w79,w38,w46,w36],[w158,w1,w2,w38,w46,w36],[w1,w2,w11,w35,w38,w36],[w1,w2,w11,w35,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 84 [11599505789615565233,17994619459958686198,18041267248089242419,2998072765693902642,2503191404815695058,9581763322427587919,7131931869669830497,9507497246555773455,1784322027389712719,14501587137901211935,4347092547914406810,3155294271]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w1,w2,w11,w35,w36],[w39,w1,w2,w11,w38,w36],[w92,w1,w2,w11,w46,w36],[w1,w2,w11,w83,w38,w46],[w1,w2,w11,w83,w46,w36],[w84,w1,w2,w11,w38,w46],[w373,w1,w2,w11,w46,w36],[w1,w2,w11,w304,w46,w36],[w1,w2,w11,w374,w46,w36],[w105,w76,w2,w11,w46,w36],[w105,w101,w2,w11,w46,w36],[w1,w2,w11,w375,w46,w36],[w27,w1,w2,w25,w11,w36],[w30,w4,w76,w2,w11,w36],[w1,w2,w11,w217,w46,w36],[w30,w56,w1,w2,w11,w46],[w30,w2,w73,w11,w46,w36],[w33,w30,w2,w11,w46,w36],[w30,w76,w1,w2,w11,w36],[w1,w2,w11,w376,w46,w36],[w1,w2,w11,w377,w46,w36],[w155,w2,w73,w11,w46,w36],[w33,w155,w2,w11,w46,w36],[w155,w76,w1,w2,w11,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 36 [5725189134105049359,14270663614610525130,14270748279061345219,7210047757725262515,1673669581]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w155,w78,w1,w2,w11,w46],[w33,w4,w73,w11,w46,w36],[w89,w4,w2,w73,w11,w36],[w4,w1,w2,w72,w11,w36],[w4,w2,w72,w73,w11,w36],[w4,w2,w72,w11,w46,w36],[w4,w2,w72,w11,w36],[w378,w4,w2,w73,w11,w36],[w379,w4,w2,w11,w46,w36],[w380,w4,w2,w11,w46,w36],[w4,w2,w381,w11,w46,w36],[w4,w2,w382,w11,w46,w36],[w33,w34,w4,w11,w46,w36],[w4,w2,w59,w11,w46,w36],[w49,w4,w2,w11,w46,w36],[w75,w4,w2,w11,w46,w36],[w106,w4,w1,w11,w46,w36],[w4,w1,w2,w11,w383,w36],[w4,w1,w2,w11,w96,w46],[w4,w1,w112,w2,w11,w36],[w4,w1,w88,w2,w11,w46],[w384,w4,w76,w2,w11,w36],[w89,w384,w4,w2,w11,w36],[w4,w2,w385,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [2368614116755229987,800754238956221689,4582183583028811535,18104226356445934836,737057]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := [[w4,w112,w2,w11,w46,w36],[w4,w88,w2,w11,w46,w36],[w4,w88,w2,w11,w46],[w28,w384,w4,w2,w46,w36],[w158,w384,w4,w2,w46,w36],[w101,w4,w76,w2,w11,w36],[w4,w2,w386,w11,w46,w36],[w387,w4,w76,w2,w11,w46],[w4,w76,w2,w25,w11,w36],[w4,w2,w388,w11,w46,w36],[w4,w78,w2,w79,w11,w46],[w119,w1,w2,w11,w46,w36],[w4,w52,w2,w11,w46,w36],[w389,w4,w2,w11,w46,w36],[w4,w1,w2,w11,w55,w36],[w4,w1,w2,w11,w81,w46],[w115,w1,w2,w11,w46,w36],[w4,w1,w2,w82,w11,w46],[w306,w1,w2,w11,w46,w36],[w390,w1,w2,w11,w46,w36],[w1,w2,w11,w391,w46,w36],[w4,w184,w2,w11,w46,w36],[w4,w45,w2,w11,w46,w36],[w1,w2,w11,w90,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelN true s12_T 5 s12_d_5_3 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 34 [2291570573506580043,6888342779035057877,12731970141131858939,835768524810662070,247855]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := [[w4,w85,w2,w11,w46,w36],[w89,w44,w4,w2,w11,w46],[w44,w4,w1,w2,w25,w46],[w28,w44,w4,w1,w2,w46],[w49,w3,w4,w2,w38,w46],[w3,w4,w2,w253,w38,w46],[w97,w3,w4,w2,w11,w46],[w42,w3,w4,w76,w11,w46],[w28,w3,w4,w76,w2,w38],[w3,w4,w2,w11,w77,w46],[w89,w42,w3,w4,w11,w46],[w89,w28,w3,w4,w2,w38],[w42,w51,w4,w1,w11,w46],[w42,w3,w4,w1,w25,w46],[w28,w42,w3,w4,w1,w46],[w1,w2,w11,w38,w46,w43],[w44,w1,w2,w38,w80,w46],[w34,w44,w1,w2,w38,w46],[w44,w1,w41,w11,w46],[w44,w1,w2,w25,w38,w46],[w28,w44,w1,w2,w38,w46],[w44,w1,w2,w11,w35,w46],[w3,w2,w72,w11,w38,w46],[w28,w3,w2,w73,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelN true s12_T 5 s12_d_5_4 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 62 [10601239541456715531,886941119625367811,14263779375720670997,17001537178494562779,16283185696401633787,18050398709496503733,18138241451853504491,934374735156812671,495839]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := [[w3,w2,w73,w11,w35,w46],[w33,w34,w3,w1,w38,w46],[w3,w2,w392,w11,w38,w46],[w3,w2,w381,w11,w38,w46],[w33,w34,w3,w38,w46],[w28,w33,w3,w2,w38,w46],[w33,w3,w2,w11,w35,w46],[w92,w33,w3,w2,w11,w46],[w74,w3,w1,w2,w11,w46],[w3,w1,w2,w59,w38,w46],[w49,w3,w1,w2,w38,w46],[w3,w2,w59,w38,w46],[w74,w3,w2,w38,w46],[w49,w3,w2,w38,w46],[w3,w40,w41,w38,w46],[w42,w3,w40,w38,w46],[w3,w40,w2,w35,w38,w46],[w39,w3,w40,w2,w38,w46],[w3,w1,w2,w393,w38,w46],[w3,w1,w2,w253,w38,w46],[w28,w3,w76,w1,w2,w38],[w76,w78,w2,w11,w38,w46],[w97,w3,w2,w11,w38,w46],[w3,w76,w2,w38,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelN true s12_T 5 s12_d_5_5 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 124 [1054152377983031567,9207606938740828876,10826028930585828013,13905442380192877951,18062828701691542287,4129288390184896,16793346041084510047,6893333234882502485,3030346675712036351,17683962219049843983,14704203365376578317,12573862886424468684,5739178709046457646,4560926024574569982,1007012871818665733,785867830808670234,17297095675945857067,2998202780173]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := [[w34,w3,w76,w2,w38,w46],[w3,w76,w41,w11,w38,w46],[w42,w3,w76,w11,w38,w46],[w3,w76,w2,w25,w38,w46],[w3,w76,w2,w11,w38,w394],[w28,w3,w76,w2,w11,w38],[w28,w3,w76,w2,w38,w46],[w28,w3,w76,w2,w38],[w3,w1,w2,w113,w38,w46],[w3,w1,w2,w395,w38,w46],[w3,w1,w2,w11,w77,w46],[w89,w28,w3,w1,w2,w38],[w101,w3,w2,w38,w80,w46],[w34,w101,w3,w2,w38,w46],[w101,w3,w2,w25,w38,w46],[w28,w101,w3,w2,w38,w46],[w118,w1,w2,w11,w38,w46],[w3,w52,w2,w11,w38,w46],[w34,w3,w1,w38,w80,w46],[w118,w1,w2,w38,w80,w46],[w3,w52,w2,w38,w80,w46],[w3,w52,w2,w38,w46],[w389,w3,w2,w38,w80,w46],[w42,w3,w1,w38,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelN true s12_T 5 s12_d_5_6 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 73 [503454141420485872,369202121113664021,3528867201135211279,3529591612616275663,17450313793206547215,15127787140026471437,954747724873400143,13120836125542260234,17490339382576870066,12744953415436340997,26938874]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_7 : List (List Nat) := [[w3,w1,w2,w35,w80,w46],[w92,w3,w1,w2,w80,w46],[w3,w1,w2,w38,w55,w46],[w396,w3,w1,w2,w38,w46],[w102,w1,w2,w11,w38,w46],[w34,w102,w1,w2,w38,w46],[w397,w3,w1,w2,w38,w46],[w3,w1,w2,w98,w38,w46],[w34,w42,w3,w1,w38,w46],[w34,w3,w1,w2,w35,w46],[w92,w34,w3,w1,w2,w46],[w3,w1,w41,w25,w38,w46],[w28,w3,w1,w41,w38,w46],[w3,w1,w41,w11,w35,w46],[w39,w3,w1,w41,w11,w46],[w51,w1,w2,w11,w38,w46],[w42,w51,w1,w11,w38,w46],[w42,w3,w1,w25,w38,w46],[w28,w42,w3,w1,w38,w46],[w42,w3,w1,w11,w35,w46],[w398,w1,w2,w11,w38,w46],[w3,w399,w2,w11,w38,w46],[w3,w1,w2,w267,w38,w46],[w268,w3,w1,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_7 : LevelN true s12_T 5 s12_d_5_7 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 71 [17490678563121475451,17323429532039064531,17771665714756100498,16126517242634207091,7832004973062724528,4503481916780931135,11663163040369532842,9007057456356974366,14939794124460597211,655463]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_8 : List (List Nat) := [[w3,w1,w2,w11,w400,w46],[w401,w1,w2,w11,w38,w46],[w3,w1,w303,w2,w11,w46],[w1,w2,w11,w402,w38,w46],[w123,w3,w1,w2,w11,w46],[w28,w3,w1,w2,w25,w38],[w1,w2,w25,w402,w38,w46],[w3,w1,w2,w38,w403,w46],[w123,w3,w1,w2,w25,w46],[w123,w3,w1,w2,w38,w46],[w3,w404,w2,w11,w38,w46],[w3,w1,w2,w11,w35,w394],[w3,w405,w2,w11,w38,w46],[w3,w1,w2,w11,w406,w46],[w99,w1,w2,w11,w38,w46],[w3,w45,w2,w11,w38,w46],[w28,w3,w1,w2,w11,w35],[w28,w99,w1,w2,w38,w46],[w28,w3,w184,w2,w38,w46],[w28,w3,w45,w2,w38,w46],[w3,w45,w2,w38,w46],[w3,w1,w2,w230,w38,w46],[w28,w3,w1,w2,w35,w38],[w39,w28,w3,w1,w2,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_8 : LevelN true s12_T 5 s12_d_5_8 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 61 [409880577407609398,4674470351575087886,16069229654001752838,17306045777307891776,17487916245363731222,342522862902001659,13257099428297903600,13144748815]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_9 : List (List Nat) := [[w1,w2,w11,w38,w96,w46],[w1,w2,w11,w35,w96,w46],[w1,w2,w11,w304,w407,w46],[w3,w1,w2,w11,w304,w394],[w28,w3,w1,w2,w11,w304],[w105,w106,w3,w1,w11,w46],[w105,w3,w1,w2,w11,w408],[w105,w3,w1,w112,w2,w11],[w105,w3,w76,w2,w11,w394],[w105,w28,w3,w76,w2,w11],[w3,w1,w2,w11,w409,w46],[w410,w3,w1,w2,w11,w46],[w101,w410,w3,w2,w11,w46],[w105,w101,w53,w2,w11,w46],[w105,w1,w2,w11,w402,w46],[w105,w411,w3,w2,w11,w46],[w105,w3,w412,w2,w11,w46],[w105,w99,w1,w2,w11,w46],[w105,w3,w184,w2,w11,w46],[w413,w4,w1,w2,w25,w46],[w3,w4,w414,w76,w2,w11],[w89,w3,w4,w414,w2,w11],[w124,w3,w4,w2,w253,w46],[w28,w124,w3,w4,w76,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_9 : LevelN true s12_T 5 s12_d_5_9 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 20 [13888169823596880095,10156471270623064755,861690435478000]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_10 : List (List Nat) := [[w89,w28,w124,w3,w4,w2],[w3,w1,w2,w25,w375,w46],[w28,w3,w1,w2,w375,w46],[w415,w3,w1,w2,w11,w46],[w106,w3,w27,w1,w11,w46],[w106,w3,w27,w11,w46],[w3,w27,w2,w25,w416,w46],[w3,w417,w1,w2,w11,w46],[w3,w27,w1,w112,w2,w11],[w27,w1,w2,w11,w402,w46],[w3,w27,w2,w11,w418,w46],[w99,w27,w1,w2,w11,w46],[w3,w27,w184,w2,w11,w46],[w419,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w420,w46],[w309,w3,w4,w76,w2,w11],[w53,w4,w40,w2,w11,w46],[w53,w4,w76,w2,w11,w46],[w3,w4,w76,w2,w11,w217],[w89,w3,w4,w2,w11,w217],[w3,w4,w2,w11,w421,w46],[w422,w3,w4,w2,w11,w46],[w53,w1,w2,w11,w217,w46],[w33,w30,w53,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_10 : LevelN true s12_T 5 s12_d_5_10 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 21 [10345488891839712043,5931897305672495282]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_11 : List (List Nat) := [[w30,w423,w1,w2,w11,w46],[w3,w2,w73,w11,w217,w46],[w33,w3,w2,w11,w217,w46],[w3,w76,w1,w2,w11,w217],[w89,w3,w1,w2,w11,w217],[w3,w1,w2,w25,w217,w46],[w28,w3,w1,w2,w217,w46],[w424,w30,w3,w2,w11,w46],[w30,w425,w3,w2,w11,w46],[w30,w3,w2,w11,w426,w46],[w427,w30,w3,w2,w11,w46],[w33,w34,w30,w3,w11,w46],[w3,w1,w2,w11,w421,w46],[w106,w30,w3,w2,w11,w46],[w106,w30,w3,w11,w46],[w30,w3,w2,w25,w416,w46],[w28,w30,w3,w2,w416,w46],[w30,w422,w3,w2,w11,w46],[w30,w3,w2,w393,w11,w46],[w3,w265,w1,w2,w11,w46],[w30,w118,w1,w2,w11,w46],[w30,w3,w1,w2,w11,w55],[w428,w3,w1,w2,w11,w46],[w30,w102,w1,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_11 : LevelN true s12_T 5 s12_d_5_11 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 27 [17673052985570179615,11309783371515663831,7472428955111317316,2]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_12 : List (List Nat) := [[w30,w3,w429,w2,w11,w46],[w30,w401,w1,w2,w11,w46],[w30,w3,w430,w2,w11,w46],[w30,w1,w2,w11,w402,w46],[w431,w30,w3,w2,w11,w46],[w30,w99,w1,w2,w11,w46],[w30,w3,w45,w2,w11,w46],[w3,w4,w2,w73,w113,w46],[w3,w4,w2,w11,w432,w46],[w3,w4,w2,w72,w11,w394],[w28,w3,w4,w2,w72,w11],[w3,w4,w2,w73,w433,w46],[w3,w4,w2,w434,w46],[w3,w4,w2,w435,w11,w46],[w99,w4,w2,w73,w11,w46],[w3,w4,w2,w91,w11,w46],[w33,w102,w4,w1,w11,w46],[w3,w4,w2,w11,w436,w46],[w3,w4,w2,w11,w436],[w4,w2,w381,w437,w11,w46],[w28,w33,w34,w3,w4,w46],[w3,w4,w2,w438,w11,w46],[w33,w218,w3,w2,w11,w46],[w439,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_12 : LevelN true s12_T 5 s12_d_5_12 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [8722892468887233206,13132724527630650865,16211027385021105]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_13 : List (List Nat) := [[w33,w99,w4,w2,w11,w46],[w49,w3,w4,w2,w416,w46],[w440,w3,w4,w2,w11,w46],[w440,w3,w4,w2,w46],[w441,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w442,w46],[w3,w4,w2,w37,w11,w46],[w49,w94,w4,w2,w11,w46],[w3,w4,w2,w253,w416,w46],[w108,w3,w4,w2,w11,w46],[w106,w3,w4,w76,w11,w46],[w28,w3,w4,w76,w2,w416],[w3,w4,w2,w395,w416,w46],[w3,w4,w2,w11,w109,w46],[w89,w106,w3,w4,w11,w46],[w89,w28,w3,w4,w2,w416],[w106,w51,w4,w1,w11,w46],[w106,w3,w4,w1,w25,w46],[w28,w106,w3,w4,w1,w46],[w44,w4,w2,w25,w416,w46],[w443,w44,w4,w2,w11,w46],[w3,w4,w111,w25,w416,w46],[w3,w4,w111,w11,w383,w46],[w443,w3,w4,w111,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_13 : LevelN true s12_T 5 s12_d_5_13 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 44 [795889048541549865,14941147232276025567,16071697862686139386,1007611008469240512,14923763390956642220,527923530730049018]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_14 : List (List Nat) := [[w3,w4,w2,w444,w11,w46],[w28,w106,w3,w4,w2,w46],[w106,w3,w4,w25,w416,w46],[w106,w3,w4,w11,w383,w46],[w443,w106,w3,w4,w11,w46],[w106,w3,w4,w11,w46,w445],[w106,w3,w4,w444,w11,w46],[w106,w3,w4,w25,w46],[w28,w106,w3,w4,w46],[w398,w4,w2,w11,w416,w46],[w3,w4,w2,w267,w416,w46],[w3,w4,w2,w11,w446,w46],[w3,w4,w447,w2,w11,w46],[w110,w3,w4,w2,w11,w46],[w110,w3,w4,w2,w25,w46],[w110,w3,w4,w2,w416,w46],[w3,w4,w2,w11,w448,w46],[w278,w4,w2,w11,w46],[w3,w4,w449,w11,w46],[w384,w3,w4,w2,w253,w46],[w372,w3,w4,w2,w11,w408],[w372,w3,w4,w112,w2,w11],[w3,w4,w2,w450,w11,w46],[w3,w4,w2,w11,w451,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_14 : LevelN true s12_T 5 s12_d_5_14 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 39 [10906162864978201436,10308367627593939621,13000781590142885106,12184876284033]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_15 : List (List Nat) := [[w372,w398,w4,w2,w11,w46],[w372,w282,w3,w2,w11,w46],[w452,w3,w4,w2,w11,w46],[w372,w3,w4,w453,w2,w46],[w372,w3,w180,w2,w11,w46],[w3,w4,w76,w112,w2,w11],[w89,w3,w4,w112,w2,w11],[w4,w1,w112,w88,w2,w11],[w28,w384,w3,w4,w76,w2],[w384,w3,w4,w2,w113,w46],[w89,w28,w384,w3,w4,w2],[w3,w4,w2,w454,w11,w46],[w28,w3,w4,w2,w385,w46],[w4,w112,w88,w2,w11,w46],[w4,w112,w88,w2,w11],[w28,w114,w3,w4,w2,w46],[w28,w384,w99,w4,w2,w46],[w455,w3,w4,w2,w11],[w456,w3,w4,w76,w2,w11],[w3,w4,w76,w2,w11,w457],[w99,w4,w76,w1,w2,w11],[w458,w4,w78,w2,w11,w46],[w4,w76,w78,w2,w11,w394],[w28,w4,w76,w78,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_15 : LevelN true s12_T 5 s12_d_5_15 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 37 [850991978602261843,16082625690857503551,11190050772942277312,13897844296143031195,17446783797278430511,47629]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_16 : List (List Nat) := [[w28,w3,w4,w76,w2,w459],[w3,w4,w2,w25,w459,w46],[w28,w458,w3,w4,w76,w2],[w460,w3,w4,w2,w11,w46],[w28,w3,w4,w76,w2,w80],[w102,w4,w76,w2,w11,w46],[w3,w115,w76,w2,w11,w46],[w3,w4,w461,w2,w11,w46],[w3,w4,w76,w2,w98,w11],[w28,w34,w3,w4,w76,w2],[w401,w4,w76,w2,w11,w46],[w3,w306,w76,w2,w11,w46],[w4,w76,w2,w11,w402,w46],[w3,w76,w2,w11,w391,w46],[w462,w3,w4,w76,w2,w11],[w99,w4,w76,w2,w11,w46],[w28,w99,w4,w76,w2,w11],[w99,w4,w76,w2,w11],[w118,w4,w2,w11,w46,w463],[w3,w4,w2,w11,w55,w463],[w3,w4,w2,w11,w464,w46],[w3,w4,w2,w465,w11,w46],[w456,w34,w3,w4,w2,w46],[w466,w4,w1,w2,w113,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_16 : LevelN true s12_T 5 s12_d_5_16 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 24 [17424672273126339343,12814414194162855996,15050785823624239796,47767431896306]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_17 : List (List Nat) := [[w3,w1,w2,w113,w467,w46],[w28,w3,w4,w1,w2,w395],[w4,w1,w2,w395,w468,w46],[w3,w1,w2,w395,w469,w46],[w89,w3,w4,w2,w11,w457],[w89,w99,w4,w1,w2,w11],[w34,w3,w4,w2,w113,w46],[w466,w4,w2,w113,w46],[w470,w3,w4,w2,w113,w46],[w3,w4,w2,w11,w117,w46],[w89,w118,w4,w2,w11,w46],[w89,w119,w3,w2,w11,w46],[w89,w28,w3,w4,w2,w80],[w471,w3,w4,w2,w11,w46],[w89,w3,w4,w2,w98,w11],[w89,w28,w34,w3,w4,w2],[w28,w472,w3,w4,w2,w11],[w89,w28,w99,w4,w2,w11],[w89,w99,w4,w2,w11],[w53,w4,w2,w388,w11,w46],[w53,w4,w254,w2,w11,w46],[w3,w4,w2,w25,w457,w46],[w3,w4,w100,w2,w11,w46],[w101,w3,w4,w2,w11,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_17 : LevelN true s12_T 5 s12_d_5_17 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 33 [2597997405262443051,1006382790486385389,16086028793459734861,15050752926547834064,4547494284104413222,13]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_18 : List (List Nat) := [[w473,w3,w4,w2,w11,w46],[w101,w102,w4,w2,w11,w46],[w101,w401,w4,w2,w11,w46],[w101,w4,w2,w11,w402,w46],[w101,w99,w4,w2,w11,w46],[w119,w118,w1,w2,w11,w46],[w118,w474,w1,w2,w11,w46],[w118,w4,w1,w2,w25,w46],[w28,w118,w4,w1,w2,w46],[w3,w475,w1,w2,w11,w46],[w119,w3,w1,w2,w25,w46],[w28,w119,w3,w1,w2,w46],[w34,w3,w4,w52,w11,w46],[w103,w3,w4,w2,w11,w46],[w3,w4,w476,w2,w11,w46],[w389,w3,w4,w2,w25,w46],[w28,w389,w3,w4,w2,w46],[w102,w4,w1,w11,w80,w46],[w3,w1,w2,w391,w80,w46],[w4,w1,w2,w11,w477,w46],[w137,w4,w1,w2,w11,w46],[w102,w115,w1,w2,w11,w46],[w102,w4,w1,w2,w25,w46],[w28,w102,w4,w1,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_18 : LevelN true s12_T 5 s12_d_5_18 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 29 [5552364493953764912,17513229074872459019,13245332661442922757,3605553563964215]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_19 : List (List Nat) := [[w3,w478,w1,w2,w11,w46],[w3,w115,w1,w2,w25,w46],[w28,w3,w115,w1,w2,w46],[w3,w4,w479,w2,w11,w46],[w3,w4,w480,w2,w25,w46],[w28,w3,w4,w480,w2,w46],[w481,w3,w4,w2,w11,w46],[w482,w4,w1,w2,w11,w46],[w4,w1,w2,w64,w11,w46],[w34,w3,w1,w2,w391,w46],[w3,w1,w2,w11,w483,w46],[w401,w306,w1,w2,w11,w46],[w484,w401,w1,w2,w11,w46],[w485,w3,w1,w2,w11,w46],[w1,w2,w11,w402,w391,w46],[w486,w1,w2,w11,w402,w46],[w431,w28,w3,w4,w2,w11],[w431,w3,w4,w2,w11,w394],[w487,w4,w1,w2,w11,w46],[w227,w3,w4,w1,w2,w11],[w488,w4,w1,w2,w11,w46],[w28,w3,w4,w405,w2,w11],[w489,w4,w1,w2,w11,w46],[w490,w99,w1,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_19 : LevelN true s12_T 5 s12_d_5_19 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 21 [7858204345094954763,13561116039697555818]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_20 : List (List Nat) := [[w92,w99,w1,w2,w11,w46],[w99,w4,w184,w2,w11,w46],[w99,w4,w45,w2,w11,w46],[w491,w99,w1,w2,w11,w46],[w202,w99,w1,w2,w11,w46],[w349,w99,w4,w2,w11,w46],[w490,w3,w184,w2,w11,w46],[w92,w3,w45,w2,w11,w46],[w325,w4,w1,w2,w11,w46],[w30,w3,w2,w217,w492,w46],[w30,w3,w236,w2,w492,w46],[w30,w3,w2,w25,w492,w46],[w28,w30,w3,w2,w492,w46],[w493,w3,w4,w2,w25,w46],[w3,w180,w2,w11,w492,w46],[w99,w494,w4,w2,w46],[w3,w122,w2,w11,w391,w46],[w3,w495,w4,w2,w496,w46],[w3,w122,w4,w2,w25,w496],[w3,w4,w2,w25,w496,w46],[w278,w122,w4,w2,w11,w46],[w497,w498,w3,w4,w2,w46],[w498,w3,w122,w4,w2,w25],[w499,w3,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_20 : LevelN true s12_T 5 s12_d_5_20 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [8007596516622709291,4674497760923946529,1007065650457426744,570013]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_21 : List (List Nat) := [[w42,w3,w122,w11,w38,w46],[w3,w122,w2,w25,w11,w38],[w3,w122,w2,w25,w38,w46],[w3,w122,w2,w25,w38],[w500,w3,w122,w2,w11,w38],[w28,w3,w122,w2,w38,w46],[w3,w122,w2,w11,w35,w38],[w39,w3,w122,w2,w11,w38],[w3,w122,w2,w25,w11,w391],[w99,w122,w4,w2,w11,w46],[w42,w501,w3,w25,w38,w46],[w42,w501,w3,w11,w35,w46],[w123,w501,w3,w2,w25,w46],[w502,w3,w2,w11,w38,w46],[w30,w503,w3,w2,w11,w46],[w501,w3,w2,w25,w217,w46],[w30,w504,w3,w2,w11,w46],[w30,w501,w278,w2,w11,w46],[w30,w501,w3,w172,w11,w46],[w30,w3,w2,w11,w505,w46],[w30,w506,w3,w2,w11,w46],[w30,w501,w99,w2,w11,w46],[w278,w99,w4,w2,w11,w46],[w202,w501,w99,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_21 : LevelN true s12_T 5 s12_d_5_21 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 22 [7740434028665950431,12361199062174719867,12469887834222812942,831984015935000799,59]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_22 : List (List Nat) := [[w4,w54,w11,w507,w46,w36],[w4,w229,w54,w11,w46,w36],[w4,w153,w54,w11,w46,w36],[w21,w54,w11,w38,w46,w36],[w21,w30,w54,w11,w46,w36],[w21,w155,w54,w11,w46,w36],[w508,w21,w4,w11,w46,w36],[w4,w54,w38,w80,w46,w36],[w42,w4,w54,w11,w46,w36],[w509,w4,w2,w11,w46,w36],[w4,w2,w54,w11,w35,w36],[w4,w510,w54,w11,w46,w36],[w124,w4,w54,w80,w46,w36],[w4,w264,w54,w11,w46,w36],[w4,w511,w54,w11,w46,w36],[w4,w54,w25,w80,w46,w36],[w28,w4,w54,w80,w46,w36],[w4,w54,w79,w80,w46,w36],[w158,w4,w54,w80,w46,w36],[w4,w54,w11,w55,w80,w36],[w4,w54,w11,w55,w46,w36],[w4,w54,w11,w55,w36],[w320,w4,w54,w11,w80,w36],[w396,w4,w54,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_22 : LevelN true s12_T 5 s12_d_5_22 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 37 [14926607621871433259,17344030191140166685,13140205995557981164,2165657951629276085,1607145551452987]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_23 : List (List Nat) := [[w4,w54,w11,w81,w80,w46],[w4,w54,w11,w81,w46,w36],[w512,w4,w54,w11,w80,w46],[w513,w4,w54,w11,w46,w36],[w4,w54,w11,w514,w46,w36],[w4,w54,w11,w515,w46,w36],[w4,w516,w2,w11,w46,w36],[w4,w2,w517,w11,w46,w36],[w4,w2,w64,w11,w46,w36],[w4,w2,w64,w11,w46],[w28,w508,w4,w2,w46,w36],[w158,w508,w4,w2,w46,w36],[w4,w518,w2,w11,w46,w36],[w4,w54,w11,w403,w46,w36],[w4,w2,w185,w11,w46,w36],[w4,w54,w11,w519,w46,w36],[w30,w3,w54,w11,w507,w46],[w28,w3,w4,w54,w507,w46],[w520,w3,w4,w54,w11,w46],[w4,w229,w54,w437,w11,w46],[w3,w229,w54,w11,w38,w46],[w3,w4,w54,w11,w521,w46],[w3,w232,w54,w11,w38,w46],[w28,w21,w3,w54,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_23 : LevelN true s12_T 5 s12_d_5_23 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 19 [813827223865506651,795830205755906907,2586]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_24 : List (List Nat) := [[w21,w3,w54,w11,w35,w46],[w92,w21,w3,w54,w11,w46],[w30,w126,w3,w54,w11,w46],[w21,w30,w53,w54,w11,w46],[w21,w3,w54,w11,w217,w46],[w508,w21,w30,w3,w11,w46],[w28,w508,w21,w3,w4,w46],[w3,w4,w522,w54,w11,w46],[w21,w218,w3,w54,w11,w46],[w21,w99,w4,w54,w11,w46],[w53,w2,w54,w11,w38,w46],[w30,w3,w54,w38,w80,w46],[w42,w30,w3,w54,w11,w46],[w509,w30,w3,w2,w11,w46],[w3,w4,w54,w35,w80,w46],[w92,w3,w4,w54,w80,w46],[w3,w4,w54,w38,w55,w46],[w3,w4,w258,w54,w11,w46],[w28,w42,w3,w4,w54,w46],[w3,w4,w303,w54,w11,w46],[w3,w4,w2,w523,w11,w46],[w28,w509,w3,w4,w2,w46],[w3,w4,w2,w11,w524,w46],[w3,w4,w2,w525,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_24 : LevelN true s12_T 5 s12_d_5_24 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 24 [6980395759143474319,17838592057210707793,6635503715259221541,2056]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_25 : List (List Nat) := [[w4,w2,w54,w11,w96,w46],[w278,w4,w2,w54,w11,w46],[w3,w4,w526,w54,w11,w46],[w28,w3,w4,w510,w54,w46],[w3,w4,w2,w527,w11,w46],[w4,w88,w2,w54,w11,w46],[w3,w4,w414,w54,w80,w46],[w124,w3,w4,w54,w55,w46],[w309,w3,w4,w54,w80,w46],[w3,w4,w54,w11,w55,w528],[w3,w4,w54,w11,w529,w46],[w3,w4,w2,w11,w530,w528],[w3,w4,w2,w11,w531,w46],[w3,w4,w2,w532,w11,w46],[w309,w508,w3,w4,w2,w46],[w53,w4,w264,w54,w11,w46],[w533,w53,w4,w54,w11,w46],[w53,w4,w54,w11,w80,w46],[w338,w53,w4,w54,w11,w46],[w508,w53,w4,w2,w11,w46],[w534,w53,w4,w2,w11,w46],[w3,w265,w4,w54,w11,w46],[w30,w3,w4,w54,w11,w55],[w3,w535,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_25 : LevelN true s12_T 5 s12_d_5_25 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 22 [7877041854426385288,13177777866389200591,20142051771254875]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_26 : List (List Nat) := [[w30,w3,w4,w2,w11,w530],[w536,w3,w4,w2,w11,w46],[w4,w54,w11,w80,w46,w537],[w28,w118,w4,w54,w80,w46],[w118,w4,w54,w11,w55,w46],[w3,w4,w54,w391,w80,w46],[w3,w4,w54,w11,w55,w394],[w99,w4,w54,w11,w80,w46],[w28,w3,w4,w54,w11,w55],[w28,w99,w4,w54,w80,w46],[w3,w4,w189,w54,w80,w46],[w28,w3,w4,w185,w80,w46],[w28,w3,w4,w54,w55,w80],[w320,w28,w3,w4,w54,w80],[w4,w54,w11,w80,w477,w46],[w4,w54,w11,w55,w477,w46],[w3,w317,w54,w11,w80,w46],[w28,w3,w4,w54,w514,w46],[w338,w99,w4,w54,w11,w46],[w538,w118,w4,w2,w11,w46],[w539,w3,w4,w2,w25,w46],[w3,w127,w2,w11,w540,w46],[w137,w4,w2,w11,w46],[w3,w541,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_26 : LevelN true s12_T 5 s12_d_5_26 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 21 [10347286813949359715,2748797442111529913,177171087]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_27 : List (List Nat) := [[w28,w3,w4,w516,w2,w46],[w4,w2,w517,w64,w11,w46],[w28,w128,w3,w4,w2,w46],[w28,w508,w99,w4,w2,w46],[w534,w99,w4,w2,w11,w46],[w396,w99,w4,w54,w11,w46],[w99,w4,w2,w185,w11,w46],[w542,w99,w4,w54,w11,w46],[w28,w3,w129,w54,w11,w46],[w543,w3,w4,w2,w25,w46],[w3,w180,w2,w11,w544,w46],[w3,w545,w2,w11,w544,w46],[w546,w4,w2,w64,w11,w46],[w28,w99,w547,w4,w2,w46],[w99,w547,w4,w2,w46],[w28,w3,w548,w4,w2,w46],[w28,w99,w4,w2,w11,w549],[w99,w4,w2,w11,w549],[w28,w3,w4,w2,w550,w11],[w3,w134,w4,w11,w403,w46],[w3,w551,w4,w2,w552,w46],[w28,w3,w134,w4,w2,w552],[w3,w4,w2,w25,w552,w46],[w137,w134,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_27 : LevelN true s12_T 5 s12_d_5_27 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [16098601739526927903,1005092226273848288,13380397081678261182,62502778414941113]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_28 : List (List Nat) := [[w132,w553,w3,w4,w2,w46],[w3,w134,w133,w2,w11,w46],[w28,w553,w3,w134,w4,w2],[w99,w134,w4,w2,w11,w46],[w28,w99,w134,w4,w2,w11],[w28,w3,w554,w4,w80,w46],[w28,w135,w3,w4,w25,w80],[w555,w135,w3,w4,w25,w46],[w3,w556,w4,w11,w80,w46],[w135,w3,w4,w11,w55,w394],[w135,w557,w4,w11,w80,w46],[w135,w3,w180,w11,w80,w46],[w136,w3,w4,w11,w80,w46],[w135,w99,w4,w11,w80,w46],[w28,w135,w3,w4,w11,w55],[w28,w136,w3,w4,w80,w46],[w28,w135,w99,w4,w80,w46],[w28,w135,w3,w4,w55,w80],[w320,w28,w135,w3,w4,w80],[w135,w3,w4,w11,w55,w558],[w396,w135,w3,w4,w11,w55],[w3,w559,w4,w11,w80,w46],[w135,w560,w4,w11,w80,w46],[w135,w3,w317,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_28 : LevelN true s12_T 5 s12_d_5_28 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 16 [17153631460951711967,11172194816081518815,17541460060699949967,12248]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_29 : List (List Nat) := [[w139,w3,w4,w11,w80,w46],[w135,w137,w4,w11,w80,w46],[w135,w3,w138,w11,w80,w46],[w396,w139,w3,w4,w11,w46],[w396,w135,w137,w4,w11,w46],[w396,w135,w3,w138,w11,w46],[w396,w135,w3,w4,w514,w46],[w338,w561,w3,w4,w11,w46],[w135,w3,w4,w25,w514,w46],[w28,w135,w3,w4,w514,w46],[w338,w139,w3,w4,w11,w46],[w338,w135,w137,w4,w11,w46],[w338,w135,w3,w138,w11,w46],[w338,w135,w4,w562,w11,w46],[w338,w135,w3,w174,w11,w46],[w338,w3,w4,w11,w563,w46],[w338,w136,w3,w4,w11,w46],[w338,w135,w99,w4,w11,w46],[w28,w3,w4,w2,w11,w563],[w3,w4,w2,w11,w563,w394],[w227,w135,w3,w4,w2,w11],[w28,w564,w3,w4,w2,w11],[w565,w3,w180,w2,w11,w46],[w135,w180,w412,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_29 : LevelN true s12_T 5 s12_d_5_29 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 17 [812614634687755119,793475275325402972,906885794]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_30 : List (List Nat) := [[w330,w135,w3,w180,w11,w46],[w136,w99,w4,w2,w11,w46],[w396,w136,w3,w4,w11,w46],[w136,w4,w2,w185,w11,w46],[w396,w135,w99,w4,w11,w46],[w137,w99,w4,w2,w11,w46],[w542,w135,w99,w4,w11,w46],[w141,w30,w171,w4,w2,w11],[w30,w3,w2,w10,w11,w140],[w141,w30,w3,w2,w10,w11],[w3,w4,w2,w566,w11,w46],[w28,w567,w3,w4,w2,w46],[w30,w62,w2,w11,w568,w46],[w62,w4,w2,w25,w568,w46],[w62,w4,w2,w11,w140,w46],[w141,w62,w4,w2,w11,w46],[w30,w3,w2,w11,w569,w46],[w3,w4,w2,w25,w569,w46],[w3,w4,w2,w11,w206,w46],[w3,w4,w2,w229,w25,w568],[w3,w4,w2,w229,w11,w140],[w141,w3,w4,w2,w229,w11],[w21,w570,w30,w3,w11,w46],[w21,w30,w3,w2,w11,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_30 : LevelN true s12_T 5 s12_d_5_30 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 31 [4308550426201628850,1205189387096540683,17721910201771487455,5997201446337216269,389343]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_31 : List (List Nat) := [[w141,w21,w30,w3,w2,w11],[w3,w4,w2,w11,w571,w46],[w572,w3,w4,w2,w11,w46],[w21,w3,w142,w2,w11,w46],[w30,w44,w2,w11,w568,w46],[w44,w4,w2,w25,w568,w46],[w141,w44,w4,w2,w11,w46],[w42,w30,w3,w11,w568,w46],[w30,w3,w2,w11,w140,w38],[w141,w30,w3,w2,w11,w38],[w42,w3,w4,w25,w568,w46],[w42,w3,w4,w11,w140,w46],[w141,w42,w3,w4,w11,w46],[w30,w143,w2,w11,w568,w46],[w143,w4,w2,w25,w568,w46],[w141,w143,w4,w2,w11,w46],[w3,w4,w2,w11,w304,w140],[w141,w3,w4,w2,w11,w304],[w105,w30,w3,w2,w11,w140],[w141,w105,w30,w3,w2,w11],[w3,w4,w2,w11,w573,w46],[w574,w3,w4,w2,w11,w46],[w105,w3,w142,w2,w11,w46],[w575,w3,w2,w11,w416,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_31 : LevelN true s12_T 5 s12_d_5_31 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [8451893041182470367,13326397171616510175,8167182201757044218,1006337847958900218,74419132642223]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_32 : List (List Nat) := [[w576,w3,w2,w11,w46],[w106,w30,w3,w11,w568,w46],[w30,w3,w2,w11,w140,w416],[w141,w30,w3,w2,w11,w416],[w106,w3,w4,w25,w568,w46],[w106,w3,w4,w11,w140,w46],[w141,w106,w3,w4,w11,w46],[w110,w3,w4,w2,w568,w46],[w144,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w145,w46],[w3,w4,w2,w25,w568,w146],[w3,w4,w2,w11,w140,w146],[w141,w3,w4,w2,w11,w146],[w577,w30,w3,w2,w11,w140],[w141,w577,w30,w3,w2,w11],[w3,w4,w2,w578,w568,w46],[w577,w3,w142,w2,w11,w46],[w3,w4,w2,w579,w11,w46],[w580,w398,w4,w2,w11,w46],[w4,w78,w2,w25,w568,w46],[w4,w78,w2,w11,w140,w46],[w3,w4,w2,w25,w581,w46],[w3,w27,w2,w11,w582,w46],[w3,w4,w2,w583,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_32 : LevelN true s12_T 5 s12_d_5_32 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 29 [16072777728399374895,6316913993680089311,4463312648629254777,15850207717323895007,5400062102322737375,1044703]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_33 : List (List Nat) := [[w309,w570,w3,w4,w2,w46],[w423,w4,w2,w11,w568,w46],[w3,w4,w2,w25,w584,w46],[w28,w3,w585,w4,w2,w46],[w586,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w140,w582],[w587,w30,w3,w2,w11,w140],[w30,w99,w4,w2,w11,w46],[w118,w4,w2,w25,w568,w46],[w141,w118,w4,w2,w11,w46],[w3,w142,w2,w11,w80,w46],[w4,w2,w64,w11,w568,w46],[w3,w142,w2,w11,w540,w46],[w570,w99,w4,w2,w11,w46],[w3,w4,w588,w2,w25,w46],[w28,w3,w4,w588,w2,w46],[w570,w4,w2,w64,w11,w46],[w4,w2,w589,w64,w11,w46],[w28,w590,w3,w4,w2,w46],[w28,w570,w99,w4,w2,w46],[w3,w4,w2,w25,w591,w46],[w28,w3,w4,w592,w2,w46],[w338,w99,w4,w2,w11,w46],[w487,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_33 : LevelN true s12_T 5 s12_d_5_33 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 16 [13308966391011604544,43142263540]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_34 : List (List Nat) := [[w99,w4,w2,w25,w568,w46],[w487,w4,w2,w25,w568,w46],[w99,w4,w2,w11,w140,w46],[w141,w99,w4,w2,w11],[w593,w3,w4,w2,w11],[w594,w3,w142,w2,w11,w46],[w595,w3,w142,w2,w11,w46],[w99,w4,w2,w596,w11,w46],[w202,w99,w4,w2,w11,w46],[w542,w99,w4,w2,w11,w46],[w4,w151,w2,w11,w150,w36],[w3,w27,w151,w2,w11,w150],[w23,w3,w4,w11,w46,w150],[w3,w4,w160,w2,w11,w150],[w99,w4,w151,w2,w11,w46],[w3,w152,w27,w151,w2,w11],[w23,w3,w152,w4,w11,w46],[w3,w152,w4,w160,w2,w11],[w23,w171,w4,w11,w46,w36],[w171,w151,w78,w2,w11,w46],[w23,w171,w3,w27,w11,w46],[w171,w53,w151,w2,w11,w46],[w23,w30,w171,w3,w11,w46],[w28,w23,w171,w3,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_34 : LevelN true s12_T 5 s12_d_5_34 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 37 [4256730748854329858,16091394402435440271,13115009722646132225,18414943376637033046,2157429799954406230,6925961190354284352,901007]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_35 : List (List Nat) := [[w171,w4,w2,w11,w96,w46],[w171,w278,w4,w2,w11,w46],[w151,w2,w10,w11,w46,w36],[w21,w151,w2,w11,w46,w36],[w27,w151,w2,w11,w46,w36],[w30,w151,w2,w11,w46,w36],[w154,w151,w2,w11,w46,w36],[w155,w151,w2,w11,w46,w36],[w4,w597,w151,w11,w46,w36],[w4,w2,w598,w11,w46,w36],[w23,w4,w151,w11,w46,w36],[w23,w4,w2,w11,w46,w36],[w23,w4,w11,w46,w36],[w4,w160,w2,w11,w46,w36],[w161,w4,w2,w11,w46,w36],[w4,w599,w2,w11,w46,w36],[w202,w4,w2,w11,w46,w36],[w4,w151,w2,w25,w46,w36],[w28,w4,w151,w2,w46,w36],[w4,w151,w2,w79,w46,w36],[w158,w4,w151,w2,w46,w36],[w3,w160,w2,w10,w11,w46],[w28,w3,w151,w2,w10,w46],[w62,w151,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_35 : LevelN true s12_T 5 s12_d_5_35 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 48 [718889150183382515,135055341045014365,1288012029919545550,14996419419190599152,17442968096393265631,16113243622893105437,1233406440387101969,16082668669835914492,16083315684266451985,511003981585]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_36 : List (List Nat) := [[w3,w600,w151,w2,w11,w46],[w3,w151,w2,w229,w11,w46],[w21,w3,w160,w2,w11,w46],[w21,w161,w3,w2,w11,w46],[w28,w21,w3,w151,w2,w46],[w151,w78,w2,w11,w46],[w601,w3,w151,w2,w11,w46],[w23,w3,w27,w151,w11,w46],[w23,w3,w27,w11,w46],[w3,w27,w151,w2,w25,w46],[w28,w3,w27,w151,w2,w46],[w23,w30,w3,w2,w11,w46],[w23,w30,w3,w11,w46],[w30,w3,w151,w2,w25,w46],[w28,w30,w3,w151,w2,w46],[w3,w4,w597,w160,w11,w46],[w602,w3,w4,w597,w11,w46],[w3,w4,w597,w151,w25,w46],[w28,w3,w4,w597,w151,w46],[w3,w4,w2,w603,w11,w46],[w28,w3,w4,w2,w598,w46],[w51,w4,w151,w2,w11,w46],[w23,w51,w4,w151,w11,w46],[w23,w3,w4,w160,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_36 : LevelN true s12_T 5 s12_d_5_36 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 61 [8035370877654530720,4551779349134442183,7735514963397057023,16092998770157018942,16071657395341622801,16136711869612817937,2159107569268682785,188924813570596800,11625525599713230271,13051958503796684319,22198]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_37 : List (List Nat) := [[w602,w23,w3,w4,w11,w46],[w23,w3,w4,w151,w25,w46],[w28,w23,w3,w4,w151,w46],[w3,w4,w2,w163,w11,w46],[w28,w23,w3,w4,w2,w46],[w23,w51,w4,w11,w46],[w23,w3,w4,w11,w46,w604],[w23,w3,w4,w163,w11,w46],[w23,w3,w4,w25,w46],[w23,w3,w4,w11,w46,w394],[w28,w23,w3,w4,w11,w46],[w28,w23,w3,w4,w46],[w4,w151,w2,w11,w96,w46],[w4,w160,w2,w11,w96,w46],[w3,w4,w159,w11,w46],[w3,w4,w605,w2,w11,w46],[w268,w3,w4,w151,w2,w46],[w401,w4,w151,w2,w11,w46],[w3,w4,w606,w2,w11,w46],[w28,w99,w4,w151,w2,w46],[w28,w3,w189,w151,w2,w46],[w28,w3,w607,w151,w2,w46],[w608,w3,w4,w2,w11,w150],[w167,w609,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_37 : LevelN true s12_T 5 s12_d_5_37 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 64 [17419274326240573109,7742283690488586781,17302258167796736479,16109971779411995611,17648036680866592289,16132208304660091165,6266230388815799073,2160229332268219099,2158806560979328898,1287760465768914929,12943125434013893365,2]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_38 : List (List Nat) := [[w608,w3,w152,w4,w2,w11],[w609,w3,w610,w2,w11,w46],[w171,w4,w2,w11,w407,w46],[w171,w609,w53,w2,w11,w46],[w4,w2,w611,w11,w150,w36],[w3,w4,w2,w612,w11,w150],[w99,w4,w2,w611,w11,w46],[w3,w152,w4,w2,w612,w11],[w171,w4,w2,w11,w477,w46],[w613,w4,w2,w11,w46,w36],[w4,w2,w612,w11,w46,w36],[w614,w4,w2,w11,w46,w36],[w4,w2,w615,w11,w46,w36],[w542,w4,w2,w11,w46,w36],[w4,w2,w611,w25,w46,w36],[w28,w4,w2,w611,w46,w36],[w4,w2,w611,w79,w46,w36],[w158,w4,w2,w611,w46,w36],[w613,w3,w4,w2,w25,w46],[w28,w613,w3,w4,w2,w46],[w3,w4,w2,w616,w11,w46],[w309,w3,w4,w2,w611,w46],[w53,w4,w2,w611,w11,w46],[w3,w617,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_38 : LevelN true s12_T 5 s12_d_5_38 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 13 [6562622014610952203,9095460565471]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_39 : List (List Nat) := [[w4,w2,w611,w11,w477,w46],[w4,w2,w612,w11,w477,w46],[w3,w618,w2,w611,w11,w46],[w3,w165,w2,w11,w46],[w28,w99,w4,w2,w611,w46],[w28,w3,w4,w230,w611,w46],[w4,w166,w2,w11,w46,w36],[w3,w27,w166,w2,w11,w46],[w4,w2,w619,w11,w46,w36],[w620,w4,w78,w2,w11,w46],[w620,w53,w4,w2,w11,w46],[w171,w4,w78,w2,w11,w150],[w62,w4,w2,w11,w46,w150],[w3,w4,w2,w621,w11,w46],[w21,w167,w3,w2,w11,w46],[w3,w27,w2,w11,w38,w150],[w42,w3,w4,w11,w46,w150],[w3,w4,w2,w11,w35,w150],[w3,w4,w2,w11,w304,w150],[w105,w167,w3,w2,w11,w46],[w4,w78,w2,w11,w150],[w3,w4,w2,w11,w55,w150],[w171,w152,w4,w78,w2,w11],[w99,w4,w610,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_39 : LevelN true s12_T 5 s12_d_5_39 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 29 [16083231627294138123,17510264739607032625,17668148025456965124,2159376061092029213,665956912979]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_40 : List (List Nat) := [[w161,w99,w4,w2,w11,w46],[w99,w4,w2,w622,w11,w46],[w614,w99,w4,w2,w11,w46],[w152,w99,w27,w4,w2,w11],[w623,w152,w99,w4,w2,w11],[w152,w99,w4,w2,w11,w624],[w338,w152,w99,w4,w2,w11],[w4,w610,w2,w11,w46,w36],[w4,w2,w622,w11,w46,w36],[w625,w152,w4,w2,w11,w46],[w349,w152,w4,w2,w11,w46],[w626,w3,w610,w2,w11,w46],[w3,w152,w27,w610,w2,w11],[w105,w3,w610,w2,w11,w46],[w3,w27,w610,w2,w11,w46],[w278,w152,w4,w2,w11,w46],[w3,w152,w4,w159,w11,w46],[w161,w627,w3,w2,w11,w46],[w137,w152,w4,w2,w11,w46],[w3,w152,w165,w2,w11,w46],[w3,w152,w628,w2,w11,w46],[w152,w62,w4,w2,w11,w46],[w3,w629,w4,w2,w11,w46],[w630,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_40 : LevelN true s12_T 5 s12_d_5_40 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [16841636446194840031,3419109467477892896,10653319752955665916,6270020935822315803]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_41 : List (List Nat) := [[w3,w152,w27,w2,w11,w38],[w42,w3,w152,w4,w11,w46],[w3,w152,w4,w2,w11,w35],[w3,w152,w4,w2,w11,w304],[w152,w4,w78,w2,w11,w46],[w3,w152,w631,w4,w2,w11],[w152,w53,w4,w2,w11,w46],[w3,w152,w4,w2,w11,w55],[w632,w3,w152,w4,w2,w11],[w152,w401,w4,w2,w11,w46],[w155,w99,w4,w2,w11,w46],[w633,w99,w4,w2,w11,w46],[w634,w4,w2,w11,w46,w36],[w171,w4,w2,w153,w11,w46],[w42,w171,w4,w11,w46,w36],[w171,w4,w2,w11,w35,w36],[w4,w169,w2,w11,w46,w36],[w171,w27,w4,w2,w25,w36],[w4,w635,w2,w11,w46,w36],[w171,w4,w2,w11,w55,w36],[w28,w171,w4,w2,w57,w46],[w170,w3,w2,w10,w11,w46],[w30,w634,w3,w2,w11,w46],[w28,w634,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_41 : LevelN true s12_T 5 s12_d_5_41 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [13234445290836270576,16111843930186420400,3593787968985733377,441161993182710267]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_42 : List (List Nat) := [[w30,w171,w62,w2,w11,w46],[w28,w171,w62,w4,w2,w46],[w3,w4,w2,w636,w11,w46],[w171,w4,w2,w437,w11,w46],[w21,w170,w3,w2,w11,w46],[w42,w3,w637,w4,w11,w46],[w171,w78,w2,w11,w38,w46],[w42,w171,w3,w27,w11,w46],[w171,w53,w2,w11,w38,w46],[w42,w30,w171,w3,w11,w46],[w28,w42,w171,w3,w4,w46],[w28,w171,w3,w4,w2,w35],[w28,w171,w3,w4,w2,w304],[w105,w171,w53,w2,w11,w46],[w3,w4,w169,w2,w25,w46],[w28,w3,w4,w169,w2,w46],[w171,w4,w78,w2,w25,w46],[w28,w171,w4,w78,w2,w46],[w170,w3,w4,w2,w25,w46],[w28,w170,w3,w4,w2,w46],[w278,w53,w4,w2,w11,w46],[w171,w638,w53,w4,w2,w46],[w639,w171,w53,w4,w2,w46],[w171,w53,w4,w2,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_42 : LevelN true s12_T 5 s12_d_5_42 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 23 [8248046619094430175,2158686430968951263,17929601650967830371,9463819495519005]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_43 : List (List Nat) := [[w28,w171,w53,w4,w2,w46],[w28,w171,w3,w4,w2,w55],[w28,w640,w3,w4,w2,w46],[w137,w401,w4,w2,w11,w46],[w340,w171,w401,w4,w2,w46],[w28,w171,w401,w4,w2,w46],[w28,w641,w3,w4,w2,w46],[w28,w171,w349,w4,w2,w46],[w28,w642,w3,w4,w2,w46],[w28,w171,w278,w4,w2,w46],[w28,w171,w3,w4,w172,w46],[w28,w643,w3,w4,w2,w46],[w28,w171,w137,w4,w2,w46],[w28,w171,w3,w138,w2,w46],[w28,w171,w3,w129,w2,w46],[w223,w4,w2,w11,w46,w36],[w176,w4,w2,w153,w11,w46],[w644,w4,w2,w11,w46,w36],[w645,w4,w2,w11,w46,w36],[w42,w176,w4,w11,w46,w36],[w176,w4,w2,w11,w35,w36],[w646,w4,w2,w11,w46,w36],[w647,w4,w2,w11,w46,w36],[w176,w4,w2,w11,w55,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_43 : LevelN true s12_T 5 s12_d_5_43 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 15 [12957058915011087179,116791642930]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_44 : List (List Nat) := [[w176,w4,w2,w82,w11,w46],[w158,w3,w2,w10,w38,w46],[w3,w2,w10,w11,w35,w36],[w3,w2,w10,w11,w83,w46],[w3,w2,w10,w11,w377,w46],[w648,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w649,w36],[w3,w4,w2,w11,w650,w46],[w3,w4,w2,w651,w11,w46],[w158,w284,w3,w4,w2,w46],[w200,w4,w2,w11,w46,w36],[w62,w2,w11,w38,w46,w36],[w30,w62,w2,w11,w46,w36],[w155,w62,w2,w11,w46,w36],[w155,w62,w2,w11,w46],[w652,w4,w2,w11,w46,w36],[w155,w3,w2,w11,w507,w46],[w223,w4,w2,w153,w11,w46],[w3,w2,w153,w11,w38,w46],[w21,w34,w3,w38,w46,w36],[w21,w3,w2,w11,w35,w36],[w21,w3,w2,w11,w83,w46],[w155,w653,w3,w2,w11,w46],[w21,w34,w155,w3,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_44 : LevelN true s12_T 5 s12_d_5_44 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 36 [11977805961627242251,7145980270311841273,2157423725739456918,5259696251099799300,5855207225830687199,9]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_45 : List (List Nat) := [[w654,w2,w11,w38,w46,w36],[w4,w655,w2,w11,w46,w36],[w656,w3,w2,w11,w38,w46],[w244,w3,w2,w11,w46,w36],[w44,w4,w41,w11,w46,w36],[w42,w44,w4,w11,w46,w36],[w44,w4,w2,w11,w35,w36],[w39,w44,w4,w2,w11,w36],[w4,w2,w657,w11,w46,w36],[w44,w4,w2,w11,w43,w36],[w44,w248,w4,w2,w11,w36],[w248,w4,w2,w11,w46,w36],[w44,w278,w4,w2,w11,w46],[w278,w4,w2,w11,w46,w36],[w44,w27,w2,w11,w46,w36],[w30,w44,w2,w11,w46,w36],[w44,w154,w2,w11,w46,w36],[w155,w44,w2,w11,w46,w36],[w44,w4,w2,w25,w46,w36],[w28,w44,w4,w2,w46,w36],[w44,w4,w2,w79,w46,w36],[w158,w44,w4,w2,w46,w36],[w42,w3,w27,w11,w46,w36],[w3,w27,w2,w25,w38,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_45 : LevelN true s12_T 5 s12_d_5_45 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 22 [10177135588431491995,4746702732381247135,17771086764778462707,210256388059]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_46 : List (List Nat) := [[w3,w27,w2,w79,w38,w46],[w42,w30,w3,w11,w46,w36],[w30,w3,w2,w79,w38,w46],[w158,w30,w3,w2,w38,w46],[w42,w3,w154,w11,w46,w36],[w3,w154,w2,w79,w38,w46],[w42,w155,w3,w11,w46,w36],[w155,w3,w2,w79,w38,w46],[w158,w155,w3,w2,w38,w46],[w155,w3,w2,w38,w80,w46],[w34,w155,w3,w2,w38,w46],[w42,w155,w3,w2,w11,w46],[w42,w155,w3,w11,w46],[w155,w3,w2,w25,w38,w46],[w28,w155,w3,w2,w38,w46],[w3,w4,w2,w35,w80,w36],[w3,w4,w2,w83,w80,w46],[w3,w4,w2,w38,w55,w36],[w3,w4,w2,w38,w81,w46],[w3,w4,w2,w82,w38,w46],[w34,w3,w4,w2,w35,w36],[w34,w3,w4,w2,w83,w46],[w373,w34,w3,w4,w2,w46],[w3,w4,w41,w79,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_46 : LevelN true s12_T 5 s12_d_5_46 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 48 [2158985498815493167,17597606495145549684,16087695233473938461,17344521025594792257,4746595278562567197,17358031837361803692,6868831940561392669,17744116689954387442,9313970713154502498,169]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_47 : List (List Nat) := [[w3,w4,w41,w11,w35,w36],[w39,w3,w4,w41,w11,w36],[w3,w4,w41,w11,w83,w46],[w84,w3,w4,w41,w11,w46],[w3,w4,w2,w658,w11,w46],[w158,w42,w3,w4,w2,w46],[w42,w3,w4,w79,w38,w46],[w42,w3,w4,w11,w35,w36],[w39,w42,w3,w4,w11,w36],[w42,w3,w4,w11,w83,w46],[w84,w42,w3,w4,w11,w46],[w509,w42,w4,w11,w46,w36],[w42,w3,w4,w11,w46,w156],[w42,w3,w4,w658,w11,w46],[w42,w3,w4,w25,w46,w36],[w28,w42,w3,w4,w46,w36],[w42,w3,w4,w79,w46,w36],[w42,w3,w4,w79,w46],[w158,w42,w3,w4,w46,w36],[w158,w42,w3,w4,w46],[w3,w4,w659,w2,w11,w46],[w660,w3,w4,w2,w38,w46],[w645,w4,w2,w11,w35,w36],[w86,w3,w4,w2,w11,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_47 : LevelN true s12_T 5 s12_d_5_47 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 55 [14852613701119207487,11607361139965501269,12988908515242612639,1521636483559333367,11825882257869250041,17989531137916280311,9260559691764184093,10810707]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_48 : List (List Nat) := [[w3,w4,w172,w11,w46,w36],[w3,w4,w661,w11,w46,w36],[w3,w4,w661,w11,w46],[w662,w4,w2,w11,w46,w36],[w30,w143,w2,w11,w46,w36],[w155,w143,w2,w11,w46,w36],[w155,w663,w3,w2,w11,w46],[w664,w4,w2,w11,w46,w36],[w3,w4,w2,w665,w11,w46],[w34,w3,w4,w666,w2,w46],[w124,w3,w4,w2,w55,w36],[w124,w3,w4,w2,w81,w46],[w124,w3,w4,w2,w82,w46],[w667,w4,w2,w11,w46,w36],[w3,w4,w2,w79,w375,w46],[w3,w27,w2,w11,w90,w46],[w101,w56,w4,w2,w11,w46],[w423,w4,w2,w11,w46,w36],[w668,w4,w2,w11,w46,w36],[w3,w4,w2,w79,w217,w46],[w4,w669,w2,w11,w46,w36],[w158,w3,w236,w4,w2,w46],[w3,w4,w2,w79,w376,w46],[w3,w154,w2,w11,w90,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_48 : LevelN true s12_T 5 s12_d_5_48 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 12 [2357686489176550317,137314531]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_49 : List (List Nat) := [[w3,w4,w2,w79,w377,w46],[w158,w3,w670,w4,w2,w46],[w155,w423,w4,w2,w11,w46],[w3,w4,w2,w25,w377,w46],[w3,w671,w4,w2,w11,w46],[w155,w118,w4,w2,w11,w46],[w155,w3,w4,w2,w11,w55],[w672,w3,w4,w2,w11,w46],[w118,w4,w2,w11,w55,w36],[w320,w118,w4,w2,w11,w36],[w4,w474,w2,w11,w46,w36],[w118,w4,w2,w11,w537,w36],[w118,w673,w4,w2,w11,w36],[w673,w4,w2,w11,w46,w36],[w118,w137,w4,w2,w11,w46],[w137,w4,w2,w11,w46,w36],[w118,w4,w2,w25,w46,w36],[w28,w118,w4,w2,w46,w36],[w118,w4,w2,w79,w46,w36],[w158,w118,w4,w2,w46,w36],[w119,w3,w4,w2,w79,w46],[w3,w4,w2,w90,w80,w46],[w647,w4,w2,w11,w55,w36],[w125,w3,w4,w2,w11,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_49 : LevelN true s12_T 5 s12_d_5_49 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 17 [10095770435873273924,8237610500953422683,123103]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_50 : List (List Nat) := [[w3,w138,w2,w11,w46,w36],[w3,w674,w2,w11,w80,w46],[w3,w675,w2,w11,w46,w36],[w3,w675,w2,w11,w46],[w676,w4,w2,w11,w46,w36],[w158,w3,w4,w115,w2,w46],[w4,w2,w82,w64,w11,w46],[w158,w677,w3,w4,w2,w46],[w158,w34,w99,w4,w2,w46],[w34,w3,w4,w678,w2,w46],[w679,w4,w2,w11,w46,w36],[w680,w4,w2,w11,w46,w36],[w4,w2,w562,w11,w46,w36],[w3,w2,w174,w11,w46,w36],[w158,w3,w4,w453,w2,w46],[w3,w2,w175,w11,w46,w36],[w158,w3,w4,w681,w2,w46],[w682,w4,w2,w11,w46,w36],[w487,w4,w2,w11,w46,w36],[w99,w4,w2,w57,w11,w46],[w99,w4,w2,w683,w11,w46],[w176,w78,w2,w11,w38,w46],[w620,w3,w4,w2,w684,w46],[w685,w3,w166,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_50 : LevelN true s12_T 5 s12_d_5_50 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 17 [5899492439576447349,12805217110453247747,13721603616]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_51 : List (List Nat) := [[w3,w4,w686,w2,w11,w46],[w3,w4,w687,w2,w11,w55],[w102,w4,w687,w2,w11,w46],[w3,w4,w688,w2,w11,w46],[w176,w53,w4,w76,w2,w11],[w176,w53,w2,w11,w38,w46],[w105,w176,w53,w2,w11,w46],[w176,w689,w4,w2,w11,w46],[w176,w3,w4,w2,w434,w46],[w176,w3,w4,w2,w690,w46],[w176,w691,w4,w2,w11,w46],[w620,w3,w4,w2,w457,w46],[w176,w278,w4,w2,w11,w46],[w176,w3,w4,w449,w11,w46],[w692,w3,w4,w254,w2,w46],[w176,w3,w254,w2,w38,w46],[w3,w4,w2,w693,w11,w46],[w176,w482,w4,w2,w11,w46],[w176,w137,w4,w2,w11,w46],[w176,w3,w541,w2,w11,w46],[w692,w3,w4,w2,w694,w46],[w176,w3,w2,w695,w11,w46],[w176,w152,w4,w2,w11,w402],[w176,w99,w4,w2,w11,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_51 : LevelN true s12_T 5 s12_d_5_51 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 14 [9924157526963696155,11200563979]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_52 : List (List Nat) := [[w176,w3,w2,w10,w11,w35],[w696,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w649],[w697,w3,w4,w2,w11,w46],[w176,w698,w4,w2,w11,w46],[w176,w4,w2,w437,w11,w46],[w223,w4,w2,w437,w11,w46],[w223,w3,w2,w11,w38,w46],[w176,w62,w2,w11,w38,w46],[w30,w176,w62,w2,w11,w46],[w21,w34,w176,w3,w38,w46],[w21,w176,w3,w2,w11,w35],[w21,w176,w102,w4,w11,w46],[w176,w94,w4,w2,w11,w46],[w644,w94,w4,w2,w11,w46],[w644,w3,w2,w11,w38,w46],[w244,w176,w3,w2,w11,w46],[w176,w4,w2,w11,w96,w46],[w645,w3,w4,w41,w11,w46],[w42,w645,w3,w4,w11,w46],[w645,w4,w2,w11,w96,w46],[w645,w3,w248,w4,w2,w11],[w699,w3,w4,w41,w11,w46],[w42,w699,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_52 : LevelN true s12_T 5 s12_d_5_52 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 19 [17552487080547883787,16190452802621370132,1360]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_53 : List (List Nat) := [[w42,w176,w3,w27,w11,w46],[w176,w3,w27,w2,w25,w38],[w42,w30,w176,w3,w11,w46],[w176,w3,w4,w2,w35,w80],[w176,w3,w4,w2,w38,w55],[w34,w176,w3,w4,w2,w35],[w176,w3,w4,w41,w11,w35],[w39,w176,w3,w4,w41,w11],[w700,w3,w4,w2,w11,w46],[w176,w51,w4,w2,w11,w46],[w42,w176,w3,w4,w11,w35],[w39,w42,w176,w3,w4,w11],[w42,w701,w3,w4,w11,w46],[w42,w700,w3,w4,w11,w46],[w42,w176,w51,w4,w11,w46],[w42,w176,w3,w4,w25,w46],[w28,w42,w176,w3,w4,w46],[w176,w4,w2,w11,w35,w96],[w176,w3,w4,w172,w11,w46],[w176,w4,w2,w11,w407,w46],[w646,w4,w2,w11,w407,w46],[w176,w4,w88,w2,w11,w46],[w702,w3,w4,w2,w11,w46],[w124,w176,w3,w4,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_53 : LevelN true s12_T 5 s12_d_5_53 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 15 [6180650616539773551,63255381148300628]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_54 : List (List Nat) := [[w176,w4,w2,w11,w477,w46],[w647,w4,w2,w11,w477,w46],[w647,w3,w673,w4,w2,w11],[w176,w102,w4,w11,w80,w46],[w176,w4,w2,w11,w55,w477],[w176,w3,w138,w2,w11,w46],[w176,w4,w2,w64,w11,w46],[w703,w4,w2,w64,w11,w46],[w176,w102,w4,w2,w25,w46],[w28,w176,w102,w4,w2,w46],[w176,w3,w2,w174,w11,w46],[w34,w3,w4,w177,w46,w233],[w34,w3,w4,w98,w177,w46],[w34,w3,w4,w182,w177,w46],[w704,w34,w3,w4,w177,w46],[w705,w3,w4,w2,w25,w46],[w194,w3,w4,w177,w46],[w3,w4,w2,w182,w46,w394],[w3,w180,w2,w11,w177,w46],[w500,w3,w180,w2,w177,w46],[w3,w180,w2,w177,w46],[w500,w3,w4,w2,w181,w46],[w500,w3,w4,w2,w182,w46],[w500,w183,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_54 : LevelN true s12_T 5 s12_d_5_54 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 38 [5899548737721609739,10576851827213585433,13669865175024030175,18181559240280935182,16085821988275347236,2423377]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_55 : List (List Nat) := [[w99,w4,w2,w177,w46],[w3,w189,w2,w177,w46],[w3,w4,w230,w177,w46],[w187,w4,w2,w11,w46],[w704,w3,w4,w2,w182,w46],[w3,w4,w2,w182,w46,w706],[w704,w3,w180,w2,w177,w46],[w704,w183,w3,w4,w2,w46],[w187,w4,w2,w177,w46],[w4,w707,w2,w11,w46],[w708,w99,w4,w2,w46],[w708,w4,w707,w2,w46],[w709,w3,w4,w2,w710,w46],[w3,w4,w2,w25,w710,w46],[w711,w187,w4,w2,w11,w46],[w711,w3,w189,w2,w11,w46],[w711,w3,w4,w230,w11,w46],[w183,w3,w712,w4,w2,w46],[w711,w3,w180,w2,w11,w46],[w711,w99,w4,w2,w11,w46],[w3,w4,w190,w11,w46,w233],[w28,w34,w3,w4,w190,w46],[w34,w15,w4,w64,w11,w46],[w34,w3,w15,w178,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_55 : LevelN true s12_T 5 s12_d_5_55 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 51 [10643060702771565023,12819402654221586919,4346500893453806483,440785767119217119,4262127053007876687,11897933392263412027,17494273366351372767,16093083270817728029,2385]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_56 : List (List Nat) := [[w34,w3,w4,w193,w46],[w34,w3,w15,w189,w46],[w500,w3,w4,w2,w193,w46],[w713,w3,w4,w2,w193,w46],[w3,w4,w2,w193,w46,w394],[w3,w714,w4,w2,w25,w46],[w3,w15,w180,w2,w25,w46],[w715,w3,w4,w2,w25,w46],[w194,w3,w15,w4,w25,w46],[w227,w3,w15,w4,w2,w46],[w3,w714,w180,w2,w11,w46],[w709,w3,w714,w4,w2,w46],[w28,w3,w714,w4,w2,w46],[w28,w3,w15,w180,w2,w46],[w500,w3,w197,w4,w2,w46],[w99,w4,w716,w2,w11,w46],[w717,w99,w4,w2,w11,w46],[w99,w15,w184,w2,w11,w46],[w99,w15,w4,w185,w11,w46],[w192,w3,w2,w11,w46],[w28,w42,w3,w10,w38,w46],[w42,w3,w10,w11,w35,w46],[w3,w689,w2,w11,w38,w46],[w28,w718,w3,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_56 : LevelN true s12_T 5 s12_d_5_56 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 61 [6614886839259716443,17753716459783184219,7052503004683563913,7052520596819276553,218628411942641144,7052396196019200479,16120340006798203386,14645026051753639505,7052579180935498649,224517917]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_57 : List (List Nat) := [[w3,w10,w38,w403,w46],[w3,w2,w10,w11,w35,w394],[w99,w2,w10,w11,w38,w46],[w28,w3,w2,w10,w11,w35],[w28,w99,w2,w10,w38,w46],[w28,w68,w2,w10,w38,w46],[w28,w3,w2,w719,w38,w46],[w28,w3,w2,w10,w35,w38],[w39,w28,w3,w2,w10,w38],[w3,w264,w10,w11,w217,w46],[w3,w2,w10,w25,w217,w46],[w28,w3,w2,w10,w217,w46],[w30,w648,w3,w2,w11,w46],[w42,w30,w3,w11,w46],[w30,w3,w2,w25,w720,w46],[w28,w30,w3,w2,w720,w46],[w30,w3,w10,w11,w403,w46],[w30,w99,w2,w10,w11,w46],[w119,w648,w3,w2,w11,w46],[w42,w648,w3,w4,w11,w46],[w3,w721,w4,w2,w11,w46],[w648,w3,w4,w2,w25,w46],[w28,w648,w3,w4,w2,w46],[w722,w119,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_57 : LevelN true s12_T 5 s12_d_5_57 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 33 [13437518288354543546,16075878566220668409,1954365630546255201,159519979197172]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_58 : List (List Nat) := [[w42,w3,w4,w11,w649,w46],[w722,w42,w3,w4,w11,w46],[w42,w3,w4,w11,w46,w257],[w42,w3,w4,w258,w11,w46],[w42,w3,w4,w25,w46],[w28,w42,w3,w4,w46],[w3,w4,w2,w11,w723,w46],[w3,w724,w4,w2,w11,w46],[w724,w4,w2,w11,w46],[w3,w138,w2,w11,w46],[w3,w4,w172,w11,w46],[w28,w3,w698,w4,w2,w46],[w3,w4,w2,w69,w11,w46],[w4,w2,w283,w69,w11,w46],[w4,w2,w69,w11,w46],[w725,w4,w2,w283,w11,w46],[w28,w199,w3,w4,w2,w46],[w28,w284,w99,w4,w2,w46],[w28,w284,w68,w4,w2,w46],[w3,w689,w306,w2,w11,w46],[w3,w689,w4,w264,w11,w46],[w718,w99,w4,w2,w11,w46],[w726,w3,w4,w2,w11,w46],[w218,w3,w2,w10,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_58 : LevelN true s12_T 5 s12_d_5_58 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 34 [8788522135734024785,17988194613221976795,17993200928990186450,99286521629]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_59 : List (List Nat) := [[w227,w3,w4,w2,w10,w46],[w28,w218,w3,w2,w10,w46],[w28,w727,w3,w4,w2,w46],[w3,w728,w4,w2,w11,w46],[w28,w3,w180,w2,w10,w46],[w729,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w730,w46],[w92,w99,w2,w10,w11,w46],[w99,w4,w2,w719,w11,w46],[w202,w99,w2,w10,w11,w46],[w99,w4,w2,w731,w11,w46],[w732,w99,w4,w2,w11,w46],[w92,w68,w2,w10,w11,w46],[w68,w4,w2,w719,w11,w46],[w733,w3,w4,w2,w11,w46],[w106,w3,w62,w4,w11,w46],[w3,w4,w2,w11,w208,w46],[w734,w30,w3,w2,w11,w46],[w3,w62,w4,w2,w11,w209],[w3,w62,w211,w4,w2,w11],[w3,w200,w2,w11,w38,w46],[w3,w200,w4,w2,w11,w394],[w28,w3,w200,w4,w2,w11],[w44,w62,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_59 : LevelN true s12_T 5 s12_d_5_59 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 20 [4268258088180756879,231484311263048347,3855376839766495]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_60 : List (List Nat) := [[w735,w3,w2,w11,w38,w46],[w42,w3,w62,w11,w38,w46],[w3,w62,w2,w25,w38,w46],[w28,w3,w62,w2,w38,w46],[w3,w62,w2,w11,w35,w46],[w92,w3,w62,w2,w11,w46],[w30,w62,w53,w2,w11,w46],[w101,w30,w62,w2,w11,w46],[w30,w3,w216,w2,w11,w46],[w3,w62,w2,w11,w217,w46],[w62,w4,w2,w11,w402,w46],[w3,w4,w2,w11,w736,w46],[w3,w62,w2,w11,w391,w46],[w737,w62,w4,w2,w11,w46],[w738,w3,w4,w2,w11,w46],[w218,w3,w62,w2,w11,w46],[w194,w3,w62,w4,w11,w46],[w557,w62,w4,w2,w11,w46],[w3,w739,w4,w2,w11,w46],[w3,w62,w180,w2,w11,w46],[w99,w62,w4,w2,w11,w46],[w3,w212,w4,w2,w11,w46],[w62,w4,w59,w11,w46],[w62,w4,w2,w11,w46,w740]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_60 : LevelN true s12_T 5 s12_d_5_60 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 35 [2818675782320594416,3675837480663134687,13074476397822598969,13449562542576873906,59382373878]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_61 : List (List Nat) := [[w203,w62,w4,w2,w11,w46],[w204,w4,w2,w11,w46,w60],[w204,w62,w2,w38,w46],[w30,w204,w62,w2,w11,w46],[w30,w62,w2,w11,w569,w46],[w106,w62,w4,w11,w46],[w62,w4,w2,w25,w569,w46],[w62,w4,w2,w11,w206,w46],[w207,w62,w4,w2,w11,w46],[w62,w4,w2,w11,w46,w741],[w62,w4,w2,w11,w208,w46],[w734,w62,w2,w38,w46],[w734,w30,w62,w2,w11,w46],[w62,w4,w2,w11,w46,w209],[w62,w4,w2,w11,w209],[w62,w211,w4,w2,w11,w46],[w62,w211,w4,w2,w11],[w213,w4,w2,w11,w46,w60],[w210,w213,w4,w2,w11,w46],[w30,w213,w62,w2,w11,w46],[w28,w213,w62,w4,w2,w46],[w200,w4,w2,w11,w46,w60],[w200,w62,w2,w11,w38,w46],[w30,w200,w62,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_61 : LevelN true s12_T 5 s12_d_5_61 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 102 [17686162576462830905,1055656368118863645,17490135832728566348,1689377478325172928,15500823058493939185,18057946995266034459,15500819511138830109,10606516563670457657,17806652449421685215,17503811826431165683,9358385471727722240,2159145477193457552,16099568352040705848,2157929968810501505,2161571549658390376,9358207475497511736,17978897261593632246,11077]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_62 : List (List Nat) := [[w30,w200,w62,w2,w11],[w200,w62,w4,w2,w11,w394],[w28,w200,w62,w4,w2,w11],[w223,w4,w2,w11,w46,w60],[w62,w2,w11,w38,w46,w60],[w30,w62,w2,w11,w46,w60],[w155,w62,w2,w11,w46,w60],[w62,w4,w220,w11,w46],[w62,w4,w2,w221,w46],[w62,w4,w2,w222,w46],[w210,w223,w4,w2,w11,w46],[w210,w62,w2,w11,w38,w46],[w210,w30,w62,w2,w11,w46],[w210,w30,w62,w2,w11],[w210,w62,w4,w2,w11,w394],[w210,w28,w62,w4,w2,w11],[w223,w62,w2,w11,w38,w46],[w30,w223,w62,w2,w11,w46],[w742,w62,w2,w11,w38,w46],[w735,w62,w2,w11,w38,w46],[w42,w62,w11,w38,w46],[w62,w2,w25,w38,w46],[w28,w62,w2,w38,w46],[w62,w2,w11,w35,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_62 : LevelN true s12_T 5 s12_d_5_62 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 129 [6901799357310426931,16088541049973289652,2159946309268617601,1957714222964137960,16072943076324911643,3107098440816824640,12185201404144685535,5268645655562755577,2157515720868860383,16337848553786433305,16288945434136223219,16107438503878326827,14597452680925148561,16114839590222241265,11970038711340366481,12262081091702726937,10511167465747884667,10511287309832501933,690084910437441172]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_63 : List (List Nat) := [[w62,w2,w11,w35,w46],[w39,w62,w2,w11,w38,w46],[w92,w62,w2,w11,w46],[w30,w62,w216,w2,w11,w46],[w30,w743,w62,w2,w11,w46],[w234,w30,w62,w2,w11,w46],[w30,w62,w2,w11,w217,w46],[w62,w2,w11,w217,w46],[w92,w30,w62,w2,w11,w46],[w30,w62,w236,w2,w11,w46],[w30,w62,w2,w25,w11,w46],[w30,w62,w2,w11,w46,w394],[w500,w30,w62,w2,w11,w46],[w28,w30,w62,w2,w11,w46],[w62,w4,w2,w11,w736,w46],[w62,w2,w11,w391,w46],[w62,w4,w2,w25,w46,w394],[w738,w62,w4,w2,w11,w46],[w218,w62,w2,w11,w46],[w194,w62,w4,w11,w46],[w62,w739,w4,w2,w11,w46],[w62,w180,w2,w11,w46],[w500,w28,w62,w4,w2,w46],[w62,w212,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_63 : LevelN true s12_T 5 s12_d_5_63 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 107 [7384631911567491551,10812747683118311731,6421557335429125737,3110635715098967225,10837509943634817257,15994848482068864505,13732002563860667295,2157965151580233496,11664211654415657274,16083367360414736292,1987391316759018881,11665280274819295771,17771731182723441119,11300561455389]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_64 : List (List Nat) := [[w212,w4,w2,w11,w46],[w225,w4,w2,w11,w46],[w3,w744,w4,w2,w11,w46],[w30,w652,w3,w2,w11,w46],[w28,w652,w3,w4,w2,w46],[w30,w3,w2,w507,w217,w46],[w30,w3,w236,w2,w507,w46],[w30,w3,w2,w11,w745,w46],[w30,w3,w746,w2,w11,w46],[w34,w30,w3,w11,w507,w46],[w42,w30,w3,w11,w507,w46],[w30,w3,w2,w25,w507,w46],[w28,w30,w3,w2,w507,w46],[w3,w102,w4,w11,w507,w46],[w3,w51,w4,w11,w507,w46],[w3,w4,w2,w11,w747,w46],[w3,w748,w4,w2,w11,w46],[w748,w4,w2,w11,w46],[w3,w749,w4,w2,w11,w46],[w749,w4,w2,w11,w46],[w750,w4,w2,w11,w46],[w3,w2,w437,w11,w38,w46],[w42,w3,w229,w11,w38,w46],[w3,w2,w229,w38,w521,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_64 : LevelN true s12_T 5 s12_d_5_64 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 42 [9880321996158017017,3139768298532410329,2159924900697127211,12822107929036515801,2493106997897057011,63367404888543]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_65 : List (List Nat) := [[w751,w3,w2,w229,w38,w46],[w3,w2,w228,w11,w38,w46],[w752,w3,w2,w11,w38,w46],[w3,w2,w229,w25,w38,w46],[w3,w2,w229,w25,w38],[w28,w3,w2,w229,w38,w46],[w3,w2,w229,w11,w35,w38],[w39,w3,w2,w229,w11,w38],[w3,w2,w229,w11,w391,w46],[w3,w4,w2,w753,w521,w46],[w3,w4,w2,w229,w25,w521],[w754,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w521,w46],[w748,w4,w2,w229,w11,w46],[w3,w4,w172,w229,w11,w46],[w520,w751,w3,w4,w2,w46],[w3,w180,w2,w229,w11,w46],[w3,w4,w2,w229,w25,w394],[w99,w4,w2,w229,w11,w46],[w3,w4,w230,w229,w11,w46],[w44,w3,w2,w232,w11,w46],[w34,w3,w232,w38,w46],[w42,w3,w232,w11,w46],[w3,w2,w232,w25,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_65 : LevelN true s12_T 5 s12_d_5_65 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 41 [12086156969648987635,11105307864719735347,2160243609216081834,14564070624786774698,16262113287290616081,728693874161]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_66 : List (List Nat) := [[w39,w3,w2,w232,w11,w46],[w21,w34,w44,w3,w38,w46],[w21,w3,w102,w11,w38,w46],[w21,w34,w3,w11,w35,w46],[w21,w34,w3,w102,w38,w46],[w21,w34,w3,w38,w46,w233],[w21,w34,w3,w98,w38,w46],[w21,w34,w3,w35,w38,w46],[w21,w34,w3,w35,w46],[w39,w21,w34,w3,w38,w46],[w92,w21,w34,w3,w46],[w21,w3,w51,w11,w38,w46],[w21,w42,w3,w11,w35,w46],[w21,w3,w230,w38,w46],[w126,w3,w53,w2,w11,w46],[w101,w126,w3,w2,w11,w46],[w234,w126,w3,w2,w11,w46],[w126,w3,w236,w2,w11,w46],[w755,w30,w3,w2,w11,w46],[w235,w30,w3,w2,w11,w46],[w34,w30,w126,w3,w11,w46],[w756,w30,w3,w2,w11,w46],[w30,w238,w3,w2,w11,w46],[w21,w34,w234,w30,w3,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_66 : LevelN true s12_T 5 s12_d_5_66 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 70 [17947348220206243635,17950697967775250973,18022826351600933661,13371555647740555743,8977470520196472311,2157763110949597417,12212524268061319113,3123511438268672270,2158133646260379129,2158827168721662795,12817080840940019499,2569739766]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_67 : List (List Nat) := [[w21,w757,w30,w3,w11,w46],[w21,w3,w2,w25,w217,w46],[w192,w30,w3,w2,w11,w46],[w21,w30,w278,w2,w11,w46],[w21,w30,w3,w172,w11,w46],[w92,w21,w3,w236,w2,w46],[w92,w21,w34,w30,w3,w46],[w34,w42,w30,w3,w11,w46],[w21,w34,w428,w3,w11,w46],[w21,w34,w758,w3,w11,w46],[w21,w30,w3,w102,w11,w46],[w21,w34,w30,w3,w25,w46],[w28,w21,w34,w30,w3,w46],[w30,w3,w2,w11,w759,w46],[w21,w194,w30,w3,w11,w46],[w760,w30,w3,w2,w11,w46],[w761,w30,w3,w2,w11,w46],[w21,w30,w99,w2,w11,w46],[w21,w30,w3,w230,w11,w46],[w42,w3,w102,w4,w11,w46],[w42,w3,w4,w11,w46,w233],[w42,w3,w4,w98,w11,w46],[w28,w34,w42,w3,w4,w46],[w21,w3,w102,w115,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_67 : LevelN true s12_T 5 s12_d_5_67 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 32 [12817236971740061588,16121197343135178231,6205390170596702129,16085907122920468985,2159223482248721057,11000731]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_68 : List (List Nat) := [[w21,w3,w102,w4,w25,w46],[w28,w21,w3,w102,w4,w46],[w28,w21,w34,w3,w115,w46],[w21,w34,w291,w3,w11,w46],[w21,w34,w4,w64,w11,w46],[w21,w34,w3,w391,w46],[w3,w2,w762,w11,w391,w46],[w3,w4,w2,w522,w25,w46],[w21,w218,w3,w2,w25,w46],[w227,w21,w3,w4,w2,w46],[w21,w3,w488,w4,w11,w46],[w28,w760,w3,w4,w2,w46],[w3,w763,w180,w2,w11,w46],[w28,w21,w3,w180,w2,w46],[w239,w3,w4,w2,w11,w46],[w21,w202,w3,w2,w11,w46],[w99,w212,w4,w2,w11,w46],[w239,w99,w4,w2,w11,w46],[w239,w4,w2,w11,w46],[w21,w202,w99,w2,w11,w46],[w21,w99,w4,w185,w11,w46],[w21,w325,w3,w4,w11,w46],[w764,w3,w4,w2,w25,w46],[w3,w180,w2,w11,w765,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_68 : LevelN true s12_T 5 s12_d_5_68 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 42 [1054037886742952281,17602915065080254924,12856121005244045853,16111705860888446320,12817064300969170849,1365637017894319562]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_69 : List (List Nat) := [[w3,w317,w2,w11,w765,w46],[w766,w4,w2,w11,w46],[w767,w768,w4,w2,w11,w46],[w768,w4,w2,w11,w46],[w28,w99,w4,w769,w2,w46],[w28,w3,w4,w770,w2,w46],[w3,w4,w2,w25,w771,w46],[w3,w772,w2,w174,w11,w46],[w3,w180,w772,w2,w11,w46],[w99,w4,w772,w2,w11,w46],[w3,w189,w772,w2,w11,w46],[w773,w3,w4,w2,w25,w46],[w19,w3,w180,w2,w25,w46],[w227,w19,w3,w4,w2,w11],[w3,w4,w774,w2,w25,w46],[w227,w19,w3,w4,w2,w46],[w28,w3,w4,w774,w2,w46],[w773,w3,w180,w2,w11,w46],[w28,w773,w3,w4,w2,w46],[w28,w19,w3,w180,w2,w46],[w775,w99,w4,w2,w11,w46],[w19,w99,w189,w2,w11,w46],[w99,w776,w4,w2,w11,w46],[w777,w99,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_69 : LevelN true s12_T 5 s12_d_5_69 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 8 [256147605336075]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_70 : List (List Nat) := [[w19,w99,w184,w2,w11,w46],[w44,w654,w2,w11,w38,w46],[w778,w3,w2,w11,w38,w46],[w42,w3,w654,w11,w38,w46],[w28,w3,w654,w2,w38,w46],[w737,w4,w654,w2,w11,w46],[w779,w3,w4,w2,w11,w46],[w99,w4,w654,w2,w11,w46],[w3,w4,w780,w2,w11,w46],[w3,w94,w2,w11,w38,w46],[w241,w99,w4,w2,w11,w46],[w28,w241,w3,w2,w38,w46],[w242,w3,w2,w11,w38,w46],[w3,w781,w2,w11,w38,w46],[w782,w241,w3,w2,w38,w46],[w42,w241,w3,w11,w38,w46],[w241,w3,w2,w11,w35,w38],[w39,w241,w3,w2,w11,w38],[w244,w44,w3,w2,w11,w46],[w42,w244,w3,w11,w46],[w244,w3,w2,w11,w35,w46],[w39,w244,w3,w2,w11,w46],[w778,w244,w3,w2,w11,w46],[w242,w244,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_70 : LevelN true s12_T 5 s12_d_5_70 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 36 [5431002165467336335,14636128898881948491,2161360444866633200,12686554250874845915,16069093586229124920,471724225]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_71 : List (List Nat) := [[w783,w244,w3,w2,w11,w46],[w42,w3,w784,w11,w35,w46],[w99,w4,w780,w2,w11,w46],[w3,w4,w41,w25,w416,w46],[w3,w4,w41,w11,w383,w46],[w443,w3,w4,w41,w11,w46],[w42,w3,w4,w25,w416,w46],[w42,w3,w4,w11,w383,w46],[w443,w42,w3,w4,w11,w46],[w106,w3,w4,w25,w38,w46],[w106,w3,w4,w11,w35,w46],[w39,w106,w3,w4,w11,w46],[w110,w3,w4,w2,w38,w46],[w44,w3,w112,w2,w11,w38],[w384,w44,w3,w41,w11,w46],[w3,w27,w2,w11,w38,w43],[w3,w4,w41,w11,w46,w43],[w42,w3,w4,w11,w46,w43],[w785,w3,w4,w11,w38,w46],[w3,w4,w2,w25,w38,w43],[w3,w4,w2,w11,w35,w43],[w3,w248,w27,w2,w11,w38],[w3,w248,w4,w41,w11,w46],[w42,w3,w248,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_71 : LevelN true s12_T 5 s12_d_5_71 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 63 [3006147382522011395,8813954846801707487,18048553350436595477,15208085727844711453,1123630582605332959,1974760126961023072,13970144011382051275,10096495755264122631,639455]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_72 : List (List Nat) := [[w3,w248,w4,w2,w25,w38],[w3,w248,w4,w2,w11,w35],[w39,w3,w248,w4,w2,w11],[w124,w44,w3,w41,w11,w46],[w786,w3,w2,w11,w38,w46],[w44,w78,w2,w11,w38,w46],[w42,w44,w3,w27,w11,w46],[w787,w3,w2,w11,w38,w46],[w44,w53,w2,w11,w38,w46],[w44,w3,w180,w2,w11,w46],[w30,w44,w3,w41,w11,w46],[w42,w30,w44,w3,w11,w46],[w30,w44,w3,w2,w11,w35],[w44,w3,w4,w41,w25,w46],[w28,w44,w3,w4,w41,w46],[w119,w44,w3,w2,w11,w46],[w44,w51,w4,w2,w11,w46],[w42,w44,w51,w4,w11,w46],[w42,w44,w3,w4,w25,w46],[w28,w42,w44,w3,w4,w46],[w28,w44,w3,w4,w2,w35],[w44,w4,w2,w11,w96,w46],[w218,w44,w3,w2,w11,w46],[w788,w44,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_72 : LevelN true s12_T 5 s12_d_5_72 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 26 [18356682410748920287,12402345857232399558,13970073813906080223,17369161098849951227,3145702429]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_73 : List (List Nat) := [[w309,w44,w3,w4,w2,w46],[w44,w789,w4,w2,w11,w46],[w44,w3,w4,w172,w11,w46],[w44,w3,w4,w2,w11,w408],[w44,w3,w4,w112,w2,w11],[w613,w44,w3,w2,w11,w46],[w30,w3,w2,w657,w11,w46],[w3,w4,w2,w790,w11,w46],[w28,w3,w4,w2,w657,w46],[w645,w3,w4,w2,w11,w43],[w44,w3,w27,w2,w11,w43],[w167,w44,w3,w2,w11,w46],[w785,w44,w3,w4,w11,w46],[w44,w3,w4,w2,w25,w43],[w791,w44,w3,w4,w2,w46],[w44,w3,w792,w2,w11,w46],[w84,w3,w248,w4,w2,w11],[w44,w3,w248,w27,w2,w11],[w44,w3,w248,w4,w2,w25],[w248,w278,w4,w2,w11,w46],[w3,w248,w4,w2,w11,w624],[w338,w3,w248,w4,w2,w11],[w3,w248,w4,w2,w25,w11],[w500,w3,w248,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_73 : LevelN true s12_T 5 s12_d_5_73 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 9 [7870183251502637067]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_74 : List (List Nat) := [[w44,w3,w27,w2,w25,w46],[w28,w44,w3,w27,w2,w46],[w44,w3,w4,w2,w793,w46],[w44,w53,w4,w2,w11,w46],[w30,w44,w53,w2,w11,w46],[w30,w44,w3,w2,w25,w46],[w28,w30,w44,w3,w2,w46],[w44,w102,w4,w2,w11,w46],[w794,w3,w4,w2,w11,w46],[w3,w795,w4,w2,w11,w46],[w282,w44,w3,w2,w11,w46],[w44,w3,w4,w2,w267,w46],[w268,w44,w3,w4,w2,w46],[w796,w3,w4,w2,w11,w46],[w797,w3,w4,w2,w11,w46],[w44,w401,w4,w2,w11,w46],[w798,w3,w4,w2,w11,w46],[w44,w4,w2,w11,w402,w46],[w28,w44,w3,w4,w2,w25],[w798,w3,w4,w2,w25,w46],[w44,w4,w2,w25,w402,w46],[w799,w3,w4,w2,w11,w46],[w44,w557,w4,w2,w11,w46],[w44,w99,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_74 : LevelN true s12_T 5 s12_d_5_74 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 20 [3478046324212844191,5545608818776]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_75 : List (List Nat) := [[w28,w44,w99,w4,w2,w46],[w664,w3,w2,w11,w38,w46],[w3,w2,w526,w11,w38,w46],[w3,w88,w2,w11,w38,w46],[w88,w2,w11,w38,w46],[w124,w3,w2,w38,w55,w46],[w39,w124,w3,w41,w11,w46],[w42,w124,w3,w11,w35,w46],[w42,w3,w78,w11,w38,w46],[w3,w78,w2,w25,w38,w46],[w28,w3,w78,w2,w38,w46],[w252,w78,w2,w11,w38,w46],[w252,w78,w2,w38,w46],[w800,w78,w2,w38,w46],[w801,w78,w2,w11,w38,w46],[w250,w78,w2,w11,w38,w46],[w786,w78,w2,w11,w38,w46],[w101,w78,w2,w11,w38,w46],[w42,w78,w11,w38,w46],[w78,w2,w25,w11,w38,w46],[w78,w2,w25,w38,w46],[w500,w78,w2,w11,w38,w46],[w28,w78,w2,w38,w46],[w78,w2,w11,w35,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_75 : LevelN true s12_T 5 s12_d_5_75 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 119 [11210789579252583170,12211819425910338025,16082621516349293023,2159109544268799681,15122853679875189756,3139521174199122352,3107082223029008747,17956612378255891954,10651540639276289309,2157753234194561516,7862705615429040413,7722313921003855353,11064173265137138539,7754387061589257131,16803206878085223225,634237296113]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_76 : List (List Nat) := [[w39,w78,w2,w11,w38,w46],[w802,w3,w2,w25,w38,w46],[w802,w3,w2,w11,w35,w46],[w30,w3,w2,w25,w38,w46],[w28,w30,w3,w2,w38,w46],[w42,w263,w3,w27,w11,w46],[w42,w3,w27,w25,w38,w46],[w42,w3,w27,w11,w35,w46],[w39,w42,w3,w27,w11,w46],[w42,w3,w51,w27,w11,w46],[w42,w803,w3,w27,w11,w46],[w42,w3,w27,w11,w46,w257],[w42,w3,w27,w258,w11,w46],[w42,w299,w3,w27,w11,w46],[w42,w260,w3,w27,w11,w46],[w47,w42,w3,w27,w11,w46],[w42,w3,w27,w25,w11,w46],[w42,w3,w27,w25,w46],[w500,w42,w3,w27,w11,w46],[w28,w42,w3,w27,w46],[w123,w3,w27,w2,w25,w46],[w3,w262,w2,w11,w38,w46],[w42,w804,w3,w4,w11,w46],[w804,w3,w4,w2,w11,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_76 : LevelN true s12_T 5 s12_d_5_76 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 66 [266258387285097139,16111295476365393199,12474398883968669649,15123031602350510559,17437126277632695805,7214193421976538653,18145530241725898233,12030312932718669085,16824126723621330811,3431073374107441072,5833068736269]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_77 : List (List Nat) := [[w42,w3,w4,w805,w11,w46],[w42,w3,w4,w25,w46,w528],[w28,w42,w3,w4,w46,w528],[w42,w3,w4,w793,w46],[w309,w42,w3,w4,w46],[w42,w3,w53,w4,w11,w46],[w3,w53,w4,w2,w11,w35],[w3,w4,w2,w217,w35,w46],[w3,w236,w4,w2,w35,w46],[w42,w806,w3,w4,w11,w46],[w42,w30,w3,w4,w25,w46],[w28,w42,w30,w3,w4,w46],[w3,w53,w2,w217,w38,w46],[w42,w30,w3,w53,w11,w46],[w3,w53,w2,w38,w80,w46],[w34,w3,w53,w2,w38,w46],[w3,w53,w41,w11,w38,w46],[w42,w3,w53,w11,w38,w46],[w3,w53,w2,w25,w38,w46],[w28,w3,w53,w2,w38,w46],[w3,w53,w2,w11,w35,w38],[w39,w3,w53,w2,w11,w38],[w3,w2,w264,w217,w38,w46],[w34,w30,w3,w264,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_77 : LevelN true s12_T 5 s12_d_5_77 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 28 [12068054621549730591,16275842999067422297,2159161422446861813,16275934415287074686,167]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_78 : List (List Nat) := [[w42,w30,w3,w264,w11,w46],[w30,w3,w2,w38,w807,w46],[w808,w30,w3,w2,w38,w46],[w330,w30,w3,w2,w11,w46],[w423,w3,w2,w11,w38,w46],[w34,w3,w264,w38,w46],[w3,w2,w809,w11,w38,w46],[w28,w3,w2,w264,w38,w46],[w3,w236,w2,w217,w38,w46],[w3,w180,w2,w11,w217,w46],[w42,w30,w3,w11,w217,w46],[w757,w30,w3,w2,w38,w46],[w30,w810,w3,w2,w11,w46],[w42,w30,w3,w236,w11,w46],[w30,w3,w2,w811,w38,w46],[w30,w810,w3,w236,w2,w46],[w3,w180,w2,w38,w80,w46],[w3,w180,w41,w11,w46],[w42,w3,w180,w11,w46],[w28,w3,w180,w2,w38,w46],[w3,w180,w2,w11,w35,w46],[w3,w265,w2,w11,w38,w46],[w34,w30,w3,w38,w80,w46],[w42,w30,w3,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_78 : LevelN true s12_T 5 s12_d_5_78 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 35 [14547154154243890675,13428561507213036716,17647911569624714440,16275785784626159590,16363286306301]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_79 : List (List Nat) := [[w30,w3,w2,w11,w38,w55],[w320,w30,w3,w2,w11,w38],[w812,w3,w2,w38,w80,w46],[w30,w3,w265,w2,w38,w46],[w3,w265,w2,w38,w80,w46],[w42,w30,w3,w38,w80,w46],[w30,w3,w2,w35,w38,w80],[w39,w30,w3,w2,w38,w80],[w30,w3,w2,w38,w55,w80],[w30,w3,w2,w38,w55,w46],[w30,w3,w2,w38,w55],[w320,w30,w3,w2,w38,w80],[w396,w30,w3,w2,w38,w46],[w30,w428,w3,w2,w38,w46],[w397,w30,w3,w2,w38,w46],[w30,w3,w2,w98,w38,w46],[w34,w42,w30,w3,w38,w46],[w34,w30,w3,w2,w35,w38],[w39,w34,w30,w3,w2,w38],[w30,w3,w41,w25,w38,w46],[w28,w30,w3,w41,w38,w46],[w39,w30,w3,w41,w11,w46],[w42,w30,w3,w2,w11,w35],[w30,w806,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_79 : LevelN true s12_T 5 s12_d_5_79 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 42 [17428923897415131615,15273362061265730032,1089299053324219306,16275911967652940715,17415979138519071257,310941862323892198]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_80 : List (List Nat) := [[w30,w3,w51,w2,w11,w46],[w7,w42,w30,w3,w11,w46],[w42,w30,w3,w11,w46,w624],[w42,w338,w30,w3,w11,w46],[w42,w30,w3,w2,w25,w46],[w28,w42,w30,w3,w2,w46],[w42,w30,w263,w3,w11,w46],[w42,w30,w3,w25,w38,w46],[w28,w42,w30,w3,w38,w46],[w42,w30,w3,w11,w35,w46],[w42,w30,w3,w11,w35],[w39,w42,w30,w3,w11,w46],[w42,w30,w806,w3,w11,w46],[w330,w42,w30,w3,w11,w46],[w813,w42,w30,w3,w11,w46],[w42,w30,w3,w51,w11,w46],[w509,w42,w30,w3,w11,w46],[w42,w30,w803,w3,w11,w46],[w814,w42,w30,w3,w11,w46],[w42,w30,w3,w11,w46,w257],[w815,w42,w30,w3,w11,w46],[w42,w30,w3,w258,w11,w46],[w42,w30,w816,w3,w11,w46],[w42,w30,w299,w3,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_80 : LevelN true s12_T 5 s12_d_5_80 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 57 [2158334586838441813,2160160046229177423,2160354607080534367,6332588270617210719,12822196421803315470,17428806441823756053,17428859218343960057,15123068985612629692,17428666687481126394,3471696981918756339,93470823820785]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_81 : List (List Nat) := [[w782,w42,w30,w3,w11,w46],[w42,w30,w260,w3,w11,w46],[w47,w42,w30,w3,w11,w46],[w42,w30,w3,w25,w11,w46],[w42,w30,w3,w25,w46],[w42,w30,w3,w11,w46,w394],[w500,w42,w30,w3,w11,w46],[w28,w42,w30,w3,w11,w46],[w28,w42,w30,w3,w46],[w30,w3,w2,w267,w38,w46],[w268,w30,w3,w2,w38,w46],[w30,w3,w303,w2,w11,w46],[w123,w30,w3,w2,w11,w46],[w28,w30,w3,w2,w25,w38],[w30,w3,w2,w38,w403,w46],[w123,w30,w3,w2,w25,w46],[w123,w30,w3,w2,w38,w46],[w30,w3,w2,w25,w35,w38],[w39,w30,w3,w2,w25,w38],[w30,w3,w2,w11,w406,w46],[w30,w99,w2,w11,w38,w46],[w28,w30,w99,w2,w38,w46],[w28,w30,w68,w2,w38,w46],[w30,w3,w2,w230,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_81 : LevelN true s12_T 5 s12_d_5_81 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 58 [17871091944259977951,16113930014249923613,8876645385904782082,18406123913533906811,6895567188927832018,1359917760257207797,3743017997671855856,17793963952557727220,3311819041369094074,2159017672446195985,2816046626763467]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_82 : List (List Nat) := [[w28,w30,w3,w2,w35,w38],[w39,w28,w30,w3,w2,w38],[w39,w30,w3,w2,w11,w35],[w39,w30,w3,w2,w288,w38],[w42,w118,w3,w4,w11,w46],[w119,w3,w2,w25,w38,w46],[w39,w119,w3,w2,w11,w46],[w3,w102,w4,w38,w80,w46],[w34,w3,w4,w35,w80,w46],[w3,w51,w4,w11,w80,w46],[w42,w3,w4,w11,w55,w46],[w320,w42,w3,w4,w11,w46],[w119,w3,w2,w38,w55,w46],[w3,w51,w4,w38,w80,w46],[w42,w3,w4,w35,w80,w46],[w42,w3,w4,w38,w55,w46],[w812,w3,w2,w38,w55,w46],[w3,w317,w2,w38,w80,w46],[w3,w4,w2,w11,w35,w233],[w4,w2,w64,w11,w38,w46],[w3,w4,w2,w98,w11,w35],[w39,w3,w4,w2,w98,w11],[w34,w218,w3,w2,w38,w46],[w34,w99,w4,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_82 : LevelN true s12_T 5 s12_d_5_82 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 41 [3391680745766604715,6318235675645696873,8933450314139277841,16085460086753915359,3311010900591114673,4247942983587924769]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_83 : List (List Nat) := [[w34,w3,w189,w2,w38,w46],[w28,w34,w3,w4,w2,w35],[w34,w278,w4,w2,w11,w46],[w34,w291,w3,w2,w38,w46],[w34,w3,w4,w2,w35,w233],[w34,w4,w2,w64,w38,w46],[w34,w3,w2,w178,w38,w46],[w34,w3,w4,w2,w98,w35],[w4,w2,w98,w64,w38,w46],[w328,w4,w2,w98,w38,w46],[w3,w2,w98,w178,w38,w46],[w42,w3,w4,w98,w38,w46],[w3,w4,w2,w98,w35,w38],[w39,w3,w4,w2,w98,w38],[w34,w42,w3,w4,w35,w46],[w92,w34,w42,w3,w4,w46],[w92,w34,w3,w4,w2,w35],[w34,w278,w4,w2,w38,w46],[w92,w279,w3,w4,w2,w46],[w92,w34,w278,w4,w2,w46],[w92,w34,w287,w4,w2,w46],[w92,w34,w3,w189,w2,w46],[w92,w34,w3,w4,w172,w46],[w42,w3,w4,w25,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_83 : LevelN true s12_T 5 s12_d_5_83 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 46 [2161624328150121658,3312621435777661707,5401134347949563729,16111565822332979953,1005902904031902304,17710869588537958166,3312902846383257946,39041]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_84 : List (List Nat) := [[w42,w3,w4,w11,w35,w46],[w39,w42,w3,w4,w11,w46],[w123,w3,w4,w41,w25,w46],[w3,w4,w41,w25,w46,w817],[w39,w3,w4,w41,w25,w46],[w39,w28,w3,w4,w41,w46],[w3,w4,w41,w11,w96,w46],[w818,w3,w4,w41,w11,w46],[w280,w3,w4,w11,w46],[w3,w789,w4,w41,w11,w46],[w39,w3,w180,w41,w11,w46],[w3,w278,w4,w41,w11,w46],[w278,w4,w41,w11,w46],[w3,w189,w41,w11,w46],[w3,w4,w819,w11,w46],[w3,w4,w41,w25,w46,w394],[w500,w28,w3,w4,w41,w46],[w99,w4,w41,w11,w46],[w3,w4,w2,w25,w38,w257],[w3,w4,w2,w11,w35,w257],[w272,w4,w2,w11,w38,w46],[w4,w2,w65,w11,w38,w46],[w3,w4,w2,w258,w25,w38],[w3,w4,w2,w258,w11,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_84 : LevelN true s12_T 5 s12_d_5_84 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 72 [10461292166722714193,12745159417656034991,16093991042856359276,6437430972411902226,12767138384084032633,4295328897466831583,3895038265352207225,17555171513607347227,2938]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_85 : List (List Nat) := [[w39,w3,w4,w2,w258,w11],[w42,w3,w4,w267,w38,w46],[w42,w3,w4,w11,w400,w46],[w42,w3,w4,w303,w11,w46],[w28,w42,w3,w4,w2,w35],[w42,w218,w3,w2,w11,w46],[w42,w278,w4,w2,w11,w46],[w3,w271,w4,w2,w11,w46],[w338,w3,w51,w4,w11,w46],[w3,w51,w4,w2,w25,w46],[w28,w3,w51,w4,w2,w46],[w3,w820,w4,w2,w11,w46],[w42,w291,w3,w2,w11,w46],[w42,w4,w2,w65,w11,w46],[w3,w4,w2,w65,w11,w46],[w4,w2,w258,w65,w11,w46],[w4,w2,w65,w11,w46],[w67,w4,w2,w258,w11,w46],[w3,w4,w258,w172,w11,w46],[w3,w4,w258,w11,w46,w624],[w42,w398,w3,w4,w11,w46],[w42,w282,w3,w11,w46],[w28,w42,w3,w4,w46,w624],[w42,w3,w4,w267,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_85 : LevelN true s12_T 5 s12_d_5_85 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 31 [11340590620158820479,9151927926293364602,1309978019619810801,16098991096049039739,500721]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_86 : List (List Nat) := [[w268,w42,w3,w4,w46],[w42,w3,w401,w4,w11,w46],[w28,w42,w338,w3,w4,w46],[w42,w99,w4,w2,w11,w46],[w28,w821,w3,w4,w2,w46],[w28,w42,w99,w4,w2,w46],[w28,w42,w68,w4,w2,w46],[w28,w42,w3,w4,w230,w46],[w28,w7,w42,w3,w4,w46],[w42,w3,w698,w11,w38,w46],[w42,w3,w283,w11,w38,w46],[w28,w284,w42,w3,w38,w46],[w284,w42,w3,w11,w35,w46],[w42,w3,w4,w25,w38,w257],[w42,w3,w4,w11,w35,w257],[w39,w42,w3,w4,w11,w257],[w42,w272,w4,w11,w38,w46],[w42,w4,w65,w11,w38,w46],[w42,w3,w4,w258,w25,w38],[w42,w3,w4,w258,w11,w35],[w39,w42,w3,w4,w258,w11],[w123,w42,w3,w4,w11,w46],[w42,w263,w3,w4,w25,w46],[w822,w42,w3,w4,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_86 : LevelN true s12_T 5 s12_d_5_86 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 40 [3312807249958533543,4768745426769649954,11965488215603949041,2512828504327956389,18059806338009148917,2512775624366842413,8531447]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_87 : List (List Nat) := [[w123,w42,w3,w4,w25,w46],[w123,w42,w3,w4,w38,w46],[w42,w3,w4,w25,w35,w46],[w42,w3,w4,w25,w46,w817],[w39,w42,w3,w4,w25,w46],[w92,w42,w3,w4,w25,w46],[w42,w3,w4,w11,w406,w46],[w28,w42,w263,w3,w4,w46],[w28,w42,w3,w4,w35,w46],[w28,w42,w3,w4,w35],[w39,w28,w42,w3,w4,w46],[w42,w3,w4,w11,w96,w46],[w42,w234,w3,w11,w35,w46],[w42,w3,w4,w819,w11,w46],[w42,w818,w3,w4,w11,w46],[w42,w218,w3,w11,w46],[w42,w3,w789,w4,w11,w46],[w39,w42,w3,w180,w11,w46],[w39,w42,w3,w4,w288,w46],[w42,w280,w3,w4,w11,w46],[w42,w3,w278,w4,w11,w46],[w42,w278,w4,w11,w46],[w814,w3,w51,w4,w11,w46],[w3,w51,w4,w258,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_87 : LevelN true s12_T 5 s12_d_5_87 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 58 [17952156762314341290,16112464476318972554,8191935162093771810,3312845917332044094,3312707699509604306,18062514758101176786,8768325360645939626,765915]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_88 : List (List Nat) := [[w42,w3,w271,w4,w11,w46],[w58,w42,w3,w4,w11,w46],[w42,w3,w51,w4,w25,w46],[w28,w42,w3,w51,w4,w46],[w42,w3,w4,w11,w46,w823],[w42,w3,w4,w523,w11,w46],[w509,w3,w4,w258,w11,w46],[w28,w509,w42,w3,w4,w46],[w42,w3,w4,w115,w25,w46],[w28,w42,w3,w4,w115,w46],[w42,w3,w698,w4,w11,w46],[w42,w3,w4,w11,w46,w824],[w42,w3,w4,w283,w11,w46],[w28,w284,w42,w3,w4,w46],[w42,w3,w820,w4,w11,w46],[w814,w3,w4,w11,w46,w257],[w28,w814,w42,w3,w4,w46],[w3,w4,w258,w11,w46,w257],[w42,w825,w3,w4,w11,w46],[w42,w3,w290,w11,w46,w257],[w42,w291,w3,w11,w46,w257],[w42,w291,w3,w11,w46],[w42,w3,w4,w25,w46,w257],[w42,w3,w4,w25,w257]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_88 : LevelN true s12_T 5 s12_d_5_88 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 65 [1521050105870545375,18135735312682442663,11895890840366547757,8188981028140326778,16103930076704420575,1807406760373195570,17371086845390500575,18145530436584969005,14626064283278998314,14064172515227677407]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_89 : List (List Nat) := [[w28,w42,w3,w4,w46,w257],[w42,w3,w4,w292,w46,w257],[w164,w42,w3,w4,w46,w257],[w164,w42,w3,w4,w46],[w42,w3,w272,w4,w11,w46],[w42,w272,w4,w11,w46],[w42,w3,w294,w11,w46],[w815,w3,w4,w258,w11,w46],[w815,w28,w42,w3,w4,w46],[w42,w3,w4,w65,w11,w46],[w42,w4,w258,w65,w11,w46],[w42,w4,w65,w11,w46],[w67,w42,w4,w258,w11,w46],[w42,w3,w4,w258,w25,w46],[w42,w3,w4,w258,w25],[w28,w42,w3,w4,w258,w46],[w42,w3,w4,w11,w402,w46],[w782,w42,w3,w4,w25,w46],[w42,w3,w4,w25,w46,w394],[w28,w42,w3,w4,w25,w46],[w28,w42,w3,w4,w25],[w42,w803,w3,w4,w25,w46],[w42,w826,w3,w4,w25,w46],[w42,w3,w4,w25,w402,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_89 : LevelN true s12_T 5 s12_d_5_89 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 76 [1907964033313208602,2012860516475021305,3313240980043150047,18244891275972710883,4818819912807953197,16074523537761840624,3310782201887325393,3313716133201682228,207144820806967076,1454093874299058931,3311063679405146847,5187776863148685924,4818748142762565551,150244351914]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_90 : List (List Nat) := [[w827,w42,w3,w4,w25,w46],[w42,w260,w3,w4,w25,w46],[w47,w42,w3,w4,w25,w46],[w42,w3,w4,w25,w391,w46],[w42,w3,w4,w828,w11,w46],[w42,w737,w3,w4,w11,w46],[w42,w3,w557,w4,w11,w46],[w500,w28,w42,w3,w4,w46],[w42,w821,w3,w4,w11,w46],[w42,w3,w99,w4,w11,w46],[w42,w99,w4,w11,w46],[w28,w42,w299,w3,w4,w46],[w28,w42,w821,w3,w4,w46],[w28,w829,w42,w3,w4,w46],[w28,w42,w3,w99,w4,w46],[w28,w42,w99,w4,w46],[w28,w42,w68,w3,w4,w46],[w28,w42,w68,w4,w46],[w28,w813,w42,w3,w4,w46],[w28,w42,w803,w3,w4,w46],[w28,w42,w826,w3,w4,w46],[w28,w42,w260,w3,w4,w46],[w47,w28,w42,w3,w4,w46],[w282,w3,w2,w267,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_90 : LevelN true s12_T 5 s12_d_5_90 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 65 [16442073603810656991,18352080717926752123,3312384529266973161,17594991207637817332,3312864856764506059,6887269867682287381,16088315766941631734,5971767570837509458,3312846482611449334,7060046486160203521,18109782264680341983,1949389711770371373]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_91 : List (List Nat) := [[w268,w282,w3,w2,w38,w46],[w3,w830,w2,w11,w38,w46],[w282,w3,w2,w25,w38,w46],[w28,w282,w3,w2,w38,w46],[w3,w4,w303,w11,w46,w624],[w338,w3,w4,w11,w400,w46],[w278,w4,w2,w11,w46,w624],[w3,w4,w2,w11,w831,w46],[w814,w3,w4,w11,w400,w46],[w3,w832,w4,w2,w11,w46],[w3,w833,w4,w2,w11,w46],[w834,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w835,w46],[w3,w4,w2,w836,w11,w46],[w3,w303,w2,w174,w11,w46],[w815,w3,w4,w303,w11,w46],[w3,w4,w303,w2,w25,w46],[w28,w3,w4,w303,w2,w46],[w338,w278,w4,w2,w11,w46],[w3,w837,w4,w2,w11,w46],[w123,w28,w3,w4,w2,w46],[w218,w3,w2,w25,w38,w46],[w227,w3,w4,w2,w38,w46],[w99,w4,w2,w25,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_91 : LevelN true s12_T 5 s12_d_5_91 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [2198076434333834049,12900813118233949572,12659950575570322438,2391966]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_92 : List (List Nat) := [[w3,w189,w2,w25,w38,w46],[w278,w4,w2,w25,w11,w46],[w3,w4,w2,w25,w217,w46],[w123,w3,w4,w2,w391,w46],[w838,w3,w2,w25,w38,w46],[w3,w837,w4,w2,w25,w46],[w123,w3,w180,w2,w38,w46],[w123,w3,w4,w2,w35,w46],[w92,w123,w3,w4,w2,w46],[w788,w3,w4,w25,w38,w46],[w281,w3,w4,w2,w38,w46],[w39,w92,w3,w4,w2,w25],[w278,w4,w2,w25,w38,w46],[w3,w4,w172,w25,w38,w46],[w737,w3,w4,w2,w11,w35],[w839,w3,w4,w2,w11,w46],[w839,w3,w4,w2,w11,w35],[w3,w4,w2,w11,w840,w46],[w500,w28,w3,w4,w2,w35],[w500,w278,w4,w2,w11,w46],[w3,w99,w4,w2,w11,w35],[w99,w184,w2,w11,w38,w46],[w841,w99,w4,w2,w11,w46],[w466,w99,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_92 : LevelN true s12_T 5 s12_d_5_92 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 27 [12640189787226894560,12633405761439215096,11180671053952405299,37409936642783]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_93 : List (List Nat) := [[w99,w4,w2,w11,w35,w46],[w99,w4,w2,w11,w35],[w39,w99,w4,w2,w11],[w3,w189,w2,w11,w35,w46],[w99,w4,w2,w230,w38,w46],[w99,w4,w2,w288,w46],[w28,w99,w184,w2,w38,w46],[w28,w466,w99,w4,w2,w46],[w68,w607,w2,w38,w46],[w68,w4,w2,w230,w38,w46],[w3,w189,w2,w230,w38,w46],[w28,w3,w842,w2,w38,w46],[w39,w28,w3,w4,w2,w35],[w28,w234,w3,w2,w35,w38],[w39,w281,w3,w4,w2,w38],[w39,w28,w3,w180,w2,w38],[w788,w3,w4,w11,w35,w46],[w843,w3,w4,w2,w11,w46],[w818,w3,w4,w2,w11,w35],[w843,w3,w4,w2,w11,w35],[w843,w3,w4,w2,w11],[w278,w4,w2,w11,w35,w46],[w3,w4,w172,w11,w35,w46],[w3,w278,w4,w2,w11,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_93 : LevelN true s12_T 5 s12_d_5_93 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 48 [4249038916647150303,1598198902486634978,10488649828793920290,12878774824207251833,3817313253970621684,156595284]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_94 : List (List Nat) := [[w278,w4,w2,w11,w35],[w844,w3,w4,w2,w11,w46],[w3,w180,w2,w288,w38,w46],[w39,w278,w4,w2,w11,w46],[w39,w3,w4,w172,w11,w46],[w39,w843,w3,w4,w2,w11],[w39,w3,w278,w4,w2,w11],[w39,w278,w4,w2,w11],[w263,w3,w4,w172,w11,w46],[w3,w278,w4,w172,w11,w46],[w3,w278,w4,w350,w11,w46],[w278,w4,w2,w172,w11,w46],[w278,w4,w172,w11,w46],[w278,w4,w350,w11,w46],[w278,w4,w2,w845,w11,w46],[w846,w278,w4,w2,w11,w46],[w645,w278,w4,w2,w11,w46],[w287,w4,w2,w172,w11,w46],[w287,w4,w172,w11,w46],[w3,w189,w350,w11,w46],[w287,w3,w4,w172,w11,w46],[w847,w3,w4,w2,w11,w46],[w848,w3,w4,w172,w11,w46],[w847,w3,w4,w172,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_94 : LevelN true s12_T 5 s12_d_5_94 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 44 [10906222460692567445,5971625046951547615,6437270687666509151,6140921993561]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_95 : List (List Nat) := [[w260,w3,w4,w172,w11,w46],[w47,w3,w4,w172,w11,w46],[w92,w757,w3,w4,w2,w46],[w106,w3,w143,w4,w11,w46],[w30,w143,w53,w2,w11,w46],[w30,w3,w849,w2,w11,w46],[w143,w4,w2,w11,w402,w46],[w218,w3,w143,w2,w11,w46],[w557,w143,w4,w2,w11,w46],[w3,w143,w180,w2,w11,w46],[w143,w99,w4,w2,w11,w46],[w3,w180,w2,w11,w304,w46],[w500,w28,w3,w4,w2,w304],[w278,w4,w2,w11,w304,w46],[w3,w189,w2,w11,w304,w46],[w3,w4,w172,w11,w304,w46],[w99,w4,w2,w11,w304,w46],[w105,w3,w88,w2,w11,w46],[w105,w88,w2,w11,w46],[w850,w3,w2,w11,w217,w46],[w92,w850,w3,w2,w11,w46],[w851,w30,w3,w2,w11,w46],[w410,w30,w3,w2,w11,w46],[w105,w30,w278,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_95 : LevelN true s12_T 5 s12_d_5_95 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 22 [17307527679415360405,11211997911525041709,200779]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_96 : List (List Nat) := [[w105,w30,w3,w172,w11,w46],[w92,w105,w3,w236,w2,w46],[w105,w30,w3,w2,w25,w394],[w105,w30,w99,w2,w11,w46],[w105,w227,w3,w4,w2,w46],[w105,w787,w3,w2,w11,w46],[w105,w28,w3,w180,w2,w46],[w99,w852,w4,w2,w11,w46],[w853,w99,w4,w2,w11,w46],[w105,w99,w184,w2,w11,w46],[w3,w4,w2,w854,w11,w46],[w28,w855,w3,w4,w2,w46],[w398,w413,w4,w2,w11,w46],[w3,w413,w306,w2,w11,w46],[w3,w856,w4,w2,w11,w46],[w664,w3,w4,w2,w25,w46],[w28,w664,w3,w4,w2,w46],[w3,w4,w2,w857,w11,w46],[w3,w317,w2,w510,w11,w46],[w3,w858,w4,w2,w11,w46],[w858,w4,w2,w11,w46],[w859,w3,w4,w2,w11,w46],[w4,w88,w2,w860,w11,w46],[w4,w414,w112,w88,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_96 : LevelN true s12_T 5 s12_d_5_96 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 16 [4266648215026004996,21297822356446107]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_97 : List (List Nat) := [[w34,w4,w414,w88,w2,w46],[w4,w88,w184,w2,w11,w46],[w202,w4,w88,w2,w11,w46],[w4,w88,w2,w11,w46,w528],[w30,w4,w88,w2,w11,w46],[w4,w88,w2,w861,w11,w46],[w862,w4,w88,w2,w11,w46],[w4,w88,w2,w11,w46,w624],[w338,w4,w88,w2,w11,w46],[w863,w4,w2,w860,w11,w46],[w34,w863,w4,w414,w2,w46],[w864,w3,w4,w2,w11,w46],[w3,w414,w306,w2,w11,w46],[w124,w3,w317,w2,w80,w46],[w124,w4,w2,w98,w64,w46],[w328,w124,w4,w2,w98,w46],[w28,w124,w3,w306,w2,w46],[w28,w779,w3,w4,w2,w46],[w28,w865,w3,w4,w2,w46],[w124,w99,w4,w2,w230,w46],[w124,w68,w4,w2,w230,w46],[w3,w4,w78,w112,w2,w11],[w4,w78,w2,w11,w402,w46],[w3,w78,w2,w11,w391,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_97 : LevelN true s12_T 5 s12_d_5_97 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 14 [16112573548336988059,17971101911984504144,50947629]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_98 : List (List Nat) := [[w99,w4,w78,w2,w11,w46],[w4,w78,w251,w11,w46],[w49,w4,w78,w2,w11,w46],[w4,w78,w2,w25,w581,w46],[w4,w78,w2,w11,w383,w46],[w4,w78,w2,w11,w253,w46],[w801,w151,w78,w2,w11,w46],[w866,w4,w78,w2,w11,w46],[w801,w4,w78,w2,w11,w150],[w801,w4,w78,w112,w2,w11],[w4,w78,w112,w2,w11,w46],[w4,w78,w112,w2,w11],[w801,w4,w78,w2,w25,w46],[w28,w801,w4,w78,w2,w46],[w4,w254,w78,w2,w11,w46],[w78,w2,w25,w11,w391,w46],[w78,w2,w11,w391,w46],[w4,w78,w2,w11,w96,w46],[w867,w4,w78,w2,w11,w46],[w180,w78,w2,w11,w46],[w4,w78,w868,w2,w11,w46],[w4,w78,w88,w2,w11,w46],[w4,w255,w2,w11,w46],[w667,w3,w4,w2,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_98 : LevelN true s12_T 5 s12_d_5_98 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 67 [18166956580512984467,16072535601707707243,3311555159014974161,15154645692044140406,15122889166007184886,1870316506118207187,4014882872348242722,13174350656753050403,10715393483723443860,75]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_99 : List (List Nat) := [[w28,w667,w3,w4,w2,w46],[w869,w3,w4,w2,w25,w46],[w3,w180,w2,w11,w375,w46],[w870,w311,w3,w2,w11,w46],[w311,w3,w2,w11,w871,w46],[w872,w311,w3,w2,w11,w46],[w311,w3,w873,w2,w11,w46],[w682,w3,w27,w2,w11,w46],[w874,w3,w2,w11,w391,w46],[w99,w4,w88,w2,w11,w46],[w308,w99,w4,w2,w11,w46],[w308,w4,w2,w11,w46],[w99,w27,w184,w2,w11,w46],[w875,w3,w4,w2,w11,w46],[w119,w804,w3,w2,w11,w46],[w804,w3,w4,w2,w11,w55],[w876,w3,w4,w2,w11,w46],[w804,w102,w4,w2,w11,w46],[w3,w4,w2,w793,w217,w46],[w309,w3,w236,w4,w2,w46],[w877,w30,w3,w264,w11,w46],[w309,w30,w3,w2,w217,w46],[w309,w30,w3,w236,w2,w46],[w3,w265,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_99 : LevelN true s12_T 5 s12_d_5_99 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 21 [3311192885837804720,14252312683257978774,16083483645534211733,2914]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_100 : List (List Nat) := [[w309,w30,w3,w2,w80,w46],[w30,w3,w2,w11,w55,w528],[w878,w30,w3,w2,w11,w46],[w30,w3,w2,w879,w11,w46],[w34,w877,w30,w3,w11,w46],[w309,w34,w30,w3,w2,w46],[w30,w3,w2,w11,w880,w46],[w30,w3,w2,w881,w11,w46],[w3,w882,w4,w2,w11,w46],[w118,w3,w4,w2,w793,w46],[w309,w118,w3,w4,w2,w46],[w119,w3,w2,w11,w55,w528],[w320,w119,w3,w2,w11,w528],[w3,w475,w2,w11,w46,w528],[w119,w3,w2,w25,w46,w528],[w28,w119,w3,w2,w46,w528],[w34,w3,w4,w11,w529,w46],[w812,w3,w2,w11,w55,w528],[w137,w4,w2,w11,w46,w528],[w3,w4,w2,w11,w883,w46],[w3,w317,w2,w11,w80,w46],[w310,w4,w2,w11,w46,w528],[w3,w310,w4,w2,w11,w46],[w310,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_100 : LevelN true s12_T 5 s12_d_5_100 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 17 [1964761732790051551,7124443353163346203,207806364]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_101 : List (List Nat) := [[w3,w884,w4,w2,w11,w528],[w877,w3,w102,w4,w11,w46],[w309,w3,w102,w4,w2,w46],[w4,w2,w64,w11,w46,w528],[w3,w4,w2,w885,w11,w46],[w309,w34,w877,w3,w4,w46],[w28,w34,w877,w3,w4,w46],[w309,w886,w3,w4,w2,w46],[w309,w3,w4,w453,w2,w46],[w309,w3,w4,w887,w2,w46],[w877,w99,w4,w2,w11,w46],[w99,w4,w2,w888,w11,w46],[w889,w99,w4,w2,w11,w46],[w890,w3,w4,w2,w11,w46],[w891,w3,w4,w2,w11,w46],[w234,w30,w3,w2,w288,w46],[w30,w3,w2,w288,w217,w46],[w92,w30,w3,w2,w288,w46],[w30,w3,w236,w2,w288,w46],[w30,w3,w2,w11,w871,w46],[w30,w3,w781,w2,w11,w46],[w30,w3,w2,w288,w871,w46],[w30,w3,w781,w2,w288,w46],[w99,w4,w2,w892,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_101 : LevelN true s12_T 5 s12_d_5_101 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 15 [17498223949902074084,2865727923757]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_102 : List (List Nat) := [[w234,w311,w3,w2,w11,w46],[w311,w3,w2,w11,w217,w46],[w92,w311,w3,w2,w11,w46],[w311,w3,w236,w2,w11,w46],[w872,w30,w3,w2,w11,w46],[w874,w30,w3,w2,w11,w46],[w893,w30,w3,w2,w11,w46],[w623,w30,w278,w2,w11,w46],[w623,w30,w3,w172,w11,w46],[w99,w894,w4,w2,w11,w46],[w423,w53,w4,w2,w11,w46],[w3,w53,w306,w2,w11,w46],[w3,w53,w2,w11,w391,w46],[w668,w53,w4,w2,w11,w46],[w3,w638,w4,w2,w217,w46],[w3,w53,w4,w172,w11,w46],[w53,w4,w669,w2,w11,w46],[w639,w3,w236,w4,w2,w46],[w3,w53,w390,w2,w11,w46],[w3,w53,w2,w11,w90,w46],[w3,w638,w4,w2,w584,w46],[w639,w895,w3,w4,w2,w46],[w639,w34,w3,w4,w2,w46],[w118,w53,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_102 : LevelN true s12_T 5 s12_d_5_102 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 16 [17501850662448620255,16070864361603724845,3310553503432912482,1303]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_103 : List (List Nat) := [[w3,w896,w4,w2,w11,w46],[w897,w3,w4,w2,w11,w46],[w3,w53,w4,w2,w11,w55],[w3,w898,w4,w2,w11,w46],[w3,w899,w4,w2,w11,w46],[w3,w53,w115,w2,w11,w46],[w99,w53,w4,w2,w11,w46],[w3,w4,w2,w900,w217,w46],[w278,w4,w2,w264,w11,w46],[w92,w34,w3,w4,w264,w46],[w92,w808,w3,w4,w2,w46],[w30,w901,w4,w2,w11,w46],[w338,w423,w3,w4,w11,w46],[w3,w102,w4,w264,w11,w46],[w3,w4,w98,w264,w11,w46],[w28,w34,w3,w4,w264,w46],[w3,w401,w4,w264,w11,w46],[w902,w3,w4,w2,w11,w46],[w99,w4,w2,w264,w11,w46],[w30,w679,w3,w2,w11,w46],[w485,w30,w3,w2,w11,w46],[w30,w682,w3,w2,w11,w46],[w30,w3,w2,w391,w80,w46],[w34,w30,w3,w2,w391,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_103 : LevelN true s12_T 5 s12_d_5_103 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 15 [6140761574708666244,3310834980719063775,2850152247]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_104 : List (List Nat) := [[w903,w30,w3,w2,w11,w46],[w3,w904,w4,w2,w11,w46],[w3,w904,w4,w2,w217,w46],[w3,w904,w4,w2,w46],[w234,w3,w265,w4,w2,w46],[w234,w428,w3,w4,w2,w46],[w788,w30,w3,w11,w217,w46],[w668,w3,w4,w2,w25,w46],[w28,w668,w3,w4,w2,w46],[w3,w905,w4,w2,w11,w46],[w28,w757,w3,w4,w2,w46],[w3,w4,w2,w267,w217,w46],[w839,w3,w4,w2,w25,w46],[w839,w3,w4,w2,w217,w46],[w278,w236,w4,w2,w11,w46],[w30,w906,w3,w2,w11,w46],[w907,w30,w3,w2,w11,w46],[w30,w3,w189,w2,w80,w46],[w34,w30,w3,w189,w2,w46],[w816,w3,w4,w172,w11,w46],[w3,w236,w904,w4,w2,w46],[w92,w3,w4,w2,w811,w46],[w92,w3,w265,w4,w2,w46],[w92,w428,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_104 : LevelN true s12_T 5 s12_d_5_104 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 12 [8277412902842347000,6980444675872480437,10]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_105 : List (List Nat) := [[w28,w3,w4,w669,w2,w46],[w908,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w811,w46],[w28,w99,w236,w4,w2,w46],[w28,w68,w236,w4,w2,w46],[w28,w3,w4,w909,w2,w46],[w3,w910,w4,w2,w11,w46],[w3,w265,w2,w11,w720,w46],[w34,w3,w265,w4,w11,w46],[w3,w4,w911,w2,w11,w46],[w3,w265,w317,w2,w11,w46],[w3,w265,w4,w2,w25,w46],[w28,w3,w265,w4,w2,w46],[w912,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w55,w720],[w320,w30,w3,w2,w11,w720],[w30,w3,w2,w11,w55,w913],[w30,w137,w4,w2,w11,w46],[w914,w3,w4,w2,w11,w46],[w428,w3,w4,w2,w25,w46],[w28,w428,w3,w4,w2,w46],[w34,w915,w4,w2,w11,w46],[w3,w915,w4,w2,w11,w46],[w915,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_105 : LevelN true s12_T 5 s12_d_5_105 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 15 [16106151608879905570,578634207113201010]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_106 : List (List Nat) := [[w30,w3,w884,w4,w2,w11],[w30,w676,w3,w2,w11,w46],[w30,w3,w115,w2,w25,w46],[w28,w30,w3,w115,w2,w46],[w30,w4,w2,w64,w11,w46],[w227,w30,w3,w4,w2,w11],[w30,w99,w189,w2,w11,w46],[w30,w99,w607,w2,w11,w46],[w99,w94,w4,w2,w11,w46],[w315,w99,w4,w2,w11,w46],[w30,w99,w184,w2,w11,w46],[w30,w916,w99,w2,w11,w46],[w30,w68,w189,w2,w11,w46],[w30,w68,w607,w2,w11,w46],[w28,w3,w2,w917,w46,w394],[w28,w99,w2,w917,w11,w46],[w99,w2,w917,w11,w46],[w918,w99,w2,w11,w46],[w4,w2,w98,w64,w11,w46],[w28,w919,w3,w4,w2,w46],[w28,w34,w99,w4,w2,w46],[w920,w99,w4,w2,w11,w46],[w316,w3,w4,w11,w55,w46],[w320,w316,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_106 : LevelN true s12_T 5 s12_d_5_106 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [4266929737396068099,12837074091700515042,16069047652015892512,6002]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_107 : List (List Nat) := [[w921,w316,w3,w4,w11,w46],[w922,w316,w3,w4,w11,w46],[w3,w317,w22,w11,w80,w46],[w99,w4,w2,w923,w11,w46],[w99,w4,w2,w924,w11,w46],[w3,w317,w2,w11,w540,w46],[w3,w127,w2,w11,w80,w46],[w118,w102,w4,w11,w80,w46],[w3,w4,w2,w11,w55,w537],[w3,w673,w4,w2,w11,w55],[w320,w3,w673,w4,w2,w11],[w28,w118,w3,w4,w2,w55],[w118,w4,w2,w11,w477,w46],[w194,w118,w3,w4,w11,w46],[w118,w560,w4,w2,w11,w46],[w118,w3,w317,w2,w11,w46],[w118,w3,w138,w2,w11,w46],[w23,w118,w3,w4,w11,w46],[w3,w4,w925,w2,w11,w46],[w3,w4,w474,w2,w25,w46],[w28,w3,w4,w474,w2,w46],[w647,w3,w4,w2,w11,w537],[w926,w118,w3,w4,w11,w46],[w118,w3,w674,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_107 : LevelN true s12_T 5 s12_d_5_107 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 14 [13443006787046896351,7059970808561643697,619231]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_108 : List (List Nat) := [[w512,w3,w673,w4,w2,w11],[w673,w137,w4,w2,w11,w46],[w118,w4,w2,w11,w402,w46],[w28,w118,w3,w4,w2,w25],[w927,w3,w4,w2,w25,w46],[w118,w4,w2,w25,w402,w46],[w118,w557,w4,w2,w11,w46],[w118,w3,w180,w2,w11,w46],[w118,w99,w4,w2,w11,w46],[w28,w118,w99,w4,w2,w46],[w119,w3,w2,w391,w80,w46],[w3,w928,w4,w2,w11,w46],[w3,w929,w4,w2,w25,w46],[w3,w4,w930,w2,w11,w46],[w4,w930,w2,w11,w46],[w931,w3,w4,w2,w25,w46],[w119,w3,w2,w25,w391,w46],[w3,w4,w2,w11,w55,w233],[w4,w2,w64,w11,w80,w46],[w3,w4,w2,w98,w11,w55],[w320,w3,w4,w2,w98,w11],[w28,w34,w3,w4,w2,w55],[w320,w28,w34,w3,w4,w2],[w34,w3,w317,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_108 : LevelN true s12_T 5 s12_d_5_108 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 14 [17336925283302339295,839690413515188013,50033375]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_109 : List (List Nat) := [[w28,w3,w102,w4,w80,w46],[w34,w3,w317,w11,w80,w46],[w932,w3,w4,w2,w11,w55],[w3,w4,w2,w514,w55,w46],[w3,w4,w2,w514,w55],[w3,w2,w174,w80,w46],[w3,w4,w453,w2,w55,w46],[w555,w28,w3,w4,w2,w46],[w227,w3,w4,w2,w80,w46],[w3,w4,w2,w25,w55,w394],[w99,w4,w2,w25,w80,w46],[w555,w3,w4,w2,w55,w46],[w3,w317,w2,w25,w80,w46],[w737,w3,w4,w2,w11,w55],[w3,w488,w4,w11,w80,w46],[w3,w933,w180,w2,w11,w46],[w28,w3,w180,w2,w80,w46],[w3,w180,w2,w11,w55,w46],[w500,w28,w3,w4,w2,w55],[w3,w99,w4,w2,w11,w55],[w99,w4,w185,w11,w80,w46],[w322,w99,w4,w11,w80,w46],[w934,w99,w4,w2,w11,w46],[w99,w4,w2,w11,w55,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_109 : LevelN true s12_T 5 s12_d_5_109 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [47009558304337396,17825051005930009311,8277351626177032821,3138895688211854847,589535695110879]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_110 : List (List Nat) := [[w99,w4,w2,w11,w55],[w320,w99,w4,w2,w11],[w325,w3,w4,w11,w80,w46],[w3,w4,w230,w11,w55,w46],[w99,w4,w2,w935,w46],[w28,w99,w4,w185,w80,w46],[w28,w322,w99,w4,w80,w46],[w28,w934,w99,w4,w2,w46],[w28,w325,w3,w4,w80,w46],[w320,w28,w3,w4,w2,w55],[w28,w3,w317,w2,w80,w46],[w320,w28,w3,w317,w2,w80],[w3,w317,w2,w11,w55,w46],[w324,w3,w4,w2,w11,w46],[w936,w3,w4,w2,w11,w55],[w324,w3,w4,w2,w11,w55],[w324,w3,w4,w2,w11],[w137,w4,w2,w11,w55,w46],[w3,w138,w2,w11,w55,w46],[w3,w137,w4,w2,w11,w55],[w137,w4,w2,w11,w55],[w3,w138,w2,w11,w55],[w937,w3,w4,w2,w11,w46],[w3,w317,w2,w935,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_110 : LevelN true s12_T 5 s12_d_5_110 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 41 [8206287601128211167,4792638858183898034,2895238588875834079,9430440004467931701,12049083606041864084,176000795]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_111 : List (List Nat) := [[w320,w396,w3,w317,w2,w11],[w3,w317,w2,w938,w80,w46],[w234,w3,w317,w2,w80,w46],[w396,w3,w317,w2,w11,w46],[w320,w137,w4,w2,w11,w46],[w320,w3,w138,w2,w11,w46],[w320,w324,w3,w4,w2,w11],[w320,w3,w137,w4,w2,w11],[w320,w137,w4,w2,w11],[w320,w3,w138,w2,w11],[w330,w3,w317,w2,w11,w46],[w3,w236,w317,w2,w11,w46],[w3,w137,w138,w2,w11,w46],[w3,w137,w129,w2,w11,w46],[w137,w138,w2,w11,w46],[w137,w129,w2,w11,w46],[w137,w4,w939,w2,w11,w46],[w940,w137,w4,w2,w11,w46],[w647,w137,w4,w2,w11,w46],[w941,w138,w2,w11,w46],[w941,w129,w2,w11,w46],[w3,w129,w230,w11,w46],[w396,w325,w3,w4,w11,w46],[w99,w4,w2,w11,w942,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_111 : LevelN true s12_T 5 s12_d_5_111 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 53 [13223377094453854943,9812772620062613400,18048553936163003001,9430440409619724333,1971480601984739223,12957335178840490417,16116034706851132081,2690]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_112 : List (List Nat) := [[w943,w227,w3,w4,w2,w46],[w943,w28,w3,w180,w2,w46],[w99,w944,w4,w2,w11,w46],[w945,w99,w4,w2,w11,w46],[w943,w99,w4,w185,w11,w46],[w946,w102,w4,w2,w11,w46],[w102,w4,w2,w64,w11,w46],[w106,w3,w102,w4,w11,w46],[w3,w4,w947,w2,w11,w46],[w28,w948,w3,w4,w2,w46],[w737,w102,w4,w2,w11,w46],[w99,w102,w4,w2,w11,w46],[w28,w99,w102,w4,w2,w46],[w28,w3,w949,w4,w2,w46],[w4,w115,w2,w64,w11,w46],[w34,w3,w189,w115,w2,w46],[w3,w950,w4,w2,w11,w46],[w676,w3,w4,w2,w25,w46],[w28,w676,w3,w4,w2,w46],[w3,w4,w951,w2,w11,w46],[w99,w4,w115,w2,w11,w46],[w28,w99,w4,w115,w2,w46],[w28,w68,w4,w115,w2,w46],[w28,w3,w189,w115,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_112 : LevelN true s12_T 5 s12_d_5_112 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 21 [5407428051399998020,11177357798634556315,947289]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_113 : List (List Nat) := [[w28,w3,w4,w952,w2,w46],[w4,w2,w64,w11,w46,w233],[w28,w34,w4,w2,w64,w46],[w4,w2,w64,w11,w46,w953],[w158,w34,w4,w2,w64,w46],[w919,w3,w4,w2,w98,w46],[w4,w2,w64,w178,w11,w46],[w758,w4,w2,w64,w11,w46],[w4,w2,w230,w64,w11,w46],[w396,w4,w2,w64,w11,w46],[w4,w2,w98,w64,w11,w624],[w338,w4,w2,w98,w64,w11],[w4,w2,w64,w11,w46,w394],[w28,w4,w2,w64,w11,w46],[w4,w2,w64,w954,w11,w46],[w955,w4,w2,w64,w11,w46],[w4,w2,w64,w185,w11,w46],[w542,w4,w2,w64,w11,w46],[w4,w2,w64,w11,w46,w624],[w338,w4,w2,w64,w11,w46],[w4,w2,w64,w11,w46,w956],[w158,w4,w2,w64,w11,w46],[w328,w4,w2,w178,w11,w46],[w328,w758,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_113 : LevelN true s12_T 5 s12_d_5_113 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [13583664941925775796,12046555456910258867,17784960787073106655,14174447139261511725,1650165]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_114 : List (List Nat) := [[w957,w3,w4,w2,w11,w46],[w915,w4,w2,w98,w11,w46],[w3,w4,w172,w98,w11,w46],[w137,w4,w2,w98,w11,w46],[w3,w138,w2,w98,w11,w46],[w3,w4,w2,w98,w514,w46],[w327,w3,w4,w2,w98,w11],[w99,w4,w2,w98,w11,w46],[w34,w903,w3,w4,w391,w46],[w919,w99,w4,w2,w11,w46],[w99,w949,w4,w2,w11,w46],[w34,w919,w99,w4,w2,w46],[w28,w919,w99,w4,w2,w46],[w28,w919,w68,w4,w2,w46],[w919,w3,w4,w2,w230,w46],[w396,w919,w3,w4,w2,w46],[w28,w958,w3,w4,w2,w46],[w28,w300,w3,w4,w2,w46],[w34,w99,w4,w189,w2,w46],[w92,w34,w99,w4,w2,w46],[w28,w99,w949,w4,w2,w46],[w28,w959,w3,w4,w2,w46],[w34,w68,w4,w189,w2,w46],[w92,w34,w68,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_114 : LevelN true s12_T 5 s12_d_5_114 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 30 [11176014512847260571,11234279795892346635,3424065791108811275,6980460371214842256,2401]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_115 : List (List Nat) := [[w28,w279,w3,w4,w2,w46],[w28,w34,w278,w4,w2,w46],[w28,w34,w3,w4,w172,w46],[w28,w34,w137,w4,w2,w46],[w28,w34,w3,w138,w2,w46],[w4,w329,w25,w11,w403,w46],[w4,w329,w11,w403,w46],[w28,w4,w2,w329,w25,w11],[w4,w2,w329,w25,w11,w394],[w180,w2,w329,w11,w46],[w500,w28,w4,w2,w329,w11],[w960,w3,w4,w2,w25,w46],[w3,w180,w2,w11,w961,w46],[w28,w962,w3,w4,w2,w46],[w28,w963,w99,w4,w2,w46],[w964,w331,w3,w4,w11,w46],[w331,w3,w4,w11,w965,w46],[w966,w331,w3,w4,w11,w46],[w331,w3,w4,w967,w11,w46],[w3,w4,w335,w25,w403,w394],[w327,w3,w4,w11,w403,w46],[w99,w4,w335,w2,w25,w11],[w227,w3,w4,w335,w2,w11],[w227,w3,w4,w335,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_115 : LevelN true s12_T 5 s12_d_5_115 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 22 [10583326872489255135,17479278441859512498,7578984610817722669,8105183338353]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_116 : List (List Nat) := [[w752,w3,w180,w2,w11,w46],[w330,w3,w180,w335,w11,w46],[w500,w99,w4,w335,w2,w11],[w99,w4,w335,w230,w11,w46],[w28,w336,w4,w2,w11,w46],[w99,w4,w2,w64,w11,w46],[w336,w99,w4,w2,w11,w46],[w336,w4,w2,w11,w46],[w99,w4,w335,w185,w11,w46],[w932,w3,w4,w230,w11,w46],[w968,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w483,w46],[w282,w99,w4,w2,w11,w46],[w99,w4,w2,w969,w11,w46],[w970,w99,w4,w2,w11,w46],[w971,w3,w4,w2,w11,w46],[w28,w3,w972,w2,w25,w11],[w28,w99,w972,w2,w11,w46],[w99,w972,w2,w11,w46],[w99,w290,w2,w11,w46],[w28,w99,w4,w2,w292,w46],[w99,w4,w2,w292,w46],[w397,w331,w3,w4,w11,w46],[w331,w3,w4,w11,w514,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_116 : LevelN true s12_T 5 s12_d_5_116 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [2923644544794202847,2997477551788711691,10583279599754056415,16818725972695970746,1568]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_117 : List (List Nat) := [[w396,w331,w3,w4,w11,w46],[w331,w3,w4,w453,w11,w46],[w327,w338,w3,w4,w11,w46],[w932,w338,w3,w4,w11,w46],[w973,w338,w137,w4,w11,w46],[w973,w338,w3,w138,w11,w46],[w973,w338,w3,w174,w11,w46],[w973,w99,w4,w2,w25,w11],[w974,w99,w4,w2,w11,w46],[w99,w975,w4,w2,w11,w46],[w3,w401,w4,w11,w403,w46],[w3,w401,w138,w2,w11,w46],[w401,w4,w2,w562,w11,w46],[w340,w3,w4,w453,w2,w46],[w3,w401,w2,w174,w11,w46],[w3,w401,w4,w511,w11,w46],[w3,w401,w4,w11,w519,w46],[w3,w976,w4,w2,w591,w46],[w340,w977,w3,w4,w2,w46],[w3,w401,w342,w2,w11,w46],[w99,w401,w4,w2,w11,w46],[w3,w978,w4,w2,w11,w46],[w99,w4,w306,w2,w11,w46],[w338,w487,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_117 : LevelN true s12_T 5 s12_d_5_117 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 25 [2203068485848754271,18343970356105600904,17296687830679550253,189959376679668269,28484319]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_118 : List (List Nat) := [[w3,w4,w979,w2,w46],[w28,w680,w3,w4,w2,w46],[w338,w325,w3,w4,w11,w46],[w396,w3,w2,w174,w46],[w338,w3,w41,w174,w11,w46],[w28,w338,w3,w2,w174,w46],[w28,w3,w4,w2,w562,w46],[w980,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w174,w46],[w980,w3,w2,w174,w11,w46],[w3,w41,w174,w11,w46],[w330,w3,w174,w11,w46],[w39,w3,w2,w174,w11,w46],[w28,w3,w2,w174,w46],[w28,w99,w4,w453,w2,w46],[w28,w68,w4,w453,w2,w46],[w28,w3,w4,w2,w981,w46],[w3,w982,w180,w2,w11,w46],[w338,w3,w983,w180,w11,w46],[w338,w99,w4,w230,w11,w46],[w338,w99,w4,w984,w11,w46],[w99,w985,w4,w2,w11,w46],[w338,w99,w4,w185,w11,w46],[w338,w322,w99,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_118 : LevelN true s12_T 5 s12_d_5_118 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 43 [13621711897835206378,4192284784622676949,627305329550119146,16069030843472257759,3311732180906800034,37639401016170]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_119 : List (List Nat) := [[w338,w68,w4,w230,w11,w46],[w682,w4,w2,w11,w402,w46],[w986,w4,w2,w11,w402,w46],[w487,w4,w2,w11,w402,w46],[w99,w4,w2,w11,w402,w46],[w3,w4,w2,w11,w402,w146],[w99,w4,w2,w11,w391,w46],[w218,w3,w2,w25,w391,w46],[w227,w3,w4,w2,w391,w46],[w987,w3,w4,w2,w25,w46],[w3,w988,w4,w2,w11,w46],[w3,w4,w2,w25,w989,w46],[w486,w218,w3,w2,w25,w46],[w486,w227,w3,w4,w2,w46],[w99,w4,w2,w11,w403,w46],[w227,w3,w4,w2,w403,w46],[w990,w227,w3,w4,w2,w46],[w3,w983,w180,w2,w25,w46],[w991,w3,w180,w2,w25,w46],[w992,w3,w4,w2,w25,w46],[w99,w4,w984,w2,w25,w11],[w28,w3,w2,w357,w25,w11],[w99,w4,w2,w230,w11,w46],[w227,w3,w4,w993,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_119 : LevelN true s12_T 5 s12_d_5_119 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 12 [8803961634076175883,34704]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_120 : List (List Nat) := [[w227,w3,w994,w4,w2,w11],[w995,w227,w3,w4,w2,w11],[w227,w3,w4,w996,w2,w11],[w987,w227,w3,w4,w2,w11],[w997,w227,w3,w4,w2,w11],[w227,w3,w4,w998,w2,w11],[w3,w4,w999,w2,w25,w46],[w3,w4,w996,w2,w25,w46],[w1000,w227,w3,w4,w2,w46],[w227,w3,w4,w996,w2,w46],[w987,w227,w3,w4,w2,w46],[w227,w3,w1001,w4,w2,w46],[w997,w227,w3,w4,w2,w46],[w227,w3,w4,w2,w1002,w46],[w1003,w227,w3,w4,w2,w46],[w227,w3,w4,w998,w2,w46],[w1004,w3,w4,w2,w11,w46],[w28,w3,w4,w999,w2,w46],[w194,w99,w4,w2,w11,w46],[w28,w194,w99,w4,w2,w46],[w28,w194,w3,w4,w230,w46],[w28,w194,w3,w4,w984,w46],[w28,w3,w2,w357,w46,w394],[w3,w983,w180,w1005,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_120 : LevelN true s12_T 5 s12_d_5_120 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 16 [16080563024315327199,18204358341417499298,143972909]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_121 : List (List Nat) := [[w147,w4,w180,w2,w11,w46],[w3,w147,w4,w2,w11,w46],[w147,w4,w2,w11,w46],[w28,w330,w3,w4,w2,w46],[w99,w4,w180,w2,w11,w46],[w28,w99,w4,w180,w2,w46],[w490,w28,w3,w180,w2,w46],[w28,w3,w180,w189,w2,w46],[w92,w28,w3,w180,w2,w46],[w28,w3,w607,w180,w2,w46],[w28,w3,w4,w996,w2,w46],[w28,w3,w781,w4,w2,w46],[w28,w3,w983,w180,w2,w46],[w729,w3,w180,w2,w11,w46],[w28,w3,w180,w2,w730,w46],[w3,w147,w180,w2,w11,w46],[w147,w180,w2,w11,w46],[w28,w330,w3,w180,w2,w46],[w28,w991,w3,w180,w2,w46],[w28,w99,w180,w2,w11,w46],[w99,w180,w2,w11,w46],[w3,w781,w180,w2,w11,w46],[w28,w99,w180,w2,w46],[w28,w3,w180,w996,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_121 : LevelN true s12_T 5 s12_d_5_121 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 47 [1006802866417572635,1054651459644824374,3166702198711312169,17308726117952859634,16275845357656554285,3311468299731676664,12836400407749796427,41]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_122 : List (List Nat) := [[w28,w3,w781,w180,w2,w46],[w1006,w28,w3,w180,w2,w46],[w28,w3,w180,w2,w230,w46],[w396,w28,w3,w180,w2,w46],[w28,w3,w180,w984,w2,w46],[w99,w1007,w2,w11,w46],[w28,w992,w3,w4,w2,w46],[w99,w4,w2,w1005,w11,w46],[w28,w99,w4,w2,w1005,w46],[w28,w3,w4,w1005,w230,w46],[w28,w3,w4,w984,w1005,w46],[w28,w3,w4,w2,w1002,w46],[w28,w3,w4,w1008,w2,w46],[w227,w99,w4,w2,w11,w46],[w99,w994,w4,w2,w11,w46],[w227,w3,w99,w4,w2,w11],[w227,w99,w4,w2,w11],[w227,w68,w4,w2,w11],[w227,w3,w4,w984,w2,w11],[w500,w99,w4,w984,w2,w11],[w500,w28,w3,w2,w357,w11],[w28,w227,w99,w4,w2,w46],[w227,w99,w4,w2,w46],[w490,w227,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_122 : LevelN true s12_T 5 s12_d_5_122 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 23 [3310826521285210847,12889292435375710075,3004709241143111161,17490624127905750846,183085]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_123 : List (List Nat) := [[w227,w3,w4,w189,w2,w46],[w92,w227,w3,w4,w2,w46],[w227,w3,w607,w4,w2,w46],[w1006,w227,w3,w4,w2,w46],[w227,w3,w4,w2,w230,w46],[w396,w227,w3,w4,w2,w46],[w227,w3,w4,w984,w2,w46],[w987,w28,w3,w4,w2,w46],[w1003,w28,w3,w4,w2,w46],[w28,w99,w994,w4,w2,w46],[w869,w28,w3,w4,w2,w46],[w500,w28,w349,w4,w2,w46],[w839,w28,w3,w4,w2,w46],[w500,w28,w278,w4,w2,w46],[w500,w28,w3,w4,w172,w46],[w500,w28,w3,w4,w350,w46],[w960,w28,w3,w4,w2,w46],[w500,w28,w352,w4,w2,w46],[w1009,w28,w3,w4,w2,w46],[w500,w28,w137,w4,w2,w46],[w500,w28,w3,w138,w2,w46],[w500,w28,w3,w129,w2,w46],[w500,w28,w3,w2,w357,w46],[w500,w28,w358,w3,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_123 : LevelN true s12_T 5 s12_d_5_123 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 47 [18099402521673839327,3310739659730726384,5489307910225977132,14042061107720733407,1126708920538104359,3314283047376761567,3310193202680749851,3312312721897348876,12889069234481717020,5489316967967632887,631312484786615007]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_124 : List (List Nat) := [[w3,w99,w4,w172,w11,w46],[w99,w4,w842,w2,w11,w46],[w202,w3,w607,w2,w11,w46],[w325,w99,w4,w2,w11,w46],[w3,w99,w138,w2,w11,w46],[w3,w99,w129,w2,w11,w46],[w28,w3,w4,w148,w11,w46],[w28,w3,w149,w2,w11,w46],[w361,w99,w4,w2,w11,w46],[w361,w4,w2,w11,w46],[w490,w99,w184,w2,w11,w46],[w202,w99,w189,w2,w11,w46],[w363,w99,w4,w2,w11,w46],[w363,w4,w2,w11,w46],[w99,w4,w2,w172,w11,w46],[w99,w4,w172,w11,w46],[w99,w4,w350,w11,w46],[w92,w99,w184,w2,w11,w46],[w202,w99,w607,w2,w11,w46],[w365,w99,w4,w2,w11,w46],[w365,w4,w2,w11,w46],[w1006,w99,w4,w185,w11,w46],[w1010,w99,w4,w230,w11,w46],[w542,w99,w4,w230,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_124 : LevelN true s12_T 5 s12_d_5_124 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 65 [16203715823165436427,10348196557690615243,13559762036541301726,6655418847182204409,16081724110600533881,1799517491280424642,3311191996140170745,3310254436255658748,3255524813780770012,17560329754770595643,2980589057922247981]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_125 : List (List Nat) := [[w1011,w99,w4,w2,w11,w46],[w99,w138,w2,w11,w46],[w99,w129,w2,w11,w46],[w396,w99,w4,w185,w11,w46],[w396,w322,w99,w4,w11,w46],[w28,w99,w2,w357,w11,w46],[w542,w99,w4,w984,w11,w46],[w99,w2,w357,w11,w46],[w358,w99,w2,w11,w46],[w28,w99,w4,w112,w2,w11],[w28,w99,w4,w148,w11,w46],[w28,w99,w4,w362,w11,w46],[w28,w99,w149,w2,w11,w46],[w28,w99,w1012,w2,w11,w46],[w28,w99,w1013,w4,w2,w11],[w28,w1014,w99,w4,w2,w46],[w491,w3,w184,w2,w11,w46],[w3,w99,w4,w112,w2,w11],[w3,w99,w4,w148,w11,w46],[w202,w916,w3,w2,w11,w46],[w3,w4,w148,w11,w46],[w3,w99,w149,w2,w11,w46],[w3,w99,w130,w2,w11,w46],[w3,w149,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_125 : LevelN true s12_T 5 s12_d_5_125 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 46 [15194929189048102391,17709945036571074342,4292973687601502253,14041966549799135547,3311944345925640041,17757441658922917757,1950540005178838317,16411385627]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_126 : List (List Nat) := [[w608,w99,w4,w2,w11,w46],[w491,w99,w184,w2,w11,w46],[w202,w99,w184,w2,w11,w46],[w1015,w99,w4,w2,w11,w46],[w99,w4,w112,w184,w2,w11],[w99,w4,w112,w2,w11,w46],[w99,w4,w112,w2,w11],[w89,w99,w4,w184,w2,w11],[w202,w99,w4,w148,w11,w46],[w99,w4,w2,w148,w11,w46],[w99,w4,w148,w11,w46],[w202,w99,w4,w362,w11,w46],[w99,w4,w362,w11,w46],[w99,w4,w160,w2,w11,w46],[w202,w916,w99,w2,w11,w46],[w99,w4,w2,w1016,w46],[w99,w1017,w4,w2,w11,w46],[w1018,w99,w4,w2,w11,w46],[w1010,w99,w4,w185,w11,w46],[w542,w99,w4,w185,w11,w46],[w1019,w99,w4,w2,w11,w46],[w99,w4,w2,w517,w11,w46],[w542,w99,w149,w2,w11,w46],[w99,w4,w149,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_126 : LevelN true s12_T 5 s12_d_5_126 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 37 [3355070477892178655,10791663649915778233,17929638699818725855,4277484158926695725,15194901448940714270,665858825605950971]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_127 : List (List Nat) := [[w99,w149,w2,w11,w46],[w542,w99,w130,w2,w11,w46],[w99,w130,w2,w11,w46],[w99,w4,w2,w612,w11,w46],[w542,w322,w99,w4,w11,w46],[w99,w1012,w2,w11,w46],[w1020,w99,w2,w11,w46],[w99,w4,w2,w1021,w46],[w99,w1013,w4,w2,w11,w46],[w99,w1013,w4,w2,w11],[w1014,w99,w4,w2,w11,w46],[w99,w4,w166,w2,w11,w46],[w99,w4,w2,w619,w11,w46],[w68,w4,w2,w172,w11,w46],[w68,w4,w172,w11,w46],[w1011,w68,w4,w2,w11,w46],[w68,w138,w2,w11,w46],[w68,w129,w2,w11,w46],[w3,w1022,w2,w11,w46],[w3,w314,w4,w2,w11,w46],[w314,w4,w2,w11,w46],[w278,w4,w2,w230,w11,w46],[w68,w3,w4,w172,w11,w46],[w92,w3,w842,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_127 : LevelN true s12_T 5 s12_d_5_127 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 51 [16134413749160197437,16085619117942242514,15937669077962968018,8678295550642957817,12878372152378906941,3312866034311441266,429873799337287]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_128 : List (List Nat) := [[w3,w4,w370,w230,w11,w46],[w3,w4,w370,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_128 : LevelN true s12_T 5 s12_d_5_128 := levelStep_fast (nl := 630) (nx := s12_x_4) (decHints s12_P 3 [151924217]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_d_5 : List (List Nat) := (((((((s12_d_5_0 ++ s12_d_5_1) ++ (s12_d_5_2 ++ s12_d_5_3)) ++ ((s12_d_5_4 ++ s12_d_5_5) ++ (s12_d_5_6 ++ s12_d_5_7))) ++ (((s12_d_5_8 ++ s12_d_5_9) ++ (s12_d_5_10 ++ s12_d_5_11)) ++ ((s12_d_5_12 ++ s12_d_5_13) ++ (s12_d_5_14 ++ s12_d_5_15)))) ++ ((((s12_d_5_16 ++ s12_d_5_17) ++ (s12_d_5_18 ++ s12_d_5_19)) ++ ((s12_d_5_20 ++ s12_d_5_21) ++ (s12_d_5_22 ++ s12_d_5_23))) ++ (((s12_d_5_24 ++ s12_d_5_25) ++ (s12_d_5_26 ++ s12_d_5_27)) ++ ((s12_d_5_28 ++ s12_d_5_29) ++ (s12_d_5_30 ++ s12_d_5_31))))) ++ (((((s12_d_5_32 ++ s12_d_5_33) ++ (s12_d_5_34 ++ s12_d_5_35)) ++ ((s12_d_5_36 ++ s12_d_5_37) ++ (s12_d_5_38 ++ s12_d_5_39))) ++ (((s12_d_5_40 ++ s12_d_5_41) ++ (s12_d_5_42 ++ s12_d_5_43)) ++ ((s12_d_5_44 ++ s12_d_5_45) ++ (s12_d_5_46 ++ s12_d_5_47)))) ++ ((((s12_d_5_48 ++ s12_d_5_49) ++ (s12_d_5_50 ++ s12_d_5_51)) ++ ((s12_d_5_52 ++ s12_d_5_53) ++ (s12_d_5_54 ++ s12_d_5_55))) ++ (((s12_d_5_56 ++ s12_d_5_57) ++ (s12_d_5_58 ++ s12_d_5_59)) ++ ((s12_d_5_60 ++ s12_d_5_61) ++ (s12_d_5_62 ++ s12_d_5_63)))))) ++ ((((((s12_d_5_64 ++ s12_d_5_65) ++ (s12_d_5_66 ++ s12_d_5_67)) ++ ((s12_d_5_68 ++ s12_d_5_69) ++ (s12_d_5_70 ++ s12_d_5_71))) ++ (((s12_d_5_72 ++ s12_d_5_73) ++ (s12_d_5_74 ++ s12_d_5_75)) ++ ((s12_d_5_76 ++ s12_d_5_77) ++ (s12_d_5_78 ++ s12_d_5_79)))) ++ ((((s12_d_5_80 ++ s12_d_5_81) ++ (s12_d_5_82 ++ s12_d_5_83)) ++ ((s12_d_5_84 ++ s12_d_5_85) ++ (s12_d_5_86 ++ s12_d_5_87))) ++ (((s12_d_5_88 ++ s12_d_5_89) ++ (s12_d_5_90 ++ s12_d_5_91)) ++ ((s12_d_5_92 ++ s12_d_5_93) ++ (s12_d_5_94 ++ s12_d_5_95))))) ++ (((((s12_d_5_96 ++ s12_d_5_97) ++ (s12_d_5_98 ++ s12_d_5_99)) ++ ((s12_d_5_100 ++ s12_d_5_101) ++ (s12_d_5_102 ++ s12_d_5_103))) ++ (((s12_d_5_104 ++ s12_d_5_105) ++ (s12_d_5_106 ++ s12_d_5_107)) ++ ((s12_d_5_108 ++ s12_d_5_109) ++ (s12_d_5_110 ++ s12_d_5_111)))) ++ ((((s12_d_5_112 ++ s12_d_5_113) ++ (s12_d_5_114 ++ s12_d_5_115)) ++ ((s12_d_5_116 ++ s12_d_5_117) ++ (s12_d_5_118 ++ s12_d_5_119))) ++ (((s12_d_5_120 ++ s12_d_5_121) ++ (s12_d_5_122 ++ s12_d_5_123)) ++ ((s12_d_5_124 ++ s12_d_5_125) ++ (s12_d_5_126 ++ (s12_d_5_127 ++ s12_d_5_128))))))))
set_option maxRecDepth 16384 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_0 s12_l_5_1) (LevelN_append s12_l_5_2 s12_l_5_3)) (LevelN_append (LevelN_append s12_l_5_4 s12_l_5_5) (LevelN_append s12_l_5_6 s12_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_8 s12_l_5_9) (LevelN_append s12_l_5_10 s12_l_5_11)) (LevelN_append (LevelN_append s12_l_5_12 s12_l_5_13) (LevelN_append s12_l_5_14 s12_l_5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_16 s12_l_5_17) (LevelN_append s12_l_5_18 s12_l_5_19)) (LevelN_append (LevelN_append s12_l_5_20 s12_l_5_21) (LevelN_append s12_l_5_22 s12_l_5_23))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_24 s12_l_5_25) (LevelN_append s12_l_5_26 s12_l_5_27)) (LevelN_append (LevelN_append s12_l_5_28 s12_l_5_29) (LevelN_append s12_l_5_30 s12_l_5_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_32 s12_l_5_33) (LevelN_append s12_l_5_34 s12_l_5_35)) (LevelN_append (LevelN_append s12_l_5_36 s12_l_5_37) (LevelN_append s12_l_5_38 s12_l_5_39))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_40 s12_l_5_41) (LevelN_append s12_l_5_42 s12_l_5_43)) (LevelN_append (LevelN_append s12_l_5_44 s12_l_5_45) (LevelN_append s12_l_5_46 s12_l_5_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_48 s12_l_5_49) (LevelN_append s12_l_5_50 s12_l_5_51)) (LevelN_append (LevelN_append s12_l_5_52 s12_l_5_53) (LevelN_append s12_l_5_54 s12_l_5_55))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_56 s12_l_5_57) (LevelN_append s12_l_5_58 s12_l_5_59)) (LevelN_append (LevelN_append s12_l_5_60 s12_l_5_61) (LevelN_append s12_l_5_62 s12_l_5_63)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_64 s12_l_5_65) (LevelN_append s12_l_5_66 s12_l_5_67)) (LevelN_append (LevelN_append s12_l_5_68 s12_l_5_69) (LevelN_append s12_l_5_70 s12_l_5_71))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_72 s12_l_5_73) (LevelN_append s12_l_5_74 s12_l_5_75)) (LevelN_append (LevelN_append s12_l_5_76 s12_l_5_77) (LevelN_append s12_l_5_78 s12_l_5_79)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_80 s12_l_5_81) (LevelN_append s12_l_5_82 s12_l_5_83)) (LevelN_append (LevelN_append s12_l_5_84 s12_l_5_85) (LevelN_append s12_l_5_86 s12_l_5_87))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_88 s12_l_5_89) (LevelN_append s12_l_5_90 s12_l_5_91)) (LevelN_append (LevelN_append s12_l_5_92 s12_l_5_93) (LevelN_append s12_l_5_94 s12_l_5_95))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_96 s12_l_5_97) (LevelN_append s12_l_5_98 s12_l_5_99)) (LevelN_append (LevelN_append s12_l_5_100 s12_l_5_101) (LevelN_append s12_l_5_102 s12_l_5_103))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_104 s12_l_5_105) (LevelN_append s12_l_5_106 s12_l_5_107)) (LevelN_append (LevelN_append s12_l_5_108 s12_l_5_109) (LevelN_append s12_l_5_110 s12_l_5_111)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_112 s12_l_5_113) (LevelN_append s12_l_5_114 s12_l_5_115)) (LevelN_append (LevelN_append s12_l_5_116 s12_l_5_117) (LevelN_append s12_l_5_118 s12_l_5_119))) (LevelN_append (LevelN_append (LevelN_append s12_l_5_120 s12_l_5_121) (LevelN_append s12_l_5_122 s12_l_5_123)) (LevelN_append (LevelN_append s12_l_5_124 s12_l_5_125) (LevelN_append s12_l_5_126 (LevelN_append s12_l_5_127 s12_l_5_128))))))))
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 3074 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := [[w4,w1,w2,w11,w38,w46,w36],[w1,w2,w11,w38,w46,w36],[w105,w1,w2,w11,w46,w36],[w124,w4,w1,w2,w11,w46,w36],[w27,w1,w2,w11,w46,w36],[w30,w4,w1,w2,w11,w46,w36],[w30,w1,w2,w11,w46,w36],[w154,w1,w2,w11,w46,w36],[w155,w4,w1,w2,w11,w46,w36],[w155,w1,w2,w11,w46,w36],[w4,w1,w2,w73,w11,w46,w36],[w4,w2,w73,w11,w46,w36],[w33,w4,w1,w2,w11,w46,w36],[w33,w4,w2,w11,w46,w36],[w4,w40,w1,w2,w11,w46,w36],[w4,w40,w2,w11,w46,w36],[w4,w1,w2,w11,w416,w46,w36],[w372,w4,w1,w2,w11,w46,w36],[w384,w4,w1,w2,w11,w46,w36],[w384,w4,w2,w11,w46,w36],[w4,w76,w1,w2,w11,w46,w36],[w4,w76,w1,w2,w11,w36],[w4,w76,w2,w11,w46,w36],[w89,w4,w1,w2,w11,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 393 [17946672836823348155,4896327249093063328,863296516703866779,5907631256625978123,7516299923662557683,4592469929776014639,8645028387921814262,18036815323542453791,7386180189861392308,13525430848378895291,3599141564957039547,18098606880370932659,14120581586740239371,3151318437539789755,3107678230898873138,10950045856044544955,18329541832522578239,17753719769572294567,2502800394252630967,13525078454556561715,12837281459814686896,10439112488106643243,1008629356913933099,7761497741666939353,14968810655845125902,17946274666166312800,17483219056448282847,2741397845769433552,17730121294981494300,13524819738319501045,3744298571412664779,16714766951011826619,1021080456817324518,17991914646051461899,14535852273400781684,13447994346725833149,16121213168986735796,6889112953364098208,14959558224715643802,16840595061171091444,13771995538920271091,2644942495302283497,12875895954951056139,17488237320920043042,14928250976231695063,9436517910886871732,11212807458334426610,17495759058016084063,2355578467231382285,1004903858240287410,2403020254169]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w101,w4,w1,w2,w11,w46,w36],[w101,w4,w2,w11,w46,w36],[w4,w78,w1,w2,w11,w46,w36],[w4,w78,w2,w11,w46,w36],[w4,w1,w2,w11,w80,w46,w36],[w34,w4,w1,w2,w11,w46,w36],[w338,w4,w1,w2,w11,w46,w36],[w633,w4,w1,w2,w11,w46,w36],[w4,w1,w2,w25,w11,w46,w36],[w28,w4,w1,w2,w11,w46,w36],[w4,w1,w2,w79,w11,w46,w36],[w158,w4,w1,w2,w11,w46,w36],[w44,w4,w1,w2,w11,w46],[w3,w4,w40,w2,w38,w46],[w372,w3,w4,w2,w38,w46],[w3,w4,w76,w2,w11,w38,w46],[w89,w3,w4,w2,w11,w38,w46],[w42,w3,w4,w1,w11,w46],[w3,w4,w1,w2,w25,w38,w46],[w28,w3,w4,w1,w2,w38,w46],[w3,w4,w1,w2,w11,w35,w46],[w44,w1,w2,w11,w38,w46],[w3,w2,w73,w11,w38,w46],[w33,w3,w1,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 367 [12744942974679331506,3610796596248957180,10439115997535401247,795760760816972475,11212571894433430815,1006186322622210603,17334279386977346267,10315722688996401020,5720909491377650610,15059561871184095224,7858706288430937622,14192601350177420907,18136218606896090779,15273447536237363091,17359607723035725305,13898077625885907725,12736097332646347771,15804576288993966928,16084875938680818773,17488932373306080704,406778621152406273,1004390706643161776,12931302838693484028,6166926203595575152,13053407897742151257,1005095326494559728,15050760935221580349,1005939751556189988,5886583803175982189,5876230978058395061,16092154076210024725,16117148374702970320,13200735549783031232,1005376798159862066,1084009590683656045,12759600787607315770,1004836757345197919,14219147556278034365,17429316279758643028,5766109550697634736,18019273610342326368,2293787049223135064,27530767269]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := [[w33,w3,w2,w11,w38,w46],[w3,w40,w1,w2,w11,w38,w46],[w3,w40,w1,w2,w38,w46],[w3,w40,w2,w38,w46],[w372,w3,w1,w2,w11,w38,w46],[w372,w3,w1,w2,w38,w46],[w3,w76,w1,w2,w11,w38,w46],[w3,w76,w2,w11,w38,w46],[w89,w3,w1,w2,w11,w38,w46],[w101,w3,w2,w11,w38,w46],[w3,w1,w2,w11,w38,w80,w46],[w3,w1,w2,w38,w80,w46],[w34,w3,w1,w2,w11,w38,w46],[w34,w3,w1,w2,w38,w46],[w3,w1,w41,w11,w38,w46],[w42,w3,w1,w2,w11,w38,w46],[w42,w3,w1,w11,w38,w46],[w3,w1,w2,w11,w38,w46,w624],[w338,w3,w1,w2,w11,w38,w46],[w3,w1,w2,w25,w11,w38,w46],[w3,w1,w2,w25,w38,w46],[w3,w1,w2,w11,w38,w46,w394],[w500,w3,w1,w2,w11,w38,w46],[w28,w3,w1,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelN true s12_T 6 s12_d_6_2 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 496 [17359698711475719729,12916061641355688568,11608703236474277405,13095920158791760271,6179205548691615746,12879416284142548031,5790031246413212498,11867512845219736325,17635023976642887930,16123746435615146765,1005112979897715760,6181467633023639806,6741796350508087034,1005064863332979823,12912583127763069939,5782867298820754930,1032086631452747253,12875987233130348467,1005243833892295970,11949691654420943759,6480925454356185786,16127124158830022133,17356854332094594544,18110402302868173567,134918880872691155,6197480667927527925,5765206620858853589,15375165256570838877,12778295568325795668,2158842831307803135,18280359218447267536,15799469726773263629,1288012029867645713,6267586672295015088,7192281526390617622,2158369771716736563,11601549103358963537,12743838904744801792,8570598374857945090,18217306624909513183,17296231695968754564,17410902923959832482,17715865045300269341,6669774221921824584,16239119198392247653,16136711916903928144,12835785952536252449,1287764120575348911,4565115319172068338,14654447508052643359,1005807681584691800,2158668838759110111,2440786561420211554,2160076215390434904,7419521347668800946,1131704669527219701,12442227249373993774,4550318747259363195,16072787075115166406,8570967877104828144,356683630044385759,3593871462992170031,16092828431317478485,16072503208298858289,1010277677289945393,3151061862038319]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := [[w28,w3,w1,w2,w38,w46],[w3,w1,w2,w11,w35,w38,w46],[w3,w1,w2,w11,w35,w46],[w39,w3,w1,w2,w11,w38,w46],[w92,w3,w1,w2,w11,w46],[w3,w1,w2,w11,w304,w46],[w105,w3,w1,w2,w11,w416,w46],[w105,w384,w3,w1,w2,w11,w46],[w105,w3,w76,w2,w11,w46],[w105,w3,w1,w2,w11,w46,w463],[w105,w101,w3,w1,w2,w11,w46],[w105,w101,w3,w2,w11,w46],[w105,w3,w1,w2,w25,w11,w46],[w105,w3,w1,w2,w11,w46,w394],[w500,w105,w3,w1,w2,w11,w46],[w105,w28,w3,w1,w2,w11,w46],[w413,w4,w1,w2,w11,w46],[w3,w4,w414,w1,w2,w11,w46],[w372,w124,w3,w4,w2,w46],[w124,w3,w4,w76,w2,w11,w46],[w89,w124,w3,w4,w2,w11,w46],[w124,w3,w4,w1,w2,w25,w46],[w28,w124,w3,w4,w1,w2,w46],[w3,w1,w2,w11,w375,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelN true s12_T 6 s12_d_6_3 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 341 [3593739404822983135,7417501016391545534,18432318247527001907,1137597993298833372,2157557442755948767,2440934634108870496,18101125747376922101,17671005487049801423,4746577154917990941,2157426204338730321,16282622873644567364,16092806952557427772,17740205819038397201,14077508409307280157,1305469003838387146,12733172241346377375,13571945299997775200,2158736940596805579,2157418917697544001,15767861092324019028,6327863556808421658,813800731482407391,13694875003702487884,5416434254883331577,12910468501892455723,5560538895787721458,14790348684671009247,2029922645490062001,48056376692660127,12430812333823961899,15232332756348391903,6481332832692346359,8367124905148502495,4746560459588784607,6967080765426568092,17316434684293763622,6135401520285808916,11142808831369651954,2346575314669883871,5263482137662957298,18109501339459651920,14495841111050595348,1385791331336319103,12762428248847069361,14203776214678774450,5489231]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := [[w3,w27,w1,w2,w11,w416,w46],[w3,w27,w2,w11,w416,w46],[w372,w3,w27,w2,w11,w46],[w384,w3,w27,w1,w2,w11,w46],[w101,w3,w27,w1,w2,w11,w46],[w3,w27,w1,w2,w25,w11,w46],[w28,w3,w27,w1,w2,w11,w46],[w804,w4,w1,w2,w11,w46],[w3,w4,w40,w2,w11,w46,w528],[w372,w3,w4,w2,w11,w46,w528],[w3,w4,w76,w2,w11,w528],[w3,w4,w1,w2,w793,w11,w46],[w309,w3,w4,w1,w2,w11,w46],[w53,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w11,w217,w46],[w3,w236,w4,w1,w2,w11,w46],[w30,w3,w4,w40,w2,w11,w46],[w372,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w76,w2,w11,w46],[w30,w3,w4,w76,w2,w11],[w89,w30,w3,w4,w2,w11],[w30,w53,w1,w2,w11,w46],[w30,w3,w1,w2,w264,w11,w46],[w30,w3,w1,w2,w11,w217,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelN true s12_T 6 s12_d_6_4 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 289 [2157667042602208507,10860876151125809653,3767566881268982239,10570486279195505187,7052400785173859598,5052460311030510771,7052572273911055602,5991583965039686325,12835457478491814047,13989084656452255920,12971814040125949265,15664046218508901872,2678328047430410932,3121086189421929003,2157476333229518928,13045532980713039014,13525817876487911008,10762318147978245467,2160991007272120885,813913425286542054,3638115799670991647,13573624017448270162,802522907796448034,3832812551475945269,2613007204348144466,16297209999298262082,3727666674354861392,7646924318793081361,1665766525571817249,1296399741]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_5 : List (List Nat) := [[w3,w1,w2,w11,w217,w46],[w30,w3,w236,w1,w2,w11,w46],[w30,w3,w2,w73,w11,w46],[w33,w30,w3,w1,w2,w11,w46],[w33,w30,w3,w2,w11,w46],[w30,w3,w40,w1,w2,w11,w46],[w30,w3,w2,w11,w416,w46],[w372,w30,w3,w1,w2,w11,w46],[w372,w30,w3,w2,w11,w46],[w30,w3,w76,w1,w2,w11,w46],[w30,w3,w76,w1,w2,w11],[w89,w30,w3,w1,w2,w11],[w30,w3,w1,w2,w11,w80,w46],[w34,w30,w3,w1,w2,w11,w46],[w338,w30,w3,w1,w2,w11,w46],[w30,w3,w1,w2,w25,w11,w46],[w28,w30,w3,w1,w2,w11,w46],[w33,w3,w4,w73,w11,w46],[w372,w3,w4,w2,w73,w11,w46],[w3,w4,w76,w2,w73,w11,w46],[w89,w3,w4,w2,w73,w11,w46],[w3,w4,w1,w2,w1023,w11,w46],[w424,w3,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w72,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_5 : LevelN true s12_T 6 s12_d_6_5 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 297 [17859445482728488345,2157985862856427293,9736207720896388967,6146609438371967455,6084890201875702102,16092787882529780705,5864024208875739761,15987135591698344747,8205495977508933169,8205390146122413133,15971999713853570293,5569597530308025841,2157476617767961685,2890736247307629832,5959019545519948255,6349498457891397419,13030278852731826655,3842173203429601840,3121243810514728227,2675900326278209759,2699659436553807118,4692177052913164069,8205376685599104501,5041102612301618685,16127704684793290578,9358289570148793969,2158689060118271597,9358290974880685959,17663278126402641407,1405650398851897629,1247751040772650214,7876603751928108453,13659663559139773718,9754988311170920274,16071958271076295429,94027073863312]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_6 : List (List Nat) := [[w3,w4,w2,w11,w1024,w46],[w424,w3,w4,w2,w11,w46],[w3,w4,w2,w72,w73,w11,w46],[w3,w4,w2,w72,w11,w46],[w378,w3,w4,w2,w73,w11,w46],[w379,w3,w4,w2,w11,w46],[w3,w4,w2,w73,w11,w46,w394],[w28,w3,w4,w2,w73,w11,w46],[w3,w4,w1,w2,w11,w426,w46],[w3,w4,w1,w2,w1025,w11,w46],[w3,w4,w1,w2,w381,w11,w46],[w33,w3,w4,w2,w11,w416,w46],[w33,w3,w4,w2,w11,w46,w463],[w33,w101,w3,w4,w2,w11,w46],[w33,w34,w3,w4,w1,w11,w46],[w3,w4,w2,w11,w426,w46],[w427,w3,w4,w2,w11,w46],[w380,w3,w4,w2,w11,w46],[w33,w3,w4,w2,w11,w46,w1026],[w33,w3,w4,w2,w381,w11,w46],[w3,w4,w2,w381,w11,w46],[w33,w34,w3,w4,w11,w46],[w33,w3,w4,w2,w11,w46,w394],[w28,w33,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_6 : LevelN true s12_T 6 s12_d_6_6 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 382 [8815669078167447003,7136816774854709727,12079858533088213046,7036622748371515733,16073546443912089823,724513093094939168,1006051201794547935,16264780313805250334,10511200448324597504,1007233044187275621,8431214478151206186,18235019159817130463,16088144157722387925,6291926229651310737,6421553031412260341,9463479359499473140,5198011293175054437,3148498740733225766,16106661937881537820,13189877442095766417,12805922997002261408,11651296876283918449,800248965369382055,13190510258849624499,2160762308648649137,13247089787022285785,12804590376374612145,12689859636769173728,13522669093457605057,1088988643212411314,14343926771493837639,800527929623425201,16203708619428056860,535958159913353670,1520963347223812891,12746891306353583750,1769810674535763473,12871166649938599694,17415902212478596161,14922178315622492701,17950778082464457151]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_7 : List (List Nat) := [[w3,w4,w1,w2,w59,w11,w46],[w49,w3,w4,w1,w2,w11,w46],[w3,w4,w40,w2,w11,w416,w46],[w3,w4,w40,w2,w416,w46],[w3,w4,w40,w2,w11,w46,w463],[w101,w3,w4,w40,w2,w11,w46],[w3,w4,w2,w59,w11,w46],[w49,w3,w4,w2,w11,w46],[w372,w3,w4,w2,w416,w46],[w3,w4,w76,w2,w11,w416,w46],[w89,w3,w4,w2,w11,w416,w46],[w106,w3,w4,w1,w2,w11,w46],[w106,w3,w4,w1,w11,w46],[w3,w4,w1,w2,w25,w416,w46],[w28,w3,w4,w1,w2,w416,w46],[w3,w4,w1,w2,w11,w383,w46],[w44,w4,w2,w11,w416,w46],[w580,w3,w2,w11,w416,w46],[w34,w3,w4,w2,w11,w416,w46],[w3,w4,w111,w11,w416,w46],[w106,w3,w4,w2,w11,w416,w46],[w106,w3,w4,w2,w11,w46],[w106,w3,w4,w11,w416,w46],[w106,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_7 : LevelN true s12_T 6 s12_d_6_7 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 368 [13610123690930912271,8228282918613725618,12702998675188558628,12551349771177382578,3122449560957531467,7646537308764693803,8799458787634306859,3394400007390886303,13704323983594950846,1072101931233980854,11105296723309697854,17423224787807443780,9345453227246291825,17807120836305482720,8121522713021971469,11028850455529365983,15716996299131679413,18420249663135195615,17415947339730717469,388242714280602397,17661813399309318344,13669922119189543709,1033800006283890269,17687225583755870687,5412751823984777757,3110663376128553439,17364700536268070384,6565670677555846640,4982480690037699279,6273049552771593552,816694276040077791,3521661756258995093,10114439972080262031,16094090316745924439,12807587208319490737,4907658844166116656,13086811469159051743,12805734441638914897,6754469115198288317,9057265891868039368,10095768207242473951,13410437356236561179,6165922528822566385,8478252492134184873,11637828486795747221,1057590506340831]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_8 : List (List Nat) := [[w3,w4,w2,w11,w416,w46,w624],[w338,w3,w4,w2,w11,w416,w46],[w3,w4,w2,w25,w11,w416,w46],[w3,w4,w2,w25,w416,w46],[w500,w3,w4,w2,w11,w416,w46],[w28,w3,w4,w2,w416,w46],[w3,w4,w2,w11,w383,w416,w46],[w3,w4,w2,w11,w383,w46],[w443,w3,w4,w2,w11,w416,w46],[w1027,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w393,w11,w46],[w3,w4,w1,w2,w11,w253,w46],[w372,w384,w3,w4,w2,w11,w46],[w372,w384,w3,w4,w2,w46],[w372,w3,w4,w2,w11,w46,w463],[w372,w101,w3,w4,w2,w11,w46],[w372,w3,w4,w2,w393,w11,w46],[w3,w4,w2,w393,w11,w46],[w1028,w3,w4,w2,w11,w46],[w372,w3,w4,w2,w11,w46,w1029],[w372,w3,w4,w2,w11,w253,w46],[w3,w4,w2,w11,w253,w46],[w372,w34,w3,w4,w2,w11,w46],[w372,w3,w4,w2,w11,w46,w624]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_8 : LevelN true s12_T 6 s12_d_6_8 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 274 [8966415643658280955,13969978144992969183,18070566090229619591,2157613308156013341,16130519452766822184,5150642289992659649,1043299903762778452,2159891086070728516,8341193711520020280,16941971915589129332,16411314682395391916,504887061508338992,12817029775982743783,6145156322748915543,15861099224597274556,7145823598051428437,13510907397458489567,2157984151295175435,3110618124366503866,945192704953131487,17014021833489339061,11664126815516091797,13335353159623070935,13078980446312085041,12988893558291853537,12732532715273023665,3133046183521531952,5449882548478756759,12808443707965233527,10534545502182896306,5827540329963199369,4931926318195738377,2159824695136014815,77]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_9 : List (List Nat) := [[w372,w338,w3,w4,w2,w11,w46],[w372,w3,w4,w2,w25,w11,w46],[w500,w372,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w385,w11,w46],[w3,w4,w1,w2,w11,w408],[w3,w4,w1,w112,w2,w11,w46],[w3,w4,w1,w112,w2,w11],[w384,w3,w4,w76,w2,w11,w46],[w89,w384,w3,w4,w2,w11,w46],[w384,w3,w4,w1,w2,w25,w46],[w28,w384,w3,w4,w1,w2,w46],[w3,w4,w2,w385,w11,w46],[w3,w4,w2,w11,w408],[w3,w4,w112,w2,w11,w46],[w3,w4,w112,w2,w11],[w28,w384,w3,w4,w2,w46],[w3,w4,w1,w2,w386,w11,w46],[w3,w4,w1,w2,w11,w459,w46],[w458,w3,w4,w1,w2,w11,w46],[w3,w4,w76,w2,w11,w463],[w101,w3,w4,w76,w2,w11,w46],[w101,w3,w4,w76,w2,w11],[w3,w4,w76,w1,w2,w11,w394],[w28,w3,w4,w76,w1,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_9 : LevelN true s12_T 6 s12_d_6_9 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 331 [7862712221771620123,15122960134123012575,7314097814605917335,16077322969179033125,5768867667238017872,1019012051137155162,7052446995246526575,6472199731900863059,15193687050052232523,5827468122664568818,15122908807809594717,59073806338654041,17632944318235926365,13592391153725124684,9195538948184727380,12694181431314554367,2160551202633060578,14982362271146843101,17332188950209847253,16356262338766368029,2163316619498233349,15038695641353945572,5445644418722700786,375259894744796973,4469852435181819600,15372107006580074623,3255340698382292150,15379043761949354571,612395575234550358,16208733918296399710,19141385546350736,12877535920503455039,3820269036537136673,2368649497820864592,16078609687965250089,2432707915906229473,2157419806458032223,16092000470921557358,11664120659773904865,12393982]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_10 : List (List Nat) := [[w4,w76,w78,w2,w11,w46],[w3,w4,w76,w2,w386,w11,w46],[w3,w4,w2,w386,w11,w46],[w3,w4,w76,w2,w11,w459,w46],[w3,w4,w2,w11,w459,w46],[w458,w3,w4,w76,w2,w11,w46],[w3,w4,w76,w2,w11,w80,w46],[w34,w3,w4,w76,w2,w11,w46],[w338,w3,w4,w76,w2,w11,w46],[w3,w4,w76,w2,w25,w11,w46],[w3,w4,w76,w2,w11,w394],[w28,w3,w4,w76,w2,w11,w46],[w28,w3,w4,w76,w2,w11],[w1030,w3,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w1031,w11,w46],[w456,w3,w4,w1,w2,w11,w46],[w3,w4,w2,w11,w80,w46,w463],[w34,w3,w4,w2,w11,w46,w463],[w1030,w3,w4,w2,w11,w46],[w456,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w220,w11,w46],[w3,w4,w1,w2,w11,w113,w46],[w3,w4,w1,w2,w113,w46],[w3,w4,w1,w2,w395,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_10 : LevelN true s12_T 6 s12_d_6_10 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 370 [2453946740377793203,13322175021684537009,8042898912738193858,1202755227162039998,11976814919960604895,15019979865717793210,815971701433653388,8194329780937867447,17470128502765729015,16275774877621936086,1953202699582365469,12619352100166361567,2157834463111742128,6853903527604056383,13266223894041926386,17428854751524494842,3814676156864393912,18378610510474903248,15176882185977938399,18363714483923312430,16135763175273861149,364069213744061681,3403892221812829986,17340298909534065403,5700993761918705641,3595486058876570555,1031418276477957381,17799838895379440095,4619361705308516125,12755002293141646832,123572202014552608,12988867602962089032,5195776845985919520,207011948961743876,13128750528333739073,16786253608082649522,5961870764438926635,17502410862337516039,16074488306009776173,3110049945883947778,4813536525347274975,5776781444413176100,3310711698148491307,64]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_11 : List (List Nat) := [[w3,w4,w1,w2,w395,w46],[w89,w101,w3,w4,w2,w11],[w89,w28,w3,w4,w1,w2,w11],[w3,w4,w2,w220,w11,w46],[w3,w4,w2,w11,w113,w46],[w3,w4,w2,w113,w46],[w3,w4,w2,w395,w46],[w89,w3,w4,w2,w11,w80,w46],[w89,w34,w3,w4,w2,w11,w46],[w89,w28,w3,w4,w2,w11],[w3,w4,w1,w2,w388,w11,w46],[w3,w4,w1,w2,w11,w457,w46],[w3,w4,w254,w1,w2,w11,w46],[w101,w53,w4,w2,w11,w46],[w101,w3,w4,w2,w388,w11,w46],[w3,w4,w2,w388,w11,w46],[w101,w3,w4,w2,w11,w457,w46],[w3,w4,w2,w11,w457,w46],[w101,w3,w4,w254,w2,w11,w46],[w101,w3,w4,w2,w11,w80,w46],[w34,w101,w3,w4,w2,w11,w46],[w338,w101,w3,w4,w2,w11,w46],[w101,w3,w4,w2,w25,w11,w46],[w28,w101,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_11 : LevelN true s12_T 6 s12_d_6_11 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 360 [16137820173508980962,3310780003317064962,162375508546431840,3310748542003290591,1019254034426450496,3311274786807022303,17488004431968527744,1975691214114184477,9531876423940465507,8617392361059693026,16102361042851804473,306313226643802370,5827536853966650082,16086375696900874142,6784079859040088384,162375508546175456,8520249624299168798,16081041396470127424,17727295330055486978,2390832040560857133,4246899122678869492,16078488752104746482,2390837868124567248,5937016796905999132,3312082924530062642,2355981113136329328,5920948548913154802,12808721491687395807,6494132448442495408,1953466735376085557,16070340698234188208,15039502114085820129,1983578410033755479,8073502231836840376,16091842319481861551,12767124567606360338,10340741679825477456,9345467476009400415,5910957473559239376,8221304010108428060,2686320336]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_12 : List (List Nat) := [[w118,w4,w1,w2,w11,w80,w46],[w118,w4,w1,w2,w11,w46],[w119,w3,w1,w2,w11,w80,w46],[w119,w3,w1,w2,w11,w46],[w3,w4,w52,w2,w11,w80,w46],[w3,w4,w52,w2,w11,w46],[w389,w3,w4,w2,w11,w80,w46],[w389,w3,w4,w2,w11,w46],[w34,w3,w4,w1,w11,w80,w46],[w3,w4,w1,w2,w25,w80,w46],[w28,w3,w4,w1,w2,w80,w46],[w3,w4,w1,w2,w11,w55,w46],[w396,w3,w4,w1,w2,w11,w46],[w34,w102,w4,w1,w2,w11,w46],[w102,w4,w1,w2,w11,w46],[w34,w3,w115,w1,w2,w11,w46],[w3,w115,w1,w2,w11,w46],[w34,w3,w4,w480,w2,w11,w46],[w3,w4,w480,w2,w11,w46],[w34,w3,w4,w429,w2,w11,w46],[w3,w4,w429,w2,w11,w46],[w397,w3,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w98,w11,w46],[w34,w3,w4,w1,w2,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_12 : LevelN true s12_T 6 s12_d_6_12 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 336 [157061722775948129,1960169825660771099,716606849617179628,6857565470592068844,15075345804092911093,12733172245636197887,2512822101114664272,16093420990516633108,2158951413922528770,3112184204254639600,17487674213756555051,36788216256249885,3423349193869133832,6435944992693431806,2512802229766324357,17991751863216444921,2512759010970288685,18240386778697019831,14655858739177476653,11500776599493747423,16075300604544247295,5959717545512875281,12921033693014716895,3665661158657013073,3888326264376791280,12732524077084003099,17803256465766375968,7751222064034418448,2512939520156098304,3665687301930016620,815346908032679344,12685244928877338133,5842632363991061264,13056744332488011777,6365012283775196034,5058351103889424821,800379765485920084,16072831447193563315,4807721829648796545,361221170744471028,1287839326099959595,1359875010389037754,6949949213255085553,11389232870834]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_13 : List (List Nat) := [[w28,w34,w3,w4,w1,w2,w46],[w398,w4,w1,w2,w11,w46],[w282,w3,w1,w2,w11,w46],[w3,w4,w399,w2,w11,w46],[w1032,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w267,w11,w46],[w268,w3,w4,w1,w2,w11,w46],[w338,w401,w4,w1,w2,w11,w46],[w401,w4,w1,w2,w11,w46],[w338,w3,w306,w1,w2,w11,w46],[w3,w306,w1,w2,w11,w46],[w338,w3,w4,w1033,w2,w11,w46],[w3,w4,w1033,w2,w11,w46],[w338,w3,w4,w430,w2,w11,w46],[w3,w4,w430,w2,w11,w46],[w3,w4,w1,w2,w11,w514,w46],[w3,w4,w1,w453,w2,w11,w46],[w4,w1,w2,w25,w11,w402,w46],[w4,w1,w2,w11,w402,w46],[w3,w1,w2,w25,w11,w391,w46],[w3,w1,w2,w11,w391,w46],[w486,w3,w1,w2,w25,w11,w46],[w3,w4,w2,w25,w11,w418,w46],[w3,w4,w2,w11,w418,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_13 : LevelN true s12_T 6 s12_d_6_13 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 336 [17668429630316286431,17428922990169665575,12913019914194857460,7071151838241644720,12854473805095771638,17523700438324523600,17658933126463083309,12907933027543567645,1953298590749100848,1981832680142042888,5892131254627037317,3514760628035263987,16072124009931232629,16085650681196428850,7052833945875595058,7406202554233888542,18316948353674502058,16235675717152650226,3509723628074671345,1942635931756584787,595748089165689525,3112184203819909237,10196676407307842347,11770096347694696516,2157227197978736039,3593630807404765037,17626907913522716161,17609601532095042845,2157280309499586589,1454082896475225983,8897805246984488463,11916797021774722315,6409148938782247680,4337923854564139743,3102420157954239573,9607899775519223980,1482401256577925]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_14 : List (List Nat) := [[w431,w3,w4,w2,w25,w11,w46],[w431,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w11,w403,w46],[w28,w3,w4,w1,w2,w25,w11],[w3,w4,w1,w2,w25,w11,w394],[w218,w3,w1,w2,w11,w46],[w3,w4,w404,w2,w11,w46],[w411,w3,w4,w2,w11,w46],[w194,w3,w4,w1,w2,w11,w46],[w3,w180,w1,w2,w11,w46],[w3,w4,w412,w2,w11,w46],[w3,w4,w405,w2,w11,w46],[w3,w4,w1,w2,w1005,w11,w46],[w500,w28,w3,w4,w1,w2,w11],[w28,w99,w4,w1,w2,w11,w46],[w99,w4,w1,w2,w11,w46],[w490,w28,w3,w1,w2,w11,w46],[w92,w28,w3,w1,w2,w11,w46],[w28,w3,w4,w184,w2,w11,w46],[w3,w4,w184,w2,w11,w46],[w28,w3,w4,w45,w2,w11,w46],[w3,w4,w45,w2,w11,w46],[w3,w4,w1,w2,w230,w11,w46],[w30,w3,w2,w11,w492,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_14 : LevelN true s12_T 6 s12_d_6_14 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 444 [3509202081130941125,8442850838954838795,2158036463517106219,827312328528814072,1968956073674359519,16072272895840430939,7218694345791140674,7352983203483428107,14552575687511979389,2463665856572441973,1982346011796517043,9287075542089533467,16307780687433336091,3822407034432773968,800281928361792795,795732132974710962,406884303224484354,17461548962476269045,3827485033046881805,16304192238007310370,3613400787516600498,17744427908164946738,5801113199435281181,12613328322502607367,17322020597522412863,17848941776063105863,17853146298080687906,4486393623242465241,2518409749121155807,17560575225521136535,16097586853265249053,12943872652765016209,17428787750155811251,3310849610906279418,17816766950631636817,12840520457076319277,12983309492402200051,5971652100277728700,14237378157193669457,17677707541123167685,5783756734989901718,17488248397940151296,11042831659818952004,1797702820087671563,804749270926175019,16081092089897595571,10511135637231237681,193905657447652225,17668662931615319104,16091842140328100893,10199864953615021138,3311925694566373589,17525]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_15 : List (List Nat) := [[w3,w4,w2,w25,w11,w492,w46],[w3,w4,w2,w25,w492,w46],[w500,w3,w4,w2,w11,w492,w46],[w28,w3,w4,w2,w492,w46],[w3,w4,w2,w11,w1034,w492,w46],[w3,w4,w2,w11,w1034,w46],[w1035,w3,w4,w2,w11,w492,w46],[w497,w3,w4,w2,w11,w46],[w1036,w3,w4,w2,w11,w46],[w28,w3,w494,w4,w2,w46],[w3,w4,w2,w25,w11,w1037],[w791,w3,w4,w2,w11,w46],[w3,w495,w122,w4,w2,w11,w46],[w3,w122,w4,w2,w11,w496,w46],[w3,w4,w2,w11,w496,w46],[w497,w3,w122,w4,w2,w11,w46],[w498,w3,w122,w4,w2,w11,w46],[w3,w122,w2,w11,w38,w46],[w3,w122,w4,w2,w25,w11,w46],[w3,w122,w4,w2,w25,w11],[w500,w3,w122,w4,w2,w11],[w28,w3,w122,w4,w2,w11,w46],[w3,w1038,w2,w11,w38,w46],[w42,w501,w3,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_15 : LevelN true s12_T 6 s12_d_6_15 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 396 [12321904787321026443,9596601974933312223,12337983773839779723,4861269898741380267,5971650509401715508,14372239490318584695,12695704252299916227,2194100749378226103,825419574005027551,816574349816495047,13239591904779284920,12734384377624049532,216234471190648112,1121643216374116496,47906825053744639,3666681080452247561,5167799993256032947,795745320019551380,16375163568942232915,1029014740186308720,16072312290387766775,13189675332190370898,1040815417220937680,16082477633928843999,3634513611263586130,6400005255491088419,3630709762830732685,3311044110380371475,7124525483099873094,11974501187300240887,4274724248940918576,4229757739320304351,17516238341686878007,16088597273725089325,2861956984150341218,8623023755345672494,3707243344027935455,1493225327746382512,10714970671161220657,3310587323135156641,3312914493714586422,2534]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_16 : List (List Nat) := [[w501,w3,w2,w25,w11,w38,w46],[w501,w3,w2,w25,w38,w46],[w500,w501,w3,w2,w11,w38,w46],[w28,w501,w3,w2,w38,w46],[w501,w3,w2,w11,w35,w38,w46],[w501,w3,w2,w11,w35,w46],[w39,w501,w3,w2,w11,w38,w46],[w92,w501,w3,w2,w11,w46],[w234,w30,w501,w3,w2,w11,w46],[w30,w501,w3,w2,w11,w217,w46],[w501,w3,w2,w11,w217,w46],[w92,w30,w501,w3,w2,w11,w46],[w30,w501,w3,w236,w2,w11,w46],[w30,w501,w3,w2,w25,w11,w46],[w28,w30,w501,w3,w2,w11,w46],[w3,w4,w2,w25,w11,w505,w46],[w3,w4,w2,w11,w505,w46],[w501,w3,w2,w25,w11,w391,w46],[w501,w3,w2,w11,w391,w46],[w3,w1039,w4,w2,w11,w46],[w218,w501,w3,w2,w11,w46],[w502,w3,w4,w2,w11,w46],[w501,w3,w180,w2,w11,w46],[w506,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_16 : LevelN true s12_T 6 s12_d_6_16 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 347 [12364832563303222787,16072972460001110700,16103583001613301090,8277503466539973986,2204713652885105456,2205848790392584555,10821574529790796511,14605430030074044283,12734696181733177267,2203164461805847488,11974502664025301727,11052027796610148747,11293229843332786534,15650647718828798687,11053534477871388615,3311116454015955679,17521705911724143175,7434865135049725229,17543541397635018227,4659879068522678061,815351709721868983,7434874193864341007,12335412274066389883,6173093010076469043,13498096959978406058,836177727080345776,9345453060296220850,805617569250883443,5150284148096198155,2368929347271701028,3765857220281088011,2173180827629488930,10749512368255602213,2177033781901533323,12734221565812083490,3765996313708812624,1052920449361052464,660545696479]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_17 : List (List Nat) := [[w501,w99,w4,w2,w11,w46],[w21,w4,w54,w11,w46,w36],[w4,w2,w54,w11,w38,w46,w36],[w124,w4,w2,w54,w11,w46,w36],[w30,w4,w2,w54,w11,w46,w36],[w155,w4,w2,w54,w11,w46,w36],[w4,w54,w11,w80,w46,w36],[w338,w4,w54,w11,w46,w36],[w633,w4,w54,w11,w46,w36],[w508,w4,w2,w11,w46,w36],[w534,w4,w2,w11,w46,w36],[w4,w2,w54,w25,w11,w46,w36],[w28,w4,w2,w54,w11,w46,w36],[w4,w2,w54,w79,w11,w46,w36],[w158,w4,w2,w54,w11,w46,w36],[w3,w4,w54,w11,w507,w46],[w3,w4,w229,w54,w11,w46],[w21,w3,w54,w11,w38,w46],[w21,w30,w3,w54,w11,w46],[w508,w21,w3,w4,w11,w46],[w21,w3,w4,w54,w11,w46,w394],[w28,w21,w3,w4,w54,w11,w46],[w30,w3,w2,w54,w11,w38,w46],[w3,w4,w54,w11,w38,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_17 : LevelN true s12_T 6 s12_d_6_17 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 363 [2891195709511577431,3312845549332946066,8277433347839502757,13143881814828628314,13527532208025988016,7886611151852088827,17811168884974118587,9683164569731784635,17737477688718128744,6353999941600688173,1694162268375756274,8277508160943063775,18234906220038317567,16080153028552755245,13117748825886013314,12118613101115977904,18267409089426064095,16071427320683948077,3311151638213685650,13503596178831499081,2967299939686353851,17343568579897361638,10583316628359842093,10583193708468484537,16098222116980189626,17995701175125127554,7120472017151125805,6963373605227240347,6583026372061070047,16112859940970690060,7107489365998041986,3311935299863216863,16802364523324424041,2142432350033350971,1903451043562199169,17344948621310877601,3310445579511491117,6980995235262697415,1918838705515802102,17372533166696488782,18019366574232361845,3310649499772234285,16874408611008340442,16269867179801798365,3166137052659396081,6132602733478026011,9430286522606380571,2428249039195318881,1276272612911820273,11736123666100232927,18060242965400543676,3310808343787805485,1880449516745973611,25172832]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_18 : List (List Nat) := [[w3,w4,w54,w38,w80,w46],[w42,w3,w4,w54,w11,w38,w46],[w42,w3,w4,w54,w11,w46],[w338,w3,w4,w54,w11,w38,w46],[w509,w3,w4,w2,w11,w38,w46],[w509,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w38,w46,w1040],[w534,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w54,w25,w38,w46],[w28,w3,w4,w2,w54,w38,w46],[w3,w4,w2,w54,w11,w35,w46],[w92,w3,w4,w2,w54,w11,w46],[w3,w4,w510,w54,w11,w46],[w3,w4,w2,w1041,w11,w46],[w3,w4,w414,w2,w54,w11,w46],[w124,w3,w4,w54,w80,w46],[w28,w124,w3,w4,w2,w54,w46],[w3,w4,w54,w11,w80,w46,w528],[w877,w3,w4,w54,w11,w46],[w3,w4,w2,w11,w540,w46,w528],[w508,w3,w4,w2,w11,w46,w528],[w1042,w3,w4,w2,w11,w46],[w309,w3,w4,w2,w54,w11,w46],[w30,w53,w4,w2,w54,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_18 : LevelN true s12_T 6 s12_d_6_18 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 344 [15791922631024894427,7400222426272997658,3312424468373485275,5866988745734152091,1953167075427685761,12732153012686653451,9430275709083955472,13194323920002358707,2140018658719677873,223894321011321851,3459849848228637606,12889095542976944923,1975913964587040191,18022239821488119659,2030550593739885613,13126917545539220804,11736124103053741729,877630023148329210,17419738838027453151,7040845345665821537,5888036158780399387,12734687569704005110,9871160504793280689,16107136164882815505,13746889178312979906,17538760438251337009,13313449301436038189,14042049579056857808,1612760704439619065,8659853228332212129,3313148229826122237,14042149068820515180,9273504317235277308,1263290072450744504,17844726555425693986,4619361692692048941,12813549088264760816,3701989062122754849,3311864380395101734,12885606722687596476,406459454811]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_19 : List (List Nat) := [[w53,w4,w2,w54,w11,w46],[w30,w3,w4,w264,w54,w11,w46],[w3,w4,w264,w54,w11,w46],[w30,w3,w4,w2,w1043,w11,w46],[w3,w4,w2,w1043,w11,w46],[w3,w4,w2,w54,w11,w217,w46],[w30,w3,w4,w54,w11,w80,w46],[w338,w30,w3,w4,w54,w11,w46],[w30,w3,w4,w2,w11,w540,w46],[w508,w30,w3,w4,w2,w11,w46],[w534,w30,w3,w4,w2,w11,w46],[w118,w4,w54,w11,w80,w46],[w3,w4,w54,w25,w80,w46],[w3,w4,w54,w11,w80,w46,w394],[w28,w3,w4,w54,w11,w80,w46],[w28,w3,w4,w54,w80,w46],[w3,w4,w54,w11,w55,w80,w46],[w3,w4,w54,w11,w55,w46],[w320,w3,w4,w54,w11,w80,w46],[w396,w3,w4,w54,w11,w46],[w338,w401,w4,w54,w11,w46],[w3,w4,w54,w11,w514,w46],[w28,w338,w3,w4,w54,w11,w46],[w118,w4,w2,w11,w540,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_19 : LevelN true s12_T 6 s12_d_6_19 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 339 [13283520724345944251,13500434839802458288,6714299403090452258,17321089826882085087,1538157337039043885,9430274952585218853,795759557938291192,436270520386826421,13448931775275550235,3918983913317052849,16105357457550713567,7265114457598488928,3312629381614743034,3311290909670187371,17661801970473743965,3310229095177366829,17733881013575438541,1974778817740485931,13083766008516601990,18361984525776153510,12118609260688702765,12748002136011497307,1982114759416963075,18014428772281017055,6786348171743149613,9683784709303874271,16135603564838828712,3312365498421984130,3314599707763990414,12804217400631909352,818260600020841909,6582865373497057115,14041961594368013023,16107153871790222844,3311864379798843874,10583278426924441433,1202937948058869537,795759562124761883,2967293530901428763,1992392798613695291,16071952488867465318,16114356338579130258,1976485261067455714,10498091270887628614,67041560648638902]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_20 : List (List Nat) := [[w539,w3,w4,w2,w11,w46],[w570,w3,w4,w11,w540,w46],[w3,w4,w2,w25,w540,w46],[w28,w3,w4,w2,w540,w46],[w3,w4,w2,w11,w530,w540,w46],[w3,w4,w2,w11,w530,w46],[w538,w3,w4,w2,w11,w540,w46],[w1044,w3,w4,w2,w11,w46],[w3,w4,w516,w2,w11,w46],[w3,w4,w2,w517,w11,w46],[w28,w508,w3,w4,w2,w46],[w1045,w3,w4,w2,w11,w46],[w1046,w3,w4,w2,w11,w46],[w534,w401,w4,w2,w11,w46],[w3,w4,w518,w2,w11,w46],[w3,w4,w2,w11,w1047,w46],[w28,w534,w3,w4,w2,w11,w46],[w4,w2,w54,w11,w402,w46],[w3,w4,w2,w54,w11,w391,w46],[w3,w4,w54,w11,w403,w46],[w3,w4,w2,w11,w1048,w46],[w218,w3,w4,w2,w54,w11,w46],[w194,w3,w4,w54,w11,w46],[w1049,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_20 : LevelN true s12_T 6 s12_d_6_20 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 465 [7364319646348695819,16110912002311406675,7357634627301187554,8583491328764697466,10913271339700090692,12804213637249267515,3311611585129133488,63534298209378284,7570320014725051910,4259027868361553338,3581820953075332431,5816035371702608307,1031339405352069899,4089749306149109787,12966671490868798262,16406816162000532400,7733616498994392560,16167929319920875627,16157630331218767345,16070034242610787248,2453084306209488274,7363481062517982219,12835457153785090595,7351079773038400816,12733475229754094112,822841407922643382,1035599186583007413,6950465045376227867,3834720573841897011,7467445037408825781,533662120565388800,13440070228840786523,795911936776077477,1974091454811601498,11736128888463104859,792652942144550320,1971318912976990384,1971199066080746331,1974858241097293920,802116518668328805,2918818590109207313,1955200443335909915,6919325317754737970,2379866663714]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_21 : List (List Nat) := [[w3,w4,w180,w2,w54,w11,w46],[w3,w180,w2,w54,w11,w46],[w3,w4,w1005,w54,w11,w46],[w3,w4,w2,w1050,w11,w46],[w28,w99,w4,w2,w54,w11,w46],[w99,w4,w2,w54,w11,w46],[w3,w4,w189,w2,w54,w11,w46],[w396,w28,w3,w4,w54,w11,w46],[w28,w3,w4,w2,w185,w11,w46],[w3,w4,w2,w185,w11,w46],[w3,w4,w2,w25,w11,w544,w46],[w3,w4,w2,w25,w544,w46],[w500,w3,w4,w2,w11,w544,w46],[w28,w3,w4,w2,w544,w46],[w3,w4,w2,w11,w1051,w544,w46],[w3,w4,w2,w11,w1051,w46],[w1052,w3,w4,w2,w11,w544,w46],[w132,w3,w4,w2,w11,w46],[w546,w3,w4,w2,w11,w46],[w28,w3,w547,w4,w2,w46],[w28,w3,w4,w2,w11,w549],[w1053,w3,w4,w2,w11,w46],[w3,w551,w134,w4,w2,w11,w46],[w3,w134,w4,w2,w11,w552,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_21 : LevelN true s12_T 6 s12_d_6_21 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 407 [7040641036881279677,6511038192158941410,1019012029096307234,12686959125204087307,1019009792624754864,7350478452226634267,10317170261604320352,16101744017103345655,9816592588520797938,3311184424099083647,3310747956115536203,13220806963228261166,13283716192346973113,17500853886441862497,17500775044222213931,1962227311586685880,1962191865502379510,16263964116953313471,10017800404921432992,38314112000046519,16081778432215413471,1046971961641907633,5118225783163684932,12733283320997632839,9260866722178904245,13267308592382871552,1969466904564495797,12804209499865919671,3310349632765890160,3508501694195383295,12684388935059342165,16085450760118127363,13596402725485261059,1010777513308194956,4463683223469076484,279017056245588544,16990897280958778181,796617113367233771,9242654935570797323,279069583356666376,8575943336666327942,2189442544]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_22 : List (List Nat) := [[w3,w4,w2,w11,w552,w46],[w132,w3,w134,w4,w2,w11,w46],[w553,w3,w134,w4,w2,w11,w46],[w3,w134,w4,w2,w25,w11,w46],[w3,w134,w4,w2,w11,w394],[w28,w3,w134,w4,w2,w11,w46],[w28,w3,w134,w4,w2,w11],[w3,w554,w4,w11,w80,w46],[w135,w3,w4,w25,w11,w80,w46],[w135,w3,w4,w25,w80,w46],[w135,w3,w4,w11,w80,w46,w394],[w500,w135,w3,w4,w11,w80,w46],[w28,w135,w3,w4,w11,w80,w46],[w28,w135,w3,w4,w80,w46],[w135,w3,w4,w11,w55,w80,w46],[w135,w3,w4,w11,w55,w46],[w135,w3,w4,w11,w80,w46,w558],[w320,w135,w3,w4,w11,w80,w46],[w396,w135,w3,w4,w11,w80,w46],[w396,w135,w3,w4,w11,w46],[w397,w338,w135,w3,w4,w11,w46],[w338,w135,w3,w4,w11,w514,w46],[w135,w3,w4,w11,w514,w46],[w396,w338,w135,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_22 : LevelN true s12_T 6 s12_d_6_22 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 255 [8595199411559118603,7639195133941449695,2018702777431061936,8650574718518030466,3366546540604702200,16081994212604162050,278979115523468803,9857195414183273407,279082705432034082,1036222552731273997,5593540056715752,13237403918408081291,1432016181416933301,4701193631130685105,12781565345588444856,9692096010339087797,4465622354302464235,10141178077005212577,16135055972016143864,13924553614879010835,4466466781187085279,13093284517472624609,13237686450209011637,16087207481582268695,12692234379317868819,16096185987840949758,16127739866115478051,13930264725292970787,17347503079874969074,9384922228245361213,17383317082424152523,16990897476856388443,3218545678673912799,16938331816136024620,10098160746131694559,2584905811491962360,39256546079]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_23 : List (List Nat) := [[w338,w135,w3,w4,w453,w11,w46],[w338,w135,w3,w4,w25,w11,w46],[w28,w338,w135,w3,w4,w11,w46],[w3,w4,w2,w25,w11,w563,w46],[w3,w4,w2,w11,w563,w46],[w135,w3,w4,w25,w11,w403,w46],[w135,w3,w4,w11,w403,w46],[w28,w135,w3,w4,w2,w25,w11],[w135,w3,w4,w2,w25,w11,w394],[w3,w556,w4,w2,w11,w46],[w194,w135,w3,w4,w11,w46],[w564,w3,w4,w2,w11,w46],[w135,w557,w4,w2,w11,w46],[w135,w3,w180,w2,w11,w46],[w135,w3,w4,w1005,w11,w46],[w500,w28,w135,w3,w4,w2,w11],[w28,w136,w3,w4,w2,w11,w46],[w136,w3,w4,w2,w11,w46],[w28,w135,w99,w4,w2,w11,w46],[w135,w99,w4,w2,w11,w46],[w396,w28,w135,w3,w4,w11,w46],[w171,w4,w2,w11,w568,w46,w528],[w30,w171,w4,w2,w11,w568,w46],[w28,w171,w4,w2,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_23 : LevelN true s12_T 6 s12_d_6_23 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 368 [13263439412067557164,17936573100241075710,13996613985600287549,12275540473773547396,8897805592057043803,3737806274252460883,13057025362011621378,8870713970854492293,13115572123031240795,13294933652685239735,4463190733547945653,8304057372699254545,811786156489355787,1431999737095554936,16945938237017170627,1019999651884047240,792645858071618059,2896904324670556288,6980372714808680880,16084058447169040931,16092921856488690963,4758261857138125107,16108006572108799780,2427970762389191475,2355858360978636814,3737832925633308689,16135055799729260296,838019107747147059,3508501694084166623,15221588056763970389,4308546816578161435,16073008331303414763,4465093896921069331,8643320226705029059,18375776302892319711,16085515742987399485,11178659634063142979,12948134662583842619,14844954241843584803,4259020128889583045,4845296727333527388,16109725495223896872,2811156508312517939,13195740569409631415,2690563047600]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_24 : List (List Nat) := [[w171,w4,w2,w11,w46,w956],[w141,w171,w4,w2,w11,w46],[w3,w2,w10,w11,w568,w38,w46],[w30,w3,w2,w10,w11,w568,w46],[w567,w3,w4,w2,w11,w46],[w718,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w10,w25,w568,w46],[w28,w3,w4,w2,w10,w568,w46],[w3,w4,w2,w10,w11,w140,w46],[w3,w4,w2,w10,w11,w46,w956],[w141,w3,w4,w2,w10,w11,w46],[w692,w3,w4,w2,w10,w11,w46],[w62,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w569,w46],[w3,w4,w2,w1054,w11,w46],[w3,w4,w2,w229,w11,w568,w46],[w21,w30,w3,w2,w11,w568,w46],[w21,w570,w3,w4,w11,w46],[w21,w3,w4,w2,w25,w568,w46],[w21,w3,w4,w2,w11,w140,w46],[w141,w21,w3,w4,w2,w11,w46],[w241,w3,w4,w2,w11,w568,w46],[w44,w4,w2,w11,w568,w46],[w580,w3,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_24 : LevelN true s12_T 6 s12_d_6_24 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 295 [12731925126380165922,16079174353099099680,16074770272232809027,16504285307818865475,4890702835215962544,5428902725333683797,5851369943771084458,17731886922302837585,3499344281026184253,17983880024071747888,10971858748865672253,8824691611160626143,1983123926455767891,15293652331845351623,49552312036013892,12923109408467398890,8596127837202362544,6043817772050538315,4463413868398657008,1953213403570102037,13141986597479455628,11624880918518412625,17459264150772661753,6043604837230896189,3626488365067684660,16096820809901102047,2545623428001704515,18118179989056332875,10904745977180392203,16102485493877789663,12922291146874423635,13075450239517022544,116]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_25 : List (List Nat) := [[w30,w3,w2,w11,w568,w38,w46],[w34,w3,w4,w2,w568,w38,w46],[w570,w3,w4,w2,w11,w38,w46],[w42,w3,w4,w2,w11,w568,w46],[w42,w3,w4,w11,w568,w46],[w3,w4,w2,w25,w568,w38,w46],[w3,w4,w2,w11,w140,w38,w46],[w141,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w568,w35,w46],[w143,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w304,w568,w46],[w105,w580,w3,w2,w11,w46],[w105,w30,w3,w2,w11,w568,w46],[w105,w3,w4,w2,w25,w568,w46],[w105,w3,w4,w2,w11,w140,w46],[w141,w105,w3,w4,w2,w11,w46],[w575,w3,w4,w2,w11,w568,w46],[w3,w1055,w2,w11,w416,w46],[w30,w3,w2,w11,w568,w416,w46],[w570,w3,w4,w2,w11,w416,w46],[w106,w3,w4,w2,w11,w568,w46],[w106,w3,w4,w11,w568,w46],[w3,w4,w2,w25,w568,w416,w46],[w3,w4,w2,w11,w140,w416,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_25 : LevelN true s12_T 6 s12_d_6_25 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 254 [3865563987640779957,7371013550061081567,3990671380209557843,16707188134788537110,17832657894270900128,17671553076830917949,6043649603902193143,4464680574511197229,519447273547133157,6043713318251334484,3635091496874406108,12901417861390216055,17830050420875540272,6279990833365587517,8410881751386570226,449789639191560277,7367314374744820533,3991278933835342815,13070536057637035810,17814379611350777328,7367313275232593469,8134824353523348037,11979005144994387787,17821833499191325159,7196706291124651581,1977570310293141022,6447481749750527771,9179426171031255383,6043673967438361567,8349662980143887544,13867673263133291922,30659567482]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_26 : List (List Nat) := [[w141,w3,w4,w2,w11,w416,w46],[w3,w4,w2,w11,w568,w383,w46],[w3,w4,w2,w11,w568,w1056],[w3,w4,w2,w11,w568,w146,w46],[w3,w4,w2,w11,w568,w146],[w577,w580,w3,w2,w11,w46],[w577,w30,w3,w2,w11,w568,w46],[w577,w3,w4,w2,w25,w568,w46],[w577,w3,w4,w2,w11,w140,w46],[w141,w577,w3,w4,w2,w11,w46],[w3,w4,w2,w1057,w11,w46],[w1058,w3,w4,w2,w11,w46],[w3,w4,w1059,w2,w11,w46],[w580,w3,w4,w2,w11,w46,w624],[w338,w580,w3,w4,w2,w11,w46],[w580,w3,w4,w2,w25,w46],[w28,w580,w3,w4,w2,w46],[w4,w78,w2,w11,w568,w46],[w3,w4,w2,w11,w581,w46],[w1060,w3,w4,w2,w11,w46],[w3,w27,w4,w2,w25,w568,w46],[w3,w27,w4,w2,w11,w140,w46],[w570,w3,w4,w2,w11,w46,w528],[w877,w3,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_26 : LevelN true s12_T 6 s12_d_6_26 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 341 [17965948835586557845,8576895981269673533,10624961775058498674,17798863642329968930,17827285773639440189,3978732420743001917,16101903446351484697,7196637268862269043,15016091412316244859,8349540934336426584,16080888018492603897,7439368547282371955,4464039059538179251,17830840825926349751,1948681002072905533,6172837856639970315,1964914406330872250,599462900813269914,10580280759825730315,5445055410446347531,9345453379554595659,16090117120357380643,12684763402427743603,10512731134350764740,4928132033903414094,3499344823294271247,16078531375057877296,5510033401616244339,4465162591110772023,648712656370517768,4042855340911727371,5426438124464179979,16089963155872497145,1104292523229966689,2899742298111229428,5412044393041338806,433]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_27 : List (List Nat) := [[w3,w4,w2,w793,w568,w46],[w309,w3,w4,w2,w568,w46],[w3,w4,w2,w11,w140,w568,w528],[w3,w4,w2,w11,w140,w528],[w3,w4,w2,w11,w1061,w46],[w1062,w3,w4,w2,w11,w46],[w3,w4,w2,w288,w568,w46],[w3,w4,w2,w892,w568,w46],[w3,w4,w2,w11,w1063,w46],[w3,w4,w2,w11,w1064,w46],[w3,w4,w2,w264,w11,w568,w46],[w30,w3,w4,w2,w11,w584,w46],[w3,w4,w2,w11,w584,w46],[w30,w3,w585,w4,w2,w11,w46],[w3,w585,w4,w2,w11,w46],[w570,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w25,w568,w46],[w28,w30,w3,w4,w2,w568,w46],[w30,w3,w4,w2,w11,w140,w568],[w30,w3,w4,w2,w11,w140,w46],[w30,w3,w4,w2,w11,w140],[w141,w30,w3,w4,w2,w11,w568],[w141,w30,w3,w4,w2,w11],[w692,w30,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_27 : LevelN true s12_T 6 s12_d_6_27 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 335 [4908959509776435979,147223799690635019,4775847768640083314,2986489150601065031,1982067979034079243,3842457939194085552,1019799448039043512,8152240399544529419,2450154125292943025,1880597197736686148,6004267944834630154,1019012954584102946,9347381913179959307,2612617796541162267,13194222112992386827,4846849391231976625,3996245240160420280,49551979171759939,1982510785627364939,16479590434613168155,6132627525100649968,5429157457498694067,2159058067122192863,5220762504307730232,8224715591101265205,4680382642555969335,18110063877633033183,10970192033824855613,16590682975628640505,2469154863817782239,4890667568800626500,7367322002605293044,71413826278197]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_28 : List (List Nat) := [[w118,w4,w2,w11,w568,w46],[w570,w3,w4,w11,w80,w46],[w3,w4,w2,w25,w568,w80,w46],[w3,w4,w2,w11,w140,w80,w46],[w141,w3,w4,w2,w11,w80,w46],[w3,w4,w2,w11,w568,w55,w46],[w3,w4,w115,w2,w11,w568,w46],[w3,w4,w2,w98,w11,w568,w46],[w28,w34,w3,w4,w2,w568,w46],[w34,w3,w4,w2,w11,w46,w956],[w692,w34,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w568,w540,w46],[w3,w4,w2,w11,w140,w540,w46],[w141,w3,w4,w2,w11,w540,w46],[w3,w4,w2,w11,w568,w530,w46],[w3,w4,w588,w2,w11,w568,w46],[w3,w4,w2,w589,w11,w568,w46],[w28,w570,w3,w4,w2,w568,w46],[w570,w3,w4,w2,w11,w46,w956],[w692,w570,w3,w4,w2,w11,w46],[w3,w4,w588,w2,w11,w46],[w1065,w3,w4,w2,w11,w46],[w570,w3,w4,w2,w11,w46,w1066],[w570,w3,w4,w2,w589,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_28 : LevelN true s12_T 6 s12_d_6_28 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 201 [10883805457370801675,4465173361880101094,16576490636956952264,4463764759645942192,4465513326923360952,9502355179677180376,3848133980341825660,5406048406230023670,17992658637896857163,17887718103892801597,7094866819583162985,9502458146135439236,13021983382989734078,13165439247358079924,6248077847771679568,5095952186221483317,3141570766561108,49733226368160523,13160560565423913755,2924236521544515]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_29 : List (List Nat) := [[w3,w4,w2,w589,w11,w46],[w570,w3,w4,w2,w25,w46],[w570,w3,w4,w2,w11,w46,w394],[w28,w570,w3,w4,w2,w11,w46],[w28,w570,w3,w4,w2,w46],[w398,w4,w2,w11,w568,w46],[w282,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w267,w568,w46],[w268,w3,w4,w2,w568,w46],[w3,w4,w2,w11,w1067,w46],[w1068,w3,w4,w2,w11,w46],[w3,w4,w306,w2,w11,w568,w46],[w338,w3,w4,w2,w11,w591,w46],[w3,w4,w2,w11,w591,w46],[w338,w3,w4,w592,w2,w11,w46],[w3,w4,w592,w2,w11,w46],[w338,w3,w4,w2,w25,w568,w46],[w28,w338,w3,w4,w2,w568,w46],[w338,w3,w4,w2,w11,w140,w46],[w692,w338,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w568,w391,w46],[w3,w4,w2,w11,w568,w403,w46],[w28,w3,w4,w2,w25,w568,w46],[w28,w3,w4,w2,w25,w568]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_29 : LevelN true s12_T 6 s12_d_6_29 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 282 [9652502488339397435,9347312643545447179,47880551002541595,12253813146256511967,12948047268969864011,8216264731911176371,11796778860926287354,8603069300256736186,306247113694198596,7065705209825861104,12685256326189957670,144592052866190848,12732873174135387202,50737727384526880,793117437732401163,1982521936131399856,6293416620493514779,8595199411556611915,792835313196569567,595747514383381680,9889329429035879179,13008997131392357343,13770749937337244545,16071995023059288500,10655378600828910227,8072491395283305515,133753]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_30 : List (List Nat) := [[w692,w3,w4,w2,w25,w11,w46],[w3,w4,w2,w25,w568,w391,w46],[w486,w3,w4,w2,w25,w568,w46],[w3,w4,w2,w25,w568,w403,w46],[w692,w3,w4,w2,w25,w568,w46],[w737,w4,w2,w11,w568,w46],[w194,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w140,w394],[w3,w4,w180,w2,w11,w568,w46],[w3,w180,w2,w11,w568,w46],[w3,w1007,w2,w11,w568,w46],[w3,w4,w2,w1005,w11,w568,w46],[w99,w4,w2,w11,w568,w46],[w3,w4,w2,w230,w11,w568,w46],[w28,w3,w4,w2,w11,w140,w46],[w28,w3,w4,w2,w11,w140],[w141,w28,w3,w4,w2,w11],[w28,w99,w4,w2,w568,w46],[w28,w3,w4,w2,w230,w568,w46],[w28,w3,w4,w2,w140,w568,w46],[w28,w3,w4,w2,w140,w568],[w141,w28,w3,w4,w2,w568],[w3,w4,w2,w11,w568,w582,w46],[w3,w4,w2,w11,w568,w1069,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_30 : LevelN true s12_T 6 s12_d_6_30 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 268 [2644365230908509083,4664484425775223775,795804573383133986,2817953432137396706,6392097867106879758,10039843945972053323,10539586420116006069,727922023197581314,13286940190292845058,11201027365645257505,2347465533984045323,2823075129426787826,15653938515941430239,8752547354355179698,5438506354472591394,16079825668622524528,5437830624055537299,13991439255235686882,4262418905294149376,8215259659297141684,8134187994215708491,5940341043650249767,2738668761855757108,2118]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_31 : List (List Nat) := [[w3,w4,w2,w11,w140,w956],[w692,w3,w4,w2,w11,w140,w46],[w692,w3,w4,w2,w11,w140],[w3,w4,w2,w11,w140,w582,w46],[w3,w4,w2,w11,w582,w46],[w587,w3,w4,w2,w11,w140,w46],[w3,w4,w2,w11,w140,w1069,w46],[w3,w4,w2,w11,w1069,w46],[w1014,w3,w4,w2,w11,w568,w46],[w1070,w3,w4,w2,w11,w46],[w1014,w3,w4,w2,w11,w46],[w3,w4,w142,w2,w11,w568,w46],[w3,w142,w2,w11,w568,w46],[w3,w1071,w2,w11,w568,w46],[w3,w4,w2,w1072,w11,w568,w46],[w141,w692,w3,w4,w2,w11],[w3,w4,w142,w2,w11,w46],[w3,w142,w2,w11,w46],[w3,w4,w2,w1072,w11,w46],[w3,w4,w2,w596,w11,w568,w46],[w692,w99,w4,w2,w11,w46],[w99,w4,w2,w11,w46],[w3,w4,w1073,w2,w11,w46],[w692,w3,w4,w2,w596,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_31 : LevelN true s12_T 6 s12_d_6_31 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 364 [16138998850511147234,5407448932936002963,1084048882818104821,5772354154089280854,8349433099795512432,829142515287280438,6564870926517340955,1978799358738456603,5888531327393427896,5141230761041680184,8666110213753015070,5123719315618826267,6004624001814842142,13203979386252210402,4819497830525564085,1813043242659096868,5412001996328823577,2818742728936004486,2355957916648772575,16092686814937464132,527063772970637667,17707342612568224835,16452111093355317821,2874505740918060209,1991793029979775154,9735450354426208324,11808290310477456932,2520284326652951410,5349701859195200479,6672560176819020347,8769563054745031609,6278751580995172791,9626256828460126393,11808248253108158901,531314]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_32 : List (List Nat) := [[w3,w4,w2,w596,w11,w46],[w3,w4,w151,w2,w611,w11,w46],[w3,w4,w151,w2,w11,w46,w150],[w3,w152,w4,w151,w2,w11,w46],[w171,w4,w151,w2,w11,w46,w36],[w171,w3,w27,w151,w2,w11,w46],[w30,w171,w3,w151,w2,w11,w46],[w171,w3,w4,w597,w151,w11,w46],[w23,w171,w3,w4,w151,w11,w46],[w23,w171,w3,w4,w11,w46],[w171,w3,w4,w160,w2,w11,w46],[w161,w171,w3,w4,w2,w11,w46],[w28,w171,w3,w4,w151,w2,w46],[w4,w151,w2,w11,w46,w36],[w3,w151,w2,w10,w11,w46],[w21,w3,w151,w2,w11,w46],[w3,w27,w151,w2,w11,w46],[w30,w3,w151,w2,w11,w46],[w3,w4,w597,w151,w11,w46],[w3,w4,w2,w598,w11,w46],[w23,w3,w4,w151,w2,w11,w46],[w23,w3,w4,w151,w11,w46],[w23,w3,w4,w2,w11,w46],[w23,w3,w4,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_32 : LevelN true s12_T 6 s12_d_6_32 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 460 [3582959897434340123,9378776166109918517,9463781788848195643,14216854938217456607,3768466856868462066,6067692281345851397,18132581972076003266,6626382607519238717,16098747931889909238,17298224875856329379,11627944266204973885,12160257873275172262,4466016386944756565,16108489926933981882,13847229623688888227,4466625110937039620,13159716795818249019,16112714170129166351,12961249344417035699,12339293105009933815,18281201376438236127,4463261568127200061,14114048401763196684,7799660351289310707,12961319456880444383,16083340016014089653,14114182190239209667,14114015883795880873,16130676447627969883,4463973952237975219,16123976345071116252,17715293263474062533,766126367642057533,16099011037121922384,16090585167287235539,405328640823088595,16541030104685698384,6076261705379036656,6258694873684983284,14221723153649761718,1647151484648156254,16094690649593601889,18280309950057938131,10111062111030070077,18038129079412789515,11925724987549285693,6752488767017145819,14822436592427961432,6248081671778051416,16419935004585550815,1953395772596567540,1973480801224035083,18280587790848876356,16099051132606475069,13668914915075401427,10249621837862657953,13410430328704391963,12555457116873104289,10149897194391164267,6248085638445249503,9024639069637042027,16420032861127458298,15613437]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_33 : List (List Nat) := [[w3,w4,w160,w151,w2,w11,w46],[w3,w4,w160,w2,w11,w46],[w602,w3,w4,w151,w2,w11,w46],[w161,w3,w4,w2,w11,w46],[w3,w4,w151,w2,w11,w80,w46],[w3,w4,w151,w2,w11,w46,w624],[w338,w3,w4,w151,w2,w11,w46],[w3,w4,w151,w2,w25,w46],[w3,w4,w151,w2,w11,w46,w394],[w28,w3,w4,w151,w2,w11,w46],[w28,w3,w4,w151,w2,w46],[w609,w3,w4,w2,w11,w46,w150],[w609,w3,w152,w4,w2,w11,w46],[w171,w608,w3,w4,w2,w11,w46],[w171,w609,w4,w2,w11,w46,w36],[w30,w171,w609,w3,w2,w11,w46],[w28,w171,w609,w3,w4,w2,w46],[w3,w4,w2,w611,w11,w46,w150],[w3,w152,w4,w2,w611,w11,w46],[w171,w4,w2,w611,w11,w46,w36],[w613,w171,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w612,w11,w46],[w28,w171,w3,w4,w2,w611,w46],[w4,w2,w611,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_33 : LevelN true s12_T 6 s12_d_6_33 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 284 [15266997153340318687,4326618096844291578,4464123533918794719,4465534393133513740,6125793251744568796,16122110363612464592,13067229212483863523,9823792513087276368,14114206825176585995,9605058009845685185,4463551379942760731,5709988131319923759,1983259351457684219,11532246141374570156,4465551986564919306,53548390838827725,14763889384945074244,2543513123772191556,16070829067660361765,2950947918451820275,14250479921499455490,4467504720541249551,15267164520063426397,17167149912683331071,69756606635438308,17572805168518348275,17656310031721947035,855470606561287997,13109765141461466029,351029425141055426,6990957967721383488,2451329543331677723,9656004436165523888,5615994093309029203,14645125861389688608,17343566358945989855,16100454386888560717,5618808843343362052,27582062512]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_34 : List (List Nat) := [[w613,w3,w4,w2,w11,w46],[w3,w4,w2,w611,w11,w38,w46],[w3,w4,w2,w611,w11,w46,w528],[w30,w3,w4,w2,w611,w11,w46],[w3,w4,w2,w612,w611,w11,w46],[w3,w4,w2,w612,w11,w46],[w1074,w3,w4,w2,w611,w11,w46],[w614,w3,w4,w2,w11,w46],[w3,w4,w2,w611,w25,w46],[w3,w4,w2,w611,w11,w46,w394],[w28,w3,w4,w2,w611,w11,w46],[w28,w3,w4,w2,w611,w46],[w3,w4,w166,w2,w11,w46],[w3,w4,w2,w619,w11,w46],[w620,w4,w2,w11,w46,w36],[w620,w3,w27,w4,w2,w11,w46],[w30,w620,w3,w4,w2,w11,w46],[w171,w4,w2,w11,w150,w36],[w171,w3,w27,w4,w2,w11,w150],[w167,w171,w3,w4,w2,w11,w46],[w3,w4,w2,w10,w11,w46,w150],[w21,w3,w4,w2,w11,w46,w150],[w3,w4,w2,w11,w38,w46,w150],[w105,w3,w4,w2,w11,w46,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_34 : LevelN true s12_T 6 s12_d_6_34 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 335 [612542340192229643,6905149486290875461,5619653267653309723,5988522383590314976,17299697267049956575,3828426873362583885,13093566868443305183,6560437386093655472,12718311811275097311,5858604435752092081,17560010699370290027,1504010629992356692,12805716276499651414,4278505355055837616,11941581242779805114,1973614868326843615,7040832994427385926,4283290415672990504,8337200858428609759,16140124756572954427,815351709508308484,743100602448213519,229826197626899952,12732151915970114364,6004260493461638645,13296227573071983072,3007020126820191729,3475708128708471218,3471172362638595295,13088550361551396661,13034150844512026105,17784731877466177712,16091374196056187213,5855031425119615731,2656899705848548854,16096348931955556592,17798281037735080484,16088340921408832077,2656895148255098148,6]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_35 : List (List Nat) := [[w3,w27,w4,w2,w11,w150],[w167,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w80,w46,w150],[w338,w3,w4,w2,w11,w150],[w926,w3,w4,w2,w11,w46],[w3,w4,w792,w2,w11,w46],[w3,w792,w2,w11,w46],[w3,w4,w2,w1075,w11,w46],[w171,w152,w99,w4,w2,w11,w46],[w171,w99,w4,w2,w11,w46],[w171,w152,w4,w2,w11,w46,w36],[w171,w152,w4,w2,w11,w36],[w171,w3,w4,w610,w2,w11,w46],[w171,w3,w152,w27,w4,w2,w11],[w623,w171,w3,w152,w4,w2,w11],[w152,w99,w4,w2,w11,w46],[w152,w4,w2,w11,w46,w36],[w626,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w610,w2,w11,w46],[w3,w4,w610,w2,w11,w46],[w161,w3,w152,w4,w2,w11,w46],[w627,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w2,w622,w11,w46],[w3,w4,w2,w622,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_35 : LevelN true s12_T 6 s12_d_6_35 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 383 [12268964438335226098,2656843336219889408,802216071668170994,1009985366797695044,7083587247889785397,7242436875656900165,5332336729793895268,3842427147922999330,13164628643472438852,2355957779113746865,13078985610455530752,423971908133007489,2180270373316191262,12829385634118255072,9261657314670367520,12736755459107850308,16112641097730238905,2360494999775850756,14022815724792934594,14533646016274178224,4464488466730388512,11808157023405622223,17951983497435281114,2656907842696487501,13900843082516155900,18385065741897019936,5618726180868784973,351055705819832099,11251175902160138422,17572854788766360219,10518760420782956443,801767512304137439,4419599078789189813,9608769413833875285,17308793540972675509,4464117491411624781,6644180935621533642,5617919704832745474,1948654184802499522,3582248135887371019,7225492595078706485,2176]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_36 : List (List Nat) := [[w614,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w2,w10,w11,w46],[w21,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w2,w11,w38,w46],[w105,w3,w152,w4,w2,w11,w46],[w3,w152,w27,w4,w2,w11,w46],[w3,w152,w27,w4,w2,w11],[w623,w3,w152,w4,w2,w11],[w30,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w2,w11,w80,w46],[w3,w152,w4,w2,w11,w624],[w338,w3,w152,w4,w2,w11,w46],[w338,w3,w152,w4,w2,w11],[w171,w99,w4,w2,w11,w46,w36],[w99,w4,w2,w11,w46,w36],[w171,w4,w2,w10,w11,w46,w36],[w21,w171,w4,w2,w11,w46,w36],[w171,w4,w2,w11,w38,w46,w36],[w105,w171,w4,w2,w11,w46,w36],[w171,w27,w4,w2,w11,w46,w36],[w30,w171,w4,w2,w11,w46,w36],[w171,w154,w4,w2,w11,w46,w36],[w155,w171,w4,w2,w11,w46,w36],[w171,w4,w2,w11,w80,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_36 : LevelN true s12_T 6 s12_d_6_36 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 261 [3810013733794428127,12804786131604360703,2918200554143692227,5616855485285156063,7890797770602785316,4266120450216260439,14061123439310423263,7870098483196518187,5616921391010172409,7921248875840676755,3809769336603536654,7892540800450876759,2901689311807358175,5976925348697221741,4320872903732383221,5616096162789570357,5618382243351098020,3189919627885335220,13414001431614588955,17294428238956759715,14016251540235031373,908332510741670320,9245310314201611839,17449524070907120395,3007917326272812109,11226134621645120114,17317711837542014812,7430266009499429693,8772926472432211167,17782880109761615071,4465831144714880333,12961249043277922187,16117043808648010649,674335491210564]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_37 : List (List Nat) := [[w338,w171,w4,w2,w11,w46,w36],[w633,w171,w4,w2,w11,w46,w36],[w171,w4,w2,w25,w46,w36],[w28,w171,w4,w2,w11,w46,w36],[w28,w171,w4,w2,w46,w36],[w171,w4,w2,w79,w46,w36],[w158,w171,w4,w2,w11,w46,w36],[w158,w171,w4,w2,w11,w46],[w158,w171,w4,w2,w46,w36],[w30,w171,w3,w2,w10,w11,w46],[w28,w171,w3,w4,w2,w10,w46],[w634,w3,w4,w2,w11,w46],[w171,w62,w4,w2,w11,w46],[w171,w3,w4,w2,w229,w11,w46],[w21,w30,w171,w3,w2,w11,w46],[w28,w21,w171,w3,w4,w2,w46],[w3,w637,w4,w2,w11,w38,w46],[w171,w3,w27,w2,w11,w38,w46],[w30,w171,w3,w2,w11,w38,w46],[w171,w3,w4,w2,w38,w80,w46],[w171,w3,w4,w41,w11,w38,w46],[w42,w171,w3,w4,w11,w38,w46],[w42,w171,w3,w4,w11,w46],[w28,w171,w3,w4,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_37 : LevelN true s12_T 6 s12_d_6_37 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 253 [5618720744264753051,16112555920990723968,17992614026004773124,876427981922387277,16080578431820280034,16128504912162858836,2453371918249490948,836456004755833823,8206292043956859403,17481669873065255579,10583389090469608509,7315338872060251182,12753417862725460310,6386948905664948128,17602894407395754426,15849378727675438157,4203229606306963276,12304924127116110487,5619068802311283514,17639093831044135428,4378589301244081485,6115646736164015600,18110345438893678782,16096638157031732557,18429819481625659988,5619382930732227373,3768934703355855622,7268528488115692767,17660303076371680515,1950534060918008512,2656858391252007585,6115745046680887203,16115116276221606081,17682503481462601060,26189]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_38 : List (List Nat) := [[w171,w3,w4,w2,w11,w35,w46],[w92,w171,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w304,w46],[w105,w30,w171,w3,w2,w11,w46],[w105,w28,w171,w3,w4,w2,w46],[w171,w3,w4,w169,w2,w11,w46],[w3,w4,w169,w2,w11,w46],[w171,w4,w78,w2,w11,w46],[w171,w3,w4,w2,w11,w375,w46],[w171,w3,w27,w4,w2,w25,w46],[w28,w171,w3,w27,w4,w2,w46],[w171,w3,w1076,w4,w2,w11,w46],[w3,w1076,w4,w2,w11,w46],[w309,w171,w3,w4,w2,w11,w46],[w309,w171,w3,w4,w2,w46],[w171,w1077,w3,w4,w2,w11,w46],[w1077,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w288,w46],[w171,w3,w4,w2,w288,w46],[w30,w170,w3,w4,w2,w11,w46],[w171,w170,w3,w4,w2,w11,w46],[w170,w3,w4,w2,w11,w46],[w30,w895,w3,w4,w2,w11,w46],[w30,w171,w53,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_38 : LevelN true s12_T 6 s12_d_6_38 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 263 [16087506523664944624,168004325451101508,7641283922287289567,7227702515720783824,15520775453370348511,8524750880624209928,814258788985420075,6115775370878520215,13280248898902035955,17654176558091043249,14889990234910463565,14515351515848064500,5616588430526067908,16079861535519072193,13024802508223936804,16120157612371553138,16071487654380878948,2617962660878042323,7268605099881686239,1018009276648844588,811786484493858131,795767631686468400,2102600573488801536,802215826071609924,1022892717026848771,5490582279308968114,12845407573866386252,8445376235778744496,1982503237006592779,15551774147442948123,1081144650561310199,6001009553327934960,348341]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_39 : List (List Nat) := [[w171,w53,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w217,w46],[w30,w171,w3,w4,w2,w25,w46],[w28,w30,w171,w3,w4,w2,w46],[w119,w171,w3,w4,w2,w11,w46],[w28,w171,w3,w4,w2,w80,w46],[w171,w3,w4,w2,w11,w55,w46],[w3,w1078,w4,w2,w11,w46],[w282,w171,w3,w4,w2,w11,w46],[w268,w171,w3,w4,w2,w46],[w640,w3,w4,w2,w11,w46],[w171,w401,w4,w2,w11,w46],[w171,w3,w4,w306,w2,w11,w46],[w28,w338,w171,w3,w4,w2,w46],[w218,w171,w3,w4,w2,w11,w46],[w28,w171,w99,w4,w2,w11,w46],[w171,w3,w4,w189,w2,w11,w46],[w28,w171,w99,w4,w2,w46],[w490,w28,w171,w3,w4,w2,w46],[w28,w171,w3,w4,w189,w2,w46],[w92,w28,w171,w3,w4,w2,w46],[w28,w171,w3,w607,w4,w2,w46],[w28,w171,w3,w4,w2,w230,w46],[w396,w28,w171,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_39 : LevelN true s12_T 6 s12_d_6_39 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 226 [17879279860362502005,1246932995228896061,4962915447090893535,12733672095037738489,2832192852811206128,965141460578170079,4680445987563664607,4463690988571217394,5138027071132819613,16115091094804324448,5138027067789587204,13273606797045838347,12684529136363602353,17469463713472925782,8120592942675672893,1977282840816332986,13075321508438476811,5709989623960042097,16103399256650030698,5874749975250564980,8421455827728511056,12868204237762573352,11172109200565574432,1504160455241704091,16111431893222632951,16109924211566258804,3203431213346858995,3151506324240299231,180511169246912258,598401469489509599,65177436390623]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_40 : List (List Nat) := [[w176,w4,w2,w10,w11,w46,w36],[w21,w176,w4,w2,w11,w46,w36],[w176,w784,w4,w2,w11,w46,w36],[w176,w4,w2,w11,w38,w46,w36],[w105,w176,w4,w2,w11,w46,w36],[w124,w176,w4,w2,w11,w46,w36],[w176,w4,w2,w11,w80,w46,w36],[w34,w176,w4,w2,w11,w46,w36],[w3,w2,w10,w11,w38,w46,w36],[w30,w3,w2,w10,w11,w46,w36],[w155,w3,w2,w10,w11,w46,w36],[w155,w3,w2,w10,w11,w46],[w3,w4,w2,w11,w720,w46,w36],[w284,w3,w4,w2,w11,w46,w36],[w718,w3,w4,w2,w11,w46,w36],[w1079,w3,w4,w2,w11,w46,w36],[w1079,w3,w4,w2,w11,w46],[w158,w3,w4,w2,w10,w11,w46],[w62,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w507,w46,w36],[w3,w4,w2,w1080,w11,w46,w36],[w3,w4,w2,w229,w11,w46,w36],[w3,w4,w2,w153,w11,w46,w36],[w3,w4,w2,w153,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_40 : LevelN true s12_T 6 s12_d_6_40 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 235 [9574444471259746546,9574461438144934451,2627936103757210405,5616879009875395807,16087591563279958680,14433467608387783556,18218861390989198559,9608504627408803045,13056884768967771150,670456576703028155,10727364945080126545,4129220593638396994,17346982921407909360,121849026884710864,1528350097988587607,813266934329897301,13084328195805373963,17420973648682438130,18139292674684233805,5619282576816699725,7393391193693151113,5617019312477532895,475986779711376569,9574384282910656772,17475337696052114098,1061566363664070733,10727323674128136971,9574495510331355388,9347427568597611571,3345967249157]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_41 : List (List Nat) := [[w21,w3,w2,w11,w38,w46,w36],[w21,w30,w3,w2,w11,w46,w36],[w21,w155,w3,w2,w11,w46,w36],[w21,w155,w3,w2,w11,w46],[w21,w34,w3,w4,w11,w46,w36],[w4,w654,w2,w11,w46,w36],[w241,w3,w4,w2,w11,w46,w36],[w656,w3,w4,w2,w11,w46,w36],[w656,w3,w4,w2,w11,w46],[w3,w784,w2,w11,w38,w46,w36],[w44,w4,w2,w11,w38,w46,w36],[w44,w4,w2,w11,w46,w36],[w124,w3,w2,w11,w38,w46,w36],[w3,w27,w2,w11,w38,w46,w36],[w30,w3,w2,w11,w38,w46,w36],[w3,w154,w2,w11,w38,w46,w36],[w155,w3,w2,w11,w38,w46,w36],[w155,w3,w2,w11,w38,w46],[w3,w4,w2,w38,w80,w46,w36],[w34,w3,w4,w2,w38,w46,w36],[w3,w4,w41,w11,w38,w46,w36],[w42,w3,w4,w2,w11,w46,w36],[w42,w3,w4,w11,w38,w46,w36],[w42,w3,w4,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_41 : LevelN true s12_T 6 s12_d_6_41 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 333 [16102054858574959839,742530528457682580,18407020003673591289,16121488284550728013,13527574465987981732,4150212517426421589,16108296481621654995,11108777132259406210,13525219748674997003,16090035792390244795,77833187752621188,813823657258562736,4830986614957442271,12732525246606850100,13525898336709352240,16084224399489256955,8812969772895896996,12271739046173648095,5201089830231800661,16125787132645018379,16092914940721888676,1967501424448110500,13033229559832687839,8885028896573705716,52283700849991543,5618471109924091657,1029559933423902619,14649632021561558303,18239372793290274015,10431708907334613837,5617313505986343140,15052222160062177052,5994295777043700312,6150876904751585493,16094659749527078111,17595358434437232836,12415850555315922989,15874622184044086495,2203631879994007303,958703516726445279,5871090784579736799,5617067216430489484,817074438097133389,16104113554016469727,12761819003896775554,5618464145785806753,18074316918900085130,6761274530391375181,2016853908815929228,6115761354347439327,16108364651375938993,16076923642282112644,14186088472390213556,16492079464333594103,16095387844327919091,230536932]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_42 : List (List Nat) := [[w633,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w25,w38,w46,w36],[w28,w3,w4,w2,w38,w46,w36],[w3,w4,w2,w79,w38,w46,w36],[w3,w4,w2,w79,w38,w46],[w158,w3,w4,w2,w38,w46,w36],[w158,w3,w4,w2,w38,w46],[w3,w4,w2,w11,w35,w38,w36],[w3,w4,w2,w11,w35,w46,w36],[w3,w4,w2,w11,w35,w36],[w39,w3,w4,w2,w11,w38,w36],[w92,w3,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w83,w38,w46],[w3,w4,w2,w11,w83,w46,w36],[w3,w4,w2,w11,w83,w46],[w84,w3,w4,w2,w11,w38,w46],[w373,w3,w4,w2,w11,w46,w36],[w373,w3,w4,w2,w11,w46],[w143,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w304,w46,w36],[w3,w4,w2,w11,w374,w46,w36],[w3,w4,w2,w11,w374,w46],[w105,w124,w3,w2,w11,w46,w36],[w105,w30,w3,w2,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_42 : LevelN true s12_T 6 s12_d_6_42 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 323 [1974798609481953363,18066951726552708671,12402438118012062797,16112839300467258927,5618157931984077540,1028859544383840012,13033151252742676140,12262543055396752891,10254116145698821343,17981551665811088496,8320134529945648205,8789908489489574711,5618655723272503239,8567218101226010603,16094076022086235252,13222380797321671636,14683851204389785072,6354002671591989491,17344418462094539836,15586386035452190285,14186246802069492959,1294007249014749055,15339063853076598258,13712881082152473723,5616052780070585286,17346264064167567197,4342019543384479821,18340029031539018556,5619301422182107725,840818738612779021,15339177814841820427,5616183026227432950,14198568641502426830,16076540417114735099,5827857304569339364,795761979864487339,13755364537858243515,9821773800105594354,1102805469332037563,5616184582269007633,9821771049374264200,12808443707979911859,13266342487060624050,7660045769985296129,3112536341957546139]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_43 : List (List Nat) := [[w105,w155,w3,w2,w11,w46,w36],[w105,w155,w3,w2,w11,w46],[w3,w4,w2,w510,w11,w46,w36],[w234,w3,w4,w2,w11,w46,w36],[w3,w4,w414,w2,w11,w46,w36],[w1081,w3,w4,w2,w11,w46,w36],[w3,w4,w666,w2,w11,w46,w36],[w3,w4,w666,w2,w11,w46],[w124,w3,w4,w2,w80,w46,w36],[w34,w124,w3,w4,w2,w46,w36],[w124,w3,w4,w2,w25,w46,w36],[w28,w124,w3,w4,w2,w46,w36],[w124,w3,w4,w2,w79,w46,w36],[w158,w124,w3,w4,w2,w46,w36],[w158,w124,w3,w4,w2,w46],[w3,w4,w2,w11,w375,w46,w36],[w1082,w3,w4,w2,w11,w46,w36],[w3,w27,w4,w2,w25,w11,w36],[w3,w27,w4,w2,w79,w11,w46],[w101,w30,w4,w2,w11,w46,w36],[w3,w4,w2,w264,w11,w46,w36],[w3,w4,w2,w11,w217,w46,w36],[w3,w236,w4,w2,w11,w46,w36],[w30,w3,w56,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_43 : LevelN true s12_T 6 s12_d_6_43 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 199 [5619281987207492831,5601145693675408671,5616189408537673898,12734211295112650543,11172106086317880025,10579159572953167097,6004225514222436127,12731733611119753369,17835063285239380224,17644829179203510093,17361392273244610311,3389244909109985099,17363910569305740361,17346809427244480887,305185369251352397,14191564325026115767,15759466466136839391,17644825422147030526,2358677700718419721,830964691418168415,10948734896320607455,5393042197051662091,8210132767538995056,3750301456209567216,3362495]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_44 : List (List Nat) := [[w633,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w79,w11,w46],[w158,w30,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w376,w46,w36],[w1083,w3,w4,w2,w11,w46,w36],[w3,w154,w4,w2,w79,w11,w46],[w101,w155,w4,w2,w11,w46,w36],[w3,w4,w2,w511,w11,w46,w36],[w3,w4,w2,w11,w377,w46,w36],[w3,w670,w4,w2,w11,w46,w36],[w633,w155,w3,w4,w2,w11,w46],[w155,w3,w4,w2,w79,w11,w46],[w158,w155,w3,w4,w2,w11,w46],[w155,w3,w4,w2,w511,w11,w46],[w3,w4,w2,w511,w11,w46],[w155,w3,w4,w2,w11,w377,w46],[w3,w4,w2,w11,w377,w46],[w155,w3,w670,w4,w2,w11,w46],[w155,w3,w4,w2,w11,w80,w46],[w34,w155,w3,w4,w2,w11,w46],[w338,w155,w3,w4,w2,w11,w46],[w155,w3,w4,w2,w25,w11,w46],[w28,w155,w3,w4,w2,w11,w46],[w118,w4,w2,w11,w80,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_44 : LevelN true s12_T 6 s12_d_6_44 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 253 [17319384435045964641,8211710623421099853,5615995192601722631,423214454910189547,331871436904086641,17308393138514626820,886632022002372701,17644834613295297035,13227317539005119420,340992665864588784,17346463011333688819,12709646011684175965,14186263304323593051,17850964098393815890,6769619784723021917,800246257040442704,12268723842693466907,7135701828849744469,13189802903563425078,9526297772329662416,4915503474962184219,16091842437751001203,13063902346740705029,6127716698403397115,3048358419376905147,584266555623589087,16121571675947873723,13055166620790118596,17805838314709577851,476896087224413]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_45 : List (List Nat) := [[w118,w4,w2,w11,w46,w36],[w119,w3,w4,w2,w11,w46,w36],[w34,w3,w4,w11,w80,w46,w36],[w3,w4,w2,w25,w80,w46,w36],[w28,w3,w4,w2,w80,w46,w36],[w3,w4,w2,w79,w80,w46,w36],[w3,w4,w2,w79,w80,w46],[w158,w3,w4,w2,w80,w46,w36],[w158,w3,w4,w2,w80,w46],[w3,w4,w2,w11,w55,w80,w36],[w3,w4,w2,w11,w55,w46,w36],[w3,w4,w2,w11,w55,w36],[w320,w3,w4,w2,w11,w80,w36],[w396,w3,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w81,w80,w46],[w3,w4,w2,w11,w81,w46,w36],[w3,w4,w2,w11,w81,w46],[w512,w3,w4,w2,w11,w80,w46],[w513,w3,w4,w2,w11,w46,w36],[w513,w3,w4,w2,w11,w46],[w3,w4,w115,w2,w11,w46,w36],[w397,w3,w4,w2,w11,w46,w36],[w3,w4,w2,w98,w11,w46,w36],[w1084,w3,w4,w2,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_45 : LevelN true s12_T 6 s12_d_6_45 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 259 [16071952228285220319,6773138823688616324,16073731837843005185,7386006685792662037,8436894948790572511,4922820370259598839,836428276000164089,16445792743978098544,4918315602879142752,13406731555523298015,8168960211753589669,9430263035754242184,8613019323493080573,4284958695181796488,13727780111413131639,9430285948717915637,13440112772470665407,16550890117302785779,1575990880264080880,5619582899931968953,1953313596778864479,10583289471939501943,2404343533562879777,3311752918903152395,13011707773817380649,13316892358753144304,15874614400862171877,576602061915223263,9349857594030732728,17343949163975275952,10583278095940964701,800263410468106422,1959940353744130483,13092440070843119374,2239941628711826353,793299771158083781,12732996366152711067,953]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_46 : List (List Nat) := [[w34,w3,w4,w2,w11,w46,w953],[w34,w3,w4,w2,w82,w11,w46],[w3,w4,w2,w82,w11,w46,w36],[w3,w4,w2,w82,w11,w46],[w34,w3,w4,w2,w25,w46,w36],[w28,w34,w3,w4,w2,w46,w36],[w34,w3,w4,w2,w79,w46,w36],[w158,w34,w3,w4,w2,w11,w46],[w158,w34,w3,w4,w2,w46,w36],[w158,w34,w3,w4,w2,w46],[w534,w338,w4,w2,w11,w46,w36],[w3,w4,w306,w2,w11,w46,w36],[w3,w4,w2,w11,w514,w46,w36],[w3,w4,w453,w2,w11,w46,w36],[w158,w338,w3,w4,w2,w11,w46],[w534,w633,w4,w2,w11,w46,w36],[w3,w4,w390,w2,w11,w46,w36],[w3,w4,w2,w11,w515,w46,w36],[w3,w4,w681,w2,w11,w46,w36],[w158,w633,w3,w4,w2,w11,w46],[w3,w4,w390,w2,w11,w46],[w3,w4,w2,w11,w515,w46],[w28,w633,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w391,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_46 : LevelN true s12_T 6 s12_d_6_46 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 241 [9922726970024769970,17345699661151919931,2728964817879256077,4295197349934499313,16135357280517063903,794960658161174516,3311469195667550219,13380972604737389785,13989833304559186041,5617156277549555186,17304482588726954013,7521587080568719693,7153494472329837007,5078479685423698655,13511465120511156064,17322563332182401094,17735378904899132235,5068437604912557069,8818714308815019907,11699772076383502406,9663513541988075707,6567901329956818416,6492799053279333227,12124957336842548587,1953246482038983468,1982789425227843656,17327066776770386822,4348995261021518861,341163]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_47 : List (List Nat) := [[w3,w4,w2,w11,w403,w46,w36],[w28,w3,w4,w2,w25,w11,w36],[w26,w3,w4,w2,w25,w11,w46],[w158,w3,w4,w2,w25,w11,w46],[w28,w99,w4,w2,w11,w46,w36],[w3,w4,w189,w2,w11,w46,w36],[w3,w4,w2,w230,w11,w46,w36],[w28,w3,w4,w2,w57,w11,w46],[w3,w4,w2,w11,w90,w46,w36],[w3,w4,w2,w11,w519,w46,w36],[w158,w3,w4,w2,w79,w11,w46],[w3,w4,w2,w11,w90,w46],[w3,w4,w2,w11,w519,w46],[w158,w99,w4,w2,w11,w46,w36],[w3,w4,w678,w2,w11,w46,w36],[w3,w4,w2,w683,w11,w46,w36],[w158,w99,w4,w2,w11,w46],[w3,w4,w678,w2,w11,w46],[w158,w3,w4,w2,w683,w11,w46],[w3,w4,w2,w683,w11,w46],[w176,w4,w78,w2,w11,w46],[w176,w3,w4,w2,w11,w684,w46],[w176,w3,w1085,w4,w2,w11,w46],[w685,w620,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_47 : LevelN true s12_T 6 s12_d_6_47 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 295 [1971400562816623327,12702878502987651931,836343217711497401,4543619814254134276,16936643971433992382,805623023515659035,13457000878872780580,14140267115218886128,15158536570826347331,13380678714885086043,17344782050947347008,6770510364126782816,4948101598774919297,12805335392718270901,123200141851297462,1020541067891947528,795993867799281215,8753152834787810107,3004506929390101983,802259062792614082,1970423197519417525,17592713330102060088,1948716442072904285,1992479125230140171,3487484051771864846,3508798938056605922,16326324139678441739,17343937394738683376,10378862022699193181,1395548626125798450,120062419615984]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_48 : List (List Nat) := [[w685,w176,w3,w2,w11,w38,w46],[w1086,w3,w4,w2,w11,w46],[w1087,w3,w4,w2,w11,w46],[w3,w4,w687,w2,w11,w80,w46],[w34,w3,w4,w687,w2,w11,w46],[w101,w176,w53,w4,w2,w11,w46],[w176,w53,w4,w2,w11,w46],[w176,w3,w4,w2,w388,w11,w46],[w379,w176,w3,w4,w2,w11,w46],[w866,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w457,w46],[w1027,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w254,w2,w11,w46],[w101,w176,w3,w4,w76,w2,w11],[w534,w101,w3,w4,w2,w11,w46],[w101,w620,w3,w4,w2,w11,w46],[w692,w101,w3,w4,w2,w11,w46],[w101,w176,w3,w2,w11,w38,w46],[w105,w101,w176,w3,w2,w11,w46],[w1088,w3,w4,w2,w11,w46],[w3,w4,w2,w1089,w11,w38,w46],[w1090,w3,w4,w2,w11,w46],[w534,w176,w401,w4,w2,w11,w46],[w176,w401,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_48 : LevelN true s12_T 6 s12_d_6_48 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 260 [16292628319965502965,123569865552343216,2457736302832018230,9345453240936505867,17662029587344994530,16079035802078819165,12806094795539752245,2355581746226257696,1504058436854555147,9465986639289126445,2025244115871544799,16119330820516157494,3302086279327177781,17564093644702867355,2565710796904461149,17457604864570753052,3913876591325901661,440083024882006776,17357820730374305052,2040551757512295687,3881890472358016015,3594525568829513208,802215992778896863,16323332407494292258,16076554560901290834,3842427147920941893,1949540222719078840,6967269155806513947,12746922036588900875,2912]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_49 : List (List Nat) := [[w176,w3,w4,w518,w2,w11,w46],[w1091,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w1047,w46],[w1044,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w694,w11,w46],[w692,w534,w3,w4,w2,w11,w46],[w692,w620,w3,w4,w2,w11,w46],[w620,w176,w4,w2,w11,w402,w46],[w176,w4,w2,w11,w402,w46],[w176,w3,w4,w166,w2,w11,w46],[w176,w3,w4,w2,w619,w11,w46],[w620,w176,w3,w152,w4,w2,w11],[w3,w4,w2,w10,w11,w1092,w46],[w1093,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w11,w1092,w46],[w1094,w3,w4,w2,w11,w46],[w692,w176,w99,w4,w2,w11,w46],[w176,w99,w4,w2,w11,w46],[w176,w3,w4,w1073,w2,w11,w46],[w176,w3,w4,w2,w596,w11,w46],[w692,w176,w3,w4,w2,w11,w140],[w3,w4,w1095,w2,w11,w46],[w3,w1095,w2,w11,w46],[w3,w4,w2,w1096,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_49 : LevelN true s12_T 6 s12_d_6_49 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 264 [16085512231399166687,17703793516933788741,9923032819114660957,2054870646598336610,16102087750755321371,5034755063880398661,9581283896205353,801839410817534731,3829120863886185695,17877994959709869279,6980300188112622685,13268179693033562489,12837319423389284433,13223170304709370035,11178622233220220545,12829472082217529867,17454581610837647545,12736991676110896941,4259062950647106336,814624534234527750,2163317427189719218,2612654240697778658,406939415900876320,16297966172178080286,2163193680088473776,35615043780642]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_50 : List (List Nat) := [[w176,w3,w2,w10,w11,w38,w46],[w30,w176,w3,w2,w10,w11,w46],[w176,w3,w4,w2,w11,w720,w46],[w284,w176,w3,w4,w2,w11,w46],[w718,w176,w3,w4,w2,w11,w46],[w223,w176,w3,w4,w2,w11,w46],[w223,w3,w4,w2,w11,w46],[w176,w62,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w507,w46],[w176,w3,w4,w2,w1080,w11,w46],[w176,w3,w4,w2,w229,w11,w46],[w21,w176,w3,w2,w11,w38,w46],[w21,w30,w176,w3,w2,w11,w46],[w21,w34,w176,w3,w4,w11,w46],[w644,w176,w3,w4,w2,w11,w46],[w644,w3,w4,w2,w11,w46],[w241,w176,w3,w4,w2,w11,w46],[w176,w3,w784,w2,w11,w38,w46],[w645,w176,w3,w4,w2,w11,w46],[w645,w3,w4,w2,w11,w38,w46],[w645,w3,w4,w2,w11,w46],[w699,w3,w4,w2,w11,w38,w46],[w124,w176,w3,w2,w11,w38,w46],[w176,w3,w27,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_50 : LevelN true s12_T 6 s12_d_6_50 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 185 [5034763140745524817,17302914730856031532,795818541602301021,3099987216968146417,3612937026526151903,5616748156265451960,13493659855347978024,11105422703523148828,6187776849706968745,10099087166818861507,6187676716799232288,16083864939627753648,4998418507426129237,6769848526937907084,13516813161405041541,5404918244202525219,14579805049208495947,3510650326618255809,6770517029892543967,6187699827264961733,14583191547764221,458786839031651203,6769969085834125244,17448405902484168470,308036924489007965]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_51 : List (List Nat) := [[w30,w176,w3,w2,w11,w38,w46],[w176,w3,w4,w2,w38,w80,w46],[w34,w176,w3,w4,w2,w38,w46],[w176,w3,w4,w41,w11,w38,w46],[w42,w176,w3,w4,w2,w11,w46],[w42,w176,w3,w4,w11,w38,w46],[w42,w176,w3,w4,w11,w46],[w176,w3,w4,w2,w25,w38,w46],[w28,w176,w3,w4,w2,w38,w46],[w176,w3,w4,w2,w11,w35,w38],[w176,w3,w4,w2,w11,w35,w46],[w176,w3,w4,w2,w11,w35],[w39,w176,w3,w4,w2,w11,w38],[w92,w176,w3,w4,w2,w11,w46],[w646,w176,w3,w4,w2,w11,w46],[w646,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w304,w46],[w105,w124,w176,w3,w2,w11,w46],[w105,w30,w176,w3,w2,w11,w46],[w1097,w176,w3,w4,w2,w11,w46],[w1097,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w510,w11,w46],[w234,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w414,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_51 : LevelN true s12_T 6 s12_d_6_51 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 212 [1541883785777635125,17399197523244967279,17660977948885639160,6771374683034342749,13140925514412056470,5863997992871945695,7340628102627612127,17419753892612562429,7515936862941153117,16073025632486117772,7340645694871287428,2160236290114018805,4910997222933340816,2185219845423898105,5815207968844113375,16102706164010442507,5815203438045415300,13885853151916735499,7376322613388533235,18043073026815714783,17536440532974560861,7448376799466479371,13508368904380276523,3100007620849185315,3508808591085985550,6771954471785147147,17335302690232766645,6048882789620352861,16481259439420192821,12731713197503805840,12731688862854012816,193420788]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_52 : List (List Nat) := [[w124,w176,w3,w4,w2,w80,w46],[w34,w124,w176,w3,w4,w2,w46],[w124,w176,w3,w4,w2,w25,w46],[w28,w124,w176,w3,w4,w2,w46],[w176,w3,w4,w2,w11,w375,w46],[w1082,w176,w3,w4,w2,w11,w46],[w176,w3,w27,w4,w2,w25,w11],[w30,w176,w53,w4,w2,w11,w46],[w176,w3,w4,w2,w264,w11,w46],[w176,w3,w4,w2,w11,w217,w46],[w176,w3,w236,w4,w2,w11,w46],[w647,w176,w3,w4,w2,w11,w46],[w647,w3,w4,w2,w11,w80,w46],[w647,w3,w4,w2,w11,w46],[w1098,w3,w4,w2,w11,w80,w46],[w119,w176,w3,w4,w2,w11,w46],[w34,w176,w3,w4,w11,w80,w46],[w176,w3,w4,w2,w25,w80,w46],[w28,w176,w3,w4,w2,w80,w46],[w176,w3,w4,w2,w11,w55,w80],[w176,w3,w4,w2,w11,w55,w46],[w176,w3,w4,w2,w11,w55],[w320,w176,w3,w4,w2,w11,w80],[w396,w176,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_52 : LevelN true s12_T 6 s12_d_6_52 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 124 [5925613700834293215,6769966742987998146,7161217849037104454,6769389634560602652,13580005620821474231,6769059807887578421,2474083378712755159,2478143129482293593,16071969430791369142,13440113101935524725,13218541779491708405,17344969310387353008,6770992574754453341,17703844412430375847,410320722272670813]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_53 : List (List Nat) := [[w34,w1099,w3,w4,w2,w11,w46],[w34,w703,w3,w4,w2,w11,w46],[w703,w176,w3,w4,w2,w11,w46],[w703,w3,w4,w2,w11,w46],[w34,w176,w102,w4,w2,w11,w46],[w176,w102,w4,w2,w11,w46],[w176,w3,w4,w115,w2,w11,w46],[w397,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w98,w11,w46],[w34,w176,w3,w4,w2,w25,w46],[w28,w34,w176,w3,w4,w2,w46],[w338,w176,w401,w4,w2,w11,w46],[w176,w3,w4,w306,w2,w11,w46],[w176,w3,w4,w2,w11,w514,w46],[w176,w3,w4,w453,w2,w11,w46],[w176,w4,w2,w25,w11,w402,w46],[w176,w3,w4,w2,w11,w391,w46],[w176,w3,w4,w2,w11,w403,w46],[w28,w176,w3,w4,w2,w25,w11],[w28,w176,w99,w4,w2,w11,w46],[w176,w3,w4,w189,w2,w11,w46],[w176,w3,w4,w2,w230,w11,w46],[w34,w3,w4,w11,w177,w46],[w34,w3,w4,w177,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_53 : LevelN true s12_T 6 s12_d_6_53 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 168 [6770231328375419451,1953299265436465960,6769103774196179592,3311612332899303655,17745506667673446081,17547677188635981149,795098993474488413,50578309144066827,4061666462166015755,1333266032560636486,6769018552610619749,5925710924657728600,411546539538101186,10529428689717830155,4495410526513508866,16230524235054351329,6770799775893360257,16102767662066296440,31109]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_54 : List (List Nat) := [[w3,w4,w2,w25,w11,w177,w46],[w3,w4,w2,w25,w177,w46],[w3,w4,w2,w177,w46,w394],[w500,w3,w4,w2,w11,w177,w46],[w500,w3,w4,w2,w177,w46],[w28,w3,w4,w2,w177,w46],[w3,w4,w2,w11,w182,w177,w46],[w3,w4,w2,w11,w182,w46],[w704,w3,w4,w2,w11,w177,w46],[w183,w3,w4,w2,w11,w46],[w3,w4,w2,w182,w177,w46],[w3,w4,w2,w177,w46,w706],[w704,w3,w4,w2,w177,w46],[w183,w3,w4,w2,w177,w46],[w3,w1100,w4,w2,w11,w46],[w708,w3,w4,w2,w46,w394],[w28,w708,w3,w4,w2,w46],[w708,w3,w4,w2,w46,w1101],[w708,w3,w1100,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_54 : LevelN true s12_T 6 s12_d_6_54 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 520 [13094978666457947084,12946506016529734501,18212563175422525450,14035798386251901021,9761894385996031842,9646564741760858231,6771033908918564732,15048339367220917208,13800682425138672480,674968659424393400,10064009207596545963,4284657578951434188,10799516691377395167,8600008277662840692,13347450431932416904,8576947684290297523,4085797696573404276,12732210211628479607,12695701134122528949,4229725027030121146,6772435134413626864,12914269673355274009,825416073156098746,8289732146602308535,16683709827695982421,11435686099768556208,13453855818608719767,12338371928323220917,17358481241963424435,16072916850020681821,3183080422076446869,8680568931372680822,10799486246367705208,16084057470423211640,3714216216541837717,15526924519641364152,17503434362810587312,12204182658231539805,10896010128962567030,6770800863997105631,4292980138775705433,16711582335374702571,14510027606451641841,12806044171187042571,40690740025660289,10633891976397262345,10799415947039910056,10378732823463225757,14309783822223306864,11024970262751295794,16815870617080889488,152455125112470]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_55 : List (List Nat) := [[w1102,w3,w4,w2,w11,w46],[w709,w711,w3,w4,w2,w11,w46],[w711,w3,w4,w2,w11,w710,w46],[w3,w4,w2,w11,w710,w46],[w183,w711,w3,w4,w2,w11,w46],[w711,w3,w712,w4,w2,w11,w46],[w711,w3,w4,w2,w25,w11,w46],[w711,w3,w4,w2,w11,w46,w394],[w500,w711,w3,w4,w2,w11,w46],[w28,w711,w3,w4,w2,w11,w46],[w34,w3,w4,w190,w11,w46],[w34,w3,w15,w4,w11,w46,w233],[w34,w3,w15,w4,w98,w11,w46],[w34,w3,w15,w4,w25,w46],[w28,w34,w3,w15,w4,w46],[w3,w4,w2,w25,w11,w193,w46],[w3,w4,w2,w11,w193,w46],[w500,w3,w15,w4,w2,w25,w46],[w3,w15,w4,w2,w25,w46,w394],[w715,w3,w4,w2,w11,w46],[w194,w3,w15,w4,w11,w46],[w500,w3,w714,w4,w2,w11,w46],[w3,w714,w4,w2,w11,w46],[w500,w3,w15,w180,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_55 : LevelN true s12_T 6 s12_d_6_55 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 324 [9345453240936505867,8380837816321650756,3172778644375952889,4119716186784187081,3966085739246289972,3649568683541332736,525335624857920991,17542368660196468191,3865741702165695069,7396563167929261552,7351989665143104991,16241787279464589329,8817477036769291905,17769618606133773791,6614829192919873629,14757320142918241371,13521459525053995867,17575627461976634805,6769952257806551645,11952496299044039050,12732210211628034877,3472533400151503029,578917464952333744,11952340818196671280,819082508549905919,6769150336983326192,16085553791098634490,5202857184791147701,10575296571076983172,13164805848854761004,1953316256128456086,4277843817514000249,12685336098201001785,975888093926984456,37050107415098251,4913545244678785800,13105205938972576419,1971999990279954183,951775]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_56 : List (List Nat) := [[w3,w15,w180,w2,w11,w46],[w500,w28,w3,w15,w4,w2,w46],[w99,w15,w4,w2,w11,w46],[w3,w197,w4,w2,w11,w46],[w3,w15,w189,w2,w11,w46],[w3,w15,w4,w230,w11,w46],[w44,w3,w2,w10,w11,w38,w46],[w42,w3,w10,w11,w38,w46],[w718,w3,w2,w11,w38,w46],[w3,w2,w10,w25,w38,w46],[w3,w2,w10,w11,w38,w46,w394],[w28,w3,w2,w10,w11,w38,w46],[w28,w3,w2,w10,w38,w46],[w3,w2,w10,w11,w35,w38,w46],[w3,w2,w10,w11,w35,w46],[w39,w3,w2,w10,w11,w38,w46],[w92,w3,w2,w10,w11,w46],[w30,w3,w53,w2,w10,w11,w46],[w30,w3,w264,w10,w11,w46],[w30,w3,w2,w10,w11,w217,w46],[w3,w2,w10,w11,w217,w46],[w30,w3,w236,w2,w10,w11,w46],[w30,w3,w2,w11,w720,w46],[w30,w3,w2,w10,w25,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_56 : LevelN true s12_T 6 s12_d_6_56 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 375 [6172899134690503634,13312506219984713904,1953254222972104712,16108071784940555468,16108071779664000181,16117079016197716405,13670078108112231349,10896844091408715411,13360594539213577721,5997555602288221843,232292256113080373,4439245185675595827,8743153040461968345,1968818366885172703,10645565999022707995,6771046286542715755,5886685450239317849,16227931652641360025,18019272996200505681,5892361225494330205,1526174938728583189,6769449531647319969,12083404160003451452,5502832174317676730,1010267969965907795,10114512767373041146,18060333681257345450,918652821805058904,14258304464783269835,14258179245251255803,5034980737803493210,17523814596257430203,13416520530763140189,9608524072513747127,11292067257607804174,1261255582866521269,16073684710640633311,14155340382267231429,16130871273543207319,4977982513508204229,6770352549537059924,4984743655825674509,15411278745989045061,7883134227]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_57 : List (List Nat) := [[w30,w3,w2,w10,w11,w46,w394],[w500,w30,w3,w2,w10,w11,w46],[w28,w30,w3,w2,w10,w11,w46],[w648,w3,w4,w2,w11,w720,w46],[w648,w3,w4,w2,w11,w46],[w119,w3,w2,w11,w720,w46],[w42,w3,w4,w11,w720,w46],[w42,w3,w4,w11,w46],[w3,w4,w2,w25,w720,w46],[w28,w3,w4,w2,w720,w46],[w3,w4,w2,w11,w649,w720,w46],[w3,w4,w2,w11,w649,w46],[w722,w3,w4,w2,w11,w720,w46],[w1103,w3,w4,w2,w11,w46],[w3,w698,w4,w2,w11,w46],[w3,w4,w2,w283,w11,w46],[w28,w284,w3,w4,w2,w46],[w1104,w3,w4,w2,w11,w46],[w718,w3,w689,w4,w2,w11,w46],[w3,w689,w4,w2,w11,w46],[w718,w3,w306,w2,w11,w46],[w718,w3,w4,w264,w11,w46],[w3,w4,w2,w11,w1105,w46],[w718,w3,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_57 : LevelN true s12_T 6 s12_d_6_57 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 404 [3839513672796386348,17648222744954066399,6770406343844031581,12733172261236105053,6769104925179883952,8192528586018604228,18430383258463718903,6435838592032935261,15411132799240230367,5867449197953855770,15411137424020607313,17417075465101515612,8799504625848540509,6770847084893232039,6771839303067957773,5740432964462476173,12038478146463824550,14640461289719946743,13645332175439489015,17343896386111096602,6040556292376872029,1157440615537446483,6545383355529094519,3341095927589688799,285222871294535135,13064950994936525237,6128260402342003121,1202655761765436171,16204232789399127115,6771133310907080176,841713468857245582,5766073398404728287,2162009368620964741,16023241113473902047,10396855164931006208,1953299265307680953,12804935859548783688,16564220041729758273,6772674598838935135,800263093037108131,12809889977902106480,1896385639607066107,5814394878391351889,3844397810659184922,11912504917651207477,145817623]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_58 : List (List Nat) := [[w28,w718,w3,w4,w2,w11,w46],[w3,w4,w2,w10,w11,w402,w46],[w3,w2,w10,w11,w391,w46],[w3,w4,w10,w11,w403,w46],[w3,w4,w2,w11,w1106,w46],[w3,w4,w2,w10,w25,w46,w394],[w737,w3,w4,w2,w10,w11,w46],[w218,w3,w2,w10,w11,w46,w394],[w218,w3,w2,w10,w11,w46],[w727,w3,w4,w2,w11,w46,w394],[w727,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w10,w46,w394],[w3,w557,w4,w2,w10,w11,w46],[w3,w180,w2,w10,w11,w46],[w3,w4,w2,w730,w11,w46],[w500,w28,w3,w4,w2,w10,w46],[w28,w99,w4,w2,w10,w11,w46],[w3,w99,w4,w2,w10,w11,w46],[w99,w4,w2,w10,w11,w46],[w28,w68,w4,w2,w10,w11,w46],[w92,w28,w3,w2,w10,w11,w46],[w28,w3,w4,w2,w719,w11,w46],[w3,w4,w2,w719,w11,w46],[w3,w62,w4,w2,w11,w569,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_58 : LevelN true s12_T 6 s12_d_6_58 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 304 [16071049026188804373,12275259339707687621,3699619717204432984,16115763714915939707,6770794472612209605,5814630561309982781,367983131324964619,1005136006344061185,3752942420526515366,9819122988458827588,16088112796072621436,819476948204778229,6273990253688059359,3888259774781915153,6980339685390611935,9260955041427170579,10018908669023375448,16072028446236058948,367983151933405429,6771713855560355857,6656495475194453823,16094875464261891551,2995420611106273221,14768956139619046236,4293565375185903093,16094840720098124729,17448574121175258325,17870105138503094109,16102838029650428013,6773068455138246117,18209741447449927532,6769287028944125789,13047049001089303708,91221099617594961,9128102704422929]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_59 : List (List Nat) := [[w734,w3,w4,w2,w11,w46],[w213,w3,w62,w4,w2,w11,w46],[w3,w200,w4,w2,w11,w46],[w3,w62,w4,w2,w11,w46,w60],[w223,w3,w62,w4,w2,w11,w46],[w3,w62,w2,w11,w38,w46],[w30,w3,w62,w2,w11,w46],[w3,w62,w4,w2,w25,w11,w46],[w3,w62,w4,w2,w11,w46,w394],[w500,w3,w62,w4,w2,w11,w46],[w28,w3,w62,w4,w2,w11,w46],[w204,w62,w4,w2,w11,w46],[w62,w4,w2,w11,w569,w46],[w734,w62,w4,w2,w11,w46],[w213,w62,w4,w2,w11,w46],[w200,w62,w4,w2,w11,w46],[w62,w4,w2,w11,w46,w60],[w210,w62,w4,w2,w11,w46],[w223,w62,w4,w2,w11,w46],[w62,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_59 : LevelN true s12_T 6 s12_d_6_59 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 503 [12901417861390415627,495189312844968368,8737104195853924211,3100172949688021979,5616748682737267467,1948704799246199641,495145455167998747,14485510994177090231,3110663246292206257,7924538444102099251,3845508617467845536,12713096256214280977,7356085893544216287,495343654684853983,7925719715906874878,15938641493159763729,1288875490116296550,13064377195070217502,1244504216862777309,4806514258034246623,17341184993037217270,7922047514846126445,9326381530956559217,4113720793526437599,1648153734622615263,1648083323859175084,175067994931459646,8959031368698770103,11788981737454857712,12765135503673762022,7924684349900482209,12261967450407054130,2801005503775111723,4123500351974908598,10499609720777007001,7924526020371687135,7162476757896788386,16112796306289072923,11093225672971758886,4156583720551065311,12805479398601782474,11616717494671239777,11725864035879710202,17636635259807479519,7145853008519783277,2029902537589634614,7925439116437020459,12929265218829036435,13527444197216106207,3953926566462105311,13706387831116395192,5107006918378781627,17385829406763891504,3141993132438493517,12877536444530471710,10572875410530659825,3117737763287549663,7922591224163148475,15344526196399287123,16101615453414508255,7924724420393695302,7039608017377278947,17491478334396934554,13964332993655624813,10747523447136742897,16112142710720327161,7926114203074428486,6995803595887533924,7924662101718887921,17462389888308062469,6155850342278444397]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_60 : List (List Nat) := [[w30,w62,w2,w11,w46],[w62,w4,w2,w25,w11,w46],[w62,w4,w2,w11,w46,w394],[w500,w62,w4,w2,w11,w46],[w28,w62,w4,w2,w11,w46],[w652,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w507,w46],[w34,w3,w4,w11,w507,w46],[w42,w3,w4,w11,w507,w46],[w3,w4,w2,w25,w507,w46],[w28,w3,w4,w2,w507,w46],[w3,w4,w2,w11,w1107,w46],[w520,w3,w4,w2,w11,w46],[w3,w4,w2,w1108,w11,w46],[w1109,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w1080,w46],[w3,w4,w2,w25,w11,w1110],[w164,w3,w4,w2,w11,w46],[w3,w4,w2,w229,w437,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_60 : LevelN true s12_T 6 s12_d_6_60 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 475 [6259758763236319197,6259868714394326551,6155852616223256057,7092590937087170271,17741614014392641247,16070090296089617261,6781373064726574918,18399139504154564319,7924693869646186093,11756204800678619794,16117162631772154787,16116464013601893718,13350604175843173222,16072945513299573138,7306773294638251606,16115681427000269673,12062573905880654694,7150212518194684715,16108002203664784155,7924533686443093846,14298351270961274790,12805481237700318009,3954005914031921505,1544164660128017917,16116602652198826217,13266227376808229222,17833523208572154672,16117933225658788173,7922243919795847014,17382256234353581863,8565580540019717181,3678699779474263572,8565640296018638559,17371640363235991976,17645568958484092781,17850714739488937837,7452888592243409981,4676894088579652379,3765978721508593268,17757121358286682739,7491680219119352071,839760736169903943,216656685519876154,8565766699205992051,17417534485791029116,14653074889611179283,13258688919429938359,667741317252717441,11089953542811652281,252678458836192011,11028762434344779824,1010786597254929203,12804941739678893065,16079833578344827553,1982521928584408950,10890274606518913051,1110750770749028164,185949687]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_61 : List (List Nat) := [[w3,w4,w2,w437,w11,w46],[w223,w3,w4,w2,w229,w11,w46],[w3,w2,w229,w11,w38,w46],[w3,w4,w2,w753,w229,w11,w46],[w3,w4,w2,w229,w11,w521,w46],[w3,w4,w2,w11,w521,w46],[w520,w3,w4,w2,w229,w11,w46],[w751,w3,w4,w2,w229,w11,w46],[w3,w4,w2,w229,w25,w11,w46],[w3,w4,w2,w229,w25,w11],[w3,w4,w2,w229,w11,w46,w394],[w500,w3,w4,w2,w229,w11,w46],[w500,w3,w4,w2,w229,w11],[w28,w3,w4,w2,w229,w11,w46],[w3,w2,w232,w11,w38,w46],[w21,w44,w3,w2,w11,w38,w46],[w21,w34,w3,w11,w38,w46],[w21,w34,w3,w38,w46],[w21,w42,w3,w11,w38,w46],[w21,w3,w2,w25,w38,w46],[w28,w21,w3,w2,w38,w46],[w21,w3,w2,w11,w35,w38,w46],[w21,w3,w2,w11,w35,w46],[w39,w21,w3,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_61 : LevelN true s12_T 6 s12_d_6_61 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 386 [16100634018967199419,17596742789422448212,535958599621085293,17390050912125366451,6769058532670234480,7921850541166223653,6372023234275499816,18048296412279448035,16116252185022400621,9718500294305201030,18031716775527738866,16748307258223135277,17358873532679013271,7922683879761639533,16103184626347347721,9718666236168893078,16085598789147483907,7922104895664227974,11791459855921556041,12257421229797800619,17431877079132238755,12266278409964505453,8838508790368901939,8172183906722344439,11109800256242425907,1015446128118128529,16109623847476071957,10871464759316593046,16118503959914477978,13589294810257029638,11109846851924880925,16257597591969730985,12652546089510596089,12024506168679391707,10727534495599795633,7922578172638264766,5862118782439127354,1886479683176918513,12024356390586379769,10927667398672966054,224793326397713914,7524935443061537283,10063992289462027999,12152646526706488218,1544169552732660537,3312545818511978729,10805021085132245930,12024464952266426079,6259986362216846247,8870949881442790067,16072919795430823135,17431520492903071382,16088386167484143725,11003603269106662294]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_62 : List (List Nat) := [[w92,w21,w3,w2,w11,w46],[w30,w126,w3,w2,w11,w46],[w21,w30,w3,w53,w2,w11,w46],[w21,w101,w30,w3,w2,w11,w46],[w21,w234,w30,w3,w2,w11,w46],[w21,w30,w3,w2,w11,w217,w46],[w21,w3,w2,w11,w217,w46],[w92,w21,w30,w3,w2,w11,w46],[w21,w30,w3,w236,w2,w11,w46],[w21,w34,w30,w3,w11,w46],[w21,w30,w3,w2,w25,w11,w46],[w21,w30,w3,w2,w11,w46,w394],[w500,w21,w30,w3,w2,w11,w46],[w28,w21,w30,w3,w2,w11,w46],[w34,w42,w3,w4,w11,w46],[w21,w34,w3,w102,w4,w11,w46],[w21,w3,w102,w4,w11,w46],[w21,w34,w3,w115,w11,w46],[w21,w34,w3,w4,w11,w46,w233],[w21,w34,w3,w4,w98,w11,w46],[w21,w34,w3,w4,w25,w46],[w28,w21,w34,w3,w4,w46],[w3,w4,w2,w11,w759,w46],[w21,w3,w4,w2,w11,w402,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_62 : LevelN true s12_T 6 s12_d_6_62 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 327 [16827868824022146969,11048858138766711472,16112957649655619413,1920468145482708390,7922742856890609137,16079941876901666609,12024349158873972390,3561767960862944767,12280736427140591091,12024359689139656415,7922595765967744507,17407300337856339861,11121321801948937069,11059989860154178574,16083362207417407640,1708799250716816822,7924284615858511787,8565782092462874523,16075799941233434419,18045344131326016182,18137929814587076833,16073676913756851053,1560180172221551286,15379229463445990897,16110297768398997215,12920359900700079286,16110269142753795864,14330235433858846550,16070653203723451860,7922307969291622262,8966088188055198572,13177336901990276891,13695284211454762922,1151072117721951729,17903743001612390254,6187781403123496672,16212413135107687767,2073590678842881759,7931325782084905774,7925709583219613547,11001949601072078716,13177276308141950687,16889889392911085052,12086161420639446450,13447984743408380042,17575715491680054775,8538715414671809133,7922309893798621929,17345538078884882908,12322697041242972525,216656945700980447,1648091313959547811,674614]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_63 : List (List Nat) := [[w21,w3,w2,w11,w391,w46],[w21,w3,w4,w2,w25,w46,w394],[w3,w4,w2,w522,w11,w46],[w21,w737,w3,w4,w2,w11,w46],[w21,w218,w3,w2,w11,w46],[w21,w194,w3,w4,w11,w46],[w760,w3,w4,w2,w11,w46],[w21,w3,w557,w4,w2,w11,w46],[w21,w3,w180,w2,w11,w46],[w500,w28,w21,w3,w4,w2,w46],[w761,w3,w4,w2,w11,w46],[w21,w3,w99,w4,w2,w11,w46],[w21,w99,w4,w2,w11,w46],[w21,w3,w4,w230,w11,w46],[w3,w4,w2,w25,w11,w765,w46],[w3,w4,w2,w25,w765,w46],[w500,w3,w4,w2,w11,w765,w46],[w28,w3,w4,w2,w765,w46],[w3,w4,w2,w11,w1111,w765,w46],[w3,w4,w2,w11,w1111,w46],[w1112,w3,w4,w2,w11,w765,w46],[w1113,w3,w4,w2,w11,w46],[w767,w3,w4,w2,w11,w46],[w28,w3,w4,w769,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_63 : LevelN true s12_T 6 s12_d_6_63 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 466 [385799280812715514,8911364582733701024,17990529795895456234,15483169458704496237,12889105793302752754,3763064110872311746,3459669907289639316,10479299242197085690,1648052007663572703,9602931514989243898,17985058809943660933,7922312292358241645,4735412832305602481,9807526188440972788,1648048745170729386,9346521328664120237,10024635338267493168,7923756847916566239,3895035596936000193,2497956750302830498,17602893777276333562,17359720941813905773,17324624239908588909,7924377291782589805,3715664003803307778,3675856728632079765,12446045488106032016,3469705971445980970,7922777647438485215,7412851791711706029,1053234144587151771,17967513075218610524,4255503417807465837,13334625891916837097,1016531146984069969,6132511182964561631,14330342588461066523,13426824911435380869,4933564879617394823,8453510880130426591,4285521784469733608,5153723760791615979,1034433025072126839,9259409665724480379,5141804010229854695,12733775006349881527,3580840228887156528,17346028942740795623,12948894456324251245,38310401814114480,6032544071573876744,14628729565192547829,4225424]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_64 : List (List Nat) := [[w1114,w3,w4,w2,w11,w46],[w3,w4,w772,w2,w11,w771,w46],[w3,w4,w2,w11,w771,w46],[w1115,w3,w4,w772,w2,w11,w46],[w3,w4,w772,w2,w25,w11,w46],[w3,w4,w772,w2,w11,w46,w394],[w500,w3,w4,w772,w2,w11,w46],[w28,w3,w4,w772,w2,w11,w46],[w3,w4,w2,w25,w11,w1116,w46],[w3,w4,w2,w11,w1116,w46],[w19,w3,w4,w25,w11,w403,w46],[w19,w3,w4,w11,w403,w46],[w500,w19,w3,w4,w2,w25,w46],[w28,w19,w3,w4,w2,w25,w11],[w19,w3,w4,w2,w25,w11,w394],[w19,w3,w4,w2,w25,w46,w394],[w3,w4,w774,w2,w11,w46,w394],[w3,w4,w774,w2,w11,w46],[w500,w19,w3,w4,w2,w11,w394],[w28,w19,w3,w4,w2,w46,w394],[w500,w773,w3,w4,w2,w11,w46],[w773,w3,w4,w2,w11,w46],[w500,w19,w3,w180,w2,w11,w46],[w19,w3,w180,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_64 : LevelN true s12_T 6 s12_d_6_64 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 240 [9345453240936505867,12990272034935701572,10575226767425060982,7923930181926343507,12714135010379073438,10053917412647532550,16099496614134802143,6558850772682350054,7740467692576639851,9825588299333587795,12682613419664739847,17523759818227431094,1082891403265109613,7924135693615816514,6010910411454098495,9761609656498043219,3692791105463484424,16099048626700905972,6170788066686078694,9531877957983855467,6876432473613036301,2377458545090063856,16071294282384811453,13644753342647259878,501834692357632229]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_65 : List (List Nat) := [[w500,w28,w19,w3,w4,w2,w11],[w500,w28,w19,w3,w4,w2,w46],[w28,w775,w3,w4,w2,w11,w46],[w775,w3,w4,w2,w11,w46],[w28,w19,w99,w4,w2,w11,w46],[w19,w99,w4,w2,w11,w46],[w28,w19,w3,w189,w2,w11,w46],[w19,w3,w189,w2,w11,w46],[w3,w654,w2,w11,w38,w46],[w3,w4,w655,w2,w11,w46],[w3,w4,w654,w2,w11,w46,w1117],[w644,w3,w4,w654,w2,w11,w46],[w3,w4,w654,w2,w11,w46,w394],[w28,w3,w4,w654,w2,w11,w46],[w3,w4,w414,w2,w11,w46],[w28,w124,w3,w4,w2,w46],[w241,w3,w94,w4,w2,w11,w46],[w3,w94,w4,w2,w11,w46],[w644,w241,w3,w4,w2,w11,w46],[w241,w3,w4,w2,w11,w46,w394],[w28,w241,w3,w4,w2,w11,w46],[w241,w3,w2,w11,w38,w46],[w44,w3,w784,w2,w11,w38,w46],[w244,w3,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_65 : LevelN true s12_T 6 s12_d_6_65 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 325 [16070522283775357455,12731750603976312566,9447174550626284470,16102258425819826244,17824279127670880246,7922880639433145965,4295158179804494767,13356761073989377826,8589447469148224403,7922084037718700517,3732300033271518686,16127229688334188561,17631675064675251108,16072813076252712813,5418041418751098614,13021213701581353139,9417788458936765236,12809556801624742683,16480002666541466804,16072015236344872432,567184495367549191,12991480846164708131,13022452513828213456,4042855349882271028,11761590853771985664,16100914303028203530,2214527872503167317,3766000352036363163,3508500940565098936,10763027724385912799,513217384402667295,6187735322773151492,8105899201557168410,1015851845361862623,17728383778163394527,4465001529507557501,18008998249394826736,680182030173069165,16102024328315892919,9076987997794287111,1793]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_66 : List (List Nat) := [[w244,w3,w2,w11,w46],[w42,w3,w784,w11,w38,w46],[w28,w3,w784,w2,w38,w46],[w3,w784,w2,w11,w35,w38,w46],[w39,w3,w784,w2,w11,w38,w46],[w737,w3,w784,w4,w2,w11,w46],[w1118,w3,w4,w2,w11,w46],[w3,w99,w784,w4,w2,w11,w46],[w99,w784,w4,w2,w11,w46],[w3,w4,w1119,w2,w11,w46],[w34,w3,w4,w2,w38,w416,w46],[w3,w4,w41,w11,w416,w46],[w42,w3,w4,w2,w11,w416,w46],[w42,w3,w4,w11,w416,w46],[w106,w3,w4,w2,w11,w38,w46],[w106,w3,w4,w11,w38,w46],[w3,w4,w2,w25,w38,w416,w46],[w3,w4,w2,w11,w35,w416,w46],[w39,w3,w4,w2,w11,w416,w46],[w3,w4,w2,w11,w38,w383,w46],[w443,w3,w4,w2,w11,w38,w46],[w384,w44,w3,w2,w11,w38,w46],[w3,w4,w2,w657,w11,w38,w46],[w3,w4,w2,w11,w38,w46,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_66 : LevelN true s12_T 6 s12_d_6_66 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 349 [17429808075870435659,16149373014154748285,1969725927043495089,2231215985788051550,567205097234321786,17632128284604473626,17788937274227409677,2194950522866289423,12717601332042694131,231944037098330079,17453572539760515039,17945472358366777469,9345453236373098621,2971822905927700528,3616528973630146527,13356717141027552754,13364314280286097043,9224837930855464432,16181489549123787547,10766731996194672112,15842385379391526363,8177964496471816389,6751372279558536693,8725688369302886598,8165970707442440159,1969721666705034065,6349430409456479066,6294095314727296441,1720195939793901535,16096285033189465950,11463877398629955863,10440794934330914741,6004672134351407815,12355355200363527669,12325037195091315525,1720235960668200434,9079182291897635963,2283815071964978946,17668228129762439352,17665333341045338749,13041095382559384189,80]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_67 : List (List Nat) := [[w3,w248,w4,w2,w11,w38,w46],[w124,w44,w3,w2,w11,w38,w46],[w124,w44,w3,w4,w2,w11,w46],[w44,w3,w27,w2,w11,w38,w46],[w30,w44,w3,w2,w11,w38,w46],[w44,w3,w4,w2,w38,w80,w46],[w34,w44,w3,w4,w2,w38,w46],[w44,w3,w4,w41,w11,w38,w46],[w44,w3,w4,w41,w11,w46],[w44,w3,w4,w2,w11,w720,w46],[w42,w44,w3,w4,w2,w11,w46],[w42,w44,w3,w4,w11,w38,w46],[w42,w44,w3,w4,w11,w46],[w44,w3,w4,w2,w25,w38,w46],[w28,w44,w3,w4,w2,w38,w46],[w44,w3,w4,w2,w11,w35,w46],[w44,w3,w4,w2,w11,w46,w817],[w39,w44,w3,w4,w2,w11,w46],[w92,w44,w3,w4,w2,w11,w46],[w384,w44,w3,w4,w2,w11,w46],[w44,w3,w4,w2,w657,w11,w46],[w3,w4,w2,w657,w11,w46],[w509,w44,w3,w4,w2,w11,w46],[w645,w44,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_67 : LevelN true s12_T 6 s12_d_6_67 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 254 [16105573754641363797,9077893315352721703,2873291696285147074,17473389351675147022,10392020416732473311,9075377630042644460,9076222056365285171,15050866196548673379,13589294997432180155,6164551020503721245,13670787798980191963,3638342619246958221,5257349562249958623,1070583811713068469,15804114050707087340,9076604268256419803,13490496952631790755,1035182628495104799,1538203813084770587,2873267279075844437,17831257426949393908,7169151404119722573,9074942242711222239,17776234558428536674,15920388291881304957,17545459239232962039,16101070090584931499,5620404682727685159,17545455456848141722,2629536695311095228,5178924118657157087,17630550604696649652,13809407731672535677,17490023108429774335,13266437951667004541,12733096557147356671,13045550483353783805,12804218933933185872,18022073807131422992,17643726422880597117,1792187979203709]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_68 : List (List Nat) := [[w44,w3,w4,w2,w11,w46,w43],[w84,w44,w3,w4,w2,w11,w46],[w44,w3,w248,w4,w2,w11,w46],[w3,w248,w4,w2,w11,w46],[w44,w3,w27,w2,w11,w46],[w44,w3,w4,w2,w11,w46,w528],[w30,w44,w3,w4,w2,w11,w46],[w30,w44,w3,w2,w11,w46],[w44,w3,w4,w2,w11,w80,w46],[w34,w44,w3,w4,w2,w11,w46],[w44,w3,w4,w2,w11,w46,w624],[w338,w44,w3,w4,w2,w11,w46],[w44,w3,w4,w2,w25,w11,w46],[w44,w3,w4,w2,w25,w46],[w44,w3,w4,w2,w11,w46,w394],[w500,w44,w3,w4,w2,w11,w46],[w28,w44,w3,w4,w2,w11,w46],[w28,w44,w3,w4,w2,w46],[w42,w124,w3,w4,w11,w46],[w124,w3,w4,w2,w11,w35,w46],[w39,w124,w3,w4,w2,w11,w46],[w3,w413,w2,w11,w38,w46],[w3,w2,w510,w11,w38,w46],[w3,w414,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_68 : LevelN true s12_T 6 s12_d_6_68 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 352 [18112533082221070303,16130737720170203103,13931850241515847495,14178970276695670259,9074865258733494090,16130290776208105269,6331986357971186775,16883427404763857398,9345453060581473468,15479927887968827147,10772038940034956790,3942537285661775839,15331475647920111091,16108615404947896725,6611361286531709783,5909646162725304533,17448287820839222770,5178951955704051069,15515990625237020153,9074867458995342840,4026020580348246038,17590974828726235498,5079484525086471549,7484813796887224140,17971578147358765495,601194548646618749,9076067168690888699,16106347810947325845,12441757661095918951,6331854391485556703,18072778040036560373,467806291149740877,14374297335994607583,9074964016015900148,5495374507469692679,8637665644373734572,9075366123258974130,1137012453563956279,14686031728980215775,9078227568396291583,16238108135373529366,218887536806287696,10665368561740941715,690372234272382473,92180830525362329,9075002912279625953,9077400314688117335,1024903898169317751,4101043358599424]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_69 : List (List Nat) := [[w124,w3,w2,w38,w80,w46],[w124,w3,w41,w11,w38,w46],[w42,w124,w3,w11,w38,w46],[w28,w124,w3,w2,w38,w46],[w124,w3,w2,w11,w35,w38,w46],[w39,w124,w3,w2,w11,w38,w46],[w3,w78,w2,w11,w38,w46],[w78,w2,w11,w38,w46],[w802,w3,w2,w11,w38,w46],[w30,w3,w2,w11,w38,w46],[w42,w3,w27,w11,w38,w46],[w42,w3,w27,w11,w46],[w3,w27,w2,w25,w11,w38,w46],[w3,w27,w2,w25,w38,w46],[w500,w3,w27,w2,w11,w38,w46],[w28,w3,w27,w2,w38,w46],[w3,w27,w2,w11,w35,w38,w46],[w39,w3,w27,w2,w11,w38,w46],[w804,w3,w4,w2,w11,w38,w46],[w42,w3,w4,w11,w46,w528],[w3,w4,w2,w25,w38,w46,w528],[w28,w3,w4,w2,w38,w46,w528],[w3,w4,w2,w793,w38,w46],[w309,w3,w4,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_69 : LevelN true s12_T 6 s12_d_6_69 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 465 [17523531514716086537,16093991767058646909,9076297792758881831,1824768571643401623,4010297643820251041,3467341834103066627,4625257499417508267,11051022128522952185,6702339181371286751,12122130157526303,1014820587118645291,8637841954085500895,11094474738936782365,10558653147678541791,6760458229080686073,2167788189879928799,16111495585541779683,17989767222211352711,4481397360325933181,16112902959537578240,4900009857724030343,963195473661080320,16258352294250299187,16073725843011501553,10493634605607391383,10563157267432018257,17777000614976526303,7739855933179779453,17985292096979310559,16112557826238260813,963194043932474007,15671956922116577247,17356932921090997753,18067447607341070717,9075142337414002813,264100897606655925,7720289873883540227,14519026408296971115,9077361353424869343,15671955540776037130,13345085134231081881,17359573905506270714,17431687243810981245,5281008765339670891,10943568457677572063,6595486105649887922,2742502595688390539,4803052832489063717,9076263650232063259,9074988404270227738,6154870334754905930,16078970733155835735,9076652840981927079,11949595680392103002,6509116213762589443,12931299384695891935,9076324481520386934,9076383886523864372,4539770]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_70 : List (List Nat) := [[w3,w4,w2,w11,w35,w46,w528],[w3,w4,w2,w11,w35,w528],[w3,w4,w2,w11,w391,w46],[w92,w3,w4,w2,w11,w46],[w3,w53,w4,w2,w11,w38,w46],[w3,w4,w2,w217,w38,w46],[w3,w236,w4,w2,w38,w46],[w3,w4,w180,w2,w11,w46],[w42,w30,w3,w4,w11,w46],[w30,w3,w4,w2,w25,w38,w46],[w28,w30,w3,w4,w2,w38,w46],[w30,w3,w4,w2,w11,w35,w46],[w30,w3,w4,w2,w11,w35],[w39,w30,w3,w4,w2,w11],[w30,w3,w53,w2,w11,w38,w46],[w3,w53,w2,w11,w38,w46],[w30,w3,w2,w264,w11,w38,w46],[w3,w2,w264,w11,w38,w46],[w30,w3,w2,w11,w217,w38,w46],[w30,w3,w2,w217,w38,w46],[w30,w3,w236,w2,w11,w38,w46],[w30,w3,w236,w2,w38,w46],[w30,w3,w180,w2,w11,w46],[w3,w180,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_70 : LevelN true s12_T 6 s12_d_6_70 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 433 [6139297437517044051,815356820606778235,6343238346722661903,14198533761792147896,1970418342897746427,10778709674816786751,6074007782216064183,3001613462577855410,6248560926064350613,6532435323028288373,5995698939280708789,16310815051912622090,16166331325371588785,4913483303372725825,1536098818622182403,1898075230879514101,17371806621362115854,12911894068054710909,9077361489187864058,3822333287833924842,6156954617293485365,12347381075831470771,4847057681098912595,18049852860353757732,17676830706454855154,17929785452807412525,12685136249779729277,9075236893391814132,13527488910069325611,17849981300874000351,13249496213557185405,15816075333057871354,16236034650132872180,17341684422210477984,5964982114380815485,6664752162855438303,17679363982230019892,9078333119708609661,272431516420887916,16092686983515064287,17998600225245471687,2171268504064351101,5788471181815686468,16092175464616907300,5767514871745028663,16093807592021897440,17316583000789834951,92701632490621]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_71 : List (List Nat) := [[w3,w180,w2,w11,w46],[w30,w3,w2,w11,w38,w80,w46],[w30,w3,w2,w38,w80,w46],[w34,w30,w3,w2,w11,w38,w46],[w34,w30,w3,w2,w38,w46],[w30,w3,w41,w11,w38,w46],[w42,w30,w3,w2,w11,w38,w46],[w42,w30,w3,w2,w11,w46],[w42,w30,w3,w11,w38,w46],[w42,w30,w3,w11,w46],[w30,w3,w2,w11,w38,w46,w624],[w338,w30,w3,w2,w11,w38,w46],[w30,w3,w2,w25,w11,w38,w46],[w30,w3,w2,w25,w38,w46],[w30,w3,w2,w11,w38,w46,w394],[w500,w30,w3,w2,w11,w38,w46],[w28,w30,w3,w2,w11,w38,w46],[w28,w30,w3,w2,w38,w46],[w30,w3,w2,w11,w35,w38,w46],[w30,w3,w2,w11,w35,w38],[w39,w30,w3,w2,w11,w38,w46],[w39,w30,w3,w2,w11,w38],[w118,w3,w4,w2,w11,w38,w46],[w119,w3,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_71 : LevelN true s12_T 6 s12_d_6_71 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 440 [16166331333459445218,16159724833517608513,15555184064709779280,9076116502867735314,9078069234505183003,15555272025839230813,1790144642808672535,15555324802237585375,15960190658572811770,16186219624486852575,16708084923111407088,17357186865827405568,10316477853647969917,4798809669074431,9076134095070556385,6683593709599579998,1528936137983778590,17791434117282133262,3576014775695801981,1518812446691555930,9076934330147268575,16074546849212719038,16708208579829652407,17414133266775929116,18439953414699998845,16072806006742388605,2145929206358234295,17372134044973628913,17651822816235827069,9076256246638927741,9077559062584352639,13177479174714548143,9078684961289498106,9076161233919926255,17680144728647922955,6043585018958285949,4651642704221998586,17682785049012647135,16105028359622189197,17387000542958319880,4958619303355080317,10229360846013194033,16072787482686474976,9074780599244158472,4899972515457261403,467796575933672192,2197177282363915711,18439952516515293151,10229847075351113597,17779931563062517537,12096391872460898701,2592160538993659376,10227737464022636767,16114035532424842609,1792154707311935512,18266030648421617144,9075385475014014019,14258163864855240555,9358367114338976770,3269041479793147379,18088953367122474975,9075602903438504333,4723698919940808700,13249539036383221983,16101351566370606679,6478392146477840855,17702431058352797663,10267631160722313613,18165514638366013407,1792399176543555981,4676297161205452277,6392109700500782580,16097677747014426963,12903150556324142872,17371841827792968016,1275057341069]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_72 : List (List Nat) := [[w34,w3,w4,w38,w80,w46],[w42,w3,w4,w11,w80,w46],[w3,w4,w2,w25,w38,w80,w46],[w500,w3,w4,w2,w38,w80,w46],[w3,w4,w2,w11,w35,w80,w46],[w39,w3,w4,w2,w11,w80,w46],[w3,w4,w2,w11,w38,w55,w46],[w320,w3,w4,w2,w11,w38,w46],[w118,w3,w4,w2,w38,w80,w46],[w119,w3,w2,w38,w80,w46],[w42,w3,w4,w38,w80,w46],[w3,w4,w2,w35,w38,w80,w46],[w3,w4,w2,w35,w80,w46],[w39,w3,w4,w2,w38,w80,w46],[w92,w3,w4,w2,w80,w46],[w3,w4,w2,w38,w55,w80,w46],[w3,w4,w2,w38,w55,w46],[w320,w3,w4,w2,w38,w80,w46],[w396,w3,w4,w2,w38,w46],[w3,w102,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w38,w46,w233],[w3,w4,w2,w98,w11,w38,w46],[w34,w42,w3,w4,w11,w38,w46],[w34,w3,w4,w2,w38,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_72 : LevelN true s12_T 6 s12_d_6_72 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 339 [14996408282900474079,9804855216926756881,9346140066875498369,12807587219868489745,15555171110838439409,2945102722706678034,12302148140935418294,2945226043786250207,3548854696387768579,9763231907476114267,1176158539120893779,1441492143245994871,5055536371116931768,7773245873757216535,10797344089311403926,17830469941327237483,2386331527977599629,3321642078350219025,16069259261401180383,16103380967096187351,14186193257661707025,9779478692104658426,16102492216492947384,10064839245030955975,8897010015609065703,11294107242956329439,10229845017360394187,17358943918663130994,5618165437095956765,9763224445214121932,9075008040182167475,7755917603466895309,2945106185201039024,16684690369806840092,8895514657850357552,9077410677679429231,3632117258272077821,2945311747542308373,8966089362006007650,10229104208306370320,8702889530353908706,256141304835167249,4098022548309074257,13308609]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_73 : List (List Nat) := [[w28,w34,w3,w4,w2,w38,w46],[w34,w3,w4,w2,w11,w35,w46],[w34,w3,w4,w2,w11,w46,w817],[w39,w34,w3,w4,w2,w11,w46],[w92,w34,w3,w4,w2,w11,w46],[w34,w3,w102,w4,w2,w38,w46],[w397,w3,w4,w2,w38,w46],[w34,w3,w4,w2,w38,w46,w233],[w34,w3,w4,w2,w98,w38,w46],[w3,w4,w2,w98,w38,w46],[w34,w42,w3,w4,w38,w46],[w34,w3,w4,w2,w35,w38,w46],[w34,w3,w4,w2,w35,w46],[w34,w3,w4,w2,w38,w46,w817],[w39,w34,w3,w4,w2,w38,w46],[w92,w34,w3,w4,w2,w38,w46],[w92,w34,w3,w4,w2,w46],[w42,w3,w4,w11,w38,w46],[w3,w4,w41,w25,w11,w38,w46],[w3,w4,w41,w25,w38,w46],[w500,w3,w4,w41,w11,w38,w46],[w28,w3,w4,w41,w38,w46],[w3,w4,w41,w11,w35,w38,w46],[w3,w4,w41,w11,w35,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_73 : LevelN true s12_T 6 s12_d_6_73 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 348 [2067490388879489247,304238837800810752,7926098810970697985,14646706479418630121,10228801753462911416,17841040045388037123,8040859698257142413,8573921901765734448,13236615726577527403,14283411480817683206,4098009633609977330,16940634004203109816,18210887695445392561,16085939485654627213,12891518521356008760,78450971639794550,1881959599468416496,1016140188891441950,10228774124089635832,16137397956063584020,5251051267587838630,17372551075729804785,16103493455080027021,12024363045986631620,14642484387056693251,2069036225285454283,17629023002043068672,18281316912108101245,17458450020912804749,7245719802212201613,10230150323749996767,17831918375166069652,12024553404094992669,1784935843591230741,10229816538338497806,12450118799985604020,17732887780945426315,8920531012962452349,11236735843049634764,5251047132987520591,1691800378610585086,16103589238095524215,10923986205497859857,16072914410057230303,13193219555064090712,1553168454689617240,10835084374137200118,13293354026538204027,6158422632234384263]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_74 : List (List Nat) := [[w3,w4,w41,w11,w46,w817],[w39,w3,w4,w41,w11,w38,w46],[w39,w3,w4,w41,w11,w46],[w92,w3,w4,w41,w11,w46],[w3,w4,w41,w25,w11,w46],[w3,w4,w41,w11,w46,w394],[w500,w3,w4,w41,w11,w46],[w28,w3,w4,w41,w11,w46],[w648,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w25,w38,w720,w46],[w3,w4,w2,w11,w35,w720,w46],[w39,w3,w4,w2,w11,w720,w46],[w3,w4,w2,w11,w38,w649,w46],[w722,w3,w4,w2,w11,w38,w46],[w3,w51,w4,w2,w11,w38,w46],[w814,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w38,w46,w257],[w815,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w258,w11,w38,w46],[w42,w3,w4,w11,w38,w46,w624],[w42,w338,w3,w4,w11,w38,w46],[w42,w3,w4,w2,w25,w38,w46],[w28,w42,w3,w4,w2,w38,w46],[w42,w3,w4,w2,w11,w35,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_74 : LevelN true s12_T 6 s12_d_6_74 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 397 [6437778180877473429,10228616894962190094,17849930353346967524,16097368944812595069,6149910578590512216,14450797217853523935,17678246232013543612,11988006978250805789,9076258177638403723,10229785029553064846,6157984154691524101,6404060775452726630,13095543669572458329,8885973295564217189,16702949480047425659,14300779053591137776,3208677052099171010,13895430872555163127,1282502007409394028,10019795982126729400,13082384607964871372,6275316914551995254,16683562284292266207,13229216925140366768,13267522293755481726,184074558236200528,13234752053941345274,5250936091493142872,12353668266059322684,13090698854080075841,15790216182823214584,17873469093353043935,15988789539203693,15951177881530906803,4705796377359519221,13236135447569686360,18209520020605497784,17395398843215375709,10229105782786303629,5874191128257754950,12685064060334618475,13167013932375051766,16071402493904136118,13454337720789475253,2778156202818015671,11420549738214245855,1950534815467514079,7769594]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_75 : List (List Nat) := [[w42,w3,w4,w2,w11,w46,w817],[w39,w42,w3,w4,w2,w11,w46],[w92,w42,w3,w4,w2,w11,w46],[w42,w3,w51,w4,w2,w11,w46],[w3,w51,w4,w2,w11,w46],[w814,w3,w4,w2,w11,w46],[w42,w3,w4,w2,w11,w46,w257],[w42,w3,w4,w2,w258,w11,w46],[w3,w4,w2,w258,w11,w46],[w42,w3,w4,w11,w46,w624],[w42,w338,w3,w4,w11,w46],[w42,w3,w4,w2,w25,w46],[w42,w3,w4,w2,w11,w46,w394],[w28,w42,w3,w4,w2,w11,w46],[w28,w42,w3,w4,w2,w46],[w42,w3,w51,w4,w11,w38,w46],[w509,w42,w3,w4,w11,w38,w46],[w284,w42,w3,w11,w38,w46],[w814,w42,w3,w4,w11,w38,w46],[w42,w3,w4,w11,w38,w46,w257],[w815,w42,w3,w4,w11,w38,w46],[w42,w3,w4,w258,w11,w38,w46],[w42,w3,w4,w25,w11,w38,w46],[w42,w3,w4,w25,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_75 : LevelN true s12_T 6 s12_d_6_75 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 421 [1498321078448611275,16089691426850447800,5886727627623351144,1953195055558019985,17415895964901382923,15828494468226210576,10110789741373580767,5361781129312177179,16073626414149426676,7557000434511903719,10227883011886976507,3466394231215168486,1980206676720687875,1518189985056890036,544356875526412827,12889198443176767963,17471960046642445500,6769108671168984973,4564272816682390454,2002808318639590273,16072814537545058168,12771942578743522936,16032235744293663165,10920660131552277473,17417419889467847098,6060512606766086029,17415899428266141919,1977557294994147213,18264594231108505114,8908370951843530381,16708208913639242666,3755081418871086767,14635310868234891723,12804257003156371395,16116631404611858449,8181033950953389944,18260090613824391391,3313721644765875245,13599124423709351899,18210719470829141500,16130733840323827597,5868561689514394401,10227988899391295765,3322065041866233160,7733058280547192314,9862691304052788721,1520678318109488920,5083984629228670453,10144514277222213855,10231484420172355349,10230671016351817704,17849936544038091529,7124459304423229581,2994323208193805821,1836889111288166367,8401710543147300831,8758927986748132855,563423]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_76 : List (List Nat) := [[w500,w42,w3,w4,w11,w38,w46],[w28,w42,w3,w4,w38,w46],[w42,w3,w4,w11,w35,w38,w46],[w42,w3,w4,w11,w35,w46],[w42,w3,w4,w11,w46,w817],[w39,w42,w3,w4,w11,w38,w46],[w39,w42,w3,w4,w11,w46],[w92,w42,w3,w4,w11,w46],[w42,w3,w51,w4,w11,w46],[w509,w42,w3,w4,w11,w46],[w42,w3,w4,w115,w11,w46],[w284,w42,w3,w4,w11,w46],[w814,w42,w3,w4,w11,w46],[w42,w3,w4,w11,w46,w257],[w815,w42,w3,w4,w11,w46],[w42,w3,w4,w258,w11,w46],[w42,w3,w4,w25,w11,w46],[w42,w3,w4,w25,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_76 : LevelN true s12_T 6 s12_d_6_76 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 505 [8579863725001522965,11078697925765175153,16110820485741578463,9077420541919853208,17833296711138539327,17701255352021408141,7923340587484819867,1980199061135351674,16134301767937495473,13733973199218931233,15446778089147031037,17413024987083169659,9079143458711611773,18041277123353597225,11015658565545187725,17680174323807942517,16093010278856592013,11015570002691854760,6180220683472033654,6157981673091350289,5617018839668298011,15888124760990800861,16238447511608065525,9862695601152036336,16599700693266763258,11015645800349013983,16098835905045722999,6388601788885717848,11189438839197846965,17696146352047951349,17360727566871660941,12168692080224230368,14398253316224749049,8148508261599464104,12168723229554827031,12645532261845261820,10092034509202368735,18054352262651385169,12807587398690594587,17099589136515013542,1349074018088479628,1519601308230803793,13321461559971419413,13068194827442294259,13321461574805872989,13310634598746625303,1536249859530420449,12168705705921614107,7717792810064261561,10228162631436203999,16135656379953126315,13321608103766899896,13321400272739204605,11585756312922035486,4363418683258816735,17710651212959616497,10229865939740617869,16091838162101017484,12745498223500286408,2007864301674094497,18086313127192354574,16076599402543692941,13598864385317404117,10231273317267705329,10159150980408074204,16103040434213778911,15627387016557563912,12761844056894311920,16116935273919867409,13809467035115978067,12276968695936296889,17787212444948361447,10200084547655859597,14474339025310944762,15627224135437684209,16116054132676556721,16126701948745153240,16114572021040280036,9078297934980169432,16100524788432206666,7144637069016]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_77 : List (List Nat) := [[w42,w3,w4,w11,w46,w394],[w500,w42,w3,w4,w11,w46],[w28,w42,w3,w4,w11,w46],[w28,w42,w3,w4,w46],[w398,w3,w4,w2,w11,w38,w46],[w282,w3,w2,w11,w38,w46,w624],[w282,w3,w2,w11,w38,w46],[w338,w3,w4,w11,w38,w46,w624],[w3,w4,w2,w25,w38,w46,w624],[w28,w3,w4,w2,w38,w46,w624],[w3,w4,w2,w267,w38,w46,w624],[w3,w4,w2,w267,w38,w46],[w268,w3,w4,w2,w38,w46,w624],[w268,w3,w4,w2,w38,w46],[w3,w4,w2,w11,w35,w46,w624],[w92,w3,w4,w2,w11,w46,w624],[w3,w4,w2,w11,w400,w38,w46],[w3,w4,w2,w11,w400,w46,w624],[w3,w4,w2,w11,w400,w46],[w1120,w3,w4,w2,w11,w46,w624],[w1120,w3,w4,w2,w11,w46],[w3,w401,w4,w2,w11,w38,w46],[w338,w3,w4,w2,w11,w835,w46],[w3,w4,w2,w11,w835,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_77 : LevelN true s12_T 6 s12_d_6_77 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 398 [16780262523341238641,16101799231664742288,11997341423836820136,15826186612744720823,5740420079103636897,12180231317437982582,8175133793400184695,14823446341552606711,8618884707631846680,8743261451833630667,16099680337609488791,9119216599817484248,16780305069186649591,10923426530422480762,10229451004289931487,16780178625468620766,10230361470361198494,15627416549865349051,10230487914283851666,8493542116769980175,9077386021130723219,5924060852063363050,10229474387458924018,4579583546814575735,4613181428681203524,17667081924093620228,8038351359169365901,5258197996446620484,10930593412058505131,16103540310305863903,17850335840869397240,12745239973916565446,17415903202368327159,4931559284692436621,3995612178228836609,11106403378090227563,15027941794970500599,1982792718466789815,1168605056207478731,10228158826728185723,17933064867109795215,7711011016581968058,13802954205998594155,6380108647740530555,5815782702354774043,9616742478307767685,16096884777115278008,16093014644306033255,10049419370890750311,11956931600661058888,6090139409759931991,2327150712452468]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_78 : List (List Nat) := [[w338,w3,w4,w303,w2,w11,w46],[w3,w4,w303,w2,w11,w38,w46],[w3,w4,w303,w2,w11,w46],[w338,w3,w4,w2,w25,w38,w46],[w28,w338,w3,w4,w2,w38,w46],[w338,w3,w4,w2,w11,w35,w46],[w92,w338,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w402,w38,w46],[w3,w4,w2,w11,w38,w403,w46],[w123,w3,w4,w2,w11,w38,w46],[w123,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w38,w46,w394],[w28,w3,w4,w2,w25,w38,w46],[w28,w3,w4,w2,w25,w38],[w3,w4,w2,w25,w11,w35,w46],[w92,w3,w4,w2,w25,w11,w46],[w3,w4,w2,w25,w402,w38,w46],[w3,w4,w2,w25,w391,w38,w46],[w3,w4,w2,w25,w38,w403,w46],[w3,w4,w2,w38,w403,w46],[w123,w3,w4,w2,w25,w38,w46],[w123,w3,w4,w2,w25,w46],[w123,w3,w4,w2,w38,w46],[w28,w3,w4,w2,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_78 : LevelN true s12_T 6 s12_d_6_78 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 346 [1480113536990311850,17755687319454816816,17343373018579849757,11380658650061182589,16180862479231496208,4084910137648908427,10229564506158164750,12267979052125490047,8821197750297747312,4656149359698187952,9824632847330015455,17458758227021389595,5909805589861746301,6557332319792258827,3315547084259266587,17728946648347369355,1953299097038075517,13087236504532781832,1083361498485164712,17873062524262932238,13011073002704446861,12371561876843781962,17787211926069641284,11254341549640937629,17845357258231676407,13879514245792562573,9075089560860580770,9077791031726656502,1011585052340846822,17359688747095601162,6771843167532294941,17777593852040231484,8893337130906620301,10231414051842784107,3318704182921131833,7124469339268352938,17977789230618708655,1864269286290364639,10017398858775442177,10230123472983097358,8320173391031689033,8789900792908180279,8986782146568506364,74741375]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_79 : List (List Nat) := [[w3,w4,w2,w25,w35,w38,w46],[w3,w4,w2,w25,w38,w46,w817],[w39,w3,w4,w2,w25,w38,w46],[w92,w3,w4,w2,w25,w38,w46],[w737,w3,w4,w2,w11,w38,w46],[w218,w3,w2,w11,w38,w46],[w194,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w35,w46,w394],[w3,w4,w2,w11,w35,w394],[w3,w557,w4,w2,w11,w38,w46],[w3,w4,w2,w1005,w11,w38,w46],[w3,w4,w2,w25,w38,w46],[w3,w4,w2,w11,w406,w38,w46],[w3,w4,w2,w11,w406,w46],[w500,w28,w3,w4,w2,w38,w46],[w500,w3,w4,w2,w11,w35,w46],[w500,w92,w3,w4,w2,w11,w46],[w3,w99,w4,w2,w11,w38,w46],[w99,w4,w2,w11,w38,w46],[w3,w189,w2,w11,w38,w46],[w3,w4,w2,w230,w11,w38,w46],[w28,w3,w4,w2,w11,w35,w46],[w28,w3,w4,w2,w11,w35],[w39,w28,w3,w4,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_79 : LevelN true s12_T 6 s12_d_6_79 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 376 [16083929728868544683,16469092133653213721,1864280917476284639,17622010404143804485,1864316101793913055,4014987516332341959,1864263325305069460,17359370144394298678,4914365307290947997,4098118739433828531,6280988715985532241,5868563346423810527,18021681056484981269,5502828209235387165,16080016286568940889,938857520114651511,10016317330118797535,264213385769130881,12284419771225280003,14714801433672127,13272634780976471931,11562955809883025594,1792339194013560842,13563693580683190,11441359190576411563,15104495807270063604,18237853388156946399,17922688355734495645,5942463592737116957,16090954596449790835,11382844279310200601,11050810880326332946,4098125134644613351,16685264307916600242,17832576529911942647,3017173311636320925,3822207211403580789,9623618231852726016,7106105695855925077,4690248235118451285,12349606798480236309,1864346320831017043,12686206190687002111,7268662133807665338,304238687668690422,8089595534946983687,42577853922057714]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_80 : List (List Nat) := [[w28,w3,w99,w4,w2,w38,w46],[w28,w99,w4,w2,w38,w46],[w28,w68,w4,w2,w38,w46],[w28,w3,w189,w2,w38,w46],[w28,w3,w607,w2,w38,w46],[w28,w3,w4,w2,w230,w38,w46],[w3,w4,w2,w230,w38,w46],[w28,w3,w4,w2,w288,w46],[w28,w3,w4,w2,w35,w38,w46],[w28,w3,w4,w2,w35,w38],[w39,w28,w3,w4,w2,w38,w46],[w39,w28,w3,w4,w2,w38],[w3,w4,w2,w11,w38,w96,w46],[w234,w3,w2,w11,w35,w38,w46],[w3,w4,w2,w11,w38,w1121,w46],[w39,w3,w4,w2,w11,w35,w46],[w39,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w35,w46,w817],[w3,w4,w2,w11,w35,w817],[w92,w3,w4,w2,w11,w35,w46],[w92,w3,w4,w2,w11,w35],[w3,w4,w2,w11,w35,w96,w46],[w3,w4,w2,w11,w96,w46],[w645,w3,w4,w2,w11,w35,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_80 : LevelN true s12_T 6 s12_d_6_80 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 367 [17543736587502613244,1044773122373470598,9411950867276537337,11381327613443218935,9335391903241592738,8249161713845854071,11383738523294628978,18203491175558707138,16111515020092753916,14883824028362438936,2196958233412183847,8762982301248981471,13365322357633085584,11293306708752282486,8259023267725963385,10860267578765093343,16126056046364575199,11784352298071142465,13598471847114641059,11381284607154896054,4906508050425307778,3523077935072748103,13370618952981453488,2159317891351699316,11073328934532643092,17831595840436713951,17661393150966483341,6404050010661055613,4170138821236198896,3350442687994650481,1043036062875033412,16092210832531997151,812121763462639960,18064212493562838515,4718382744819925917,15099993765848055288,10041532052365549044,4170187382093269215,6025241897924949827,8331084693905961445,4170160210507741663,16114897570114697145,10778534113713216313,6769970452064669175,14037530650663575541,14101860308028763635,3836035399901601267,12732739404414065541,4392520349151857488,648415]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_81 : List (List Nat) := [[w3,w4,w2,w11,w35,w38,w46],[w3,w4,w2,w11,w35,w391,w46],[w234,w3,w4,w2,w11,w35,w46],[w3,w4,w2,w11,w35,w1121,w46],[w3,w4,w2,w11,w1121,w46],[w814,w3,w4,w2,w11,w35,w46],[w3,w4,w2,w11,w35,w375,w46],[w818,w3,w4,w2,w11,w38,w46],[w788,w3,w4,w2,w11,w38,w46],[w788,w3,w4,w11,w38,w46],[w218,w3,w4,w2,w11,w46],[w788,w3,w4,w2,w11,w46],[w788,w3,w4,w11,w46],[w309,w3,w4,w2,w11,w46],[w3,w789,w4,w2,w11,w38,w46],[w39,w3,w180,w2,w11,w38,w46],[w3,w4,w2,w1122,w11,w38,w46],[w39,w3,w4,w2,w288,w38,w46],[w3,w4,w2,w11,w35,w46],[w39,w92,w3,w4,w2,w11,w46],[w39,w92,w3,w4,w2,w11],[w3,w4,w2,w1122,w11,w46],[w3,w278,w4,w2,w11,w38,w46],[w278,w4,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_81 : LevelN true s12_T 6 s12_d_6_81 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 388 [6144933768604398851,12723718422401339563,4339744954739556791,12754477508161811765,12356499855025657991,2688848194048454771,4988263367433148639,6324944648222634323,8959085843376873909,16534161730315654529,3719400728472941969,9591405244816864580,16462227986989659507,13223768439034880177,4922915505867868289,6132528457094754746,2181398214251082169,6138602145733433178,5917786003847453571,3838331261916247109,4219297088455576402,10229359746483461619,3842735543375421269,4170082023165205387,12168598519044288573,4326617887834666101,8897798960235379470,16092899892327580088,17554453981981791289,16091442692359059851,5323067953698658105,12829385848950922737,4935963900011303712,3889506944390091848,8830985305918755851,6177976704627784159,17823310360805876959,16092898096045638797,8186969596207520104,16092966334534115159,22089170489]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_82 : List (List Nat) := [[w3,w4,w2,w172,w11,w38,w46],[w3,w4,w172,w11,w38,w46],[w92,w3,w278,w4,w2,w11,w46],[w92,w278,w4,w2,w11,w46],[w3,w278,w4,w2,w11,w46],[w278,w4,w2,w11,w46],[w92,w287,w4,w2,w11,w46],[w92,w3,w189,w2,w11,w46],[w3,w4,w189,w2,w11,w46],[w92,w3,w4,w2,w172,w11,w46],[w92,w3,w4,w172,w11,w46],[w3,w4,w2,w172,w11,w46],[w3,w4,w172,w11,w46],[w92,w3,w4,w350,w11,w46],[w92,w3,w4,w2,w217,w46],[w3,w4,w2,w11,w217,w46],[w3,w143,w4,w2,w11,w416,w46],[w3,w662,w4,w2,w11,w46],[w3,w143,w4,w2,w11,w46,w1123],[w646,w3,w143,w4,w2,w11,w46],[w30,w3,w143,w2,w11,w46],[w3,w143,w4,w2,w25,w11,w46],[w3,w143,w4,w2,w11,w46,w394],[w500,w3,w143,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_82 : LevelN true s12_T 6 s12_d_6_82 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 476 [9327435713068086693,5178951780976382292,2069042672212335189,17834709676853409112,13529066115110900637,11789849097153060336,5323006616671720853,6361861536301227510,10778718774236929879,16121924976996814327,5421761637395449026,861135289609150396,826141708306090837,16094903378807294908,16102546098771327305,18140698170621818035,6438273183565591709,11497115651158275932,11382778367855681372,11382115062412761057,4348038958606311364,5814680882672801173,3017226337839467278,815354155680487766,4864368657911092569,16097164676890308660,10229809548138732617,5323048729792264084,1035064715595609431,8744118256611580107,12735249223230507231,3834000726936121521,13596856221475512549,10761663058922642305,8801614708159371743,6476104031186575271,10769695620808007156,1970199431296558485,17674903775107226571,6794207070747198621,13228643837449158603,6438643194853281372,15039502227374464889,1982067910051731399,12733167290560462677,12732568059724291860,806903816206101298,12733770407444448011,13029789219688722882,11381958939266394955,5550191696377236869,16088068779512161503,1864220960911178073,4022913722785465020,16071987754241251807,66356693894665]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_83 : List (List Nat) := [[w28,w3,w143,w4,w2,w11,w46],[w28,w3,w4,w2,w11,w1124],[w3,w4,w2,w11,w304,w407,w46],[w3,w4,w2,w11,w407,w46],[w646,w3,w4,w2,w11,w304,w46],[w3,w4,w2,w25,w11,w304,w46],[w3,w4,w2,w11,w304,w217,w46],[w500,w3,w4,w2,w11,w304,w46],[w92,w3,w4,w2,w11,w304,w46],[w3,w4,w2,w11,w304,w46,w394],[w3,w4,w2,w11,w304,w394],[w28,w3,w4,w2,w11,w304,w46],[w28,w3,w4,w2,w11,w304],[w105,w3,w413,w2,w11,w46],[w105,w3,w414,w2,w11,w46],[w30,w850,w3,w2,w11,w46],[w105,w30,w3,w53,w2,w11,w46],[w105,w3,w53,w2,w11,w46],[w105,w101,w30,w3,w2,w11,w46],[w105,w234,w30,w3,w2,w11,w46],[w105,w30,w3,w2,w11,w217,w46],[w92,w105,w30,w3,w2,w11,w46],[w105,w30,w3,w236,w2,w11,w46],[w105,w30,w3,w2,w25,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_83 : LevelN true s12_T 6 s12_d_6_83 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 244 [8216661743598655967,17294073757061820642,3511355760752546845,17423850675374045995,3924288029005150045,4302915672940971060,8493554749305696435,8479135344835091159,6475902983537030000,11380994142743469567,7214195643075199270,13218066088412869305,5987146455249969016,15181889385969157891,17307530212528060218,10924808439967872029,16154024121767234743,11383287994173831842,12270984731656321350,16097727576817131571,1759182894438496105,4060522235305342017,2158588521826243039,17642962450468551429,13360455179718792029,17336545052469829106,5595333242250421917,11382682992571541983,17733169576917619910,921772765219]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_84 : List (List Nat) := [[w105,w30,w3,w2,w11,w46,w394],[w500,w105,w30,w3,w2,w11,w46],[w105,w28,w30,w3,w2,w11,w46],[w105,w3,w4,w2,w11,w402,w46],[w105,w3,w4,w2,w25,w46,w394],[w105,w737,w3,w4,w2,w11,w46],[w105,w218,w3,w2,w11,w46],[w105,w3,w557,w4,w2,w11,w46],[w105,w3,w180,w2,w11,w46],[w500,w105,w28,w3,w4,w2,w46],[w105,w3,w99,w4,w2,w11,w46],[w105,w99,w4,w2,w11,w46],[w105,w3,w189,w2,w11,w46],[w855,w3,w4,w2,w11,w46],[w3,w1125,w4,w2,w11,w46],[w3,w413,w4,w2,w11,w46,w528],[w30,w3,w413,w4,w2,w11,w46],[w3,w413,w4,w2,w11,w46,w624],[w338,w3,w413,w4,w2,w11,w46],[w3,w413,w4,w2,w25,w46],[w28,w3,w413,w4,w2,w46],[w124,w664,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w526,w11,w46],[w1126,w124,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_84 : LevelN true s12_T 6 s12_d_6_84 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 276 [11459655364710544196,350834227535068980,17454854701536860639,7629005359401866525,5899495416859631101,4923973466960296306,13086882052322958841,3697982112085700786,13450193812123393522,5899686503449669720,17308178139364957683,16138259999076849565,9032495922132500857,4138689661943689778,14382025086543044087,16084216782459976565,7628982970620875897,8004759073319516542,795729806409050777,12761823703329363227,12805275115325165744,12685346703468534676,12805998000317614848,4903940164766707841,8781820490782234889,17632077544173094071,5452815802137413533,10511452730055458986,9273197808471480697,1177548297669697433,10664863701334595968]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_85 : List (List Nat) := [[w664,w3,w4,w2,w510,w11,w46],[w664,w3,w4,w2,w11,w46],[w3,w4,w2,w526,w510,w11,w46],[w3,w4,w2,w526,w11,w46],[w1126,w3,w4,w2,w510,w11,w46],[w1127,w3,w4,w2,w11,w46],[w3,w4,w2,w510,w25,w46],[w28,w3,w4,w2,w510,w46],[w3,w691,w4,w2,w11,w46],[w3,w4,w2,w1128,w11,w46],[w234,w3,w4,w2,w80,w46],[w124,w1129,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w1130],[w1131,w3,w4,w2,w11,w46],[w3,w4,w2,w1132,w11,w46],[w124,w3,w4,w88,w2,w11,w46],[w124,w4,w88,w2,w11,w46],[w3,w4,w414,w88,w2,w11,w46],[w3,w4,w88,w2,w11,w46],[w4,w414,w88,w2,w11,w46],[w4,w88,w2,w11,w46],[w863,w4,w414,w2,w11,w46],[w3,w4,w414,w2,w11,w46,w528],[w3,w4,w414,w2,w11,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_85 : LevelN true s12_T 6 s12_d_6_85 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 450 [3154856115899137,11381802928873963531,17644990206772571287,18048703187568689106,8889030280614295453,6023386315166965515,12803875060967792467,12814884926099851265,18336932665059131415,5887061280230733725,3582386667880403007,16116044314045020955,10395502042792307321,8781910107163131982,767107290720991643,13261787037001708720,795812225497465265,11380791630919479305,123765290827994376,11567630890222203016,2317542577672796816,12835457138739381314,9225643314685105456,2355957796232608034,9261657314670367573,7457391004689369156,8637790874332890123,12747891304795183543,13351936604703923097,12685282449179646393,14041991703780421524,17497814659040133848,3834944684102077428,1953300453649776117,50859765815854088,6670264116410767081,11383179185627968233,6385533936964004152,16111477994175632841,8691377083617219945,11194990577983283036,5701027098716511129,17710891079507825375,11212198948147865757,15649214797473223385,9934768056559776946,15608905986623051420,5447573597898530713,874387952437]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_86 : List (List Nat) := [[w30,w3,w4,w414,w2,w11,w46],[w30,w3,w4,w414,w2,w11],[w3,w4,w414,w2,w860,w11,w46],[w3,w4,w2,w860,w11,w46],[w3,w4,w414,w2,w80,w46],[w34,w3,w4,w414,w2,w46],[w3,w4,w414,w2,w11,w46,w624],[w338,w3,w4,w414,w2,w11,w46],[w124,w804,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w25,w46,w528],[w28,w124,w3,w4,w2,w46,w528],[w309,w124,w3,w4,w2,w46],[w124,w3,w53,w4,w2,w11,w46],[w124,w3,w4,w2,w217,w46],[w124,w30,w3,w4,w2,w25,w46],[w28,w124,w30,w3,w4,w2,w46],[w124,w118,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w11,w55,w46],[w320,w124,w3,w4,w2,w11,w46],[w124,w118,w3,w4,w2,w80,w46],[w124,w3,w4,w2,w55,w80,w46],[w124,w3,w4,w2,w55,w46],[w320,w124,w3,w4,w2,w80,w46],[w396,w124,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_86 : LevelN true s12_T 6 s12_d_6_86 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 250 [6436578970441913093,10738077053808235851,11384178010196497166,1948818508125691672,12273244787603791627,9800189107106352667,18253335355324234128,16145837427602871565,9934721554144168337,10141184543763510461,17914747256634732552,584178816579043769,6453733769672407298,5927960927684045363,12264310659819081760,13764194755053290547,11029333176539111494,1391631017643112415,9763235171244448064,5618164406305755515,11531387351313276767,2209432403433160990,917176844533578403]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_87 : List (List Nat) := [[w124,w3,w4,w2,w98,w46],[w3,w4,w1133,w2,w11,w46],[w124,w398,w3,w4,w2,w11,w46],[w28,w124,w3,w4,w2,w46,w624],[w268,w124,w3,w4,w2,w46],[w1134,w3,w4,w2,w11,w46],[w124,w3,w401,w4,w2,w11,w46],[w124,w3,w306,w2,w11,w46],[w28,w338,w124,w3,w4,w2,w46],[w124,w3,w4,w2,w403,w46],[w124,w737,w3,w4,w2,w11,w46],[w124,w3,w99,w4,w2,w11,w46],[w124,w99,w4,w2,w11,w46],[w28,w1118,w3,w4,w2,w46],[w124,w1118,w3,w4,w2,w46],[w28,w124,w3,w99,w4,w2,w46],[w28,w124,w99,w4,w2,w46],[w28,w124,w68,w4,w2,w46],[w28,w124,w3,w4,w2,w230,w46],[w124,w3,w4,w2,w230,w46],[w3,w4,w78,w2,w11,w581,w46],[w800,w3,w4,w2,w11,w46],[w801,w3,w4,w78,w2,w11,w46],[w101,w3,w4,w78,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_87 : LevelN true s12_T 6 s12_d_6_87 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 309 [3646190674450058416,6004301856937877155,612547013865748650,322965571426590890,1953286431139574698,9531927242123840324,12090616922311914298,9772240583665543438,6884279048172991205,693734223892256526,8908419158833863135,12829202448661034682,11178093371922196880,1052076065345354025,13382861330885190299,4943227875616161945,4109826031724650388,16792192353140161187,11077050346120016112,1049951028941127071,17963620286317829903,11461417915135916016,8763431590680395535,12264332159371315610,16388793050706479819,9345453221032954736,10912986585187266791,13486882966057989593,5419186]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_88 : List (List Nat) := [[w3,w4,w78,w2,w25,w11,w46],[w28,w3,w4,w78,w2,w11,w46],[w4,w252,w78,w2,w11,w46],[w4,w78,w2,w11,w581,w46],[w800,w4,w78,w2,w11,w46],[w801,w4,w78,w2,w11,w46],[w101,w4,w78,w2,w11,w46],[w4,w78,w2,w25,w11,w46],[w4,w78,w2,w11,w46,w394],[w500,w4,w78,w2,w11,w46],[w28,w4,w78,w2,w11,w46],[w667,w3,w4,w2,w11,w375,w46],[w667,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w375,w46],[w3,w4,w2,w25,w375,w46],[w500,w3,w4,w2,w11,w375,w46],[w28,w3,w4,w2,w375,w46],[w3,w1135,w4,w2,w11,w46],[w28,w1082,w3,w4,w2,w46],[w30,w3,w4,w2,w11,w217,w46],[w30,w3,w236,w4,w2,w11,w46],[w30,w3,w4,w2,w25,w11,w46],[w28,w30,w3,w4,w2,w11,w46],[w311,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_88 : LevelN true s12_T 6 s12_d_6_88 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 450 [8349604774694985202,8637687042877574654,16077859731828063244,7268691829471746969,12876896377518292700,18336369784228886994,17776465950597183357,3119915994603833757,13380961482768506658,1822847972513757588,11087755191328008985,1831578260083020335,9790712385805361385,17636564391961501328,13164471631383104829,4223798836950936342,12240584354454195698,10571287014658448885,12240637131050563883,10568223289248919080,14161532929797955065,18062213706920174257,9790732866839362205,12240550328532499958,11384706091810943676,16799125330053214586,3017939048356287008,2984499096676409899,3362464385490364686,2388791451342283570,3644019821514793643,13375443553069142937,12362980858185620978,17918097846268583833,2193449361293831654,807001409889775619,1006823757340999740,543593729596448724,13393432879115817439,18061324222700631986,3871370547800263581,3993346463651834795,11382727454078579460,3316698589672622907,3508501479335408979,11761590888894645323,382876955663437834,12390338281643995973,3829114128692409168,7754620082577653511,4159601521597069791,16455609759914123550,1]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_89 : List (List Nat) := [[w309,w3,w27,w2,w11,w46],[w3,w27,w4,w2,w11,w402,w46],[w3,w27,w2,w25,w11,w391,w46],[w3,w27,w2,w11,w391,w46],[w1136,w3,w4,w2,w11,w46],[w3,w4,w262,w2,w11,w46],[w3,w27,w180,w2,w11,w46],[w3,w99,w27,w4,w2,w11,w46],[w99,w27,w4,w2,w11,w46],[w3,w27,w189,w2,w11,w46],[w804,w3,w4,w2,w11,w80,w46],[w34,w804,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w217,w46,w528],[w3,w236,w4,w2,w11,w46,w528],[w30,w3,w4,w2,w793,w11,w46],[w309,w30,w3,w4,w2,w11,w46],[w30,w3,w2,w264,w11,w46,w528],[w30,w3,w2,w11,w217,w46,w528],[w30,w3,w236,w2,w11,w46,w528],[w30,w3,w2,w11,w80,w46,w528],[w34,w30,w3,w2,w11,w46,w528],[w877,w30,w3,w2,w11,w46],[w309,w30,w3,w2,w11,w46],[w118,w3,w4,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_89 : LevelN true s12_T 6 s12_d_6_89 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 329 [10440068738977601826,16080553128714015758,17534235136029897825,13446024088843758237,17681659540446813690,6609559853686500253,2453087642375927733,8323128991047107339,4677406306115519285,4828988139408925214,13277890478574450864,2469151285202420145,10035185719177764747,12993038150571953066,16079139593932453558,4530297307794058137,13393589652119862317,16978000891900534684,2516916591304351225,6646180104084624841,14636303648449241577,16126144743509546359,16076898431475065033,14546411970466169545,4846722259804353572,14546403803526983728,14546474171310093573,14546471867438274902,14546444044998017864,16088208747780497290,18431508754355670473,17427205510652956061,1301003498157235357,15699304428827614705,17927105203016605170,11383914443299200157,4439973366759113741,26350847786967727]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_90 : List (List Nat) := [[w119,w3,w2,w11,w80,w46,w528],[w119,w3,w2,w11,w46,w528],[w34,w3,w4,w11,w80,w46,w528],[w3,w4,w2,w25,w80,w46,w528],[w28,w3,w4,w2,w80,w46,w528],[w3,w4,w2,w793,w80,w46,w528],[w3,w4,w2,w793,w80,w46],[w309,w3,w4,w2,w80,w46,w528],[w309,w3,w4,w2,w80,w46],[w3,w4,w2,w11,w55,w80,w528],[w3,w4,w2,w11,w55,w46,w528],[w3,w4,w2,w11,w55,w528],[w320,w3,w4,w2,w11,w80,w528],[w396,w3,w4,w2,w11,w46,w528],[w3,w4,w2,w11,w529,w80,w46],[w3,w4,w2,w11,w529,w46,w528],[w3,w4,w2,w11,w529,w46],[w1137,w3,w4,w2,w11,w80,w46],[w878,w3,w4,w2,w11,w46,w528],[w878,w3,w4,w2,w11,w46],[w3,w102,w4,w2,w11,w46,w528],[w397,w3,w4,w2,w11,w46,w528],[w3,w4,w2,w98,w11,w46,w528],[w1138,w3,w4,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_90 : LevelN true s12_T 6 s12_d_6_90 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 234 [13077782576496603571,5782373813528235601,15699440127716739551,13663348429002470746,16103483466613120795,16116054362057624281,8115733404668376281,9768559090521669956,13529621454018349175,14546511714735218556,8564121886991547579,17999935497915445684,3215006023802407981,17851382575725247355,12788984303683619997,3303917109909495288,6001059533856406325,16072075880795583355,6015537021403053785,576602090447534931,8865614721285567928,11382768563520596447,3359106883861023708,5782430275993279259,12746061175060542235,9064021579669812657,5423435521556608539,16070226516025925444,916115762383205865]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_91 : List (List Nat) := [[w34,w3,w4,w2,w11,w46,w1139],[w34,w3,w4,w2,w879,w11,w46],[w3,w4,w2,w879,w11,w46,w528],[w3,w4,w2,w879,w11,w46],[w34,w877,w3,w4,w11,w46,w528],[w34,w877,w3,w4,w11,w46],[w34,w3,w4,w2,w25,w46,w528],[w28,w34,w3,w4,w2,w46,w528],[w34,w3,w4,w2,w793,w46,w528],[w309,w34,w3,w4,w2,w11,w46],[w309,w34,w3,w4,w2,w46,w528],[w309,w34,w3,w4,w2,w46],[w3,w4,w2,w11,w514,w46,w528],[w3,w4,w453,w2,w11,w46,w528],[w309,w338,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w880,w46,w528],[w3,w4,w887,w2,w11,w46,w528],[w309,w877,w3,w4,w2,w11,w46],[w877,w3,w1140,w4,w2,w11,w46],[w3,w1140,w4,w2,w11,w46],[w3,w4,w2,w11,w880,w46],[w28,w877,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w403,w46,w528],[w28,w3,w4,w2,w25,w11,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_91 : LevelN true s12_T 6 s12_d_6_91 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 247 [18210335350436509899,16072078912014838941,17050048663737676745,16430029210281279928,4735792155116298112,4908380112595917582,14546360790588791688,14674328767395651503,8864238458846774395,11381793038579256506,8984291999051926285,17719939402232744907,16126151410069085485,73204732626706649,13735406022514436575,5203205963208841695,1274660650976407568,800278343735746039,3036018973279917083,9256868333262951730,6026017561385248836,8678913356953680211,13277886729935942788,509384902071924753,1564914789522205151,4399544]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_92 : List (List Nat) := [[w1141,w3,w4,w2,w25,w11,w46],[w1141,w3,w4,w2,w11,w46],[w309,w3,w4,w2,w25,w11,w46],[w28,w99,w4,w2,w11,w46,w528],[w99,w4,w2,w11,w46,w528],[w3,w4,w2,w230,w11,w46,w528],[w28,w3,w4,w2,w888,w11,w46],[w3,w4,w2,w888,w11,w46],[w3,w4,w2,w11,w1142,w46,w528],[w309,w3,w4,w2,w793,w11,w46],[w3,w4,w2,w11,w1143,w46],[w3,w4,w2,w11,w1142,w46],[w3,w4,w2,w881,w11,w46,w528],[w309,w3,w852,w4,w2,w11,w46],[w3,w852,w4,w2,w11,w46],[w309,w3,w4,w2,w881,w11,w46],[w3,w4,w2,w881,w11,w46],[w466,w3,w4,w2,w11,w288,w46],[w466,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w288,w46],[w3,w4,w2,w25,w11,w288,w46],[w3,w4,w2,w25,w288,w46],[w3,w4,w2,w288,w1063,w46],[w466,w3,w4,w2,w288,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_92 : LevelN true s12_T 6 s12_d_6_92 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 352 [9463523733599944771,2320201745843100443,4630620483023901710,11381195226701487908,16078478644381362686,16941392956461006313,12683336319353428865,5384810025499888416,1023451500861987716,8870819488589885444,3833091341365548977,4909117155153812357,1125320127877198258,1565009864260137067,9352599610622603697,8485505666854729504,4663507219123613922,13004174101013856436,3582929741758443708,16263300757995304245,802540138755541104,9345453218121328423,2648191350671815179,17580328016024035954,16100260872657522589,7945251210114840569,4614698316058583559,5135416852028148404,1308637876745807646,14178219088586894103,5486581585831964980,6170402]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_93 : List (List Nat) := [[w30,w3,w2,w288,w46],[w3,w4,w2,w11,w468,w46],[w28,w3,w4,w2,w892,w46],[w3,w4,w2,w892,w468,w46],[w30,w311,w3,w2,w11,w46],[w623,w234,w30,w3,w2,w11,w46],[w623,w30,w3,w2,w11,w217,w46],[w623,w92,w30,w3,w2,w11,w46],[w623,w30,w3,w236,w2,w11,w46],[w3,w4,w2,w25,w888,w11,w46],[w623,w99,w4,w2,w11,w46],[w3,w53,w4,w2,w264,w11,w46],[w718,w3,w53,w4,w2,w11,w46],[w234,w3,w53,w4,w2,w11,w46],[w3,w53,w4,w2,w11,w217,w46],[w92,w3,w53,w4,w2,w11,w46],[w3,w53,w236,w4,w2,w11,w46],[w533,w30,w3,w4,w2,w11,w46],[w30,w3,w638,w4,w2,w11,w46],[w639,w30,w3,w4,w2,w11,w46],[w3,w53,w4,w2,w1043,w11,w46],[w533,w3,w53,w4,w2,w11,w46],[w533,w3,w4,w2,w11,w46],[w3,w638,w53,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_93 : LevelN true s12_T 6 s12_d_6_93 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 291 [10348694673771336162,16293479070374885855,144160398073994817,12899184001676432142,16080421620526746416,295725994199624441,18024929891058190,11646752371161301033,2166761605021442080,18300904643598481887,17796500667212492701,18005110582338125725,18005338112647994875,18005128174550097395,783382290277309949,17545916391698180883,2597133463735984029,11382604220634141196,2656880442836853378,16078645475576188463,17749390582089454858,2159206502400942253,2850969851242869271,17748118507110727863,6460378187433899186,12533520446029606393,13482428736323957440,12849702744141903136,5813579817633928448,16081521799537892283,795830573782381522,8078080090864047387,3074746544563097627,12534327750703926773,240]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_94 : List (List Nat) := [[w3,w53,w4,w2,w11,w584,w46],[w639,w3,w53,w4,w2,w11,w46],[w639,w3,w4,w2,w11,w46],[w895,w3,w53,w4,w2,w11,w46],[w3,w53,w4,w2,w11,w80,w46],[w34,w3,w53,w4,w2,w11,w46],[w338,w3,w53,w4,w2,w11,w46],[w3,w53,w4,w2,w25,w11,w46],[w28,w3,w53,w4,w2,w11,w46],[w30,w3,w4,w2,w388,w11,w46],[w30,w3,w4,w2,w11,w457,w46],[w30,w3,w4,w254,w2,w11,w46],[w101,w3,w4,w2,w264,w11,w46],[w101,w3,w4,w2,w11,w217,w46],[w101,w3,w236,w4,w2,w11,w46],[w3,w4,w2,w264,w11,w217,w46],[w92,w3,w4,w2,w264,w11,w46],[w30,w423,w3,w4,w2,w11,w46],[w30,w3,w2,w264,w11,w46,w1144],[w34,w30,w3,w4,w264,w11,w46],[w338,w30,w3,w4,w264,w11,w46],[w30,w3,w4,w2,w900,w11,w46],[w30,w3,w4,w2,w11,w807,w46],[w1145,w30,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_94 : LevelN true s12_T 6 s12_d_6_94 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 217 [17490582308115712735,1936391111564260941,5814348708052758704,795745668174676149,12533828785037670315,15194865514351110064,1959538589286719268,1936296592572866331,17321316889979122213,17373443753961512907,16096816683421936509,17444723243636995594,14677302595687534925,13189600384332848955,4302953164369001979,12640335250828091211,6139066046634893812,8121315792123857778,7052438439004884994,17999865116777860445,12788563637406112637,8868073786556936321,12766890065827389333,17487814499238600576,12114211842364094237,9462373669106621151,10050403835947484432,6003440501922772959,167]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_95 : List (List Nat) := [[w808,w30,w3,w4,w2,w11,w46],[w423,w3,w4,w2,w264,w11,w46],[w423,w3,w4,w2,w11,w46],[w34,w3,w4,w264,w11,w46],[w338,w3,w4,w264,w11,w46],[w3,w4,w2,w11,w807,w46],[w1145,w3,w4,w2,w11,w46],[w3,w4,w2,w264,w11,w46,w394],[w28,w3,w4,w2,w264,w11,w46],[w30,w3,w689,w4,w2,w11,w46],[w30,w3,w306,w2,w11,w46],[w30,w3,w4,w2,w11,w1105,w46],[w30,w3,w4,w2,w1146,w11,w46],[w718,w3,w4,w2,w11,w217,w46],[w30,w3,w691,w4,w2,w11,w46],[w30,w3,w2,w11,w391,w46],[w30,w3,w4,w2,w1128,w11,w46],[w234,w3,w4,w2,w11,w217,w46],[w234,w3,w4,w2,w217,w46],[w234,w30,w3,w4,w2,w80,w46],[w34,w234,w30,w3,w4,w2,w46],[w3,w236,w4,w2,w11,w217,w46],[w30,w668,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w217,w46,w817]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_95 : LevelN true s12_T 6 s12_d_6_95 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 302 [15108996431800360828,2464280095194200031,9807722266313732275,17619171474715450411,14967677773415767969,12803780881935102401,1950362038927953425,1228495311471717087,3651841138822155803,1881109469243448091,1982007263743570353,4212038688950651772,3582509836184286260,3842427525879044931,9735405287489084280,4691368842029218472,1662314381170307512,5796742808391776179,3844877700901339669,1014729468101921503,12534944253378630053,11769322484056273266,5861634155602868363,11921219474265166350,17702331478009992453,17699900771197223597,9588415623360393901,12533769575875867477,3089322737247379410,12683172230275660441,3129429697744776700,15154679257752717279,9075641482930487479,999034915053388]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_96 : List (List Nat) := [[w757,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w25,w217,w46],[w28,w30,w3,w4,w2,w217,w46],[w668,w3,w4,w2,w11,w217,w46],[w668,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w11,w217,w46],[w757,w3,w4,w2,w11,w217,w46],[w757,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w217,w46,w624],[w338,w3,w4,w2,w11,w217,w46],[w3,w4,w2,w25,w11,w217,w46],[w3,w4,w2,w25,w217,w46],[w500,w3,w4,w2,w11,w217,w46],[w28,w3,w4,w2,w217,w46],[w30,w3,w278,w4,w2,w11,w46],[w30,w278,w4,w2,w11,w46],[w30,w3,w189,w2,w11,w46],[w30,w3,w4,w2,w172,w11,w46],[w30,w3,w4,w172,w11,w46],[w92,w3,w236,w4,w2,w11,w46],[w92,w3,w236,w4,w2,w46],[w92,w30,w3,w4,w2,w80,w46],[w92,w34,w30,w3,w4,w2,w46],[w30,w3,w4,w669,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_96 : LevelN true s12_T 6 s12_d_6_96 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 289 [6476079239561480129,4973476779944275445,9449169836572684517,12682629911164754715,17454509037538113394,1988562993512395693,12804924370163441143,6851613984773424,6029750842484792209,17920791656869018335,2823185709387981213,18286267206343164895,18041666029630081901,8611918189818783245,16647339142107619072,16117247319975753040,11440795841459624305,5617404113142544196,5129024978277877238,16072885025930868021,10778149602975308570,11382121753259486709,816054371957663142,6501754585648422069,14100193547588942559,6341451683232299743,16094188172654130911,6509773719300103738,16093532863759310681,10641428722563832681,14311865171091054411,3341155114909823205,337203078771746783,4242118955530787551,15253111484582427420,12537206483364738993,5454050436772252609,4583573890827]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_97 : List (List Nat) := [[w30,w3,w236,w180,w2,w11,w46],[w30,w3,w4,w2,w811,w11,w46],[w30,w3,w236,w4,w2,w25,w46],[w28,w30,w3,w236,w4,w2,w46],[w3,w4,w669,w2,w11,w46],[w3,w4,w2,w811,w11,w46],[w28,w3,w236,w4,w2,w46],[w812,w3,w4,w2,w11,w80,w46],[w812,w3,w4,w2,w11,w46],[w30,w3,w265,w4,w2,w11,w46],[w3,w265,w4,w2,w11,w80,w46],[w3,w265,w4,w2,w11,w46],[w30,w118,w3,w4,w2,w11,w46],[w30,w3,w2,w11,w80,w720,w46],[w34,w30,w3,w4,w11,w80,w46],[w30,w3,w4,w2,w25,w80,w46],[w28,w30,w3,w4,w2,w80,w46],[w30,w3,w4,w2,w11,w55,w80],[w30,w3,w4,w2,w11,w55,w46],[w30,w3,w4,w2,w11,w55],[w320,w30,w3,w4,w2,w11,w80],[w320,w30,w3,w4,w2,w11],[w396,w30,w3,w4,w2,w11,w46],[w34,w428,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_97 : LevelN true s12_T 6 s12_d_6_97 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 315 [1984031027693406175,11276436568184654001,321168803625615169,13831925547561514160,794915139156587060,12919383679746486283,6000111852849248433,1191211660776336211,16097182237163716932,12533523606353606474,289720072677883956,16072075303825935232,612630322597288266,1980272898129507733,4704818994135878111,647847604920468243,12535974393525665269,4732703474936908724,17549275601565024735,12718174387273258157,10030716002483768968,12438371217991786254,16133211059952520075,17589616830863859530,11866410703471911341,6548006454677199327,13019327866132082161,16133211056281606111,14100190389866461482,1952078845226704753,6087483158320111387,18215335590050526035,1980401439980081581,9808262861706983195,4430963585959780219,3700515474237151199,18363391313144426875,2612989673664619949,17922270599601828930,2619651681742966141,14666002284989610805,767711]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_98 : List (List Nat) := [[w30,w428,w3,w4,w2,w11,w46],[w428,w3,w4,w2,w11,w46],[w34,w758,w3,w4,w2,w11,w46],[w758,w3,w4,w2,w11,w46],[w30,w3,w102,w4,w2,w11,w46],[w34,w30,w3,w115,w2,w11,w46],[w30,w3,w115,w2,w11,w46],[w397,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w98,w11,w46],[w34,w30,w3,w4,w2,w25,w46],[w28,w34,w30,w3,w4,w2,w46],[w30,w3,w4,w2,w267,w11,w46],[w268,w30,w3,w4,w2,w11,w46],[w30,w3,w401,w4,w2,w11,w46],[w338,w30,w3,w306,w2,w11,w46],[w30,w3,w4,w2,w11,w514,w46],[w30,w3,w4,w453,w2,w11,w46],[w30,w3,w4,w2,w11,w402,w46],[w30,w3,w2,w25,w11,w391,w46],[w486,w30,w3,w2,w25,w11,w46],[w30,w3,w4,w2,w11,w403,w46],[w28,w30,w3,w4,w2,w25,w11],[w30,w3,w4,w2,w25,w11,w394],[w30,w3,w4,w262,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_98 : LevelN true s12_T 6 s12_d_6_98 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 255 [16074264384352005616,13068002879391969511,8685130425158550576,10961184250360122079,8968265506576346748,13177474820145175263,6171530150864179388,9606528866836613899,16099442652880405880,3089270702589565970,7923157403167907680,17414133262170915035,3963740559344045,15411059615960266001,6548187326325216048,2197182336793391886,17703072906062408415,16070632234922406738,16964493205756452186,12537241667334974175,18352778572607647861,3820806063675997037,10230616291251325151,3651841746590693072,1276824238187617782,17453009450683292295,17536596795069281543,216805354547306560,10228754332796656475,16070940518044611857,4641768478824493080,13120]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_99 : List (List Nat) := [[w194,w30,w3,w4,w2,w11,w46],[w30,w1136,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w1005,w11,w46],[w500,w28,w30,w3,w4,w2,w11],[w28,w30,w99,w4,w2,w11,w46],[w30,w3,w99,w4,w2,w11,w46],[w30,w99,w4,w2,w11,w46],[w28,w30,w68,w4,w2,w11,w46],[w28,w30,w3,w189,w2,w11,w46],[w28,w30,w3,w607,w2,w11,w46],[w30,w3,w4,w2,w230,w11,w46],[w3,w2,w917,w11,w46,w394],[w28,w3,w2,w917,w11,w46],[w918,w3,w2,w11,w46,w394],[w28,w918,w3,w2,w11,w46],[w3,w4,w2,w98,w11,w46],[w28,w34,w3,w4,w2,w46],[w920,w3,w4,w2,w11,w46,w394],[w28,w920,w3,w4,w2,w11,w46],[w316,w3,w4,w11,w80,w46],[w316,w3,w4,w11,w46],[w3,w4,w22,w11,w55,w80,w46],[w320,w3,w4,w22,w11,w80,w46],[w919,w3,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_99 : LevelN true s12_T 6 s12_d_6_99 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 306 [14330221034689639105,10020993553472373761,9076848957080859701,2787149185725085520,1936310452084846071,656947961536845817,7701069935691723487,3089252887800183219,11068572017787624949,17642252747391986399,3019274284798266477,7700939810062595881,17819300565214473719,8551756708764291469,9704679312878683907,6660244412136797301,10575232769080221493,16072789708329615404,7700979481390811498,12134451373650342842,4255349052525597066,10857598213958639280,759563276606739200,17562177731495004430,1011492047201879725,16085462591128275209,5997399676998253930,36276977870621523,13793082061791108616,57143474864831667,434507143426183239,17906841114043246084,16221516327955142573,11852031262612987521,16075508649285261798,7700882969449141626,14]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_100 : List (List Nat) := [[w919,w3,w4,w2,w11,w46],[w28,w3,w4,w22,w2,w46,w394],[w28,w99,w4,w22,w2,w11,w46],[w99,w4,w22,w2,w11,w46],[w28,w3,w4,w2,w923,w11,w46],[w3,w4,w2,w923,w11,w46],[w3,w4,w2,w11,w55,w540,w46],[w320,w3,w4,w2,w11,w540,w46],[w3,w4,w2,w11,w80,w530,w46],[w538,w3,w4,w2,w11,w80,w46],[w3,w4,w474,w2,w11,w80,w46],[w508,w118,w3,w4,w11,w80,w46],[w3,w4,w2,w11,w80,w46,w537],[w3,w673,w4,w2,w11,w80,w46],[w118,w3,w4,w2,w11,w720,w46],[w119,w118,w3,w4,w2,w11,w46],[w34,w118,w3,w4,w11,w80,w46],[w118,w3,w4,w2,w25,w80,w46],[w28,w118,w3,w4,w2,w80,w46],[w118,w3,w4,w2,w11,w55,w46],[w118,w3,w4,w2,w11,w46,w558],[w320,w118,w3,w4,w2,w11,w46],[w396,w118,w3,w4,w2,w11,w46],[w118,w3,w4,w474,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_100 : LevelN true s12_T 6 s12_d_6_100 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 233 [9531927242115656715,11060850034540933248,7701015616076177452,12535341712881147801,898377909715990950,17994614644470565275,2454069784944035501,7470901923192797919,11041431259644692539,9223855940095923027,1953198435310503936,8503275877182241503,1836025105617733211,5183130740082828294,16105069175009307675,16102087813651982970,4663492923458210682,12879585610895848987,1542817907188752225,411700781589209823,8853934836584199850,16120544640526300606,16100222295316757626,17733833823943506693,10006817001524889773,12534744194147344225,16096170591459336151,3311094337269318538,4994500008722]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_101 : List (List Nat) := [[w3,w4,w474,w2,w11,w46],[w389,w118,w3,w4,w2,w11,w46],[w647,w118,w3,w4,w2,w11,w46],[w118,w3,w4,w2,w11,w46,w537],[w512,w118,w3,w4,w2,w11,w46],[w118,w3,w673,w4,w2,w11,w46],[w3,w673,w4,w2,w11,w46],[w118,w3,w4,w2,w25,w11,w46],[w118,w3,w4,w2,w25,w46],[w118,w3,w4,w2,w11,w46,w394],[w500,w118,w3,w4,w2,w11,w46],[w28,w118,w3,w4,w2,w11,w46],[w28,w118,w3,w4,w2,w46],[w648,w3,w4,w2,w11,w80,w46],[w3,w4,w2,w11,w55,w720,w46],[w320,w3,w4,w2,w11,w720,w46],[w3,w4,w2,w11,w80,w649,w46],[w722,w3,w4,w2,w11,w80,w46],[w119,w3,w4,w2,w25,w80,w46],[w119,w3,w4,w2,w11,w55,w46],[w320,w119,w3,w4,w2,w11,w46],[w3,w929,w4,w2,w11,w46],[w3,w4,w475,w2,w11,w46],[w119,w3,w4,w2,w25,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_101 : LevelN true s12_T 6 s12_d_6_101 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 306 [13620538779932605877,13958151339992073565,4924877441804054712,17030704535471435253,15518833166335323636,7043073323584490207,1778347580092624374,13307561147487652575,1251432845358358004,18197602689040276982,12688292970139159380,12732152994034168755,963871300809439088,13276038687050018827,625833969672162015,12836067375282255280,12904465889397439141,7382446825982701045,12535119433648081631,7433292254844679705,2515451670140525279,8600723747209779935,3311342250771319519,1982626267002714930,6727813522735018774,10050436288023813969,17463516227159005979,12916705747193324173,13092830540478673329,12535963193998925304,8254528102891764313,1536594539703820053,5814680921596053425,12534474557586354357,3312812788885832809,11073781428497987906,13083805711825156363,12804676630319795862,6174493433390396209,151162353]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_102 : List (List Nat) := [[w119,w3,w4,w2,w25,w46],[w500,w119,w3,w4,w2,w11,w46],[w28,w119,w3,w4,w2,w46],[w3,w4,w2,w11,w80,w46,w233],[w3,w4,w2,w98,w11,w80,w46],[w28,w34,w3,w4,w2,w80,w46],[w34,w3,w4,w2,w11,w55,w46],[w320,w34,w3,w4,w2,w11,w46],[w3,w102,w4,w11,w80,w46],[w28,w34,w3,w4,w80,w46],[w34,w3,w4,w11,w55,w80,w46],[w320,w34,w3,w4,w11,w80,w46],[w28,w3,w4,w2,w80,w46,w624],[w3,w4,w2,w267,w80,w46],[w268,w3,w4,w2,w80,w46],[w3,w4,w2,w11,w55,w46,w624],[w3,w4,w2,w11,w55,w624],[w3,w4,w2,w11,w403,w46],[w396,w3,w4,w2,w11,w46],[w3,w4,w2,w514,w80,w46],[w3,w4,w453,w2,w80,w46],[w3,w4,w2,w1005,w11,w46],[w28,w338,w3,w4,w2,w80,w46],[w338,w3,w4,w2,w11,w55,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_102 : LevelN true s12_T 6 s12_d_6_102 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 327 [16103465625069263583,16116829809387260570,1196123092933917594,8768393802780710227,16112957398153707671,9568370161843149529,5221953925499788164,3240812715901388827,576930102213734888,16104888325819182584,576789153833287850,3310253112647331316,8493624498210236098,16212412210530426510,9834022134273142886,6561315229130219264,6595311103355254656,1947443663746478148,9774015163888863339,16941142169329633051,9519273575595064091,13432930486613437211,13090520942822065841,12805335392718270897,123200141851297462,17560010699445745672,4562624757515361108,13092446862956501840,1983706386361122481,12533993748881442574,16070727697166950250,16068993120146032810,3833138467901127082,4648919916702080517,11145835866558972392,6260856160688]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_103 : List (List Nat) := [[w338,w3,w4,w2,w11,w55],[w320,w338,w3,w4,w2,w11],[w3,w4,w2,w11,w402,w80,w46],[w3,w4,w2,w11,w391,w80,w46],[w555,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w80,w46,w394],[w28,w3,w4,w2,w25,w80,w46],[w28,w3,w4,w2,w25,w80],[w3,w4,w2,w25,w11,w55,w46],[w3,w4,w2,w25,w402,w80,w46],[w3,w4,w2,w25,w391,w80,w46],[w3,w4,w2,w391,w80,w46],[w555,w3,w4,w2,w25,w46],[w555,w3,w4,w2,w80,w46],[w28,w3,w4,w2,w80,w46],[w3,w4,w2,w25,w55,w80,w46],[w320,w3,w4,w2,w25,w80,w46],[w737,w3,w4,w2,w11,w80,w46],[w194,w3,w4,w11,w80,w46],[w3,w4,w2,w11,w55,w46,w394],[w3,w4,w2,w11,w55,w394],[w3,w557,w4,w2,w11,w80,w46],[w3,w4,w180,w2,w11,w80,w46],[w3,w180,w2,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_103 : LevelN true s12_T 6 s12_d_6_103 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 316 [8839993352279235419,6564983477785598747,9819003073830029931,17483456731574641220,6534723955723393197,3508543851895369984,4935954580530824021,18062440514185104296,12534744047721364141,4947958405273377754,12535507045701649127,12533618335820060648,69997083640068810,15145036665001319135,17847777038612750203,12684539167720036781,12536605938854377655,729932759703355561,12141713978731179504,8681101348808097931,4287061463941793927,5182145603102507159,7041558854776827386,12806793959487529394,17415622363522472833,1979925161442740397,16347969661321626036,10923212263015923185,8127499724302020655,2421493100005259790,6510147584977645750,3037136849978100481,3147436406959413983,4300357797257676197,2755967711]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_104 : List (List Nat) := [[w3,w4,w2,w25,w80,w46],[w3,w4,w2,w11,w1147,w46],[w500,w28,w3,w4,w2,w80,w46],[w500,w3,w4,w2,w11,w55,w46],[w3,w99,w4,w2,w11,w80,w46],[w99,w4,w2,w11,w80,w46],[w3,w4,w230,w11,w80,w46],[w28,w3,w4,w2,w11,w55,w46],[w28,w3,w4,w2,w11,w55],[w320,w28,w3,w4,w2,w11],[w28,w3,w99,w4,w2,w80,w46],[w28,w99,w4,w2,w80,w46],[w28,w68,w4,w2,w80,w46],[w3,w4,w189,w2,w80,w46],[w28,w3,w4,w2,w230,w80,w46],[w28,w3,w4,w230,w80,w46],[w28,w3,w4,w984,w80,w46],[w28,w3,w4,w2,w935,w46],[w28,w3,w4,w2,w55,w80,w46],[w28,w3,w4,w2,w55,w80],[w320,w28,w3,w4,w2,w80,w46],[w320,w28,w3,w4,w2,w80],[w3,w4,w2,w11,w80,w477,w46],[w3,w4,w2,w11,w80,w913,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_104 : LevelN true s12_T 6 s12_d_6_104 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 401 [16179317590523094458,6560513984569831584,576602039634964603,16121389069820604424,13022966857348715450,16081841852812035975,9345983934948947987,13465523994914567271,12535527357694062071,8768762717620770715,16117166969952329486,16076580436878764986,1982067737586466234,12534001143145148600,12535130449625422827,6606207837888076779,8617492454539242999,17301434878958967579,8391577716815511085,5024573555454173049,2507288874339009607,4258907675143379833,11159773726928416242,16686882413534391796,12535764812408452017,12534112246320259034,13197560661239895852,6590562998148360083,8591626995739375931,11293189255950365298,11290683800435744526,13220729044138374926,8343726923968024190,8687082463282292592,8506876083141557083,13265231095302696434,16460790169183996030,8752548710879441024,8940735418290630686,12535499830140500703,5525341242044426060,16666887607773165476,1432019534549673872,16094631613595037181,1177604116427706234,213371]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_105 : List (List Nat) := [[w320,w3,w4,w2,w11,w55,w46],[w320,w3,w4,w2,w11,w80,w46],[w3,w4,w2,w11,w55,w46,w558],[w3,w4,w2,w11,w55,w558],[w396,w3,w4,w2,w11,w55,w46],[w396,w3,w4,w2,w11,w55],[w3,w4,w2,w11,w55,w477,w46],[w3,w4,w2,w11,w477,w46],[w647,w3,w4,w2,w11,w55,w46],[w3,w4,w2,w11,w55,w913,w46],[w3,w4,w2,w11,w913,w46],[w812,w3,w4,w2,w11,w55,w46],[w3,w4,w2,w11,w55,w80,w46],[w3,w4,w2,w11,w55,w403,w46],[w397,w3,w4,w2,w11,w55,w46],[w3,w4,w2,w11,w55,w961,w46],[w936,w3,w4,w2,w11,w80,w46],[w1148,w3,w4,w2,w11,w46],[w194,w3,w4,w2,w11,w46],[w268,w3,w4,w2,w11,w46],[w3,w560,w4,w2,w11,w80,w46],[w320,w3,w317,w2,w11,w80,w46],[w3,w4,w317,w2,w11,w80,w46],[w3,w317,w2,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_105 : LevelN true s12_T 6 s12_d_6_105 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 292 [12534673924005808863,5141712332465838924,1431893497555166235,16265061935927390654,12534004618438080417,8925199832487485372,14618433060467555039,985717732458409470,818277971016494619,6606268257296178971,1971182418966377951,16094510804667579055,13282051773066230901,1948663750854712193,16094676899820396299,1980232926546606357,9618375015140472075,17957315692853205893,5152344052061287053,16076473538652609307,8104327647739218346,2427915951377856539,12917461872051604191,1968674762940429137,4851837715172418677,12806304948698593156,9463523733599806577,13434836406959086363,1778343588043964849,12312610131356093282,15771402257221594623,10040969544153075187,4466412904267690005,16080293726696370722,10042265067315918042,17630149480859695285,12535972648886151853,16088120855469154298,1754]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_106 : List (List Nat) := [[w320,w3,w1149,w2,w11,w80,w46],[w320,w3,w4,w2,w935,w80,w46],[w3,w4,w2,w11,w55,w46],[w320,w396,w3,w4,w2,w11,w46],[w320,w396,w3,w4,w2,w11],[w3,w4,w317,w2,w11,w46],[w3,w317,w2,w11,w46],[w3,w137,w4,w2,w11,w80,w46],[w137,w4,w2,w11,w80,w46],[w3,w138,w2,w11,w80,w46],[w396,w3,w137,w4,w2,w11,w46],[w396,w137,w4,w2,w11,w46],[w3,w137,w4,w2,w11,w46],[w137,w4,w2,w11,w46],[w396,w941,w4,w2,w11,w46],[w396,w3,w138,w2,w11,w46],[w3,w4,w138,w2,w11,w46],[w3,w138,w2,w11,w46],[w396,w3,w129,w2,w11,w46],[w396,w3,w4,w230,w11,w46],[w3,w4,w2,w230,w11,w46],[w396,w3,w4,w2,w514,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_106 : LevelN true s12_T 6 s12_d_6_106 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 484 [12536131832457976287,12733283320240734509,13057403956717007029,8649164947047090103,10870246445918826935,18053679309481946615,4444485256029642157,13536377567056083577,16317352601158914273,13081647073853120689,1227260963737406296,6391140714079798320,5011203304523160287,3075387623441664798,1953220019088373732,16096344504712369631,12980463860982873802,12806450708437119411,1979925162114882449,16076474066893851359,2584814517094315994,6460194510221718485,13232058520128566555,17415895688123559409,12948097129932361133,17054552255492894192,12948340074157956891,10498367828708667824,14618433087104805599,13436247454437387772,1953220369090318769,17560121945593707067,800263093741638749,17967967281187878667,1953220374176939693,2404355449473694267,8821174100428513083,13422325553124211111,8825396360459787121,16924406117118720795,8133984621408924086,16076473699894254363,16086043247330066394,16076567409511741162,8657008216022842826,13084462197528679834,3682628763521604177,12807315217561391989,4445437609115102385,6437713499334411743,2002725018449066585,12533776006925482618,10500119300459404078,13194296411047440447,16110187008129873841,16076568298538514666,1948835563732844218,1992479125230140171,12720426237835523854,12535394488040518881,11515409144698]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_107 : List (List Nat) := [[w3,w4,w2,w11,w514,w46],[w28,w3,w4,w2,w11,w1150],[w3,w4,w2,w11,w942,w46,w394],[w3,w4,w2,w11,w942,w394],[w28,w3,w4,w2,w11,w942,w46],[w28,w3,w4,w2,w11,w942],[w943,w3,w4,w2,w25,w46,w394],[w943,w3,w4,w2,w25,w394],[w943,w194,w3,w4,w11,w46],[w943,w3,w180,w2,w11,w46],[w500,w943,w28,w3,w4,w2,w46],[w943,w99,w4,w2,w11,w46],[w943,w3,w4,w230,w11,w46],[w3,w102,w4,w115,w2,w11,w46],[w3,w102,w4,w2,w11,w46,w233],[w3,w102,w4,w2,w98,w11,w46],[w28,w34,w3,w102,w4,w2,w46],[w3,w102,w4,w480,w2,w11,w46],[w948,w3,w4,w2,w11,w46],[w3,w884,w4,w2,w11,w46],[w3,w102,w4,w2,w11,w46,w953],[w703,w3,w102,w4,w2,w11,w46],[w3,w102,w4,w2,w25,w46],[w3,w102,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_107 : LevelN true s12_T 6 s12_d_6_107 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 312 [12805199638914183882,8647060413092234369,3218023204588374146,9974042570318610568,8612985267668060187,755050572243536768,504612812702906887,12068142252967524983,2934702681098558235,13448954310671619467,12298764243113478664,12535669295398251231,8770645478127563486,4323083985516175886,12281793073292721015,6219870621289908283,17756688337037292299,13115520828656258989,13020951336707927539,13021229969102996404,12682333341234713782,12757302829615461712,6103854886330634416,792832523998284558,12804209499866182832,4512030359068281600,1129833636061469407,5422891263011828811,12685132381412065355,766939265681087988,7183488505559233600,4268017468292070111]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_108 : List (List Nat) := [[w28,w3,w102,w4,w2,w11,w46],[w28,w3,w102,w4,w2,w46],[w3,w4,w115,w2,w11,w46,w233],[w3,w4,w115,w2,w98,w11,w46],[w28,w34,w3,w4,w115,w2,w46],[w676,w3,w4,w2,w11,w46],[w3,w4,w478,w2,w11,w46],[w3,w4,w115,w2,w25,w46],[w3,w4,w115,w2,w11,w46,w394],[w28,w3,w4,w115,w2,w11,w46],[w28,w3,w4,w115,w2,w46],[w3,w482,w4,w2,w11,w46],[w3,w4,w1151,w2,w11,w46],[w3,w4,w2,w98,w11,w46,w233],[w34,w946,w3,w4,w2,w11,w46],[w34,w291,w3,w4,w2,w11,w46],[w28,w34,w3,w4,w2,w46,w233],[w291,w3,w4,w2,w11,w46],[w338,w3,w4,w2,w11,w233],[w3,w4,w2,w25,w233],[w1152,w4,w2,w11,w46],[w3,w4,w294,w2,w11,w46],[w3,w294,w2,w11,w46],[w34,w3,w4,w2,w64,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_108 : LevelN true s12_T 6 s12_d_6_108 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 412 [2369001345306262239,4287336617568236619,12840570807591172831,5741511728456135139,14730697911881216951,1176355699660611409,14330174041380020171,16072422066144744504,18004386288093350650,12804590260362517613,6627855286581540401,6547968239634308597,3687882923824885244,3474158496862112619,3675811524537398960,12535544023245059408,16103465612981502159,454762101809331546,13057086859720393792,6002327861308924,16073555908774266631,16069066880664252939,10380228552514385202,16103154478072248779,13668143687895135416,6000023909070647732,49733157646961461,815352422049975115,1969012776033910891,2597415158602019587,18077232348357593092,14634477209960038688,792774699489609439,3555337170095180578,17530362075947776,2180270389564310555,16149417744175636527,2180270389559565889,16149417745922595691,801836319014657601,3595031409830834178,16303088113502138805,2163165255187045893,17993056996908990948,13131199137936252845,3]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_109 : List (List Nat) := [[w34,w4,w2,w98,w64,w11,w46],[w34,w4,w2,w64,w11,w46],[w328,w34,w4,w2,w98,w11,w46],[w34,w3,w4,w2,w178,w11,w46],[w28,w34,w3,w4,w2,w98,w46],[w3,w4,w2,w98,w64,w11,w46],[w3,w4,w2,w64,w11,w46],[w4,w2,w98,w64,w11,w46],[w4,w2,w64,w11,w46],[w328,w4,w2,w98,w11,w46],[w703,w3,w4,w2,w98,w11,w46],[w3,w4,w2,w98,w178,w11,w46],[w3,w4,w2,w178,w11,w46],[w758,w3,w4,w2,w98,w11,w46],[w3,w4,w2,w98,w230,w11,w46],[w396,w3,w4,w2,w98,w11,w46],[w3,w4,w2,w98,w11,w46,w624],[w3,w4,w2,w98,w11,w624],[w338,w3,w4,w2,w98,w11,w46],[w338,w3,w4,w2,w98,w11],[w3,w4,w2,w98,w11,w46,w394],[w28,w3,w4,w2,w98,w11,w46],[w28,w34,w3,w4,w2,w46,w624],[w268,w34,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_109 : LevelN true s12_T 6 s12_d_6_109 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 321 [855573332613139423,11194993883857140149,16112578460903119583,16112543276382925093,10232115542078913898,855573545236732803,7256621279745014199,11952495223842884411,855625731195244026,6769160606665621640,16408235993095408424,12951934574768184818,3568503727363847097,794397570768799029,855504230955728907,13687478966950268410,16127599155842333616,17347295877025480203,13098090264469183455,12834097149650007491,16852290152991723001,12906154605778171334,12951678388560575987,13122327385141539769,3312881430760111609,13689176723966582607,12534331058446900208,10501816759726137302,11087795822163386155,16480397685941484386,12863933424067849713,16094942697681370611,14677721502104370488,4904904158835683813,2008389662131892993,11654746339604643517,1953413504996080821,17419346931575882168,13690550199867275467,12806096710809631680,12806137733597674997,16104901954745056753,12806015665796218923,1953163662449553854,9974131636188393904,17296147970663561243,297268220136202941,614383027240322139,1987284673754149808]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_110 : List (List Nat) := [[w34,w3,w4,w2,w514,w46],[w28,w34,w338,w3,w4,w2,w46],[w34,w3,w4,w2,w391,w46],[w3,w4,w2,w923,w11,w46,w394],[w34,w737,w3,w4,w2,w11,w46],[w34,w218,w3,w4,w2,w11,w46],[w28,w34,w3,w4,w2,w46,w394],[w28,w919,w3,w4,w2,w11,w46],[w28,w34,w99,w4,w2,w11,w46],[w34,w3,w99,w4,w2,w11,w46],[w34,w99,w4,w2,w11,w46],[w28,w34,w68,w4,w2,w11,w46],[w34,w3,w4,w189,w2,w11,w46],[w28,w34,w919,w3,w4,w2,w46],[w28,w919,w3,w4,w2,w46],[w34,w919,w3,w4,w2,w46],[w28,w34,w3,w99,w4,w2,w46],[w28,w34,w99,w4,w2,w46],[w692,w28,w34,w3,w4,w2,w46],[w28,w34,w68,w4,w2,w46],[w28,w34,w3,w4,w189,w2,w46],[w34,w3,w4,w189,w2,w46],[w92,w28,w34,w3,w4,w2,w46],[w28,w34,w3,w4,w2,w230,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_110 : LevelN true s12_T 6 s12_d_6_110 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 250 [9974068814569672219,3665667841916666958,3780097281079228,3161395527617798011,16085462752059766707,14634477317306525178,199332522571828729,16080585585363715904,4295068640235599610,18423655483183382002,2503423191061854619,11178934803118808987,12884634567548581787,3714899670218394489,8082943999290945976,3161389215844654848,16109285642200071673,1030246652356459307,13686487708013103504,17561719410039487616,17334264766920621997,13687481287510553277,17994611370706591698,16069052338792297149,16069896774984629477,7700922827871141738,13142132491915490239,16563976362515477684,15185567923548858237,17441279742332451807,14752379365334462653,18210732313614589111,9931472904291732061,4270465724056535177,3161319740580117471,16112956189945609726,4688171]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_111 : List (List Nat) := [[w396,w28,w34,w3,w4,w2,w46],[w4,w2,w329,w25,w11,w46],[w4,w2,w329,w11,w46,w394],[w500,w4,w2,w329,w11,w46],[w28,w4,w2,w329,w11,w46],[w3,w4,w2,w25,w11,w961,w46],[w3,w4,w2,w25,w961,w46],[w500,w3,w4,w2,w11,w961,w46],[w28,w3,w4,w2,w961,w46],[w28,w963,w3,w4,w2,w46],[w28,w338,w3,w4,w2,w11,w46],[w331,w3,w4,w11,w46],[w3,w4,w335,w25,w11,w403,w46],[w3,w4,w335,w11,w403,w46],[w28,w3,w4,w335,w2,w25,w11],[w3,w4,w335,w2,w25,w11,w394],[w3,w4,w335,w2,w25,w394],[w1153,w3,w4,w2,w11,w46],[w3,w180,w335,w2,w11,w46],[w3,w4,w2,w1154,w11,w46],[w500,w28,w3,w4,w335,w2,w11],[w28,w99,w4,w335,w2,w11,w46],[w99,w4,w335,w2,w11,w46],[w28,w3,w4,w335,w230,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_111 : LevelN true s12_T 6 s12_d_6_111 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 382 [14660270066453176136,1707404817954024159,4314311819938762363,16552517952175889289,3115329770414273056,3207275148204031474,3364438183259588134,9300544816138625294,17429593727195054731,16999823930725422013,4268152353541840744,13599944786225078886,13687182253765148350,9360645950579192531,16068974913162965000,8681100630214516539,9129840667386726535,21355845602744123,12684543092585483231,13765394855053282051,13686968263139400548,5467164055272415012,13686971835368218245,17705257947065540739,8897806073148969917,17906788994211863296,8596144350012933309,17963696761779502576,17602988605536526850,4625026109349022381,6138602145645379066,2485996347531478147,12962137898214367716,5497733559760969560,5340787609536552708,9260866697808622116,13687644334479377472,7434664389045378964,4315783223144791543,9172670264645274591,6862084770624523231,17992544475625668088,11178562739599259069,17560137156280425335,4315783238525093053,491959]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_112 : List (List Nat) := [[w3,w4,w335,w230,w11,w46],[w282,w3,w4,w2,w267,w11,w46],[w268,w282,w3,w4,w2,w11,w46],[w3,w830,w4,w2,w11,w46],[w3,w4,w2,w11,w483,w46],[w282,w3,w4,w2,w25,w11,w46],[w28,w282,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w391,w46,w624],[w974,w3,w4,w2,w11,w46],[w28,w99,w4,w2,w11,w46,w624],[w99,w4,w2,w11,w46,w624],[w3,w4,w189,w2,w11,w46,w624],[w28,w3,w4,w2,w969,w11,w46],[w3,w4,w2,w969,w11,w46],[w3,w4,w2,w11,w1155,w46,w624],[w3,w4,w2,w11,w1156,w46],[w3,w4,w2,w11,w1155,w46],[w3,w944,w4,w2,w11,w46],[w3,w4,w1157,w2,w11,w46],[w3,w972,w2,w25,w11,w46],[w28,w3,w972,w2,w11,w46],[w3,w290,w2,w25,w11,w46],[w28,w3,w290,w2,w11,w46],[w3,w4,w2,w25,w11,w935,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_112 : LevelN true s12_T 6 s12_d_6_112 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 421 [16990897878169545707,5839059517172898783,5778491025741121203,4903053654506732145,3918984279193924363,8122755597305444575,3761690252198797067,4915509384837182235,10228044626643865859,510357408318690655,5988294059896535263,9345453240936505867,16918653845058887240,3809801767591747136,16078582239530716192,2493627221674276699,9405132257629671975,6004158261803810884,4630926763378637691,13283283815205191912,1983049699259783089,8886277305333907896,12817426670771287307,217610417281723223,5984764533478070963,6920700068596135989,6446157765197236998,7683159670021167960,6595442167677772386,17430256285282002360,15401733231786505661,4940095539112928802,16999905291754232799,16312709287108107231,13306800900777128512,7574572181223074694,9482670285717757737,12747735790734575979,7595166]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_113 : List (List Nat) := [[w3,w4,w2,w25,w935,w46],[w28,w3,w4,w2,w292,w46],[w338,w331,w3,w4,w11,w46],[w973,w397,w338,w3,w4,w11,w46],[w973,w338,w3,w4,w11,w514,w46],[w973,w396,w338,w3,w4,w11,w46],[w973,w338,w3,w4,w453,w11,w46],[w3,w4,w2,w25,w969,w11,w46],[w973,w28,w3,w4,w2,w25,w11],[w28,w974,w3,w4,w2,w11,w46],[w973,w28,w99,w4,w2,w11,w46],[w973,w99,w4,w2,w11,w46],[w3,w401,w4,w306,w2,w11,w46],[w718,w3,w401,w4,w2,w11,w46],[w397,w3,w401,w4,w2,w11,w46],[w3,w401,w4,w2,w11,w514,w46],[w396,w3,w401,w4,w2,w11,w46],[w3,w401,w4,w453,w2,w11,w46],[w338,w484,w3,w4,w2,w11,w46],[w340,w338,w3,w4,w2,w11,w46],[w3,w401,w4,w1033,w2,w11,w46],[w484,w3,w401,w4,w2,w11,w46],[w484,w3,w4,w2,w11,w46],[w3,w976,w401,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_113 : LevelN true s12_T 6 s12_d_6_113 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 251 [1043453788247959078,8379580449988249524,485811472093835748,327258764316075554,9224509208648155662,7772956486927457896,9685136597501525490,16135015095107051294,13687402299754672747,5097500496071882358,6620080364391590879,7773077211914897307,14248821236791526443,16080784026869948281,3268451541388635243,12535525725385252754,4259877945224143611,1636745301079801330,3651841717947118949,11730305649982288310,16090066745854834535,17779646943140232811,8925861498828779702,1982071697271298993,12717003679754551478,17737354509256186806,6128092532589327149,1177410586536949003,8798744725274299147,4930075327455]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_114 : List (List Nat) := [[w3,w401,w4,w2,w11,w591,w46],[w340,w3,w401,w4,w2,w11,w46],[w340,w3,w4,w2,w11,w46],[w977,w3,w401,w4,w2,w11,w46],[w3,w401,w4,w2,w25,w11,w46],[w28,w3,w401,w4,w2,w11,w46],[w3,w4,w306,w2,w11,w514,w46],[w3,w4,w306,w453,w2,w11,w46],[w679,w3,w4,w2,w11,w46],[w485,w3,w4,w2,w11,w46],[w3,w4,w306,w2,w25,w11,w46],[w3,w4,w306,w2,w11,w46,w394],[w500,w3,w4,w306,w2,w11,w46],[w28,w3,w4,w306,w2,w11,w46],[w338,w3,w689,w4,w2,w11,w46],[w338,w3,w482,w4,w2,w11,w46],[w338,w3,w4,w11,w403,w46],[w397,w3,w4,w2,w514,w46],[w28,w338,w3,w4,w2,w514,w46],[w680,w3,w4,w2,w11,w46],[w1158,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w514,w46],[w28,w3,w4,w2,w514,w46],[w338,w3,w137,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_114 : LevelN true s12_T 6 s12_d_6_114 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 323 [17322661517975862778,17561517743431710541,12803930919085218644,4284993673454579889,13503970880387938679,9490784974282813538,8925973296542356447,16935653692637996903,12682509375367117393,8575735708039296342,13776320348651139936,826546729521425910,5988410037339682163,6317020044230079349,17911108537961806197,1536643714392326029,1663502790722261075,6997216163895572152,13266227621321896115,13688720870357033185,9223848881763851222,13437579221775616776,13689269528649276326,3322432425696369591,13189779042889594632,3198222002804514993,13282535153076780538,1055901698408003665,10230622810638901161,65054410445798143,824230986498383472,13688623163907432359,8421479546280515527,4463542977300771254,531426]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_115 : List (List Nat) := [[w338,w137,w4,w2,w11,w46],[w338,w3,w138,w2,w11,w46],[w338,w3,w4,w230,w11,w46],[w396,w3,w4,w453,w2,w46],[w338,w3,w4,w2,w562,w11,w46],[w338,w3,w4,w2,w174,w11,w46],[w338,w3,w2,w174,w11,w46],[w28,w338,w3,w4,w453,w2,w46],[w3,w4,w2,w562,w11,w46],[w3,w4,w2,w174,w11,w46],[w3,w2,w174,w11,w46],[w28,w3,w4,w453,w2,w46],[w338,w3,w4,w2,w11,w402,w46],[w338,w3,w4,w2,w11,w391,w46],[w338,w3,w4,w2,w1154,w11,w46],[w338,w218,w3,w4,w2,w11,w46],[w338,w3,w4,w180,w2,w11,w46],[w338,w3,w180,w2,w11,w46],[w28,w338,w99,w4,w2,w11,w46],[w338,w3,w99,w4,w2,w11,w46],[w338,w99,w4,w2,w11,w46],[w28,w338,w68,w4,w2,w11,w46],[w338,w3,w4,w189,w2,w11,w46],[w28,w338,w3,w4,w230,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_115 : LevelN true s12_T 6 s12_d_6_115 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 364 [13164500761632366363,1962192444024822673,1978977928553047007,1987584643313855455,2584815270289848078,9347532767110422975,2011717169585369528,1982067739920792543,12312575418463812142,17779642531238094521,6169988523633347403,16114363711555195787,1197382803827433851,12158046069226119178,13687542042273592287,16100843772983507606,13197199603035058315,6920637357792507188,13309637395295962692,16166331336273890128,13050171153753790643,4088688006503018502,327600955347151435,6367514519918299934,471716487188176779,759886439776955888,16081797335527820062,13689407809802598539,17300786807061983416,289356863360743613,1971030424431238050,13067921454924841297,17679476417375180088,16078495029165082813,13188701310922960267,13688683087318998889,1956799604716335768,12949031865195296262,13380365878526081665,12837809109088329619,16076089199265691513,2572183462094959259,17826263133416896103,16100844761142110397,7731909885579]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_116 : List (List Nat) := [[w28,w338,w3,w4,w984,w11,w46],[w3,w4,w2,w11,w402,w391,w46],[w486,w3,w4,w2,w11,w402,w46],[w3,w4,w2,w11,w402,w403,w46],[w28,w3,w4,w2,w11,w402,w46],[w3,w4,w2,w11,w402,w418,w46],[w1159,w3,w4,w2,w11,w402,w46],[w1160,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w402,w1048,w46],[w1161,w3,w4,w2,w11,w46],[w692,w3,w4,w2,w11,w402,w46],[w682,w3,w4,w2,w25,w11,w46],[w3,w4,w2,w11,w391,w403,w46],[w28,w3,w4,w2,w11,w391,w46],[w3,w4,w2,w25,w391,w46,w394],[w682,w3,w4,w2,w11,w391,w46],[w682,w3,w4,w2,w11,w46],[w903,w3,w4,w2,w11,w391,w46],[w903,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w391,w46,w394],[w3,w986,w4,w2,w25,w11,w46],[w486,w3,w4,w2,w25,w46,w394],[w487,w3,w4,w2,w25,w11,w46],[w838,w3,w4,w2,w25,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_116 : LevelN true s12_T 6 s12_d_6_116 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 245 [1454089951918153607,16082553441121582578,3621702393129870747,1955042409647647307,297431855999612939,11231754593161312002,813806399785339589,795738906238978816,13687764502706850640,6138599809241271145,12732151183028892083,8120686934863492016,17967074707258423984,13092063831512795581,17986215292089906865,13688417307573532000,773664619349401513,1953296356809565451,6770418508766393096,12117743675576291266,11231708456236742016,12696497628531175869,12535406001081070385,12353473522884000434,195074439677605172,16139139640893325484,11231702252250661035,410820084869494198,4036884149]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_117 : List (List Nat) := [[w28,w3,w4,w2,w11,w403,w46],[w3,w4,w2,w25,w403,w46,w394],[w487,w3,w4,w2,w11,w403,w46],[w487,w3,w4,w2,w11,w46],[w838,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w403,w46,w394],[w990,w3,w4,w2,w25,w46,w394],[w3,w4,w180,w2,w25,w46],[w3,w180,w2,w25,w46],[w3,w4,w2,w1005,w25,w46],[w28,w99,w4,w2,w25,w11,w46],[w3,w99,w4,w2,w25,w11,w46],[w99,w4,w2,w25,w11,w46],[w28,w68,w4,w2,w25,w11,w46],[w3,w4,w189,w2,w25,w11,w46],[w28,w3,w4,w2,w25,w394],[w28,w3,w99,w4,w2,w25,w11],[w28,w99,w4,w2,w25,w11],[w28,w68,w4,w2,w25,w11],[w28,w3,w4,w984,w2,w25,w11],[w28,w99,w4,w2,w11,w46],[w28,w3,w4,w2,w230,w11,w46],[w218,w3,w4,w2,w25,w11,w46],[w227,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_117 : LevelN true s12_T 6 s12_d_6_117 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 368 [4735682006484102111,17486315883526582384,3322261269343685293,6559633641998857555,17415901024134052744,17705265480435738941,15006913880893373,5887730120140032003,13278220294343275883,16301550682710361201,1145849076908945411,6783551611829609502,13689435075435708896,8516680137433178,306772998696345124,11231741861878301760,12733006261774162727,13380927919283519552,711458350195250361,11185563502745590202,7773077433338407647,10745071627479708202,17809203527465765343,5422514907521090562,12384751042485853042,11203119348758387575,5413901944744540059,17448272716774028473,547376329041410749,8767346812428268071,12535654166304334395,1978128809180211190,17965047961760040056,9463523733600305309,155902228677794587,1110664595341583426,16121389062541931593,4674917047923051498,16608]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_118 : List (List Nat) := [[w3,w4,w993,w2,w25,w11,w394],[w227,w3,w4,w2,w11,w394],[w227,w3,w4,w2,w11],[w218,w3,w4,w2,w25,w46],[w194,w3,w4,w2,w25,w46],[w227,w3,w4,w2,w25,w46],[w227,w3,w4,w2,w46],[w194,w218,w3,w4,w2,w11,w46],[w28,w218,w3,w4,w2,w46],[w3,w1162,w4,w2,w11,w46],[w3,w4,w2,w1163,w11,w46],[w3,w4,w999,w2,w11,w46,w394],[w28,w194,w3,w4,w2,w11,w46],[w28,w194,w3,w4,w2,w46],[w194,w3,w488,w4,w2,w11,w46],[w3,w488,w4,w2,w11,w46],[w3,w4,w999,w2,w11,w46],[w99,w4,w2,w11,w46,w394],[w3,w4,w2,w230,w11,w46,w394],[w28,w99,w4,w2,w46,w394],[w28,w3,w4,w2,w230,w46,w394],[w28,w3,w4,w984,w2,w46,w394],[w3,w1007,w180,w2,w11,w46],[w3,w4,w180,w2,w1005,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_118 : LevelN true s12_T 6 s12_d_6_118 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 428 [4759746257088280432,11838463546651592996,17954914791818392128,12658457050236312253,2757011258489945594,18062000796829952553,16842893764826882080,16082176088864496607,17604460853342368726,5340070630871311885,11796580138787818148,16081155742150747166,13686441620689038491,16080874257980841913,17429564195721905067,16094666552160238525,13688897635920770747,16455625291264155547,5579383750720708081,1987639488108754655,17961518876045410537,4941845029829500765,12805997927307814226,1955293637977273217,3844873273529273212,3706940899622298676,16105794432770089796,1958427981709950139,13537554857080614956,2470801355744993070,2450209295539420127,1955197415383516313,12922289862351728303,17494308105431856192,7733281725607796077,7735525195799115019,9532017424233481045,2453374155470519263,9060080413507201435,9817919474934903010,16080419962302703394,3388109612911832763,16133773981031063424,16180213600241983691,3765857218551946817,6391092436521402592,131]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_119 : List (List Nat) := [[w3,w180,w2,w1005,w11,w46],[w3,w180,w1164,w2,w11,w46],[w500,w3,w983,w180,w2,w11,w46],[w500,w991,w3,w180,w2,w11,w46],[w787,w3,w4,w180,w2,w11,w46],[w787,w3,w4,w2,w11,w46],[w330,w3,w4,w180,w2,w11,w46],[w330,w3,w4,w2,w11,w46],[w28,w3,w4,w180,w2,w11,w46],[w28,w3,w4,w180,w2,w46],[w3,w180,w412,w2,w11,w46],[w787,w3,w180,w2,w11,w46],[w3,w983,w180,w2,w11,w46],[w3,w180,w2,w730,w11,w46],[w330,w3,w180,w2,w11,w46],[w991,w3,w180,w2,w11,w46],[w28,w3,w180,w2,w11,w46],[w28,w3,w180,w2,w46],[w3,w1007,w2,w1005,w11,w46],[w28,w3,w1007,w2,w11,w46],[w500,w992,w3,w4,w2,w11,w46],[w489,w3,w4,w2,w1005,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_119 : LevelN true s12_T 6 s12_d_6_119 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 469 [11915220568212632546,16303063919365463557,136302103736506547,17405011463592215616,16743808008660397245,2306505731010948592,12830194635316208907,2541209085481261952,8781776822399128101,9849383533919804960,14690544888193266149,12745216841395319221,10023662858064123185,1992771829271057691,2867631245888199563,14402239708237878667,14690465391006162430,14690650441445531432,17059070015624232443,17717032694673826304,16077365745885736439,5931489492756986357,2158732553402662386,9015631433666601525,13450194773208089632,5918928415508061960,548861051399945506,12288932215457043170,13800682753529262165,11914939067934967992,13690252234515598426,5826495893742542666,10018908669971410522,3296065525634803012,11553293947705220063,12915754430933256714,13689438457922757978,16511811574829132484,16088072085865171120,17702488642452020198,9060664578491440573,12289071855215096290,18358887597664502923,12534567654919247773,3016249712580878542,14690651540957159182,15978205074262179323,6782668419238910943,13686962497620144612,7756291877788966733,4684042972189602723,3594451661576355860,10673567264414503833,13079415450754914624,151744746546183670]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_120 : List (List Nat) := [[w489,w3,w4,w2,w11,w46],[w992,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w1005,w11,w46],[w28,w3,w4,w2,w1005,w46],[w28,w227,w3,w4,w2,w11,w46],[w500,w28,w99,w4,w2,w11,w46],[w500,w99,w4,w2,w11,w46],[w500,w3,w4,w189,w2,w11,w46],[w28,w227,w3,w4,w2,w11],[w500,w28,w3,w99,w4,w2,w11],[w500,w28,w99,w4,w2,w11],[w500,w28,w68,w4,w2,w11],[w500,w28,w3,w4,w984,w2,w11],[w28,w227,w3,w4,w2,w46],[w500,w28,w99,w4,w2,w46],[w500,w490,w28,w3,w4,w2,w46],[w500,w28,w3,w4,w189,w2,w46],[w500,w92,w28,w3,w4,w2,w46],[w500,w28,w3,w607,w4,w2,w46],[w500,w1006,w28,w3,w4,w2,w46],[w500,w28,w3,w4,w2,w230,w46],[w500,w396,w28,w3,w4,w2,w46],[w500,w28,w3,w4,w984,w2,w46],[w490,w3,w99,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_120 : LevelN true s12_T 6 s12_d_6_120 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 284 [9800026306213392923,796611236689626240,9261655933116790123,16098888663817738308,1984031014703198699,17455598045415639835,16100014581818019517,13689242881001261035,299748718262091806,7907750212679032896,2453381990047718185,13689010465822723039,16328684122157216270,2814236621042952625,16996428923251217301,10938889394018237946,18019753225856919,11222616192611707871,16352216168119040441,2851472416845848432,16996566018495864638,2287250335199264927,13687560628506325474,18149347884992814927,17446955933825482231,16100014603561327805,13686716203312368635,16108458815031861023,3004712660512156123,17999725731860315103,17580891816380788669,18445581949174000829,17438164238519455677,16127845403514048717,16126473208168576507,14842980224605221644,16131258313091293760,16091587901128570091,16079553675478825211,13688052111563945740,13686578622085455775,3310885482577846110,5971661242928736005,49]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_121 : List (List Nat) := [[w3,w99,w4,w189,w2,w11,w46],[w92,w3,w99,w4,w2,w11,w46],[w3,w99,w607,w4,w2,w11,w46],[w3,w99,w4,w2,w230,w11,w46],[w396,w3,w99,w4,w2,w11,w46],[w28,w202,w3,w4,w2,w11,w46],[w28,w542,w3,w4,w2,w11,w46],[w490,w99,w4,w2,w11,w46],[w99,w4,w189,w2,w11,w46],[w92,w99,w4,w2,w11,w46],[w99,w607,w4,w2,w11,w46],[w1006,w99,w4,w2,w11,w46],[w28,w99,w4,w2,w230,w11,w46],[w99,w4,w2,w230,w11,w46],[w396,w99,w4,w2,w11,w46],[w28,w99,w4,w984,w2,w11,w46],[w99,w4,w984,w2,w11,w46],[w28,w99,w4,w184,w2,w11,w46],[w28,w202,w99,w4,w2,w11,w46],[w28,w1010,w99,w4,w2,w11,w46],[w28,w99,w4,w2,w185,w11,w46],[w28,w542,w99,w4,w2,w11,w46],[w28,w322,w99,w4,w2,w11,w46],[w28,w99,w4,w2,w46,w956]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_121 : LevelN true s12_T 6 s12_d_6_121 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 375 [16078707542960775922,16085644892670425458,927505513513352985,2508731436850264364,1955053436724520319,927568282576168971,10317173603841461759,16071995077492159455,2080519047108871075,5349696606015880881,8104546172929776443,8486918331686919391,10744708236670199611,3428959912933816668,16111479193649772834,10892302714803294570,2080519180256916009,17950467919527923191,1043459483767382477,11249111446475450847,2518324447184352735,13356717158485170444,17447201315143776659,7701042626719993981,10948758660404181394,14842433765693962135,8338260466857360130,2507925742553574898,13789442518588686092,7610510704536374777,3007995394861691367,7185382301406984631,5966699371952994679,16117166941664886263,7599592234157996986,3233438013794659295,12737726930706364312,14840405074471941043,8617985001095674274,13381235711873072027,4268136167279292969,18369021223427345375,4818783216634486673,18171144723703700989,16096373024381519674,900206315346722076,897255557061308615,16085559130721148731,4262389277349847242,11469788172619230431,8272536056834683079,278941968066690271,8246691022878526963,2460036263191822530]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_122 : List (List Nat) := [[w28,w152,w99,w4,w2,w11,w46],[w28,w620,w99,w4,w2,w11,w46],[w491,w3,w99,w4,w2,w11,w46],[w3,w99,w4,w184,w2,w11,w46],[w202,w3,w99,w4,w2,w11,w46],[w202,w3,w4,w2,w11,w46],[w916,w3,w99,w4,w2,w11,w46],[w3,w99,w4,w2,w185,w11,w46],[w542,w3,w99,w4,w2,w11,w46],[w542,w3,w4,w2,w11,w46],[w620,w3,w99,w4,w2,w11,w46],[w491,w99,w4,w2,w11,w46],[w99,w4,w184,w2,w11,w46],[w202,w99,w4,w2,w11,w46],[w916,w99,w4,w2,w11,w46],[w1010,w99,w4,w2,w11,w46],[w99,w4,w2,w185,w11,w46],[w542,w99,w4,w2,w11,w46],[w322,w99,w4,w2,w11,w46],[w99,w4,w2,w11,w46,w956],[w620,w99,w4,w2,w11,w46],[w28,w3,w4,w2,w596,w11,w46],[w692,w3,w4,w2,w230,w11,w46],[w490,w68,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_122 : LevelN true s12_T 6 s12_d_6_122 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 421 [8093776800829840162,17956763070386855762,3310748519932179405,4818635357433309079,14198551986456440319,16076540417114735099,815351028290770748,4464698655736413195,6632922287177055292,13694566186676908274,14841655471172125107,4890820332337553283,1969466881567076785,1970954716774075163,12803929140337777459,5616467786079776944,10397440137681124224,8584909119730983903,16844533510237528729,11330176624686503360,11808317269159468046,13793959091780177395,18427004849048529375,16415055449289348781,14843649827919797051,16078498140886195972,12839713944265930002,6110808880411102707,5539211370827806175,14839971159509530407,6672448847141009796,16127212126539603804,10644640411918769878,11120196278863847289,11066696656292208418,11808222060179679580,11202461852921191572,14840985628323029563,14840413334973332436,15807058207585483748,5539319746033342175,8912058843753233919,12798068188017322719,4295064077953775401,14840025835352488251,14841970798024318773,17993976558436278101,14840405707112763981,4287512554405421028,13284738588065759035,13381236526556353459,279112380336365427,16085490093131020721,4268106625389034332,10064970963125492959,10564070484920449851,2820051397194791202,13717084384003350286,1018862172263914393,12872377508663331995,13686482701269474163,10333922885376898714,12878372634375386737,650982140786]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_123 : List (List Nat) := [[w68,w4,w189,w2,w11,w46],[w92,w68,w4,w2,w11,w46],[w68,w607,w4,w2,w11,w46],[w28,w68,w4,w2,w230,w11,w46],[w68,w4,w2,w230,w11,w46],[w396,w68,w4,w2,w11,w46],[w28,w3,w349,w4,w2,w11,w46],[w28,w349,w4,w2,w11,w46],[w490,w3,w189,w2,w11,w46],[w3,w4,w189,w2,w230,w11,w46],[w906,w3,w4,w2,w11,w46],[w907,w3,w4,w2,w11,w46],[w28,w3,w278,w4,w2,w11,w46],[w28,w278,w4,w2,w11,w46],[w28,w3,w4,w2,w172,w11,w46],[w28,w3,w4,w172,w11,w46],[w28,w3,w4,w350,w11,w46],[w92,w3,w607,w2,w11,w46],[w92,w3,w4,w2,w230,w11,w46],[w28,w3,w4,w842,w2,w11,w46],[w28,w352,w4,w2,w11,w46],[w1006,w3,w4,w230,w11,w46],[w28,w325,w3,w4,w2,w11,w46],[w28,w1011,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_123 : LevelN true s12_T 6 s12_d_6_123 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 503 [17951225764486289695,16111473569792391569,11034547582345897834,18142637933955992354,14839480479208915405,13590671533803992854,4314301105744627644,12878372509915854706,16328197479943580562,10971014532429909648,16106752404840685047,4254545104580606379,17942461796913658635,16679536401303152333,7366589531811607473,14842025927402305355,1041377453583988534,17840793816974048091,5617971508907803949,12857988398311737255,12747183018951127218,17359067011328827258,14660743869439143869,7751067551791968487,9464626453722124521,12805998000318303130,4437546136578958209,7845018812707369193,12901417768585711094,3582390659653320529,1969510971197829915,8277459686822640042,8968038433136557177,845593765068273520,1041958270601237847,16103038784047417823,10506317443797775419,3582555345881427167,12740110983276257144,7845154887267130591,11594459082974123377,16668875516930379255,8871210812489911792,9302007226729698919,12949981662093477867,8218188673392809886,1040638764454377742,14661883977257508779,8744053900089781471,13433357197535666123,7226873199381885520,13265230705525310391,16967720302438938750,14841490419921842407,2572604383538503606,16085516330798156779,7733748045514287594,8553785733250080643,7]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_124 : List (List Nat) := [[w28,w3,w4,w2,w230,w46,w558],[w325,w3,w4,w2,w230,w11,w46],[w325,w3,w4,w2,w11,w46],[w1011,w3,w4,w2,w11,w46],[w28,w3,w137,w4,w2,w11,w46],[w28,w137,w4,w2,w11,w46],[w28,w3,w138,w2,w11,w46],[w28,w3,w129,w2,w11,w46],[w396,w3,w4,w984,w11,w46],[w28,w3,w2,w357,w11,w46],[w28,w358,w3,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_124 : LevelN true s12_T 6 s12_d_6_124 := levelStep_fast (nl := 3074) (nx := s12_x_5) (decHints s12_P 243 [16076473029151678443,12803930919101643242,3311474501893652657,17358807258696989493,12735471519975332781,3841921343718493014,12746712340549174648,8122285064202739569,865885161315595487,12804217077293071143,16103042082582171251,14841460894676710971,3949080554966409200,8795104224933811543,1042367669760722143,3233305041607003359,8158151182317172597,11594254945820008219,8750921646362850015,1689262730335283147,4277028198683765617,9425461086372097003,16971361869366091579,16081259971556481259,16999855713091434667,16076933645538937803,4293682600696741867,16828099707688135903,16072958638530927280,2572]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_d_6 : List (List Nat) := ((((((s12_d_6_0 ++ (s12_d_6_1 ++ s12_d_6_2)) ++ ((s12_d_6_3 ++ s12_d_6_4) ++ (s12_d_6_5 ++ s12_d_6_6))) ++ (((s12_d_6_7 ++ s12_d_6_8) ++ (s12_d_6_9 ++ s12_d_6_10)) ++ ((s12_d_6_11 ++ s12_d_6_12) ++ (s12_d_6_13 ++ s12_d_6_14)))) ++ ((((s12_d_6_15 ++ s12_d_6_16) ++ (s12_d_6_17 ++ s12_d_6_18)) ++ ((s12_d_6_19 ++ s12_d_6_20) ++ (s12_d_6_21 ++ s12_d_6_22))) ++ (((s12_d_6_23 ++ s12_d_6_24) ++ (s12_d_6_25 ++ s12_d_6_26)) ++ ((s12_d_6_27 ++ s12_d_6_28) ++ (s12_d_6_29 ++ s12_d_6_30))))) ++ ((((s12_d_6_31 ++ (s12_d_6_32 ++ s12_d_6_33)) ++ ((s12_d_6_34 ++ s12_d_6_35) ++ (s12_d_6_36 ++ s12_d_6_37))) ++ (((s12_d_6_38 ++ s12_d_6_39) ++ (s12_d_6_40 ++ s12_d_6_41)) ++ ((s12_d_6_42 ++ s12_d_6_43) ++ (s12_d_6_44 ++ s12_d_6_45)))) ++ ((((s12_d_6_46 ++ s12_d_6_47) ++ (s12_d_6_48 ++ s12_d_6_49)) ++ ((s12_d_6_50 ++ s12_d_6_51) ++ (s12_d_6_52 ++ s12_d_6_53))) ++ (((s12_d_6_54 ++ s12_d_6_55) ++ (s12_d_6_56 ++ s12_d_6_57)) ++ ((s12_d_6_58 ++ s12_d_6_59) ++ (s12_d_6_60 ++ s12_d_6_61)))))) ++ (((((s12_d_6_62 ++ (s12_d_6_63 ++ s12_d_6_64)) ++ ((s12_d_6_65 ++ s12_d_6_66) ++ (s12_d_6_67 ++ s12_d_6_68))) ++ (((s12_d_6_69 ++ s12_d_6_70) ++ (s12_d_6_71 ++ s12_d_6_72)) ++ ((s12_d_6_73 ++ s12_d_6_74) ++ (s12_d_6_75 ++ s12_d_6_76)))) ++ ((((s12_d_6_77 ++ s12_d_6_78) ++ (s12_d_6_79 ++ s12_d_6_80)) ++ ((s12_d_6_81 ++ s12_d_6_82) ++ (s12_d_6_83 ++ s12_d_6_84))) ++ (((s12_d_6_85 ++ s12_d_6_86) ++ (s12_d_6_87 ++ s12_d_6_88)) ++ ((s12_d_6_89 ++ s12_d_6_90) ++ (s12_d_6_91 ++ s12_d_6_92))))) ++ (((((s12_d_6_93 ++ s12_d_6_94) ++ (s12_d_6_95 ++ s12_d_6_96)) ++ ((s12_d_6_97 ++ s12_d_6_98) ++ (s12_d_6_99 ++ s12_d_6_100))) ++ (((s12_d_6_101 ++ s12_d_6_102) ++ (s12_d_6_103 ++ s12_d_6_104)) ++ ((s12_d_6_105 ++ s12_d_6_106) ++ (s12_d_6_107 ++ s12_d_6_108)))) ++ ((((s12_d_6_109 ++ s12_d_6_110) ++ (s12_d_6_111 ++ s12_d_6_112)) ++ ((s12_d_6_113 ++ s12_d_6_114) ++ (s12_d_6_115 ++ s12_d_6_116))) ++ (((s12_d_6_117 ++ s12_d_6_118) ++ (s12_d_6_119 ++ s12_d_6_120)) ++ ((s12_d_6_121 ++ s12_d_6_122) ++ (s12_d_6_123 ++ s12_d_6_124)))))))
set_option maxRecDepth 16384 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_0 (LevelN_append s12_l_6_1 s12_l_6_2)) (LevelN_append (LevelN_append s12_l_6_3 s12_l_6_4) (LevelN_append s12_l_6_5 s12_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_7 s12_l_6_8) (LevelN_append s12_l_6_9 s12_l_6_10)) (LevelN_append (LevelN_append s12_l_6_11 s12_l_6_12) (LevelN_append s12_l_6_13 s12_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_15 s12_l_6_16) (LevelN_append s12_l_6_17 s12_l_6_18)) (LevelN_append (LevelN_append s12_l_6_19 s12_l_6_20) (LevelN_append s12_l_6_21 s12_l_6_22))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_23 s12_l_6_24) (LevelN_append s12_l_6_25 s12_l_6_26)) (LevelN_append (LevelN_append s12_l_6_27 s12_l_6_28) (LevelN_append s12_l_6_29 s12_l_6_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_31 (LevelN_append s12_l_6_32 s12_l_6_33)) (LevelN_append (LevelN_append s12_l_6_34 s12_l_6_35) (LevelN_append s12_l_6_36 s12_l_6_37))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_38 s12_l_6_39) (LevelN_append s12_l_6_40 s12_l_6_41)) (LevelN_append (LevelN_append s12_l_6_42 s12_l_6_43) (LevelN_append s12_l_6_44 s12_l_6_45)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_46 s12_l_6_47) (LevelN_append s12_l_6_48 s12_l_6_49)) (LevelN_append (LevelN_append s12_l_6_50 s12_l_6_51) (LevelN_append s12_l_6_52 s12_l_6_53))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_54 s12_l_6_55) (LevelN_append s12_l_6_56 s12_l_6_57)) (LevelN_append (LevelN_append s12_l_6_58 s12_l_6_59) (LevelN_append s12_l_6_60 s12_l_6_61)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_62 (LevelN_append s12_l_6_63 s12_l_6_64)) (LevelN_append (LevelN_append s12_l_6_65 s12_l_6_66) (LevelN_append s12_l_6_67 s12_l_6_68))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_69 s12_l_6_70) (LevelN_append s12_l_6_71 s12_l_6_72)) (LevelN_append (LevelN_append s12_l_6_73 s12_l_6_74) (LevelN_append s12_l_6_75 s12_l_6_76)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_77 s12_l_6_78) (LevelN_append s12_l_6_79 s12_l_6_80)) (LevelN_append (LevelN_append s12_l_6_81 s12_l_6_82) (LevelN_append s12_l_6_83 s12_l_6_84))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_85 s12_l_6_86) (LevelN_append s12_l_6_87 s12_l_6_88)) (LevelN_append (LevelN_append s12_l_6_89 s12_l_6_90) (LevelN_append s12_l_6_91 s12_l_6_92))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_93 s12_l_6_94) (LevelN_append s12_l_6_95 s12_l_6_96)) (LevelN_append (LevelN_append s12_l_6_97 s12_l_6_98) (LevelN_append s12_l_6_99 s12_l_6_100))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_101 s12_l_6_102) (LevelN_append s12_l_6_103 s12_l_6_104)) (LevelN_append (LevelN_append s12_l_6_105 s12_l_6_106) (LevelN_append s12_l_6_107 s12_l_6_108)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_109 s12_l_6_110) (LevelN_append s12_l_6_111 s12_l_6_112)) (LevelN_append (LevelN_append s12_l_6_113 s12_l_6_114) (LevelN_append s12_l_6_115 s12_l_6_116))) (LevelN_append (LevelN_append (LevelN_append s12_l_6_117 s12_l_6_118) (LevelN_append s12_l_6_119 s12_l_6_120)) (LevelN_append (LevelN_append s12_l_6_121 s12_l_6_122) (LevelN_append s12_l_6_123 s12_l_6_124)))))))
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 2963 = s12_d_6.length := by decide +kernel
def s12_d_7_0 : List (List Nat) := [[w4,w1,w2,w11,w46,w36],[w3,w4,w1,w2,w11,w38,w46],[w3,w1,w2,w11,w38,w46],[w105,w3,w1,w2,w11,w46],[w124,w3,w4,w1,w2,w11,w46],[w3,w27,w1,w2,w11,w46],[w3,w4,w1,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelN true s12_T 7 s12_d_7_0 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 479 [2286534192309603851,1133572273475391728,2832548335979852331,18167331738718199602,17667486047500312401,5729695002560708533,4125035566841983529,5719888057044449855,7360684094195978090,2464023352477741599,12759510640735861823,143076560574155600,6004233863446090747,10950315327603466579,5815567667910365360,1591478615346691840,16120634587866461462,2287741821818906512,18424425498163736497,17658877717035875084,16138070616858001351,18415464473568415120,13065153284673964557,1104121738734465104,17395731842885111645,6240315584301555687,1004788761082519393,17325133296818778570,2302736679972077388,12746043710624317279,16427780565580706608,3106686863526790642,1284039065336621853,12744953415435561790,3155631338558532362,6880644677582565599,5949215872035788529,6128003880028516533,3702264605365522683,1228978242754310693,1517208609933345823,13897837762256569630,12465470162327363414,16221456453377863859,3013665654794525987,16405502880841085491,4106087550014068418,4774426645677268779,1004914936006033631,12829385420142949149,5850794738585832224,4399438361495020003,2620265892663856629,810846128674222660,17448863462860418085,3374349]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := [[w30,w3,w4,w1,w2,w11,w46],[w30,w3,w1,w2,w11,w46],[w3,w4,w1,w2,w73,w11,w46],[w3,w4,w2,w73,w11,w46],[w33,w3,w4,w1,w2,w11,w46],[w33,w3,w4,w2,w11,w46],[w3,w4,w40,w1,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelN true s12_T 7 s12_d_7_1 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 421 [3605988386994046219,12733202634899501234,15050847233330516320,3946067041528716858,1383183657244635442,17680235894886424350,13885263745938251592,6062040860569496822,1521669074590938821,3931522582325858134,2792913608221921598,1006430620445983730,18229040056551116654,16000723093867454687,18306553407404372546,17447912290193094897,6048634354934015704,7281868772567552998,17680866010817520751,1005821688156614413,2499231666800555407,7016164150936182373,17755317690299257134,17356778609102415430,17608776437375823964,11601800041409609485,7136810545252970799,10316450999286763019,134864082999046846,16596311214622051941,7413170254382163473,3125531101215616869,134949174542529210,3894318685763275625,5113334215924714342,11573999941877105078,1967230672743297456,71616697926163956,10439081283446271263,6922559492660878875,5413641186942253598,1020963286074215211,12732568138046159887,17488801923999674546,3121765921651553762,12903340018632931727,11724015380000888162,5960073551057117946,15185041858439936]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_2 : List (List Nat) := [[w3,w4,w40,w2,w11,w46],[w3,w4,w1,w2,w11,w416,w46],[w3,w4,w2,w11,w416,w46],[w372,w3,w4,w1,w2,w11,w46],[w372,w3,w4,w2,w11,w46],[w384,w3,w4,w1,w2,w11,w46],[w384,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_2 : LevelN true s12_T 7 s12_d_7_2 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 451 [793478715987929931,16177193805234719536,1117161780032894128,12731679448064787208,10439076063444400802,1005063376535756302,4891050896880861373,18078277801296654560,18425792767891213026,13069363860425014032,13898069235320354141,1287841889759124315,1869009647608096501,1287859504625556981,17303356789820088158,10761723091129143837,12907843262461980411,11519175910416028143,17833615224298770322,3411584598601847325,2159513264900143194,15830748615747428242,11516300179252540319,16074224463980633972,12704465652358074929,12732433380225889072,7112646021962476336,3139772215543868245,6857622154015584489,17946270514401108667,17491927262708146399,17821516892081970957,17489783988672132595,3101707122990879517,10427816190078530419,11492115185995217011,8034350539585293808,16137274825568886264,15182147511577710657,12813499404637794993,11470914061569331666,18284860338830022647,18149752570098830605,17513919791138075405,2158141076551890591,5949215900411230020,6221232363166588853,4746603190943896875,15879059952226278904,1005815461793120236,6124989664347279275,6503725091136156127,15284650070215705055,16437558651729796096,16077296100396007648,5466337828686131281,5432183121801960618,14216806317670849756,16081803331047120980,593]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_3 : List (List Nat) := [[w3,w4,w76,w1,w2,w11,w46],[w3,w4,w76,w2,w11,w46],[w3,w4,w1,w2,w11,w46,w463],[w3,w4,w2,w11,w46,w463],[w89,w3,w4,w1,w2,w11,w46],[w89,w3,w4,w2,w11,w46],[w101,w3,w4,w1,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_3 : LevelN true s12_T 7 s12_d_7_3 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 423 [3101628512942629554,4551910029147681547,12901461302637724663,12799476213271890720,3305888202580382386,2157987468154893890,8002318973610699589,11825875041238371627,17893328702689857317,2500108203906274589,11316177749497031435,3013643903617016619,12910585559739857362,13411965066272776370,17488217186629762258,15050786648010767117,14203781664000479013,196132808810476111,17901575375591199199,15476710140479014429,3229751496624446972,7052395544260779506,5931489791418949413,17506092982034377650,6608683161405677397,6427163708289406319,7090568321927565093,7052393569628742111,13095161170747506218,11095660484220009307,16089125371958226875,7052425971435982177,3509203719356026446,2263571950534189234,17447351637540742699,12838405892518913821,12817939371489550114,1004955976011338994,3158416110527654894,4909684584506790367,812180511013330725,4661423815269823540,1028634768704750603,5220199145795764296,16473640653127807006,3158416137102764834,15921320329145925215,8205511218209740020,2481321064007691851,8205372005434745902,7805391450424860510,6980335798490089157,2044564823534859600,6170808853437217013,5124518387252066927]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_4 : List (List Nat) := [[w101,w3,w4,w2,w11,w46],[w3,w4,w1,w2,w11,w80,w46],[w34,w3,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w11,w46,w624],[w338,w3,w4,w1,w2,w11,w46],[w3,w4,w1,w2,w25,w11,w46],[w3,w4,w1,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_4 : LevelN true s12_T 7 s12_d_7_4 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 489 [16106295201961729900,6349146340695339393,17316152009035357680,3015249971544872989,7793129974973754405,14203317220299317026,5918228027548782417,2458026352520060700,7232537563313504735,13117684653481877774,7660561522279702368,3544639261911085358,16077430518162780465,2157981196752424928,12878657878781714424,17478996927771380209,9358382297883022877,7174761300119981670,7574480155172216310,17764763124848779042,12186163395495893277,16069600153798516209,10511125611146075281,1036832730368570046,7356085624772897695,11592238989779561295,10384727381566754328,2158668838189735414,13194978938064859156,3034852631427115679,13125285233499021791,16594108703841848160,2391746968227024369,18095990692118897119,2783751384804371049,2370716522895393348,7393254664183078694,13144777918349696779,2135233012418162864,11664252794771190577,2160372474408197982,16121186965727947531,3342710921806869169,3238904463378768225,2158244192064409361,7530545535998884404,13238824693884724834,13886200598662871488,6566983503314534585,17544649718735262555,17325133360641837853,13449353154973810556,12330285897161376437,1010437021051772715,2158525846211535327,4919652559783845700,18131331235541778911,16941963603796248861,16351195798118194956,16288148426858861200,3616990143928517312,1161351188631725362,10745008679913853407,16078609625403235826,3178963355696374209,1022231212780811814,57868]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_5 : List (List Nat) := [[w500,w3,w4,w1,w2,w11,w46],[w28,w3,w4,w1,w2,w11,w46],[w3,w4,w2,w11,w492,w46],[w3,w494,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w1037],[w3,w122,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_5 : LevelN true s12_T 7 s12_d_7_5 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 348 [2471383234211684875,3107519781773778995,11251724432661987807,945237719098372834,10064009295843786509,1019012006040001008,17350612203130634719,13969896711201270813,17489510553421304635,17689789551452741510,17729860236463955716,12817000892744015133,13892673293123135950,18122268550722519792,2093605171127308124,1058928512179551631,955290320444137951,17753717106336223711,6901517889239381129,16941965249800117748,9201383033507945970,12733922932836775931,5634197623038424047,4474341727344447967,16101725324489650403,8033610256219076049,779649902456992893,2166762485066874891,4450890984227658752,3321423076287251211,13627312893444755000,2158034003601589475,4768821494854968269,807496948435182603,1769373913064550579,4624719431145166862,13885176264108490766,2166762950550562502,12928746478103176898,15122949978777660976,16275760692284481295,2159162719023734258,2158879946403406670,40002397176537710]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_6 : List (List Nat) := [[w501,w3,w2,w11,w38,w46],[w30,w501,w3,w2,w11,w46],[w501,w3,w4,w2,w25,w11,w46],[w501,w3,w4,w2,w11,w46,w394],[w500,w501,w3,w4,w2,w11,w46],[w28,w501,w3,w4,w2,w11,w46],[w4,w2,w54,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_6 : LevelN true s12_T 7 s12_d_7_6 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 431 [2158121827551148851,11507226248534483870,1364503523160473529,3594407902008710734,18004861316446985998,790679831097372189,7812631699123019257,16086609336626188466,3395135429624591601,3328498139328410079,2441248090287690207,10312669068970607212,12299939482982014754,2160304914229638586,2160233450269488063,13452263883969519421,17717688335890243402,836556460567719453,14924360388419718812,5758409278355092143,7739073735481682611,1020507460624087931,2532221490203236297,10587714176661275683,3614581568476154658,7737870194397753906,16108007181523684905,3508903013685264386,2789473240595953842,13450194774185388838,12746350266170859272,10055168574099676968,10607992656803783135,3718515200591146489,795898191369259275,10859923565861311289,13387954986809004582,15122816479665289486,907802055456801948,2157481430424851385,206917516597705119,207089778500243044,206922296050187189,7353827886697163703,7523829285860737759,8029687697769457678,6194286120480890702,2311155187742278367,60315217394]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_7 : List (List Nat) := [[w21,w3,w4,w54,w11,w46],[w3,w4,w2,w54,w11,w38,w46],[w124,w3,w4,w2,w54,w11,w46],[w3,w4,w2,w54,w11,w46,w528],[w30,w3,w4,w2,w54,w11,w46],[w3,w4,w54,w11,w80,w46],[w338,w3,w4,w54,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_7 : LevelN true s12_T 7 s12_d_7_7 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 441 [819910266364977334,2390832031189755414,16577330104064931297,17370918210886446579,5400632139508474170,2285597562657284582,18424436841175448334,18019811344592359469,1359834311965217735,9303050206045141785,9157981611515543937,7651424137732192000,16130488886705986405,2512745955594187042,3310749507775507955,16076304347182140258,3310632148486133538,16078590737305940098,15879742798709201186,12655573318818272017,12321197466296389144,801836587957688751,16078168574085116178,3310735167833840674,4808436132368822226,16078332557596698148,17343662550170116146,13170428783555781421,1527528537928573104,3310627530706671745,11988688721956418931,1015211085079114367,16077312763761724946,3546460487744042258,3310724146837663217,17545749330419192211,4901620621275760141,805687933405049567,3311955740752654566,11651144248506771088,2512752066857867439,13117684229535358748,16114134683895248480,16074523521827340082,17416619185369117250,17729376795471074349,6994572567888586474,9196826186995877387,9360184863085162932,9157197517991175694,2189961551804504592,16445994]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_8 : List (List Nat) := [[w3,w4,w2,w11,w540,w46],[w508,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w1040],[w534,w3,w4,w2,w11,w46],[w3,w4,w2,w54,w25,w11,w46],[w3,w4,w2,w54,w11,w46,w394],[w500,w3,w4,w2,w54,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_8 : LevelN true s12_T 7 s12_d_7_8 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 356 [11130547414085008358,11187750247258583475,5648128827679808175,16133070306843831802,1526144245636661058,5971494955326435764,16159161884076084739,17647063751658384880,3312040938068379210,6137828912377390787,12764010180367093734,7290751862606849190,17582303650622359270,3582196985998243117,7164016383528984427,4967956729068264290,2512908426288227850,6804150545963263666,13446801407129547306,14558906951109945792,12298105424909098921,11755203863549702491,1984555072400504866,13116353185984995242,11592295584799842209,3045659306433457658,3180316366492798114,16110975846049778466,2451697560816750849,1982290281436824287,2748394272315551218,11701160117746943014,2381034258872451298,2887126520935178975,12854971541441666843,16330727486967393777,2367390071174374050,11592903297886988962,2]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_9 : List (List Nat) := [[w28,w3,w4,w2,w54,w11,w46],[w3,w4,w2,w11,w544,w46],[w3,w547,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w549],[w3,w134,w4,w2,w11,w46],[w135,w3,w4,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_9 : LevelN true s12_T 7 s12_d_7_9 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 296 [902459287494909707,2512892241157753612,17418343219187956502,17418624695421920301,2478733812213204525,868327268892590762,1367265996245616223,17560143729777308601,18082202858658141229,3310211139591173040,7107431534365522773,6967321559776225310,4472934330985998398,3312089710163178728,16104699504537821142,17614267395091591282,16576453298005227309,16226889891365937328,16720470335895418930,2199290295378775552,17501092056054358401,10260299524541409069,4098590698380518923,828864954706768097,5148422782635258088,13118572791529999936,1722097459364826720,3310342435812617747,3313368255769211031,5656757724352012231,3419040427326474209,7964202628482630367,16579546727945468032,1048741877554503861,17690947787366302431,16107174608366430253,3313385847972034946,255284224384968]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_10 : List (List Nat) := [[w338,w135,w3,w4,w11,w46],[w135,w3,w4,w2,w25,w11,w46],[w135,w3,w4,w2,w11,w46,w394],[w500,w135,w3,w4,w2,w11,w46],[w28,w135,w3,w4,w2,w11,w46],[w171,w4,w2,w11,w568,w46],[w3,w4,w2,w10,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_10 : LevelN true s12_T 7 s12_d_7_10 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 421 [16086313270973786152,3310588687723396994,7127009280020111145,6780422222795786216,12369797380397372127,3311755446081772411,1010416394670628713,6583108365531144027,3038179014029368064,1708466151664238778,17911624252103569787,9430356593380727085,2635413984719154675,17450202667864894962,155704575660960045,17811158372351877239,14438297173974329384,14033791623895368231,9377274540024664599,10583416440703713922,17920535404634443307,16078426298948577581,3312593310684688274,9376705028578943498,17303426301367065640,11684785238886315565,2173187493418732322,16949910693004616415,10282970155247248095,14313247809882419384,10282223497282367680,10269016302818295480,14668451283708600098,13188560576600746475,8277421221141995278,14634497500151540551,1066204182369710604,1075102667065450475,3039352131979416287,7052722827224817154,9956888780153423530,12008415224682655225,5452220820049759142,13117715378619489271,3310399259822136928,11736117799296241626,5857793843722094958,18420530940480692983,16076493831071015440,3311468297864475314,112385883]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_11 : List (List Nat) := [[w21,w3,w4,w2,w11,w568,w46],[w3,w784,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w568,w38,w46],[w105,w3,w4,w2,w11,w568,w46],[w124,w3,w4,w2,w11,w568,w46],[w3,w1055,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w568,w416,w46],[w577,w3,w4,w2,w11,w568,w46],[w580,w3,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_11 : LevelN true s12_T 7 s12_d_7_11 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 481 [6967269180041029899,12889153945090852502,16078582613200680760,4149620012437367474,9693586343617075513,18004034471752556438,13020111011187387181,432643974764236288,16181647724210145550,10716606727296989488,8120236904011512139,3310641466269808395,16101834553885235674,14042069443976102594,16097949079817885460,14041975662883862210,815362318554827640,17846689964862862135,14041974533110545453,8534619673846658940,825130680610130743,196220890268182283,8319003315758108167,8213490371849484179,2102608237029717681,7422126321501548023,40568134952683017,11646600364836859401,813756891062309008,17759827143108039856,3016454078674790672,3806350347866025458,10716679910603692343,16104793081408108875,3023981663797875138,15194995451816180089,15194995415346276198,17514069947483758200,14784745543619292461,1110555959532287778,16079961420648117873,13822356416124890578,3312282314357935730,17831634874015807758,5633430555341565485,12710487902269771959,13351926206599594160,10565292544269946516,5447468346042625527,155948217]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_12 : List (List Nat) := [[w580,w3,w4,w2,w11,w46],[w3,w27,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w568,w46,w528],[w623,w3,w4,w2,w11,w568,w46],[w30,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w568,w80,w46],[w34,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w11,w568,w540,w46],[w570,w3,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_12 : LevelN true s12_T 7 s12_d_7_12 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 509 [12871095015645679797,11503001958229186655,16347877053356020568,6756973816608740502,13372521846264872393,17696214815665407156,13084529134010969133,16140212967782529428,16110705924757567970,10429460287069404130,7073357942612416779,16102964822958051599,7826942652392619490,10633905789717090575,18315561507587461673,11736114724349095417,3833138468010254120,6120861321287230101,3310710747036513830,6858407131518272063,16079172575358299634,10317168902517565426,7066418922456746786,2571324421643433760,3312717637345998627,2964093766791783119,14321642820939985297,444728207797788854,17234702803286052983,17434197652090359,7793134774234898251,3312858081391160818,14042008331358494698,16347849559796217151,278963138413630769,4464197387752960546,4464316542053769040,3344489932008584320,4465143890552336480,64905793030428592,16575146850960042088,12746888442786364913,4465284112328297312,13141705069344716784,145212539353161472,3312784966582146015,7351645995863576652,16090008235801471080,8534574530473276435,7599711635191881590,7007023666896762670,8652505011636373095,17945549339533841375,16576355388216811837,7651170550041168768,7443160925826627946,13924554672101848846,63399991113408331]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_13 : List (List Nat) := [[w570,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w568,w46,w624],[w338,w3,w4,w2,w11,w568,w46],[w3,w4,w2,w25,w11,w568,w46],[w3,w4,w2,w25,w568,w46],[w3,w4,w2,w11,w568,w46,w394],[w500,w3,w4,w2,w11,w568,w46],[w28,w3,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_13 : LevelN true s12_T 7 s12_d_7_13 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 449 [4464953009317503158,2519261238259555313,4463551431211444326,2467396568763064066,7832567914491487199,7734077740627537402,11882396039222789087,7079089420429960159,819860096852370399,12834680054763118774,7535153236832824817,4463632544560193128,12845439470235222690,17470661715042754340,4465613038420415037,5411927556487299042,233615375486428127,4464387966978291483,3310490911139751459,3692373240302823582,3737781340053189599,16086297178178629814,949688612293744435,4464839281921094832,11867085968071722627,9042865234512475,16088066933365748703,703296194995825459,17704180228658711307,3737712528048724781,11501399552336018940,3313209924551323124,13705543295061402366,6616964287432706821,3692373513263636299,12739051531311902946,1009372510224131108,10395397702209810955,5926164757062261111,2819288697474512422,802839485952763660,54730064067305650,16083548270259871920,4890739062535619651,9179045354800646,11868314008229187074,8120627991157017227,8750688378007314188,795745317550284649,144127331840521252,11058465785388138690,8641054452254751095,4465657538421335007,11834889465706447523,33088730228]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_14 : List (List Nat) := [[w28,w3,w4,w2,w568,w46],[w3,w4,w2,w11,w140,w568,w46],[w3,w4,w2,w11,w140,w46],[w3,w4,w2,w11,w568,w46,w956],[w3,w4,w2,w11,w46,w956],[w141,w3,w4,w2,w11,w568,w46],[w141,w3,w4,w2,w11,w46],[w692,w3,w4,w2,w11,w568,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_14 : LevelN true s12_T 7 s12_d_7_14 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 447 [796054957943996594,802687280802666391,17956941377779300162,13982596163759285053,12889181061261422816,13703883552926022546,16442069648452481577,17447990746069155319,4824549263090336573,813784506539785714,10471959376266529611,5421821556703578955,2683571777480028895,12703347715857495222,8408819403315001796,16663933539789848055,16088333375509880608,3009139204209517907,12732410942653248075,12889121384711332356,17997192575683603955,16097340558255267117,7939270769995806547,278984526487679711,13095909024018218486,6603752569672008884,3737743990015784120,2643808703115625653,11834889465701221343,8134077437235712991,10914759836010921842,7092346838676443689,16079834356699059167,13821020325959443283,10577067860683796033,6043622953490205047,16465974156483588812,2179958706756514944,4467100098212069899,1602707549083738869,14173562509927850082,2506866671571643945,17459134339837255499,2643850561128726589,17470661561090516766,3750161768013637181,3595075634438856516,4631967907941664835,16289027563236405428,12889035102076153338,18069250168413957621,5444920062912441645,4890766553837929439,17768837380324771659,2820580764534924861,1431994304355201223,17605661074596426286,42047502439741]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_15 : List (List Nat) := [[w692,w3,w4,w2,w11,w46],[w171,w3,w4,w151,w2,w11,w46],[w3,w4,w151,w2,w11,w46],[w171,w609,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w611,w11,w46],[w3,w4,w2,w611,w11,w46],[w620,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w46,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_15 : LevelN true s12_T 7 s12_d_7_15 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 473 [4000953423311920908,16106905285810339321,2898986615848172131,14023177064305385230,16288436973940255008,2996997373876690833,13048018248616918514,8226726178858070563,4463125231241662384,16072612454819803334,1130614272322158179,765629251341717424,2827681621023866352,13134534983127267942,8349429992264871936,17272988334367694598,18087564070696472752,1079605236038873339,4464414630136885472,8349475798332212647,8349633882952649819,16138435952780466317,599686694601355395,17547113811558544651,4464551038296606781,4466920862083051624,4464121703242390408,5480181318740209848,482182048722751739,13800118936628301313,51415775066575312,2097843163084669104,47882740291349248,433352575187935052,16574936468222141407,6430560040317380224,10655347420960263014,12709272033249872998,13765853183856391776,16095408431158759012,16662739949242444435,14501011053602059035,10655353824173535339,7521208078669579886,1948437956697983848,17305712626442583540,17700236171518360125,8808460537772927549,9286574430270533856,11252852534758392544,12275451124071408096,11808194862567776347,16069457041472298507,329852451163147619,2450521199321931820,800499581030540255,16078497378572640434,50135575804128931,3254824971]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_16 : List (List Nat) := [[w3,w4,w2,w11,w46,w150],[w1165,w3,w4,w2,w11,w46],[w171,w3,w152,w4,w2,w11,w46],[w3,w152,w4,w2,w11,w46],[w171,w4,w2,w11,w46,w36],[w171,w3,w4,w2,w10,w11,w46],[w21,w171,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_16 : LevelN true s12_T 7 s12_d_7_16 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 469 [16432300431803287010,12961353396568342704,4623857550740095680,16087717975599330271,17502117100018140339,8880522874671360829,4903083745122206720,17294669390692499632,9237760287688330045,16303840445164371440,2161968205388848645,865867614018994660,1117982385416111136,12745225291916743647,13888173124404244672,15798047775846875312,18103895185804932063,795737088065958879,17348955380839612608,867823370268974141,13885308201760710412,54619480315928800,874758115388686860,16094807283480785090,4464901076469806787,12411350767766844300,794950386845467615,16085465890200226882,17023026306419129539,2107104993450378207,4463134567000432418,16079490999926143821,12736181947328231123,7131934292736097785,12195174480957510623,2720063184578768795,16950983521477632991,17445804058395001823,16113103197360327997,13167749033006950499,4465809223205076473,2453967015944069869,2781925925676245983,11190950251475123702,16419963978750747615,4463660909260044727,1012111714686328734,7508527072754901866,11551987297505316998,14717195110005237265,7697741820077323787,7846361183367883278,16014231424475376138,46060664841216771,6967269215222852107,11597858805226538662,9670260460170299958,810078826216254056,15267034103063264762,7058230561389061739,49536938]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_17 : List (List Nat) := [[w171,w3,w4,w2,w11,w38,w46],[w105,w171,w3,w4,w2,w11,w46],[w171,w3,w27,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w46,w528],[w623,w171,w3,w4,w2,w11,w46],[w30,w171,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w11,w80,w46],[w171,w3,w4,w2,w11,w46,w624]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_17 : LevelN true s12_T 7 s12_d_7_17 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 480 [14501011567427137648,4463099388183502864,18086733162938757147,18144226642136903856,16091148098382594218,7490576210523452915,5479178563179379306,4463678507107433968,50051765377191119,17572801980915952224,482220375014573837,16123976293617176065,11663711564735709649,16073052260510223370,17636101497463349235,4463317146360877133,1383947363611003911,11808343931020733291,4463282594405146445,5617336533411684109,10561520143804730144,16070719658904179679,16090495518563943172,4633628706311816435,1393075228798944479,163271024526070751,16079544875464540674,12829381123375048452,2496724991310187552,10398233747545661472,12704085022712464162,7625169359933023011,3243963648648021546,7715594476765454338,17445887161355084139,364269043602042173,94011563645619696,1246923718100729333,3552766994499439360,17323841581778431084,16113118660316315981,8349481792276187554,18344250980756086620,16088188544092324653,7793939709453321171,17572991036552106975,5486737792864042481,16075042606661324274,3343929348450224003,64824173064306160,16096678566715329382,1037821189999560435,10470297477231042656,7386370148201310754,419924561996424808,7643979839103582722,17448288608509634154,2314865765391970637,441329775264]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_18 : List (List Nat) := [[w338,w171,w3,w4,w2,w11,w46],[w171,w3,w4,w2,w25,w46],[w171,w3,w4,w2,w11,w46,w394],[w28,w171,w3,w4,w2,w11,w46],[w28,w171,w3,w4,w2,w46],[w176,w4,w2,w11,w46,w36],[w3,w4,w2,w10,w11,w46,w36],[w21,w3,w4,w2,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_18 : LevelN true s12_T 7 s12_d_7_18 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 477 [16114368839057801243,7932210490250404515,7083228818133004470,1916349748527631008,11847631365768382056,7395164013727241183,166064077920265183,11808207341612997632,16144012685355986435,11252852534758465600,16419880149996929200,16077294018961251365,2716198690085807108,10428153038715486370,145256492961512944,2013707932803268802,6999965059239686667,2314851041726564962,921898652986040075,4463952197126392588,16070846791022955727,16207053885402582147,192016443133444160,4466150119607559135,152563526536200447,2361052645047344672,7083587327633328908,2656907736011711711,3310357795423014393,973867647675403434,16090218222354321887,4630267444204603043,2453371914809295372,16014223796033020895,16078501915397387231,17429496041675404820,2719934850510512657,2657038353086417694,2657091129759293292,7004468949178076671,13178768791936578783,13977966027077300448,17358752295384299019,16625995365366542925,3761877586153786864,7155644990395470779,13507225450908650422,12795656677927433439,16114809606660965659,7797102753353804596,12733485070290759862,18139994484621686368,13488356609696199501,17385266456684678067,16591311539919332429,17780859975870791152,13489492504645911117,13491574725335637947,8380625392271443167,440680474728]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_19 : List (List Nat) := [[w3,w784,w4,w2,w11,w46,w36],[w3,w4,w2,w11,w38,w46,w36],[w105,w3,w4,w2,w11,w46,w36],[w124,w3,w4,w2,w11,w46,w36],[w3,w27,w4,w2,w11,w46,w36],[w30,w3,w4,w2,w11,w46,w36],[w3,w154,w4,w2,w11,w46,w36],[w155,w3,w4,w2,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_19 : LevelN true s12_T 7 s12_d_7_19 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 524 [13478011780306833163,13262902559324945163,13533965558014430708,4952794912748451515,3761714824073528543,16121677538107121595,1881294886099729476,1081426537136851210,16139770011399995321,18424436841423879379,5616252335809352781,16083284448205863906,4962891766181901124,5616082056184200655,6115698435565679381,7299760315909361139,5617804363875831286,3310608955408179077,6115813233867485458,6115858941908176380,16075121614825418879,16088094678725816932,17826618855526778212,7268603474334418509,18142273891033109578,13528079765130120187,13167324006932590779,4302035291554430907,16138172058168411323,2098320776493125748,17459878175944070111,1679265330417164061,13491574725305229243,7716549931354518751,15855779953332940912,18155221694081391771,13527520482032045558,5616119912025453791,17975237823389012103,15879742854048753485,13849940270982601692,18140293551777598973,5619213462599309133,16667256474378019271,17331223078028922352,11816233808914225229,13484534829372453387,6981741486741380898,16121523606503472059,18139292880236950404,3523006439448315213,17602404865508752180,17441046232398321741,5617752399527700557,5617806088082874232,17634856226513018760,2469084473339455565,1027662107491369695,6115681920592699202,3522994567461162481,14433468928889197876,4592300203801108292,12837316927991521466,1027399341863465515,18140082445551909814,13169857096855124045,3761320131243670459,5279354893641007547,1293123865572739876,7652987035303953419,18114849038405235935,17452780342484420941,16078554554490367909,16092291604444094947,12989354252287472964,5617559796866301515,4705486849129]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_20 : List (List Nat) := [[w155,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w80,w46,w36],[w34,w3,w4,w2,w11,w46,w36],[w338,w3,w4,w2,w11,w46,w36],[w633,w3,w4,w2,w11,w46,w36],[w633,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w46,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_20 : LevelN true s12_T 7 s12_d_7_20 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 438 [1027016893422551218,5617564670376599429,10727478989629733811,4850598135462158171,14677913235998422027,4910826213539474470,7227709736989186994,5138039501836213173,13535935898509527989,16139016451297023199,1038729638457917604,6967882120654553823,4201280817342756363,16074277214296600806,13201422405056984404,15658437122917551611,7519408248320815334,17328248237984779880,11880338009786124877,15730506858533375482,5617202204777555167,13033183460401143563,16076518385050206643,6967263127231395252,17849137217628731035,16072895878934528845,12343786703510849716,14649629321727790576,2191933515690259679,2543959996026119835,14361405631141006838,6507128518515734257,886645853969213542,5616060469608205808,12746959693004726060,12733188412159254704,17747482393321426427,16072025421756992333,206899944218323140,1469315200617221738,9531453427303112468,796690478371481222,13477960827777447435,16097197278191404255,5617594983512930996,16582808043590301404,16595269781778607600,16592832088762959424,16639760434836956224,5617874513924350128,13134245540946451452,12012471413384280577,359839784816568416,5617192401722756602,15339054313695864504,801837409585247217,16112487647139274930,3264542055977985507,8421666766844125115,742518115275394557,11880367508986613238,4946154931699273206,16432585920949310687,5616059165283536368,17517]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_21 : List (List Nat) := [[w28,w3,w4,w2,w11,w46,w36],[w3,w4,w2,w79,w11,w46,w36],[w3,w4,w2,w79,w11,w46],[w158,w3,w4,w2,w11,w46,w36],[w158,w3,w4,w2,w11,w46],[w685,w176,w3,w4,w2,w11,w46],[w3,w4,w687,w2,w11,w46],[w101,w176,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_21 : LevelN true s12_T 7 s12_d_7_21 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 443 [12838025168195739403,13142875410565673136,17601768623156027243,9437790742747827533,16419963978746324466,8421684358991111207,16103269117865182366,15339011076495683780,2253053532057898564,801836494524440355,10249622865072355762,18139325981549268546,16138453544446429005,14793751283121799316,2039559593279573494,5617126777350145115,15946666014033364189,795380812868076100,4759752584469350848,17099587450682628900,5616236079510315056,15338987705709053016,6561192310847965199,3378455823387204,15266957429175946756,16077373463155749417,6579181695473007460,350522056557399622,16419875893815487551,7268600952616009209,16102987654232559088,14186132372445854372,867829018094597198,2362004130169611487,5618045156968565516,7948279280730323398,4667715242190130679,10523822083089150987,13889677879195476162,14073178344735522288,9574537454866109369,11880341599841895569,4916607315874209659,2049670463541069023,2045241044729185986,16491931757972669980,2392292947969974729,5617363754855297387,16288152200207801534,5892146825009047246,180933769197421794,2531218715971547362,5616497692698741539,17442245588468228862,17644873876949311309,17644926653487701859,2494194800819916278,11479097228352667935,17645876631495986674,59942883149]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_22 : List (List Nat) := [[w3,w4,w2,w1089,w11,w46],[w534,w176,w3,w4,w2,w11,w46],[w620,w176,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w1092,w46],[w692,w176,w3,w4,w2,w11,w46],[w1166,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w10,w11,w46],[w21,w176,w3,w4,w2,w11,w46],[w176,w3,w784,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_22 : LevelN true s12_T 7 s12_d_7_22 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 423 [16583914138021968102,16118089355608597284,2802970019940974580,6968759674001744386,423204644958464104,16082457562263707489,423127662301660148,7065698140311018997,2748930754248881503,7065693168862404838,17483077042090040822,5714500604351262813,2478112153792280092,5617606263168697823,2173591219535213230,2355452845012616671,3215295116782734116,98501058639337337,16321627094825222626,6782635315298169472,184750873082216971,6769407313131541983,17732324718883954513,3009092149345411165,423096140616823442,144309381415427880,6771186087276579598,726732140396535953,2355629170783815694,15753824464393076830,3315179419229888000,14440373657223187954,3111798178717180177,7396796112882760209,13972050941879301643,6769404792904027745,16076954971224000193,3585975114149252629,16069509713353712156,13142108303968481573,14061890724526710960,17664770597055520241,12134530402752053837,2021672188354914969,8241008707713228646,3588169494197067254,2728931314176760867,10383789125932213034,9291128406018837257,2097693315081494347,16088015500568805830,7912920473258789]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_23 : List (List Nat) := [[w176,w3,w4,w2,w11,w38,w46],[w105,w176,w3,w4,w2,w11,w46],[w124,w176,w3,w4,w2,w11,w46],[w176,w3,w27,w4,w2,w11,w46],[w30,w176,w3,w4,w2,w11,w46],[w176,w3,w4,w2,w11,w80,w46],[w34,w176,w3,w4,w2,w11,w46],[w338,w176,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_23 : LevelN true s12_T 7 s12_d_7_23 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 485 [17668675005316998367,18443611650527711053,16128056502937264685,8020332949484207653,12821662391677879541,18150155209084551088,16076832925589823483,3882063379555273765,4854303386077715953,1576090776170214879,3881965843419357037,18101620170034364889,17646051107079701341,14059165213398463325,6769268539467641377,7498242738653825828,6770108500141284380,17420822534754197300,1636690336713334605,16080978905571985264,4926360618846568228,2955756494165237532,13206207104500171266,17796839646676504000,17874536705195738205,238121533326005341,5407011271683167196,6769417959568105230,16119612269991500819,2616105261191789637,12901524425596341043,17396034489142010416,16076760713893423677,1027456104099002340,17424222307875930566,2548458778649167197,14002277684680606236,806760818712185654,12732276432129119711,17794106902416680000,16070072674358891613,3685367414702327125,16081127073119395617,16123271444124543491,4739271007819134757,16135920214028377922,6187672592903050881,17445581930836090358,2978532075614462045,7004468949838508518,6769415215873482230,6187680262900358353,16124397353814056811,6773226784702725461,172789506810704902,144717058469529055,13143156649587140063,821491720166727152,2081047828559240203,17602994102225032671,18324567862936581725,16073731832690514591,17358600631407215891,17781440536517771869,15446779811420616029,9691940694017147110,13142073119808544523,14922079189593079984,6769039843367188033,2157811663002525478,4463815475807289736,1798862833345123]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_24 : List (List Nat) := [[w176,w3,w4,w2,w25,w11,w46],[w28,w176,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w177,w46],[w3,w4,w2,w177,w46],[w708,w3,w4,w2,w11,w46],[w708,w3,w4,w2,w46],[w3,w4,w2,w11,w46,w1167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_24 : LevelN true s12_T 7 s12_d_7_24 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 283 [3037029890138483524,915143259064414210,194567313700204555,12708580311577965088,6769407374317892107,16114827216862256183,7238937588426210629,13575502690556470751,6770108868503487525,795765702434498391,4710187311071014944,6771010165883472674,7090318960854703108,2620858880815914820,175888886724948715,16455584822279160802,5005152672685053407,16577335197309481794,16394004131679723702,12060069661823107167,16072838995173570536,16129463909233851253,16071198589860052597,4865540469156606341,9694013823866396151,16081941830126921230,7520436908101372533,3341871620317218271,292172002369069835,11412658147245285134,16188292149725269475,137392988307873264,16725873711282685407,2198287813368290913,5756556946381519078,17582303646320754304,14936157]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_25 : List (List Nat) := [[w711,w3,w4,w2,w11,w46],[w34,w3,w15,w4,w11,w46],[w3,w15,w4,w2,w25,w11,w46],[w3,w15,w4,w2,w11,w46,w394],[w500,w3,w15,w4,w2,w11,w46],[w28,w3,w15,w4,w2,w11,w46],[w3,w2,w10,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_25 : LevelN true s12_T 7 s12_d_7_25 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 394 [16095449328460390582,16075983632763654021,16358083057764135573,3710509694301823842,10799431099397746232,17887848663358201333,6770793601318816093,10080778396484201369,9977126390718326808,11297764953559654750,13453864737035818463,13455243745190176181,16815875403815792693,13212992519365409459,17603075653660079583,12338371679019026781,16126280151515707406,6769167027331267477,10577023419152719626,10388694463996636204,5307595448777137655,10611400547638009332,16805526787111673337,17954266190298319232,6976311774105111133,334919536381653808,17921412669625643147,9707148578367695453,15614557330387998175,10018460482919258288,39278916312921567,14464058655405720715,7468621409470512332,10608060256931935161,16398879338530495993,7753003493599607184,12874400008075191775,1050387558075447587,6769076302129893611,4512247807590287800,8817468532357724651,13664730101471245281,5619855330630818733,9574949929699236659,9297929758701617377,4514259590440292737,16114079440314432014,6769954634977898933,30221130889295179]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_26 : List (List Nat) := [[w30,w3,w2,w10,w11,w46],[w3,w4,w2,w11,w720,w46],[w284,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w1144],[w718,w3,w4,w2,w11,w46],[w3,w4,w2,w10,w25,w11,w46],[w3,w4,w2,w10,w11,w46,w394],[w500,w3,w4,w2,w10,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_26 : LevelN true s12_T 7 s12_d_7_26 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 391 [17402213584833568245,1014462309585750877,16094376190350849416,10321705966266873525,16134759129475386903,5616359132475814224,1217028933544894275,16077309976761458558,6773332337919655349,3409433526488391948,15793101286269717338,17861787798746903775,17573550825343630429,6771810845125987421,17925979617063577452,6770399828536302685,796588228080611516,17356944295207112961,3809846402098519133,928029465921844408,3333194093101965102,4689564505417507851,14258185375229822945,15411051147006643743,3269033937677791057,5574886813469105937,17491885162231520757,16129071645986257621,18072416052448206613,7472213322372898141,12302175216404518367,4195338209422105358,6771085828339771317,9982745205511072475,11650071140759611931,47969896933417041,12382048683337335931,5417256939786723114,16072833129094405622,4018314081366163637,9916598586984756533,6770115031800592411,7274742850377990493,12818897843500590719,7651156130946506236,12806042325236970915,1270103072854577281,12748155125049573610,12252798931889229480,1370608650416]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_27 : List (List Nat) := [[w28,w3,w4,w2,w10,w11,w46],[w3,w62,w4,w2,w11,w46],[w62,w4,w2,w11,w46],[w3,w4,w2,w11,w507,w46],[w3,w4,w2,w1080,w11,w46],[w3,w4,w2,w11,w46,w1110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_27 : LevelN true s12_T 7 s12_d_7_27 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 303 [10258628092887981558,3732189546573902559,1982546312271126005,16564058997340076059,16563977521228281212,12889244001943332801,14631891306329030130,16073007507252032991,6771103820341153989,17603654800544413564,16362696879499799901,16419858604961533544,2728915761411067503,16576451914280668722,10028951108954796210,17487757032741527339,6770083702142603101,6769814236888948527,6770570843374609215,17717019500650815327,6771713854483603000,17717107461664923567,30962203950538237,16095356023852983011,3489710686829896198,3893044464443459295,12067973622281474334,7924659107336777914,3629335868103187312,7923205586168078307,18016332625628725648,12713092262010117213,5174756895586383783,12690600470397187914,17632683304186994432,3485280498896073549,4170756435948220526,16141303420794494990,4747390019374771698,3805033988601678638,16087165792764695678,1648106418591384086,3635]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_28 : List (List Nat) := [[w3,w4,w2,w229,w11,w46],[w21,w3,w2,w11,w38,w46],[w21,w30,w3,w2,w11,w46],[w21,w34,w3,w4,w11,w46],[w21,w3,w4,w2,w25,w11,w46],[w21,w3,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_28 : LevelN true s12_T 7 s12_d_7_28 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 377 [8138252127998906851,13190851366279896843,16100633812813311472,16100633598065965746,16122382152811737156,18005814491231434518,18020836774677348717,3513210122130141549,1648283851154710286,2480904119003540991,4481370660120948963,17501888024704732721,12221096016527585645,3768947413367101915,17665052114879373275,2800983956713988717,11139696420219723287,11179869013716575967,7922743406644438751,3604814083728139234,16375901335812518206,2148277357728628176,17453382680463281688,16128074111227212653,1014738040315065654,15933522167182057437,17501395374954530015,3954005913901294445,16072812943113416184,6980968517946178358,7341307669457735297,7255048119614453471,17415675043814760209,7016995551927071597,1740042465678682729,17789608227494092558,7924550924544664429,12263422688489349668,7924825730455415234,12713092892007310132,16115042122778411178,5106914554805091606,12946354601575971428,16116898975663447978,9347347942802630694,18055188279593134619,7923790934992118893,10409797588816664896,3761712098981633860,17768526109974388633,3953895021319128173,9915033980795173176,16116772142535154569,45649339974]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_29 : List (List Nat) := [[w500,w21,w3,w4,w2,w11,w46],[w28,w21,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w765,w46],[w3,w4,w769,w2,w11,w46],[w3,w4,w2,w11,w46,w1168],[w3,w4,w772,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_29 : LevelN true s12_T 7 s12_d_7_29 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 319 [3720149989007729456,5106954036448620022,2958486839608162989,11685333632104226298,16114130885705509515,12158215661166653478,5106851806766402318,7924504961710895998,6259727976961882592,15163040404809869713,10991346213146704259,10810573762399382185,495247579448675369,2801032883192400252,16802716877813001714,7922088559664275120,18057785710656330147,6967884592231933037,16227843015939853070,7963224523241939248,6155848143254804191,9614612731993091575,16619810908735463239,6800972437275959474,9086031936638476593,1009947613496272952,14226293843942921951,796680522752229862,9300793132600911974,1026871604011762574,6968447473624211264,16226854706996448014,3668244010644279600,17780025373508890731,7924901582735385965,7412703357521288982,4]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_30 : List (List Nat) := [[w19,w3,w4,w2,w25,w11,w46],[w19,w3,w4,w2,w11,w46,w394],[w500,w19,w3,w4,w2,w11,w46],[w28,w19,w3,w4,w2,w11,w46],[w3,w4,w654,w2,w11,w46],[w124,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w1169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_30 : LevelN true s12_T 7 s12_d_7_30 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 387 [13261037856574780850,13284359302251179510,5002922315518512646,12783150077015251803,12369893827179931061,7412761742321988922,6582973502402751991,16135173081239480031,7924478130627935078,8113652732688253606,13271125580298071047,7925604029009527878,10577034002599521510,7412761738037383980,535364748033027579,9292735796005494763,7710856213958192632,8565624445969402032,13166330184128192339,3239897884084592518,7921985176516210898,952069267194415957,7924478130129636235,17908396165229371382,16099093744915806061,17562198923811928662,13217488101808252781,7740424681337351669,2718598433773940216,17864382915714149179,5673505146604578157,16978211184727977460,7924759606233648075,1649275610515037959,17874587910692077630,12746173173285487693,16417711860856065584,13020105190872586260,5726010161323356160,6780773828809061451,49584048545754608,9430961138665840860,3712900194104115427,15874023526781542686,10804945288136164579,4662039262061793763,1760362439647693582,306249173781518350,14879808]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_31 : List (List Nat) := [[w241,w3,w4,w2,w11,w46],[w3,w784,w2,w11,w38,w46],[w3,w784,w4,w2,w11,w46,w394],[w28,w3,w784,w4,w2,w11,w46],[w3,w4,w2,w11,w38,w416,w46],[w44,w3,w4,w2,w11,w38,w46],[w44,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_31 : LevelN true s12_T 7 s12_d_7_31 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 424 [17764131351104108319,16360295390544623725,17620454419783882773,17302289783594981485,10686469203455577133,12136625829620610847,17296222661258385379,16216966888967870573,16102421508418117121,2728983205703367558,18196476754621829948,17933800381345945709,7922641046069176429,17325795127881818104,186582284063873133,9718490979111042055,10633858577932876040,16111909762800591265,10957059540418163862,656013964394196464,14629662533590900510,10983699226410618544,5767141416560418569,12907843609188589497,6425561293900846431,6163578467749817847,1519149684602017503,17687180099001751263,10871420487302832023,16091544946906423134,3057369325658591654,3675245106155164416,12024578423201447856,14942861816960011764,3611312938825546576,11952548825324828155,17639340659141930492,16098800728413268589,7924829973610625190,16130325947279727546,17345297281544208038,7922595764672142189,13177351562524548923,13813421727956037110,13812693361703760063,16117096610757840304,12736101522000968630,16126103771505970239,17648320463202287397,14195275316466809709,5616815232042102523,5538104746953341924,2048562543858765051,14330238982271715039,13170460293533138356,7924302209120759293,14330379719861002140,1803989373060673020,6103315623469703966,6004673874262388213,16109391534186517985,351497310422]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_32 : List (List Nat) := [[w124,w3,w2,w11,w38,w46],[w3,w27,w2,w11,w38,w46],[w3,w4,w2,w11,w38,w46,w528],[w30,w3,w4,w2,w11,w38,w46],[w30,w3,w2,w11,w38,w46],[w3,w4,w2,w11,w38,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_32 : LevelN true s12_T 7 s12_d_7_32 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 394 [15483095203611860736,15483144624475934723,12024423311216847380,1240142789724730550,6257433992113253872,16144905597913325473,15483192823331515890,4383936735392772954,6723660910857150750,15116014984959179001,1383227269010771445,7922744162551793635,1217907028815176173,10585393295967445790,6804363884457354975,16079296910944821065,2175659105729884870,16279789127938749749,16636071752889720661,8096318601934302713,16636260112386649589,4926910363059111246,2264735787582312512,3417659615718105013,6144387657900093525,3841820412433748495,6044696098200482386,17789031478853690195,16093603232939373365,12641028373388065014,16498320881227325269,16095573559655395725,35465807857524389,4973383596331007477,567242987764440917,17929267246219202101,10329240988778576941,16108615477397741402,6952978602652127572,10411750626241742815,9075258328541593073,567401317589835696,1022343362478858014,17516714610620700639,16096285034819830141,17949060329526654743,15786998034821587325,13098402201455550327,15483099411315029887,2024332234775932949,1788348997293180895,17429214100893145112,16228781741072445821,9076743906237952304,523119007385909026]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_33 : List (List Nat) := [[w3,w4,w2,w38,w80,w46],[w34,w3,w4,w2,w11,w38,w46],[w34,w3,w4,w2,w38,w46],[w3,w4,w41,w11,w38,w46],[w3,w4,w41,w11,w46],[w3,w4,w2,w11,w38,w720,w46],[w42,w3,w4,w2,w11,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_33 : LevelN true s12_T 7 s12_d_7_33 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 372 [1950866977645977361,17833615325333543694,6772768790772667005,3522150660926988611,9327093310401183217,1720112766115741921,2873157135066410525,9076902235896708600,9076955012531740594,12683119449419413474,16069935298406069023,16069379972940103991,7923610883040588994,1153732198708404588,2096389347355385616,3953935613870309761,17669836872221655323,16105855193154806653,1374120198258231607,16069373235312013569,16128373163569314615,18281484770459328055,5619854235422914925,2801043346252880741,1736427786459942422,9075283160034541848,5178898219836890884,1004607590313000435,15816428549523693978,16125822320569147222,3882062700682788262,7885223602992160278,7241214125290681057,9076802598401852895,16115143868940154756,16128654660037638983,16574792498929335879,9116940679332109955,17534729026310068191,13737913273181095293,5859555717941163359,5502824035427031007,8527529808484622161,17691685204386510865,9079175096189687165,5981239021071859637,14230803136895857121,18399420979399710687,15787592875171228173,17357429789177779935,1881967150006131293,1668547863841857306,17662589113422020081,9075041862127012957,16084181599278534934,9076556307938276455,118]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_34 : List (List Nat) := [[w42,w3,w4,w2,w11,w46],[w42,w3,w4,w11,w38,w46],[w42,w3,w4,w11,w46],[w3,w4,w2,w11,w38,w46,w624],[w338,w3,w4,w2,w11,w38,w46],[w3,w4,w2,w25,w11,w38,w46],[w3,w4,w2,w25,w38,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_34 : LevelN true s12_T 7 s12_d_7_34 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 464 [1987914791378684699,1382063098272162527,1981919399708509663,16087338039834732511,13941724847282191463,16130677490822652184,9078941784439896148,7922080103141532096,9075001629223215539,16114292741495454454,17615794260802400887,16092894660007843709,1725861565780924023,9077136850631391294,1565579166826880919,10127627158357069423,16072060610437279221,3881975976702820790,9038149484465221912,15483120255571357173,8637638128168816991,9076960510016454139,9076169961285083111,9076222737626160920,10117475056387853384,3953905969703452145,9077435916085128699,12101674117137686440,17572918735998075276,1816603819875629257,16636050487536666591,567277003880689136,10943584307731004926,14559559904455654896,18426415063287062369,1886466836933579309,9075088811708899098,17402332826549346121,10943481143288071805,16103040417059561238,552110940277901463,15671960007542930935,12096661443678035780,4964512652330696176,18424529162273979893,11615662713868339837,482282624789405169,12750391996652926943,6520643159545183729,16121864073387867637,17373101616101455783,14330282075495067948,9299959477503143448,2263022625472217473,9077752575642998751,14977421998985568186,16069120455011789299,7922625720554801346,16189101469511953052,12096405918365674994,16094466210659237919,8637804828962977607,16072078168719654395,12241896613544375,5023729424683743199,12395876223063653876,8911552935721389995,15667454384126262768,14611611418671891615,13455126071515368954,556237296085130743,18064747598148263683,8029349387020742253,12357307520690296799,17890513767137931387,2773645309905954173,17848398399266650079,13510230056097249661,17561751405759084511,14402506651800128381,782711648673600]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_35 : List (List Nat) := [[w3,w4,w2,w11,w38,w46,w394],[w500,w3,w4,w2,w11,w38,w46],[w28,w3,w4,w2,w11,w38,w46],[w28,w3,w4,w2,w38,w46],[w3,w4,w2,w11,w35,w38,w46],[w3,w4,w2,w11,w35,w46],[w3,w4,w2,w11,w38,w46,w817]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_35 : LevelN true s12_T 7 s12_d_7_35 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 518 [8645711090072851663,16172594535987398623,16101834553929752464,6331905788182754503,17397805544504162162,1040379333827845245,8393722304380499903,1113853881948256068,17655230979354070530,1196970075869954173,14735210391685086976,17463256065905753968,7922078632160971885,17919825657296576318,9077721532588856445,9075000136766578647,8645923872891723740,18157237291224979423,9075091302495679859,1105428388428322621,16102616713039721330,1972011242447383283,10191066067307983001,4026068307021789440,2845702618630553269,16085588965827640823,5583891639387059383,17831677128593496031,15555429233909005693,13654343951260291961,9076967107171180403,4528333653733264370,17981735007768247795,18432918675448582071,17853104537976193581,15370222366850235245,10571601765897461756,10191075720855889631,17789107369516363257,16103262444132072951,16084463078550239173,13301346088129527415,1044271991256415740,5725252144759037767,6773330173065165311,5435268393926081762,17561188352188900575,7924840656355959405,16708076799169262493,16636188644047511300,9077031297414460757,16075009390205722498,18178744387204791383,17833678826425251197,255578969062016991,17834175220696169139,16099944191531941245,16708229814131443687,16708264998579633657,18065010264395086523,14390061987943681821,12955716893183585779,17344432985709903344,3913051722274041469,3882053804291810527,2801145833435151038,15483283153446680507,12393464106288364208,16131451838751800819,13400143548405956326,9076927154885918199,17507707850313949027,7484788508171386749,18205765741691402170,17041044156500171645,16099381262248000176,9076116505803749319,5913154284050440029,9076265858096899369,9075005663934256495,15311664221666539340,1518143942680895317,17688160075123253013,9076387595700079741,2373649085353156494,5760991]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_36 : List (List Nat) := [[w3,w4,w2,w11,w46,w817],[w39,w3,w4,w2,w11,w38,w46],[w39,w3,w4,w2,w11,w46],[w92,w3,w4,w2,w11,w38,w46],[w92,w3,w4,w2,w11,w46],[w3,w143,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_36 : LevelN true s12_T 7 s12_d_7_36 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 370 [10538617621533575650,5329974211282048405,5208463852468926332,5474089385171306510,17861270754733580110,17721521545578696189,9075091273512140925,16357229909050384383,17791434645072281072,12669739905113390717,5617878654883651360,2801057952519544662,18074879943018150076,6155978664776244589,18025621918269904863,17617516901989823613,9790656806156523487,8198767437080460786,7961786793955589623,12984033796379595845,17789012043451220544,16089183628190318068,4846775074672231432,3353812712808309764,17574204004067960799,16108006416659558253,16092846736459843639,6195822056488957192,639353427114252255,6076815421553579352,8894034613695932383,12990597346225386901,17687463079112597340,9076286826806200445,16078006754661097390,11569176834281788168,13548223786401859807,18305126223102937311,1264931059980955789,13573274445148199135,17661111647438692299,16122462232618426765,14047254546253975816,16102546575911431675,5034950056004537587,10795812174776104336,8874307317472269685,10943689183284770783,16102259689781066942,16077053790454513607,5616501871479012546,806338822791834582,1792163458224062771,10228431981487767479,11641229078569738113,6781041012915717599,18309630376198019295,61837]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_37 : List (List Nat) := [[w3,w4,w2,w11,w38,w46],[w3,w4,w2,w11,w46,w1124],[w3,w4,w2,w11,w304,w46],[w105,w124,w3,w2,w11,w46],[w105,w30,w3,w2,w11,w46],[w105,w3,w4,w2,w25,w11,w46],[w105,w3,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_37 : LevelN true s12_T 7 s12_d_7_37 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 351 [18088549702791592755,3545246579619247371,16279789117972361326,17746398122946429316,543792123785337949,4976633718490758135,2166762626435508191,4661476351000330722,1015717934639926834,1026891259327693080,1022421767609114432,17572955432198787553,15143599017817062109,15767742070305714362,3694605006367247866,1733349492706501395,10229127066954555230,2375412266807385953,17953845666332813535,16407332498031207053,8497568057581314,16144898755866142943,16089987087143702002,2163382879771734388,16407050993346862899,1023500110164845330,4097998094336581453,17303830271884069105,3482283016953213837,16090794317975773454,5034827739630460659,16101369181435289109,12376329323987990584,14402241908991242242,4795757779983731388,16069611173834307535,12817309080031461586,12688524041304846346,16077863008600530439,2194035305751936280,8327874757938606308,6872930600274314355,8113177798370601873,17839729488641784073,808641352952828813,231]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_38 : List (List Nat) := [[w500,w105,w3,w4,w2,w11,w46],[w105,w28,w3,w4,w2,w11,w46],[w124,w3,w413,w4,w2,w11,w46],[w3,w413,w4,w2,w11,w46],[w124,w3,w4,w2,w510,w11,w46],[w3,w4,w2,w510,w11,w46],[w234,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w11,w46,w1130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_38 : LevelN true s12_T 7 s12_d_7_38 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 472 [12746187432781543600,12768550414584426546,2935811353804144902,17602513256967736064,39136741410431629,3479275963504189323,1114416869258786615,13243802285237657378,8359399939469211518,5251047299307153631,17974742610285465073,536340334078538893,8114571682762034416,16070827777889007881,7924365814059106376,6125054445141135405,5417833764635366144,10439502304724948153,5466327188702924764,15874023526288130268,10973877689344823481,3497401962116686559,10757093223996035257,15641275784045872308,10431055788292045071,15031053240895949023,13765613862902861311,17368423382002929817,1261255290089717101,2038124753882615952,3958302259097905,5251106219031211539,15051436971339649198,16071969941132259519,16140067153738858312,16227843315951719796,16214895162347872560,6403891627432272130,12985441180159675889,17944968258344291825,1010874356180477325,6403846059535040523,6103370213125262856,16089987112256191157,406919995066726004,673533336906738494,10385462234300709646,12936272791751135376,6127429479065817316,257233638532928339,2516124419]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_39 : List (List Nat) := [[w3,w4,w2,w11,w46,w1130],[w1170,w3,w4,w2,w11,w46],[w124,w3,w4,w414,w2,w11,w46],[w3,w4,w414,w2,w11,w46],[w124,w3,w4,w2,w11,w46,w528],[w124,w30,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_39 : LevelN true s12_T 7 s12_d_7_39 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 423 [16432278527470077410,4654760251823898800,16087717976087256878,5192166783894227447,4829055087446612191,2308972236691932227,567259411668578528,3316916576046745605,406884303417400868,301180304348013598,649802908480112905,18006954785932652041,6001974069460465037,229712861214605395,16111959758088003337,16070688385363268800,12885758266470953320,14660446011215220208,15190809822939914975,11116536640363253234,14668804063001894803,15172056830633905337,10230320788442505104,16111220815812943734,5273869869863901800,699902893192577225,16126218796049131743,6217464652781063784,16091612523175744338,4630914623091897704,7556852484397725008,16086318237166678335,17694731240861462648,11492611549411092365,2698938147776319552,17606034522734255925,9695677602594076045,5773073026874052085,3545796358147902969,17688132801466000211,16249295389148473229,18060754576866871554,1373982088085206925,16109534269809896979,727877396600]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_40 : List (List Nat) := [[w124,w3,w4,w2,w80,w46],[w34,w124,w3,w4,w2,w46],[w124,w3,w4,w2,w11,w46,w624],[w338,w124,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w25,w46],[w124,w3,w4,w2,w11,w46,w394],[w28,w124,w3,w4,w2,w11,w46],[w28,w124,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_40 : LevelN true s12_T 7 s12_d_7_40 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 442 [1015580808946225296,10230218566484889112,18063886297523806646,6773373659609147277,2166317264565100980,15532346424858212575,581829908400410106,3314932110166405406,1159695600544872671,5430809437401909262,7773710339635180767,11608047288091953375,289437683093659460,1769345813869813674,16116723070409052577,1407620804959142536,18022078108485550513,5450913418045965709,727950439635349923,10229382357473758880,17602901339683842708,18019362674040301197,630273092249221261,3521867903673929200,12343209843834765536,15514325336173816395,218348349433438027,16116983997853074190,12083404677336532344,10407854544216132219,13156949173397938320,6004152626379094420,675417421047243017,18052924955501129872,11616283019498338445,651059326456039706,15483103942095209486,10230208655087173784,10231765897434423240,1050342124373998072,10230253718169247635,16072019820264082407,17944521854437397073,4632244602520233357,1124488932524478361,16136677242795261119,10482373996929850949,16126027481025509599,1928]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_41 : List (List Nat) := [[w3,w4,w78,w2,w11,w46],[w4,w78,w2,w11,w46],[w3,w4,w2,w11,w375,w46],[w1082,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w46],[w3,w27,w2,w11,w46,w528],[w3,w27,w4,w2,w25,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_41 : LevelN true s12_T 7 s12_d_7_41 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 331 [14856805459697735907,4551399934623603154,3508554241334746410,1505254980412705550,3311158234638200344,12707343905278864350,7811931093569579474,4078254801745212897,10228203954879520638,11015727233017372569,15676460593713585660,10232064965872580065,16405502880765239050,3480710204358598160,828067355803074783,18248831132687837407,3743720532548200525,16249235416379817521,17823714557216886323,17723880576000682637,2375374650831474829,16360185501709172912,16144903484793479936,2166762727244095552,6187747118228484576,16081799983915879984,803546652992022952,12289743219685069635,3511274930267625695,7793129639599369262,4528051864854537282,4956930427056960574,16437612941244475615,16278979883055964966,10228253370290761291,12365946893474179961,11808192726378921167,5210088645712555514,3473887929917593055,4229742676929929131,12168526691835109547,8920098119795522229,3654916407050285995,16636049006236709803,13164420948218145458,10187907024823]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_42 : List (List Nat) := [[w3,w27,w4,w2,w11,w46,w394],[w500,w3,w27,w4,w2,w11,w46],[w28,w3,w27,w4,w2,w11,w46],[w804,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w46,w528],[w30,w3,w2,w11,w46,w528],[w3,w4,w2,w11,w80,w46,w528],[w34,w3,w4,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_42 : LevelN true s12_T 7 s12_d_7_42 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 445 [2612726475468437794,5280760216434493764,4868641948514367711,10440635524205200142,4849125523108143588,1471290818495569803,16287987101618948788,12168454315965694531,4498525074999675062,10230248247842104459,10608120249259188075,10440190627159764473,4726159694149422585,1913459785889655700,351167646025714834,8723113812280925909,16112094817784670431,1050718458781416872,2355978855187716420,3665664187212917774,2317369048110737440,3246517128646636555,9110204672678709730,17420526175304343324,2469145469211417485,17706902443848294980,1379300168966589325,13321399293552317203,17374360575723566157,10229095932483730317,16437612120141718300,4700788178042089766,17790428600589369665,12619581133439589517,13321482356130373418,16103902434621993241,14474308381337065672,9928430680375496210,849174461968081281,10229653722451724511,15627224135531814892,16088051448770563569,10229602057477551320,17416625755244469117,15627245631190310285,16257024830005754619,16072741098598796784,16069974111352196824,8026233530915614952,1425634808611528555,9331768253415147743,10229056699190079873,16071069839886180190,16113472616976549687,72424]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_43 : List (List Nat) := [[w338,w3,w4,w2,w11,w46,w528],[w877,w3,w4,w2,w11,w46,w528],[w877,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w46,w528],[w28,w3,w4,w2,w11,w46,w528],[w3,w4,w2,w793,w11,w46,w528],[w3,w4,w2,w793,w11,w46],[w309,w3,w4,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_43 : LevelN true s12_T 7 s12_d_7_43 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 398 [16126701908035449314,3322786670869085160,4702110821705466386,1287622623829170193,16135709107290190306,3683919067331034856,4702568506771800289,4675092555641440479,12831053915718553108,3310623983059045872,1951205627167552003,769427180596289440,15145029271777522049,1316223320690991329,1506699464365629390,5630899071932752193,16113437416705115172,17387457937341591672,18070939578766811021,16088164388161937037,5258198065166108408,16069970349734289166,17933099489596557816,16127264857758309931,17933130275924219096,7922469522206416717,15748508336468320174,17604209104740191732,1026836413026357133,6004182606487516224,16074714372670532366,16126420491406614520,16087756052464383976,17311887875723182089,3076641402114015389,792925862787840810,12845428184672236000,220648752267377322,16088171845691825950,2163981862371331512,4470460875426089183,3594450862938522371,4728091258791072597,4675303763860534030,16091001786798265636,5528706066018072008,6791439092598935028]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_44 : List (List Nat) := [[w309,w3,w4,w2,w11,w46],[w3,w1171,w4,w2,w11,w46],[w3,w4,w2,w11,w288,w46],[w3,w4,w2,w288,w46],[w3,w4,w2,w892,w11,w46],[w3,w4,w2,w892,w46],[w3,w4,w2,w11,w46,w528]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_44 : LevelN true s12_T 7 s12_d_7_44 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 297 [16101786897199526066,17865935823288609010,8114912625856821536,4667715244610391543,2869038293843833667,17500832893745946409,2612809398376259364,17977497660051659961,13321442065699645325,17869313516907564542,10228885019319832205,16243981509201551326,806338822871985699,13775932927795888435,12551728004485742818,2458422113854447122,15009930230949369847,711299549534056626,17329819636020059640,3738410871813152925,8206896205730012942,14347976590158125023,711334266543349296,6782150420148143150,1289135043583412703,16143997400355221534,16367279514087009778,64103830238269551,17356944294904988686,2422356186534973853,17311940432890184194,3333193818007867805,4842704622373102603,16429945154428831457,978438714368]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_45 : List (List Nat) := [[w623,w30,w3,w2,w11,w46],[w623,w3,w4,w2,w25,w11,w46],[w623,w28,w3,w4,w2,w11,w46],[w30,w3,w53,w4,w2,w11,w46],[w3,w53,w4,w2,w11,w46],[w101,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w264,w11,w46],[w3,w4,w2,w264,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_45 : LevelN true s12_T 7 s12_d_7_45 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 449 [3617492821098487603,17338289060753322286,17589335139914236899,16389054199299527069,3334318619208326672,1864285412913791554,11383703337580858872,12335996968403748032,7716549945955773107,10230288422975863675,4677916976417612943,4904875124457307639,1412214807332778642,4943053406651816299,7806640656781982025,16121516721979818463,18165796569207405081,13542779269161144733,3312052197498049979,6770812484701678627,3665669747661611813,17500727146547682806,17529189615345507838,16122726133645933405,2159131611036892968,7794524525088391688,2794134729058890463,5616237689403924332,12734973336130466335,3017256916551851915,17321580808440552948,16105608940047266461,2356005756058073385,16077690084839897867,12932331536354360566,16121675682705490475,3017361851176172585,2793651388580491822,1413555328668004622,14205020941635001845,11382041481121897974,4170144387504915763,17684624520838978645,2244240755230311277,16114428371598941690,1014389495197212600,17373325634813157288,2752507658508508685,1374032596917828063,2159158344391670239,11789844729216863729,15248621238842793457,16226772869441272287,1948829319712419315,16070143027464057567,11671819496357601609,5625934778499302623,7935051031616097811,3319797098225063391,18033712469274479071,11752169697776981149,8013866224095]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_46 : List (List Nat) := [[w718,w30,w3,w4,w2,w11,w46],[w234,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w217,w46],[w3,w4,w2,w11,w217,w46],[w92,w30,w3,w4,w2,w11,w46],[w30,w3,w236,w4,w2,w11,w46],[w3,w236,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_46 : LevelN true s12_T 7 s12_d_7_46 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 491 [11380968272491915281,13014828585544127892,1251261116359594209,14167749443588579093,6129769718700380581,11382094193873592847,13442669937417908708,1864305978203606517,6475991226782141276,16094375231393996272,5924730849711838193,6475936149517491982,17857962055888140243,7178165835450485901,11380695074150828511,16088438919860811029,16093887666447055784,17679407204955792625,18444174868143381341,6475968813897547901,904653235913880390,11381110408653938169,4869972262056318325,16111581623208507700,8610174939585566193,9219677062394287327,16104227532661448459,6771101864541280388,17789070627482499499,17957900350502336882,12289753542100098941,11382715894953113468,8999773141829912388,2375374603998419423,8244365881110763743,5948679418383919583,5910221827411407987,6251653131968801247,11382964466044280309,7923426646106920342,13573314774019006351,16101877977131643109,10787983656256230680,4867816442213767925,11384090366222135525,5427855694887865302,17733169022867515615,6393608149514787981,11383527416046149376,5616805251337915318,17770627431962939153,17380327256105188853,3765947306015131549,1188375615371982303,10230125924040443871,16075491079538838300,49600747377721977,12271054766843229360,16090121554296430731,567259411668731221,1010066215256923653,13450197159920213512,10230123229778669576,13441870548244073419,12870714166267273384,9302205684284555743,7628949716394465759,16098009068838838140,6073630883093280633,8781886910999420699,16077816443414486521,16264642242918095154,17379697759579307504,16073682681881151389,8781770207668343496,11384952385586458909,11381766817099407112,1558966972576824]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_47 : List (List Nat) := [[w34,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w11,w46,w624],[w338,w30,w3,w4,w2,w11,w46],[w30,w3,w4,w2,w25,w11,w46],[w30,w3,w4,w2,w11,w46,w394],[w500,w30,w3,w4,w2,w11,w46],[w28,w30,w3,w4,w2,w11,w46],[w3,w2,w917,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_47 : LevelN true s12_T 7 s12_d_7_47 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 454 [11382718175828111440,17697068393957290120,3184853870521264285,3679960543416327667,17604159584545372639,16098855476211939485,2638530641741222856,14239801493998766097,380518518103042527,16075096252124729105,4363408465574361095,17337133508264325345,18050735257302735261,2387718892448380317,1446201379068724260,16087211779393077553,3711776680486126233,3665729564430140209,1266811055114154797,16098572059572900915,15176556874223711625,17416437872791683551,16070706019668407453,16077198781976784295,1159640694068736848,16132630478191649089,3460272675937855873,3607220015275976927,11380994142082297904,12321874547702226726,9916348651036438443,5858605888242859506,8317583044399657999,11381692050443984723,16073767044719268777,5383341830434583063,18341436267081700523,17602239637724587933,4961170177310837149,5323021955650853343,16089399322119855606,17457093606478139033,16082774249342757725,1527899930216404792,17358238136414101268,13321377896269666957,3765862369183547971,5523910414337433363,11380749822962441764,17586033774612176694,16087277853265099613,11380847544256477240,8302815680923005994,5376721441068699699,2786003723832633823,17687498264193921900,9934829306149833373,17494951818526934037,5323231962475786909,17840339156965613047,6313466305587922589,17583143244680499097,16114844772541096269,10229389851531016182,17842686217728614291,3070879667712006623,16248566542481366660,3283000165523205]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_48 : List (List Nat) := [[w918,w3,w2,w11,w46],[w34,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w1172],[w920,w3,w4,w2,w11,w46],[w3,w4,w22,w11,w80,w46],[w3,w4,w22,w2,w11,w46,w394],[w28,w3,w4,w22,w2,w11,w46],[w3,w4,w2,w11,w80,w540,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_48 : LevelN true s12_T 7 s12_d_7_48 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 299 [11380700187549666787,805687721813995722,292173121907253553,6800972129709448974,353533569296503272,832710630680805166,16228405828495913190,288300745162756400,16576449403221443648,16068947387964657842,1044835945597059257,9647025445834490342,1990010496276693150,1434570620370715110,13393471774302177470,11382649724942175875,13847551556836919131,10433325143469711111,16069984793722453017,3205329242810155193,628778943113756896,17562272590947989983,2070724981322132381,17918288797385865695,12683174642960075677,10437828743113858828,16069982285338774713,6919985195387892153,13377691361329748814,13122097783705276849,7384265580483648353,2011875320146812683,7613696876460511]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_49 : List (List Nat) := [[w118,w3,w4,w2,w11,w80,w46],[w118,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w80,w720,w46],[w119,w3,w4,w2,w11,w80,w46],[w119,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w11,w80,w46],[w34,w3,w4,w11,w80,w46],[w3,w4,w2,w11,w80,w46,w624]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_49 : LevelN true s12_T 7 s12_d_7_49 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 414 [6996656420407940635,16611641601283716744,5617055121845121200,17358764252546588491,4818599874988008237,17665333678149930602,11384754378875119501,8979604247132825196,14546517523727769446,15897140203660025338,18359450816666152438,17017165587280821405,9693447757907757923,11382942474941886646,16090690715995993133,4465572777708381657,18358051119159240368,10231834725399179645,15699370641736068204,11357507449939402230,13668736845259397599,15699374261902635441,17373501728084413980,17415730996814399389,15699320803623559549,13824325842234110397,7030646329094086129,16251265704178843931,16111866121731825456,7826686192248364417,16076476375336186081,1809910251752657861,17955462457658831129,17676239280438591133,3536387694264920349,11382058065536824033,16073732577646954871,15498258070161464961,6780826609475276287,10239154613703677919,10276644246940740063,65335256829304313,7522854064154667487,13266283455680944158,13684715021247975041,1146692797473922545,17734613155324100960,16096346680187042077,1969726039695255497,10453330892411731440,65539267960278513,16076478058042351406,9791249307358311161,9347250775727282958,13040699503151800232,18005139932736239361,17357352633156738550,17415895024085471133,34896]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_50 : List (List Nat) := [[w338,w3,w4,w2,w11,w80,w46],[w3,w4,w2,w25,w11,w80,w46],[w3,w4,w2,w25,w80,w46],[w3,w4,w2,w11,w80,w46,w394],[w500,w3,w4,w2,w11,w80,w46],[w28,w3,w4,w2,w11,w80,w46],[w28,w3,w4,w2,w80,w46],[w3,w4,w2,w11,w55,w80,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_50 : LevelN true s12_T 7 s12_d_7_50 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 502 [11382596304830861798,7810509430266799,17415900310502326708,16734832947152605085,11383444550620774832,13042316764327648223,7170539442263482177,413490997106903775,81256045730460322,11383598683102739952,16115533823181174894,17294960422071763722,4931632864226660525,18040148364361594298,12533597125205488429,16117612169753811840,13160889595125954761,12533618550214319605,13355669919246245776,11381134880126918567,16689768175710993278,18061046781147916928,16091552766620577965,17631041547597116938,6353998819300274349,121023754051383922,16172475265075083671,8150072155193444224,15036939605855887111,8378739414437834231,5834162098250299512,1936267877723010560,576944610440490485,16115858703082638320,179574274311988866,2164543183440750768,4945425151238802954,7456864631079696234,2004574562834020630,17417462327511251079,9430278332270282576,11381285108003074999,16100627703662082477,16070936944789359849,8726532450763535626,12534772244233984735,13196301109466986242,16101541707559120371,7110608951175519015,17831009283382050487,6966493625660768941,4317707075810467007,4289729217030144735,15699439028319563255,11337213083523085243,16111482934969416139,18408990812036635113,16135007261192867485,17954409015987319801,14028144575882175149,12535373935954550644,13671203727763961554,16527643992577056245,16333977194206078943,17851664051837836785,6559666515021344413,9347255789900052959,122074351676595696,6594879577275632351,16110130095540854619,1963634171057142314,3089227099382931214,1190630225998271]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_51 : List (List Nat) := [[w3,w4,w2,w11,w55,w46],[w3,w4,w2,w11,w80,w46,w558],[w3,w4,w2,w11,w46,w558],[w320,w3,w4,w2,w11,w80,w46],[w320,w3,w4,w2,w11,w46],[w396,w3,w4,w2,w11,w80,w46],[w396,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_51 : LevelN true s12_T 7 s12_d_7_51 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 427 [17705259501156949851,17706608780782552109,17344973039185101117,12533717557248480173,16130290733135814515,12710811768259460772,16083055722152572853,13580850449631132967,17544779148755132215,2129630566211888045,9934686369747228895,13684714527691503026,17896055452991152005,18005232559473087405,12538014627815880119,12727645306409054320,1936303395850346373,17414854725486095859,17416843917280885471,1975894821712345133,12795203427281120758,8150071933521738001,16076548426798955035,1016481024255586618,3335445604698289423,7717792701393986571,12534697419543455610,1490114113256405508,5395138511108961764,12534725984891129331,5395186519475150676,16754707762178130199,18386754495707131376,3310622610477265837,16081995687562239828,9075146736779787465,10082888832408674274,12937116860066032095,11381433946829725176,17922270093890936814,14028144575885340845,11866406349690579679,4661476457787902687,2183483719282455619,325390362832307251,5323833378695579716,16108041600934392366,12535968067033647480,783395776651823875,12533999624662236736,1951854904558149604,1953173671510388217,12806823228462668511,15577372472593292097,1989040491422489403,13232058520128567579,17415899398964227569,12533713180945261741,6548011404431646485,12733183436278526388,17823804103075639728,6548123657373975981,8888662717249991481,17526567008705731295,13227599430042993581,18352650354838727571,12733047493789149229,17845145950375796211,15627383473984500349,13740965267453370260,32877166257]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_52 : List (List Nat) := [[w3,w4,w2,w11,w80,w46],[w3,w4,w2,w11,w46,w1150],[w3,w4,w2,w11,w942,w46],[w943,w34,w3,w4,w11,w46],[w943,w3,w4,w2,w25,w11,w46],[w943,w3,w4,w2,w11,w46,w394],[w500,w943,w3,w4,w2,w11,w46],[w943,w28,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_52 : LevelN true s12_T 7 s12_d_7_52 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 372 [16576393847218143718,1014240179906306224,17315918938955595283,18103027739533969355,17416549704608224429,1036029013765776976,1373056299862353419,352879404537413249,2189004663136977124,796680505571313288,16226717066057384934,780721399840046723,11559297639878643962,16069661673236032223,4495129026321351609,423793983157600737,11532130584530493982,11837074724314263024,106696999308060090,16070864415788531835,8246867174110393194,6548076508285503865,8667252767074987519,1352898670174252535,17845645980293597463,318312149622478509,60289168798777575,12110461313981394966,10063489680154878080,723032954949902346,5395162302589361966,10891739254178153602,16088965679456649367,7091725851749207642,1698251198042076087,33645569439038072,8074592433145899835,7777776]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_53 : List (List Nat) := [[w34,w3,w102,w4,w2,w11,w46],[w3,w102,w4,w2,w11,w46],[w34,w3,w4,w115,w2,w11,w46],[w3,w4,w115,w2,w11,w46],[w397,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w11,w46,w233],[w3,w4,w2,w11,w46,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_53 : LevelN true s12_T 7 s12_d_7_53 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 415 [7700874647600234726,17322812971117776650,10511127505697552045,10511145781612781160,16090101877200917692,14082182391941872564,15469284616066185183,16576596398774313062,16133773975557135858,13128291940916575633,9658920162875354720,4950607926218383179,7922366546858638047,1220494122932963027,17756437546993965279,12534497286180765341,16070667419985506375,3522097486881294954,9776734762901179920,1636716645115924959,17365895686073032208,12929255547525515421,7781531821963141512,1836024993764968927,16091562339412286961,2169181270524517777,8885036575903268336,16216020803138215899,9790559589993324018,1374468781526867735,16092605315680171704,8854014942309653129,49811922571943693,12533570587009780447,3317175861734596632,5434520637433358815,10037948189289159451,482362033474756427,14811765989035965936,6564941066473693035,12533553731946602523,16095314117854216311,17792206942918083210,17984526121503734605,18270524298091295597,9345444404800302577,9260960899643062299,6782433955274420352,2597185281151205920,8940628155752545324,471434590108724800,8695873516635613663,17582075682618401924,308575757565986989,235146312]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_54 : List (List Nat) := [[w1173,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w98,w11,w46],[w3,w4,w2,w98,w11,w46],[w34,w3,w4,w2,w11,w46,w624],[w34,w338,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w25,w46],[w34,w3,w4,w2,w11,w46,w394],[w28,w34,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_54 : LevelN true s12_T 7 s12_d_7_54 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 459 [801088275772080304,13307567948303446027,4819079878529987040,12804216090743670242,3315181618253274630,9776734502493282052,4794889995550657712,10006823412911960800,10006838439780593148,5106986723458801519,9077438115091242768,1949689210128269523,10069769056502186011,12951401704593421280,12533715394612149948,11159719413112561449,11159650950165083061,12698780124211207671,13743690697303346675,12535939846373293244,759383932049542041,10227898931689437151,17914752785067265015,10284914090970052843,16987188499964533471,18356279417429163696,1922465297707563437,12534327553490071028,12817559423595511834,12533993731702591105,306719879893540825,1737944544245914372,16114363368592226382,12534003754361095082,5395060681419556938,16221514023388775425,8695874852777525681,2188937297845416372,13090521152449786337,1981831812028039601,17295699296544469224,17501207701879797677,17586002451285672139,5416174438659950765,5617310212406528891,13357102259362548731,8839985550837866410,11087716453648412896,746372338727913472,12533553255205092336,1922456777391116503,1431982752102264304,1171918839024901988,198170112607860703,17346368164834542008,17350871760899127981,18350725761988983709,7353162084724505261,12806013268185034225,394873237486100353,292178761304694530,11025853210660350687,930519992532958704,840729600646511071,0]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_55 : List (List Nat) := [[w28,w34,w3,w4,w2,w46],[w4,w2,w329,w11,w46],[w3,w4,w2,w11,w961,w46],[w963,w3,w4,w2,w11,w46],[w338,w3,w4,w2,w11,w46],[w3,w4,w335,w11,w46,w624],[w3,w4,w335,w2,w25,w11,w46],[w3,w4,w335,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_55 : LevelN true s12_T 7 s12_d_7_55 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 335 [13022966719909640927,8912050520107757043,16112663392790699835,13597853676167101114,642848912146358158,3310259723095957278,1115449700278877013,18005337013196080607,17583276349254053360,13597409207777958317,4254861457230115774,14685052415514600927,14658809953808172767,16135054608961739231,7631452999547520682,14618679640189493086,6982946129358663152,1290349878247295790,17311810845940781902,8415784542113049773,8740044195835005663,16576453970450230772,4674893107275436210,16581833706803425504,12534327546975690373,3666265495748785772,1088698678140581960,6982946129357734053,11594593005466675294,13719064107188674372,12534793488125792744,12535124914208105612,13140202877564072683,12788839458539221733,17801286061226476263,17703896818883531949,11530822204759420077,13307202287335070602,14618478387875699589,17644168707048341179,4481005621937880237,5170485506978948678,17054555834857584388,5533480474472792292,15731195235039]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_56 : List (List Nat) := [[w500,w3,w4,w335,w2,w11,w46],[w28,w3,w4,w335,w2,w11,w46],[w398,w3,w4,w2,w11,w46],[w282,w3,w4,w2,w11,w46,w624],[w282,w3,w4,w2,w11,w46],[w338,w3,w4,w2,w11,w46,w624],[w338,w3,w4,w11,w46,w624],[w3,w4,w2,w25,w11,w46,w624]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_56 : LevelN true s12_T 7 s12_d_7_56 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 409 [1463611465381536806,13007675009296993089,4891486086619079749,5525336495038261426,4745350643255124107,12948934005925719542,12312709928585991779,9246170100860321458,16959903081214697230,4262019102379641067,4317558871788543979,14685090068326726635,17360098702823174212,4678879144852548781,7214113444766547636,13128690132752413284,15149529575031778912,16097566461138089474,7218821756005278881,1769336050995371086,7072380131371000898,1885457892652423188,16073668411253645704,4702850118315152535,12831174999436352223,12860624626391054000,16098967009050563600,9309229273436871130,17459916590338355585,16223165086979756605,12536017240150605301,12817559463055541421,1737941294019910561,5349856035098190209,12761911711894661284,2744422852664630177,9075074737222600230,16748395812760953193,14820767086772642400,15771399924116610977,16474418188415146890,4656973655458489504,1151352846]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_57 : List (List Nat) := [[w28,w3,w4,w2,w11,w46,w624],[w3,w4,w2,w267,w11,w46,w624],[w3,w4,w2,w267,w11,w46],[w268,w3,w4,w2,w11,w46,w624],[w268,w3,w4,w2,w11,w46],[w3,w972,w2,w11,w46],[w3,w290,w2,w11,w46],[w3,w4,w2,w11,w935,w46],[w3,w4,w2,w935,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_57 : LevelN true s12_T 7 s12_d_7_57 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 371 [7359723664623644150,12806019178059181553,16924318401705952385,16107544021746060834,4584096913200288392,5173192374531369695,2757456690323394122,18020004777844547110,13289469340127238525,9808358463691955073,5333391037604689060,410569165890510628,16077288476993515531,6605192014777420323,9075281222479769648,9235086183400267945,5737007446871743984,13871231853153071328,9077592335828664320,11855741721908052266,5308503570427994628,5336284088766410228,8568907122306075150,9128227134067516383,13091395150540340727,9548770788942434551,3364930622133760522,4912324244294221303,18049468392689871506,16103246768187717773,12269189990843053561,2199417011743125988,12534723836485993953,16761894125590274974,2192103888296783349,4494786930196505064,16734834216531792360,2183659641310670943,8206698623887650295,16221550131235907084,9416451011391741573]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_58 : List (List Nat) := [[w3,w4,w2,w292,w11,w46],[w3,w4,w2,w292,w46],[w3,w4,w2,w11,w46,w624],[w973,w338,w3,w4,w11,w46],[w973,w3,w4,w2,w25,w11,w46],[w973,w28,w3,w4,w2,w11,w46],[w338,w3,w401,w4,w2,w11,w46],[w3,w401,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_58 : LevelN true s12_T 7 s12_d_7_58 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 334 [16576358662002344422,18342001507449249419,292171854221729797,6800972129713708814,16924250348101439976,12746888364035677806,1238737523348244064,17582303650624587752,14618682938526016685,16077307400623253640,12534356549141655802,4768825890759043135,16117051071070188610,16924333533229173482,310162196324545538,12788835636733961280,4903957674136912103,18077218307385003594,2604450223769706309,16924408969875671876,17313106551208209227,12534221098063294125,13742765859676758671,14684868693928658062,16456062830865869803,12747022227767758432,3151106727662713776,16117816795854777846,7683667746570042079,2190402440387276558,7233486886646227423,9944156880750225542,17755532649149130854,17502924726876944925,11664059967936864349,13131286002098290175,855406903256886880,8123919833692847605,9658920162875149279,9862807637580296678,13688099846319385525,43148845712]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_59 : List (List Nat) := [[w534,w338,w3,w4,w2,w11,w46],[w338,w3,w4,w306,w2,w11,w46],[w3,w4,w306,w2,w11,w46],[w718,w338,w3,w4,w2,w11,w46],[w397,w338,w3,w4,w2,w11,w46],[w338,w3,w4,w2,w11,w514,w46],[w3,w4,w2,w11,w514,w46],[w396,w338,w3,w4,w2,w11,w46],[w338,w3,w4,w453,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_59 : LevelN true s12_T 7 s12_d_7_59 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 470 [2747507394419034982,5971599047623031323,1973257352246922856,7090456153182085562,1017584180096005814,12784365710908191003,17373774516700888566,7740402026082847261,1754607190949305105,1734319525198690945,13164270037725471083,855520150816939856,18388164559479184925,18388034885826638157,16108833626930673245,3320025155369834120,855520559347599027,16095328588472520798,13686751387176533771,1973055044058288417,1881275060767887793,12814414100127750926,11651123458243682065,12759173944841411099,1592939177342726577,1968563357903559531,17415607637985063354,7717880151397875629,7629930984246811,1992490453967788827,3219223672048508686,13689284436899708410,14555892130409552737,1904780609705926562,1982852336281036767,13689283820655603946,14496008708339026033,8620332648988180386,16114080691284020138,8493556334639368219,9076788064972221072,13730905243275376490,18049013194867449337,1490122510657280685,12419484461272582700,8695074152215354335,13686920860948525220,1951854904521514945,12804034670687412075,17266222328043388401,4259243810787162591,6548077597507152667,17419555778924093884,3435666943039449389,12397248297871322618,11529701774761896587,3161360611556588059,11685678933304388193,1982740015906761695,12533775165118760987,1119746623]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_60 : List (List Nat) := [[w3,w4,w453,w2,w11,w46],[w338,w3,w4,w2,w25,w11,w46],[w338,w3,w4,w2,w11,w46,w394],[w500,w338,w3,w4,w2,w11,w46],[w28,w338,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w402,w46],[w3,w4,w2,w11,w402,w46],[w3,w4,w2,w25,w11,w391,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_60 : LevelN true s12_T 7 s12_d_7_60 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 480 [17296928366048436043,628996173804360381,1683770910120561438,3491061501311971376,17920351282750226480,16071103627733487245,1009941141515013369,10063487846693335048,12181074980781370890,7675328538075042,18059575814736951464,10583359867637637565,1887920814513971044,1984586043853777887,11821563886364114426,2173625257613566180,8089755576466259449,985712941992258567,14032637276073640162,16072865602179490860,7216715684877584330,1244368702685306689,13689287158559949240,11683639985382668817,1990016055601570532,18387035507533580168,16096777599453168573,15744007310828528187,2013599354219913089,855449339303377887,6769503836944281082,2008454920419953005,13742782499768754043,16087770418837977854,9862806759086993444,16955690492113165815,16188834596533871780,8493590083263389728,9074880508868681474,17315121875066859643,11867126502671483837,665370564047538779,17601386767079556272,14538282731407848253,44081810549742633,423072462510359115,411031391692518843,16083674385755318239,5420992408305138235,11087618240631552991,13688773555209821960,4314250005856837587,813744787922494910,14175427131122692608,16072489167291026217,1108938775227922097,17481599303992729350,16077299474559009981,11069269235467159735,12722860195690364400,5467092505860922277,16081800938158682114,13249383788492882763,6]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_61 : List (List Nat) := [[w3,w4,w2,w11,w391,w46],[w486,w3,w4,w2,w25,w11,w46],[w3,w4,w2,w25,w11,w403,w46],[w3,w4,w2,w11,w403,w46],[w990,w3,w4,w2,w25,w11,w46],[w500,w3,w4,w2,w25,w46],[w500,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_61 : LevelN true s12_T 7 s12_d_7_61 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 413 [8875181673048569259,8304057700639920863,6535250072036115983,17730483432805097227,17702303637009542477,13042518283753590109,17702333714289864202,13405772572271895709,12492410904646442759,16103593251823148933,14918872737496282,17459293607157498795,17670633248564121469,12299333518306964000,17341972274379142586,16087576899285541003,16069607888184326321,12330304593763896627,12688524342220992736,16113890787712376327,3737712504577394834,8533752523124810254,12725903643607612912,11664499922123487914,17332681554629882592,13687249384209700029,16099141917997990116,16514121171394215345,13273197759002794779,12808046983449893637,5617590018860432880,6769392601102506813,12096396362068466589,7748599222629006847,13688325048893305267,13375117729785146133,13459816019057580800,584060927753696689,18251927116073339040,13284354158684521389,746377846278213873,16198305057163047072,6559030399792858545,12107936051078716320,1058592914673803744,6620078156072311775,16169538892282052084,17430089468450177203,16437586027392727389,144308977031978497,9076150586699680526,935023623162421328,2180270389562574862,4746827275537459851,4448286]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_62 : List (List Nat) := [[w28,w3,w4,w2,w25,w11,w46],[w28,w3,w4,w2,w25,w11],[w28,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w46,w394],[w3,w4,w2,w25,w11,w394],[w3,w4,w2,w25,w46,w394],[w737,w3,w4,w2,w11,w46],[w3,w1174,w4,w2,w11,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_62 : LevelN true s12_T 7 s12_d_7_62 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 426 [10790053355724324338,18066685397286204383,13449361156143560125,3737709049310888005,6295456911636515593,17943387508933180912,15329673455368499085,18067507052760920299,890550818381127597,5439886416831969038,7773066144012786655,17945819628511955968,12190675351752141597,16116853510984561632,16099810905667013222,1638730549847524874,12731889505391599372,8327735699245601648,13046782275736747512,876267620330955918,10539585037509525698,11051560239597795787,563141230019010372,4900053481149086655,2469133826109080576,13249309282855223876,13662196430183566834,3181157551215342666,12533577883723685632,4629947413085963468,4667345445012663263,3310887428232704512,7412831056860405945,5092997098535214603,7772982103495851504,6785899751884111350,6769092617786622496,13686657443164512189,9709187830966378292,12534647356012150256,14248813724339463388,1012021148045270852,2531799104294691044,16288156605468315176,801656404699717824,13987689931648923618,7922614901226167794,9862816723412442921,16081230216046986281,4930918503109896618,306375628515218498,3334767625249879188,16469915173163995971,0]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_63 : List (List Nat) := [[w218,w3,w4,w2,w11,w46,w394],[w218,w3,w4,w2,w11,w46],[w3,w4,w993,w2,w11,w46,w394],[w194,w3,w4,w2,w11,w46,w394],[w194,w3,w4,w2,w11,w46],[w500,w3,w4,w2,w11,w394],[w28,w3,w4,w2,w11,w46,w394],[w28,w3,w4,w2,w46,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_63 : LevelN true s12_T 7 s12_d_7_63 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 402 [536093624166007266,6769548017403510852,17602253055108544989,5578798068293813949,3178967283371936548,17723562262939975858,2374911640907123047,13969974973908137273,13980912614903773472,17695280795035314471,9076325088767896925,8958192465967184204,14032640603136384921,13689047887872486367,10577122168047657686,4630834495610426393,9548445360078058540,2370277750430490412,8089756096840726814,2612336841180857351,14143409957529480089,16087275541891792450,13687419890403918459,12905921399475870535,16444531746425781750,11893755745469628848,13969928738585215416,17492568289244769059,2612828941650680109,11848391940190363499,17601961163900189291,12536351951521773981,7773109267274144598,18303328033693365321,12186250073618822145,4746827275544456698,2172560068617437214,1009588583586568087,16110582681932415714,16088242955889375417,1010003434477453691,17840894535916052258,14248813797353953213,17953288057485790276,13688378838000148061,250859341931734]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_64 : List (List Nat) := [[w3,w557,w4,w2,w11,w46],[w500,w3,w4,w180,w2,w11,w46],[w500,w3,w180,w2,w11,w46],[w3,w4,w180,w2,w11,w46],[w3,w180,w2,w11,w46],[w500,w3,w1007,w4,w2,w11,w46],[w500,w3,w1007,w2,w11,w46],[w3,w1007,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_64 : LevelN true s12_T 7 s12_d_7_64 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 391 [153139510818775264,3522596602082616352,12826393448616424066,15038115368956594976,16069085667408109040,16069481328458725575,2451119437294654490,12733855347297493024,13686448822937317432,12275227019823956037,13450195880456189663,148060295957585416,16072788207832400398,16072800045317885307,17430089468450178395,16437576290701866941,16091964267286502913,5814727858520728769,2935768115160231023,2541119843209719282,6243642246747538464,7923472688217318879,4098147295037816903,16091894025446535183,17549365581076542215,12683134035363711165,627437268223779896,4925775865123390603,10078816873267903984,16079085280216997671,17457113395724484770,16120843749958850749,17362377067686988939,1936269697138056077,16088261592867057142,15617903263475502635,17789089893877451743,1216173925939032836,12155221863582142571,629000579961456826,1009384677062075422,73473626363260930,6783597520792554463,4746947571843219936,1288948548217462814,16367279523541938206,10711384219161]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_65 : List (List Nat) := [[w500,w3,w4,w2,w1005,w11,w46],[w3,w4,w2,w1005,w11,w46],[w500,w3,w4,w1164,w2,w11,w46],[w3,w4,w2,w25,w11,w46],[w3,w4,w2,w11,w46,w394],[w500,w28,w3,w4,w2,w11,w46],[w500,w28,w3,w4,w2,w11],[w500,w28,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_65 : LevelN true s12_T 7 s12_d_7_65 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 426 [15545859097705324576,9946830963493268224,12288984332656959232,2180270277789850591,1956447334287163616,1948687270813197023,13687173599799435999,7720368239259021369,1946665216857807643,7754211129407960755,11651621590884697776,9980451770555730688,6620018889823128320,172997019285975110,11534001115997188118,4477772144466262495,4899949671457991307,703303347846922464,1011552759323410443,7921884914808202306,5382048446370820350,9263796614802869748,16187139586664428000,153225886919819458,10937312799948321508,17595814651361718316,9287692247433781117,868702164054486516,2325755128753102340,61007457280786464,1058444584742927865,2998235342451975182,10087075780713483038,4908961106154465931,4940453799120068354,8551765161252399583,19173327857626608,16082038119984765919,9123130832418897051,17439080819229096313,16152773533650553885,16088087146436471441,4630828793810776235,64192288601456116,12384655082336665076,16085377869070405153,13688317093227656363,2369063544708390778,7922183014316106846,404909121508]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_66 : List (List Nat) := [[w28,w3,w99,w4,w2,w11,w46],[w28,w99,w4,w2,w11,w46],[w3,w99,w4,w2,w11,w46],[w99,w4,w2,w11,w46],[w692,w28,w3,w4,w2,w11,w46],[w28,w68,w4,w2,w11,w46],[w490,w28,w3,w4,w2,w11,w46],[w28,w3,w4,w189,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_66 : LevelN true s12_T 7 s12_d_7_66 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 521 [13982680951483206695,18134834248961536544,16914943771431389885,16129006488176798687,905445359618586715,868167981535290079,16078499316205108727,8493521154562114596,18354714666959232918,8377274413386544685,17858988056720228364,16094648944656640141,796587569824345435,13688475279531163127,16099170163059718475,16112680962747135931,16107051464018229947,13690480932564104827,16113241611671828885,13686663430440615611,2471903542033976348,14399379360588244191,7924486369228668400,17910245590535469463,13393488266996452857,12537364814339170169,18077428760648015723,16554659779255123447,15689970025182510583,14012455394845240287,3310357668461146304,13889811732634845744,8376115592665116144,16078064847886008514,14690532381254494675,14690720122944610101,17886953892823743991,16121969657767767229,12745402590171479243,15906134106424000704,17559630465015346096,16074629035545545069,13018181536817478280,2575683912658431475,17348473089633271282,16072711551489928381,13687525444100682203,16099733084728713037,4463845546632541156,16107790336371133597,7924777194821122277,9862641901031120729,10492819753163001339,18166077975134841311,16086204757632321197,13686786573929938906,7773100523027947413,8750894156688175649,16100618168822390649,7196484416082671939,8780857611310383735,8750713648633553467,1638730557367499487,16112432369715371788,9069088139437374427,16996444101051006454,6620192212466688944,13889678022170913231,2360099563450928160,9076885999423715614,12240540316651722653,17346422600504406966,13687068047070432173,3358523199151923109,16996337319963398007,8641137437995444082,12866214763922172127,3132020160813850487,3708501803818212319,11223497672158705329,16702577207042788855,13689724469158526448,16111554815567305019,17956108864989787115,3124336020363497149,10913951289745195487,17985034393464043231,5264349241714244253,13465640035166390644,15768424089]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_67 : List (List Nat) := [[w3,w4,w189,w2,w11,w46],[w92,w28,w3,w4,w2,w11,w46],[w28,w3,w607,w4,w2,w11,w46],[w1006,w28,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w230,w11,w46],[w3,w4,w2,w230,w11,w46],[w396,w28,w3,w4,w2,w11,w46],[w28,w3,w4,w984,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_67 : LevelN true s12_T 7 s12_d_7_67 := levelStep_fast (nl := 2963) (nx := s12_x_6) (decHints s12_P 539 [819305347104216409,10518547118029716985,17951121950203518923,2374935624003063117,16093994411852957919,3786956835470548086,10910497147115331477,10977220487404707672,9718648548393718867,10676591730701341523,16924469862899759839,16112573106052005040,16104518186673085083,16996435009347221739,8929476888610389497,15555236841375833591,14372318880699643765,10943903179926781435,16702582095053908959,8236511526264733168,16698131322318284255,13690287419114044912,10230381596216367451,7718303206959429616,11038019080458135833,8723113812333962463,16087994072656959455,11059670664759449990,6538647120945654239,8646557189045292919,14618534768706941122,4284654624011116405,16965474408413445087,4277028181949610975,13686694266119895019,16134917486714764138,17563717350262175931,16050253940921204157,12534000516188780395,8926019828637952933,17436775759730387623,16563974005403407421,11015749154402721691,17826001552841504625,17312890251884088237,13542548027541307325,18057110112476244703,13165061650688735933,3310621487138976190,6898939566817483718,11334983818349395450,1998012698930306875,16076503453133102875,16115845253586599141,2994324668455711703,1989075868495437675,15108998108843734287,13104032266661047802,11825198017469857457,11383862767853390559,8926029026690604010,18149350949392211879,16111470172473114103,7773066704071391739,16132366619568371570,8771850967256104730,1979217236295807927,1043704677813344991,2656973846592499194,12384633433461062010,4304242723390218088,12856614875777033787,16135129421000846846,12712499756069157883,16990836419393108773,11438575567740140511,9416454984716565689,12806512498752556724,4314426364593364862,17995815095972052469,633823]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_d_7 : List (List Nat) := ((((((s12_d_7_0 ++ s12_d_7_1) ++ (s12_d_7_2 ++ s12_d_7_3)) ++ ((s12_d_7_4 ++ s12_d_7_5) ++ (s12_d_7_6 ++ s12_d_7_7))) ++ (((s12_d_7_8 ++ s12_d_7_9) ++ (s12_d_7_10 ++ s12_d_7_11)) ++ ((s12_d_7_12 ++ s12_d_7_13) ++ (s12_d_7_14 ++ (s12_d_7_15 ++ s12_d_7_16))))) ++ ((((s12_d_7_17 ++ s12_d_7_18) ++ (s12_d_7_19 ++ s12_d_7_20)) ++ ((s12_d_7_21 ++ s12_d_7_22) ++ (s12_d_7_23 ++ s12_d_7_24))) ++ (((s12_d_7_25 ++ s12_d_7_26) ++ (s12_d_7_27 ++ s12_d_7_28)) ++ ((s12_d_7_29 ++ s12_d_7_30) ++ (s12_d_7_31 ++ (s12_d_7_32 ++ s12_d_7_33)))))) ++ (((((s12_d_7_34 ++ s12_d_7_35) ++ (s12_d_7_36 ++ s12_d_7_37)) ++ ((s12_d_7_38 ++ s12_d_7_39) ++ (s12_d_7_40 ++ s12_d_7_41))) ++ (((s12_d_7_42 ++ s12_d_7_43) ++ (s12_d_7_44 ++ s12_d_7_45)) ++ ((s12_d_7_46 ++ s12_d_7_47) ++ (s12_d_7_48 ++ (s12_d_7_49 ++ s12_d_7_50))))) ++ ((((s12_d_7_51 ++ s12_d_7_52) ++ (s12_d_7_53 ++ s12_d_7_54)) ++ ((s12_d_7_55 ++ s12_d_7_56) ++ (s12_d_7_57 ++ s12_d_7_58))) ++ (((s12_d_7_59 ++ s12_d_7_60) ++ (s12_d_7_61 ++ s12_d_7_62)) ++ ((s12_d_7_63 ++ s12_d_7_64) ++ (s12_d_7_65 ++ (s12_d_7_66 ++ s12_d_7_67)))))))
set_option maxRecDepth 16384 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_0 s12_l_7_1) (LevelN_append s12_l_7_2 s12_l_7_3)) (LevelN_append (LevelN_append s12_l_7_4 s12_l_7_5) (LevelN_append s12_l_7_6 s12_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s12_l_7_8 s12_l_7_9) (LevelN_append s12_l_7_10 s12_l_7_11)) (LevelN_append (LevelN_append s12_l_7_12 s12_l_7_13) (LevelN_append s12_l_7_14 (LevelN_append s12_l_7_15 s12_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_17 s12_l_7_18) (LevelN_append s12_l_7_19 s12_l_7_20)) (LevelN_append (LevelN_append s12_l_7_21 s12_l_7_22) (LevelN_append s12_l_7_23 s12_l_7_24))) (LevelN_append (LevelN_append (LevelN_append s12_l_7_25 s12_l_7_26) (LevelN_append s12_l_7_27 s12_l_7_28)) (LevelN_append (LevelN_append s12_l_7_29 s12_l_7_30) (LevelN_append s12_l_7_31 (LevelN_append s12_l_7_32 s12_l_7_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_34 s12_l_7_35) (LevelN_append s12_l_7_36 s12_l_7_37)) (LevelN_append (LevelN_append s12_l_7_38 s12_l_7_39) (LevelN_append s12_l_7_40 s12_l_7_41))) (LevelN_append (LevelN_append (LevelN_append s12_l_7_42 s12_l_7_43) (LevelN_append s12_l_7_44 s12_l_7_45)) (LevelN_append (LevelN_append s12_l_7_46 s12_l_7_47) (LevelN_append s12_l_7_48 (LevelN_append s12_l_7_49 s12_l_7_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_51 s12_l_7_52) (LevelN_append s12_l_7_53 s12_l_7_54)) (LevelN_append (LevelN_append s12_l_7_55 s12_l_7_56) (LevelN_append s12_l_7_57 s12_l_7_58))) (LevelN_append (LevelN_append (LevelN_append s12_l_7_59 s12_l_7_60) (LevelN_append s12_l_7_61 s12_l_7_62)) (LevelN_append (LevelN_append s12_l_7_63 s12_l_7_64) (LevelN_append s12_l_7_65 (LevelN_append s12_l_7_66 s12_l_7_67)))))))
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 511 = s12_d_7.length := by decide +kernel
def s12_d_8_0 : List (List Nat) := [[w3,w4,w1,w2,w11,w46],[w501,w3,w4,w2,w11,w46],[w3,w4,w2,w54,w11,w46],[w135,w3,w4,w2,w11,w46],[w3,w4,w2,w11,w568,w46],[w171,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_0 : LevelN true s12_T 8 s12_d_8_0 := levelStep_fast (nl := 511) (nx := s12_x_7) (decHints s12_P 349 [12767154297392807435,7363775983851271136,17559803362072826099,3424607048266170163,18239444702554182643,3414849329309437762,16282623255578113014,13039791165813289247,17883710515024655094,3594069365772533553,1025799329808265486,13717698652649961855,9165778397183029472,17393290306996100666,16193958053787262903,853418800895953799,17741521236406462478,15640423119546889811,1012176379563281905,17764000569663479656,17358608053110708749,16076989644279965392,11100802026373117600,16191301034746886155,11591999954442194560,12884533056087461515,2200255499890004144,501562282086883713,13694158894962046159,17734625529269632847,12744912038282477553,12744971101334605305,9002853150236824316,1006036615855272287,1006203633032558156,12463399672026727978,18140744550466719222,18428975678004191032,15050798017610309580,7858207202279755251,53848629868744927,17815970543122058739,328706757706890509,15920892090082946319,13123305635063992015,16192286938189068512,17910541312826249056,16122339108384731288,16203776009342774496,17350394156310126446,888630]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_1 : List (List Nat) := [[w3,w4,w2,w11,w46,w36],[w176,w3,w4,w2,w11,w46],[w3,w15,w4,w2,w11,w46],[w3,w4,w2,w10,w11,w46],[w21,w3,w4,w2,w11,w46],[w19,w3,w4,w2,w11,w46],[w3,w784,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_1 : LevelN true s12_T 8 s12_d_8_1 := levelStep_fast (nl := 511) (nx := s12_x_7) (decHints s12_P 399 [853417701251418891,795807772422082398,17757427205704475759,16113613354599153421,1007945258344053488,16136131328530662367,7233064535621332976,16134418817715036463,17726695092801893377,16203745648192753494,17429135075132317169,16122919592021396294,16149330497009679617,17298853410811871711,2806325167567794725,13001611740351372786,17749000540552913120,2159316823916535654,1287855355845354145,2517826643735569005,2175435857990787551,3329820449571343926,16366676917310398008,2440685133640113649,9935929471429185077,17879817317846736686,1419229792722457117,821131848079271990,6849401607699953169,1382186413050633718,15140522715365061535,5328287780495786211,17357368778691309793,5706938078864544541,7142131974572023280,1360943654775501279,10600893957848035555,12906736967598600419,4567079626491724259,16097818760376803181,16411994397526078737,1793309999713781493,4746517059153813272,9802944984749992433,17359182066900012593,17359217251272115229,6800972424446960669,9309275992217585715,4746657796508999518,4269939321989242361,580844436948509451,16386057039673948175,1025767242031227667,4485094705180000735,23044689462441887,86495]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_2 : List (List Nat) := [[w3,w4,w2,w11,w38,w46],[w105,w3,w4,w2,w11,w46],[w124,w3,w4,w2,w11,w46],[w3,w27,w4,w2,w11,w46],[w3,w4,w2,w11,w46,w528],[w623,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_2 : LevelN true s12_T 8 s12_d_8_2 := levelStep_fast (nl := 511) (nx := s12_x_7) (decHints s12_P 387 [6852929694678880499,18125017833342181311,16072216028873088779,13326397567678673745,3593647785983942143,17388282657655173916,16115835588048969622,17412356490955536465,2157874154515182877,16070565302745661925,2157894784038596961,2157600383141273398,16106594037783982438,16120346380301367649,16128229329990450529,2158193849688519025,7430362189698031431,17525773554571849955,17357865951481263901,15123384640711399197,1004823400580582897,2159162742976486815,2158879772991742887,8205531162084499399,17300610887351995151,8205300107634793587,11458144672411416599,9358277844117895189,17906839514377625077,10439084299850586141,18284857114355572173,17523841739245006605,5040556155033702294,9358418581634162163,17435718882183475229,185174358668347677,16082551395956527583,3509160863655212433,1583527508533526302,1287921341753364381,10511135689225092666,11033242086418615863,10511170883814306099,10511323593636388410,2611875105144905212,14925332828388384531,2356756943296676911,4058270141610168799,18131267426261873759,16076900249787670473,11664063634465559201,16094209169823844372,17915846277856097953,4715795796469979677,2178794302012783263,4481276121897104139,2161342850841185841,3580888417576281082,10156213171848420851,2160570191132364274,12817038153935610171,5]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_3 : List (List Nat) := [[w30,w3,w4,w2,w11,w46],[w3,w4,w22,w2,w11,w46],[w3,w4,w2,w11,w80,w46],[w943,w3,w4,w2,w11,w46],[w34,w3,w4,w2,w11,w46],[w3,w4,w335,w2,w11,w46],[w3,w4,w2,w11,w46,w624]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_3 : LevelN true s12_T 8 s12_d_8_3 := levelStep_fast (nl := 511) (nx := s12_x_7) (decHints s12_P 443 [16103497837976685420,14554401492194097329,12817133617538052575,2159494927228804602,12817203986222407627,873123772217630206,7828935446434529759,17780612620772047859,14919852500354821160,9724347046466371436,2158250194596126513,4368414617899229111,2157554203600035315,13970103308793016636,11249420955803196918,16590839606787408358,16105869257690153861,2246880467686951873,13969900571132366472,15122812571953789070,17762596394013679360,7260048219097664013,1005096422756704479,7264833127513634346,5899460500346858287,9358418581635014139,2158091321135199005,16074087999588130669,18261965630426612417,9930964402724379933,16072937853646721503,2161395630602058961,16275760692284481533,16095335055867501042,2159724371334002401,1745157012620097694,16857229483863191784,6982946129360253160,16005216830080804958,1089307747253350888,4548058319357173935,16091112923412746480,15123042413261555185,9159742951078291193,12618516548186337759,7522842507746210271,1287854679121750479,1793309997936009101,2198283292365419087,15490275787035353567,2159720241629352415,17428911994809546959,9360186665022447375,828864779785889803,4042042643568943592,16730923141280175080,4505010161340919280,3312119208267350751,2447319566834130816,17153637778454898710,17441155268589528646,17394623533855322157,17595928910598633501,12474399591127527874,17908004127381593592,207130595893960749,1237914028628469237,6781845105951249119,16740211814559587828,0]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_4 : List (List Nat) := [[w973,w3,w4,w2,w11,w46],[w338,w3,w4,w2,w11,w46],[w3,w4,w2,w25,w11,w46],[w3,w4,w2,w11,w46,w394],[w500,w3,w4,w2,w11,w46],[w28,w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_4 : LevelN true s12_T 8 s12_d_8_4 := levelStep_fast (nl := 511) (nx := s12_x_7) (decHints s12_P 431 [17404222380112773304,1359891948566079562,1359923199710670328,16581833706108221579,574120435459890821,3310184067481304900,17514699186281570066,16091974945128526381,3311939992425795889,17808041183467986881,12654584958826807853,17762596325278915320,7692393768829721101,10237209036490531039,16073507457462114321,12649434736464172193,8860980013192575106,13473274552481751775,11592156279858540444,16069738407161297350,13897829582145962290,134998831969089787,2159513267030849989,16082481941524373283,2157290944686060082,2159865108956573768,2160480833639411911,16104991143392042874,17331877625981695282,2161114155356909594,3312119211766968558,16080085711334702849,16123781614761867570,9155592504638045490,10439101077914639090,3296880322325413671,5552362244274400399,16109971734808961204,2159548447426736945,10511356579060768517,3312329215630188018,2607007221726266132,18361702403196273375,16088124703930179577,5035551359851429154,15217089483029884408,9217448912653005535,5742022652063644404,4818606070538253023,4818622950680878858,17358049429564629755,3310995846161686441,2157282692999118869,5971535544882225055,17493091894014422853,13614483870309020172,16070244393749332482,8205446304648524097,17333262000952827662,5261012509873143069,5971749965279570676,17343583522778328567,16124344598320358701,3310359511959469394,7124466336730385397,6277441061600505329,7124559795221455583,11393535735856770550,5971767558935241439,5696021284563966710,17350575919274127564,8001996036755098732,2157441932849895667,17771014042859724546,7052556689062470685,5268634946946670077,17704177394471834079,16072817044577295389,1165851773681463777,13470687672204395231,5971767558929907119,10251542015479]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8 : List (List Nat) := ((s12_d_8_0 ++ s12_d_8_1) ++ (s12_d_8_2 ++ (s12_d_8_3 ++ s12_d_8_4)))
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := (LevelN_append (LevelN_append s12_l_8_0 s12_l_8_1) (LevelN_append s12_l_8_2 (LevelN_append s12_l_8_3 s12_l_8_4)))
def s12_x_8 := toC16 s12_d_8
theorem s12_n_8 : 32 = s12_d_8.length := rfl
def s12_d_9 : List (List Nat) := [[w3,w4,w2,w11,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelN true s12_T 9 s12_d_9 := levelStep_fast (nl := 32) (nx := s12_x_8) (decHints s12_P 40 [13406947332846526219,807253444431397360,4553977461115761727,9580334886131057141,17816067460671337775,4544692910103809923,2447477376839295993]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 10 := lowSearch s12_B s12_l_9 (by decide +kernel)

def stop_T : Nat := 2459579122175651454
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,10,[0,4,5,2,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,10,[0,4,5,2,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,4,6,10,11,13,16,18,19,20,25,29,34,35,42],[0,7,8,12,14,15,22,23,24,26,27,28,32,36,38,51])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,16,64,1024,2048,8192,65536,262144,524288,1048576,33554432,536870912,17179869184,34359738368,4398046511104]
def stop_QM : List Nat := [1,128,256,4096,16384,32768,4194304,8388608,16777216,67108864,134217728,268435456,4294967296,68719476736,274877906944,2251799813685248]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w11,w46,w1175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [204768]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15987164951533900161
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 13) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130701__k13

theorem PEqualNP.Outside.V_meta_130701__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987164951533900161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987164951533900161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130701__k13.upper, PEqualNP.Outside.V_meta_130701__k13.lower⟩
