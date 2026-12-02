import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128899__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 12731870419501494448
def w2 : Nat := 16927600444109941482
def w3 : Nat := 17361641481138401520
def w4 : Nat := 17216961135462248174
def w5 : Nat := 4919131752989213764
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3472328296227680304
def w8 : Nat := 14757395258967641292
def w9 : Nat := 17506321826814554866
def w10 : Nat := 723401728380766730
def w11 : Nat := 18085043209519168250
def w12 : Nat := 18229723555195321596
def w13 : Nat := 868082074056920076
def w14 : Nat := 11719107999768421026
def w15 : Nat := 11574427654092267680
def w16 : Nat := 14719114078010526788
def w17 : Nat := 17348130476094714048
def w18 : Nat := 18422818335611355050
def w19 : Nat := 1102272828147502924
def w20 : Nat := 3684563667122271010
def w21 : Nat := 18374966859414961920
def w22 : Nat := 66429108131463404
def w23 : Nat := 17339123139398922400
def w24 : Nat := 18216212550151634124
def w25 : Nat := 18420566501437407138
def w26 : Nat := 66992066674950382
def w27 : Nat := 18413248040372076424
def w28 : Nat := 28710885717835878
def w29 : Nat := 18403677745132797798
def w30 : Nat := 7378697629483820646
def w31 : Nat := 3674993371882992384
def w32 : Nat := 9838263505978427528
def w33 : Nat := 18420003542893920160
def w34 : Nat := 1080880403494997760
def w35 : Nat := 1084258154755919628
def w36 : Nat := 3688504376926679856
def w37 : Nat := 18384537154654240546
def w38 : Nat := 18394107449893519172
def w39 : Nat := 18397485201154441040
def w40 : Nat := 17637491167447020740
def w41 : Nat := 14766965554206919918
def w42 : Nat := 5714029216392826700
def w43 : Nat := 12944105790396085154
def w44 : Nat := 5497853135693827148
def w45 : Nat := 18432388630850633676
def w46 : Nat := 47851476196393130
def w47 : Nat := 18389040823002136370
def w48 : Nat := 18430136796676685764
def w49 : Nat := 14178673876263027908
def w50 : Nat := 10137194492570012846
def w51 : Nat := 10127624197330734220
def w52 : Nat := 14738254668489084040
def w53 : Nat := 57421771435671756
def w54 : Nat := 1083695196212432650
def w55 : Nat := 13901135314323947754
def w56 : Nat := 18182435037542415444
def w57 : Nat := 14954993707731570570
def w58 : Nat := 17349256393181688004
def w59 : Nat := 18429010879589711808
def w60 : Nat := 4340410370284600380
def w61 : Nat := 67555025218437360
def w62 : Nat := 70932776479359228
def w63 : Nat := 17555862178641408930
def w64 : Nat := 14754017507706719424
def w65 : Nat := 1092702532908224298
def w66 : Nat := 17339686097942409378
def w67 : Nat := 886096747448503372
def w68 : Nat := 18225219886847425772
def w69 : Nat := 3720593013905437602
def w70 : Nat := 14974134298210127822
def w71 : Nat := 3508357643010846896
def w72 : Nat := 904111420840086668
def w73 : Nat := 18388477864458649392
def w74 : Nat := 18227471721021373684
def w75 : Nat := 913681716079365294
def w76 : Nat := 14748950880815336622
def w77 : Nat := 18172301783759649840
def w78 : Nat := 13522827173100698538
def w79 : Nat := 18162168529976884236
def w80 : Nat := 18351885559131995822
def w81 : Nat := 189717029155111586
def w82 : Nat := 17294086455919964160
def w83 : Nat := 9847833801217706154
def w84 : Nat := 3732415143318664140
def w85 : Nat := 3512861311358742720
def w86 : Nat := 219553831959921420
def w87 : Nat := 6153699838856156518
def w88 : Nat := 1093828449995198254
def w89 : Nat := 17357700771333992674
def w90 : Nat := 1097769159799607100
def w91 : Nat := 12659248767391674286
def w92 : Nat := 11574990612635754658
def w93 : Nat := 18442521884633399280
def w94 : Nat := 17330115802703130752
def w95 : Nat := 1083132237668945672
def w96 : Nat := 8391460049216894068
def w97 : Nat := 13310591802206107832
def w98 : Nat := 8594125124872206148
def w99 : Nat := 13513256877861419912
def w100 : Nat := 17908837185407744136
def w101 : Nat := 8606510212828919664
def w102 : Nat := 9869789184413698296
def w103 : Nat := 10342674360942759816
def w104 : Nat := 3327647950551526958
def w105 : Nat := 16348879061405328098
def w106 : Nat := 2516987647930278638
def w107 : Nat := 18226345803934399728
def w108 : Nat := 3526372316402430192
def w109 : Nat := 14699973487531969536
def w110 : Nat := 17159539364026576418
def w111 : Nat := 922126094231669964
def w112 : Nat := 1075813776603614958
def w113 : Nat := 17213020425657839328
def w114 : Nat := 17153909778591706638
def w115 : Nat := 16208139425533583598
def w116 : Nat := 5787213827046133840
def w117 : Nat := 2459565876494606882
def w118 : Nat := 17447774138291909154
def w119 : Nat := 15983518966682279376
def w120 : Nat := 2518113565017252594
def w121 : Nat := 3396328892856938274
def w122 : Nat := 17651002172490708212
def w123 : Nat := 17601461820663854148
def w124 : Nat := 13524516048731159472
def w125 : Nat := 4968672104816067828
def w126 : Nat := 5711777382218878788
def w127 : Nat := 17072280789786094828
def w128 : Nat := 18441395967546425324
def w129 : Nat := 18396359284067467084
def w130 : Nat := 3684000708578784032
def w131 : Nat := 17050888365133589664
def w132 : Nat := 6866968313454157644
def w133 : Nat := 11595820078744772844
def w134 : Nat := 12943542831852598176
def w135 : Nat := 14973571339666640844
def w136 : Nat := 14468034567615334600
def w137 : Nat := 3617008641903833650
def w138 : Nat := 70369817935872250
def w139 : Nat := 18431262713763659720
def w140 : Nat := 14073963587174450
def w141 : Nat := 3673304496252531450
def w142 : Nat := 18070969245931993800
def w143 : Nat := 18028747355170470450
def w144 : Nat := 14482108531202509050
def w145 : Nat := 14771469222554815742
def w146 : Nat := 14902075604643794638
def w147 : Nat := 18432951589394120654
def w148 : Nat := 57984729979158734
def w149 : Nat := 18377781652132396810
def w150 : Nat := 3675556330426479362
def w151 : Nat := 14846905667382070794
def w152 : Nat := 17709549861013353924
def w153 : Nat := 778571665642490574
def w154 : Nat := 4254277713131092746
def w155 : Nat := 15914838024376868060
def w156 : Nat := 18436892299198529500
def w157 : Nat := 61925439783567580
def w158 : Nat := 18414373957459050380
def w159 : Nat := 3679497040230888208
def w160 : Nat := 15875430926332779600
def w161 : Nat := 12649678472152395660
def w162 : Nat := 5826620925090222300
def w163 : Nat := 8309268101867795280
def w164 : Nat := 17207390840222969548
def w165 : Nat := 4957412933946328268
def w166 : Nat := 16915778314696714944
def w167 : Nat := 6123863036051346684
def w168 : Nat := 12541590431802895884
def w169 : Nat := 13416428008381659696
def w170 : Nat := 12249977906276641280
def w171 : Nat := 4551519824092217130
def w172 : Nat := 18206079296368868520
def w173 : Nat := 18378344610675883788
def w174 : Nat := 14770906264011328764
def w175 : Nat := 14703351238792891404
def w176 : Nat := 13890439101997695172
def w177 : Nat := 3511172435728281786
def w178 : Nat := 17316604797659443280
def w179 : Nat := 17364456273855836410
def w180 : Nat := 13891565019084669128
def w181 : Nat := 3472891254771167282
def w182 : Nat := 18220716218499529948
def w183 : Nat := 15982393049595305420
def w184 : Nat := 9857404096456984780
def w185 : Nat := 15402545749803718080
def w186 : Nat := 6124988953138320640
def w187 : Nat := 12176793295623334140
def w188 : Nat := 6704836252929907980
def w189 : Nat := 8444378152304670000
def w190 : Nat := 4543075445939912460
def w191 : Nat := 17564306556793713600
def w192 : Nat := 14970193588405718976
def w193 : Nat := 17197820544983690922
def w194 : Nat := 2497847057451721386
def w195 : Nat := 3529750067663352060
def w196 : Nat := 48977393283367086
def w197 : Nat := 12587190073825341102
def w198 : Nat := 18423944252698329006
def w199 : Nat := 45599642022445218
def w200 : Nat := 12288259087233755784
def w201 : Nat := 18441958926089912302
def w202 : Nat := 17357137812790505696
def w203 : Nat := 1084821113299406606
def w204 : Nat := 17362204439681888498
def w205 : Nat := 17352634144442609872
def w206 : Nat := 9570295239278626
def w207 : Nat := 6144129543616877892
def w208 : Nat := 18445899635894321148
def w209 : Nat := 13511005043687472
def w210 : Nat := 12144141700101089416
def w211 : Nat := 18369900232523579118
def w212 : Nat := 153687682371944994
def w213 : Nat := 6072070850050544708
def w214 : Nat := 12605204747216924398
def w215 : Nat := 11683078652985254434
def w216 : Nat := 12316969972951591662
def w217 : Nat := 12259548201515919906
def w218 : Nat := 17365019232399323388
def w219 : Nat := 17307597460963651632
def w220 : Nat := 18062524867779689130
def w221 : Nat := 768438411859724970
def w222 : Nat := 12658122850304700330
def w223 : Nat := 11577242446809702570
def w224 : Nat := 13892690936171643084
def w225 : Nat := 12252792698994076170
def w226 : Nat := 3038287259199220266
def w227 : Nat := 17361376567555522560
def w228 : Nat := 17546291883402130304
def w229 : Nat := 18422553903064813354
def w230 : Nat := 17338858569413427200
def w231 : Nat := 17351508227355635916
def w232 : Nat := 18420302068890865442
def w233 : Nat := 14719114627766340804
def w234 : Nat := 18446462603027742720
def w235 : Nat := 17510262536618963712
def w236 : Nat := 13902261231410921710
def w237 : Nat := 264913582878960
def w238 : Nat := 17347865768670265344
def w239 : Nat := 264707424448704
def w240 : Nat := 18432123923426184972
def w241 : Nat := 18422553765625859850
def w242 : Nat := 17359952605507940586
def w243 : Nat := 1083959766197927850
def w244 : Nat := 931696389470948590
def w245 : Nat := 13883120640932364458
def w246 : Nat := 17650737533785736260
def w247 : Nat := 18224955316861930572
def w248 : Nat := 18445336333753450410
def w249 : Nat := 4539697694678990592
def w250 : Nat := 13906201735056900300
def w251 : Nat := 18423944527576236014
def w252 : Nat := 17555650522653012770
def w253 : Nat := 1085085958162808814
def w254 : Nat := 4558838285157547844
def w255 : Nat := 17362502759520403524
def w256 : Nat := 13905638639074459818
def w257 : Nat := 18410996206198128512
def w258 : Nat := 18429010054955990784
def w259 : Nat := 18229458641612442636
def w260 : Nat := 17341937932116357290
def w261 : Nat := 18422537230001766400
def w262 : Nat := 1102537260694044620
def w263 : Nat := 264569985495200
def w264 : Nat := 18432124198304091980
def w265 : Nat := 883844913274555460
def w266 : Nat := 18432107379212156928
def w267 : Nat := 1084522862180368332
def w268 : Nat := 3642458685370572
def w269 : Nat := 1092966965454765994
def w270 : Nat := 17348991960635146308
def w271 : Nat := 17339421665395867682
def w272 : Nat := 47850926440579114
def w273 : Nat := 17360515564051427564
def w274 : Nat := 1128731879691390890
def w275 : Nat := 935636893116927180
def w276 : Nat := 902985503753112712
def w277 : Nat := 17519832831858242338
def w278 : Nat := 4549267989918269218
def w279 : Nat := 886361317433998572
def w280 : Nat := 66428970692509900
def w281 : Nat := 70932570320928972
def w282 : Nat := 17555861628885594914
def w283 : Nat := 14770906057852898508
def w284 : Nat := 18430136246920871748
def w285 : Nat := 14974187212207226862
def w286 : Nat := 13873550345693085832
def w287 : Nat := 913893097189854446
def w288 : Nat := 18227207082316401732
def w289 : Nat := 913681990957272302
def w290 : Nat := 9272560813396115694
def w291 : Nat := 13808668825947881250
def w292 : Nat := 18420565951681593122
def w293 : Nat := 18420002855699152640
def w294 : Nat := 1013027264596475630
def w295 : Nat := 868346781481368780
def w296 : Nat := 1057799378089938670
def w297 : Nat := 17483802935319261730
def w298 : Nat := 48977668161274094
def w299 : Nat := 922125269597948940
def w300 : Nat := 18412983607825534728
def w301 : Nat := 1083396670215487368
def w302 : Nat := 17361377048591859824
def w303 : Nat := 17329851370156589056
def w304 : Nat := 31790110981812464
def w305 : Nat := 17755149503035799142
def w306 : Nat := 18419738972908424960
def w307 : Nat := 3381691970726276846
def w308 : Nat := 12442333119093935116
def w309 : Nat := 16204198715729174752
def w310 : Nat := 17573313893489505248
def w311 : Nat := 1081144286285725440
def w312 : Nat := 11574251045037015040
def w313 : Nat := 18215947842727185420
def w314 : Nat := 16294835041230578210
def w315 : Nat := 18442520853841248000
def w316 : Nat := 12297641735351828480
def w317 : Nat := 12655131448532012800
def w318 : Nat := 15046755950319947984
def w319 : Nat := 22782911724974320
def w320 : Nat := 13902824189954408688
def w321 : Nat := 15924971278159633664
def w322 : Nat := 17483803485075075746
def w323 : Nat := 17501818158466659042
def w324 : Nat := 17528277210010547008
def w325 : Nat := 18441131122683023116
def w326 : Nat := 18419722480234004480
def w327 : Nat := 18414109524912508684
def w328 : Nat := 14763024844402511072
def w329 : Nat := 886659705991990350
def w330 : Nat := 18428746172165263104
def w331 : Nat := 18084954904991541930
def w332 : Nat := 723578337436019370
def w333 : Nat := 17365598692207165440
def w334 : Nat := 217003609227981730
def w335 : Nat := 18203827462194920608
def w336 : Nat := 17348991668577370112
def w337 : Nat := 264724604317892
def w338 : Nat := 17555299220097921952
def w339 : Nat := 12943964503151883042
def w340 : Nat := 5497994422938029260
def w341 : Nat := 614750729487779976
def w342 : Nat := 307375364743889988
def w343 : Nat := 18212834798890712256
def w344 : Nat := 1081145110919446464
def w345 : Nat := 18428729679490842624
def w346 : Nat := 18422537410390392874
def w347 : Nat := 18440833009002938346
def w348 : Nat := 18229670572478745804
def w349 : Nat := 868294004923223244
def w350 : Nat := 19140590478557252
def w351 : Nat := 13871298511519137920
def w352 : Nat := 11822129413226538
def w353 : Nat := 16888756304609340
def w354 : Nat := 3470639420597219370
def w355 : Nat := 18225782845390912750
def w356 : Nat := 4340357387568024588
def w357 : Nat := 4553208493564247808
def w358 : Nat := 890864985781894396
def w359 : Nat := 18158790778715962368
def w360 : Nat := 18229458985209826396
def w361 : Nat := 217016837727256490
def w362 : Nat := 17555594301531095040
def w363 : Nat := 1107604033614315520
def w364 : Nat := 267877110313890
def w365 : Nat := 17361376911152906320
def w366 : Nat := 14088037550761624450
def w367 : Nat := 14974187289516638208
def w368 : Nat := 17560379376136290304
def w369 : Nat := 3472540227093983472
def w370 : Nat := 14757170082422194176
def w371 : Nat := 3689292520605548544
def w372 : Nat := 890868301496647680
def w373 : Nat := 13889101254044418048
def w374 : Nat := 3472275313511104512
def w375 : Nat := 17578393774649966592
def w376 : Nat := 18206940643470347276
def w377 : Nat := 868346644042415276
def w378 : Nat := 3722844848079385514
def w379 : Nat := 14745010171010927776
def w380 : Nat := 13775712468136176
def w381 : Nat := 17351243468391579648
def w382 : Nat := 9851254819979178
def w383 : Nat := 18446479422119677772
def w384 : Nat := 17344206593972174848
def w385 : Nat := 18422537376030654498
def w386 : Nat := 18446479276090789674
def w387 : Nat := 17353776743182565376
def w388 : Nat := 17339421519366979584
def w389 : Nat := 264578575429794
def w390 : Nat := 281251638476748
def w391 : Nat := 281105609588650
def w392 : Nat := 14754016683072998400
def w393 : Nat := 18413546566369021706
def w394 : Nat := 1119724542995599242
def w395 : Nat := 18374686483949813760
def w396 : Nat := 48131851661541290
def w397 : Nat := 14747824963728362666
def w398 : Nat := 17578380520380888050
def w399 : Nat := 17578112299673190400
def w400 : Nat := 18433514547937607632
def w401 : Nat := 13893816853258617040
def w402 : Nat := 18442240478376099840
def w403 : Nat := 17341673319181189120
def w404 : Nat := 886308403436899532
def w405 : Nat := 18225166972850326732
def w406 : Nat := 4570660414570774382
def w407 : Nat := 18446476123584793676
def w408 : Nat := 14721365912184474700
def w409 : Nat := 216791953239585570
def w410 : Nat := 18384312854282122018
def w411 : Nat := 57646071807790284
def w412 : Nat := 4551506595592942370
def w413 : Nat := 13890452330496969932
def w414 : Nat := 14719114662126079180
def w415 : Nat := 18229459466246163660
def w416 : Nat := 868082898690641100
def w417 : Nat := 13854409755214528580
def w418 : Nat := 14983141634905919470
def w419 : Nat := 1148434397921283840
def w420 : Nat := 3686815501296218922
def w421 : Nat := 1103663315219972080
def w422 : Nat := 18442257314647904080
def w423 : Nat := 3095855377350570
def w424 : Nat := 67553994426286080
def w425 : Nat := 3079362702930090
def w426 : Nat := 3468387586423271458
def w427 : Nat := 14969981657539415808
def w428 : Nat := 4553155717006102272
def w429 : Nat := 18442256971050520320
def w430 : Nat := 868346918920322284
def w431 : Nat := 18224955041984023564
def w432 : Nat := 18229458916490349644
def w433 : Nat := 886361386153475324
def w434 : Nat := 13890227446009299012
def w435 : Nat := 18377782339327164330
def w436 : Nat := 18158738002157816832
def w437 : Nat := 14972796450256850698
def w438 : Nat := 4555970509723537162
def w439 : Nat := 17362783942439403520
def w440 : Nat := 14973922350163955466
def w441 : Nat := 18430135954863095552
def w442 : Nat := 4556251984700313354
def w443 : Nat := 4340569318434327756
def w444 : Nat := 17294086662078394416
def w445 : Nat := 22729997727875280
def w446 : Nat := 13889366167627297008
def w447 : Nat := 3720592464149623586
def w448 : Nat := 13889366098907820256
def w449 : Nat := 3472539952216076464
def w450 : Nat := 877652369296198702
def w451 : Nat := 18177931369194519620
def w452 : Nat := 18215934597048041472
def w453 : Nat := 13853283838127554624
def w454 : Nat := 4340973328828087358
def w455 : Nat := 4331403033588808732
def w456 : Nat := 4331965992132295710
def w457 : Nat := 4374187882893819060
def w458 : Nat := 18227206807438494724
def w459 : Nat := 17346441600464253114
def w460 : Nat := 45248064589447392
def w461 : Nat := 65866149587976426
def w462 : Nat := 18386788988828188458
def w463 : Nat := 12587260717447442158
def w464 : Nat := 11718966712524218914
def w465 : Nat := 18378345435309604812
def w466 : Nat := 17361376773713952816
def w467 : Nat := 4542512624835378986
def w468 : Nat := 881593079100607548
def w469 : Nat := 881857786525056252
def w470 : Nat := 18229458847770872892
def w471 : Nat := 18420285430187556864
def w472 : Nat := 17555298532903154432
def w473 : Nat := 17532780534761059072
def w474 : Nat := 18397484857557057280
def w475 : Nat := 17564305732159992576
def w476 : Nat := 17523773335504220928
def w477 : Nat := 18388477658300219136
def w478 : Nat := 17573876852032992226
def w479 : Nat := 17356872967927103488
def w480 : Nat := 17352369368298684416
def w481 : Nat := 6655207596575427596
def w482 : Nat := 881592872942177292
def w483 : Nat := 18175415446071413772
def w484 : Nat := 13848780169779658800
def w485 : Nat := 3513072623749755120
def w486 : Nat := 18172248801043074048
def w487 : Nat := 1094093157419646958
def w488 : Nat := 18441694081226510094
def w489 : Nat := 18441694218665463598
def w490 : Nat := 4768513211298032
def w491 : Nat := 18446479147241770764
def w492 : Nat := 17362220992485851136
def w493 : Nat := 17357435917880655872
def w494 : Nat := 264853453336802
def w495 : Nat := 18441694072636575500
def w496 : Nat := 17361939663537963042
def w497 : Nat := 9835071383204082
def w498 : Nat := 17357436063909543970
def w499 : Nat := 9835002663727330
def w500 : Nat := 1138302174930669516
def w501 : Nat := 1098033867224055804
def w502 : Nat := 12659337003199823854
def w503 : Nat := 18446479353400201020
def w504 : Nat := 17348710193600593920
def w505 : Nat := 18445634928469872444
def w506 : Nat := 1097768953641176844
def w507 : Nat := 11574814141019455522
def w508 : Nat := 18216159773593488588
def w509 : Nat := 18445634722311442188
def w510 : Nat := 1098033661065625548
def w511 : Nat := 17348130682253144304
def w512 : Nat := 14142644529479861316
def w513 : Nat := 14450019894223751304
def w514 : Nat := 3612504973555937826
def w515 : Nat := 723666298366261930
def w516 : Nat := 14911082941339586286
def w517 : Nat := 17506057050670629410
def w518 : Nat := 12587278309633490670
def w519 : Nat := 11718931528152121890
def w520 : Nat := 18369635387660176910
def w521 : Nat := 153952458515870450
def w522 : Nat := 14902110926454845166
def w523 : Nat := 6076556857492915268
def w524 : Nat := 3688504170768249600
def w525 : Nat := 6076486488748721220
def w526 : Nat := 12587190348703248110
def w527 : Nat := 11719107450012607010
def w528 : Nat := 1066982499207261934
def w529 : Nat := 6147506951280416000
def w530 : Nat := 1066806577346776814
def w531 : Nat := 16207541145179046092
def w532 : Nat := 17072245467975044300
def w533 : Nat := 15050116040675344588
def w534 : Nat := 15914820363471342796
def w535 : Nat := 922125544475855948
def w536 : Nat := 17316604522781536272
def w537 : Nat := 17339122589643108384
def w538 : Nat := 17294087280553685184
def w539 : Nat := 45599092266631202
def w540 : Nat := 8102099357864587376
def w541 : Nat := 18412967080791375872
def w542 : Nat := 280959580700552
def w543 : Nat := 264432546541696
def w544 : Nat := 18446479130061901576
def w545 : Nat := 17363346892392955904
def w546 : Nat := 10416984888683040912
def w547 : Nat := 11024980115648977152
def w548 : Nat := 8608349214746279936
def w549 : Nat := 14736002834315136128
def w550 : Nat := 6872211557990727680
def w551 : Nat := 18398611856975790080
def w552 : Nat := 13835269164735971328
def w553 : Nat := 18163294447063858192
def w554 : Nat := 18229445395933298688
def w555 : Nat := 1021769756428865070
def w556 : Nat := 17216698429492559872
def w557 : Nat := 17365582190942810366
def w558 : Nat := 17365317217230389248
def w559 : Nat := 17298590124267859984
def w560 : Nat := 1085086035472220160
def w561 : Nat := 17213019463585164800
def w562 : Nat := 16207893134928904430
def w563 : Nat := 18167798115411754016
def w564 : Nat := 17303093792615755808
def w565 : Nat := 1081443362038484738
def w566 : Nat := 15986934255957377024
def w567 : Nat := 6148820867675914240
def w568 : Nat := 17312101129311547456
def w569 : Nat := 17364472792300060672
def w570 : Nat := 1082006320581971716
def w571 : Nat := 732409065076558378
def w572 : Nat := 13527405908887011328
def w573 : Nat := 13524515292816915200
def w574 : Nat := 5711970896265412420
def w575 : Nat := 281062659915680
def w576 : Nat := 1081144973480492960
def w577 : Nat := 14349700487641850
def w578 : Nat := 14717988160923552832
def w579 : Nat := 16195191379033383104
def w580 : Nat := 14758521176054615248
def w581 : Nat := 14178532589018825796
def w582 : Nat := 18206026382371769480
def w583 : Nat := 281200098869184
def w584 : Nat := 4557361348983324672
def w585 : Nat := 264027556895392682
def w586 : Nat := 18205801497884098560
def w587 : Nat := 867224034080260010
def w588 : Nat := 18432951804142485504
def w589 : Nat := 45036683478958240
def w590 : Nat := 47850746051952640
def w591 : Nat := 18389041707765399552
def w592 : Nat := 17579519674557071360
def w593 : Nat := 866956156969946120
def w594 : Nat := 14738029784001413120
def w595 : Nat := 14761955157027389440
def w596 : Nat := 71776119077928960
def w597 : Nat := 1083678660588339200
def w598 : Nat := 18224941796304879616
def w599 : Nat := 14973905814539862016
def w600 : Nat := 13890227153951522816
def w601 : Nat := 4556235449076219904
def w602 : Nat := 3472556788487880704
def w603 : Nat := 4551731480080613290
def w604 : Nat := 14955046621728669610
def w605 : Nat := 14703352063426612428
def w606 : Nat := 13898320521606512864
def w607 : Nat := 868645032600407054
def w608 : Nat := 18230286513738808574
def w609 : Nat := 3463320959531888656
def w610 : Nat := 865830239882972164
def w611 : Nat := 17362767398225375476
def w612 : Nat := 17343626807746818224
def w613 : Nat := 3724533723709846448
def w614 : Nat := 14935290158709526340
def w615 : Nat := 3475143088945115194
def w616 : Nat := 17364191317323284480
def w617 : Nat := 17532794828412223488
def w618 : Nat := 14765839637119945962
def w619 : Nat := 3727348516427281338
def w620 : Nat := 15042252281972052160
def w621 : Nat := 12176757905092806860
def w622 : Nat := 6704977815052017100
def w623 : Nat := 3729037392057742272
def w624 : Nat := 1134924423669747648
def w625 : Nat := 13811061947366031274
def w626 : Nat := 9271364252687040682
def w627 : Nat := 2893606913523066920
def w628 : Nat := 17564038550834380800
def w629 : Nat := 268005959332800
def w630 : Nat := 12658210811234942890
def w631 : Nat := 11577066524949217450
def w632 : Nat := 14973624116224786380
def w633 : Nat := 273597852134671308
def w634 : Nat := 18397485957068685312
def w635 : Nat := 281071249850274
def w636 : Nat := 5787125522518507520
def w637 : Nat := 18441677528422547456
def w638 : Nat := 18436892453817352192
def w639 : Nat := 1098596834357477376
def w640 : Nat := 13510798885257216
def w641 : Nat := 17307333372014493696
def w642 : Nat := 277953103592652
def w643 : Nat := 935636068483206156
def w644 : Nat := 2488276762212442760
def w645 : Nat := 9809552620260591650
def w646 : Nat := 3732358192052305920
def w647 : Nat := 14714104410975436800
def w648 : Nat := 17050852493566725120
def w649 : Nat := 14846941538948935338
def w650 : Nat := 15875412990549347328
def w651 : Nat := 3529697084946776268
def w652 : Nat := 264844863402208
def w653 : Nat := 264776143925456
def w654 : Nat := 9272112839717104
def w655 : Nat := 18445899429735890892
def w656 : Nat := 18441395830107471820
def w657 : Nat := 6867144785070456780
def w658 : Nat := 18432951726833074158
def w659 : Nat := 17709373389397054788
def w660 : Nat := 10127694840952835276
def w661 : Nat := 18436892230479052748
def w662 : Nat := 12649766707960545228
def w663 : Nat := 4543287376806215628
def w664 : Nat := 17564094625927410432
def w665 : Nat := 18388478689092370416
def w666 : Nat := 12278688791994477158
def w667 : Nat := 17364754267276836864
def w668 : Nat := 17310975212224573500
def w669 : Nat := 12295577548299086498
def w670 : Nat := 17364755143450165452
def w671 : Nat := 11595644019445334220
def w672 : Nat := 778747724941929198
def w673 : Nat := 5826532895440502988
def w674 : Nat := 12943401407169442560
def w675 : Nat := 4254419137814248362
def w676 : Nat := 8309197389526217472
def w677 : Nat := 16928726361196915438
def w678 : Nat := 3036035425025272354
def w679 : Nat := 6868005926013505280
def w680 : Nat := 18396359833823281100
def w681 : Nat := 3684000571139830528
def w682 : Nat := 13889348506721771744
def w683 : Nat := 57984867418112238
def w684 : Nat := 3675556467865432866
def w685 : Nat := 17294087143114731680
def w686 : Nat := 61925371064090828
def w687 : Nat := 18414374232336957388
def w688 : Nat := 3679496971511411456
def w689 : Nat := 13889313391069151472
def w690 : Nat := 13889365961468866752
def w691 : Nat := 18406492537850232688
def w692 : Nat := 8574984534393648896
def w693 : Nat := 14916149568230969088
def w694 : Nat := 17149969068787297792
def w695 : Nat := 18438018216285503456
def w696 : Nat := 18424507211241815984
def w697 : Nat := 13474975696904305408
def w698 : Nat := 17005851681654631424
def w699 : Nat := 21392424652505164
def w700 : Nat := 12898506148373639936
def w701 : Nat := 16126510436727971788
def w702 : Nat := 9280934547926319308
def w703 : Nat := 6845575888801652480
def w704 : Nat := 18084767257870336000
def w705 : Nat := 56295854348697800
def w706 : Nat := 18360329937284300492
def w707 : Nat := 345656545701004492
def w708 : Nat := 55169937261723844
def w709 : Nat := 18288271243717967308
def w710 : Nat := 633891319966337228
def w711 : Nat := 17654379923751630080
def w712 : Nat := 17723071912712929280
def w713 : Nat := 15852912584593300480
def w714 : Nat := 39407098044088460
def w715 : Nat := 17279449533789302732
def w716 : Nat := 4669178159680995532
def w717 : Nat := 6172840429334713770
def w718 : Nat := 6182410724573992396
def w719 : Nat := 12307399677712313036
def w720 : Nat := 54044020174749888
def w721 : Nat := 3467824627879784480
def w722 : Nat := 3490342969619263600
def w723 : Nat := 38281180957114504
def w724 : Nat := 3684507446000353280
def w725 : Nat := 13455272147882261178
def w726 : Nat := 52355144544288954
def w727 : Nat := 17269879238550024106
def w728 : Nat := 2353729670319055018
def w729 : Nat := 18080539541171272426
def w730 : Nat := 18445618178097414144
def w731 : Nat := 18445883091680293104
def w732 : Nat := 1084241610541891584
def w733 : Nat := 18427322304606961664
def w734 : Nat := 12298955299560008366
def w735 : Nat := 18443084903306428416
def w736 : Nat := 3377751260921868
def w737 : Nat := 1148435428713435120
def w738 : Nat := 17215835218375274218
def w739 : Nat := 2461817710668554794
def w740 : Nat := 17293822573129236480
def w741 : Nat := 18062436906849446570
def w742 : Nat := 768614333720210090
def w743 : Nat := 922337200464252108
def w744 : Nat := 13892479829939060940
def w745 : Nat := 18014673391583296000
def w746 : Nat := 12610271374108307200
def w747 : Nat := 5832250510525092080
def w748 : Nat := 11596945995831746800
def w749 : Nat := 9982943851654580874
def w750 : Nat := 3458817291183992832
def w751 : Nat := 18446744069414584320

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w6,w3],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w4,w3],[w10,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w11,w12],[w10,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w3,w12],[w10,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12306]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,2,3]]
def s4_d_1 : List (List Nat) := [[w14,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w15,w0,w8],[w10,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12801]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 247138800590783342
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(3,[(1,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,3,0)]),(2,[(2,0,2)]),(3,[(2,0,2)]),(4,[(2,1,2)]),(3,[(1,1,2)]),(2,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(4,[(0,1,2)]),(4,[(0,0,2)]),(3,[(1,0,2),(1,1,2)]),(4,[(2,0,2)]),(3,[(2,1,2)]),(4,[(2,1,2),(3,3,0)]),(4,[(2,0,2),(3,3,1)]),(2,[(2,0,2),(1,3,1)]),(3,[(2,0,2),(2,1,2)]),(2,[(2,0,1),(1,3,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,256,512]
def s6_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,4,3,5,7,8,12,13,14,15,19,20,9,11],[22,17,16,30,23,24,10,6,18,29,31,32,55,80,126,21],[33,36,41,44,52,60,61,62,63,74,107,108,35,37,39,42],[43,46,47,48,51,59,78,87,127,131,38,40,45,53,54,57],[64,65,66,69,79,92,97,105,109,132,142,160,180,199,200,203],[204,207,208,209,210,34,49,50,56,58,70,71,72,81,88,89],[90,96,104,106,111,116,117,118,120,123,124,128,129,133,221,222],[249,67,68,73,75,76,77,82,86,91,93,94,95,98,99,101],[102,103,110,112,114,115,119,122,125,130,145,175,201,202,206,337],[368,83,84,85,100,121,134,140,141,154,156,158,159,161,162,163],[165,170,171,172,173,174,179,181,182,184,189,190,191,197,198,205],[213,218,223,224,229,231,232,233,238,241,242,243,247,252,264,275],[297,430,432,433,27,26,28,113,136,137,139,143,144,148,149,151],[152,153,157,168,169,176,178,185,186,187,188,192,193,194,196,211],[216,217,219,220,225,226,227,230,234,235,236,237,239,240,244,245],[248,250,251,253,254,255,256,261,286,321,323,324,325,330,331,332],[336,342,358,364,369,370,374,391,394,395,396]]
def s6_d_2 : List (List Nat) := [[w16,w17,w18],[w19,w20,w21],[w22,w20,w23],[w8,w24,w25],[w24,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [75]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[w26,w8,w3,w27],[w28,w8,w3,w21],[w8,w3,w21,w29],[w30,w3,w12,w21],[w26,w31,w32,w3],[w26,w8,w3,w33],[w26,w34,w15,w8],[w26,w35,w0,w8],[w26,w36,w0,w3],[w1,w8,w21,w37],[w8,w3,w37,w38],[w8,w3,w37,w39],[w8,w23,w21,w37],[w0,w8,w17,w37],[w0,w3,w24,w37],[w0,w8,w40,w21],[w1,w8,w41,w21],[w42,w0,w8,w21],[w22,w8,w3,w18],[w43,w8,w3,w21],[w20,w44,w3,w21],[w0,w12,w33,w45],[w46,w8,w3,w47],[w8,w3,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 4 [79833931]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[w0,w49,w24,w21],[w0,w40,w24,w21],[w50,w8,w3,w21],[w51,w41,w3,w21],[w52,w41,w3,w21],[w8,w41,w23,w21],[w16,w3,w18,w45],[w46,w8,w17,w18],[w46,w35,w8,w18],[w46,w53,w20,w3],[w46,w53,w54,w8],[w55,w8,w3,w18],[w8,w3,w56,w18],[w46,w8,w57,w3],[w19,w0,w8,w21],[w0,w8,w58,w21],[w8,w12,w18,w59],[w54,w8,w18,w59],[w60,w8,w21,w18],[w53,w61,w12,w18],[w62,w8,w23,w18],[w8,w23,w63,w21],[w7,w8,w63,w21],[w3,w63,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 7 [84087338167116]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[w53,w3,w63,w21],[w53,w8,w17,w18],[w20,w23,w21,w45],[w64,w3,w18,w45],[w19,w8,w21,w18],[w8,w58,w21,w18],[w65,w8,w21,w18],[w8,w66,w21,w45],[w8,w66,w21,w18],[w8,w66,w21],[w53,w20,w23,w21],[w67,w20,w3,w21],[w20,w23,w68,w21],[w67,w20,w23,w21],[w69,w8,w3,w21],[w8,w70,w23,w21],[w22,w8,w23,w18],[w54,w8,w18,w48],[w0,w41,w17,w21],[w0,w16,w17,w21],[w71,w8,w41,w21],[w72,w41,w3,w21],[w46,w41,w3,w73],[w46,w41,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 13 [13454803914049424299,326070238079]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[w46,w74,w21,w45],[w46,w53,w74,w21],[w46,w16,w3,w73],[w46,w16,w17,w21],[w46,w60,w8,w21],[w75,w3,w21,w45],[w53,w75,w3,w21],[w46,w53,w35,w8],[w46,w53,w36,w3],[w76,w8,w3,w21],[w0,w3,w77,w45],[w62,w78,w8,w3],[w8,w79,w80,w21],[w81,w8,w79,w21],[w7,w8,w21,w25],[w8,w3,w25,w45],[w31,w8,w3,w25],[w8,w82,w25],[w8,w23,w21,w25],[w14,w8,w24,w21],[w14,w24,w21],[w83,w8,w3,w73],[w84,w0,w8,w17],[w35,w84,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 26 [13234096605022341964,6677444804188883636,6677513389494348715,19275]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_4 : List (List Nat) := [[w85,w84,w0,w8],[w86,w84,w0,w8],[w87,w8,w3,w21],[w88,w0,w8,w21],[w0,w8,w89,w21],[w90,w0,w8,w21],[w91,w8,w17,w21],[w92,w8,w17,w21],[w35,w8,w25,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_4 : LevelN true s6_T 3 s6_d_3_4 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 4 [794380516239]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ s6_d_3_1) ++ (s6_d_3_2 ++ (s6_d_3_3 ++ s6_d_3_4)))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 s6_l_3_1) (LevelN_append s6_l_3_2 (LevelN_append s6_l_3_3 s6_l_3_4)))
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 105 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[w8,w4,w3,w21,w27],[w8,w3,w21,w27,w18],[w0,w8,w3,w27,w93],[w34,w0,w8,w3,w27],[w0,w8,w94,w21,w27],[w95,w0,w8,w21,w27],[w30,w8,w3,w21],[w32,w4,w3,w12,w21],[w31,w32,w4,w3,w21],[w26,w32,w8,w3,w21],[w20,w32,w8,w3,w21],[w96,w0,w8,w3,w21],[w0,w97,w8,w3,w21],[w98,w0,w8,w3,w21],[w32,w0,w8,w17,w21],[w35,w32,w0,w8,w21],[w0,w99,w8,w3,w21],[w0,w8,w3,w100,w21],[w32,w0,w3,w24,w21],[w101,w0,w8,w3,w21],[w102,w0,w8,w3,w21],[w103,w0,w8,w3,w21],[w8,w4,w3,w21,w33],[w15,w8,w4,w12,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 46 [4260652048318196501,14198877637420663734,63434034293096528,13411530663176311841,1308]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w26,w15,w8,w3,w21],[w34,w15,w8,w4,w21],[w46,w26,w8,w3,w21],[w104,w0,w8,w3,w21],[w0,w6,w4,w12,w21],[w0,w8,w105,w3,w21],[w106,w0,w8,w3,w21],[w0,w8,w4,w107,w21],[w108,w0,w8,w4,w21],[w0,w109,w4,w3,w45],[w26,w0,w8,w3,w45],[w0,w8,w4,w17,w21],[w35,w0,w8,w4,w21],[w0,w8,w110,w3,w21],[w26,w31,w0,w8,w3],[w26,w0,w8,w3,w93],[w26,w34,w0,w8,w3],[w0,w4,w3,w24,w21],[w111,w0,w4,w3,w21],[w112,w0,w8,w3,w21],[w0,w64,w4,w3,w21],[w36,w0,w4,w3,w21],[w0,w8,w113,w3,w21],[w0,w8,w114,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 30 [13857581624479308319,14635875054426090662,80801169586]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w0,w8,w115,w3,w21],[w5,w8,w3,w21,w37],[w116,w8,w3,w21,w37],[w8,w3,w21,w37,w18],[w0,w8,w3,w37,w45],[w31,w0,w8,w3,w37],[w0,w8,w82,w3,w37],[w61,w0,w8,w3,w37],[w117,w1,w8,w21],[w117,w8,w3,w21,w38],[w117,w5,w3,w12,w21],[w117,w8,w3,w21,w39],[w117,w8,w23,w21],[w117,w0,w8,w107,w21],[w117,w108,w0,w8,w21],[w117,w0,w8,w17,w21],[w35,w117,w0,w8,w21],[w53,w117,w31,w0,w3],[w0,w8,w3,w118,w21],[w117,w0,w3,w24,w21],[w111,w117,w0,w3,w21],[w0,w8,w119,w3,w21],[w120,w0,w8,w3,w21],[w121,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 46 [346913515039350736,8893480138635557646,8867870205092541397,12831235651948230599,205678655688992]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w46,w8,w122,w21],[w0,w8,w122,w21,w45],[w31,w0,w8,w122,w21],[w46,w1,w8,w21],[w0,w1,w8,w21,w45],[w31,w0,w1,w8,w21],[w46,w8,w3,w21,w38],[w5,w8,w41,w3,w21],[w5,w0,w8,w17,w21],[w35,w5,w0,w8,w21],[w0,w8,w3,w123,w21],[w5,w0,w3,w24,w21],[w0,w124,w8,w3,w21],[w36,w5,w0,w3,w21],[w125,w0,w8,w3,w21],[w126,w0,w8,w3,w21],[w8,w127,w3,w21,w18],[w0,w127,w3,w21,w45],[w53,w0,w127,w3,w21],[w0,w8,w3,w21,w128],[w22,w0,w8,w3,w21],[w0,w8,w3,w21,w129],[w44,w8,w3,w21,w18],[w44,w0,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 50 [9301816762038520849,1080888861490572056,1446230602350930113,17929182498246393104,8369]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w34,w44,w0,w8,w21],[w8,w3,w21,w33,w18],[w0,w8,w12,w21,w33],[w0,w8,w3,w33,w45],[w31,w0,w8,w3,w33],[w130,w0,w8,w3,w21],[w15,w8,w12,w21,w18],[w20,w15,w8,w3,w21],[w15,w0,w12,w21,w45],[w53,w15,w0,w12,w21],[w0,w8,w131,w3,w21],[w132,w0,w8,w3,w21],[w133,w0,w8,w3,w21],[w0,w134,w8,w3,w21],[w15,w0,w8,w135,w21],[w46,w136,w8,w3,w21],[w46,w137,w8,w3,w21],[w46,w138,w8,w3,w21],[w0,w8,w3,w21,w139],[w0,w8,w3,w21,w47],[w140,w0,w8,w3,w21],[w141,w0,w8,w3,w21],[w0,w8,w3,w142,w21],[w0,w8,w3,w143,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 44 [3153080148395013229,10178892858854076459,1243065114595144180,153158247121539437]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[w0,w144,w8,w3,w21],[w0,w8,w145,w3,w21],[w8,w146,w3,w21,w18],[w0,w109,w146,w3,w21],[w31,w0,w146,w3,w21],[w0,w8,w3,w21,w147],[w148,w0,w8,w3,w21],[w49,w8,w3,w21,w18],[w0,w8,w3,w21,w48],[w31,w0,w49,w3,w21],[w0,w49,w8,w82,w21],[w8,w3,w21,w149,w18],[w7,w0,w8,w21,w149],[w0,w109,w8,w3,w149],[w53,w0,w8,w3,w149],[w150,w0,w8,w3,w21],[w10,w7,w8,w21,w18],[w0,w8,w151,w3,w21],[w0,w8,w3,w152,w21],[w153,w0,w8,w3,w21],[w154,w0,w8,w3,w21],[w10,w0,w8,w24,w21],[w10,w0,w24,w21],[w46,w8,w155,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 48 [11275255352678992640,6558949765298528267,1234182080119717995,6571020902358716235,4938571]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[w0,w155,w3,w21,w45],[w53,w0,w155,w3,w21],[w0,w8,w3,w21,w156],[w157,w0,w8,w3,w21],[w0,w8,w3,w21,w158],[w46,w51,w8,w3,w21],[w51,w0,w3,w21,w45],[w46,w8,w3,w21,w39],[w0,w109,w8,w3,w39],[w53,w0,w8,w3,w39],[w159,w0,w8,w3,w21],[w116,w8,w41,w3,w21],[w0,w8,w160,w3,w21],[w0,w161,w8,w3,w21],[w162,w0,w8,w3,w21],[w163,w0,w8,w3,w21],[w0,w164,w3,w12,w21],[w13,w0,w164,w3,w21],[w165,w0,w3,w12,w21],[w0,w8,w166,w3,w21],[w167,w0,w8,w3,w21],[w0,w168,w8,w3,w21],[w0,w169,w8,w3,w21],[w170,w0,w8,w3,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 28 [1234498609184063507,1009954214406721554,2049]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := [[w8,w41,w3,w21,w18],[w16,w8,w3,w21,w18],[w46,w8,w3,w18,w45],[w46,w53,w8,w3,w18],[w46,w52,w8,w3,w21],[w46,w20,w8,w3,w21],[w46,w8,w3,w18,w93],[w46,w61,w8,w3,w18],[w46,w8,w23,w21],[w46,w54,w8,w21],[w46,w6,w8,w3,w18],[w46,w8,w3,w12,w18],[w46,w13,w8,w3,w18],[w46,w7,w8,w3,w18],[w0,w8,w3,w18,w59],[w171,w0,w8,w3,w21],[w62,w0,w8,w3,w18],[w0,w8,w3,w172,w21],[w0,w8,w3,w63,w21],[w0,w8,w57,w3,w21],[w0,w52,w3,w21,w45],[w20,w0,w3,w21,w45],[w0,w8,w23,w21,w45],[w54,w0,w8,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 76 [12514713261774672911,4680327206517066433,9493059153722916912,14247624579622351127,1154908416859197693,1661653307025211393,522213318777352449]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := [[w0,w8,w17,w21,w18],[w35,w0,w8,w21,w18],[w53,w20,w0,w3,w21],[w53,w0,w8,w23,w21],[w53,w54,w0,w8,w21],[w8,w3,w21,w18,w59],[w8,w3,w18,w59],[w171,w8,w3,w21,w18],[w6,w8,w12,w21,w18],[w54,w6,w8,w21,w18],[w3,w12,w21,w18,w45],[w53,w3,w12,w21,w18],[w61,w8,w12,w21,w18],[w8,w23,w12,w21,w18],[w62,w8,w3,w21,w18],[w62,w8,w3,w18],[w8,w3,w172,w21,w18],[w8,w3,w21,w173,w18],[w8,w3,w63,w21,w18],[w8,w3,w63,w21],[w13,w7,w8,w21,w18],[w13,w3,w21,w18,w45],[w53,w13,w3,w21,w18],[w13,w8,w23,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 76 [14101277017094468268,13182583556598537069,17417688064247140353,1367459515654233073,3969786663491859123,18032294124207538544,10660071997091343539,66457454689035251]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := [[w8,w3,w21,w73,w18],[w8,w57,w3,w21,w18],[w7,w8,w21,w18,w93],[w54,w7,w8,w21,w18],[w53,w8,w3,w18,w45],[w52,w3,w21,w18,w45],[w20,w3,w21,w18,w45],[w8,w3,w18,w45,w93],[w8,w23,w21,w18,w45],[w54,w8,w21,w18,w45],[w8,w17,w21,w18,w45],[w8,w17,w21,w18],[w35,w8,w21,w18,w45],[w35,w8,w21,w18],[w53,w52,w3,w21,w18],[w53,w20,w3,w21,w18],[w53,w61,w8,w3,w18],[w53,w8,w23,w21,w18],[w53,w54,w8,w21,w18],[w20,w52,w8,w3,w21],[w20,w8,w23,w3,w21],[w20,w8,w23,w21],[w64,w8,w3,w21,w18],[w36,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 77 [3547658043366897176,7570317216462967024,15500083439750287919,12431728336945919595,14543240708857947999,14806728570542280971,8970819795913478364,14284530777951842107,434]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := [[w8,w23,w21,w18,w93],[w8,w174,w3,w21,w18],[w175,w8,w3,w21,w18],[w61,w54,w8,w21,w18],[w8,w3,w68,w21,w18],[w67,w8,w3,w21,w18],[w54,w8,w23,w21],[w8,w23,w68,w21,w18],[w67,w8,w23,w21,w18],[w8,w23,w21,w33,w18],[w8,w70,w3,w21,w18],[w176,w8,w3,w21,w18],[w54,w8,w70,w21,w18],[w54,w176,w8,w21,w18],[w54,w8,w21,w149,w18],[w0,w6,w41,w3,w21],[w7,w0,w41,w3,w21],[w0,w41,w3,w21,w45],[w53,w0,w41,w3,w21],[w7,w0,w16,w3,w21],[w0,w16,w3,w21,w45],[w0,w55,w8,w3,w21],[w0,w8,w3,w56,w21],[w75,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 66 [8177746816355350387,3415548626299056943,8526157151359726260,8795375711567157051,30133244584636495,5832270303510921551,17064176]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := [[w177,w0,w8,w3,w21],[w46,w0,w8,w3,w73],[w46,w0,w8,w17,w21],[w46,w35,w0,w8,w21],[w16,w8,w41,w3,w21],[w8,w41,w178,w3,w21],[w46,w6,w41,w3,w21],[w46,w7,w41,w3,w21],[w46,w41,w3,w21,w45],[w46,w53,w41,w3,w21],[w46,w16,w8,w74,w21],[w46,w8,w74,w21],[w46,w71,w16,w8,w21],[w46,w71,w8,w21],[w46,w6,w16,w3,w21],[w46,w7,w16,w3,w21],[w46,w16,w3,w21,w45],[w46,w53,w16,w3,w21],[w46,w6,w8,w179,w21],[w46,w180,w8,w3,w21],[w46,w181,w8,w3,w21],[w46,w61,w8,w179,w21],[w46,w8,w3,w182,w21],[w46,w72,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 58 [53106836576866592,12729688893379902223,9059044070990761734,13479162699895295897,5741410366022772406,12942508271426630388,2423043]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := [[w46,w13,w8,w178,w21],[w46,w8,w178,w21,w93],[w46,w55,w8,w3,w21],[w46,w8,w3,w21,w59],[w46,w6,w8,w12,w21],[w46,w8,w3,w56,w21],[w46,w3,w12,w21,w45],[w46,w53,w3,w12,w21],[w46,w61,w8,w12,w21],[w46,w62,w8,w3,w21],[w46,w75,w8,w3,w21],[w75,w8,w3,w21],[w46,w8,w3,w21,w173],[w46,w13,w7,w8,w21],[w46,w13,w3,w21,w45],[w46,w53,w13,w3,w21],[w46,w177,w8,w3,w21],[w46,w8,w3,w21,w73],[w46,w8,w3,w73],[w46,w7,w8,w21,w93],[w46,w53,w8,w3,w45],[w46,w8,w17,w21,w45],[w46,w8,w17,w21],[w46,w35,w8,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 56 [1135180219036691888,3429791807868711830,9813251295292694472,1253394117774947324,8284758065144771464,219055788]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := [[w46,w35,w8,w21],[w46,w53,w8,w3,w93],[w46,w64,w8,w3,w21],[w46,w36,w8,w3,w21],[w46,w8,w174,w3,w21],[w46,w175,w8,w3,w21],[w0,w183,w3,w12,w21],[w13,w0,w183,w3,w21],[w184,w0,w3,w12,w21],[w0,w8,w185,w3,w21],[w186,w0,w8,w3,w59],[w187,w0,w8,w3,w21],[w62,w186,w0,w8,w3],[w188,w0,w8,w3,w21],[w189,w0,w8,w3,w21],[w0,w8,w12,w21,w59],[w60,w0,w8,w21],[w0,w6,w12,w21,w45],[w190,w0,w8,w3,w21],[w78,w6,w8,w3,w21],[w83,w6,w8,w3,w21],[w0,w8,w3,w191,w21],[w0,w8,w192,w21],[w0,w6,w8,w135,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [4399903552112671897,105292613737763064,1999862319661406223,282154123282]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := [[w8,w193,w3,w12,w21],[w194,w8,w3,w12,w21],[w195,w0,w8,w3,w21],[w53,w0,w3,w12,w45],[w62,w0,w8,w3,w45],[w61,w0,w12,w21,w45],[w0,w17,w12,w21,w45],[w0,w8,w3,w77,w21],[w53,w0,w3,w77,w21],[w53,w61,w0,w12,w21],[w78,w8,w3,w12,w21],[w83,w8,w3,w12,w21],[w62,w31,w0,w8,w3],[w0,w8,w79,w21],[w196,w8,w3,w21],[w197,w8,w3,w21,w45],[w31,w197,w8,w3,w21],[w8,w3,w21,w25],[w7,w14,w8,w21],[w14,w8,w3,w21,w45],[w31,w14,w8,w3,w21],[w14,w8,w82,w21],[w8,w3,w21,w173,w198],[w199,w8,w3,w21,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 80 [17623414490229936882,10341663663360811922,1498310723454539004,18066105217830942492,12356544771480582082,636268737275017807,3434904267464569979,13238999040033797052,10149394216007]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := [[w7,w0,w8,w21,w173],[w0,w3,w191,w21,w45],[w13,w0,w17,w21,w45],[w13,w78,w8,w3,w21],[w13,w83,w8,w3,w21],[w13,w0,w8,w24,w21],[w13,w0,w24,w21],[w0,w8,w3,w73,w45],[w31,w0,w8,w3,w73],[w7,w8,w193,w3,w21],[w194,w7,w8,w3,w21],[w7,w0,w109,w3,w45],[w7,w78,w8,w3,w21],[w7,w83,w8,w3,w21],[w84,w0,w8,w3,w45],[w84,w0,w8,w3],[w0,w109,w8,w17,w45],[w35,w0,w109,w8,w45],[w200,w8,w3,w21,w201],[w200,w0,w8,w17,w21],[w35,w200,w0,w8,w21],[w0,w8,w17,w21,w201],[w35,w0,w8,w21,w201],[w0,w8,w202,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [3255823017624431530,16871229624438273202,18315924522005188353,18293392863201677298,17830067971]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := [[w203,w0,w8,w21,w45],[w0,w8,w204,w21,w45],[w0,w8,w205,w21,w45],[w206,w207,w8,w3,w21],[w206,w0,w8,w17,w21],[w206,w35,w0,w8,w21],[w207,w0,w8,w17,w21],[w35,w207,w0,w8,w21],[w53,w0,w8,w17,w21],[w53,w35,w0,w8,w21],[w53,w0,w8,w17,w45],[w53,w35,w0,w8,w45],[w0,w64,w3,w21,w45],[w36,w0,w3,w21,w45],[w0,w174,w3,w21,w45],[w0,w175,w3,w21,w45],[w0,w8,w17,w21,w208],[w35,w0,w8,w17,w21],[w0,w17,w24,w21,w45],[w35,w0,w8,w21,w45],[w0,w8,w17,w21,w45],[w209,w35,w0,w8,w21],[w91,w8,w3,w21,w45],[w92,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [5554048090794770980,2307024727066791999,17591546828208135759,21971590836448740]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := [[w35,w91,w8,w21,w45],[w35,w92,w8,w21,w45],[w53,w36,w0,w3,w21],[w53,w0,w174,w3,w21],[w210,w0,w3,w24,w21],[w0,w3,w24,w211,w21],[w212,w0,w3,w24,w21],[w213,w0,w3,w24,w21],[w111,w0,w214,w3,w21],[w111,w215,w0,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 17 [5417002574057245677,2356705717583393483]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_4 : List (List Nat) := ((((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ s6_d_4_3)) ++ ((s6_d_4_4 ++ s6_d_4_5) ++ (s6_d_4_6 ++ (s6_d_4_7 ++ s6_d_4_8)))) ++ (((s6_d_4_9 ++ s6_d_4_10) ++ (s6_d_4_11 ++ s6_d_4_12)) ++ ((s6_d_4_13 ++ s6_d_4_14) ++ (s6_d_4_15 ++ (s6_d_4_16 ++ s6_d_4_17)))))
set_option maxRecDepth 16384 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 s6_l_4_3)) (LevelN_append (LevelN_append s6_l_4_4 s6_l_4_5) (LevelN_append s6_l_4_6 (LevelN_append s6_l_4_7 s6_l_4_8)))) (LevelN_append (LevelN_append (LevelN_append s6_l_4_9 s6_l_4_10) (LevelN_append s6_l_4_11 s6_l_4_12)) (LevelN_append (LevelN_append s6_l_4_13 s6_l_4_14) (LevelN_append s6_l_4_15 (LevelN_append s6_l_4_16 s6_l_4_17)))))
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 418 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w0,w8,w3,w21,w27],[w32,w8,w4,w3,w21],[w32,w8,w3,w21,w18],[w32,w0,w8,w3,w12,w21],[w7,w32,w0,w8,w3,w21],[w32,w0,w8,w3,w21,w45],[w31,w32,w0,w8,w3,w21],[w32,w0,w8,w82,w3,w21],[w32,w0,w8,w3,w21,w93],[w61,w32,w0,w8,w3,w21],[w34,w32,w0,w8,w3,w21],[w15,w8,w4,w3,w21],[w46,w8,w4,w3,w21],[w0,w6,w8,w4,w3,w21],[w0,w8,w4,w3,w12,w21],[w13,w0,w8,w4,w3,w21],[w7,w0,w8,w4,w3,w21],[w0,w109,w8,w4,w3,w21],[w0,w8,w4,w3,w21,w45],[w53,w0,w8,w4,w3,w21],[w31,w0,w8,w4,w3,w21],[w26,w0,w8,w3,w21],[w0,w8,w4,w82,w3,w21],[w0,w8,w4,w3,w21,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 255 [5827685074367873259,4774479850959475477,13596399229871344159,76509711325466126,77635486059529735,93804269400028192,490983412976290909,289350934592492578,342819084111573133,707347737511477761,14636963857454308366,1729400720991781647,14127741389120475929,76579070408722886,90858147924762143,15869771447649618645,1661564796137312272,1153420954321293568,2292633769162584078,4567773452926063119,1297880154651066615,4557300046126780719,21074935]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w61,w0,w8,w4,w3,w21],[w34,w0,w8,w4,w3,w21],[w0,w8,w3,w21,w37],[w117,w5,w8,w3,w21],[w117,w116,w8,w3,w21],[w117,w8,w3,w21,w18],[w117,w0,w6,w8,w3,w21],[w117,w0,w8,w3,w12,w21],[w13,w117,w0,w8,w3,w21],[w117,w7,w0,w8,w3,w21],[w117,w0,w109,w8,w3,w21],[w117,w0,w8,w3,w21,w45],[w53,w117,w0,w8,w3,w21],[w117,w31,w0,w8,w3,w21],[w117,w0,w8,w82,w3,w21],[w117,w0,w8,w3,w21,w93],[w61,w117,w0,w8,w3,w21],[w34,w117,w0,w8,w3,w21],[w0,w8,w122,w21],[w0,w1,w8,w21],[w0,w8,w3,w21,w38],[w46,w5,w8,w3,w21],[w5,w0,w8,w3,w12,w21],[w7,w5,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 261 [12966166799454376464,10444055378184643343,17451182479282930368,4774508255983637443,1013557018782142688,1157527160508407675,1158321207570403076,1707234807123042416,1163073166348719151,1175471522007731472,5976302060776268816,11597051619314957887,4544149637426765631,17456516544460685628,291343518565143397,8498574123474158159,11392895670584696579,5066361904979776591,2410255801025683742,16272615423390840158,3482708561376583616,72071956698120752,18165039853460230416,10134154876036145]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w5,w0,w8,w3,w21,w45],[w31,w5,w0,w8,w3,w21],[w5,w0,w8,w82,w3,w21],[w5,w0,w8,w3,w21,w93],[w61,w5,w0,w8,w3,w21],[w34,w5,w0,w8,w3,w21],[w0,w8,w127,w3,w21],[w44,w0,w8,w3,w21],[w0,w8,w3,w21,w33],[w15,w8,w3,w21,w18],[w15,w0,w8,w12,w21],[w15,w0,w109,w8,w3,w21],[w15,w0,w8,w3,w21,w45],[w53,w15,w0,w8,w3,w21],[w31,w15,w0,w8,w3,w21],[w34,w15,w0,w8,w21],[w46,w8,w3,w11,w21],[w0,w136,w8,w3,w21],[w137,w0,w8,w3,w21],[w0,w109,w8,w3,w11,w21],[w0,w8,w3,w11,w21,w45],[w53,w0,w8,w3,w11,w21],[w31,w0,w8,w3,w11,w21],[w138,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 332 [18234881450455397711,10588388193323797876,17384215998328022049,17376033761939224008,16191271754352628898,3400536694339072544,1216624244876879357,1022051055130398513,2350268718001365586,3301384902341049344,16349462833665404991,3390650533287170737,17082206420890169099,2306990973096169238,1459689218075010340,300533852196232173,3441579422275567839,17302142630213387263,5702684153052414499,2310410934013353819,5732872186889442292,13488547154044797154,17373865985083226923,2166249146348142805,4850551835777375327,17410689660573716740,1462929968035927028,1005466622423544384,3464005960139600185,17654357933451091729,1445972149923703053,1142886174]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w0,w8,w146,w3,w21],[w0,w49,w8,w3,w21],[w0,w8,w3,w21,w149],[w10,w8,w3,w21,w18],[w10,w7,w0,w8,w21],[w10,w0,w109,w8,w3,w21],[w10,w0,w8,w3,w21,w45],[w53,w10,w0,w8,w3,w21],[w10,w31,w0,w8,w3,w21],[w10,w0,w8,w82,w21],[w0,w8,w155,w3,w21],[w51,w0,w8,w3,w21],[w0,w8,w3,w21,w39],[w46,w116,w8,w3,w21],[w116,w0,w109,w8,w3,w21],[w116,w0,w8,w3,w21,w45],[w53,w116,w0,w8,w3,w21],[w31,w116,w0,w8,w3,w21],[w46,w8,w3,w21],[w0,w8,w164,w3,w21],[w165,w0,w8,w3,w21],[w170,w0,w6,w8,w3,w21],[w170,w0,w8,w3,w12,w21],[w13,w170,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 362 [17698939887587116256,4292176623603618409,2670093760523006944,8000351520140130803,72606112933756993,16570228415335429134,2403550991288503797,76384192141590849,1330168755199868959,1452117588896121106,11591991342202037281,162150713350812422,11458319324987461215,693283533232423000,8017010006806194675,17561137077851370049,1157444074609242726,751985629475663646,5900001015249186850,1392088232465924368,17391616580960457998,17298608820274143538,17655788217882841105,8002915367513127693,52338432563741710,4354754108095271409,17367553306195338241,7998698507705909721,10232481792577597274,17356930002632350081,86432901707628534,9152158950175818302,18406090733720712017,300316323664110615,84408577]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[w7,w170,w0,w8,w3,w21],[w46,w8,w3,w21,w18],[w46,w8,w3,w18],[w0,w6,w8,w3,w21,w18],[w0,w8,w3,w12,w21,w18],[w13,w0,w8,w3,w21,w18],[w7,w0,w8,w3,w21,w18],[w0,w8,w3,w21,w18,w45],[w53,w0,w8,w3,w21,w18],[w0,w52,w8,w3,w21],[w20,w0,w8,w3,w21],[w0,w8,w3,w21,w18,w93],[w61,w0,w8,w3,w21,w18],[w0,w8,w23,w21],[w54,w0,w8,w21],[w6,w8,w3,w21,w18],[w8,w3,w12,w21,w18],[w13,w8,w3,w21,w18],[w7,w8,w3,w21,w18],[w8,w3,w21,w18,w45],[w53,w8,w3,w21,w18],[w52,w8,w3,w21,w18],[w20,w8,w3,w21,w18],[w8,w3,w21,w18,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 449 [164438213148806640,17446722885207917183,17590834053422379825,242940466913444689,1810308473609646462,1234913143773204606,2238307151714242783,293135357476549671,4792383954966626321,2258263133624860944,9181418040663864361,73252986392902390,8643869966954664193,5900085008170416255,17510050619410439953,2612669441932068202,6850503833382891523,2526537266466088946,5904237803465670916,17501307977824592194,3136747997201572167,1395937861918659042,7162542393193443163,1004608601903004335,17927411863036460878,13257048152959713121,17830656362649481447,8212719712228847594,8133913483737790310,18410555295436370367,7383231547509275144,7381133643394468851,10518258043480665727,7778653275480914559,7619962971014510527,16073380018519800511,1159876187076375041,17492280248566773299,3467194698164113335,16095898039598973407,10031336478830704385,16226502403020787504,7455161700930631921,134962789817189059,2157664154756921588,3643158073010229664,6981635082293019103,14282074464225074675,4115]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := [[w61,w8,w3,w21,w18],[w8,w23,w3,w21,w18],[w8,w23,w21,w18],[w54,w8,w3,w21,w18],[w54,w8,w21,w18],[w0,w8,w41,w3,w21],[w0,w16,w8,w3,w21],[w46,w0,w6,w8,w3,w21],[w46,w0,w8,w3,w12,w21],[w46,w13,w0,w8,w3,w21],[w46,w7,w0,w8,w3,w21],[w46,w0,w8,w3,w21,w45],[w46,w53,w0,w8,w3,w21],[w46,w0,w8,w3,w21,w93],[w46,w61,w0,w8,w3,w21],[w46,w8,w41,w3,w21],[w46,w16,w8,w3,w21],[w46,w8,w3,w179,w21],[w46,w8,w178,w3,w21],[w8,w3,w21,w18],[w46,w6,w8,w3,w21],[w46,w8,w3,w12,w21],[w46,w13,w8,w3,w21],[w46,w7,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 475 [3905729313346952694,7191108877339980048,2159003175508375091,7187704282048749329,7017456780721528305,5256088760330551775,3126925166846539288,2158034747876309183,1481423376950884000,1287878937098143729,8631977043315077400,10310551618977117631,2159354104233135636,1481426681122912161,17501370164035829595,7998625897456206133,1287960352790685694,1239127816434342909,1009790380828282883,2158685554643887186,2315446076412387074,2746931959234826719,1157598496927187972,1225616833137018655,1287783555512959472,2440670692396637693,1305478466236758070,8222993481281245200,428156360518541791,4751580191081492497,2234084637226831888,2440675634889825797,2440865364708589322,4078447213700849148,17356970753193423297,224610374718586935,2288711647257370105,5989211574507871731,2159203377035489759,662556470622943603,2158333565294731152,3593738422487351458,3462478524659736059,3924720924946010399,16077291985168359710,17524033581175279409,16084757279416021789,11363058948781604929,10286071049571135632,2085422869512130185,17975024930282135443,2293209592971166749,10968961223799441528,2157393876809122511,13277489095155613908,16437567136681333238,17882941462854713823,2140]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := [[w46,w8,w3,w21,w45],[w46,w53,w8,w3,w21],[w46,w8,w3,w21,w93],[w46,w61,w8,w3,w21],[w0,w8,w183,w3,w21],[w184,w0,w8,w3,w21],[w186,w0,w6,w8,w3,w21],[w186,w0,w8,w3,w12,w21],[w13,w186,w0,w8,w3,w21],[w7,w186,w0,w8,w3,w21],[w0,w8,w3,w21,w59],[w0,w6,w8,w12,w21],[w0,w6,w8,w3,w21,w45],[w31,w0,w6,w8,w3,w21],[w34,w0,w6,w8,w21],[w0,w109,w8,w3,w12,w21],[w0,w8,w3,w12,w21,w45],[w0,w3,w12,w21,w45],[w53,w0,w8,w3,w12,w21],[w53,w0,w3,w12,w21],[w31,w0,w8,w3,w12,w21],[w61,w0,w8,w12,w21],[w62,w0,w8,w3,w21],[w197,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 365 [1167029695288254943,16376763023860957120,17980961389989191552,2018843215580316957,3683772000681189136,5544158965141182478,3593753123772122611,3877477366536290814,4058270589425415887,3593609654678184835,2159639977274974090,1239478916007605157,2160410464762269712,76564698966930373,16082601673148875281,17446472025071902033,15356706633463100701,1593697050756727076,14203780383801482737,17631351065802825493,1103908592458379178,4847369506703405313,15784590800456453667,16087494400191452175,13077592272606721377,17592604921333484353,4802559009563313693,12745829952362770974,18258119700185723323,9007025390784079389,17592232014325833483,14919875792392358691,807000900696661802,2158391213973185315,6277439891057890631,18122374631291969435,8583283903049717004,16082992133198868959,8205349961263163761,14964601888879146026,4774980134661850171,17744710275924187124,16232265111951054365,14347893498172612089,8134270453]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := [[w14,w8,w3,w21],[w0,w8,w3,w21,w173],[w13,w7,w0,w8,w21],[w13,w0,w8,w3,w21,w45],[w13,w0,w3,w21,w45],[w53,w13,w0,w3,w21],[w13,w31,w0,w8,w3,w21],[w13,w0,w8,w82,w21],[w0,w8,w3,w21,w73],[w7,w0,w109,w8,w3,w21],[w7,w0,w8,w3,w21,w45],[w53,w7,w0,w8,w3,w21],[w7,w31,w0,w8,w3,w21],[w7,w0,w8,w21,w93],[w8,w193,w3,w21],[w194,w8,w3,w21],[w53,w0,w8,w3,w21],[w0,w8,w107,w21],[w108,w0,w8,w21],[w0,w109,w8,w3,w45],[w200,w0,w8,w3,w21,w45],[w0,w8,w3,w21,w45,w201],[w206,w0,w8,w3,w21,w45],[w207,w0,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 307 [16081862654080972768,4720299421330268017,10672965414348292575,1173220619886649104,1029690656569171444,1028335700931781794,2618876109331226475,16124889919530727972,16191607292265623681,4395371846492533553,1018751447032722090,6141134064680326435,16102090480053848307,2159618816506461553,2486513914288933784,14963810415918576194,13779594473840234285,17590495278453104116,4888690380039655440,18339184654167695939,18226261832528885789,7052428148410164259,17570826880601928751,2532186559799564573,6083057914261937652,2158867020548805156,9079787983192843240,17878716464424619521,16380229712620881379,4995330661583903152,16293535144617435934,6006897981381393497,16092647756423622883,1626326514305020049,11033247967523344863,16116445686053442015,994611483056667537,2521894707225558463,11664070275806387969,2158246625760112898,74]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := [[w53,w0,w8,w3,w21,w45],[w53,w0,w8,w3,w45],[w0,w8,w3,w21,w45,w93],[w61,w0,w8,w3,w21,w45],[w0,w8,w17,w3,w21,w45],[w0,w8,w17,w21,w45],[w0,w8,w17,w21],[w0,w8,w3,w21,w45,w208],[w209,w0,w8,w3,w21,w45],[w35,w0,w8,w3,w21,w45],[w35,w0,w8,w21,w45],[w35,w0,w8,w21],[w53,w0,w216,w8,w3,w21],[w53,w217,w0,w8,w3,w21],[w53,w0,w8,w3,w218,w21],[w53,w0,w8,w219,w3,w21],[w0,w8,w3,w21,w45],[w53,w31,w0,w8,w3],[w53,w0,w8,w3,w21,w93],[w53,w61,w0,w8,w3,w21],[w78,w8,w3,w21],[w83,w8,w3,w21],[w8,w3,w220,w21],[w221,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 255 [17699673262643958771,16083292560812108317,2157420551077754785,2157862093588651930,2570697923526516666,2158575467376872244,16079291007386579674,2157683678474270865,13083484464043122490,8716311419575475697,5833805982565277172,13777621431373330959,4477056668805504507,17429523581741076251,11310666552755333661,16079254714112941554,3509625581956100785,16080979830026318002,10333784271950312881,10511196050205826856,5340691510188383737,16072969533327315423,6987559004295526049,17438464715213045567,16102896055613358621,11192084234138658465,797154946676642371,4774529128167977739,3329446412392023951,11199592747809918805,12817002802672508405,2157518760653406040,10511269717592891270,10817066725277720113,3643939417950286303,16302487368287511134,2170981413540601361,1974755]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := [[w0,w8,w3,w24,w21],[w0,w3,w24,w21],[w111,w0,w8,w3,w21],[w111,w0,w3,w21],[w0,w64,w8,w3,w21],[w36,w0,w8,w3,w21],[w0,w8,w174,w3,w21],[w0,w175,w8,w3,w21],[w222,w8,w3,w21],[w223,w8,w3,w21],[w0,w8,w135,w3,w21],[w0,w224,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 242 [463633608070864765,3372965013510893825,3693582604707160846,2159953068298280484,2586133940678025131,1161419501970837294,12749742583769719297,6751422859200832309,16365555355258630623,134923541720079907,2532463635430972923,295928752294126642,18357554105379209233,16088130132702781332,134844176815487649,16121230740851858942,5770536314195552433,5828402416021790480,14564063011305435874,16437630545552087589,16437630545506172417,10156816954421215489,3684540716323909860,2469138366709433154,53756467]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_5 : List (List Nat) := (((s6_d_5_0 ++ s6_d_5_1) ++ (s6_d_5_2 ++ (s6_d_5_3 ++ s6_d_5_4))) ++ ((s6_d_5_5 ++ s6_d_5_6) ++ (s6_d_5_7 ++ (s6_d_5_8 ++ s6_d_5_9))))
set_option maxRecDepth 16384 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) (LevelN_append s6_l_5_2 (LevelN_append s6_l_5_3 s6_l_5_4))) (LevelN_append (LevelN_append s6_l_5_5 s6_l_5_6) (LevelN_append s6_l_5_7 (LevelN_append s6_l_5_8 s6_l_5_9))))
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 228 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w32,w0,w8,w3,w21],[w0,w8,w4,w3,w21],[w117,w0,w8,w3,w21],[w5,w0,w8,w3,w21],[w15,w0,w8,w3,w21],[w0,w8,w3,w11,w21],[w10,w0,w8,w3,w21],[w116,w0,w8,w3,w21],[w170,w0,w8,w3,w21],[w0,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 408 [12745223092991693536,16211689859428060686,7790482021050289232,207447654840270125,16147586168225009679,10195425051097289936,1014169820386695967,220431163969313823,2021555541956755758,4680050155135709408,14752856338624028416,4567766092507058140,2166477772021530871,4543587968192938740,1212013662093643288,4564749318401101840,2518296211092094810,531158701583502399,1080917651446882320,2453913412237929984,4562977856035021517,9008303230103086,1316214322687443681,18090787016725631055,16226823783862980388,17356948778112882160,220120368394862676,2370055452276818558,5705232855693720591,5696518269365928519,1166680556639948296,1225542121613954817,3432581083724616944,1011989462854583035,1009947654145051951,3442141960530300930,80977237118022398,1670555211900460575,284538066788429825,3620859963702047039,15632970732837910001,4819317854096670351,14743793]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w8,w3,w21,w18],[w46,w0,w8,w3,w21],[w46,w8,w3,w21],[w186,w0,w8,w3,w21],[w0,w6,w8,w3,w21],[w0,w8,w3,w12,w21],[w13,w0,w8,w3,w21],[w7,w0,w8,w3,w21],[w0,w109,w8,w3,w21],[w0,w8,w3,w21,w45],[w53,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 468 [1869849261375880287,4111207096901386063,5329606497357736435,998478863287033617,1012061828962737982,1010988709941743108,16182824210005025004,8032732194685178817,3959563949744264944,17318293617951913071,11519429916801133069,8014278093637130744,1014341190942959353,11461117553058650271,72372063189601819,1295751569766088961,2315167030553541743,287191467144596817,2603844717820378207,3345931591861985086,16857785780960621870,2370244880949337356,6851098936313385988,4820806610109561341,1725019356110204452,3094610802013565103,4615701163756372804,1018516121990704916,6613752866571547620,504139159497024578,5918277759796705135,2243952762223457055,4764844831914869317,13911439138995303394,17137589392557384700,17501787464419176607,2891154787694670369,3796307093944963570,17716155229714571056,9177837203801648946,2536712760843252277,3888288684205134047,17658470798528305907,1097242221565194163,17323926746233248254,8055234987571212647,12625312784513435647,9185078122468556597,16203875570145668920,13257048420451450692,5892942882068230975,4994121610487192305,10182849056049409967,4264641824526652943,9174860426074452543,3743396322195344113,3656672153970881599]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_2 : List (List Nat) := [[w31,w0,w8,w3,w21],[w0,w8,w82,w3,w21],[w0,w8,w3,w21,w93],[w61,w0,w8,w3,w21],[w34,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_2 : LevelN true s6_T 6 s6_d_6_2 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 221 [17865835882367496963,1022937464151523123,3818559616933633821,17415377925586484495,7795235621470478145,644597498898694045,3635796752465654274,17469196813900767806,2175891677889950232,4583588128218039010,8010212203720614599,16438490763874207219,4558517997634395936,2514172090773352005,2864023419188486174,1090152396595826446,8014716902853190392,9165073915777886708,13768700618327927800,5386039389258531144,3527392602482261774,16366332425783213855,4909519744124493603,802]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ (s6_d_6_1 ++ s6_d_6_2))
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 (LevelN_append s6_l_6_1 s6_l_6_2))
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 26 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 26) (nx := s6_x_6) (decHints s6_P 26 [13968511674458278891,6723166162267394774,2283880091959234444,3363512633820]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 12159904539318724800
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,4,3,2,9,10,7,8,5,6]]
def s8_d_2 : List (List Nat) := [[w111,w170,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w170,w109,w8,w3],[w53,w170,w8,w3],[w111,w0,w3,w21],[w225,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 2 [50]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w170,w8,w3,w21],[w0,w6,w8,w3,w21],[w0,w109,w8,w3,w21],[w53,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 13 [668864677880576]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 17 [5882142297249822432,1124]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3]]
def s9_d_1 : List (List Nat) := [[w44,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w32,w8,w3],[w5,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12801]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 7378697629483820646
def s10_R : List Nat := [0,1]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4]
def s10_QM : List Nat := [1,8]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 3 2 2 4 5 15 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_1 : List (List Nat) := [[w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 2 := lowSearch s10_B s10_l_1 (by decide +kernel)

def s11_T : Nat := 1934888513964743386
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[1,0,2],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[3,0,1],true),(3689348814741910323,2,[0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s11_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s11_d_3 : List (List Nat) := [[w8,w2,w3,w21],[w226,w8,w3,w21],[w6,w2,w3,w21],[w226,w6,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [481]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w32,w0,w8,w3,w21],[w5,w0,w8,w3,w21],[w15,w0,w8,w3,w21],[w116,w0,w8,w3,w21],[w0,w6,w8,w3,w21],[w0,w6,w3,w21],[w7,w0,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 23 [3535933123541886225,53617443]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 23 [2533998133809472037,287230255115]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 503847896420845310
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s12_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,4,3]]
def s12_d_4 : List (List Nat) := [[w0,w8,w4,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [2]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 14 [2167322265482445362,480]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7993448358971600622
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s13_QM : List Nat := [1,16,256,4096,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2784]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12681204150587666428
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 12 4 16 18764998447377 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12163282290579646668
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 3381691970726276846
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 247403233137325038
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18446462603027742720,8,[0,1,2,3],false) := mkSlice (w := 16) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,6,[4,1,3,2],true) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (281470681808895,5,[2,0,1,3],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_20 : SliceProp true s17_R s17_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_21 : SliceProp true s17_R s17_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(18446462603027742720,8,[0,1,2,3],false),(12297829382473034410,6,[4,1,3,2],true),(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[2,0,1,3],false),(71776119077928960,4,[0,1,2],false),(17361376567555522560,4,[0,1,3],false),(1085086035472220160,4,[0,1,3],false),(16557098929935,4,[0,1,3],false),(67555025218437360,4,[0,1,4],false),(12297641735351828480,4,[1,2,3],true),(6148820867675914240,4,[1,2,3],false),(93823560602965,4,[2,1,3],false),(14757395258967641292,4,[4,3,0,2],true),(3689348814741910323,4,[0,3,2,4],false),(12249977906276641280,3,[4,1,2],true),(6124988953138320640,3,[4,1,2],true),(5787213827046133840,3,[1,3,4],false),(3472328296227680304,3,[0,3,4],false),(3689292520605548544,3,[0,3,2],false),(9838263505978427528,3,[4,3,2],true)]
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_21
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(8,[(1,0,2)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(0,[(1,0,1),(2,4,3)]),(1,[(0,0,3)]),(0,[(2,1,2),(1,0,1)]),(1,[(2,1,3)]),(8,[(1,0,1)]),(9,[(1,0,1)]),(0,[(0,0,1),(1,4,3)]),(0,[(1,0,3)]),(0,[(2,0,3),(1,4,3)]),(2,[(0,1,2)]),(2,[(0,1,3),(0,1,2)]),(1,[(2,2,3)]),(9,[(1,0,2)]),(7,[(1,0,2)]),(2,[(0,0,1)]),(2,[(0,0,1),(0,1,3)]),(2,[(0,0,2)]),(2,[(3,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3),(3,4,1)]),(0,[(1,1,3)]),(2,[(0,1,2),(3,4,0)]),(13,[(0,0,2),(3,3,1)]),(0,[(0,2,3),(3,4,1)]),(1,[(0,2,3),(3,4,1)]),(7,[(2,1,2)]),(2,[(3,1,2)]),(13,[(3,0,2)]),(13,[(0,0,2)]),(12,[(0,1,2)]),(0,[(0,0,1)]),(0,[(1,0,1),(0,0,1)]),(0,[(0,0,1),(1,1,2)]),(0,[(0,0,1),(1,0,1),(1,1,2)]),(1,[(2,1,3),(0,0,3)]),(0,[(0,1,3),(1,0,1)]),(1,[(0,1,2)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,0,3),(0,0,1)]),(0,[(0,1,2)]),(13,[(0,0,1)]),(0,[(2,1,2)]),(2,[(3,0,1)]),(0,[(0,0,1),(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3),(0,0,1)]),(0,[(0,2,3),(3,0,1)]),(0,[(0,2,3),(1,4,1)]),(2,[(0,1,2),(1,4,0)]),(0,[(0,0,1),(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3),(0,0,1)]),(0,[(3,2,3)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,0,2),(1,4,3)]),(0,[(1,0,1),(0,0,2)]),(0,[(1,0,1),(1,1,3)]),(0,[(3,1,3),(1,0,1)]),(0,[(3,1,3),(0,0,2)]),(0,[(0,0,2)]),(0,[(1,0,1),(0,2,3)]),(1,[(0,2,3)]),(0,[(3,2,3),(1,0,1)]),(0,[(3,2,3),(1,0,1),(0,0,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,0,3),(3,4,2)]),(1,[(0,0,3),(0,2,3)]),(0,[(1,0,1),(2,0,3)]),(0,[(2,0,3),(1,1,2)]),(0,[(2,0,3),(3,1,2)]),(8,[(2,0,2)]),(0,[(2,0,3)]),(1,[(0,0,3),(2,2,3)]),(1,[(0,1,3)]),(13,[(3,0,1)]),(1,[(0,1,3),(0,0,3)]),(1,[(0,1,3),(3,4,2)]),(0,[(3,1,3),(0,1,2)]),(0,[(0,1,2),(1,0,1)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,1,2)]),(1,[(2,1,3),(3,4,0)]),(0,[(2,1,2),(1,1,3)]),(0,[(0,0,2),(1,0,1),(1,1,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,0,1)]),(0,[(0,1,3),(1,1,3)]),(0,[(0,1,3),(1,1,3),(1,0,1)]),(0,[(1,1,3),(0,4,2)]),(0,[(1,1,3),(2,4,2)]),(10,[(2,1,2)]),(3,[(1,1,2),(0,4,3)]),(0,[(2,1,3),(1,0,1)]),(0,[(3,1,3)]),(1,[(2,2,3),(3,4,0)]),(0,[(0,2,3),(3,4,0)]),(0,[(1,0,1),(1,2,3)]),(0,[(2,2,3),(1,0,1)]),(0,[(3,2,3),(0,0,2)]),(0,[(2,0,1),(1,4,3)]),(8,[(2,0,1),(1,3,2)]),(9,[(2,0,1),(1,3,2)]),(6,[(0,1,2)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(3,0,1),(3,4,2)]),(8,[(2,0,1)]),(2,[(2,1,3),(3,0,1)]),(0,[(3,0,1),(1,4,3)]),(0,[(2,0,1),(3,0,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(3,4,1)]),(0,[(3,0,2),(1,4,3)]),(0,[(2,0,1),(3,0,2)]),(0,[(1,0,3),(2,0,1)]),(9,[(2,0,1)]),(0,[(2,1,2),(2,0,1)]),(0,[(2,0,1),(0,1,3)]),(0,[(1,0,3),(0,4,1)]),(0,[(3,2,3),(2,0,1)]),(0,[(1,0,3),(0,4,2)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,1,3),(2,0,1)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,0,1),(3,1,2)]),(0,[(1,1,3),(2,0,1)]),(0,[(3,1,3),(2,0,1)]),(0,[(0,2,3),(1,4,0)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,2,3),(2,0,1)]),(12,[(3,1,2)]),(8,[(2,0,2),(1,3,1)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,0,3),(2,1,2)]),(0,[(2,0,3),(3,0,1)]),(0,[(3,0,1),(1,1,2)]),(0,[(1,1,3),(3,0,1)]),(0,[(3,1,3),(3,0,1)]),(0,[(2,2,3),(3,0,1)]),(0,[(3,2,3),(3,0,1)]),(0,[(3,0,1),(1,2,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,0,3),(2,4,1)]),(0,[(2,1,3),(1,4,3)]),(10,[(0,0,2)]),(0,[(1,0,3),(0,0,2)]),(0,[(3,2,3),(1,0,3),(0,0,2)]),(0,[(0,1,3),(0,0,2)]),(0,[(1,1,3),(0,0,2)]),(0,[(2,1,3),(0,0,2)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(2,1,3),(1,0,2)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,2)]),(0,[(1,0,3),(2,0,2)]),(0,[(1,1,3),(2,0,2)]),(0,[(2,1,3),(2,0,2)]),(0,[(3,0,2),(1,4,1)]),(0,[(2,0,3),(3,0,2)]),(0,[(0,1,3),(3,0,2)]),(0,[(1,1,3),(3,0,2)]),(0,[(2,1,3),(3,0,2)]),(0,[(3,1,3),(3,0,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,3),(2,0,3)]),(0,[(2,1,3),(2,0,3)]),(9,[(2,0,2),(1,3,1)]),(6,[(2,0,2),(3,3,1)]),(9,[(2,0,2)]),(0,[(0,1,2),(1,0,3)]),(4,[(0,2,3),(3,4,0)]),(0,[(3,1,2),(1,0,3)]),(0,[(1,0,3),(1,1,3)]),(0,[(2,0,3),(1,1,3),(1,0,3)]),(0,[(2,1,3),(1,0,3)]),(0,[(2,1,3),(1,0,3),(2,0,3)]),(7,[(2,0,2),(2,1,2)]),(0,[(1,0,3),(1,2,3)]),(0,[(2,2,3),(1,0,3)]),(0,[(1,0,3),(2,4,2)]),(7,[(2,0,2)]),(10,[(2,0,2)]),(0,[(0,1,2),(1,4,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(0,0,2),(1,0,3),(1,1,2)]),(6,[(0,0,2)]),(7,[(1,1,2)]),(0,[(2,1,3),(3,4,2)]),(0,[(1,2,3),(0,4,1)]),(0,[(3,2,3),(3,4,1)]),(7,[(1,0,2),(1,1,2)]),(10,[(0,1,2)]),(6,[(2,0,2)]),(13,[(0,0,1),(3,3,2)]),(0,[(2,1,2),(1,0,3),(3,1,2)]),(0,[(0,1,2),(1,0,3),(1,1,2)]),(0,[(2,1,3),(1,0,3),(1,1,3)]),(0,[(1,0,3),(1,1,3),(1,2,3)]),(6,[(2,1,2),(3,3,0)]),(10,[(2,0,2),(3,3,1)]),(10,[(2,1,2),(3,3,0)]),(0,[(1,1,3),(3,4,0)]),(0,[(1,1,3),(1,4,0)]),(0,[(3,1,2),(1,0,3),(1,2,3)]),(0,[(3,2,3),(0,1,2)]),(0,[(2,0,3),(1,2,3)]),(0,[(3,0,3),(1,4,1)]),(0,[(3,0,3),(3,4,1)]),(0,[(3,0,3)]),(0,[(3,0,3),(0,1,2)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,3),(1,4,0)]),(0,[(0,1,2),(1,1,2)]),(0,[(3,1,3),(1,4,0)]),(0,[(1,1,2),(2,4,3)]),(0,[(2,1,2),(1,4,0)]),(0,[(2,1,2),(1,4,3)]),(0,[(1,1,2),(1,1,3)]),(0,[(2,1,3),(1,1,2)]),(0,[(2,1,3),(1,4,0)]),(0,[(2,1,2),(3,1,2)]),(0,[(2,1,3),(1,1,3),(1,1,2)]),(0,[(0,1,2),(1,1,3),(1,1,2)]),(0,[(1,1,3),(2,4,0)]),(0,[(0,0,2),(1,1,3),(1,1,2)]),(0,[(2,1,3),(2,1,2)]),(0,[(2,1,3),(0,0,2),(1,1,2)]),(0,[(0,0,2),(1,1,2)]),(0,[(3,1,2),(1,4,3)]),(0,[(2,2,3),(1,1,2)]),(0,[(0,1,3),(3,1,2)]),(0,[(1,1,3),(3,1,2)]),(0,[(2,1,3),(3,1,2)]),(0,[(3,1,3),(3,1,2)]),(0,[(0,1,3),(3,4,0)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,1,3),(3,4,2)]),(0,[(1,1,3),(3,4,2)]),(0,[(1,1,3),(0,4,0)]),(0,[(3,1,3),(3,4,0)]),(0,[(1,1,3),(1,2,3)]),(0,[(3,2,3),(1,4,0)]),(0,[(1,1,3),(1,4,2)]),(0,[(2,1,3),(3,4,0)]),(0,[(2,1,3),(1,2,3)]),(0,[(0,2,3),(2,0,2)]),(0,[(1,2,3),(2,4,1)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,1,2),(1,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,8,9,12,13,14,15,17,18,19,21,22,24,25],[0,4,10,11,16,20,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,256,512,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,16777216,33554432]
def s17_QM : List Nat := [1,16,1024,2048,65536,1048576,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 283 283 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[10,6,8,4,16,1,2,3,7,13,14,21,11,5,19,15],[9,17,22,18,12,0,38,26,96,37,171,34,39,53,40,35],[47,24,66,225,116,59,117,28,29,99,101,220,61,68,87,46],[42,92,45,50,20,52,100,41,213,114,49,132,98,115,36,74],[128,108,32,44,201,203,158,214,51,54,107,102,33,331,30,48],[219,95,141,244,126,120,285,288,169,338,373,207,289,291,294,383],[202,224,287,337,351,398,160,196,146,205,70,292,296,319,350,364],[370,476,625,284,286,293,295,305,335,336,355,357,359,374,375,379],[381,384,407,408,412,415,417,820,1029,97,303,304,311,333,343,345],[347,348,354,371,372,376,388,391,399,403,405,447,448,482,592,670],[671,94,144,212,73,300,302,306,307,308,309,317,321,329,330,332],[334,340,349,361,367,369,382,385,387,394,396,402,404,425,454,487],[553,555,584,601,112,60,197,283,290,297,298,310,315,316,322,325],[327,339,342,353,358,366,377,386,390,397,400,401,409,410,424,428],[451,463,477,484,488,490,492,496,497,506,554,556,558,566,581,583],[606,613,622,624,672,788,831,940,1023,1153,1164,1200,198,299,301,312],[314,318,323,346,352,362,368,378,380,389,393]]
def s17_d_2 : List (List Nat) := [[w26,w227,w228],[w16,w17,w229],[w20,w230,w231],[w8,w231,w232],[w233,w17,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 3 [2463866272923871]) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 5 = s17_d_2.length := rfl
def s17_d_3_0 : List (List Nat) := [[w26,w3,w228,w234],[w4,w227,w228,w21],[w26,w13,w227,w27],[w26,w32,w227,w235],[w26,w72,w227,w21],[w72,w227,w21,w201],[w236,w8,w227,w18],[w26,w0,w227,w191],[w26,w111,w227,w18],[w111,w227,w38,w18],[w72,w227,w38,w18],[w16,w17,w227,w18],[w237,w16,w17,w18],[w16,w238,w17,w18],[w239,w16,w17,w18],[w16,w3,w18,w240],[w46,w8,w17,w241],[w8,w238,w242,w18],[w46,w8,w17,w229],[w46,w243,w8,w219],[w46,w111,w243,w8],[w46,w111,w243,w18],[w46,w111,w243],[w244,w8,w230,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_0 : LevelN true s17_T 3 s17_d_3_0 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 7 [6666446511884266639]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_1 : List (List Nat) := [[w243,w55,w8,w18],[w243,w0,w245,w8],[w111,w246,w21,w18],[w14,w8,w247,w21],[w171,w245,w8,w227],[w243,w245,w6,w8],[w245,w8,w230,w18],[w245,w8,w227,w248],[w243,w245,w8,w227],[w243,w245,w8,w18],[w243,w245,w8],[w249,w52,w227,w201],[w20,w249,w8,w230],[w249,w8,w230,w201],[w250,w8,w227,w18],[w249,w8,w227,w251],[w249,w8,w227,w252],[w253,w249,w8,w18],[w254,w8,w227,w18],[w249,w8,w255,w18],[w256,w8,w227,w18],[w8,w227,w63,w257],[w8,w227,w63,w258],[w8,w259,w18,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_1 : LevelN true s17_T 3 s17_d_3_1 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 3 [1357965839]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_2 : List (List Nat) := [[w8,w238,w231,w18],[w53,w8,w17,w229],[w52,w260,w227,w45],[w52,w231,w227,w18],[w20,w23,w231,w234],[w20,w231,w227,w18],[w20,w231,w3,w261],[w34,w20,w230,w45],[w262,w20,w3,w21],[w263,w19,w20,w21],[w262,w20,w23,w21],[w20,w23,w21,w264],[w224,w8,w238,w18],[w265,w17,w18,w234],[w265,w227,w18,w45],[w265,w3,w18,w266],[w243,w8,w260,w45],[w267,w8,w231,w18],[w67,w231,w18,w234],[w8,w230,w231,w18],[w268,w8,w231,w18],[w243,w8,w231,w18],[w34,w269,w8,w18],[w34,w8,w270,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_2 : LevelN true s17_T 3 s17_d_3_2 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 13 [415956447312916976,630749330530368287]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_3 : List (List Nat) := [[w34,w8,w271,w45],[w8,w58,w21,w229],[w8,w271,w17,w21],[w65,w8,w21,w241],[w65,w8,w21,w229],[w272,w8,w17,w229],[w67,w66,w21,w266],[w262,w8,w66,w21],[w8,w66,w21,w264],[w53,w20,w82,w230],[w20,w230,w273,w21],[w53,w243,w274,w8],[w53,w275,w227,w18],[w53,w82,w227,w252],[w276,w227,w21,w201],[w8,w230,w277,w21],[w111,w20,w230,w21],[w278,w8,w230,w21],[w20,w224,w230,w21],[w279,w20,w3,w21],[w22,w20,w23,w227],[w237,w22,w20,w23],[w279,w20,w23,w21],[w22,w20,w230,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_3 : LevelN true s17_T 3 s17_d_3_3 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 6 [10236109311668254255,6486815]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_4 : List (List Nat) := [[w20,w23,w247,w21],[w263,w22,w20,w23],[w280,w20,w230,w23],[w111,w230,w21,w201],[w281,w111,w227,w18],[w111,w227,w21,w251],[w111,w227,w252,w21],[w111,w253,w21,w18],[w111,w255,w21,w18],[w111,w230,w277,w21],[w111,w227,w282,w21],[w224,w283,w227,w18],[w22,w243,w8,w23],[w22,w8,w23,w241],[w243,w8,w23,w284],[w8,w63,w247,w21],[w67,w285,w230,w21],[w280,w243,w8,w23],[w46,w111,w246,w21],[w286,w41,w227,w21],[w16,w238,w242,w21],[w287,w111,w227,w21],[w46,w111,w288,w21],[w289,w111,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_4 : LevelN true s17_T 3 s17_d_3_4 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 0 []) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_5 : List (List Nat) := [[w290,w8,w227,w21],[w291,w8,w227,w21],[w249,w8,w227,w292],[w267,w84,w0,w6],[w53,w267,w0,w191],[w0,w259,w293,w45],[w267,w8,w17,w292],[w111,w246,w220,w21],[w111,w294,w220,w21],[w221,w111,w246,w21],[w295,w296,w24,w21],[w295,w297,w24,w21],[w295,w82,w24,w292],[w298,w111,w227,w21],[w111,w227,w21,w292],[w299,w227,w21,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_5 : LevelN true s17_T 3 s17_d_3_5 := levelStep_fast (nl := 5) (nx := s17_x_2) (decHints s17_P 4 [397586446623]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3 : List (List Nat) := ((s17_d_3_0 ++ (s17_d_3_1 ++ s17_d_3_2)) ++ (s17_d_3_3 ++ (s17_d_3_4 ++ s17_d_3_5)))
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := (LevelN_append (LevelN_append s17_l_3_0 (LevelN_append s17_l_3_1 s17_l_3_2)) (LevelN_append s17_l_3_3 (LevelN_append s17_l_3_4 s17_l_3_5)))
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 136 = s17_d_3.length := by decide +kernel
def s17_d_4_0 : List (List Nat) := [[w4,w3,w228,w21,w234],[w26,w13,w3,w27,w234],[w13,w4,w227,w21,w27],[w26,w8,w227,w3,w27],[w237,w26,w8,w3,w27],[w28,w8,w227,w3,w21],[w237,w28,w8,w3,w21],[w8,w4,w3,w21,w300],[w34,w8,w227,w27,w18],[w8,w3,w21,w300,w18],[w249,w0,w8,w227,w27],[w0,w8,w227,w228,w21],[w111,w0,w227,w21,w27],[w34,w301,w0,w8,w27],[w34,w0,w8,w302,w27],[w67,w0,w227,w21,w27],[w301,w0,w8,w94,w21],[w0,w8,w94,w21,w300],[w67,w0,w303,w21,w27],[w95,w0,w8,w21,w300],[w304,w95,w0,w8,w21],[w8,w227,w3,w21,w29],[w237,w8,w3,w21,w29],[w8,w3,w305,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 27 [10066104335474408591,13025759359969392703,6641838724890227223,529839223490]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w30,w8,w82,w227,w21],[w26,w32,w3,w235,w234],[w32,w4,w227,w235,w21],[w26,w13,w32,w227,w21],[w112,w32,w8,w227,w21],[w249,w32,w8,w227,w18],[w171,w32,w8,w227,w21],[w32,w8,w227,w63,w21],[w111,w32,w227,w21,w18],[w111,w0,w227,w100,w21],[w111,w32,w227,w220,w21],[w26,w8,w227,w3,w33],[w237,w26,w8,w3,w33],[w8,w4,w3,w21,w306],[w131,w4,w3,w45,w234],[w26,w134,w8,w3,w234],[w26,w72,w3,w21,w234],[w72,w4,w227,w21],[w26,w8,w178,w227,w21],[w75,w8,w4,w227,w21],[w46,w111,w4,w227,w21],[w46,w112,w8,w227,w21],[w46,w8,w115,w227,w21],[w307,w0,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [17960175629530382139,13975734757768307121,75354011439]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w111,w0,w4,w227,w21],[w0,w236,w8,w227,w21],[w26,w249,w0,w8,w227],[w249,w8,w4,w227,w18],[w26,w0,w3,w191,w234],[w0,w4,w227,w191,w21],[w26,w31,w0,w6,w227],[w244,w0,w8,w227,w21],[w26,w0,w8,w227,w235],[w26,w13,w0,w227,w45],[w308,w8,w4,w227,w21],[w194,w84,w4,w3,w234],[w0,w109,w309,w227,w45],[w267,w0,w8,w309,w21],[w26,w267,w0,w8,w3],[w0,w8,w227,w310,w21],[w26,w111,w0,w227,w21],[w26,w8,w227,w3,w293],[w26,w311,w312,w8,w3],[w221,w111,w4,w227,w21],[w221,w112,w8,w227,w21],[w112,w0,w227,w24,w21],[w0,w4,w3,w313,w21],[w0,w8,w314,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [1069883917862105391,1310285522443433409,77249]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w111,w112,w0,w227,w21],[w111,w4,w227,w220,w21],[w111,w0,w227,w211,w21],[w111,w0,w314,w227,w21],[w0,w314,w4,w227,w21],[w111,w4,w227,w21,w18],[w111,w0,w227,w21,w201],[w112,w0,w8,w227,w315],[w112,w311,w0,w8,w227],[w316,w8,w115,w227,w21],[w312,w8,w115,w227,w21],[w317,w8,w4,w227,w21],[w267,w0,w8,w318,w21],[w237,w1,w8,w21,w37],[w8,w227,w3,w37,w38],[w237,w8,w3,w37,w38],[w8,w3,w123,w37,w234],[w5,w8,w82,w227,w37],[w8,w82,w227,w37,w18],[w8,w23,w227,w21,w37],[w237,w8,w23,w21,w37],[w23,w68,w21,w37,w234],[w67,w23,w21,w37,w234],[w8,w230,w23,w21,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [3296954853729950737,14035671343937870989,2]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w263,w8,w23,w21,w37],[w8,w3,w21,w37,w241],[w319,w8,w3,w21,w37],[w249,w0,w8,w227,w37],[w278,w0,w8,w227,w21],[w0,w8,w227,w235,w37],[w0,w8,w227,w277,w21],[w13,w0,w17,w37,w234],[w13,w0,w227,w37,w45],[w0,w8,w17,w227,w37],[w237,w0,w8,w17,w37],[w0,w8,w238,w17,w37],[w239,w0,w8,w17,w37],[w0,w8,w3,w37,w240],[w0,w320,w8,w227,w37],[w111,w0,w227,w21,w37],[w8,w82,w227,w220,w37],[w0,w82,w227,w24,w37],[w0,w227,w3,w24,w37],[w237,w0,w3,w24,w37],[w111,w0,w82,w227,w37],[w0,w8,w321,w238,w17],[w5,w8,w227,w118,w21],[w117,w249,w8,w227,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 9 [1106920080361479185,0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w117,w8,w227,w63,w21],[w8,w227,w118,w21,w18],[w111,w117,w227,w21,w18],[w121,w8,w23,w21,w234],[w121,w8,w227,w21,w18],[w121,w8,w3,w21,w261],[w8,w230,w322,w21],[w67,w117,w8,w230,w21],[w53,w117,w0,w227,w235],[w0,w8,w238,w323,w21],[w8,w227,w118,w220,w21],[w0,w227,w118,w24,w21],[w111,w0,w227,w118,w21],[w0,w227,w118,w211,w21],[w111,w117,w227,w220,w21],[w111,w307,w0,w227,w21],[w237,w1,w8,w41,w21],[w75,w1,w8,w21,w234],[w0,w1,w8,w21,w240],[w0,w8,w227,w324,w21],[w111,w0,w227,w21,w38],[w72,w0,w227,w21,w38],[w5,w6,w41,w227,w21],[w5,w55,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 18 [2147016015900689089,18032149296148701484,193]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w75,w5,w8,w227,w21],[w46,w111,w5,w227,w21],[w249,w5,w8,w227,w18],[w5,w0,w227,w191,w21],[w239,w0,w8,w40,w21],[w111,w0,w227,w123,w21],[w221,w111,w5,w227,w21],[w5,w0,w3,w313,w21],[w111,w5,w227,w220,w21],[w111,w5,w227,w21,w18],[w22,w8,w227,w3,w18],[w237,w22,w8,w3,w18],[w8,w127,w3,w21,w241],[w0,w127,w3,w21,w240],[w0,w8,w3,w21,w325],[w44,w0,w3,w21,w240],[w20,w8,w3,w21,w326],[w0,w8,w3,w306,w45],[w0,w8,w3,w33,w240],[w0,w8,w3,w21,w327],[w34,w6,w41,w18,w234],[w6,w41,w227,w21,w18],[w52,w41,w227,w3,w21],[w237,w52,w41,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 9 [1115961365321760529,11]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w64,w41,w3,w18,w234],[w8,w328,w3,w18,w234],[w34,w8,w41,w23,w234],[w34,w8,w41,w227,w18],[w8,w41,w23,w227,w21],[w237,w8,w41,w23,w21],[w329,w8,w23,w21,w234],[w8,w41,w230,w23,w21],[w263,w8,w41,w23,w21],[w8,w41,w3,w21,w241],[w319,w8,w41,w3,w21],[w6,w16,w82,w18,w234],[w6,w16,w227,w21,w18],[w16,w17,w3,w18,w234],[w16,w17,w18,w234],[w16,w227,w3,w18,w45],[w237,w16,w3,w18,w45],[w16,w8,w82,w227,w18],[w72,w8,w227,w21,w18],[w53,w8,w178,w227,w18],[w20,w8,w178,w227,w21],[w55,w8,w227,w21,w18],[w46,w171,w8,w82,w234],[w46,w171,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 32 [3427244474427830575,4965483843202102259,13555751250958692240,102023936440]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w46,w243,w6,w8,w21],[w46,w8,w17,w227,w18],[w237,w46,w8,w17,w18],[w8,w17,w242,w18,w234],[w46,w8,w238,w17,w18],[w239,w46,w8,w17,w18],[w46,w267,w8,w3,w18],[w46,w8,w219,w227,w18],[w46,w53,w243,w8,w3],[w46,w111,w8,w227,w18],[w46,w111,w227,w18],[w46,w243,w8,w82],[w46,w224,w8,w227,w18],[w46,w67,w8,w227,w21],[w67,w8,w260,w21,w234],[w8,w230,w260,w21],[w244,w8,w23,w21,w234],[w46,w67,w8,w230,w21],[w6,w55,w8,w227,w18],[w55,w8,w227,w3,w18],[w55,w8,w227,w18],[w237,w55,w8,w3,w18],[w226,w249,w8,w227,w18],[w0,w8,w3,w241,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 41 [12029312460146276879,13182573718148673855,16555548129840986991,1126176652192056816,3170868131406017786,8033315381658500027,9165]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_9 : List (List Nat) := [[w0,w8,w3,w18,w330],[w249,w8,w2,w227,w18],[w0,w245,w8,w227,w18],[w249,w8,w227,w331,w18],[w332,w249,w8,w227,w18],[w249,w0,w8,w230,w18],[w243,w249,w0,w8,w18],[w171,w0,w8,w333,w21],[w316,w8,w227,w63,w21],[w312,w8,w227,w63,w21],[w334,w0,w8,w63,w21],[w308,w8,w227,w21,w18],[w0,w23,w335,w45,w234],[w0,w109,w230,w23,w45],[w0,w8,w231,w227,w18],[w34,w0,w8,w230,w45],[w67,w0,w227,w21,w45],[w262,w0,w8,w3,w21],[w267,w0,w8,w23,w21],[w0,w8,w23,w21,w240],[w67,w0,w230,w21,w45],[w19,w0,w8,w230,w21],[w263,w19,w0,w8,w21],[w262,w0,w8,w23,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_9 : LevelN true s17_T 4 s17_d_4_9 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 16 [17910374960429211964,204866321233]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_10 : List (List Nat) := [[w0,w8,w23,w21,w264],[w0,w8,w336,w58,w21],[w337,w0,w8,w58,w21],[w243,w0,w8,w17,w21],[w0,w8,w17,w21,w241],[w269,w0,w8,w17,w21],[w0,w8,w17,w21,w229],[w0,w8,w270,w3,w21],[w243,w0,w8,w219,w21],[w53,w20,w0,w82,w227],[w53,w243,w0,w8,w82],[w0,w8,w273,w227,w21],[w0,w8,w230,w273,w21],[w53,w67,w0,w230,w21],[w0,w8,w230,w338,w21],[w111,w20,w0,w227,w21],[w20,w0,w224,w227,w21],[w339,w8,w227,w3,w21],[w20,w340,w227,w3,w21],[w111,w243,w0,w8,w21],[w341,w111,w227,w21,w18],[w111,w215,w227,w21,w18],[w111,w0,w227,w277,w21],[w111,w214,w227,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_10 : LevelN true s17_T 4 s17_d_4_10 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 15 [10211613997613774111,15857789168740421394]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_11 : List (List Nat) := [[w342,w111,w227,w21,w18],[w111,w227,w331,w21,w18],[w332,w111,w227,w21,w18],[w111,w0,w230,w21,w18],[w111,w243,w0,w21,w18],[w111,w243,w0,w21],[w0,w224,w8,w230,w21],[w317,w8,w227,w21,w18],[w67,w14,w8,w230,w21],[w67,w0,w8,w247,w21],[w280,w8,w227,w3,w18],[w8,w227,w3,w18,w284],[w171,w8,w227,w18,w59],[w60,w8,w18,w59,w234],[w6,w8,w343,w18,w234],[w243,w6,w8,w18,w59],[w344,w6,w8,w18,w59],[w34,w8,w18,w345],[w20,w8,w3,w261,w59],[w64,w8,w17,w18,w234],[w64,w8,w3,w18,w345],[w243,w8,w3,w18,w59],[w344,w8,w3,w18,w59],[w8,w3,w241,w18,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_11 : LevelN true s17_T 4 s17_d_4_11 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 47 [15402897594299957103,11598396012036644648,17338726292261572444,18162744307744961033,5167052936766610336,11203684411641676020]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_12 : List (List Nat) := [[w8,w3,w18,w330,w59],[w8,w3,w18,w330],[w8,w3,w346,w59],[w171,w245,w8,w3,w234],[w245,w6,w8,w227,w18],[w249,w171,w8,w227,w18],[w249,w8,w227,w18,w347],[w243,w249,w6,w8,w18],[w245,w8,w227,w18],[w249,w52,w8,w227,w18],[w20,w249,w8,w23,w234],[w20,w249,w8,w227,w18],[w20,w249,w8,w3,w261],[w249,w8,w230,w18],[w249,w8,w227,w348,w18],[w349,w249,w8,w227,w18],[w249,w8,w227,w18,w201],[w350,w249,w8,w227,w18],[w249,w8,w227,w18,w248],[w243,w249,w8,w227,w18],[w243,w249,w8,w18],[w20,w351,w8,w227,w21],[w352,w171,w8,w23,w234],[w352,w171,w8,w227,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_12 : LevelN true s17_T 4 s17_d_4_12 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 67 [17850236714975825787,13933931069253065552,8880107899499517427,3593610049854955387,7849913968630914297,4746674289291354687,4175258079454766064,8864242912445265871,17849526600403796447,17359038587881234268,12771660917845958560,4066807]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_13 : List (List Nat) := [[w352,w171,w8,w3,w261],[w171,w52,w8,w227,w21],[w274,w171,w8,w21,w234],[w171,w8,w260,w21,w234],[w171,w8,w333,w21,w18],[w34,w171,w8,w21,w261],[w171,w8,w230,w21],[w171,w8,w3,w21,w241],[w353,w60,w8,w18,w234],[w6,w8,w231,w18,w234],[w267,w6,w8,w21,w18],[w20,w6,w8,w230,w21],[w354,w8,w260,w21,w234],[w6,w260,w355,w21,w234],[w265,w6,w260,w21,w234],[w356,w8,w227,w21,w18],[w281,w6,w8,w227,w18],[w6,w8,w227,w252,w21],[w357,w8,w227,w21,w18],[w358,w8,w23,w21,w18],[w8,w230,w23,w359,w18],[w62,w8,w230,w23,w18],[w8,w23,w360,w21,w18],[w263,w62,w8,w23,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_13 : LevelN true s17_T 4 s17_d_4_13 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 28 [17848242171723112671,18071194607491431949,18093158430451761187,206689860791483]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_14 : List (List Nat) := [[w361,w8,w23,w21],[w52,w8,w227,w63,w21],[w20,w8,w227,w63,w21],[w20,w8,w3,w362,w21],[w8,w230,w23,w63,w21],[w8,w230,w63,w21,w234],[w8,w230,w63,w21],[w263,w8,w23,w63,w21],[w363,w8,w63,w21,w234],[w8,w23,w362,w63,w21],[w364,w8,w23,w63,w21],[w8,w227,w63,w21,w261],[w334,w8,w63,w21,w18],[w8,w230,w227,w63,w21],[w243,w8,w63,w21],[w8,w230,w63,w21,w261],[w8,w365,w63,w21],[w366,w8,w63,w21,w234],[w8,w367,w63,w21,w234],[w7,w8,w362,w63,w21],[w364,w7,w8,w63,w21],[w8,w3,w63,w257,w234],[w351,w8,w227,w63,w21],[w8,w3,w63,w368,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_14 : LevelN true s17_T 4 s17_d_4_14 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 22 [12464746315990694843,13973560975748234014,13872245704302201786,10]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_15 : List (List Nat) := [[w67,w8,w227,w63,w21],[w369,w8,w63,w21,w234],[w370,w8,w227,w63,w21],[w371,w8,w227,w63,w21],[w8,w227,w362,w63,w21],[w372,w8,w227,w63,w21],[w373,w8,w227,w63,w21],[w374,w8,w227,w63,w21],[w334,w8,w63,w21],[w8,w230,w362,w63,w21],[w20,w8,w23,w375,w21],[w13,w20,w8,w230,w21],[w8,w23,w376,w21,w18],[w8,w230,w376,w21,w18],[w377,w8,w23,w21,w18],[w13,w8,w227,w18,w258],[w8,w227,w376,w21,w18],[w8,w230,w259,w21,w18],[w378,w8,w230,w23,w21],[w8,w17,w343,w18,w234],[w109,w8,w238,w17,w18],[w23,w335,w18,w45,w234],[w109,w230,w23,w18,w45],[w17,w343,w18,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_15 : LevelN true s17_T 4 s17_d_4_15 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 39 [180051676495916219,13906007048395165371,18139368708982431163,1085292467204911999,1084259182375358709,5]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_16 : List (List Nat) := [[w109,w238,w17,w18,w45],[w379,w8,w23,w18,w234],[w53,w8,w238,w3,w18],[w53,w8,w17,w227,w18],[w237,w53,w8,w17,w18],[w8,w17,w231,w18,w234],[w53,w8,w238,w17,w18],[w239,w53,w8,w17,w18],[w380,w53,w8,w3,w18],[w52,w260,w3,w45,w234],[w52,w231,w3,w18,w234],[w34,w52,w227,w18,w45],[w20,w231,w3,w18,w234],[w34,w20,w23,w45,w234],[w34,w20,w227,w18,w45],[w34,w20,w3,w261,w45],[w20,w230,w3,w21,w45],[w20,w23,w227,w21,w45],[w237,w20,w23,w21,w45],[w19,w20,w23,w21,w234],[w20,w230,w23,w21,w45],[w263,w20,w23,w21,w45],[w20,w3,w21,w241,w45],[w319,w20,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_16 : LevelN true s17_T 4 s17_d_4_16 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 38 [2243338078645765391,17390632531850164418,17883763322135084837,9439016932891291859,18426054624066272799,1829011791500573]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_17 : List (List Nat) := [[w64,w8,w3,w18,w266],[w224,w8,w17,w18,w234],[w224,w8,w227,w18,w45],[w224,w8,w3,w18,w266],[w265,w3,w18,w45,w234],[w8,w260,w17,w18,w234],[w8,w260,w227,w18,w45],[w8,w260,w3,w18,w266],[w8,w231,w227,w18,w45],[w8,w231,w3,w18,w266],[w8,w381,w231,w3,w18],[w8,w23,w231,w18,w234],[w8,w231,w227,w18],[w8,w231,w3,w261,w18],[w67,w34,w18,w45,w234],[w34,w8,w230,w18,w45],[w34,w8,w238,w18,w45],[w34,w8,w238,w18],[w34,w243,w8,w18,w45],[w34,w267,w8,w18,w45],[w382,w34,w8,w3,w18],[w67,w227,w21,w18,w45],[w19,w8,w227,w21,w18],[w237,w19,w8,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_17 : LevelN true s17_T 4 s17_d_4_17 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 79 [9592090371621458783,17494435414303110239,14937362811771313989,2273304002493073608,12916275316265187522,18320458524035051800,13388977360473763617,18428368481389871871,5832758900012490547,1043477059844764511,14366373914020477087,12690782799792137721,7]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_18 : List (List Nat) := [[w262,w8,w3,w21,w18],[w243,w8,w23,w21,w45],[w267,w8,w23,w21,w18],[w8,w23,w21,w241,w45],[w8,w23,w21,w18,w240],[w67,w230,w21,w18,w45],[w19,w8,w230,w21,w18],[w263,w19,w8,w21,w18],[w19,w8,w66,w21,w234],[w19,w8,w21,w18,w383],[w19,w8,w384,w21,w18],[w262,w8,w23,w21,w18],[w8,w23,w21,w18,w264],[w382,w8,w23,w21],[w8,w336,w58,w21,w18],[w337,w8,w58,w21,w18],[w267,w8,w17,w21,w18],[w8,w17,w21,w18,w240],[w65,w8,w227,w21,w18],[w237,w65,w8,w21,w18],[w269,w8,w3,w21,w18],[w243,w8,w17,w21,w18],[w8,w17,w21,w241,w18],[w8,w17,w21,w229,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_18 : LevelN true s17_T 4 s17_d_4_18 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 41 [18149787641695922681,12883591818740792315,8787964698318521035,16135145032250342927,17849189860925621345,5832952727591231385,294843]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_19 : List (List Nat) := [[w8,w17,w21,w385],[w65,w8,w238,w21,w18],[w239,w65,w8,w21,w18],[w65,w8,w21,w18,w386],[w65,w8,w387,w21,w18],[w65,w8,w21,w261],[w269,w8,w17,w21,w18],[w8,w17,w21,w229,w18],[w8,w17,w21,w229],[w67,w66,w21,w45,w234],[w8,w388,w66,w21,w45],[w389,w8,w66,w21,w45],[w8,w66,w21,w266],[w390,w8,w66,w21],[w35,w8,w21,w385],[w8,w388,w66,w21,w18],[w389,w8,w66,w21,w18],[w8,w66,w21,w261],[w391,w8,w66,w21],[w351,w8,w66,w21,w234],[w67,w8,w66,w21,w234],[w8,w388,w66,w21],[w389,w8,w66,w21],[w227,w3,w252,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_19 : LevelN true s17_T 4 s17_d_4_19 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 59 [12776453692785457931,17849938643210532792,13006203273738440468,9153673855101104359,18114005173414318008,13695213972880296896,14680524015440474827,13525086948519817282,103768827]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_20 : List (List Nat) := [[w392,w227,w3,w18,w45],[w8,w270,w3,w21,w18],[w8,w271,w3,w21,w45],[w8,w3,w21,w327,w18],[w8,w3,w21,w393,w18],[w394,w8,w227,w21,w18],[w243,w8,w219,w21,w18],[w53,w52,w82,w227,w18],[w53,w20,w82,w23,w234],[w53,w20,w82,w227,w18],[w53,w20,w82,w3,w261],[w53,w20,w230,w3,w21],[w53,w20,w23,w227,w21],[w237,w53,w20,w23,w21],[w20,w23,w273,w21,w234],[w53,w20,w230,w23,w21],[w263,w53,w20,w23,w21],[w53,w20,w23,w395,w234],[w53,w20,w3,w21,w241],[w396,w53,w20,w3,w234],[w319,w53,w20,w3,w21],[w53,w8,w381,w3,w18],[w53,w8,w231,w227,w18],[w53,w274,w8,w23,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_20 : LevelN true s17_T 4 s17_d_4_20 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 32 [16102050786952744433,13476176633967540960,852294683382648699,4897716563840287728,13646433869356794943,793252742143]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_21 : List (List Nat) := [[w53,w274,w8,w227,w18],[w53,w67,w82,w18,w234],[w53,w8,w82,w230,w18],[w53,w82,w227,w348,w18],[w53,w349,w82,w227,w18],[w53,w243,w8,w82,w18],[w8,w273,w227,w21,w18],[w53,w67,w227,w21,w18],[w53,w243,w8,w23,w21],[w53,w8,w23,w21,w241],[w8,w230,w273,w21,w18],[w53,w67,w230,w21,w18],[w53,w227,w3,w252,w21],[w397,w8,w23,w33,w234],[w397,w8,w230,w23,w21],[w8,w230,w338,w21,w18],[w276,w8,w227,w21,w18],[w111,w52,w227,w21,w18],[w274,w52,w8,w227,w21],[w286,w8,w227,w21,w18],[w224,w52,w227,w21,w18],[w52,w8,w260,w227,w21],[w20,w8,w230,w398,w21],[w20,w8,w23,w399,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_21 : LevelN true s17_T 4 s17_d_4_21 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 25 [3185153759577607051,18144830247422587967,18121312949725994908,10683686722452431]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_22 : List (List Nat) := [[w20,w8,w3,w261,w400],[w20,w401,w8,w230,w21],[w8,w23,w277,w21,w234],[w8,w227,w277,w21,w18],[w8,w3,w277,w21,w261],[w111,w20,w23,w21,w234],[w111,w20,w227,w21,w18],[w111,w20,w3,w21,w261],[w274,w20,w8,w227,w21],[w20,w8,w82,w230,w21],[w20,w8,w23,w21,w402],[w278,w8,w23,w21,w234],[w278,w8,w227,w21,w18],[w278,w8,w3,w21,w261],[w20,w224,w23,w21,w234],[w20,w224,w227,w21,w18],[w20,w224,w3,w21,w261],[w20,w8,w403,w3,w21],[w20,w8,w260,w227,w21],[w20,w8,w23,w333,w21],[w34,w20,w8,w230,w21],[w20,w230,w3,w68,w21],[w20,w23,w227,w68,w21],[w237,w20,w23,w68,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_22 : LevelN true s17_T 4 s17_d_4_22 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 27 [9652691006102172223,4897769238757421326,1220228753035041119,3815199666402727408,2655]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_23 : List (List Nat) := [[w22,w20,w23,w3,w234],[w20,w8,w3,w368,w21],[w67,w20,w8,w227,w21],[w263,w67,w20,w3,w21],[w67,w20,w23,w227,w21],[w237,w67,w20,w23,w21],[w404,w20,w3,w21,w234],[w8,w230,w3,w252,w21],[w20,w230,w3,w405,w21],[w404,w20,w230,w3,w21],[w20,w8,w230,w63,w21],[w20,w8,w23,w362,w21],[w20,w8,w23,w257,w234],[w20,w351,w8,w230,w21],[w20,w230,w23,w68,w21],[w263,w20,w23,w68,w21],[w22,w20,w23,w234],[w20,w8,w23,w368,w21],[w67,w20,w8,w230,w21],[w67,w406,w23,w21,w234],[w67,w20,w23,w21,w407],[w67,w20,w23,w368,w21],[w67,w20,w230,w23,w21],[w263,w67,w20,w23,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_23 : LevelN true s17_T 4 s17_d_4_23 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 15 [2592598184302080847,18217021959605910431,798667832540]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_24 : List (List Nat) := [[w20,w8,w23,w21,w326],[w20,w408,w23,w21,w234],[w8,w23,w252,w21,w234],[w404,w20,w23,w21,w234],[w8,w230,w23,w252,w21],[w409,w8,w230,w23,w21],[w20,w230,w23,w405,w21],[w404,w20,w230,w23,w21],[w8,w23,w21,w410,w234],[w411,w20,w23,w21,w234],[w404,w20,w227,w3,w21],[w8,w3,w252,w21,w261],[w404,w20,w3,w21,w261],[w412,w8,w3,w21,w261],[w20,w413,w3,w21,w261],[w20,w414,w3,w21,w261],[w111,w8,w230,w21,w18],[w111,w227,w348,w21,w18],[w349,w111,w227,w21,w18],[w111,w227,w21,w18,w201],[w350,w111,w227,w21,w18],[w111,w243,w8,w21,w18],[w276,w111,w227,w21,w18],[w111,w23,w277,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_24 : LevelN true s17_T 4 s17_d_4_24 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 22 [18122295738622586028,18050365692229906821,17851564286210440119,12505468325635]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_25 : List (List Nat) := [[w111,w227,w277,w21,w18],[w111,w3,w277,w21,w261],[w111,w230,w21,w18],[w111,w227,w415,w21,w18],[w416,w111,w227,w21,w18],[w111,w227,w21,w18,w248],[w111,w243,w227,w21,w18],[w111,w243,w21,w18],[w417,w8,w227,w21,w18],[w67,w274,w8,w21,w234],[w274,w8,w230,w21],[w274,w8,w227,w18,w315],[w243,w274,w8,w21],[w274,w8,w418,w227,w21],[w274,w417,w8,w227,w21],[w275,w8,w227,w21,w18],[w281,w8,w82,w227,w18],[w8,w82,w227,w252,w21],[w392,w8,w82,w227,w18],[w419,w8,w227,w18],[w420,w8,w23,w21,w234],[w420,w8,w3,w21,w261],[w421,w8,w23,w21,w18],[w8,w23,w21,w18,w422]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_25 : LevelN true s17_T 4 s17_d_4_25 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 51 [1115685424488381279,18361005205737555402,1115620969841188000,12804224883483411962,1781912116294891447,13527613698390292863,12766785181928067404,11]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_26 : List (List Nat) := [[w423,w8,w23,w21],[w224,w8,w230,w21,w18],[w424,w224,w8,w227,w18],[w243,w224,w8,w21,w18],[w265,w8,w227,w21,w18],[w425,w8,w260,w21,w18],[w243,w8,w260,w21],[w286,w3,w355,w21,w234],[w286,w8,w260,w227,w21],[w8,w403,w3,w355,w21],[w8,w260,w227,w355,w21],[w265,w8,w260,w227,w21],[w426,w8,w403,w3,w21],[w426,w8,w260,w227,w21],[w425,w8,w260,w21],[w67,w8,w333,w21,w18],[w34,w8,w368,w21,w18],[w8,w23,w21,w306,w18],[w8,w230,w21,w306,w18],[w8,w427,w227,w21,w18],[w34,w8,w227,w18,w258],[w428,w8,w227,w21,w18],[w34,w8,w283,w227,w18],[w8,w227,w21,w306,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_26 : LevelN true s17_T 4 s17_d_4_26 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 48 [1142209512337923963,12883597591062715322,1495982026222074811,13487171181139966764,13509598082130690235,9212660024092637979,1816497]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_27 : List (List Nat) := [[w8,w230,w21,w18,w429],[w279,w8,w3,w21,w18],[w54,w8,w230,w68,w21],[w22,w8,w230,w3,w18],[w8,w3,w247,w21,w18],[w8,w3,w68,w21,w241],[w263,w22,w8,w3,w18],[w22,w54,w8,w23,w234],[w430,w8,w23,w21,w18],[w243,w8,w23,w68,w21],[w22,w8,w23,w227,w18],[w8,w23,w431,w21,w18],[w8,w23,w68,w21,w241],[w237,w22,w8,w23,w18],[w8,w3,w431,w21,w18],[w67,w70,w23,w21,w234],[w8,w23,w432,w21,w18],[w67,w243,w8,w23,w21],[w433,w8,w23,w21,w18],[w67,w8,w23,w21,w241],[w67,w8,w432,w21,w18],[w433,w8,w3,w21,w18],[w243,w8,w23,w21,w33],[w8,w23,w21,w33,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_27 : LevelN true s17_T 4 s17_d_4_27 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 30 [18094191696722768305,8915937536103964603,11957206672973357051,18094332436729805691,31675]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_28 : List (List Nat) := [[w8,w70,w230,w23,w21],[w280,w8,w230,w3,w18],[w8,w285,w230,w3,w21],[w263,w8,w70,w23,w21],[w281,w8,w23,w227,w18],[w8,w23,w227,w252,w21],[w8,w285,w23,w227,w21],[w243,w8,w285,w23,w21],[w243,w434,w8,w23,w21],[w243,w8,w23,w21,w435],[w279,w8,w23,w21,w18],[w22,w8,w230,w23,w18],[w8,w23,w247,w21,w18],[w263,w22,w8,w23,w18],[w8,w23,w63,w21,w407],[w8,w23,w63,w368,w21],[w67,w8,w230,w63,w21],[w67,w8,w247,w21,w18],[w8,w230,w247,w21,w18],[w67,w243,w8,w230,w21],[w243,w8,w23,w405,w21],[w8,w230,w23,w436,w18],[w280,w8,w230,w23,w18],[w404,w243,w8,w23,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_28 : LevelN true s17_T 4 s17_d_4_28 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 40 [13240529144560012217,5727389040729963007,14613564770236627892,13813023560932517882,13482505680763878331,125959317417082751]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_29 : List (List Nat) := [[w243,w8,w23,w21,w293],[w8,w285,w230,w23,w21],[w176,w8,w227,w18,w48],[w8,w437,w227,w21,w18],[w54,w8,w227,w18,w258],[w438,w8,w227,w21,w18],[w176,w8,w439,w18,w48],[w8,w440,w439,w21,w18],[w54,w8,w439,w18,w441],[w442,w8,w439,w21,w18],[w243,w8,w3,w18,w258],[w443,w8,w3,w21,w18],[w243,w369,w8,w21,w18],[w281,w8,w230,w3,w18],[w281,w8,w444,w227,w18],[w374,w8,w3,w252,w21],[w445,w8,w227,w252,w21],[w243,w446,w8,w21,w18],[w447,w8,w227,w3,w21],[w243,w448,w8,w21,w18],[w243,w449,w8,w21,w18],[w243,w8,w3,w18,w284],[w0,w41,w17,w227,w21],[w237,w0,w41,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_29 : LevelN true s17_T 4 s17_d_4_29 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [16145688043949333371,1126176690443098032,67903877562]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_30 : List (List Nat) := [[w450,w0,w17,w21,w234],[w0,w41,w238,w17,w21],[w239,w0,w41,w17,w21],[w0,w41,w3,w21,w240],[w0,w41,w219,w227,w21],[w111,w0,w41,w227,w21],[w0,w224,w41,w227,w21],[w0,w16,w17,w227,w21],[w237,w0,w16,w17,w21],[w0,w16,w238,w17,w21],[w239,w0,w16,w17,w21],[w0,w16,w3,w21,w240],[w72,w0,w227,w21,w45],[w267,w0,w8,w178,w21],[w0,w8,w238,w242,w21],[w0,w17,w451,w21,w234],[w0,w3,w451,w452,w21],[w111,w244,w0,w227,w21],[w46,w111,w214,w227,w21],[w46,w342,w111,w227,w21],[w453,w8,w41,w227,w21],[w237,w71,w8,w41,w21],[w6,w16,w41,w227,w21],[w16,w41,w17,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_30 : LevelN true s17_T 4 s17_d_4_30 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [14884137218014916368,6632407688055617785,2338122225]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_31 : List (List Nat) := [[w72,w8,w41,w227,w21],[w72,w41,w227,w21],[w41,w178,w227,w21,w45],[w53,w41,w178,w227,w21],[w75,w8,w41,w227,w21],[w64,w41,w178,w21,w234],[w6,w41,w56,w21,w234],[w177,w6,w41,w21,w234],[w46,w454,w41,w21,w234],[w6,w41,w260,w21,w234],[w274,w6,w41,w21,w234],[w46,w455,w8,w21,w234],[w46,w84,w41,w3,w234],[w46,w41,w17,w227,w21],[w237,w46,w41,w17,w21],[w46,w17,w355,w21,w234],[w46,w450,w17,w21,w234],[w46,w41,w238,w17,w21],[w239,w46,w41,w17,w21],[w46,w41,w3,w21,w240],[w53,w378,w41,w3,w234],[w46,w41,w219,w227,w21],[w46,w456,w8,w21,w234],[w286,w41,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_31 : LevelN true s17_T 4 s17_d_4_31 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 15 [11002420316847508284,2866474310420656]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_32 : List (List Nat) := [[w8,w41,w260,w227,w21],[w46,w111,w41,w227,w21],[w46,w244,w8,w227,w21],[w274,w8,w41,w227,w21],[w46,w224,w41,w227,w21],[w46,w236,w8,w227,w21],[w55,w16,w8,w227,w21],[w46,w457,w8,w21,w234],[w46,w16,w8,w458,w21],[w75,w71,w8,w21,w234],[w75,w16,w8,w227,w21],[w46,w84,w16,w3,w234],[w6,w55,w16,w227,w21],[w6,w16,w260,w21,w234],[w274,w6,w16,w21,w234],[w46,w16,w17,w227,w21],[w237,w46,w16,w17,w21],[w16,w17,w242,w21,w234],[w46,w16,w238,w17,w21],[w239,w46,w16,w17,w21],[w46,w16,w3,w21,w240],[w46,w16,w219,w227,w21],[w16,w8,w260,w227,w21],[w46,w265,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_32 : LevelN true s17_T 4 s17_d_4_32 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [17294155827180739119,17383848370871418674,59585305832]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_33 : List (List Nat) := [[w46,w111,w16,w227,w21],[w274,w16,w8,w227,w21],[w46,w417,w8,w227,w21],[w46,w224,w16,w227,w21],[w46,w72,w227,w21,w45],[w46,w53,w72,w227,w21],[w46,w267,w8,w178,w21],[w46,w267,w6,w8,w21],[w287,w6,w8,w227,w21],[w287,w6,w227,w21],[w46,w357,w8,w227,w21],[w75,w453,w8,w227,w21],[w46,w84,w8,w17,w234],[w46,w84,w8,w3,w266],[w46,w53,w267,w8,w3],[w46,w267,w8,w17,w21],[w46,w8,w17,w21,w240],[w46,w8,w242,w227,w21],[w46,w8,w238,w242,w21],[w46,w17,w451,w21,w234],[w287,w227,w3,w21,w45],[w46,w8,w459,w227,w21],[w53,w287,w227,w3,w21],[w46,w286,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_33 : LevelN true s17_T 4 s17_d_4_33 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 16 [6889553126918963696,3394323996920751869,10]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_34 : List (List Nat) := [[w46,w3,w452,w355,w21],[w46,w3,w451,w452,w21],[w46,w111,w227,w348,w21],[w46,w349,w111,w227,w21],[w46,w111,w8,w227,w315],[w46,w111,w244,w227,w21],[w46,w265,w111,w227,w21],[w46,w111,w227,w415,w21],[w46,w416,w111,w227,w21],[w46,w111,w227,w315],[w46,w275,w8,w227,w21],[w287,w8,w82,w227,w21],[w460,w287,w8,w227,w21],[w461,w249,w0,w8,w227],[w249,w0,w8,w227,w462],[w249,w0,w216,w8,w227],[w249,w0,w8,w227,w435],[w0,w250,w8,w227,w21],[w281,w249,w0,w8,w227],[w249,w463,w8,w227,w21],[w249,w464,w8,w227,w21],[w249,w0,w8,w227,w465],[w6,w193,w227,w348,w21],[w84,w0,w6,w227,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_34 : LevelN true s17_T 4 s17_d_4_34 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 27 [6632383648212426507,15928688610686386319,4178882060680552351,10511183758528737679,6]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_35 : List (List Nat) := [[w0,w6,w109,w238,w45],[w267,w0,w6,w109,w45],[w356,w0,w227,w21,w45],[w53,w356,w0,w227,w21],[w78,w6,w227,w348,w21],[w349,w78,w6,w227,w21],[w0,w8,w238,w191,w21],[w0,w8,w466,w191,w21],[w31,w463,w6,w227,w21],[w467,w0,w8,w227,w21],[w298,w6,w8,w227,w21],[w6,w8,w227,w21,w292],[w468,w0,w238,w21,w45],[w469,w0,w17,w21,w45],[w0,w238,w17,w359,w45],[w0,w17,w470,w21,w45],[w8,w17,w25,w234],[w20,w8,w3,w21,w471],[w8,w230,w23,w21,w25],[w263,w8,w23,w21,w25],[w0,w8,w227,w472,w21],[w0,w8,w227,w235,w293],[w0,w8,w227,w473,w21],[w0,w8,w227,w235,w474]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_35 : LevelN true s17_T 4 s17_d_4_35 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [3009237915797983711,18139167317905327104,699]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_36 : List (List Nat) := [[w0,w8,w227,w475,w21],[w0,w8,w227,w235,w258],[w0,w8,w227,w476,w21],[w0,w8,w227,w235,w477],[w53,w0,w227,w191,w45],[w267,w0,w8,w191,w21],[w53,w13,w0,w238,w45],[w53,w13,w267,w0,w45],[w13,w0,w227,w477,w45],[w0,w227,w191,w21,w201],[w207,w0,w227,w191,w21],[w0,w238,w191,w21,w45],[w267,w0,w191,w21,w45],[w267,w0,w191,w21],[w0,w466,w191,w21,w45],[w13,w200,w227,w21,w201],[w0,w227,w478,w21,w45],[w13,w0,w238,w21,w201],[w13,w0,w479,w21,w45],[w450,w0,w227,w21,w45],[w13,w0,w480,w21,w45],[w13,w207,w0,w238,w21],[w0,w17,w313,w21,w45],[w0,w238,w313,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_36 : LevelN true s17_T 4 s17_d_4_36 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 14 [5736698554171739922,22782778202443991]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_37 : List (List Nat) := [[w295,w0,w17,w21,w45],[w0,w308,w227,w21,w45],[w13,w0,w227,w293,w45],[w481,w0,w227,w21,w45],[w0,w238,w259,w21,w45],[w482,w0,w227,w21,w45],[w111,w0,w216,w227,w21],[w53,w0,w227,w483,w21],[w53,w0,w308,w227,w21],[w53,w481,w0,w227,w21],[w53,w13,w0,w227,w474],[w0,w8,w259,w21,w293],[w0,w8,w259,w21,w258],[w8,w193,w238,w17,w21],[w194,w84,w8,w17,w234],[w194,w84,w8,w3,w266],[w194,w8,w238,w17,w21],[w84,w0,w8,w238,w3],[w84,w0,w8,w17,w227],[w237,w84,w0,w8,w17],[w84,w0,w8,w238,w17],[w239,w84,w0,w8,w17],[w267,w84,w0,w8,w3],[w84,w0,w8,w3,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_37 : LevelN true s17_T 4 s17_d_4_37 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 11 [18426565334427179087,7223593679671]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_38 : List (List Nat) := [[w380,w84,w0,w8,w3],[w84,w0,w8,w466,w3],[w237,w85,w84,w0,w8],[w84,w0,w484,w8,w227],[w485,w84,w0,w8,w234],[w267,w0,w109,w8,w17],[w0,w109,w8,w17,w240],[w0,w227,w3,w486,w45],[w84,w0,w238,w17,w21],[w87,w8,w227,w3,w21],[w237,w87,w8,w3,w21],[w487,w0,w8,w3,w21],[w253,w0,w8,w17,w21],[w0,w8,w17,w21,w488],[w88,w0,w8,w238,w21],[w239,w88,w0,w8,w21],[w487,w0,w8,w17,w21],[w0,w8,w17,w21,w489],[w0,w8,w89,w227,w21],[w237,w0,w8,w89,w21],[w35,w0,w8,w479,w21],[w35,w0,w8,w21,w488],[w490,w35,w0,w8,w21],[w0,w8,w89,w21,w491]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_38 : LevelN true s17_T 4 s17_d_4_38 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 1 [188]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_39 : List (List Nat) := [[w0,w8,w89,w492,w21],[w35,w0,w8,w493,w21],[w0,w8,w493,w89,w21],[w494,w0,w8,w89,w21],[w35,w0,w8,w21,w495],[w267,w0,w8,w202,w21],[w0,w8,w202,w21,w240],[w267,w0,w8,w205,w21],[w0,w8,w205,w21,w240],[w0,w8,w17,w496,w21],[w497,w0,w8,w17,w21],[w0,w8,w238,w89,w21],[w239,w0,w8,w89,w21],[w0,w8,w17,w498,w21],[w499,w0,w8,w17,w21],[w267,w0,w8,w219,w21],[w53,w267,w0,w8,w82],[w0,w8,w238,w231,w21],[w53,w267,w0,w8,w17],[w53,w0,w8,w17,w240],[w78,w8,w238,w17,w21],[w83,w8,w238,w17,w21],[w111,w267,w0,w8,w21],[w111,w0,w238,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_39 : LevelN true s17_T 4 s17_d_4_39 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 3 [147988365]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_40 : List (List Nat) := [[w111,w207,w0,w227,w21],[w111,w0,w227,w45,w315],[w111,w267,w0,w21,w45],[w111,w267,w0,w21],[w500,w0,w8,w238,w21],[w267,w500,w0,w8,w21],[w275,w0,w227,w21,w45],[w0,w392,w82,w227,w45],[w419,w0,w8,w227,w45],[w0,w224,w8,w238,w21],[w267,w0,w8,w231,w21],[w268,w0,w8,w231,w21],[w267,w0,w17,w24,w21],[w0,w17,w24,w21,w240],[w501,w0,w8,w17,w21],[w90,w0,w8,w238,w21],[w91,w8,w238,w17,w21],[w92,w8,w238,w17,w21],[w380,w267,w0,w8,w21],[w502,w8,w238,w3,w21],[w239,w90,w0,w8,w21],[w90,w0,w8,w21,w503],[w90,w0,w8,w504,w21],[w0,w8,w17,w21,w505]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_40 : LevelN true s17_T 4 s17_d_4_40 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 25 [1788664198223176251,11282350905304004667,238083445082562]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_41 : List (List Nat) := [[w267,w0,w8,w17,w21],[w239,w91,w8,w17,w21],[w239,w92,w8,w17,w21],[w506,w0,w8,w227,w21],[w502,w8,w17,w227,w21],[w507,w8,w17,w227,w21],[w267,w502,w8,w17,w21],[w267,w507,w8,w17,w21],[w267,w0,w17,w508,w21],[w0,w238,w17,w436,w45],[w502,w8,w238,w17,w21],[w507,w8,w238,w17,w21],[w0,w8,w238,w21,w509],[w380,w501,w0,w8,w21],[w35,w8,w25,w266,w234],[w35,w8,w25,w266],[w8,w227,w3,w292,w45],[w510,w0,w8,w3,w21],[w267,w0,w8,w511,w21],[w267,w8,w3,w292,w45],[w53,w275,w0,w227,w21],[w369,w78,w8,w227,w21],[w281,w78,w8,w227,w3],[w78,w446,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_41 : LevelN true s17_T 4 s17_d_4_41 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 21 [15693287336361707807,10821943800034005488,2673028566587679]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_42 : List (List Nat) := [[w31,w8,w227,w3,w292],[w512,w8,w227,w220,w21],[w221,w513,w8,w227,w21],[w111,w514,w0,w227,w21],[w341,w111,w227,w220,w21],[w111,w215,w227,w220,w21],[w111,w214,w227,w220,w21],[w342,w111,w227,w220,w21],[w515,w111,w0,w220,w21],[w111,w513,w227,w220,w21],[w111,w514,w227,w220,w21],[w111,w227,w220,w211,w21],[w515,w111,w8,w220,w21],[w111,w227,w118,w220,w21],[w515,w111,w220,w21],[w111,w0,w516,w227,w21],[w221,w111,w214,w227,w21],[w342,w221,w111,w227,w21],[w221,w111,w516,w227,w21],[w221,w111,w512,w227,w21],[w221,w111,w112,w227,w21],[w111,w213,w0,w227,w21],[w295,w111,w0,w24,w21],[w294,w0,w82,w24,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_42 : LevelN true s17_T 4 s17_d_4_42 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 19 [1090481329136212255,17375451392832908736,8852]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_43 : List (List Nat) := [[w0,w82,w517,w24,w21],[w295,w518,w82,w24,w21],[w295,w519,w82,w24,w21],[w0,w3,w313,w211,w21],[w0,w3,w24,w520,w21],[w521,w0,w3,w24,w21],[w213,w0,w3,w313,w21],[w111,w0,w522,w227,w21],[w111,w523,w0,w227,w21],[w281,w111,w0,w227,w21],[w111,w0,w463,w227,w21],[w111,w463,w227,w21],[w111,w464,w227,w21],[w111,w0,w227,w21,w465],[w111,w524,w0,w227,w21],[w111,w0,w82,w246,w21],[w111,w0,w214,w227,w21],[w111,w0,w246,w21],[w111,w525,w0,w227,w21],[w111,w0,w526,w227,w21],[w111,w526,w227,w21],[w111,w527,w227,w21],[w111,w528,w0,w227,w21],[w111,w0,w227,w21,w435]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_43 : LevelN true s17_T 4 s17_d_4_43 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 36 [11889100453285040607,729009534990664412,7275800243513277243,18406093972134792540,4268016195666394089,39711924040354639]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_44 : List (List Nat) := [[w111,w0,w227,w476,w21],[w111,w529,w0,w227,w21],[w530,w0,w8,w227,w21],[w296,w8,w227,w21],[w298,w8,w82,w227,w21],[w8,w227,w297,w21],[w8,w82,w227,w21,w292],[w8,w82,w227,w292],[w0,w8,w531,w227,w21],[w0,w224,w532,w227,w21],[w0,w8,w533,w227,w21],[w0,w224,w534,w227,w21],[w0,w224,w283,w227,w21],[w535,w0,w227,w21,w435],[w298,w8,w536,w227,w21],[w8,w537,w227,w21,w292],[w8,w538,w227,w21,w251],[w539,w8,w538,w227,w21],[w299,w0,w227,w21,w465]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_44 : LevelN true s17_T 4 s17_d_4_44 := levelStep_fast (nl := 136) (nx := s17_x_3) (decHints s17_P 32 [12883587699442694930,10518473293467202811,14816767099066366764,13308877831125372181,606296996795]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := (((((s17_d_4_0 ++ s17_d_4_1) ++ (s17_d_4_2 ++ (s17_d_4_3 ++ s17_d_4_4))) ++ ((s17_d_4_5 ++ (s17_d_4_6 ++ s17_d_4_7)) ++ (s17_d_4_8 ++ (s17_d_4_9 ++ s17_d_4_10)))) ++ (((s17_d_4_11 ++ s17_d_4_12) ++ (s17_d_4_13 ++ (s17_d_4_14 ++ s17_d_4_15))) ++ ((s17_d_4_16 ++ (s17_d_4_17 ++ s17_d_4_18)) ++ (s17_d_4_19 ++ (s17_d_4_20 ++ s17_d_4_21))))) ++ ((((s17_d_4_22 ++ s17_d_4_23) ++ (s17_d_4_24 ++ (s17_d_4_25 ++ s17_d_4_26))) ++ ((s17_d_4_27 ++ (s17_d_4_28 ++ s17_d_4_29)) ++ (s17_d_4_30 ++ (s17_d_4_31 ++ s17_d_4_32)))) ++ (((s17_d_4_33 ++ (s17_d_4_34 ++ s17_d_4_35)) ++ (s17_d_4_36 ++ (s17_d_4_37 ++ s17_d_4_38))) ++ ((s17_d_4_39 ++ (s17_d_4_40 ++ s17_d_4_41)) ++ (s17_d_4_42 ++ (s17_d_4_43 ++ s17_d_4_44))))))
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_4_0 s17_l_4_1) (LevelN_append s17_l_4_2 (LevelN_append s17_l_4_3 s17_l_4_4))) (LevelN_append (LevelN_append s17_l_4_5 (LevelN_append s17_l_4_6 s17_l_4_7)) (LevelN_append s17_l_4_8 (LevelN_append s17_l_4_9 s17_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s17_l_4_11 s17_l_4_12) (LevelN_append s17_l_4_13 (LevelN_append s17_l_4_14 s17_l_4_15))) (LevelN_append (LevelN_append s17_l_4_16 (LevelN_append s17_l_4_17 s17_l_4_18)) (LevelN_append s17_l_4_19 (LevelN_append s17_l_4_20 s17_l_4_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_4_22 s17_l_4_23) (LevelN_append s17_l_4_24 (LevelN_append s17_l_4_25 s17_l_4_26))) (LevelN_append (LevelN_append s17_l_4_27 (LevelN_append s17_l_4_28 s17_l_4_29)) (LevelN_append s17_l_4_30 (LevelN_append s17_l_4_31 s17_l_4_32)))) (LevelN_append (LevelN_append (LevelN_append s17_l_4_33 (LevelN_append s17_l_4_34 s17_l_4_35)) (LevelN_append s17_l_4_36 (LevelN_append s17_l_4_37 s17_l_4_38))) (LevelN_append (LevelN_append s17_l_4_39 (LevelN_append s17_l_4_40 s17_l_4_41)) (LevelN_append s17_l_4_42 (LevelN_append s17_l_4_43 s17_l_4_44))))))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1075 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w26,w540,w8,w3,w21,w234],[w13,w4,w3,w21,w27,w234],[w109,w4,w3,w27,w234],[w26,w8,w3,w27,w234],[w28,w8,w3,w21,w234],[w8,w4,w94,w21,w234],[w8,w4,w227,w3,w21,w27],[w237,w8,w4,w3,w21,w27],[w8,w4,w3,w21,w541],[w34,w8,w3,w27,w18,w234],[w8,w94,w21,w18,w234],[w8,w227,w3,w21,w27,w18],[w237,w8,w3,w21,w27,w18],[w8,w3,w21,w541,w18],[w249,w0,w8,w3,w27,w234],[w0,w6,w8,w227,w21,w27],[w0,w8,w3,w228,w21,w234],[w13,w0,w8,w227,w21,w27],[w0,w109,w8,w94,w21,w234],[w0,w109,w8,w3,w21,w541],[w111,w0,w3,w21,w27,w234],[w0,w8,w82,w227,w21,w27],[w34,w0,w8,w227,w21,w27],[w34,w0,w8,w94,w27,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 175 [2295863309046336342,3333988329552818683,17430201527630576443,7715506323831861139,14101022067080937652,13977272304719232461,17811484995131130809,2180620779293236242,16943377086642241769,5167797057910176523,554558186773052283,12988585492965749147,2549575824575163200,17879336970795465279,10064185497288910280,5197218878670713591,3806679996219569259,10066654901187591938,7746781462607463051,663749539887979]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w34,w0,w8,w227,w27],[w34,w0,w8,w3,w541,w27],[w542,w34,w0,w8,w3,w27],[w67,w0,w3,w21,w27,w234],[w95,w0,w8,w94,w21,w234],[w0,w8,w94,w227,w21,w27],[w237,w0,w8,w94,w21,w27],[w67,w0,w94,w21,w27,w234],[w0,w8,w303,w94,w21,w27],[w543,w0,w8,w94,w21,w27],[w95,w0,w8,w227,w21,w27],[w237,w95,w0,w8,w21,w27],[w95,w0,w8,w3,w21,w541],[w95,w0,w8,w21,w27,w544],[w95,w0,w8,w545,w21,w27],[w95,w0,w8,w21,w541],[w301,w0,w8,w3,w21,w27],[w304,w0,w8,w3,w21,w27],[w30,w546,w8,w3,w21,w234],[w30,w8,w3,w21,w29,w234],[w8,w3,w21,w29,w234],[w30,w547,w8,w3,w21,w234],[w30,w8,w82,w3,w21,w234],[w61,w30,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 129 [4272943723949264523,16977185188401524619,17454629622490553261,4650817302901840888,2849644919448193197,9083615179634057935,3181146414441659213,8047278517761551483,626716740419313914,11212626663742343341,13310090229324950827,15811974776605947320,4592425558383815498,5704226303234288881,848630445136437071,14087354]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w30,w8,w227,w3,w21],[w237,w30,w8,w3,w21],[w26,w32,w3,w12,w21,w234],[w32,w4,w3,w359,w21,w234],[w32,w4,w3,w235,w21,w234],[w26,w13,w32,w3,w21,w234],[w13,w32,w4,w82,w21,w234],[w13,w32,w4,w227,w21],[w31,w32,w4,w227,w3,w21],[w237,w31,w32,w4,w3,w21],[w26,w548,w8,w3,w21,w234],[w26,w32,w8,w227,w3,w21],[w237,w26,w32,w8,w3,w21],[w112,w32,w8,w3,w21,w234],[w32,w8,w4,w82,w227,w21],[w249,w32,w8,w3,w18,w234],[w171,w32,w8,w3,w21,w234],[w32,w6,w8,w227,w21,w18],[w32,w8,w3,w63,w21,w234],[w13,w32,w8,w227,w21,w18],[w20,w32,w8,w227,w3,w21],[w237,w20,w32,w8,w3,w21],[w111,w32,w3,w21,w18,w234],[w32,w8,w82,w227,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 75 [1953219990563975263,797977433955614063,8022282507962866190,12952608373892678654,13459217972201721336,13380370056344632776,17338739791212014008,13650153119192947474,5546519251353802227,14253713553172804063,39153560773939482]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w34,w32,w8,w227,w21,w18],[w249,w32,w0,w8,w227,w21],[w32,w0,w8,w227,w235,w21],[w13,w32,w0,w17,w21,w234],[w13,w32,w0,w227,w21,w45],[w98,w0,w8,w227,w3,w21],[w237,w98,w0,w8,w3,w21],[w32,w0,w8,w17,w227,w21],[w237,w32,w0,w8,w17,w21],[w32,w0,w8,w238,w17,w21],[w239,w32,w0,w8,w17,w21],[w267,w32,w0,w8,w3,w21],[w0,w99,w8,w227,w3,w21],[w237,w0,w99,w8,w3,w21],[w32,w0,w320,w8,w227,w21],[w111,w0,w3,w100,w21,w234],[w0,w8,w82,w227,w100,w21],[w0,w8,w227,w3,w100,w21],[w237,w0,w8,w3,w100,w21],[w111,w32,w3,w220,w21,w234],[w32,w8,w82,w227,w220,w21],[w32,w0,w82,w227,w24,w21],[w32,w0,w227,w3,w24,w21],[w237,w32,w0,w3,w24,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 47 [17795075739281928012,2537534168183749435,2932170948735251103,5913677903773741336,2452559806591]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w111,w32,w0,w82,w227,w21],[w111,w32,w0,w227,w21],[w44,w4,w3,w21,w45,w234],[w26,w44,w8,w3,w21,w234],[w44,w8,w4,w82,w21,w234],[w31,w8,w4,w3,w33,w234],[w549,w4,w3,w21,w234],[w26,w8,w3,w33,w234],[w8,w4,w227,w3,w21,w33],[w237,w8,w4,w3,w21,w33],[w8,w4,w3,w21,w326],[w8,w131,w4,w3,w21,w234],[w15,w109,w4,w3,w45,w234],[w132,w8,w4,w3,w21,w234],[w134,w8,w4,w3,w21,w234],[w26,w31,w15,w8,w3,w234],[w26,w550,w8,w3,w21,w234],[w26,w15,w8,w227,w3,w21],[w237,w26,w15,w8,w3,w21],[w26,w16,w8,w3,w21,w234],[w72,w4,w3,w21,w234],[w13,w8,w4,w178,w21,w234],[w26,w8,w178,w3,w21,w234],[w8,w4,w178,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 111 [1420252909529112337,1313745033528324411,14318585617868634943,13021115209864660637,7850869703168433732,17415902234255049279,13380684609876591645,1726199933981791305,2591486483405693311,11352304723895301205,9004263321275482591,17920870424291947679,17787406562224784413,73]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w46,w6,w8,w4,w227,w21],[w8,w4,w3,w56,w21,w234],[w46,w8,w309,w12,w21,w234],[w75,w8,w4,w3,w21,w234],[w46,w13,w8,w4,w227,w21],[w46,w26,w31,w8,w3,w234],[w46,w34,w8,w309,w21,w234],[w46,w8,w309,w227,w21],[w26,w8,w3,w21,w551,w234],[w46,w26,w8,w227,w3,w21],[w237,w46,w26,w8,w3,w21],[w46,w4,w3,w24,w21,w234],[w46,w111,w4,w3,w21,w234],[w46,w112,w8,w3,w21,w234],[w46,w8,w4,w82,w227,w21],[w46,w8,w115,w3,w21,w234],[w46,w34,w8,w4,w227,w21],[w104,w0,w6,w8,w227,w21],[w104,w0,w8,w82,w21,w234],[w104,w0,w8,w227,w21],[w307,w0,w8,w3,w21,w234],[w0,w552,w8,w4,w227,w21],[w0,w236,w8,w3,w21,w234],[w26,w249,w0,w8,w3,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 69 [7214191248264608571,14389512991961137631,17662572388056024007,17535317111481572169,9520030555929805853,12950302430890218111,14462105899177048248,4031318941617405901,2608462758390]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w249,w0,w8,w4,w227,w21],[w0,w6,w109,w4,w227,w21],[w0,w4,w3,w191,w21,w234],[w26,w31,w0,w6,w3,w234],[w31,w0,w6,w4,w227,w21],[w26,w0,w6,w8,w227,w21],[w0,w6,w8,w4,w333,w21],[w0,w6,w4,w227,w348,w21],[w349,w0,w6,w4,w227,w21],[w0,w4,w3,w77,w21,w234],[w0,w8,w309,w359,w21,w234],[w0,w8,w3,w553,w21,w234],[w26,w0,w8,w3,w554,w21],[w0,w8,w105,w82,w21,w234],[w0,w8,w105,w227,w21],[w244,w0,w8,w3,w21,w234],[w26,w0,w8,w3,w235,w234],[w0,w8,w4,w227,w235,w21],[w26,w0,w8,w3,w375,w21],[w0,w8,w4,w82,w375,w21],[w26,w13,w0,w3,w45,w234],[w13,w0,w4,w17,w21,w234],[w13,w0,w4,w227,w21,w45],[w13,w0,w4,w3,w21,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 76 [4567708160722159601,17568049028246004733,3397402710147330178,11580456014923421880,12410860009162502320,2255518437314346156,17375449691356260094,18248569139187282401,15017244978487061351,48539]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w53,w13,w0,w4,w227,w21],[w26,w13,w0,w8,w227,w21],[w13,w312,w8,w4,w227,w21],[w194,w109,w4,w3,w45,w234],[w106,w0,w8,w227,w3,w21],[w237,w106,w0,w8,w3,w21],[w237,w108,w0,w8,w4,w21],[w84,w0,w109,w4,w3,w234],[w0,w109,w309,w3,w45,w234],[w0,w109,w4,w227,w3,w45],[w0,w109,w8,w309,w227,w21],[w0,w8,w309,w227,w21,w45],[w26,w0,w8,w227,w3,w45],[w237,w26,w0,w8,w3,w45],[w0,w8,w4,w17,w227,w21],[w237,w0,w8,w4,w17,w21],[w555,w0,w8,w17,w21,w234],[w0,w8,w4,w238,w17,w21],[w239,w0,w8,w4,w17,w21],[w35,w316,w8,w4,w21,w234],[w35,w0,w8,w556,w21,w234],[w267,w0,w8,w4,w3,w21],[w380,w0,w8,w4,w3,w21],[w0,w8,w110,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 55 [11486976241231770143,1005364097264908992,6879795055987493846,6846420798477645299,6874739025758855203,13672266228235446964,2397597016266767314,7]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w237,w0,w8,w110,w3,w21],[w0,w8,w4,w219,w227,w21],[w53,w0,w8,w309,w227,w21],[w0,w320,w8,w4,w227,w21],[w0,w8,w3,w310,w21,w234],[w31,w0,w8,w309,w227,w21],[w26,w31,w316,w8,w3,w234],[w26,w31,w0,w8,w227,w3],[w237,w26,w31,w0,w8,w3],[w26,w0,w8,w227,w557,w21],[w26,w0,w8,w3,w558,w21],[w26,w0,w3,w182,w21,w234],[w26,w111,w0,w3,w21,w234],[w26,w0,w8,w559,w227,w21],[w26,w0,w3,w24,w21,w234],[w26,w0,w8,w82,w227,w21],[w26,w0,w8,w3,w333,w21],[w26,w34,w0,w8,w227,w21],[w26,w312,w8,w227,w3,w21],[w26,w0,w8,w227,w3,w315],[w26,w311,w0,w8,w227,w3],[w221,w4,w3,w24,w21,w234],[w221,w111,w4,w3,w21,w234],[w221,w112,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 58 [10157026744029290993,1953199733927029547,838214961237964847,12922506112767754195,7899862771923226384,2500192643185316081,41362751096323867]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w221,w8,w4,w82,w227,w21],[w112,w0,w3,w24,w21,w234],[w0,w4,w82,w227,w24,w21],[w0,w4,w227,w3,w24,w21],[w237,w0,w4,w3,w24,w21],[w0,w8,w314,w3,w21,w234],[w111,w0,w8,w4,w227,w21],[w111,w112,w0,w3,w21,w234],[w111,w0,w4,w82,w227,w21],[w111,w0,w314,w3,w21,w234],[w111,w0,w4,w227,w3,w21],[w111,w0,w4,w227,w21,w234],[w111,w0,w4,w227,w21],[w237,w111,w0,w4,w3,w21],[w111,w560,w0,w4,w21,w234],[w112,w0,w8,w82,w227,w21],[w112,w0,w8,w227,w3,w21],[w112,w0,w8,w227,w21,w234],[w112,w0,w8,w227,w21],[w237,w112,w0,w8,w3,w21],[w112,w560,w0,w8,w21,w234],[w0,w8,w4,w82,w227,w315],[w311,w0,w8,w4,w82,w227],[w316,w64,w4,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 115 [18000848335299089215,1165808464054841756,17535956175642124085,4541019529741983731,2242795762047644447,11473829737975722483,7052598379930129657,6883735713197742584,17955690159700844309,12330237589815508892,1293648930645603103,7880197593349259612,16117530128257244380,15901349835028487009,2192973297]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w36,w316,w4,w3,w21,w234],[w0,w224,w8,w4,w227,w21],[w316,w8,w115,w3,w21,w234],[w0,w8,w115,w227,w21,w234],[w0,w8,w115,w227,w21],[w34,w312,w8,w4,w227,w21],[w8,w4,w227,w3,w21,w293],[w311,w312,w8,w4,w3,w21],[w0,w392,w4,w227,w3,w21],[w524,w0,w4,w227,w3,w21],[w0,w8,w561,w227,w3,w21],[w0,w8,w562,w227,w3,w21],[w8,w3,w18,w400,w234],[w34,w8,w318,w21,w18,w234],[w8,w318,w227,w21,w18],[w0,w8,w318,w359,w21,w234],[w0,w109,w8,w318,w227,w21],[w0,w8,w318,w227,w21,w45],[w53,w0,w8,w318,w227,w21],[w31,w0,w8,w318,w227,w21],[w1,w8,w3,w21,w37,w234],[w8,w3,w37,w38,w234],[w5,w8,w82,w3,w37,w234],[w5,w8,w227,w3,w21,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 91 [12950858357579988875,1220774386294044355,7052542394449228415,14375239167756334013,7389152575711441549,10055146054993625572,18161781016562223025,13846521010001572251,10519229580427442623,12186606423685179380,164859629533535]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w237,w5,w8,w3,w21,w37],[w51,w8,w3,w21,w37,w234],[w8,w3,w37,w39,w234],[w116,w8,w227,w3,w21,w37],[w237,w116,w8,w3,w21,w37],[w52,w8,w3,w21,w37,w234],[w8,w82,w3,w37,w18,w234],[w8,w23,w3,w21,w37,w234],[w8,w23,w21,w37,w234],[w8,w227,w3,w21,w37,w18],[w237,w8,w3,w21,w37,w18],[w8,w3,w21,w37,w261],[w249,w0,w8,w3,w37,w234],[w278,w0,w8,w3,w21,w234],[w0,w6,w8,w82,w37,w234],[w0,w6,w8,w227,w21,w37],[w0,w8,w3,w359,w37,w234],[w0,w8,w3,w563,w21,w234],[w0,w8,w3,w235,w37,w234],[w0,w8,w3,w277,w21,w234],[w13,w0,w3,w37,w45,w234],[w13,w0,w8,w82,w37,w234],[w13,w0,w8,w227,w21,w37],[w0,w8,w17,w3,w37,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 114 [13142987281332960207,6077198206242494648,17802165410884979467,11957988455666993510,14767307629160778655,17328710044107424847,5815443670740998948,11077084111900708341,12012278176126734747,7663497377075425340,7770957445235693135,15560090403530406444,1067271721150203568]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w0,w8,w17,w37,w234],[w0,w8,w227,w3,w37,w45],[w237,w0,w8,w3,w37,w45],[w0,w320,w8,w3,w37,w234],[w31,w0,w8,w227,w3,w37],[w237,w31,w0,w8,w3,w37],[w0,w3,w24,w21,w37,w234],[w111,w0,w3,w21,w37,w234],[w0,w8,w82,w227,w21,w37],[w8,w82,w3,w220,w37,w234],[w0,w82,w3,w24,w37,w234],[w0,w3,w24,w37,w234],[w111,w0,w82,w3,w37,w234],[w0,w8,w82,w227,w3,w37],[w0,w8,w82,w227,w37],[w237,w0,w8,w82,w3,w37],[w61,w0,w8,w227,w3,w37],[w237,w61,w0,w8,w3,w37],[w34,w0,w8,w227,w21,w37],[w0,w3,w68,w21,w37,w234],[w0,w8,w564,w227,w21,w37],[w565,w0,w8,w227,w21,w37],[w0,w8,w321,w17,w234],[w237,w117,w1,w8,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 113 [11514009103871798186,2160244990616258045,18228811864328818568,2299073647707360155,903922496804164815,17586288225624490463,1084147100624584512,16907355912808382708,17951150871915320528,14180570648999675881,10076240663528207044,11214805365089405067,4679674647631476556,626647362722298700,17429411113123045450,92331964]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w117,w8,w227,w3,w21,w38],[w237,w117,w8,w3,w21,w38],[w5,w8,w3,w118,w21,w234],[w117,w8,w3,w123,w21,w234],[w117,w5,w8,w82,w227,w21],[w117,w249,w8,w3,w18,w234],[w117,w6,w8,w227,w21,w18],[w117,w8,w3,w63,w21,w234],[w13,w117,w8,w23,w21,w234],[w13,w117,w8,w227,w21,w18],[w13,w117,w8,w3,w21,w261],[w117,w109,w8,w23,w21,w234],[w117,w109,w8,w3,w21,w261],[w8,w3,w118,w21,w18,w234],[w111,w117,w3,w21,w18,w234],[w117,w8,w82,w227,w21,w18],[w121,w8,w3,w21,w18,w234],[w34,w117,w8,w23,w21,w234],[w34,w117,w8,w227,w21,w18],[w34,w117,w8,w3,w21,w261],[w117,w8,w23,w227,w21],[w237,w117,w8,w23,w21],[w8,w23,w322,w21,w234],[w117,w23,w68,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 126 [18176338911599917695,8036106663968403200,17334074537559395069,11411936478772571249,18149049087459859420,880089150124530481,10336323404578288015,2158007895724072721,13165870949858758505,10037423300483416769,1953345704792969133,5486779401792184396,4475393859671559995,1144181825982045131,68082125249380592,17806951640640630572,13601075793270344448,758868017392]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w67,w117,w8,w23,w21,w234],[w67,w117,w23,w21,w234],[w117,w8,w230,w23,w21],[w263,w117,w8,w23,w21],[w319,w117,w8,w3,w21],[w0,w6,w8,w105,w227,w21],[w117,w0,w552,w8,w227,w21],[w117,w249,w0,w8,w227,w21],[w53,w117,w0,w3,w235,w234],[w117,w0,w8,w227,w235,w21],[w13,w117,w0,w17,w21,w234],[w13,w117,w0,w227,w21,w45],[w53,w13,w117,w0,w227,w21],[w237,w117,w108,w0,w8,w21],[w117,w0,w8,w17,w227,w21],[w237,w117,w0,w8,w17,w21],[w0,w8,w17,w323,w21,w234],[w117,w0,w8,w238,w17,w21],[w239,w117,w0,w8,w17,w21],[w35,w0,w8,w566,w21,w234],[w267,w117,w0,w8,w3,w21],[w117,w0,w8,w219,w227,w21],[w117,w0,w320,w8,w227,w21],[w8,w3,w118,w220,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 108 [13032786953742588892,1102741954803855536,17298060276349468912,67803363687541786,15186614788196855823,13475036036928299450,13338255752446407759,8500390037430792625,2157381569769385820,10511221306192330681,2158842760592662347,3026679468181859513,18013729084322199887,2331774544149281887,513367605160124367]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w0,w3,w118,w24,w21,w234],[w111,w0,w3,w118,w21,w234],[w0,w8,w82,w227,w118,w21],[w0,w8,w227,w3,w118,w21],[w0,w8,w227,w118,w21],[w237,w0,w8,w3,w118,w21],[w111,w117,w3,w220,w21,w234],[w117,w8,w82,w227,w220,w21],[w117,w0,w82,w227,w24,w21],[w117,w0,w227,w3,w24,w21],[w237,w117,w0,w3,w24,w21],[w111,w117,w0,w8,w227,w21],[w111,w117,w0,w82,w227,w21],[w111,w307,w0,w3,w21,w234],[w111,w117,w0,w227,w3,w21],[w111,w117,w0,w227,w21],[w237,w111,w117,w0,w3,w21],[w121,w567,w8,w3,w21,w234],[w121,w0,w8,w227,w21],[w117,w0,w224,w8,w227,w21],[w1,w8,w41,w3,w21,w234],[w46,w13,w1,w8,w21,w234],[w46,w34,w1,w8,w21,w234],[w237,w46,w1,w8,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 133 [11886024063185859599,11889100453617439199,16485181313872852161,17639915703187016432,9341856552827571224,17807150415219050360,3221465406555412765,11461762342004363743,17545743711079571486,15416204862957501217,2306452267292472561,2178436180724420444,14249772847229945282,13465077749909353973,15615027403783895224,11664236132342396154,16081821534939389427,29804255376289]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w0,w1,w8,w235,w21,w234],[w237,w0,w1,w8,w21,w45],[w237,w31,w0,w1,w8,w21],[w8,w41,w3,w21,w38,w234],[w46,w109,w8,w3,w38,w234],[w46,w8,w227,w3,w21,w38],[w237,w46,w8,w3,w21,w38],[w0,w6,w8,w227,w21,w38],[w0,w8,w3,w359,w38,w234],[w0,w8,w3,w451,w21,w234],[w0,w8,w3,w554,w21,w38],[w0,w8,w3,w324,w21,w234],[w0,w8,w3,w375,w21,w38],[w13,w0,w8,w227,w21,w38],[w0,w3,w24,w21,w38,w234],[w111,w0,w3,w21,w38,w234],[w0,w8,w82,w227,w21,w38],[w0,w8,w3,w333,w21,w38],[w34,w0,w8,w227,w21,w38],[w72,w0,w3,w21,w38,w234],[w0,w8,w568,w227,w21,w38],[w0,w8,w3,w569,w21,w38],[w570,w0,w8,w227,w21,w38],[w5,w6,w41,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 74 [4261954318100995570,12733178377974782779,12947885195847905712,7646538225209271123,12730666923607592719,1645962169047780099,1222397041409761759,12671842292445732817,18090783854067064691,40]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w5,w8,w41,w227,w3,w21],[w237,w5,w8,w41,w3,w21],[w5,w55,w8,w3,w21,w234],[w46,w5,w6,w8,w227,w21],[w75,w5,w8,w3,w21,w234],[w46,w13,w5,w8,w227,w21],[w46,w8,w3,w123,w21,w234],[w46,w5,w3,w24,w21,w234],[w46,w111,w5,w3,w21,w234],[w46,w5,w8,w82,w227,w21],[w46,w126,w8,w3,w21,w234],[w46,w34,w5,w8,w227,w21],[w249,w5,w0,w8,w227,w21],[w5,w0,w3,w191,w21,w234],[w31,w5,w0,w6,w227,w21],[w0,w6,w8,w123,w21,w234],[w5,w0,w6,w227,w348,w21],[w5,w0,w8,w227,w235,w21],[w5,w0,w8,w82,w375,w21],[w13,w5,w0,w17,w21,w234],[w13,w5,w0,w227,w21,w45],[w13,w5,w0,w3,w21,w266],[w13,w0,w8,w123,w21,w234],[w5,w0,w8,w17,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 38 [13130840587079578011,17737702705547845117,7186089122012809757,17559936590733593328,16869907848004360733,13537435512243108797,11221]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w237,w5,w0,w8,w17,w21],[w0,w8,w17,w40,w21,w234],[w571,w5,w8,w17,w21,w234],[w5,w0,w8,w238,w17,w21],[w239,w5,w0,w8,w17,w21],[w35,w0,w572,w8,w21,w234],[w267,w5,w0,w8,w3,w21],[w380,w5,w0,w8,w3,w21],[w5,w0,w320,w8,w227,w21],[w221,w8,w3,w123,w21,w234],[w0,w3,w123,w24,w21,w234],[w111,w0,w3,w123,w21,w234],[w0,w8,w82,w227,w123,w21],[w0,w8,w227,w3,w123,w21],[w237,w0,w8,w3,w123,w21],[w221,w5,w3,w24,w21,w234],[w221,w111,w5,w3,w21,w234],[w221,w5,w8,w82,w227,w21],[w5,w0,w82,w227,w24,w21],[w5,w0,w227,w3,w24,w21],[w237,w5,w0,w3,w24,w21],[w111,w5,w0,w82,w227,w21],[w111,w5,w0,w227,w21],[w5,w0,w8,w82,w227,w315]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 59 [13680851273029460000,2157257424764903903,1234233735762767115,12804260875290407015,12732202886200237555,12770830983795695379,1313798893998062355,5401137424790692319]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w311,w5,w0,w8,w82,w227],[w0,w573,w8,w227,w3,w21],[w524,w5,w0,w227,w3,w21],[w574,w0,w8,w227,w3,w21],[w22,w8,w3,w18,w234],[w8,w127,w227,w3,w21,w18],[w237,w8,w127,w3,w21,w18],[w0,w127,w227,w3,w21,w45],[w237,w0,w127,w3,w21,w45],[w53,w0,w127,w227,w3,w21],[w237,w53,w0,w127,w3,w21],[w0,w8,w227,w3,w21,w128],[w237,w0,w8,w3,w21,w128],[w22,w0,w8,w227,w3,w21],[w237,w22,w0,w8,w3,w21],[w0,w8,w227,w3,w21,w129],[w237,w0,w8,w3,w21,w129],[w44,w43,w8,w3,w21,w234],[w20,w44,w8,w3,w21,w234],[w44,w8,w82,w21,w18,w234],[w34,w44,w8,w21,w18,w234],[w44,w8,w227,w3,w21,w18],[w237,w44,w8,w3,w21,w18],[w44,w0,w227,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 57 [17704176931293307176,16094490610425424669,12817000518431668145,12817151572826923544,482412217542801193,16144508522156748914,9126918064]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w237,w44,w0,w3,w21,w45],[w549,w8,w3,w21,w18,w234],[w20,w8,w3,w21,w33,w234],[w8,w3,w21,w326,w18],[w0,w8,w227,w3,w33,w45],[w237,w0,w8,w3,w33,w45],[w31,w0,w8,w23,w33,w234],[w31,w0,w8,w3,w326,w33],[w575,w31,w0,w8,w3,w33],[w0,w549,w8,w23,w21,w234],[w0,w549,w8,w3,w21,w326],[w0,w549,w8,w82,w21,w234],[w130,w0,w8,w3,w21,w326],[w575,w130,w0,w8,w3,w21],[w130,w0,w8,w227,w3,w21],[w237,w130,w0,w8,w3,w21],[w34,w0,w8,w21,w326],[w576,w0,w8,w3,w21,w33],[w20,w43,w8,w3,w21,w234],[w20,w550,w8,w3,w21,w234],[w20,w15,w8,w82,w21,w234],[w34,w20,w15,w8,w21,w234],[w20,w15,w8,w227,w3,w21],[w237,w20,w15,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 74 [2158708992881897951,4907546200961316027,2160797492803808923,6467091784250989531,8147544046764827755,12990268292142117906,13072544650508322229,462342]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w0,w8,w131,w3,w45,w234],[w84,w15,w0,w8,w3,w234],[w132,w0,w8,w227,w3,w21],[w237,w132,w0,w8,w3,w21],[w31,w133,w0,w8,w3,w234],[w133,w0,w8,w227,w3,w21],[w237,w133,w0,w8,w3,w21],[w577,w0,w8,w3,w21],[w8,w146,w23,w21,w234],[w49,w8,w3,w18,w48,w234],[w8,w3,w18,w48,w234],[w0,w49,w8,w17,w21,w234],[w0,w155,w227,w3,w21,w45],[w237,w0,w155,w3,w21,w45],[w53,w0,w155,w227,w3,w21],[w237,w53,w0,w155,w3,w21],[w157,w0,w8,w227,w3,w21],[w237,w157,w0,w8,w3,w21],[w0,w8,w227,w3,w21,w158],[w237,w0,w8,w3,w21,w158],[w51,w41,w3,w21,w234],[w51,w0,w227,w3,w21,w45],[w237,w51,w0,w3,w21,w45],[w8,w41,w3,w21,w39,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 73 [10690238381460189567,15914595548307131136,16457857298681840640,2934142446703075585,5072257287035157175,2428032873378699668,84]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w46,w578,w8,w3,w21,w234],[w46,w159,w8,w3,w21,w234],[w159,w0,w8,w227,w3,w21],[w237,w159,w0,w8,w3,w21],[w116,w8,w41,w227,w3,w21],[w237,w116,w8,w41,w3,w21],[w0,w6,w8,w164,w227,w21],[w0,w8,w579,w164,w227,w21],[w0,w6,w8,w166,w227,w21],[w46,w8,w17,w21,w234],[w170,w0,w8,w238,w17,w21],[w6,w41,w3,w21,w18,w234],[w52,w41,w3,w21,w234],[w8,w41,w3,w18,w93,w234],[w34,w8,w41,w3,w18,w234],[w8,w41,w23,w3,w21,w234],[w8,w41,w23,w21,w234],[w8,w41,w227,w3,w21,w18],[w237,w8,w41,w3,w21,w18],[w8,w41,w3,w21,w261],[w378,w16,w8,w3,w21,w234],[w6,w16,w3,w21,w18,w234],[w7,w16,w3,w21,w18,w234],[w16,w3,w18,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 123 [8205712113135194737,18090749617789472320,17602249732996665094,17420450392384605104,141384129868409885,1130671303521333359,8943574648056316091,3189687290725712351,2157441210805848843,17397330722502598492,16084879923524344861,1275294811445655489,827551797743239647,15861107357486782788,15217667998472068934,4742817352089800261,1028619317944327668,38041]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w20,w16,w8,w3,w21,w234],[w16,w8,w82,w3,w18,w234],[w61,w16,w8,w3,w18,w234],[w16,w8,w227,w3,w21,w18],[w237,w16,w8,w3,w21,w18],[w72,w8,w3,w21,w18,w234],[w53,w8,w178,w3,w18,w234],[w20,w8,w178,w3,w21,w234],[w8,w178,w227,w21,w18],[w55,w8,w3,w21,w18,w234],[w46,w171,w8,w3,w21,w234],[w46,w6,w8,w82,w18,w234],[w46,w34,w6,w8,w18,w234],[w46,w6,w8,w227,w21,w18],[w177,w8,w3,w21,w18,w234],[w46,w8,w57,w3,w21,w234],[w46,w20,w109,w8,w3,w234],[w46,w8,w17,w3,w18,w234],[w46,w8,w17,w18,w234],[w46,w35,w8,w18,w234],[w46,w8,w227,w3,w18,w45],[w46,w8,w219,w3,w18,w234],[w46,w53,w20,w8,w3,w234],[w46,w53,w8,w227,w3,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 139 [347304851491827892,17497011677715695540,6039853842469768477,2157236765865402365,6709791388724060269,1015510998539116016,7858377352521257099,10446330095071353264,2160269729621472851,16103754015247824108,18280417303733975249,3509249491607530781,17406465362334971493,17424953671850372963,15122880843477216541,4899987726537727487,17429457842921984479,2157701213854478435,17484367788437613]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w46,w52,w8,w227,w3,w21],[w237,w46,w52,w8,w3,w21],[w20,w378,w8,w3,w21,w234],[w20,w8,w3,w21,w551,w234],[w46,w20,w8,w227,w3,w21],[w237,w46,w20,w8,w3,w21],[w46,w3,w24,w18,w234],[w46,w111,w8,w3,w18,w234],[w46,w111,w3,w18,w234],[w46,w8,w82,w227,w18],[w46,w64,w8,w3,w18,w234],[w46,w224,w8,w3,w18,w234],[w46,w34,w8,w23,w234],[w46,w34,w8,w227,w18],[w46,w8,w3,w68,w21,w234],[w46,w67,w8,w3,w21,w234],[w46,w8,w23,w227,w21],[w237,w46,w8,w23,w21],[w8,w23,w260,w21,w234],[w46,w8,w23,w68,w21,w234],[w46,w67,w8,w23,w21,w234],[w46,w8,w230,w23,w21],[w263,w46,w8,w23,w21],[w46,w243,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 214 [13969912816507559409,11230578693750483378,792830556121336241,5562942732610089216,17636655866794864896,12618546071024192797,16341505937537883928,17302648307836647120,18167626265037640,8902362165114821595,1129642759603941601,8943578967480605009,15781093356223922508,3175121373649222063,17924853190465085872,2161077876355170528,12318134094663453598,49748198424915163,16275812291769735980,16342087364525605305,15788242795219320241,13465114048378026927,1133814130096780001,15986618630955318718,17983378060433928681,15942212699373288733,2832193476753935]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w319,w46,w8,w3,w21],[w6,w55,w8,w3,w18,w234],[w55,w8,w3,w18,w234],[w46,w6,w8,w227,w3,w18],[w46,w6,w8,w227,w18],[w237,w46,w6,w8,w3,w18],[w8,w3,w56,w18,w234],[w46,w13,w8,w227,w18],[w46,w7,w8,w227,w3,w18],[w237,w46,w7,w8,w3,w18],[w226,w249,w8,w3,w18,w234],[w226,w6,w8,w227,w21,w18],[w0,w6,w8,w227,w18,w59],[w0,w8,w227,w3,w18,w59],[w237,w0,w8,w3,w18,w59],[w249,w0,w6,w8,w227,w18],[w249,w0,w8,w227,w18],[w171,w0,w6,w8,w227,w21],[w171,w0,w8,w82,w21,w234],[w34,w171,w0,w8,w21,w234],[w171,w0,w8,w227,w3,w21],[w171,w0,w8,w227,w21,w234],[w171,w0,w8,w227,w21],[w237,w171,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 139 [16096341955018881307,17158134171318828513,17302685504698965884,16275793590895107841,1275046589999488509,13596152853327314172,12732574310322798777,1057233001514928304,2511587772828952124,3395135915962798140,17428784581275021791,17428699733001231092,13664447973990288629,12760870318641192439,11465586484025697203,8208647950625650608,8934275158223861682,13240522645525596279,125330050121671]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w560,w171,w0,w8,w21,w234],[w20,w0,w6,w8,w227,w21],[w274,w0,w6,w8,w21,w234],[w0,w6,w8,w260,w21,w234],[w0,w6,w8,w333,w21,w18],[w332,w6,w8,w227,w21,w18],[w0,w6,w227,w348,w21,w18],[w349,w0,w6,w227,w21,w18],[w243,w0,w6,w8,w21],[w316,w8,w3,w63,w21,w234],[w0,w8,w227,w63,w21,w234],[w0,w8,w227,w63,w21],[w0,w8,w3,w362,w63,w21],[w364,w0,w8,w3,w63,w21],[w20,w0,w8,w3,w375,w21],[w13,w20,w0,w8,w227,w21],[w13,w0,w8,w230,w21],[w13,w312,w8,w227,w21,w18],[w0,w109,w23,w45,w234],[w0,w109,w3,w261,w45],[w0,w8,w23,w335,w21,w234],[w0,w109,w8,w230,w23,w21],[w0,w52,w227,w3,w21,w45],[w237,w0,w52,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 125 [17472940840497889532,2866473539064060906,18018770979966141160,13542851483218604448,14870794009944181691,2729371296496295418,17976081757489512450,150918608126192880,18157158764960727292,16139770481667653036,16180573504218726129,3310396419048600641,1295704213778931456,18442767162135265204,207160234579483473,1769904]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w20,w0,w227,w3,w21,w45],[w237,w20,w0,w3,w21,w45],[w0,w8,w231,w3,w18,w234],[w34,w0,w8,w23,w45,w234],[w34,w0,w8,w17,w18,w234],[w34,w0,w8,w227,w18,w45],[w34,w0,w8,w3,w261,w45],[w34,w0,w8,w3,w18,w266],[w67,w0,w3,w21,w45,w234],[w0,w8,w230,w3,w21,w45],[w0,w8,w23,w227,w21,w45],[w237,w0,w8,w23,w21,w45],[w67,w0,w23,w21,w45,w234],[w19,w0,w8,w23,w21,w234],[w19,w0,w8,w21,w234],[w0,w8,w230,w23,w21,w45],[w263,w0,w8,w23,w21,w45],[w0,w8,w58,w21,w234],[w54,w0,w8,w21,w266],[w0,w8,w17,w227,w21,w18],[w237,w0,w8,w17,w21,w18],[w65,w0,w8,w17,w21,w234],[w0,w8,w238,w17,w21,w18],[w239,w0,w8,w17,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 134 [13308154688366623408,12476860709168406307,15132903486283182427,7752298059005630650,1971222235800382811,206954673972690873,12827099321759169314,17417111766323879715,206923367376953568,16104922795001009591,12990268341689731330,16077853828395692737,17474017072142744066,3310798827687751725,5549243707371544720,17477104832118373483,10027176541461602349,18271349622556023584,3085718915279682845,15640423223373402847]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w35,w0,w8,w21,w261,w234],[w35,w0,w8,w21,w261],[w243,w0,w8,w3,w21,w45],[w267,w0,w8,w3,w21,w18],[w319,w0,w8,w3,w21,w45],[w380,w0,w8,w3,w21,w18],[w0,w8,w219,w227,w21,w18],[w53,w20,w0,w82,w3,w234],[w53,w20,w0,w227,w3,w21],[w237,w53,w20,w0,w3,w21],[w53,w0,w8,w82,w227,w18],[w0,w8,w273,w3,w21,w234],[w53,w0,w3,w68,w21,w234],[w53,w0,w8,w230,w3,w21],[w53,w0,w8,w23,w227,w21],[w237,w53,w0,w8,w23,w21],[w0,w8,w23,w273,w21,w234],[w53,w0,w23,w68,w21,w234],[w53,w67,w0,w23,w21,w234],[w53,w0,w8,w230,w23,w21],[w263,w53,w0,w8,w23,w21],[w53,w243,w0,w8,w3,w21],[w319,w53,w0,w8,w3,w21],[w0,w8,w23,w338,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 92 [1028708559248639664,16153844580359207019,17475377086387321224,11075190616045120285,3543755161181027266,17637242789745057643,5849599852917035053,3438809894671266485,1962203925147556859,4679903504451526159,1359854109132190930,3312644854710984487,1968405058867552049,2592300986457]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w31,w0,w8,w230,w23,w21],[w0,w52,w8,w82,w227,w21],[w20,w0,w8,w227,w398,w21],[w20,w0,w8,w3,w399,w21],[w20,w0,w401,w8,w227,w21],[w111,w20,w0,w3,w21,w234],[w20,w0,w8,w82,w227,w21],[w0,w8,w580,w3,w21,w234],[w20,w0,w8,w3,w21,w402],[w20,w0,w224,w3,w21,w234],[w20,w0,w8,w3,w333,w21],[w34,w20,w0,w8,w227,w21],[w20,w312,w8,w227,w3,w21],[w111,w0,w8,w227,w21,w18],[w341,w111,w3,w21,w18,w234],[w111,w215,w3,w21,w18,w234],[w111,w0,w3,w277,w21,w234],[w111,w0,w227,w21,w18],[w274,w0,w8,w227,w21],[w332,w8,w82,w227,w21,w18],[w0,w8,w82,w227,w18,w315],[w243,w0,w8,w82,w21],[w0,w64,w8,w23,w21,w234],[w0,w64,w8,w3,w21,w261]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 136 [1644371492795788315,11614206744068111243,1359982831241119729,16101546413297688340,2004433869828201234,17724023944358166411,17561926640642339295,16074156178270232877,17375695740185226740,16082967737283899693,12764009740698365986,13913788735163608567,7074576731979505429,9380425328034130130,10049650882819003841,16247733658154011501,15331022288576181441,14326735532225102474,18018797616344572146,18018763768113127725,6577988046049268013,4]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_30 : List (List Nat) := [[w0,w224,w8,w23,w21,w234],[w0,w224,w8,w227,w21,w18],[w0,w224,w8,w3,w21,w261],[w0,w8,w403,w260,w3,w21],[w0,w8,w260,w227,w21],[w34,w0,w8,w230,w21],[w34,w312,w8,w227,w21,w18],[w67,w0,w8,w227,w21],[w67,w14,w8,w23,w21,w234],[w67,w0,w8,w230,w21],[w8,w532,w227,w3,w21,w18],[w340,w8,w227,w3,w21,w18],[w8,w227,w3,w21,w293,w18],[w8,w522,w227,w3,w21,w18],[w581,w8,w227,w3,w21,w18],[w8,w227,w3,w21,w435,w18],[w281,w0,w8,w227,w3,w18],[w0,w8,w227,w3,w582,w21],[w0,w8,w227,w3,w252,w21],[w34,w6,w8,w18,w59,w234],[w6,w8,w227,w21,w18,w59],[w171,w8,w3,w18,w59,w234],[w6,w8,w12,w18,w59,w234],[w54,w6,w8,w18,w59,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_30 : LevelN true s17_T 5 s17_d_5_30 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 172 [4824394552759494325,17409605923723468603,5502040483455308120,14678570257903567119,16210755491626619588,3437812201670375288,16117557273715347214,13293371887858987522,4268136087755563955,3471697148627401564,18070288661959734587,12420078928385745512,16078619205827735388,3310175943379515138,1359941682118794194,8915890387709309373,124853650009873552,12792231412465638267,17848047807810613874,16968422300291838032,1062481394154024432,0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_31 : List (List Nat) := [[w6,w8,w227,w18,w59],[w34,w8,w18,w59,w234],[w8,w17,w21,w18,w234],[w8,w3,w21,w18,w345],[w52,w8,w3,w18,w59,w234],[w20,w8,w3,w18,w59,w234],[w64,w8,w3,w18,w59,w234],[w8,w23,w18,w59,w234],[w54,w8,w18,w59,w234],[w8,w17,w18,w59,w234],[w8,w227,w3,w18,w59],[w237,w8,w3,w18,w59],[w8,w3,w261,w18,w59],[w391,w8,w3,w18,w59],[w8,w3,w18,w345,w59],[w583,w8,w3,w18,w59],[w8,w3,w18,w59,w234],[w245,w6,w8,w3,w18,w234],[w249,w171,w8,w3,w18,w234],[w249,w6,w8,w227,w18],[w245,w8,w3,w18,w234],[w249,w52,w8,w3,w18,w234],[w20,w249,w8,w3,w18,w234],[w249,w8,w23,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_31 : LevelN true s17_T 5 s17_d_5_31 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 247 [12754460423842410720,12912628801588818151,16135040942465090503,13237275865785844786,3311530072606827527,16095191267708322883,8897832129983874354,289360555917657088,12683333008044539456,554470581945124791,8904511430212116347,16103465887846696880,3665845631599491634,11212564151836282380,16463888459966508011,4676905317086152625,13743219911591426830,12990553620548365822,8883272836462075726,13005220543291147387,289356944380938167,3310180230842574350,8867080651563786211,17522926136486544095,12773017214614862592,3621702303645707767,2238627861701329395,3311200450596839184,269936633489702756,8929366456432834480]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_32 : List (List Nat) := [[w249,w8,w227,w18],[w249,w8,w3,w261,w18],[w20,w351,w8,w3,w21,w234],[w34,w351,w8,w21,w18,w234],[w351,w8,w227,w21,w18],[w171,w6,w8,w227,w21,w18],[w352,w171,w8,w3,w18,w234],[w171,w52,w8,w3,w21,w234],[w171,w8,w82,w21,w18,w234],[w34,w171,w8,w21,w18,w234],[w171,w8,w23,w21,w234],[w171,w8,w227,w3,w21,w18],[w171,w8,w227,w21,w18,w234],[w171,w8,w227,w21,w18],[w237,w171,w8,w3,w21,w18],[w560,w171,w8,w21,w18,w234],[w171,w8,w3,w21,w261],[w60,w6,w8,w21,w18,w234],[w60,w8,w21,w18,w234],[w6,w8,w359,w18,w234],[w6,w8,w554,w21,w18],[w34,w6,w8,w18,w45,w234],[w6,w8,w227,w21,w18,w45],[w53,w6,w8,w82,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_32 : LevelN true s17_T 5 s17_d_5_32 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 187 [17961163984156358625,12983301868833449005,17838612319236276959,17594998882377126957,10370518133032026609,17712676034714711991,8867054161375255350,14389968366737232251,3314406192948694463,17389206610270649092,4984910100790453549,3314290686837468660,2186588738016173925,9867923019180930171,1949631594745592699,16076472985601145617,17849930421348929602,14391410923837080877,743903166133509631,816817429164833201,797589261728213996,9871529435534977803,5971491644572232571,3665648682017009851,1058346877458254593,16933751400015339019,14208290931802308624,64]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_33 : List (List Nat) := [[w53,w6,w8,w227,w21,w18],[w6,w52,w8,w227,w21,w18],[w20,w6,w8,w23,w21,w234],[w20,w6,w8,w227,w21,w18],[w20,w6,w8,w3,w21,w261],[w274,w6,w8,w21,w18,w234],[w274,w6,w8,w21,w234],[w6,w8,w192,w21,w18,w234],[w6,w8,w260,w21,w18,w234],[w6,w8,w260,w21,w234],[w6,w8,w333,w21,w18],[w34,w6,w8,w21,w261,w18],[w6,w8,w230,w21,w18],[w6,w8,w439,w21,w18],[w54,w373,w8,w21,w18,w234],[w54,w584,w8,w21,w18,w234],[w243,w6,w8,w3,w21,w18],[w6,w8,w227,w348,w21,w18],[w6,w227,w348,w21,w18],[w349,w6,w8,w227,w21,w18],[w349,w6,w227,w21,w18],[w6,w8,w227,w21,w18,w315],[w243,w6,w8,w227,w21,w18],[w243,w6,w8,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_33 : LevelN true s17_T 5 s17_d_5_33 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 164 [5971566595015381009,3313177901020270532,17668430356936879972,13741980957790289739,18281245272948378439,18280125975984039213,3310922809732756781,16933776014484627206,8936566539544297136,13458928677492953067,1043560778246369713,8888979522791706620,1058375715218291964,12702333464666237710,3312322467342790135,12926139121952546598,1713550301755587511,13421535834946797504,16698146441208530875,13797648030263393202,13239384724005067542,16114156250391359921,17594994262144840242,17368073895164]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_34 : List (List Nat) := [[w8,w230,w23,w12,w21,w18],[w263,w8,w23,w12,w21,w18],[w8,w23,w359,w18,w234],[w62,w8,w23,w18,w234],[w8,w23,w554,w21,w18],[w585,w8,w3,w18,w234],[w8,w3,w359,w261,w18],[w62,w370,w8,w3,w18,w234],[w62,w8,w3,w261,w18,w234],[w62,w8,w3,w261,w18],[w391,w62,w8,w3,w18],[w8,w3,w586,w21,w18],[w361,w8,w3,w21,w18],[w52,w8,w3,w63,w21,w234],[w20,w8,w3,w63,w21,w234],[w8,w23,w63,w21,w234],[w8,w227,w63,w21,w18,w234],[w8,w227,w63,w21,w18],[w8,w3,w362,w63,w21,w18],[w8,w3,w362,w21,w18],[w364,w8,w3,w63,w21,w18],[w8,w3,w63,w21,w261,w234],[w8,w3,w63,w21,w261],[w391,w8,w3,w63,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_34 : LevelN true s17_T 5 s17_d_5_34 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 237 [16102108072892588767,17663112886005774434,795729806602511917,4674930279299866368,3312506235848966624,792663337699329190,3678046039954942731,1202655761579159563,797331471645847729,4970842639631629073,811944923944957115,1842175704676637470,13127413190653688209,14280339720370719499,795866087376769035,8356640172639772757,8277334877124326111,8277365120428355060,3310157579065998262,13527350255303830726,8357212454240333307,79220773456948411,2284577217040919566,18152632527905296315,13815263108213444587,8277344259705089521,14969883044569227190,13204456448231190716,4520237102240866239,796006405449151199,13527703924068383759,2489]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_35 : List (List Nat) := [[w7,w8,w63,w21,w234],[w351,w8,w3,w63,w21,w234],[w67,w8,w3,w63,w21,w234],[w370,w8,w3,w63,w21,w234],[w371,w8,w3,w63,w21,w234],[w8,w227,w63,w21,w234],[w8,w227,w63,w21],[w8,w3,w362,w63,w21,w234],[w8,w3,w362,w63,w21],[w364,w8,w3,w63,w21],[w372,w8,w3,w63,w21,w234],[w52,w8,w3,w375,w21,w18],[w20,w8,w3,w375,w21,w18],[w8,w23,w375,w21,w18],[w587,w8,w3,w21,w18],[w13,w52,w8,w227,w21,w18],[w13,w20,w8,w23,w21,w234],[w13,w20,w8,w227,w21,w18],[w13,w20,w8,w3,w21,w261],[w13,w8,w230,w23,w21,w18],[w13,w8,w230,w21,w18,w234],[w13,w8,w230,w21,w18],[w263,w13,w8,w23,w21,w18],[w13,w363,w8,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_35 : LevelN true s17_T 5 s17_d_5_35 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 174 [3310339293630630656,16072211472116277207,16121703597965508738,16089160178539033218,49740269104444802,17763005877697654256,13527538044464315275,13526986850577187551,3313173243726671355,17902616926356692792,6776653961747020659,18427533095212091583,16073060630110660397,13002701347520511106,3311249333461692655,18407019881393011639,13551255786889154496,17907121340931488187,3314384875976581104,13902892089615260632,11222706095501447442,17419583387896609545,15433272760492611629,9430392422955647711,18140326534458125822,12723478168476523403,18119101495940665279,14689541036512881915,8277365407868333562,739660132786]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_36 : List (List Nat) := [[w13,w373,w8,w227,w21,w18],[w13,w374,w8,w227,w21,w18],[w13,w8,w230,w227,w21,w18],[w13,w243,w8,w21,w18],[w13,w8,w230,w21,w261,w18],[w8,w3,w21,w18,w588],[w8,w57,w23,w21,w234],[w8,w57,w227,w3,w21,w18],[w237,w8,w57,w3,w21,w18],[w54,w8,w367,w21,w18,w234],[w243,w7,w8,w3,w21,w18],[w378,w3,w18,w45,w234],[w378,w52,w8,w3,w21,w234],[w378,w8,w23,w21,w234],[w378,w8,w3,w21,w261],[w84,w8,w3,w18,w234],[w109,w8,w17,w18,w234],[w109,w8,w3,w18,w266],[w84,w3,w18,w45,w234],[w109,w23,w18,w45,w234],[w109,w17,w18,w45,w234],[w109,w3,w261,w18,w45],[w109,w3,w18,w266,w45],[w20,w109,w8,w23,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_36 : LevelN true s17_T 5 s17_d_5_36 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 207 [2967302069995572721,4120224674110385648,18176171335379882719,10893638780174602171,12456324333203885755,5166825847531953947,6318743832870091668,13819208023952307269,1027102465134374919,382811812446687553,12817559365420133872,75171423327567807,811773880085065204,4686852279588019979,10091171558837653900,289412643210070924,4614099305053086736,16452205322967449664,17294073274944794099,1446213200227842349,1783957689589546932,4689342929319117121,180]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_37 : List (List Nat) := [[w20,w109,w8,w3,w21,w261],[w8,w23,w335,w21,w18,w234],[w589,w109,w8,w23,w18,w234],[w109,w8,w230,w23,w21,w18],[w590,w109,w8,w3,w261,w18],[w53,w8,w17,w3,w18,w234],[w53,w8,w17,w18,w234],[w53,w8,w227,w3,w18,w45],[w53,w8,w3,w18,w266],[w34,w52,w3,w18,w45,w234],[w52,w227,w3,w21,w18,w45],[w237,w52,w3,w21,w18,w45],[w34,w20,w3,w18,w45,w234],[w20,w23,w3,w21,w45,w234],[w20,w23,w21,w45,w234],[w20,w227,w3,w21,w18,w45],[w237,w20,w3,w21,w18,w45],[w20,w3,w21,w261,w45,w234],[w20,w3,w21,w261,w45],[w64,w8,w3,w18,w45,w234],[w64,w3,w18,w45,w234],[w8,w17,w18,w93,w234],[w8,w3,w18,w266,w93],[w224,w8,w3,w18,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_37 : LevelN true s17_T 5 s17_d_5_37 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 174 [12683578047243160393,3314569820685332926,14069080098266969,17295352294678912771,1886429780504756379,15649428232032395999,16468550690365576303,16083554536066199025,1182808362466538658,8803960144166036191,12262731838330121712,3312576607715980288,17605990688009412554,11736185615388281389,11736117853769379327,1958499189442358779,3311365133059677969,12890475509936480170,4842410695938032049,13763033725233283076,306323628926649346,4690419507300871664,12889103319283550612,7024117]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_38 : List (List Nat) := [[w8,w260,w3,w18,w45,w234],[w8,w231,w3,w18,w45,w234],[w8,w231,w3,w18,w234],[w34,w8,w23,w18,w45,w234],[w34,w8,w17,w18,w45,w234],[w34,w8,w17,w18,w234],[w34,w8,w227,w18,w45],[w34,w8,w3,w261,w18,w45],[w34,w8,w3,w18,w266,w45],[w34,w8,w3,w18,w266],[w67,w3,w21,w18,w45,w234],[w19,w8,w3,w21,w18,w234],[w8,w230,w3,w21,w18,w45],[w8,w23,w227,w21,w18,w45],[w237,w8,w23,w21,w18,w45],[w67,w23,w21,w18,w45,w234],[w19,w8,w23,w21,w18,w234],[w19,w8,w21,w18,w234],[w8,w230,w23,w21,w18,w45],[w263,w8,w23,w21,w18,w45],[w8,w23,w21,w18,w266],[w8,w58,w21,w18,w234],[w54,w8,w21,w18,w266,w234],[w54,w8,w21,w18,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_38 : LevelN true s17_T 5 s17_d_5_38 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 254 [16069059674263499487,4229688245290399922,2067961173939100656,17699954805668241203,12889173542377060909,2284133221089337117,3314283046656290289,10028441012225105692,8929296854200086763,16180076596152708592,8884526706857654193,17391544902914665339,13487702107837529613,7651042025357161183,14041990738994635487,17849105487219259317,12736987993318845485,2215404616758734335,10154275952982274783,1273161833870208497,14042201079042247915,16069824432377345972,1175698490042855874,18428653546361335289,12881103883551226413,11736108787018350519,8920555512653642524,2012033662773478111,3312324558178992863,8871015875064306604,18352643877318480607,4624402909027625517,15194948527466992351,3310377582112846917,16103689390527799193,12813549609937663698,17857580783496983233,1958271954820718417,16951747187592707599,15195122251775587563,15194938438387510792,5671311823608819193,12415896716]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_39 : List (List Nat) := [[w8,w238,w3,w21,w18,w45],[w8,w17,w227,w21,w18,w45],[w237,w8,w17,w21,w18,w45],[w65,w8,w3,w21,w18,w234],[w8,w238,w3,w21,w18],[w8,w17,w227,w21,w18],[w237,w8,w17,w21,w18],[w8,w238,w17,w21,w18,w45],[w239,w8,w17,w21,w18,w45],[w8,w17,w21,w18,w266],[w390,w8,w17,w21,w18],[w17,w24,w21,w18,w234],[w65,w8,w17,w21,w18,w234],[w65,w8,w21,w18,w234],[w8,w238,w17,w21,w18],[w239,w8,w17,w21,w18],[w8,w17,w21,w261,w18],[w391,w8,w17,w21,w18],[w8,w66,w21,w45,w234],[w35,w8,w21,w18,w266,w234],[w35,w8,w21,w18,w266],[w390,w35,w8,w21,w18],[w8,w66,w21,w18,w234],[w8,w66,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_39 : LevelN true s17_T 5 s17_d_5_39 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 315 [17926494491330186380,18145811568019953965,7302287783695973190,3314036758106818838,10583332184340949997,1043706112423590813,16184121197119534351,1259626584504514481,8865263104892276859,8904152708215268063,6264753501897207931,10122668013937733755,14106082986491089631,14784740207946771960,858792429732214031,13236611998818822980,13236277091831886919,12731811387014624320,63243969144272816,16347921010395101108,16089026706846658036,2179940181101901538,13313176734986854379,17503153789890801143,5489312965850799661,8934330211271630715,8897914593492524910,16347801094529611023,4903271052036930997,16090996738759767051,12732817969129998562,16347797397058109623,16087996980428803596,4904106495386186706,1093807036373851948,18315564141957923524,12991683927084862604,17500789914557669195,3399637179549398080,4968278720155742943,823927784424209332,13477914817209037535,13527563333246509067,128895808223]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_40 : List (List Nat) := [[w35,w370,w8,w21,w18,w234],[w35,w8,w21,w261,w18,w234],[w35,w8,w21,w261,w18],[w391,w35,w8,w21,w18],[w227,w3,w348,w21,w18,w45],[w349,w227,w3,w21,w18,w45],[w8,w227,w3,w18,w45,w315],[w243,w8,w3,w21,w18,w45],[w267,w8,w3,w21,w18,w45],[w267,w8,w3,w21,w18],[w319,w8,w3,w21,w18,w45],[w380,w8,w3,w21,w18,w45],[w380,w8,w3,w21,w18],[w382,w8,w3,w21,w18,w266],[w382,w8,w3,w21,w18],[w53,w8,w219,w227,w21,w18],[w394,w8,w3,w21,w18,w234],[w8,w219,w227,w21,w18],[w53,w84,w8,w3,w18,w234],[w53,w20,w52,w3,w21,w234],[w53,w52,w82,w3,w18,w234],[w53,w52,w227,w3,w21,w18],[w237,w53,w52,w3,w21,w18],[w53,w52,w3,w395,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_40 : LevelN true s17_T 5 s17_d_5_40 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 154 [17652779013459618860,1061525374727638829,3387909729120137444,17986443623662688182,13337333052241640290,14042154351994023419,3313436439324929525,15194982612491422175,17983132460671286203,13673737415531681069,13759305119132678603,13914183290655026687,8897873963958978488,8879460161978294171,11203719591989185550,5672216519871512761,13047220288667308767,1709029201480269303,1170363813537479454,51126050550392560,12763269445423596511,1]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_41 : List (List Nat) := [[w53,w20,w8,w23,w21,w234],[w53,w20,w8,w3,w21,w261],[w53,w20,w82,w3,w18,w234],[w53,w20,w23,w3,w21,w234],[w53,w20,w23,w21,w234],[w53,w20,w227,w3,w21,w18],[w237,w53,w20,w3,w21,w18],[w53,w20,w3,w395,w18,w234],[w53,w20,w3,w21,w261,w234],[w53,w20,w3,w21,w261],[w53,w8,w231,w3,w18,w234],[w53,w3,w24,w18,w234],[w53,w274,w8,w3,w18,w234],[w53,w8,w82,w23,w18,w234],[w53,w8,w82,w227,w18],[w53,w8,w82,w3,w261,w18],[w8,w273,w3,w21,w18,w234],[w53,w3,w68,w21,w18,w234],[w53,w67,w3,w21,w18,w234],[w53,w8,w230,w3,w21,w18],[w53,w8,w23,w227,w21,w18],[w237,w53,w8,w23,w21,w18],[w8,w23,w273,w21,w18,w234],[w53,w23,w68,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_41 : LevelN true s17_T 5 s17_d_5_41 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 152 [51689000503653405,361377862130009055,279015385831849456,16469731946155490807,279015385829781504,4463150810245643770,279065113309470560,16158348131640032765,17604639051669062100,16086910916173455421,1011958616657096723,10020703844772610224,1374687645144189835,279130752167097055,4463371880792931827,2255383929453146385,4465059405691220255,4463933504488726304,8133232843629518673,6130489053511921855,16117239795746206100,279218305191885331,17417593578880843254,4463472117191794468,278999914767441841,16935026721547107832,679707]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_42 : List (List Nat) := [[w53,w67,w23,w21,w18,w234],[w53,w8,w230,w23,w21,w18],[w263,w53,w8,w23,w21,w18],[w53,w8,w23,w395,w18,w234],[w54,w8,w21,w591,w18,w234],[w53,w227,w3,w348,w21,w18],[w53,w349,w227,w3,w21,w18],[w53,w424,w8,w227,w3,w18],[w53,w243,w8,w3,w21,w18],[w319,w53,w8,w3,w21,w18],[w397,w8,w23,w21,w234],[w397,w8,w3,w21,w261],[w8,w23,w338,w21,w18,w234],[w31,w8,w23,w33,w18,w234],[w31,w8,w230,w23,w21,w18],[w52,w8,w3,w257,w18,w234],[w351,w52,w8,w227,w21,w18],[w52,w8,w3,w592,w21,w18],[w593,w52,w8,w227,w21,w18],[w20,w594,w8,w3,w21,w234],[w20,w52,w8,w227,w3,w21],[w237,w20,w52,w8,w3,w21],[w276,w8,w3,w21,w18,w234],[w111,w52,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_42 : LevelN true s17_T 5 s17_d_5_42 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 99 [4467029731781425648,16132243496233565137,4464496457079978499,16081422149571517377,554248503745297411,1205681836249781215,9312876746099260336,17676377016057402335,4463073071947575357,6168688075296600066,16934136989815386593,4463069695977905947,6772218606603172642,8017865238720261124,14727580006959087555,4467519914436047130,17781708082]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_43 : List (List Nat) := [[w274,w52,w8,w3,w21,w234],[w52,w8,w82,w227,w21,w18],[w52,w8,w3,w21,w18,w402],[w286,w8,w3,w21,w18,w234],[w224,w52,w3,w21,w18,w234],[w52,w8,w260,w3,w21,w234],[w52,w8,w3,w333,w21,w18],[w34,w52,w8,w227,w21,w18],[w20,w8,w23,w398,w21,w234],[w20,w8,w227,w398,w21,w18],[w20,w8,w3,w399,w21,w18],[w20,w8,w3,w398,w21,w261],[w20,w8,w3,w18,w400,w234],[w20,w401,w8,w23,w21,w234],[w20,w401,w8,w227,w21,w18],[w20,w401,w8,w3,w21,w261],[w34,w401,w8,w21,w18,w234],[w401,w8,w227,w21,w18],[w20,w8,w23,w21,w37,w234],[w20,w8,w3,w21,w37,w261],[w8,w3,w277,w21,w18,w234],[w111,w20,w3,w21,w18,w234],[w274,w20,w8,w3,w21,w234],[w20,w8,w82,w23,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_43 : LevelN true s17_T 5 s17_d_5_43 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 106 [2584807954943815859,7863353068172037139,16092876861692257247,5345192974699149091,2584813431827211231,17375723145305144822,2584945505868933677,18258401658511274426,13240462224339739197,13996611221592077777,16123517731694980592,5673897967812868899,13819208697033842944,12732894683555807175,18312726603894048073,16074259596887192125,16083266832713134643,17308423031453957411,206516285]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_44 : List (List Nat) := [[w20,w8,w82,w227,w21,w18],[w20,w8,w82,w3,w21,w261],[w8,w580,w3,w21,w18,w234],[w20,w8,w23,w21,w93,w234],[w20,w8,w3,w21,w261,w93],[w20,w8,w3,w21,w18,w402],[w61,w20,w8,w23,w21,w234],[w61,w20,w8,w3,w21,w261],[w278,w8,w3,w21,w18,w234],[w20,w224,w3,w21,w18,w234],[w20,w8,w260,w3,w21,w234],[w20,w8,w3,w333,w21,w18],[w34,w20,w8,w23,w21,w234],[w34,w20,w8,w227,w21,w18],[w34,w20,w8,w3,w21,w261],[w20,w23,w3,w68,w21,w234],[w67,w20,w8,w3,w21,w234],[w67,w20,w23,w3,w21,w234],[w20,w8,w230,w23,w3,w21],[w20,w8,w230,w3,w21,w234],[w20,w8,w230,w3,w21],[w263,w20,w8,w23,w3,w21],[w363,w20,w8,w3,w21,w234],[w20,w8,w23,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_44 : LevelN true s17_T 5 s17_d_5_44 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 117 [17380480711711925215,2585001259960320061,17452538223473324223,13057024954230329405,16092274001970323265,4464813114292177841,3737868110107238259,14068671131984018938,4467064917212345311,10609900938916519875,17916128055964983067,4465939013751267259,4466374124385120723,4463554537160641411,17312927390999175107,17020297002470020157,7223199049229549045,16139770235006174175,1016569134838820931,2584945506047902687,6628247379663255964,13115572530561581791,13527894895276388785,125168458288872955]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_45 : List (List Nat) := [[w20,w8,w23,w227,w21,w234],[w20,w8,w23,w227,w21],[w237,w20,w8,w23,w3,w21],[w237,w20,w8,w23,w21],[w560,w20,w8,w23,w21,w234],[w20,w8,w23,w63,w21,w234],[w20,w351,w8,w23,w21,w234],[w20,w8,w595,w23,w21,w234],[w20,w23,w68,w21,w234],[w67,w20,w8,w23,w21,w234],[w67,w20,w23,w21,w234],[w20,w370,w8,w23,w21,w234],[w20,w8,w23,w21,w33,w234],[w589,w20,w8,w23,w21,w234],[w20,w8,w230,w23,w21,w234],[w20,w8,w230,w23,w21],[w263,w20,w8,w23,w21],[w363,w20,w8,w23,w21,w234],[w20,w8,w23,w395,w21,w234],[w596,w20,w8,w23,w21,w234],[w20,w8,w230,w227,w3,w21],[w20,w594,w8,w3,w21,w261],[w20,w8,w230,w3,w21,w261],[w319,w20,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_45 : LevelN true s17_T 5 s17_d_5_45 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 174 [17357108456702718128,16084312234598841142,3312190677424402755,917803848159190986,3814550953427919280,3312472151595810319,5814159268190085082,13842908834546573260,377722598579256828,17346951771420166923,17585220304653718845,6043579925566010685,13746767131267952820,17893891439116697776,1992066551244606905,12682623994550960132,17347113558097608176,4463315438291323787,7124646498014584821,3228219275948553215,17317430347510670303,16110851365871228221,18180780026184466338,8277367744852007867,16079326205983390642,18211153774702885459,17344136991664453421,18139290162740282941,4463544079922976317,16264578388887014246,3111417060813552816,984031]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_46 : List (List Nat) := [[w597,w20,w8,w3,w21,w261],[w590,w20,w8,w3,w21,w261],[w8,w3,w452,w21,w18],[w23,w24,w21,w18,w234],[w3,w452,w24,w21,w18],[w3,w24,w21,w261,w18],[w111,w8,w23,w21,w18,w234],[w111,w8,w227,w21,w18],[w111,w8,w3,w21,w261,w18],[w276,w111,w3,w21,w18,w234],[w111,w3,w277,w21,w18,w234],[w111,w23,w21,w18,w234],[w111,w227,w21,w18],[w111,w3,w21,w261,w18],[w417,w8,w3,w21,w18,w234],[w274,w8,w23,w21,w234],[w274,w8,w227,w21,w18],[w274,w8,w3,w21,w261],[w274,w8,w418,w3,w21,w234],[w274,w417,w8,w3,w21,w234],[w274,w8,w227,w21],[w67,w8,w82,w21,w18,w234],[w8,w82,w230,w21,w18],[w8,w82,w227,w348,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_46 : LevelN true s17_T 5 s17_d_5_46 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 278 [14669980940172288991,1202665310698539793,13333763348319767310,8897720914992478480,827390256797114544,1202655785749965579,827390328299368715,4464493344866742539,1276275646277877202,16302453561542949819,16247815642384949115,17743617811810500081,1185537100744831967,2539467098751457455,8349417789221200863,4467522949506088434,13237614083412000807,17758783477104987399,16075385504001652541,2167203251441499747,16103613592774107003,15411844666751842675,13075040345665256959,3698882447813820087,13043837396271723487,12831845007885302616,13239865883225689607,1275006275862806007,5926159951362660529,12819282979090034029,7916619431680014039,6040465144417317855,4467209851767795989,593895139301882839,12719255561124575152,16247733864306851320,13740585919170074545,4465239575586909168,5854116245449702326,8867860008855687021,14035134982481239917,9502338013389536754,15097339346]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_47 : List (List Nat) := [[w349,w8,w82,w227,w21,w18],[w8,w82,w227,w18,w315],[w243,w8,w82,w227,w21,w18],[w243,w8,w82,w21,w18],[w420,w8,w3,w21,w18,w234],[w64,w8,w23,w21,w18,w234],[w596,w64,w8,w3,w18,w234],[w64,w8,w3,w21,w261,w18],[w391,w64,w8,w3,w21,w18],[w8,w230,w23,w21,w18,w93],[w263,w8,w23,w21,w18,w93],[w8,w23,w21,w18,w402],[w423,w8,w3,w21,w18],[w224,w8,w23,w21,w18,w234],[w224,w8,w227,w21,w18],[w224,w8,w3,w21,w261,w18],[w265,w8,w3,w21,w18,w234],[w8,w403,w260,w3,w21,w18],[w8,w403,w3,w21,w18],[w8,w260,w227,w21,w18],[w8,w260,w3,w21,w261],[w286,w8,w260,w3,w21,w234],[w8,w260,w3,w355,w21,w234],[w265,w8,w260,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_47 : LevelN true s17_T 5 s17_d_5_47 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 233 [4464338126272928689,4463379207872045014,18136531427618044760,12775721559033342013,13677908953371986961,13527601282504178619,1082902379619219383,13511148501301935610,15713049470425501627,16102688587563015670,4976271396493936771,10970201008806313461,5454325607958757647,16429608285114807263,12991085100534726321,17656847998094925646,1281342234513335101,4463315012453252027,12889051151604113250,16076218854639792405,10312825193885465987,4466220490540578068,9502449176157574600,17004344221132459807,1232609448388337659,9502421757086801899,17370245490349387263,10655440925023788816,1093297317253028272,4463366002284669681,1151673493154480409,15828730805647136067,4463792767482518316,16071946489614819129,1805760098156475539,4463457418049827056,105]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_48 : List (List Nat) := [[w426,w8,w260,w3,w21,w234],[w8,w403,w260,w3,w21],[w8,w260,w227,w21],[w8,w23,w333,w21,w18],[w67,w34,w8,w21,w18,w234],[w34,w8,w230,w23,w21,w18],[w34,w8,w230,w21,w18],[w34,w373,w8,w227,w21,w18],[w34,w374,w8,w227,w21,w18],[w424,w34,w8,w227,w18],[w34,w8,w230,w227,w21,w18],[w34,w243,w8,w21,w18],[w34,w8,w230,w21,w261,w18],[w8,w230,w3,w68,w21,w18],[w263,w8,w3,w68,w21,w18],[w54,w8,w23,w68,w21,w234],[w8,w23,w227,w68,w21,w18],[w237,w8,w23,w68,w21,w18],[w22,w8,w23,w3,w18,w234],[w8,w227,w3,w68,w21,w18],[w237,w8,w3,w68,w21,w18],[w8,w3,w598,w21,w18],[w67,w8,w230,w3,w21,w18],[w263,w67,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_48 : LevelN true s17_T 5 s17_d_5_48 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 218 [17911905854805818800,1295788710811355453,3211345478661692204,4464637192555065825,1354382489498673001,11042258645091822622,18023310317491446060,729560050344649533,16113349483133076524,13671965155249748627,18142819267470931899,12614863720791512031,8915984938250808826,14885487130426719099,16071726354277154290,7511425266171956704,16076646365575357407,4466365433846111619,8897858401508515626,18137926160583958203,16073611965172539152,3178152628230092226,5349696106696272827,7655556097203219483,1980328459911814939,11808292009588440561,1458587655815290629,4463291512370699180,11808414299757485018,1948719365377357759,11808273562295590656,810082388270530041,16074950016574929691,2157535913901420979,13333763332806216555,18094086355490306448,18136482528123386747,25661]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_49 : List (List Nat) := [[w67,w54,w8,w23,w21,w234],[w67,w8,w23,w227,w21,w18],[w237,w67,w8,w23,w21,w18],[w67,w8,w3,w21,w18,w407],[w67,w8,w3,w368,w21,w18],[w8,w3,w368,w21,w18],[w67,w8,w227,w3,w21,w18],[w67,w8,w227,w21,w18,w234],[w67,w8,w227,w21,w18],[w237,w67,w8,w3,w21,w18],[w67,w560,w8,w21,w18,w234],[w8,w230,w3,w21,w33,w18],[w263,w8,w3,w21,w33,w18],[w8,w23,w227,w21,w33,w18],[w237,w8,w23,w21,w33,w18],[w243,w8,w23,w3,w21],[w54,w8,w230,w23,w21],[w8,w230,w3,w405,w21,w18],[w404,w8,w230,w3,w21,w18],[w8,w230,w3,w21,w293,w18],[w243,w8,w230,w3,w21],[w8,w70,w23,w21,w234],[w263,w54,w8,w23,w21],[w8,w23,w227,w348,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_49 : LevelN true s17_T 5 s17_d_5_49 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 211 [4268834876186893061,12426625405970029339,16117287245147583455,11218950748400367283,18069148553295555500,4467203257189785584,1998359890775501753,8929489142215803312,79599950533746555,3312318017555324844,6070283621645934476,13946308818417684140,1088669458506645946,11221593115846221745,12703699339313093377,16208466826576346609,13509527619491303856,13526484219095382971,8876062683585969079,13813016934706569004,16139682924600358839,4463554046941314227,17417596501145648036,12745674843876202768,8906908064971995548,382808939890933947,13596858429770251760,16950970318085743036,1980382875058117563,52666586534820780]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_50 : List (List Nat) := [[w349,w8,w23,w227,w21,w18],[w8,w23,w227,w21,w18,w315],[w243,w8,w23,w227,w21],[w243,w8,w23,w21],[w8,w23,w257,w18,w234],[w351,w8,w230,w21,w18],[w8,w230,w23,w68,w21,w18],[w263,w8,w23,w68,w21,w18],[w22,w8,w23,w18,w234],[w8,w23,w598,w21,w18],[w67,w8,w23,w63,w21,w234],[w67,w8,w23,w21,w18,w407],[w67,w8,w23,w368,w21,w18],[w8,w23,w368,w21,w18],[w67,w8,w230,w23,w21,w18],[w67,w8,w230,w21,w18,w234],[w67,w8,w230,w21,w18],[w263,w67,w8,w23,w21,w18],[w67,w363,w8,w21,w18,w234],[w549,w8,w23,w21,w18,w234],[w8,w230,w23,w21,w33,w18],[w263,w8,w23,w21,w33,w18],[w8,w23,w21,w326,w18],[w408,w8,w23,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_50 : LevelN true s17_T 5 s17_d_5_50 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 232 [17415906895271672753,12809327283138247440,13526478775603277835,13239377503403960251,12953442948241816507,13496230334651216305,1115568062309825403,8917403324971232764,16089030210673554399,12962621396893323075,8718881912777718471,4467508947264207995,17389488863323126533,16094244365748100157,14114275852401112930,5904874280758951415,4899932112846111711,16089852797800805387,1954011677363926723,7124426239704296219,4465815869413438155,11258420432243510444,16136663249378861035,4467306589019044547,18355427296210000709,8952578552793918448,10754023853792616219,8929489189736854495,18157348481466097531,8895729442058382508,12442567526667444091,12658752403576017887,13165112067109026507,3310632070482963953,17662911546796583991,4463844377962191677,13538097246405648329,16495307864105369076,14212780274896293552]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_51 : List (List Nat) := [[w8,w230,w23,w405,w21,w18],[w404,w8,w230,w23,w21,w18],[w8,w230,w23,w21,w293,w18],[w311,w8,w230,w23,w21,w18],[w243,w8,w230,w23,w21],[w176,w8,w3,w18,w48,w234],[w176,w8,w227,w21,w18,w234],[w176,w8,w227,w21,w18],[w54,w373,w8,w227,w21,w18],[w54,w374,w8,w227,w21,w18],[w54,w8,w599,w21,w18,w234],[w176,w8,w439,w21,w18,w234],[w176,w8,w439,w21,w18],[w54,w176,w8,w18,w48,w234],[w54,w8,w18,w48,w234],[w54,w600,w8,w21,w18,w234],[w54,w601,w8,w21,w18,w234],[w54,w600,w8,w439,w21,w18],[w54,w602,w8,w439,w21,w18],[w8,w227,w3,w21,w18,w258],[w8,w227,w3,w18,w258],[w603,w8,w227,w3,w21,w18],[w373,w8,w3,w348,w21,w18],[w243,w373,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_51 : LevelN true s17_T 5 s17_d_5_51 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 158 [12401783341867851643,7196500541968536543,16103734538990698928,13237156685262221923,12880593018635948273,12710248096214468539,4465234126411968993,17023034534881648636,13526477728399432475,12759179140904520631,1226619428556353536,13843779384663342203,15266929868377243135,17301452080474161592,845480249513778493,3317415559494234048,4463153267580339204,11010408143943622573,16103633219870777211,13315417031545950866,11213844185234619895,17095092137110829851,1143138049402571899,1980]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_52 : List (List Nat) := [[w8,w230,w3,w348,w21,w18],[w281,w8,w227,w3,w21,w18],[w281,w8,w227,w3,w18],[w8,w227,w3,w582,w21,w18],[w8,w227,w3,w21,w465,w18],[w8,w227,w3,w252,w21,w18],[w8,w227,w3,w252,w21],[w349,w374,w8,w3,w21,w18],[w349,w8,w230,w3,w21,w18],[w8,w227,w3,w21,w477,w18],[w8,w604,w227,w3,w21,w18],[w243,w374,w8,w3,w21,w18],[w392,w8,w227,w3,w21,w18],[w524,w8,w227,w3,w21,w18],[w8,w230,w3,w21,w18,w315],[w8,w283,w227,w3,w21,w18],[w605,w8,w227,w3,w21,w18],[w424,w243,w8,w3,w21,w18],[w8,w227,w3,w405,w21,w18],[w404,w8,w227,w3,w21,w18],[w8,w285,w227,w3,w21,w18],[w434,w8,w227,w3,w21,w18],[w243,w8,w285,w3,w21,w18],[w243,w434,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_52 : LevelN true s17_T 5 s17_d_5_52 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 136 [17369170880646327323,11074883508747581501,13478778839722320607,12754681991723463647,4463552878515829689,13527419365924846500,17500912587078034399,13421817311899237882,17574136168330431995,16135621182710564925,11834881180215784163,17977121195997335163,18154818863818821181,13335424268007200829,16076444507049799703,13239379137039676899,1953385958154023351,8870889870117551024,8863560996474273264,4466372035718353343,9096692572450921326,271306400061776863]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_53 : List (List Nat) := [[w243,w8,w3,w21,w435,w18],[w404,w8,w3,w21,w261,w18],[w413,w8,w3,w21,w261,w18],[w414,w8,w3,w21,w261,w18],[w0,w6,w8,w41,w227,w21],[w0,w6,w41,w82,w21,w234],[w34,w0,w6,w41,w21,w234],[w0,w6,w41,w227,w3,w21],[w0,w6,w41,w227,w21],[w237,w0,w6,w41,w3,w21],[w13,w0,w8,w41,w227,w21],[w7,w0,w41,w227,w3,w21],[w237,w7,w0,w41,w3,w21],[w0,w41,w17,w3,w21,w234],[w0,w41,w17,w21,w234],[w0,w41,w227,w3,w21,w45],[w237,w0,w41,w3,w21,w45],[w0,w41,w219,w3,w21,w234],[w53,w0,w41,w227,w3,w21],[w237,w53,w0,w41,w3,w21],[w0,w606,w8,w41,w227,w21],[w607,w0,w8,w41,w227,w21],[w111,w0,w41,w3,w21,w234],[w0,w8,w41,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_53 : LevelN true s17_T 5 s17_d_5_53 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 103 [10719656845901691833,16093441604575950094,14583745302163748963,8028647816223009011,4373263277169559984,10055196662378513039,8768661565321460872,10396197279139076924,16459436928496427999,18222654525447751344,18006481590638337597,7740249459385953853,11173399750063832560,4464017806371262012,63596917525924879]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_54 : List (List Nat) := [[w0,w64,w41,w3,w21,w234],[w0,w8,w328,w3,w21,w234],[w0,w224,w41,w3,w21,w234],[w34,w0,w8,w41,w227,w21],[w0,w6,w16,w82,w21,w234],[w0,w6,w16,w227,w21],[w0,w16,w8,w17,w21,w234],[w0,w16,w17,w3,w21,w234],[w0,w16,w17,w21,w234],[w0,w16,w227,w3,w21,w45],[w237,w0,w16,w3,w21,w45],[w0,w16,w3,w24,w21,w234],[w0,w16,w8,w82,w227,w21],[w53,w0,w3,w182,w21,w234],[w72,w0,w3,w21,w45,w234],[w72,w0,w8,w227,w21],[w0,w8,w178,w227,w21,w45],[w53,w0,w8,w178,w227,w21],[w0,w64,w8,w178,w21,w234],[w0,w6,w55,w8,w227,w21],[w0,w55,w8,w227,w3,w21],[w0,w55,w8,w227,w21],[w237,w0,w55,w8,w3,w21],[w46,w6,w8,w2,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_54 : LevelN true s17_T 5 s17_d_5_54 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 130 [17434524206323686134,16084871649663852349,8591859776255983297,16109376768494485640,4930111957056221939,16091148094690939359,17506581986844472819,3743580922773991229,12948888298393277451,9378949324209074128,10055205488468473720,7871024677902471647,10321672600487714715,14140015430450518893,12952761331389238707,16085973021733297661,16108564375039888033,1423445927267651553,3878063]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_55 : List (List Nat) := [[w0,w6,w8,w56,w21,w234],[w46,w60,w0,w8,w21,w234],[w75,w567,w8,w3,w21,w234],[w75,w0,w8,w227,w21],[w46,w84,w0,w8,w3,w234],[w46,w0,w8,w17,w227,w21],[w237,w46,w0,w8,w17,w21],[w0,w8,w17,w242,w21,w234],[w46,w0,w17,w24,w21,w234],[w46,w0,w8,w238,w17,w21],[w239,w46,w0,w8,w17,w21],[w35,w0,w8,w21,w551,w234],[w46,w267,w0,w8,w3,w21],[w46,w0,w8,w219,w227,w21],[w0,w3,w451,w24,w21,w234],[w46,w3,w24,w211,w21,w234],[w46,w213,w3,w24,w21,w234],[w46,w0,w3,w452,w24,w21],[w46,w111,w0,w8,w227,w21],[w111,w244,w0,w3,w21,w234],[w46,w111,w214,w3,w21,w234],[w46,w342,w111,w3,w21,w234],[w46,w111,w0,w227,w21],[w46,w0,w224,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_55 : LevelN true s17_T 5 s17_d_5_55 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 121 [8613171799788686091,10068392870987030411,11402538884978805693,16419952657733710815,15122813459722354170,17572942785420325038,4464461273194426554,4466976956585210527,16109162527503540063,2806370646659822049,15834442962900552497,16280719309047697648,17709198000080763707,4463996914860252249,16109641790238482383,1241688167438073587,16086283654860752322,2157606932721890271,17572829451201024350,4780977]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_56 : List (List Nat) := [[w453,w8,w41,w3,w21,w234],[w71,w8,w41,w3,w21,w234],[w6,w16,w41,w3,w21,w234],[w7,w16,w41,w3,w21,w234],[w16,w41,w3,w21,w45,w234],[w53,w16,w41,w3,w21,w234],[w16,w8,w41,w227,w3,w21],[w237,w16,w8,w41,w3,w21],[w72,w8,w41,w3,w21,w234],[w72,w41,w3,w21,w234],[w6,w8,w41,w178,w21,w234],[w6,w41,w178,w21,w234],[w13,w8,w41,w178,w21,w234],[w41,w178,w3,w21,w45,w234],[w53,w41,w178,w3,w21,w234],[w75,w8,w41,w3,w21,w234],[w606,w8,w41,w178,w21,w234],[w607,w8,w41,w178,w21,w234],[w8,w41,w178,w21,w93,w234],[w61,w8,w41,w178,w21,w234],[w8,w41,w178,w227,w3,w21],[w8,w41,w178,w227,w21],[w237,w8,w41,w178,w3,w21],[w46,w6,w41,w12,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_56 : LevelN true s17_T 5 s17_d_5_56 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 102 [6918900878696771723,5617217487093234447,1174874075025402144,12899680544053129627,10051189778344731080,10684335917575233469,17919983178773676041,10043112863374856112,17871655038427268319,11169121668222896592,16108021603664510875,15849861297974383620,10709398942815112688,2191347596070795]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_57 : List (List Nat) := [[w46,w7,w6,w41,w21,w234],[w46,w6,w8,w41,w227,w21],[w46,w6,w41,w608,w21,w234],[w46,w609,w6,w41,w21,w234],[w46,w6,w41,w82,w21,w234],[w46,w34,w6,w41,w21,w234],[w46,w6,w41,w227,w3,w21],[w46,w6,w41,w227,w21],[w237,w46,w6,w41,w3,w21],[w8,w41,w3,w56,w21,w234],[w46,w606,w8,w12,w21,w234],[w46,w13,w609,w8,w21,w234],[w46,w13,w8,w41,w227,w21],[w177,w8,w41,w3,w21,w234],[w7,w177,w41,w3,w21,w234],[w46,w7,w606,w41,w21,w234],[w46,w607,w7,w41,w21,w234],[w46,w7,w41,w227,w3,w21],[w237,w46,w7,w41,w3,w21],[w46,w109,w41,w3,w45,w234],[w46,w8,w41,w17,w21,w234],[w46,w35,w8,w41,w21,w234],[w41,w3,w21,w551,w45,w234],[w46,w41,w17,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_57 : LevelN true s17_T 5 s17_d_5_57 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 73 [12755565497101714655,5618182281959067128,5549806158419543712,17564233107852738671,17566224105359752368,1124559037322201878,17856214929847111163,7188810118599794765,351175552668814837,6345002000462182843,1005464136004423152,1504079890254240636,1134064]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_58 : List (List Nat) := [[w46,w41,w17,w21,w234],[w46,w41,w227,w3,w21,w45],[w237,w46,w41,w3,w21,w45],[w46,w53,w31,w41,w3,w234],[w53,w41,w3,w21,w551,w234],[w46,w41,w219,w3,w21,w234],[w46,w53,w41,w227,w3,w21],[w237,w46,w53,w41,w3,w21],[w378,w8,w41,w3,w21,w234],[w46,w606,w8,w608,w21,w234],[w46,w606,w8,w41,w227,w21],[w46,w34,w606,w8,w21,w234],[w46,w606,w8,w227,w21],[w46,w607,w609,w8,w21,w234],[w46,w607,w8,w41,w227,w21],[w46,w8,w41,w202,w21,w234],[w46,w203,w8,w41,w21,w234],[w8,w41,w260,w3,w21,w234],[w46,w41,w3,w24,w21,w234],[w46,w111,w41,w3,w21,w234],[w46,w8,w3,w355,w21,w234],[w46,w244,w8,w3,w21,w234],[w46,w8,w41,w82,w227,w21],[w46,w64,w41,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_58 : LevelN true s17_T 5 s17_d_5_58 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 90 [1004554165564755444,1503975011408732028,16109668050765172212,1246918321506218004,317956705108825311,1504026688583374047,5616506694954031880,8969767222343859345,10470290657384271420,5617189143402972383,16109570322755542945,1135274302519667476,16090465701412542804,17785082104188369684,95387725]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_59 : List (List Nat) := [[w46,w36,w41,w3,w21,w234],[w46,w8,w328,w3,w21,w234],[w274,w8,w41,w3,w21,w234],[w46,w41,w135,w3,w21,w234],[w46,w224,w41,w3,w21,w234],[w46,w8,w418,w3,w21,w234],[w46,w236,w8,w3,w21,w234],[w46,w34,w8,w41,w227,w21],[w55,w16,w8,w3,w21,w234],[w46,w453,w8,w74,w21,w234],[w46,w453,w16,w8,w227,w21],[w46,w453,w8,w227,w21],[w46,w6,w16,w74,w21,w234],[w237,w46,w16,w8,w74,w21],[w75,w16,w8,w3,w21,w234],[w46,w610,w71,w8,w21,w234],[w46,w610,w16,w8,w227,w21],[w46,w71,w6,w16,w21,w234],[w237,w46,w71,w16,w8,w21],[w46,w13,w71,w8,w21,w234],[w46,w34,w71,w8,w21,w234],[w237,w46,w71,w8,w21],[w16,w397,w8,w3,w21,w234],[w46,w109,w16,w3,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_59 : LevelN true s17_T 5 s17_d_5_59 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 73 [13620256607718989670,6851346559868919559,17923786515030077471,15803171633160838968,2656978791950263519,4385377610783316977,5618172234620959548,17664489114322721586,5930675225881428557,351193854300339260,13375048493759258368,1005851787058347453,27670244675124056]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_60 : List (List Nat) := [[w46,w16,w8,w611,w21,w234],[w46,w16,w8,w612,w21,w234],[w46,w53,w31,w16,w3,w234],[w46,w6,w16,w12,w21,w234],[w46,w7,w6,w16,w21,w234],[w46,w6,w16,w8,w227,w21],[w6,w55,w16,w3,w21,w234],[w46,w6,w16,w82,w21,w234],[w46,w34,w6,w16,w21,w234],[w46,w6,w16,w227,w3,w21],[w46,w6,w16,w227,w21],[w237,w46,w6,w16,w3,w21],[w46,w13,w16,w8,w227,w21],[w46,w7,w16,w227,w3,w21],[w237,w46,w7,w16,w3,w21],[w46,w16,w8,w17,w21,w234],[w46,w35,w16,w8,w21,w234],[w46,w16,w17,w3,w21,w234],[w46,w16,w17,w21,w234],[w46,w16,w227,w3,w21,w45],[w237,w46,w16,w3,w21,w45],[w46,w16,w219,w3,w21,w234],[w46,w53,w16,w227,w3,w21],[w237,w46,w53,w16,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_60 : LevelN true s17_T 5 s17_d_5_60 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 66 [16073995746615287563,9389432535869800708,16175964825112723935,13908486999032090096,5616055240685021939,17343930470796345426,2657020760945593629,17358212503821410123,16306968160580410653,2657020760945775071,5616184783143771647,68774916355]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_61 : List (List Nat) := [[w16,w8,w260,w3,w21,w234],[w46,w8,w3,w451,w21,w234],[w46,w265,w8,w3,w21,w234],[w46,w16,w3,w24,w21,w234],[w46,w111,w16,w3,w21,w234],[w46,w16,w8,w82,w227,w21],[w46,w613,w8,w3,w21,w234],[w46,w16,w64,w3,w21,w234],[w46,w36,w16,w3,w21,w234],[w274,w16,w8,w3,w21,w234],[w46,w8,w614,w3,w21,w234],[w46,w417,w8,w3,w21,w234],[w46,w16,w135,w3,w21,w234],[w46,w224,w16,w3,w21,w234],[w46,w34,w16,w8,w227,w21],[w46,w615,w6,w8,w21,w234],[w46,w181,w6,w8,w21,w234],[w46,w6,w8,w616,w21],[w46,w180,w8,w227,w21],[w46,w6,w8,w182,w21,w234],[w46,w3,w182,w21,w45,w234],[w46,w53,w3,w182,w21,w234],[w46,w72,w3,w21,w45,w234],[w46,w53,w72,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_61 : LevelN true s17_T 5 s17_d_5_61 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 67 [798067287140588291,17318944976165376339,17387586658158719821,16103468617217024845,17677558678150838564,17668992515960693581,8970059954799403853,14393814169379941948,13821559572166364663,3809819918416956925,8]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_62 : List (List Nat) := [[w46,w72,w8,w227,w21],[w46,w8,w178,w227,w21,w45],[w46,w53,w8,w178,w227,w21],[w46,w64,w8,w178,w21,w234],[w46,w6,w55,w8,w227,w21],[w46,w55,w8,w227,w3,w21],[w46,w55,w8,w227,w21],[w237,w46,w55,w8,w3,w21],[w46,w177,w6,w8,w21,w234],[w46,w6,w8,w227,w21,w59],[w46,w6,w8,w56,w21,w234],[w46,w60,w6,w8,w21,w234],[w46,w60,w8,w21,w234],[w46,w6,w8,w554,w21],[w46,w6,w8,w227,w21,w45],[w46,w53,w6,w8,w227,w21],[w46,w6,w8,w260,w21,w234],[w46,w6,w8,w24,w21,w234],[w46,w274,w6,w8,w21,w234],[w46,w6,w8,w192,w21,w234],[w46,w6,w8,w135,w21,w234],[w46,w6,w8,w333,w21],[w46,w6,w8,w227,w348,w21],[w46,w6,w227,w348,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_62 : LevelN true s17_T 5 s17_d_5_62 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 112 [16082439999849171120,4362683047215674372,3809890588373333615,13670453328896447736,351170037974097816,17885166154225098230,2159235090221924429,4390479662212463838,8952050285317829568,11169206480560840508,8908205810605887899,795888423659338768,3809900415520589760,5619371792016671002,18231942676733787266,15839406242276872781,997489995615889357]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_63 : List (List Nat) := [[w46,w349,w6,w8,w227,w21],[w46,w349,w6,w227,w21],[w46,w6,w8,w227,w21,w315],[w75,w8,w3,w21,w551,w234],[w46,w75,w8,w227,w21],[w75,w453,w8,w3,w21,w234],[w75,w8,w3,w617,w21,w234],[w75,w370,w8,w3,w21,w234],[w75,w371,w8,w3,w21,w234],[w75,w8,w227,w21,w234],[w75,w8,w227,w21],[w46,w13,w177,w8,w21,w234],[w46,w7,w60,w8,w21,w234],[w46,w177,w8,w227,w3,w21],[w237,w46,w177,w8,w3,w21],[w46,w84,w8,w3,w45,w234],[w46,w84,w8,w3,w234],[w46,w109,w8,w17,w45,w234],[w46,w109,w8,w3,w266,w45],[w46,w53,w8,w227,w3,w45],[w237,w46,w53,w8,w3,w45],[w46,w8,w238,w3,w21,w45],[w46,w8,w17,w227,w21,w45],[w237,w46,w8,w17,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_63 : LevelN true s17_T 5 s17_d_5_63 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 110 [8997544374750098655,554760568366423420,15787869629687778768,351152131247256799,13658218701010106551,17294131239070511243,15614239247695823437,855083440428275901,16379020884760824638,15986602065464647051,5619845550925810653,5616184246609506547,17531933966958125040,14465865803063379167,15790831945443233209,214239]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_64 : List (List Nat) := [[w46,w8,w242,w3,w21,w234],[w46,w8,w17,w227,w21],[w237,w46,w8,w17,w21],[w46,w17,w24,w21,w45,w234],[w46,w8,w238,w17,w21,w45],[w239,w46,w8,w17,w21,w45],[w46,w8,w17,w21,w266],[w390,w46,w8,w17,w21],[w46,w8,w17,w242,w21,w234],[w46,w8,w17,w24,w21,w234],[w46,w17,w24,w21,w234],[w46,w8,w238,w17,w21],[w239,w46,w8,w17,w21],[w46,w35,w8,w21,w266,w234],[w46,w35,w8,w21,w266],[w390,w46,w35,w8,w21],[w46,w35,w8,w21,w551,w234],[w46,w35,w370,w8,w21,w234],[w46,w35,w371,w8,w21,w234],[w46,w227,w3,w348,w21,w45],[w46,w349,w227,w3,w21,w45],[w46,w267,w8,w3,w21,w45],[w46,w267,w8,w3,w21],[w380,w46,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_64 : LevelN true s17_T 5 s17_d_5_64 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 141 [16069210656957471060,3316408386581297700,11028993391151091419,18096834468096564187,4962840189043138682,10444380370392447170,12818612174136916239,16135585977007472061,17355624972099191316,820866734215912336,1504162216343875808,2161082703625211380,15834053194215554045,17659985637332036622,14825207518705214029,4677486143825784392,4962704946685582350,17997022788121901319,17957223479063155789,3809792130218139165,1269060806033131978,36059]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_65 : List (List Nat) := [[w380,w46,w8,w3,w21],[w46,w53,w8,w219,w227,w21],[w46,w8,w459,w3,w21,w234],[w46,w8,w219,w227,w21],[w46,w53,w378,w8,w3,w234],[w46,w53,w84,w8,w3,w234],[w46,w53,w227,w3,w348,w21],[w46,w53,w349,w227,w3,w21],[w46,w53,w8,w227,w3,w315],[w46,w286,w8,w3,w21,w234],[w46,w426,w8,w3,w21,w234],[w46,w8,w403,w260,w3,w21],[w46,w8,w260,w227,w21],[w46,w8,w3,w452,w24,w21],[w46,w3,w24,w355,w21,w234],[w46,w3,w451,w24,w21,w234],[w46,w3,w452,w24,w21],[w46,w111,w8,w227,w21],[w46,w111,w244,w3,w21,w234],[w46,w265,w111,w3,w21,w234],[w46,w111,w227,w21],[w46,w8,w82,w227,w348,w21],[w46,w349,w8,w82,w227,w21],[w46,w8,w82,w227,w315]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_65 : LevelN true s17_T 5 s17_d_5_65 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 171 [17889668919649088233,15817853485306577229,2170099163386151535,17355497961478541531,3503160165059892301,3199308652773774559,14633566609206329644,3192132171277225460,12880916019371962700,10093342009782427897,15789987479158511887,4962697516651138544,14145238277871128054,16073783099422257419,14705624270093810964,17757427354926534133,16451083486101246386,5617345482447774044,6635295358096093189,2187646943574906079,16079343762502721009,1014529133861258068,5617489427460054971,14863250629882236005,2253170978205733577,75918234847]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_66 : List (List Nat) := [[w46,w8,w618,w3,w21,w234],[w46,w619,w8,w3,w21,w234],[w46,w274,w8,w227,w21],[w46,w224,w8,w227,w21],[w46,w281,w8,w227,w3,w21],[w287,w8,w227,w3,w21],[w46,w8,w227,w3,w21,w465],[w46,w392,w8,w227,w3,w21],[w46,w524,w8,w227,w3,w21],[w0,w6,w8,w183,w227,w21],[w0,w8,w620,w183,w227,w21],[w0,w183,w227,w3,w348,w21],[w349,w0,w183,w227,w3,w21],[w184,w0,w227,w3,w348,w21],[w0,w6,w8,w185,w227,w21],[w186,w0,w6,w8,w227,w59],[w186,w0,w6,w227,w348,w21],[w349,w186,w0,w6,w227,w21],[w186,w0,w8,w238,w17,w21],[w621,w0,w8,w227,w3,w21],[w281,w186,w0,w8,w227,w3],[w622,w0,w8,w227,w3,w21],[w461,w249,w0,w8,w3,w234],[w249,w0,w8,w2,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_66 : LevelN true s17_T 5 s17_d_5_66 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 95 [4849805869025561361,5618435747776015755,166053849642769235,17741051059607254239,2152106123158675784,14635534909959113649,15867553338354884505,15678241927191310589,15968808922729762301,3109469503215491841,1043445859135527696,14435408270788901805,146569807470067]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_67 : List (List Nat) := [[w461,w0,w6,w8,w227,w21],[w249,w0,w8,w3,w462,w234],[w0,w6,w8,w227,w21,w462],[w226,w249,w0,w8,w227,w21],[w226,w60,w0,w8,w21,w234],[w60,w0,w8,w21,w59,w234],[w0,w6,w8,w359,w59,w234],[w0,w6,w8,w343,w21,w234],[w344,w0,w6,w8,w21,w59],[w8,w193,w3,w59,w234],[w623,w0,w8,w3,w59,w234],[w0,w109,w8,w17,w59,w234],[w0,w109,w8,w3,w345,w59],[w0,w64,w8,w17,w21,w234],[w0,w64,w8,w3,w21,w345],[w624,w0,w8,w21,w234],[w34,w0,w8,w21,w345],[w344,w0,w8,w3,w21,w59],[w625,w6,w8,w227,w21],[w626,w6,w8,w227,w21],[w53,w249,w0,w8,w227],[w249,w0,w8,w227,w331,w21],[w332,w249,w0,w8,w227,w21],[w249,w0,w8,w227,w348,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_67 : LevelN true s17_T 5 s17_d_5_67 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 93 [3928632010787787712,18165643888793572575,3665786812700614652,3310808736777340336,16081212856246508595,17600837149731587890,3010993759958876973,4358212433490279547,17382624059288903726,17428667920962790733,2157705042895888150,10677467733015691903,13979121]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_68 : List (List Nat) := [[w349,w249,w0,w8,w227,w21],[w627,w60,w0,w8,w21,w234],[w353,w60,w0,w8,w21,w234],[w6,w8,w193,w227,w21],[w194,w6,w8,w227,w21],[w84,w0,w6,w3,w45,w234],[w0,w6,w109,w17,w45,w234],[w0,w6,w109,w227,w45],[w0,w6,w109,w3,w266,w45],[w0,w6,w109,w227,w348,w21],[w0,w6,w8,w231,w21,w234],[w0,w6,w8,w333,w21,w45],[w0,w6,w8,w238,w21,w45],[w0,w6,w8,w492,w21,w45],[w35,w0,w6,w8,w21,w266],[w0,w6,w227,w348,w21,w45],[w349,w0,w6,w227,w21,w45],[w267,w0,w6,w8,w21,w45],[w267,w0,w6,w8,w21],[w53,w0,w6,w227,w348,w21],[w78,w373,w8,w3,w21,w234],[w584,w78,w8,w3,w21,w234],[w78,w6,w8,w227,w21,w234],[w78,w6,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_68 : LevelN true s17_T 5 s17_d_5_68 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 96 [7268798038927531911,3311755592650950672,1226018008220762293,12953394590524728543,7268532411365924355,17466330643568058114,16084128831260014157,12683738286485127524,2369037873267391621,9394772845162454824,17575469371583220162,9361233796384412973,5616517729291232479,140828534]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_69 : List (List Nat) := [[w83,w6,w8,w227,w21],[w0,w6,w8,w227,w191,w21],[w0,w8,w17,w191,w21,w234],[w0,w8,w227,w191,w21,w234],[w0,w8,w227,w191,w21],[w0,w8,w3,w628,w191,w21],[w629,w0,w8,w3,w191,w21],[w31,w0,w6,w227,w348,w21],[w349,w31,w0,w6,w227,w21],[w0,w6,w8,w522,w227,w21],[w0,w6,w8,w227,w21,w435],[w356,w0,w8,w227,w21],[w281,w0,w6,w8,w227,w21],[w463,w6,w8,w227,w21],[w464,w6,w8,w227,w21],[w0,w6,w8,w227,w21,w465],[w357,w0,w8,w227,w21],[w524,w0,w6,w8,w227,w21],[w630,w6,w8,w227,w21],[w631,w6,w8,w227,w21],[w0,w6,w8,w632,w227,w21],[w0,w3,w77,w45,w234],[w468,w0,w17,w21,w45,w234],[w0,w238,w17,w12,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_69 : LevelN true s17_T 5 s17_d_5_69 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 167 [8105489897950821436,4587802123598504066,506387832603549182,8434979964338584334,13431105915794640375,16078555283917692706,1045412891983739748,8702729030464303164,3313483641865602952,5617507019398495526,16084093637080964966,5620430503531494740,4289930768034162902,5617030813377586399,9868879867509488870,4251686455087188092,10175003112849373058,16251239838404555038,16725833004167186561,18403079351562199203,1679279044792420173,2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_70 : List (List Nat) := [[w239,w0,w17,w12,w21,w45],[w0,w17,w359,w45,w234],[w633,w0,w3,w45,w234],[w0,w3,w359,w266,w45],[w0,w216,w3,w77,w21,w234],[w196,w8,w41,w3,w21,w234],[w196,w578,w8,w3,w21,w234],[w196,w8,w3,w21,w634,w234],[w196,w370,w8,w3,w21,w234],[w196,w371,w8,w3,w21,w234],[w197,w8,w17,w21,w234],[w197,w8,w3,w21,w266],[w8,w3,w25,w45,w234],[w549,w8,w3,w21,w25,w234],[w20,w8,w3,w21,w25,w234],[w8,w23,w21,w25,w234],[w8,w3,w21,w471,w25],[w635,w8,w3,w21,w25],[w14,w8,w17,w21,w234],[w14,w8,w219,w21,w234],[w53,w0,w8,w227,w235],[w312,w0,w8,w227,w235,w21],[w636,w0,w8,w227,w235,w21],[w0,w373,w8,w227,w235,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_70 : LevelN true s17_T 5 s17_d_5_70 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 161 [837672077535376607,3679054215117070080,12379199906090979338,5606352478225373722,17582123332253109700,10707605284502648653,5783876323992683526,8421545820471443461,17614949575932773382,16841568128787085069,16481979417928252339,249069074376145330,1689377629872813854,15067797366253009025,9749714263038038968,1906393842712545313,9809340600971382258]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_71 : List (List Nat) := [[w374,w0,w8,w227,w235,w21],[w0,w8,w17,w375,w21,w45],[w0,w8,w3,w628,w21,w45],[w53,w0,w3,w191,w45,w234],[w0,w8,w227,w191,w21,w45],[w0,w8,w3,w191,w21,w266],[w390,w0,w8,w3,w191,w21],[w53,w13,w0,w17,w45,w234],[w53,w13,w0,w227,w45],[w53,w13,w0,w3,w266,w45],[w13,w0,w8,w238,w21,w45],[w13,w0,w8,w238,w21],[w13,w0,w373,w227,w21,w45],[w13,w374,w0,w227,w21,w45],[w13,w267,w0,w8,w21,w45],[w0,w3,w191,w21,w201,w234],[w207,w0,w3,w191,w21,w234],[w0,w17,w191,w21,w45,w234],[w0,w227,w191,w21,w45,w234],[w0,w227,w191,w21,w45],[w0,w3,w628,w191,w21,w45],[w629,w0,w3,w191,w21,w45],[w0,w3,w191,w21,w266,w45],[w390,w0,w3,w191,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_71 : LevelN true s17_T 5 s17_d_5_71 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 103 [6589362692104746207,5616260649451242930,12949828384516792311,13431105914989334005,16081792676259832506,9574630815222927344,15837167546020129778,14689568873157214763,9223898809422195672,598407246219928799,18248383714707394034,17294053914528733261,1254338213114234957,9574385684048639247,17820164145732406775,13589697610851452127,11283854610139504540]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_72 : List (List Nat) := [[w13,w200,w3,w21,w201,w234],[w13,w200,w0,w17,w21,w234],[w13,w200,w0,w227,w21,w45],[w0,w3,w478,w21,w45,w234],[w13,w0,w17,w21,w201,w234],[w13,w0,w202,w21,w45,w234],[w13,w0,w227,w21,w45,w201],[w13,w0,w3,w21,w266,w201],[w13,w0,w3,w21,w45,w637],[w450,w0,w3,w21,w45,w234],[w13,w0,w205,w21,w45,w234],[w13,w0,w3,w21,w45,w638],[w206,w13,w0,w17,w21,w234],[w206,w13,w0,w227,w21,w45],[w13,w207,w0,w17,w21,w234],[w13,w207,w0,w227,w21,w45],[w13,w207,w0,w3,w21,w266],[w13,w0,w238,w17,w21,w45],[w13,w0,w238,w21,w45,w234],[w13,w0,w238,w21,w45],[w239,w13,w0,w17,w21,w45],[w13,w639,w0,w21,w45,w234],[w13,w0,w17,w21,w266,w45],[w390,w13,w0,w17,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_72 : LevelN true s17_T 5 s17_d_5_72 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 65 [18123856714401481951,5617604488591465467,18428633253109096264,6583132316444252237,3352050030847296735,16420115780135257311,16072758066687429115,6363006370745679748,13949019176928580831,5835471686841842729,16139767230820048828,10727552291189084308,413137906701159363]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_73 : List (List Nat) := [[w13,w312,w0,w227,w21,w45],[w13,w636,w0,w227,w21,w45],[w13,w0,w238,w227,w21,w45],[w640,w13,w0,w227,w21,w45],[w13,w267,w0,w21,w45],[w13,w0,w238,w21,w266,w45],[w53,w13,w374,w0,w227,w21],[w53,w111,w0,w227,w21],[w53,w13,w0,w216,w227,w21],[w53,w13,w217,w0,w227,w21],[w53,w13,w0,w641,w227,w21],[w53,w13,w312,w0,w227,w21],[w53,w13,w636,w0,w227,w21],[w13,w0,w8,w452,w21],[w13,w0,w452,w24,w21],[w642,w13,w0,w24,w21],[w0,w308,w8,w227,w21],[w13,w0,w8,w532,w227,w21],[w13,w0,w8,w227,w21,w293],[w481,w0,w8,w227,w21],[w13,w0,w8,w534,w227,w21],[w13,w0,w8,w227,w21,w474],[w13,w0,w8,w227,w21,w258],[w13,w0,w8,w227,w21,w477]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_73 : LevelN true s17_T 5 s17_d_5_73 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 162 [402191595777332447,5616225769728939231,16843702040136760457,13898346515261836786,2453661687339403723,4294549428717905119,1421115734367982172,17463898984659673403,2594600847311808845,3157217786149508319,14566255074792319938,13884802221210321080,13886200612913979944,10039963897592590889,17372479606932758408,16811359253039106381,16071296982864917727,12398734646056592788,17768072435611894461,8421584470584510797,16139016491178592969,4262989080303729780,18148790576621084448,14413]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_74 : List (List Nat) := [[w643,w0,w8,w227,w21],[w13,w0,w8,w283,w227,w21],[w78,w8,w367,w3,w21,w234],[w84,w8,w193,w3,w234],[w8,w193,w17,w21,w234],[w8,w193,w3,w21,w266],[w8,w193,w227,w3,w348,w21],[w374,w8,w193,w227,w3,w21],[w194,w84,w0,w8,w3,w234],[w194,w84,w8,w3,w45,w234],[w194,w84,w8,w3,w234],[w194,w109,w8,w17,w45,w234],[w194,w109,w8,w3,w266,w45],[w194,w8,w17,w21,w234],[w84,w0,w8,w17,w21,w234],[w84,w0,w8,w3,w21,w266],[w0,w109,w8,w17,w21,w266],[w0,w8,w17,w343,w21,w234],[w0,w109,w8,w238,w17,w21],[w84,w0,w109,w8,w17,w234],[w84,w0,w109,w8,w3,w266],[w84,w0,w370,w3,w45,w234],[w84,w0,w8,w17,w3,w234],[w84,w0,w8,w17,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_74 : LevelN true s17_T 5 s17_d_5_74 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 75 [16145425039951521553,14465866632432316481,17843063386365382136,5438643189025086029,12982274576097415392,815419421998581430,13165152343508858079,16079457121169124848,13557966690675716260,17377787808330342155,17772575608458529357,37125847629]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_75 : List (List Nat) := [[w35,w84,w0,w8,w234],[w84,w0,w8,w227,w3,w45],[w237,w84,w0,w8,w3,w45],[w84,w0,w8,w3,w266,w234],[w84,w0,w8,w3,w266],[w390,w84,w0,w8,w3],[w644,w84,w0,w8,w3,w234],[w84,w645,w0,w8,w3,w234],[w85,w84,w0,w8,w3,w234],[w84,w0,w484,w8,w3,w234],[w646,w84,w0,w8,w3,w234],[w84,w0,w647,w8,w3,w234],[w84,w316,w0,w8,w3,w234],[w84,w0,w8,w227,w3,w234],[w84,w0,w8,w227,w3],[w237,w84,w0,w8,w3],[w0,w109,w8,w238,w3,w45],[w0,w109,w8,w17,w227,w45],[w237,w0,w109,w8,w17,w45],[w0,w109,w370,w17,w45,w234],[w0,w109,w8,w238,w17,w45],[w239,w0,w109,w8,w17,w45],[w374,w0,w109,w227,w3,w45],[w267,w0,w109,w8,w3,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_75 : LevelN true s17_T 5 s17_d_5_75 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 49 [5617295913565156320,16116779914075889562,16265398717335406244,16130290728764591602,16883414596782591652,5616228763605798971,932344413708148554,17844633271215961311,11880244363593201229,5618703290442927608,53062]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_76 : List (List Nat) := [[w380,w0,w109,w8,w3,w45],[w84,w0,w17,w21,w234],[w84,w0,w3,w21,w266],[w0,w17,w343,w21,w45,w234],[w0,w109,w238,w17,w21,w45],[w0,w8,w648,w227,w3,w21],[w0,w8,w649,w227,w3,w21],[w0,w109,w522,w227,w3,w21],[w0,w109,w8,w227,w3,w435],[w0,w8,w650,w227,w3,w21],[w0,w109,w8,w227,w3,w474],[w651,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w486,w21],[w87,w8,w3,w21,w234],[w200,w8,w227,w3,w21,w201],[w237,w200,w8,w3,w21,w201],[w200,w0,w8,w17,w227,w21],[w237,w200,w0,w8,w17,w21],[w200,w0,w8,w238,w17,w21],[w239,w200,w0,w8,w17,w21],[w267,w200,w0,w8,w3,w21],[w0,w8,w238,w3,w21,w201],[w0,w8,w17,w227,w21,w201],[w237,w0,w8,w17,w21,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_76 : LevelN true s17_T 5 s17_d_5_76 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 56 [5833204812749710559,364521720772332561,17997427408939593200,2416665652817764688,17602075828833165751,16090039811408087885,7732117332600683140,13033179504425089986,2232]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_77 : List (List Nat) := [[w88,w0,w8,w17,w21,w234],[w88,w0,w8,w21,w234],[w0,w8,w238,w17,w21,w201],[w239,w0,w8,w17,w21,w201],[w0,w8,w89,w3,w21,w234],[w0,w8,w3,w492,w21,w201],[w35,w0,w8,w202,w21,w234],[w35,w0,w8,w227,w21,w201],[w237,w35,w0,w8,w21,w201],[w35,w0,w8,w3,w21,w637],[w35,w0,w8,w89,w21,w234],[w0,w8,w89,w21,w234],[w35,w0,w8,w21,w201,w491],[w35,w0,w8,w492,w21,w201],[w35,w0,w8,w21,w637,w234],[w35,w0,w8,w21,w637],[w0,w8,w479,w3,w21,w45],[w0,w8,w202,w227,w21,w45],[w237,w0,w8,w202,w21,w45],[w0,w8,w479,w202,w21,w45],[w652,w0,w8,w202,w21,w45],[w203,w0,w8,w21,w266,w234],[w203,w0,w8,w21,w266],[w267,w0,w8,w3,w21,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_77 : LevelN true s17_T 5 s17_d_5_77 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 116 [16112557829171556896,7729490376790854324,16112557835314789364,3126983266650684596,13212412652022980523,16109293263527523714,17349237443962731956,18425597351718939469,14186106064603454541,12746431225481453427,14186176433331953478,14186123656819396082,4955331214991340676,1131774770004119028,8258561520821990002,13033180672656508127,13599862932434640687,76933808126276]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_78 : List (List Nat) := [[w253,w0,w8,w3,w21,w45],[w380,w0,w8,w3,w21,w201],[w490,w0,w8,w3,w21,w45],[w0,w8,w480,w3,w21,w45],[w0,w8,w205,w227,w21,w45],[w237,w0,w8,w205,w21,w45],[w0,w8,w480,w205,w21,w45],[w653,w0,w8,w205,w21,w45],[w35,w0,w8,w21,w638],[w654,w0,w8,w3,w21,w45],[w206,w207,w8,w227,w3,w21],[w237,w206,w207,w8,w3,w21],[w206,w0,w8,w17,w227,w21],[w237,w206,w0,w8,w17,w21],[w0,w8,w17,w89,w21,w234],[w206,w0,w8,w238,w17,w21],[w239,w206,w0,w8,w17,w21],[w35,w0,w8,w21,w638,w234],[w0,w8,w3,w496,w21,w45],[w206,w267,w0,w8,w3,w21],[w207,w0,w8,w238,w3,w21],[w207,w0,w8,w17,w227,w21],[w237,w207,w0,w8,w17,w21],[w207,w0,w8,w238,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_78 : LevelN true s17_T 5 s17_d_5_78 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 86 [14032135049033339576,13800400470829832891,17486437156863390338,14186109598971378765,13165291355984005930,5426266569887205560,18281482658141025503,16081726309519248461,11549128094653479651,17463829391976226602,11523671243293183549,18180466425907203581,16105638405050784863,16071462484688471732,148]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_79 : List (List Nat) := [[w239,w207,w0,w8,w17,w21],[w207,w0,w8,w3,w492,w21],[w35,w207,w0,w8,w227,w21],[w237,w35,w207,w0,w8,w21],[w35,w207,w0,w8,w21,w491],[w35,w207,w0,w8,w492,w21],[w267,w207,w0,w8,w3,w21],[w380,w207,w0,w8,w3,w21],[w0,w8,w219,w227,w21,w45],[w53,w0,w8,w82,w227,w45],[w53,w0,w8,w238,w3,w21],[w53,w0,w8,w17,w227,w21],[w237,w53,w0,w8,w17,w21],[w0,w8,w17,w231,w21,w234],[w53,w0,w17,w24,w21,w234],[w53,w0,w8,w238,w17,w21],[w239,w53,w0,w8,w17,w21],[w35,w0,w8,w21,w591,w234],[w53,w267,w0,w8,w3,w21],[w380,w53,w0,w8,w3,w21],[w53,w0,w8,w238,w3,w45],[w53,w0,w8,w17,w227,w45],[w237,w53,w0,w8,w17,w45],[w53,w0,w8,w238,w17,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_79 : LevelN true s17_T 5 s17_d_5_79 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 47 [16085574933479036673,17805207157502362580,5570374437805944902,1886430232772129371,5616785741718937484,3114852617551842580,2798106860336459455,25046281202]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_80 : List (List Nat) := [[w239,w53,w0,w8,w17,w45],[w53,w0,w227,w3,w348,w45],[w53,w267,w0,w8,w3,w45],[w380,w53,w0,w8,w3,w45],[w78,w8,w17,w21,w234],[w78,w8,w3,w21,w266],[w83,w8,w17,w21,w234],[w31,w0,w8,w238,w17,w21],[w31,w0,w238,w17,w21,w45],[w111,w0,w8,w227,w21,w45],[w111,w0,w17,w21,w45,w234],[w111,w0,w227,w21,w45],[w111,w0,w3,w21,w266,w45],[w500,w0,w8,w17,w21,w234],[w500,w0,w8,w227,w21,w45],[w500,w0,w8,w3,w21,w266],[w500,w0,w8,w227,w21],[w0,w8,w82,w238,w21,w45],[w0,w82,w227,w348,w21,w45],[w349,w0,w82,w227,w21,w45],[w0,w8,w82,w227,w45,w315],[w267,w0,w8,w82,w21,w45],[w267,w0,w8,w82,w21],[w0,w64,w8,w3,w21,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_80 : LevelN true s17_T 5 s17_d_5_80 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 130 [5618243511005926623,5618854074273554216,335738942384312189,17858143961295937310,2775588639246093645,16071610800048641948,1418939611499313876,16122127959082359854,10171611400195153108,5617028793034986719,18252508778220772269,11605299050963734897,1258624352557260684,16091637260777241485,6985391786795438036,3336600890158728113,18000277340491605215,4511549662651420237,16113014485983810783,254174331860]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_81 : List (List Nat) := [[w222,w8,w17,w21,w234],[w222,w8,w3,w21,w266],[w223,w8,w17,w21,w234],[w0,w224,w8,w17,w21,w234],[w0,w224,w8,w227,w21,w45],[w0,w224,w8,w3,w21,w266],[w0,w8,w381,w3,w21,w45],[w0,w8,w231,w227,w21,w45],[w0,w8,w231,w3,w21,w266],[w0,w8,w381,w231,w3,w21],[w0,w8,w231,w227,w21],[w0,w8,w17,w333,w21,w45],[w34,w0,w8,w238,w21,w45],[w34,w0,w8,w238,w21],[w424,w34,w0,w8,w227,w45],[w34,w267,w0,w8,w21,w45],[w0,w238,w3,w24,w21,w45],[w0,w17,w227,w24,w21,w45],[w237,w0,w17,w24,w21,w45],[w380,w0,w8,w17,w21,w45],[w267,w0,w8,w17,w3,w21],[w0,w8,w238,w17,w21,w208],[w35,w0,w8,w238,w17,w21],[w0,w238,w3,w508,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_81 : LevelN true s17_T 5 s17_d_5_81 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 138 [8867944438408863812,3314013476775422843,17429312285840826187,14187710377549647437,16100680597898025755,13554905650907968724,15793548663380978523,206984495461219265,15046932560698597137,8677959260833706256,3311505683423540999,13568868471149414460,15768442459723059426,16492071988392489514,14032262479250382629,9101196749920275403,15132251213390237168,5616245755346598862,16492109602585108382,10127517807705648428]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_82 : List (List Nat) := [[w349,w0,w238,w3,w21,w45],[w380,w0,w8,w238,w21,w45],[w267,w0,w8,w238,w3,w21],[w35,w0,w8,w238,w21,w45],[w35,w0,w8,w238,w21],[w90,w0,w8,w17,w21,w234],[w90,w0,w8,w21,w234],[w239,w0,w8,w17,w21,w208],[w0,w8,w17,w492,w21,w45],[w35,w0,w8,w17,w21,w266],[w390,w35,w0,w8,w17,w21],[w91,w8,w17,w21,w234],[w92,w8,w17,w21,w234],[w35,w0,w8,w238,w21,w234],[w239,w35,w0,w8,w17,w21],[w35,w639,w0,w8,w21,w234],[w0,w17,w227,w348,w21,w45],[w349,w0,w17,w227,w21,w45],[w0,w8,w17,w227,w21,w655],[w267,w0,w8,w17,w227,w21],[w267,w0,w8,w17,w21,w45],[w267,w0,w8,w17,w21],[w0,w238,w17,w24,w21,w45],[w239,w0,w17,w24,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_82 : LevelN true s17_T 5 s17_d_5_82 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 144 [16492161146016551612,980865676194237949,17450265241765930207,6566825562791406880,1102818842246008304,16491952372239693023,17103381949484836623,13023427430851329186,13712880614726584870,5616106661823706335,17645048699320131639,17650978839180734501,15606344607993061197,17644944245604352512,15540559971358821875,6723303170252505296,2926228904462644447,5618280452500676392,14255264581860051070,14683956757455042697,10254117548292787707,331676]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_83 : List (List Nat) := [[w0,w238,w17,w508,w21,w45],[w349,w0,w238,w17,w21,w45],[w267,w0,w8,w238,w17,w21],[w35,w0,w8,w21,w588],[w35,w0,w8,w21,w588,w234],[w209,w267,w0,w8,w3,w21],[w91,w8,w3,w21,w266,w234],[w91,w8,w3,w21,w266],[w35,w0,w8,w238,w227,w21],[w640,w35,w0,w8,w227,w21],[w380,w35,w0,w8,w21,w45],[w35,w0,w8,w238,w21,w266],[w380,w35,w0,w8,w21,w266],[w380,w35,w0,w8,w21],[w35,w91,w8,w21,w266,w234],[w35,w91,w8,w21,w266],[w35,w8,w25,w45,w234],[w35,w92,w8,w21,w266,w234],[w35,w92,w8,w21,w266],[w35,w0,w8,w238,w492,w21],[w0,w532,w227,w3,w21,w45],[w340,w0,w227,w3,w21,w45],[w0,w8,w227,w3,w293,w45],[w0,w8,w227,w3,w21,w656]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_83 : LevelN true s17_T 5 s17_d_5_83 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 104 [13605178730275927263,2517316469853719821,14318210749849460668,13971361548179098571,17644836227244825547,17487718065093184454,14153560787112427613,3985109543544966091,16073450367873991680,7740355221652783621,12979477428877114556,12691903169085710582,3108246343850336953,469035]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_84 : List (List Nat) := [[w657,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w658],[w0,w8,w227,w3,w659,w21],[w0,w534,w227,w3,w21,w45],[w660,w0,w227,w3,w21,w45],[w0,w8,w227,w3,w21,w661],[w0,w662,w8,w227,w3,w21],[w663,w0,w8,w227,w3,w21],[w281,w0,w8,w227,w3,w45],[w0,w238,w3,w348,w21,w45],[w463,w8,w227,w3,w21,w45],[w464,w8,w227,w3,w21,w45],[w0,w8,w227,w3,w664,w21],[w0,w227,w3,w664,w21,w45],[w0,w8,w227,w3,w477,w45],[w0,w392,w227,w3,w21,w45],[w524,w0,w227,w3,w21,w45],[w0,w283,w227,w3,w21,w45],[w0,w605,w227,w3,w21,w45],[w0,w8,w238,w3,w21,w655],[w640,w267,w0,w8,w3,w21],[w502,w8,w227,w3,w21,w45],[w507,w8,w227,w3,w21,w45],[w267,w502,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_84 : LevelN true s17_T 5 s17_d_5_84 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 88 [193891351497896584,9739081622198690481,13550675357957469992,3485215312730467212,17369582405623449869,16105363946654021709,16078607317065208548,5791053001933988869,16107111833326116621,5618398100190188293,592518778350]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_85 : List (List Nat) := [[w267,w507,w8,w3,w21,w45],[w380,w0,w8,w3,w665,w45],[w666,w8,w3,w21,w234],[w0,w216,w8,w227,w218,w21],[w0,w216,w8,w3,w667,w21],[w0,w216,w8,w219,w227,w21],[w217,w8,w612,w21,w234],[w217,w0,w8,w219,w227,w21],[w84,w217,w0,w8,w3,w234],[w0,w8,w668,w21,w234],[w0,w8,w227,w218,w21,w591],[w0,w8,w641,w227,w218,w21],[w669,w8,w219,w21,w234],[w0,w8,w219,w227,w670,w21],[w53,w0,w219,w227,w348,w21],[w53,w84,w78,w8,w3,w234],[w53,w84,w83,w8,w3,w234],[w84,w78,w8,w3,w234],[w84,w83,w8,w3,w234],[w53,w0,w8,w381,w3,w21],[w53,w0,w8,w231,w227,w21],[w53,w0,w8,w3,w452,w21],[w53,w0,w3,w452,w24,w21],[w53,w0,w82,w227,w348,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_85 : LevelN true s17_T 5 s17_d_5_85 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 56 [2489070982914924025,12989887196155296580,2164490900032832435,63924195179597175,1431988052657303809,1431878101667416849,7364086]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_86 : List (List Nat) := [[w53,w349,w0,w82,w227,w21],[w53,w0,w8,w82,w227,w315],[w671,w0,w8,w227,w3,w21],[w53,w0,w532,w227,w3,w21],[w672,w0,w8,w227,w3,w21],[w53,w0,w8,w227,w3,w435],[w673,w0,w8,w227,w3,w21],[w53,w0,w534,w227,w3,w21],[w53,w0,w8,w227,w3,w474],[w53,w0,w227,w3,w486,w21],[w53,w524,w0,w227,w3,w21],[w53,w0,w283,w227,w3,w21],[w78,w373,w8,w227,w3,w21],[w78,w8,w227,w3,w348,w21],[w349,w78,w8,w227,w3,w21],[w374,w78,w8,w227,w3,w21],[w0,w674,w8,w227,w3,w21],[w31,w0,w8,w227,w3,w293],[w675,w0,w8,w227,w3,w21],[w31,w0,w522,w227,w3,w21],[w31,w0,w581,w227,w3,w21],[w676,w0,w8,w227,w3,w21],[w281,w31,w0,w8,w227,w3],[w31,w463,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_86 : LevelN true s17_T 5 s17_d_5_86 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 58 [2821660684057817297,17488042671934573826,6768946604165552461,13332307532105179008,6771272948721462769,8181273062985068960,7268770805030346226,11]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_87 : List (List Nat) := [[w31,w464,w8,w227,w3,w21],[w31,w0,w8,w227,w3,w477],[w512,w8,w3,w220,w21,w234],[w221,w513,w8,w3,w21,w234],[w221,w514,w8,w3,w21,w234],[w221,w8,w227,w220,w21],[w111,w514,w0,w3,w21,w234],[w111,w0,w8,w227,w220,w21],[w341,w111,w3,w220,w21,w234],[w111,w215,w3,w220,w21,w234],[w111,w0,w227,w220,w21],[w0,w513,w8,w82,w227,w21],[w514,w0,w8,w82,w227,w21],[w111,w513,w3,w220,w21,w234],[w111,w514,w3,w220,w21,w234],[w111,w8,w227,w220,w21],[w111,w3,w118,w220,w21,w234],[w111,w227,w220,w21],[w513,w8,w82,w227,w220,w21],[w514,w8,w82,w227,w220,w21],[w515,w8,w82,w220,w21],[w111,w0,w516,w3,w21,w234],[w0,w8,w516,w82,w227,w21],[w0,w512,w3,w24,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_87 : LevelN true s17_T 5 s17_d_5_87 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 142 [12708577673035387615,4397166060086703401,16077307700045630566,3522147025777253637,7052364289340736991,4252791901253514484,6770281356156863967,17372037361113177857,4252791885751329117,1576046718424590927,1495541547102318099,1099263094667735372,17636695473929674224,16087242637405444381,2167662843730458133,9321870751234612722,7016044195196315423,3324185945719313887,17588209439659857375,1982110629114138717,16077324768163206623,13487734603156236053,1576007075844984685,224538]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_88 : List (List Nat) := [[w0,w512,w8,w82,w227,w21],[w221,w3,w24,w211,w21,w234],[w221,w213,w3,w24,w21,w234],[w221,w111,w0,w8,w227,w21],[w221,w111,w214,w3,w21,w234],[w342,w221,w111,w3,w21,w234],[w221,w111,w0,w227,w21],[w221,w516,w3,w24,w21,w234],[w221,w111,w516,w3,w21,w234],[w221,w8,w516,w82,w227,w21],[w221,w512,w3,w24,w21,w234],[w221,w111,w512,w3,w21,w234],[w221,w512,w8,w82,w227,w21],[w221,w3,w123,w24,w21,w234],[w221,w111,w8,w227,w21],[w221,w111,w112,w3,w21,w234],[w221,w111,w227,w21],[w111,w0,w8,w227,w24,w21],[w111,w0,w227,w24,w21],[w295,w0,w8,w82,w24,w21],[w295,w0,w8,w3,w24,w21],[w210,w0,w82,w227,w24,w21],[w0,w82,w227,w24,w211,w21],[w212,w0,w82,w227,w24,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_88 : LevelN true s17_T 5 s17_d_5_88 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 125 [7860382391997586929,17710075362414026555,2355767372744186931,13100759366923842993,12780641530601677075,81593787868779999,7579308677674393078,16099555054475894256,14777963340354485781,2171036432102153717,1576080586335920609,16302487366732215759,2166480009413410321,16289803929754029916,1323480145202404851,16080611564713057323,9161207710620709413,23583]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_89 : List (List Nat) := [[w213,w0,w82,w227,w24,w21],[w295,w0,w82,w24,w21],[w210,w0,w227,w3,w24,w21],[w237,w210,w0,w3,w24,w21],[w0,w227,w3,w24,w211,w21],[w237,w0,w3,w24,w211,w21],[w212,w0,w227,w3,w24,w21],[w237,w212,w0,w3,w24,w21],[w213,w0,w227,w3,w24,w21],[w237,w213,w0,w3,w24,w21],[w295,w0,w3,w24,w21],[w111,w0,w214,w8,w227,w21],[w111,w215,w0,w8,w227,w21],[w111,w0,w8,w227,w415,w21],[w111,w0,w8,w227,w331,w21],[w332,w111,w0,w8,w227,w21],[w111,w0,w8,w227,w348,w21],[w111,w0,w227,w348,w21],[w349,w111,w0,w227,w21],[w111,w0,w8,w227,w21,w315],[w341,w111,w0,w82,w227,w21],[w111,w0,w214,w82,w227,w21],[w342,w111,w0,w82,w227,w21],[w111,w215,w0,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_89 : LevelN true s17_T 5 s17_d_5_89 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 160 [2676791029678482911,2388560547961496077,7088085412303998620,17438515013071560177,17411745197663842793,13916352449090019072,11252738322996142617,1567849789758494223,4262696301987897841,16085551904926146849,6633278550784199205,16124643664728120461,2432610071977078084,2729131200172241425,1313910201677755326,15437761433243235807,8421514804839990495,13318196145541107197,6696955942532242931,4541020068383888863,6769512076268396319,6851604849236500257,24697495325]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_90 : List (List Nat) := [[w341,w111,w0,w227,w21],[w111,w0,w214,w227,w3,w21],[w111,w0,w214,w227,w21,w234],[w111,w0,w214,w227,w21],[w237,w111,w0,w214,w3,w21],[w111,w560,w0,w214,w21,w234],[w342,w111,w0,w227,w21],[w111,w215,w0,w227,w3,w21],[w111,w215,w0,w227,w21],[w237,w111,w215,w0,w3,w21],[w111,w0,w227,w415,w21],[w416,w111,w0,w227,w21],[w111,w0,w227,w331,w21],[w332,w111,w0,w227,w21],[w111,w0,w227,w21,w315],[w0,w8,w522,w82,w227,w21],[w0,w581,w8,w82,w227,w21],[w0,w8,w82,w227,w21,w435],[w275,w0,w8,w227,w21],[w281,w0,w8,w82,w227,w21],[w463,w8,w82,w227,w21],[w464,w8,w82,w227,w21],[w0,w8,w82,w227,w21,w465],[w0,w392,w8,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_90 : LevelN true s17_T 5 s17_d_5_90 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 283 [12966184065733234235,17378814490266808635,3599254749546601564,1034767281707225435,4463668525556054843,1540099067426165471,16072849211937469919,12949034062860460853,1025435019572613667,2306669008518307676,6646007050804399964,17376512175287000123,6629912135050812647,10171609353983566428,7439371771215383900,16108551839965926623,17741331752584092709,13273761063968142173,2466601758258753827,2545905392604657167,16310949729960541069,6669010547721252336,6638934069492970417,6639023925423890194,17477780922255466274,12924754480774368589,6669088075935734801,2728937150016665055,6769275843613417242,16102488603864721571,17430302234470380163,2728961737895735389,7918275914391997900,6772784634435417567,13854725023874672866,14177971401337467108,17464378878217745332,16090355546498197548,12842882418505318453,137252339]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_91 : List (List Nat) := [[w524,w0,w8,w82,w227,w21],[w419,w0,w8,w227,w21],[w0,w224,w8,w677,w227,w21],[w678,w0,w224,w8,w227,w21],[w312,w0,w224,w8,w227,w21],[w636,w0,w224,w8,w227,w21],[w374,w0,w224,w8,w227,w21],[w424,w0,w224,w8,w227,w21],[w0,w317,w8,w227,w21],[w34,w0,w8,w532,w227,w21],[w34,w0,w8,w227,w21,w293],[w679,w0,w8,w227,w21],[w34,w0,w8,w534,w227,w21],[w34,w0,w8,w227,w21,w474],[w0,w8,w427,w227,w21],[w34,w0,w8,w227,w21,w258],[w428,w0,w8,w227,w21],[w34,w0,w8,w227,w21,w477],[w34,w0,w8,w283,w227,w21],[w280,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w680],[w311,w340,w0,w8,w3,w21],[w681,w0,w8,w227,w3,w21],[w0,w682,w8,w522,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_91 : LevelN true s17_T 5 s17_d_5_91 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 134 [4268026366078579935,7511425480760170353,5034762154505723665,13062091739901064115,14217285578409663987,9356296342823362363,13310599459324537336,6770955735160395635,8591526170003710516,16117557301095763729,17370650004667987525,1236088714064423229,17370919429275067010,5034933272257038909,16079849848078393207,9399331935450938658,7]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_92 : List (List Nat) := [[w683,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w284],[w684,w0,w8,w227,w3,w21],[w0,w8,w685,w227,w21,w435],[w686,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w687],[w688,w0,w8,w227,w3,w21],[w443,w0,w8,w3,w21],[w0,w373,w8,w632,w3,w21],[w281,w0,w8,w444,w227,w21],[w298,w8,w227,w3,w21],[w8,w227,w3,w21,w292],[w8,w227,w3,w21,w465,w251],[w539,w8,w227,w3,w21,w465],[w0,w8,w538,w227,w21,w465],[w349,w0,w8,w3,w508,w21],[w349,w0,w3,w508,w21],[w524,w0,w689,w8,w227,w21],[w0,w690,w8,w632,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_92 : LevelN true s17_T 5 s17_d_5_92 := levelStep_fast (nl := 1075) (nx := s17_x_4) (decHints s17_P 118 [1667097178523882104,2848395123011930135,9379633629266193179,1045414017676599054,6772811469850295799,12807636340621122452,18140047261759135217,1052076200876257373,5034765302311401915,11212762011894791090,13384095264992639931,17923277444830040507,8706687317699441757,12798124654298145464,9771731204194288306,135]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := ((((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ (s17_d_5_3 ++ s17_d_5_4))) ++ ((s17_d_5_5 ++ (s17_d_5_6 ++ s17_d_5_7)) ++ (s17_d_5_8 ++ (s17_d_5_9 ++ s17_d_5_10)))) ++ (((s17_d_5_11 ++ (s17_d_5_12 ++ s17_d_5_13)) ++ (s17_d_5_14 ++ (s17_d_5_15 ++ s17_d_5_16))) ++ ((s17_d_5_17 ++ (s17_d_5_18 ++ s17_d_5_19)) ++ (s17_d_5_20 ++ (s17_d_5_21 ++ s17_d_5_22))))) ++ ((((s17_d_5_23 ++ s17_d_5_24) ++ (s17_d_5_25 ++ (s17_d_5_26 ++ s17_d_5_27))) ++ ((s17_d_5_28 ++ (s17_d_5_29 ++ s17_d_5_30)) ++ (s17_d_5_31 ++ (s17_d_5_32 ++ s17_d_5_33)))) ++ (((s17_d_5_34 ++ (s17_d_5_35 ++ s17_d_5_36)) ++ (s17_d_5_37 ++ (s17_d_5_38 ++ s17_d_5_39))) ++ ((s17_d_5_40 ++ (s17_d_5_41 ++ s17_d_5_42)) ++ (s17_d_5_43 ++ (s17_d_5_44 ++ s17_d_5_45)))))) ++ (((((s17_d_5_46 ++ s17_d_5_47) ++ (s17_d_5_48 ++ (s17_d_5_49 ++ s17_d_5_50))) ++ ((s17_d_5_51 ++ (s17_d_5_52 ++ s17_d_5_53)) ++ (s17_d_5_54 ++ (s17_d_5_55 ++ s17_d_5_56)))) ++ (((s17_d_5_57 ++ (s17_d_5_58 ++ s17_d_5_59)) ++ (s17_d_5_60 ++ (s17_d_5_61 ++ s17_d_5_62))) ++ ((s17_d_5_63 ++ (s17_d_5_64 ++ s17_d_5_65)) ++ (s17_d_5_66 ++ (s17_d_5_67 ++ s17_d_5_68))))) ++ ((((s17_d_5_69 ++ (s17_d_5_70 ++ s17_d_5_71)) ++ (s17_d_5_72 ++ (s17_d_5_73 ++ s17_d_5_74))) ++ ((s17_d_5_75 ++ (s17_d_5_76 ++ s17_d_5_77)) ++ (s17_d_5_78 ++ (s17_d_5_79 ++ s17_d_5_80)))) ++ (((s17_d_5_81 ++ (s17_d_5_82 ++ s17_d_5_83)) ++ (s17_d_5_84 ++ (s17_d_5_85 ++ s17_d_5_86))) ++ ((s17_d_5_87 ++ (s17_d_5_88 ++ s17_d_5_89)) ++ (s17_d_5_90 ++ (s17_d_5_91 ++ s17_d_5_92)))))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 (LevelN_append s17_l_5_3 s17_l_5_4))) (LevelN_append (LevelN_append s17_l_5_5 (LevelN_append s17_l_5_6 s17_l_5_7)) (LevelN_append s17_l_5_8 (LevelN_append s17_l_5_9 s17_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_11 (LevelN_append s17_l_5_12 s17_l_5_13)) (LevelN_append s17_l_5_14 (LevelN_append s17_l_5_15 s17_l_5_16))) (LevelN_append (LevelN_append s17_l_5_17 (LevelN_append s17_l_5_18 s17_l_5_19)) (LevelN_append s17_l_5_20 (LevelN_append s17_l_5_21 s17_l_5_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_23 s17_l_5_24) (LevelN_append s17_l_5_25 (LevelN_append s17_l_5_26 s17_l_5_27))) (LevelN_append (LevelN_append s17_l_5_28 (LevelN_append s17_l_5_29 s17_l_5_30)) (LevelN_append s17_l_5_31 (LevelN_append s17_l_5_32 s17_l_5_33)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_34 (LevelN_append s17_l_5_35 s17_l_5_36)) (LevelN_append s17_l_5_37 (LevelN_append s17_l_5_38 s17_l_5_39))) (LevelN_append (LevelN_append s17_l_5_40 (LevelN_append s17_l_5_41 s17_l_5_42)) (LevelN_append s17_l_5_43 (LevelN_append s17_l_5_44 s17_l_5_45)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_46 s17_l_5_47) (LevelN_append s17_l_5_48 (LevelN_append s17_l_5_49 s17_l_5_50))) (LevelN_append (LevelN_append s17_l_5_51 (LevelN_append s17_l_5_52 s17_l_5_53)) (LevelN_append s17_l_5_54 (LevelN_append s17_l_5_55 s17_l_5_56)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_57 (LevelN_append s17_l_5_58 s17_l_5_59)) (LevelN_append s17_l_5_60 (LevelN_append s17_l_5_61 s17_l_5_62))) (LevelN_append (LevelN_append s17_l_5_63 (LevelN_append s17_l_5_64 s17_l_5_65)) (LevelN_append s17_l_5_66 (LevelN_append s17_l_5_67 s17_l_5_68))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_69 (LevelN_append s17_l_5_70 s17_l_5_71)) (LevelN_append s17_l_5_72 (LevelN_append s17_l_5_73 s17_l_5_74))) (LevelN_append (LevelN_append s17_l_5_75 (LevelN_append s17_l_5_76 s17_l_5_77)) (LevelN_append s17_l_5_78 (LevelN_append s17_l_5_79 s17_l_5_80)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_81 (LevelN_append s17_l_5_82 s17_l_5_83)) (LevelN_append s17_l_5_84 (LevelN_append s17_l_5_85 s17_l_5_86))) (LevelN_append (LevelN_append s17_l_5_87 (LevelN_append s17_l_5_88 s17_l_5_89)) (LevelN_append s17_l_5_90 (LevelN_append s17_l_5_91 s17_l_5_92)))))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 2227 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w0,w8,w3,w21,w691,w234],[w540,w8,w4,w3,w21,w234],[w540,w8,w3,w21,w18,w234],[w13,w540,w0,w8,w21,w234],[w8,w4,w3,w21,w27,w234],[w8,w3,w21,w27,w18,w234],[w0,w6,w8,w3,w21,w27,w234],[w13,w0,w8,w3,w21,w27,w234],[w0,w109,w8,w3,w21,w27,w234],[w0,w109,w8,w3,w27,w234],[w53,w0,w8,w3,w27,w234],[w0,w8,w82,w3,w21,w27,w234],[w0,w8,w3,w27,w93,w234],[w34,w0,w8,w3,w21,w27,w234],[w34,w0,w8,w3,w27,w234],[w0,w8,w94,w3,w21,w27,w234],[w0,w8,w94,w21,w27,w234],[w0,w8,w94,w21,w234],[w95,w0,w8,w3,w21,w27,w234],[w95,w0,w8,w21,w27,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 487 [2831485113171461812,3146796966326265698,10684336776590964917,12732723657838999145,5766080025878115248,10455400469805417318,5407428312374656523,2843373226179644258,17345166123019317792,4995710570745580419,15869355979667226414,10693472895629574644,4662410017070727727,4901046736543789119,4689365711346463535,209685671127697681,5432614108307536645,10053153238090598219,7243400563521160368,274496051555913908,2254973328055212911,13309461469758534843,1025425661146215604,10037199090425961739,4270621135024137803,1027862712295246667,17809687858241024198,5425542620141148933,2765888263671202370,4866988192886973156,13143958604669009778,12950303797924873396,17477128247194334904,13311918864738230982,12738344436823484152,5507701930240379376,4781577186254460402,11813192563291501675,4662364008038534212,17410762322215911604,13092566811100111913,17601160536534032198,811840868184016035,10059267405512716258,17784442199964879680,16079000709674780707,5552690154589122625,16430261413173542976,4983373822672]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w0,w8,w227,w3,w21,w27],[w0,w8,w3,w21,w541,w27],[w0,w8,w3,w21,w541],[w53,w692,w0,w8,w3,w234],[w30,w8,w3,w21,w234],[w32,w4,w3,w12,w21,w234],[w13,w32,w4,w3,w21,w234],[w32,w109,w4,w3,w21,w234],[w31,w32,w4,w3,w21,w234],[w26,w32,w8,w3,w21,w234],[w32,w8,w4,w82,w3,w21,w234],[w61,w32,w8,w4,w3,w21,w234],[w32,w8,w4,w227,w3,w21],[w32,w6,w8,w3,w21,w18,w234],[w13,w32,w8,w3,w21,w18,w234],[w32,w109,w8,w3,w21,w18,w234],[w20,w32,w8,w3,w21,w234],[w32,w8,w82,w3,w21,w18,w234],[w34,w32,w8,w3,w21,w18,w234],[w32,w8,w227,w3,w21,w18],[w249,w32,w0,w8,w3,w21,w234],[w32,w0,w6,w8,w82,w21,w234],[w32,w0,w6,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 487 [700760211909742895,4298403884446712623,13342927214615834638,10055137157841431426,9183528264979119167,2204992072880724848,12973479204837345691,12988908671877559360,11185239584834607941,6600477303407094558,4479843145684196126,12818001777856028251,7154863195795141093,801166859783111478,11485337869361298235,1953322272084390069,1988985356309734585,2275359595786926363,13338285066538824114,11581209510958500776,9190593004063139434,12449273941813038757,1030141301558080698,16428227456142950283,10055379056233855023,12949170355729814709,13165351917552607044,7251837422327735480,13103798485399594666,17771040365197251648,1037718178446619751,10661264728769291627,16425295610153186996,12862058398441253483,9592092724169464928,10498369565688620127,11209792878195908555,13699821679339608475,12805879760681658867,17775901614091748849,9175615188988458380,6221217095916491191,6153656890815795979,17778534974619323229,12736297626067652498,892569689762007536,12808025341713365275,13337747784166551185,1953316477431932412,13383779722227743929,16108518149088228457,4340180773756150881,17937881855621277554,7345621353463263291,7052420531245255484,243652]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w96,w0,w8,w3,w21,w234],[w32,w0,w8,w3,w359,w21,w234],[w32,w0,w8,w3,w235,w21,w234],[w13,w32,w0,w3,w21,w45,w234],[w13,w32,w0,w8,w82,w21,w234],[w13,w32,w0,w8,w227,w21],[w0,w97,w8,w3,w21,w234],[w98,w0,w8,w3,w21,w234],[w32,w0,w8,w17,w3,w21,w234],[w32,w0,w8,w17,w21,w234],[w35,w32,w0,w8,w21,w234],[w32,w0,w8,w227,w3,w21,w45],[w0,w99,w8,w3,w21,w234],[w32,w0,w320,w8,w3,w21,w234],[w31,w32,w0,w8,w227,w3,w21],[w0,w8,w82,w3,w100,w21,w234],[w0,w8,w3,w100,w21,w234],[w32,w8,w82,w3,w220,w21,w234],[w32,w0,w82,w3,w24,w21,w234],[w32,w0,w3,w24,w21,w234],[w111,w32,w0,w82,w3,w21,w234],[w111,w32,w0,w3,w21,w234],[w32,w0,w8,w82,w227,w3,w21],[w32,w0,w8,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 469 [3765965134920770902,5443457400112393003,9165022469659790155,7337475830364288597,5735893503075896139,8122293745447514737,3521686519390349195,2918960442137442489,10079605415593354992,6221224896516800395,4852177074840734634,4272591322426846004,8237986857394480699,12262083162102126119,9797688601013349227,11069578938056582662,12845579736331243291,12269408634781565440,17599955127826297012,10046276687483098653,831031797252139659,13598726687053007524,5001452787267605753,2842425803074591333,5425478192409040485,18050181179218131327,822463832681859991,6877712839674475276,816958490224039352,12921021604119776101,13165752482534569264,12733759167590168760,806912594244448946,12913216670095385356,6866653459347882224,1084013670771468970,1084059801556704052,3508511710085427380,5558831874460349195,6146064714145510479,5473266765965118283,11329734542508496307,8221806412745129423,16485624054407744295,9809205601555975664,14178562307239468818,11958100203989120244,10055160949275643707,11308]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w101,w0,w8,w3,w21,w234],[w61,w32,w0,w8,w227,w3,w21],[w103,w0,w8,w3,w21,w234],[w34,w32,w0,w8,w227,w21],[w44,w8,w4,w3,w21,w234],[w8,w4,w3,w21,w33,w234],[w15,w109,w8,w4,w3,w21,w234],[w15,w8,w4,w3,w21,w45,w234],[w53,w15,w8,w4,w3,w21,w234],[w31,w15,w8,w4,w3,w21,w234],[w26,w15,w8,w3,w21,w234],[w15,w8,w4,w82,w21,w234],[w34,w15,w8,w4,w21,w234],[w15,w8,w4,w227,w3,w21],[w16,w8,w4,w3,w21,w234],[w8,w4,w178,w3,w21,w234],[w46,w6,w8,w4,w3,w21,w234],[w46,w8,w4,w3,w12,w21,w234],[w46,w13,w8,w4,w3,w21,w234],[w46,w7,w8,w4,w3,w21,w234],[w46,w109,w8,w4,w3,w21,w234],[w46,w31,w8,w4,w3,w21,w234],[w46,w8,w309,w3,w21,w234],[w46,w26,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 434 [7072454022803055958,7730063396836191019,6392380292615342955,8698534134866676494,4263690223889048423,1047996806671854475,10064853828274714807,17920148932085582668,12950295448240615363,5423832476381608120,14525434050078533273,5712359708462921724,17430056753050895542,17606054246011233481,10731226106568597463,7229680788588686751,7844256164529865183,14937274948963230137,5094952123542365551,9181526185378276971,16099079269799867739,18410551912911256449,5033990695437720809,17133582703397195205,13900013108187281073,16127658829444204237,1987135526102546768,9830474647531781902,1953427528177076171,7608079181072985308,13415974359189927094,15418272029701727155,15049904316990070748,14144000302955576579,13674253065027358621,6201279772732679672,18011221372351658326,6152961882400037660,7213954524775124406,1016795121140844117,4914937644865052757,12645222762721907091,5813947210845900210,12683322252517569550,16110774786423100765,3473]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w46,w8,w4,w82,w3,w21,w234],[w46,w34,w8,w4,w3,w21,w234],[w46,w8,w4,w227,w3,w21],[w104,w0,w6,w8,w3,w21,w234],[w104,w0,w8,w3,w21,w234],[w0,w552,w8,w4,w3,w21,w234],[w249,w0,w8,w4,w3,w21,w234],[w0,w6,w109,w4,w3,w21,w234],[w31,w0,w6,w4,w3,w21,w234],[w26,w0,w6,w8,w3,w21,w234],[w0,w6,w8,w4,w82,w21,w234],[w34,w0,w6,w8,w4,w21,w234],[w0,w6,w8,w4,w227,w3,w21],[w0,w6,w8,w4,w227,w21],[w53,w0,w4,w3,w12,w21,w234],[w0,w8,w309,w12,w21,w234],[w26,w0,w8,w3,w12,w21,w234],[w0,w8,w4,w3,w359,w21,w234],[w0,w8,w4,w3,w554,w21],[w0,w8,w105,w3,w21,w234],[w0,w8,w4,w3,w235,w21,w234],[w0,w8,w4,w3,w375,w21],[w13,w0,w4,w3,w21,w45,w234],[w53,w13,w0,w4,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 359 [16092387306800890639,6139600039357141153,11664043413488181727,12722629565100931987,2204318391776948657,12811334436908948427,11664240510074197244,13135344224021738867,3915149067823025752,13021228937700881220,16116749160819902648,10045874886313293217,7294414821099660683,18059961378506601811,2158542828484672029,18022841254997204186,17029995242625077024,801076279937474036,12948325977781559260,2842453662785870744,15856676467895974715,5340696066857630940,16085434764682715132,12817010472163462049,18159226385671867123,7711484035633033695,2160054534081022805,17758819378186795611,2160051438265264925,2160215676256459643,12223025825455617883,6566505604984705209,2160041962767546279,6227463111984656507,14707662147403139926,3113187280771766103,14323356331177388971,15446572031861792247,18136522595994826047,10865298678003387165,13295385274674180345,17415895689165999874,17923660072956521245,3178962726967242758,24417881085]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w26,w13,w0,w8,w3,w21,w234],[w13,w0,w8,w4,w82,w21,w234],[w13,w0,w8,w4,w227,w21],[w0,w8,w693,w4,w3,w21,w234],[w7,w0,w109,w4,w3,w21,w234],[w26,w7,w0,w8,w3,w21,w234],[w7,w0,w8,w4,w227,w3,w21],[w194,w109,w8,w4,w3,w21,w234],[w106,w0,w109,w8,w3,w21,w234],[w106,w0,w8,w3,w21,w234],[w108,w0,w8,w4,w3,w21,w234],[w0,w109,w4,w3,w45,w234],[w0,w109,w8,w309,w3,w21,w234],[w26,w0,w109,w8,w3,w21,w234],[w0,w109,w8,w4,w227,w3,w21],[w0,w8,w309,w3,w21,w45,w234],[w0,w8,w694,w3,w45,w234],[w26,w0,w8,w3,w45,w234],[w0,w8,w4,w17,w3,w21,w234],[w0,w8,w4,w17,w21,w234],[w35,w0,w8,w4,w21,w234],[w0,w8,w4,w227,w3,w21,w45],[w0,w8,w4,w3,w21,w266],[w0,w8,w110,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 407 [5095021436350438903,14861838217002070495,10024433073453467388,14970218918835040735,14510843656939633350,13312111889162640886,13208966088380772579,2715420015432816824,6009214508523586184,7120273602887296693,8255584150155297280,10334429316031249522,7401307870712378675,6208056184711498582,7731355836247386981,17852796319598275357,13969886791006063645,16116778190167576393,2160228216032936304,2157481606249659068,8557714892515237836,7195659271757833922,17562098227043068755,13969966992832035869,11726280449094065660,5994955123656671750,11835918319931505205,6505091954099200842,17775459928671284133,1655817079265824029,15122836387615050578,16491236318314831345,18026292403746648560,17704254524232973597,14386586581787954461,7862709124212605158,11135287646212459172,13970108998108700443,2159785747260567566,11140232668913983373,11941930762374408516,17954612749751376828,6104159074554453277,8262508083600745677,16081135646111327527,3172858577]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w0,w8,w4,w219,w3,w21,w234],[w53,w0,w8,w309,w3,w21,w234],[w53,w0,w8,w4,w227,w3,w21],[w0,w320,w8,w4,w3,w21,w234],[w31,w0,w8,w309,w3,w21,w234],[w26,w31,w0,w8,w3,w21,w234],[w26,w31,w0,w8,w3,w234],[w31,w0,w8,w4,w227,w3,w21],[w0,w8,w3,w21,w695,w234],[w34,w0,w8,w309,w21,w234],[w0,w8,w309,w227,w21],[w26,w0,w8,w41,w3,w21,w234],[w26,w0,w8,w3,w557,w21,w234],[w26,w0,w8,w559,w3,w21,w234],[w26,w0,w8,w82,w3,w21,w234],[w26,w34,w0,w8,w3,w21,w234],[w26,w0,w8,w227,w3,w21],[w221,w8,w4,w82,w3,w21,w234],[w0,w4,w82,w3,w24,w21,w234],[w0,w4,w3,w24,w21,w234],[w111,w0,w8,w4,w3,w21,w234],[w111,w0,w4,w82,w3,w21,w234],[w111,w0,w4,w3,w21,w234],[w112,w0,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 397 [2755924040987040869,1988250203805460332,8860180685798429151,7045297904932955488,2093643836927496671,11662780354421765427,9164439199891372111,12583584072692789438,10455978564667699823,18420249597261766508,8459277711579287069,16305096987027319418,3146796964523455923,2716482335510947180,1019070373323306843,12807311423068380107,3325664723313818812,2159387974997754335,1216554823938941454,817041264008192482,17514312818545134170,13061140071542022026,11165707079269996214,2158304726657151219,7734689632800247710,18135768060716506907,1853513940522958996,11164678060205901867,16005226516323179298,10735663083306319819,17775509945730588443,18311071906022497062,15265791716645075631,810399375169625587,3468703128176413871,11964899417845260285,3029570143775558566,16114788120270078112,17428836391057045985,13326678335686647286,15780571996266747060,13771427272626000860,13024371578771912267,3599255320726982084,12760302245335212034,18383129568792747509,15502853436875997919,16930422842966613491,131807]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w112,w0,w8,w3,w21,w234],[w0,w8,w4,w82,w227,w3,w21],[w0,w8,w4,w82,w227,w21],[w0,w64,w8,w4,w3,w21,w234],[w0,w64,w4,w3,w21,w234],[w36,w0,w4,w3,w21,w234],[w0,w8,w113,w3,w21,w234],[w0,w8,w4,w3,w21,w402],[w0,w175,w8,w4,w3,w21,w234],[w61,w0,w8,w4,w227,w3,w21],[w0,w224,w8,w4,w3,w21,w234],[w0,w8,w115,w3,w21,w234],[w0,w8,w4,w3,w333,w21],[w34,w0,w8,w4,w227,w21],[w312,w8,w4,w227,w3,w21],[w0,w8,w4,w227,w3,w348,w21],[w349,w0,w8,w4,w227,w3,w21],[w0,w8,w4,w227,w3,w21,w315],[w311,w0,w8,w4,w227,w3,w21],[w8,w318,w3,w21,w18,w234],[w0,w8,w318,w12,w21,w234],[w0,w109,w8,w318,w3,w21,w234],[w0,w8,w318,w3,w21,w45,w234],[w53,w0,w8,w318,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 471 [4516940265392632287,3131504933710744931,15337098550524488619,17518732199256247747,206954673977089841,15893685782932631029,17415946553808510940,5040872421459046445,2159149295660395852,17637445582695750719,17428824033976246074,16099644164546698747,7859493976375423490,207003319449361071,13144682724357844472,11542146283876535140,12278719970136245940,3310396881383094118,5000515965153670320,12877236460005521012,10668630347727682234,12773354746025690260,13021685196263700610,7432717153763203990,7405671765070706869,11664095396367676773,8599190775069158898,17780979589836920117,1051246155446345773,1052188206756510011,7815349137070731743,2160073273857192567,13847989303116936126,206902759976105671,13137245770791909071,1081195898181563320,9811294869881032945,13598966046914580242,18287351966422921953,13682462397565525021,85002977972031921,3135211994603264921,7789988323524291464,3543754260866604537,3314334723821802207,13169009107880609873,17780692996003574161,18438263644277645613,12927031923633590317,14220031759219875656,17040355649516016030,13742287292405250427,3312976038575781479,10031464852316600993,405898672513125159,2849408966720354482,898418885259]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w31,w0,w8,w318,w3,w21,w234],[w0,w8,w3,w21,w400,w234],[w34,w0,w8,w318,w21,w234],[w0,w8,w318,w227,w21],[w5,w8,w3,w21,w37,w234],[w116,w8,w3,w21,w37,w234],[w8,w3,w21,w37,w18,w234],[w0,w6,w8,w3,w21,w37,w234],[w0,w8,w3,w12,w21,w37,w234],[w13,w0,w8,w3,w21,w37,w234],[w7,w0,w8,w3,w21,w37,w234],[w0,w109,w8,w3,w21,w37,w234],[w0,w8,w3,w37,w45,w234],[w31,w0,w8,w3,w21,w37,w234],[w31,w0,w8,w3,w37,w234],[w20,w0,w8,w3,w21,w37,w234],[w0,w8,w82,w3,w21,w37,w234],[w0,w8,w82,w3,w37,w234],[w61,w0,w8,w3,w37,w234],[w34,w0,w8,w3,w21,w37,w234],[w0,w8,w564,w3,w21,w37,w234],[w565,w0,w8,w3,w21,w37,w234],[w0,w8,w227,w3,w21,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 497 [5625804772013201132,12080719453960089076,6565725397959721186,10043795430013872939,6567852317128418955,1019070856744007346,1359974618959034779,3310957655981922745,1360035607922007985,2381877685709877806,2512802919744824862,17679629741484613184,7143517296855880237,3311349021919889814,5269023596014199890,11053647877156036471,6409891303554101428,17601913766025627572,1830318723251232523,17582550376584811665,3665652117575823917,17339011698730596129,11211505952198243117,11181302385587647588,2896622732363892921,3244002037445373431,16459436404984567360,4860278975814593120,12300225561781727722,12009753111951061727,4194488137433065882,14820839357327764134,818913009268009625,7666257061292990259,6410511524298577363,5238322842469004044,6999402014395200116,12736398231398007519,17802149612804346358,3313043996940385274,8761956159494217491,3312752527198975812,8506255874202021028,5093822327955232359,7260979056410052468,16079883351998794764,16442070153219689794,4818610015294341855,4650929348051494479,16072944798609403719,17337620081692751394,3665687301936754699,12689770678409440761,8716764919235197372,18105279279501886175,8030607478623491117,10197875]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w0,w8,w321,w3,w45,w234],[w117,w1,w8,w3,w21,w234],[w117,w8,w3,w21,w38,w234],[w117,w5,w8,w82,w3,w21,w234],[w61,w117,w5,w8,w3,w21,w234],[w117,w5,w8,w227,w3,w21],[w117,w51,w8,w3,w21,w234],[w117,w8,w3,w21,w39,w234],[w117,w116,w109,w8,w3,w21,w234],[w53,w117,w116,w8,w3,w21,w234],[w117,w116,w8,w227,w3,w21],[w117,w6,w8,w3,w21,w18,w234],[w13,w117,w8,w3,w21,w18,w234],[w117,w109,w8,w3,w21,w18,w234],[w117,w52,w8,w3,w21,w234],[w117,w8,w82,w3,w21,w18,w234],[w34,w117,w8,w3,w21,w18,w234],[w117,w8,w23,w3,w21,w234],[w117,w8,w23,w21,w234],[w117,w8,w227,w3,w21,w18],[w117,w8,w3,w21,w261],[w0,w6,w8,w105,w3,w21,w234],[w117,w0,w552,w8,w3,w21,w234],[w117,w249,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 442 [11593110115752227658,1265970051791642528,16074155405400681787,17632922498023904866,5971521571590454016,7740350903085348178,69353571592985076,11048813324481519467,16073960556053000831,6292337145290905170,1953192194064220011,4294634812148473753,12948897397640191803,3311242194579222961,5447468148931791682,7710256619884055435,13165225361234079220,10761554403148739764,13310752960537791305,10818455068351168945,71134764106091323,17779306087445109643,8212471154788238637,13055364791947621868,13101170143713317599,2512795696229211126,13166720340572065976,8864034469366182836,17350312602651800975,14281867554969298477,7124566522461196720,1009023291347659764,18082163638848482060,12686359726251789068,10380628181566959088,5056969221117378809,12686388869716951055,17349749112832404977,7563433494474102317,1084271414869691499,3313350663566389424,12880495830129118150,5056969221116834225,3205421305493118764,281786256262372140,1804801681535777038,12948900417743944889,7778388219747275185,11226290204589207567,13806270210630542747,8212613957156444593,7779174443344125707,13166026746253347691,7124442940875091446,11922352823199709599,8355538886182538231,7295588263442722294,168274973407]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w117,w0,w6,w8,w82,w21,w234],[w34,w117,w0,w6,w8,w21,w234],[w117,w0,w6,w8,w227,w3,w21],[w117,w0,w6,w8,w227,w21],[w53,w117,w0,w3,w12,w21,w234],[w117,w0,w8,w3,w359,w21,w234],[w117,w0,w8,w3,w235,w21,w234],[w13,w117,w0,w3,w21,w45,w234],[w53,w13,w117,w0,w3,w21,w234],[w13,w117,w0,w8,w82,w21,w234],[w13,w117,w0,w8,w227,w21],[w117,w0,w8,w693,w3,w21,w234],[w117,w7,w0,w8,w227,w3,w21],[w0,w109,w8,w110,w3,w21,w234],[w117,w109,w8,w193,w3,w21,w234],[w117,w108,w0,w8,w3,w21,w234],[w117,w0,w109,w8,w227,w3,w21],[w117,w0,w8,w17,w3,w21,w234],[w117,w0,w8,w17,w21,w234],[w35,w117,w0,w8,w21,w234],[w117,w0,w8,w227,w3,w21,w45],[w117,w0,w8,w219,w3,w21,w234],[w53,w117,w0,w8,w227,w3,w21],[w117,w0,w320,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 287 [8982060103259173343,4340233259627342700,16108236514080108559,3665651405643041201,4340128894536057794,17418156137261862780,16101503122298560371,13137900810419857938,6004193251572017824,16088110071903286486,15452658836987447090,11664172599154499396,10055307078306809525,13535766321181401567,2919014318211542520,12948104773643742704,17758502072076860376,2842445503848150829,4874369053945969447,17902617029750687332,4583481007620009245,3665683815315826871,13355193771947152906,12280096219310009841,12911244675489672690,12275442983921119402,3312972632437779364,8698657797798289239,4659655136865859770,7756512368124267018,879010898083056398,10840973318606664113,2740030904729563871,2157368117098669344,16068987367083187068,3665690430914034962,6490641982]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w117,w31,w0,w8,w227,w3,w21],[w0,w8,w82,w3,w118,w21,w234],[w0,w8,w3,w118,w21,w234],[w117,w8,w82,w3,w220,w21,w234],[w117,w0,w82,w3,w24,w21,w234],[w117,w0,w3,w24,w21,w234],[w111,w117,w0,w8,w3,w21,w234],[w111,w117,w0,w82,w3,w21,w234],[w111,w117,w0,w3,w21,w234],[w117,w0,w8,w82,w227,w3,w21],[w117,w0,w8,w82,w227,w21],[w0,w8,w119,w3,w21,w234],[w117,w0,w64,w8,w3,w21,w234],[w117,w0,w175,w8,w3,w21,w234],[w61,w117,w0,w8,w227,w3,w21],[w121,w0,w8,w3,w21,w234],[w117,w0,w224,w8,w3,w21,w234],[w34,w117,w0,w8,w227,w21],[w46,w1,w8,w3,w21,w234],[w0,w8,w3,w21,w696,w234],[w13,w0,w1,w8,w21,w234],[w0,w1,w8,w3,w21,w45,w234],[w31,w0,w1,w8,w3,w21,w234],[w34,w0,w1,w8,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 508 [3665896209120869553,3310571097725586207,9430317914739444776,16196928157728798260,6921868853376265712,445281371765091829,9430326329722473484,16081342916045710644,3131804031843694466,219313184675965867,14310238327792741874,11782225003001949680,4680382453532013059,11592443611857477453,17384703404174648626,1106497216856089645,12974660454140190900,18063237578100701856,9430338934482041373,5472440127666910126,18411523749751303667,5425523313727047981,1563678313412763650,15335146916106524081,2967297941248635380,1852812191363994335,1102427305374852978,16485621680367480304,16093663797648362992,5481593372127053698,1246455396184572639,5523715483240435276,16101482208499280972,3314511748952619906,4912350271400287017,7455242266134402646,7749335600132219430,2316631787822615310,6968245042813909424,7455275251437462923,4290571086311667299,3904049915739736939,18073201166893681547,10583272673541577005,13225794004379732854,5515692982921982440,15289141466281807499,7780769572514738571,16345694859801319051,1266430916088063312,13371996377608748473,5094883093257236925,16317868883614983524,3124123908449838400,1032646729640618795,16337139652226075467,8613466325977970097,12858397520309854722,15358889443213386675,10583234489933577010,16306209494806713277,10583231472594286003,237255465]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w46,w8,w3,w21,w38,w234],[w0,w6,w8,w3,w21,w38,w234],[w0,w8,w3,w12,w21,w38,w234],[w13,w0,w8,w3,w21,w38,w234],[w7,w0,w8,w3,w21,w38,w234],[w0,w109,w8,w3,w21,w38,w234],[w0,w109,w8,w3,w38,w234],[w53,w0,w8,w3,w38,w234],[w31,w0,w8,w3,w21,w38,w234],[w0,w16,w8,w3,w21,w38,w234],[w0,w8,w82,w3,w21,w38,w234],[w34,w0,w8,w3,w21,w38,w234],[w0,w8,w568,w3,w21,w38,w234],[w570,w0,w8,w3,w21,w38,w234],[w0,w8,w227,w3,w21,w38],[w53,w0,w697,w8,w3,w234],[w5,w8,w41,w3,w21,w234],[w46,w5,w6,w8,w3,w21,w234],[w46,w5,w8,w3,w12,w21,w234],[w46,w13,w5,w8,w3,w21,w234],[w46,w7,w5,w8,w3,w21,w234],[w46,w5,w109,w8,w3,w21,w234],[w46,w31,w5,w8,w3,w21,w234],[w46,w5,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 298 [12926285680088532079,1825394008734499853,5425436782005499281,3310210600300371826,6498121722924758074,17417287689248879899,11736224518422428205,4268005843653573448,13057255503958234805,5428792296708852564,4295672302991510286,12345392484364667707,12986775261965208395,13057114779161416627,13070654710806073814,4299299344481203158,16076510826137313063,13103836585125805218,11736268676271428566,17416100767493727358,12804542186654731053,13384640690763673084,3310621384900287249,1851141846955384618,18132300802275613467,16101058036641225261,11737307882756731314,5113717388566487299,11045819925215484171,12889103319291846485,16130493458181971813,7307005591741978290,10028945254914792278,2108624666549598394,241420727281978219,12889226464711598043,12]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w46,w34,w5,w8,w3,w21,w234],[w46,w5,w8,w227,w3,w21],[w249,w5,w0,w8,w3,w21,w234],[w31,w5,w0,w6,w3,w21,w234],[w5,w0,w6,w8,w82,w21,w234],[w5,w0,w6,w8,w227,w21],[w5,w0,w8,w3,w359,w21,w234],[w5,w0,w8,w3,w554,w21],[w5,w0,w8,w3,w235,w21,w234],[w5,w0,w8,w3,w375,w21],[w13,w5,w0,w3,w21,w45,w234],[w13,w5,w0,w8,w82,w21,w234],[w13,w5,w0,w8,w227,w21],[w5,w0,w109,w3,w45,w234],[w5,w0,w8,w17,w3,w21,w234],[w5,w0,w8,w17,w21,w234],[w35,w5,w0,w8,w21,w234],[w5,w0,w8,w227,w3,w21,w45],[w5,w0,w8,w3,w21,w266],[w5,w0,w320,w8,w3,w21,w234],[w31,w5,w0,w8,w227,w3,w21],[w0,w8,w82,w3,w123,w21,w234],[w0,w8,w3,w123,w21,w234],[w221,w5,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 401 [16071406792221783357,4264342297634535826,14636304861829902569,7723094792807242496,16126033406822232799,17632472585648955058,17297250785418206977,12973782846910438445,182435039608778691,4268319785654330079,12804212800036724732,17560577021610503667,11736157746665692205,2842350369647584563,10392999718436964395,17805855492955748762,3311472095077447981,13295385274674137932,17984202641909145346,7726870938082458096,8948079351480500959,16094789680472048351,17502028786953824706,13169568484423313933,268143256532428984,13308945779659586443,1030104112247471059,13449073097465678651,154535552823791172,1987990548749444384,2789041794451161823,12836860119028122335,17344573564275804741,18171460184432733229,483198038136091575,5353162381520814148,17959084475964692468,12747900242777546029,3105560784044510149,5242998154794932649,3310711220080926612,15194929164821061437,16083712025491680755,15194906907038840274,6225432586160521463,12889088099428988477,3311106436736232953,15194954180785562461,12370028584484285944,16077907658876597547,3609558113974994]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w5,w0,w82,w3,w24,w21,w234],[w5,w0,w3,w24,w21,w234],[w111,w5,w0,w82,w3,w21,w234],[w111,w5,w0,w3,w21,w234],[w5,w0,w8,w82,w227,w3,w21],[w5,w0,w8,w82,w227,w21],[w0,w124,w8,w3,w21,w234],[w5,w0,w64,w3,w21,w234],[w36,w5,w0,w3,w21,w234],[w5,w0,w8,w3,w21,w402],[w61,w5,w0,w8,w227,w3,w21],[w126,w0,w8,w3,w21,w234],[w5,w0,w8,w3,w333,w21],[w34,w5,w0,w8,w227,w21],[w5,w0,w8,w227,w3,w348,w21],[w5,w0,w8,w227,w3,w21,w315],[w311,w5,w0,w8,w227,w3,w21],[w8,w127,w3,w21,w18,w234],[w0,w109,w8,w127,w3,w21,w234],[w0,w127,w3,w21,w45,w234],[w53,w0,w8,w127,w3,w21,w234],[w53,w0,w127,w3,w21,w234],[w0,w8,w698,w127,w3,w21,w234],[w0,w8,w3,w21,w128,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 450 [3310341452262616563,12826298664806730669,1250646895385063600,12734687567386420827,3508515022142516720,18433799847270019851,5433087934794284333,338611422260147766,6572082964932479758,18001938512466500369,1985293524844355117,12952021436028057377,3310511092090664659,15826457311219641725,17786776372336479254,3311197627486162221,1954049800947055581,4480504260525243163,8599191811026867798,12989149586314830421,5424434527353484211,5094613180106892470,16808475810900453990,10572343823115122464,17302866815475075476,8578903970632074253,13455263320021235542,16410469288876684210,17522117652258098834,11105763687271221805,4484305084248439611,7798972375180484831,4312810106950683531,12889039297519532209,9807497601689188766,16347888723833447135,1953180027056271794,13142597585732874681,25210361581318327,5780338095244456117,17934141904674429189,12012989227494448685,7365138261400251243,13703885093479787043,7398523284236249707,7740380833820888427,855171543408259840,6221234952406261942,18366487947419952554,12369895807231786541,11179]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w22,w0,w8,w127,w3,w21,w234],[w22,w0,w8,w3,w21,w234],[w0,w8,w127,w227,w3,w21],[w44,w0,w8,w3,w21,w129,w234],[w0,w8,w3,w21,w129,w234],[w699,w0,w8,w3,w21,w234],[w44,w0,w700,w8,w3,w21,w234],[w44,w8,w3,w21,w18,w234],[w44,w0,w8,w3,w21,w45,w234],[w44,w0,w3,w21,w45,w234],[w53,w44,w0,w3,w21,w234],[w31,w44,w0,w8,w3,w21,w234],[w44,w0,w8,w82,w21,w234],[w34,w44,w0,w8,w21,w234],[w44,w0,w8,w227,w3,w21],[w8,w3,w21,w33,w18,w234],[w0,w8,w3,w33,w45,w234],[w31,w0,w8,w3,w33,w234],[w0,w549,w8,w3,w21,w33,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 484 [7365168115342849643,4808360828969580323,17362185435853237748,16076568328232705837,18078257211806750946,7813994030083853869,2382173300653494903,13171960960915893262,7230041479277864628,8368888101731612004,5422102997857432690,13066268717588622155,6146137281904555620,12877111756659536971,12949050371506222258,7371098150419510275,3311655081581170693,7740416155211857999,3312851374904954060,10317180277833785199,15326608030513623775,4261729844605965557,3797461375976272475,12830310477310356317,13543132972939915814,16588365694043075764,5414651330292921904,13020751271045061483,13172020912290949940,2172829333141631750,17447163433625264708,12745868003288837933,13203211750288868275,13165628871496135603,13167697924407408307,2844334443436815798,1330597576306098866,11068506046429590239,3310773745522519538,14928852513324153775,6075884621452806980,5073589643115758419,7714183550201703929,5423653392256205824,18443048899202793476,13092215129255575613,14772409337528081221,5425463186517089115,4463634437225120735,5334178605089185840,15349357400582649012,9]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w0,w549,w8,w3,w21,w234],[w130,w0,w8,w3,w21,w33,w234],[w130,w0,w8,w3,w21,w234],[w0,w8,w82,w21,w33,w234],[w34,w0,w8,w21,w33,w234],[w0,w8,w23,w21,w33,w234],[w0,w8,w227,w3,w21,w33],[w0,w8,w3,w21,w326,w33],[w0,w8,w3,w21,w326],[w0,w8,w701,w3,w21,w234],[w702,w0,w8,w3,w21,w234],[w703,w0,w8,w3,w45,w234],[w20,w15,w8,w3,w21,w234],[w15,w8,w82,w21,w18,w234],[w34,w15,w8,w21,w18,w234],[w15,w8,w227,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 483 [13582657762162461526,8235759690893358260,13453012171854492455,13115572054311350970,11820644196657004771,6514461119187120308,3113785213451921934,16089774921804917675,4612291525605193987,6934967291191783616,6567851219316121636,4613572781754417186,12836449726396616944,12996063629711984053,5827750637774717478,2356583288439586292,3325260004837040142,16174970188228369791,16085468029881815152,2500028377309888226,63644147689633835,6583018155968458978,17625318408798712987,16077918790471118637,2604684154649199875,13475860000455678734,11068701065995824677,11236250145385723314,4970608076043201433,16094499155646229499,6221210698045897475,3902211239806239203,7302041625577597795,3127202610812514867,231006294342609835,2535533628374068785,16073728698078995051,6730197901668912387,6764175697065991950,17311263807414460253,12831845028455257055,3316537208775585270,17311263807194037099,288484023246172384,572765753284782862,89498861925526302,17982360909848970928,1153204842284027693,10383912323762912000,11170905611351673736]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w0,w8,w131,w3,w21,w234],[w15,w0,w109,w8,w3,w45,w234],[w132,w0,w8,w3,w21,w234],[w15,w0,w8,w227,w3,w21,w45],[w133,w0,w8,w3,w21,w234],[w53,w31,w15,w0,w8,w3,w234],[w53,w15,w0,w8,w227,w3,w21],[w0,w134,w8,w3,w21,w234],[w46,w136,w8,w3,w21,w234],[w46,w137,w8,w3,w21,w234],[w46,w8,w3,w704,w21],[w0,w8,w3,w21,w139,w234],[w705,w0,w8,w3,w21,w234],[w0,w8,w3,w21,w47,w234],[w140,w0,w8,w3,w21,w234],[w0,w8,w17,w11,w21,w234],[w0,w8,w3,w142,w21,w234],[w0,w8,w3,w704,w21,w45],[w0,w8,w3,w11,w21,w266],[w0,w8,w3,w143,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 457 [12817332934309371295,8597618190747847524,2162496082116044341,7692084343458698207,13210292668659881323,13455263332739471222,16077405661365280242,3313209924921455891,17504979319308607407,6153931536342929725,12877561984166618678,16100718247698152122,8159953800547661843,8772082142852018763,5793042406560378354,6302060515275694031,7196800220849190499,217967315296306716,16345301795990477104,1814953975747596288,11177381889083302033,1953315254894664475,12745281875208134153,1010784506059379540,3146797101962409035,12875873962877281622,720670869860563642,3143759322048123731,16573810013914246059,3143770625211507360,50137739460730923,16310671921352147616,4770777783324729410,3110655835288658530,11194171874575299755,8247696346929438213,12972698078354353008,13423554369855133109,6569392151631831701,6200898322371048884,5766338314142605398,3001019446528]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w53,w0,w8,w3,w704,w21],[w0,w8,w3,w706,w21,w234],[w707,w0,w8,w3,w21,w234],[w8,w146,w3,w21,w18,w234],[w0,w8,w3,w21,w147,w234],[w148,w0,w8,w3,w21,w234],[w49,w8,w3,w21,w18,w234],[w0,w49,w8,w3,w21,w48,w234],[w0,w8,w3,w21,w48,w234],[w708,w0,w8,w3,w21,w234],[w0,w49,w8,w3,w21,w45,w234],[w0,w49,w8,w82,w21,w234],[w53,w0,w8,w3,w149,w234],[w0,w8,w3,w709,w21,w234],[w710,w0,w8,w3,w21,w234],[w53,w0,w8,w3,w711,w234],[w8,w3,w712,w21,w18],[w0,w8,w3,w712,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 449 [9811979583746692507,7307724873818571819,32214187961746229,13452721763836572497,3698149237143724730,14430758239908533,6125089771244359731,653462529362821168,795842038381928203,11677282007874101728,12876559484726563410,16574202474427820970,13455263308432483072,17511491125620919810,6828302358711157053,66687708249038533,13924565786944397548,5230897148356211888,12817339466877320688,2820415413995046404,12342874209361010183,12746596521065458603,12538789623577463588,16171136683083699167,7453985541250221937,11880608011824598534,16357130292519740384,3918993723650352033,13455262185444582970,13128945602546521442,3459666898037947058,4000811213807875,2164432188397850682,13105494572826041291,7834488403721281036,482413043313410062,13188553307370553630,482033285690734258]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w53,w0,w8,w3,w712,w21],[w0,w8,w82,w712,w21],[w10,w8,w23,w21,w234],[w0,w8,w3,w152,w21,w234],[w10,w0,w8,w17,w21,w234],[w153,w0,w8,w3,w21,w234],[w10,w0,w8,w219,w21,w234],[w46,w8,w155,w3,w21,w234],[w0,w109,w8,w155,w3,w21,w234],[w0,w155,w3,w21,w45,w234],[w53,w0,w8,w155,w3,w21,w234],[w53,w0,w155,w3,w21,w234],[w0,w8,w713,w155,w3,w21,w234],[w0,w8,w3,w21,w156,w234],[w157,w0,w8,w155,w3,w21,w234],[w157,w0,w8,w3,w21,w234],[w0,w8,w155,w227,w3,w21],[w0,w8,w3,w21,w158,w234],[w714,w0,w8,w3,w21,w234],[w46,w51,w8,w3,w21,w234],[w51,w0,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 470 [2787982165124690358,482976335955241819,6566466719256150286,2187381490533802526,8482672963608937906,798226752311155470,2172339080048731406,16165202745387524576,2677022770310898529,12333999744656748037,4463243299346164587,6175098292773331169,7365168120667971589,13455263331483014435,12835261157164088834,10055261580952951589,28227455766824454,10040978474225845302,6139877660391985636,4621783869832178211,5377898100887245034,5918819604736716804,12274092685480576395,13449027818406442662,11769079742545441458,12260894083897447950,2584971920901122859,8770649340051078643,18380279870105226187,10047779445259571773,12745770940207141495,13021391225650178888,8390894685874508628,12991560435398681567,6104114361260487346,4951276114752719630,10035228655915608875,17345808077484131979,3891217716564685373,13309342757002777412,6075606634074213192,2584927913734455892,71611577]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w53,w51,w0,w3,w21,w234],[w51,w0,w8,w227,w3,w21],[w46,w8,w3,w21,w39,w234],[w0,w578,w8,w3,w21,w39,w234],[w0,w578,w8,w3,w21,w234],[w159,w0,w8,w3,w21,w39,w234],[w159,w0,w8,w3,w21,w234],[w0,w8,w227,w3,w21,w39],[w0,w8,w715,w3,w21,w234],[w716,w0,w8,w3,w21,w234],[w116,w8,w41,w3,w21,w234],[w46,w116,w8,w227,w3,w21],[w0,w8,w160,w3,w21,w234],[w0,w161,w8,w3,w21,w234],[w116,w0,w8,w227,w3,w21,w45],[w162,w0,w8,w3,w21,w234],[w53,w116,w0,w8,w227,w3,w21],[w163,w0,w8,w3,w21,w234],[w8,w164,w3,w21,w18,w234],[w0,w6,w8,w164,w3,w21,w234],[w0,w8,w579,w164,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 487 [5413972226975403603,12989308536566887604,2493739712950940595,17376990415179974699,13311712174369624637,16080296956580825889,5342359371322210339,2584860243468150016,6418075114866434060,5428609185031778768,12843687608197670070,12334010635744594763,13019998554024061867,11991491130534542832,13455263320021038890,18240668427960053938,14628168651242201661,10055195474721272064,1018142831097488351,3847589376421203488,3698149116681060382,3915142115419140789,13455263328042645283,13310582973002679090,17753201825914437104,4664338772401037885,3737972563663878548,10441323649649471488,11176131886617243675,15051059700290293915,6102905630136559793,12876729452001756491,12994122173508663994,6230527105708662344,10055178609345909940,10027460842796028895,3842526329039882523,3146796967240492918,10498607111153955300,6941461013588074279,12876729452002126422,28813839041739450,1465153340498265139,3737706303352472606,38748960522337]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w0,w8,w164,w227,w3,w21],[w165,w8,w3,w21,w18,w234],[w165,w0,w8,w227,w3,w21],[w717,w8,w3,w21,w234],[w0,w6,w8,w166,w3,w21,w234],[w0,w8,w166,w3,w21,w234],[w7,w170,w0,w6,w8,w21,w234],[w170,w0,w6,w8,w227,w21],[w0,w169,w8,w3,w21,w234],[w718,w0,w8,w3,w21,w234],[w170,w0,w8,w17,w21,w234],[w0,w719,w8,w3,w21,w234],[w8,w41,w3,w21,w18,w234],[w16,w8,w3,w21,w18,w234],[w8,w178,w3,w21,w18,w234],[w46,w6,w8,w3,w21,w18,w234],[w46,w7,w8,w3,w21,w18,w234],[w46,w109,w8,w3,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 485 [11029597080973414043,3136804492981384159,1153246343488222175,1465153340498273838,1469879924397637662,3136804495080233883,11024982978093721458,16171096626953314363,2166762613761982033,4464758155557999075,29105232501167667,3146796967198533218,4463844532846023136,9809878010033086515,7478158879155798018,2473151460777395557,7302056842899403445,12334043492244415830,5710582138738518955,12836859835595360780,7306262820674527301,13056870416359248693,17753474710810311346,795800901184611133,12684310906603516895,13056792068292423856,3737850517935723344,12734829404386180601,10427642056787836400,8863219747110400991,13786957939330666963,4890632384565842747,2097845380658970801,16088051910976947167,4890737937560491331,4463269205081953895,17571150046227532676,229699355125654589,16175555510929666133,7475612955103715217,4464813115525841887,4464577630132744196,17355734136098381780,7013194707095192893,6751815244741282571,13123367203324116469,235050516295125808,3836488338365600515,298909725]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w46,w8,w3,w18,w45,w234],[w46,w53,w8,w3,w18,w234],[w46,w31,w8,w3,w18,w234],[w46,w52,w8,w3,w21,w234],[w46,w20,w8,w3,w21,w234],[w46,w8,w82,w3,w18,w234],[w46,w8,w3,w18,w93,w234],[w46,w61,w8,w3,w18,w234],[w46,w34,w8,w3,w18,w234],[w46,w8,w23,w3,w21,w234],[w46,w8,w23,w21,w234],[w46,w54,w8,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 463 [5058386962125205732,4914287289385174373,17583184702947480543,5110475033073902909,7573669298408019542,4890643391413773637,16068917347399713593,40841798663563347,18038006185001738052,3458958798230916365,798002497748743182,820511883947737102,16558903994499513555,3508557045675593137,18110063766066139417,3879355559462749501,11834885683525127773,12685995142111255893,1266414460372147517,4464357223953677817,883899531100676085,1602704271222038595,4890684224387048415,3314861742893499150,9456980037133024753,12992979828225359876,3675007711928794622,115127939847554560,4890703613767582129,5792526598292114949,10035196464421496325,1239349735141359091,3678368005816791219,1081132457577886129,1757493543182941683,3473978057821335793,4466925763892888326,6750910949955461014,15787823360863767605,16081236494961740049,882923496314768227,4463282786749068255,12736656608072884438,4903786004955414013,17312052483730813632,17415895245730379325,17599508799107635005,1088493700487640272,16189626041147522573,1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w46,w8,w227,w3,w21,w18],[w46,w8,w3,w21,w261],[w46,w6,w8,w3,w18,w234],[w46,w8,w3,w12,w18,w234],[w46,w13,w8,w3,w18,w234],[w46,w7,w8,w3,w18,w234],[w46,w8,w227,w3,w18],[w226,w6,w8,w3,w21,w18,w234],[w0,w6,w8,w3,w18,w59,w234],[w0,w8,w3,w18,w59,w234],[w249,w0,w6,w8,w3,w18,w234],[w249,w0,w8,w3,w18,w234],[w171,w0,w6,w8,w3,w21,w234],[w171,w0,w8,w3,w21,w234],[w20,w0,w6,w8,w3,w21,w234],[w0,w6,w8,w82,w21,w18,w234],[w34,w0,w6,w8,w21,w18,w234],[w0,w6,w8,w227,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 467 [137751480957615609,1475524268329262,13059859086944195551,10419360446961142731,5061466549070580542,7196693966457082080,11068690364513332747,1275004338940000667,1459607182352387854,1953323175673704889,11176546355136132063,2046169008519901638,6191335730103640518,17072032382276671980,8349523342201877471,17333053558157658056,1009000792834742077,1160116731527618571,626007543896911899,1950072680256379918,18145016917633571073,820454257219118909,13065137960177904907,17343555726307037584,11074545807148431165,11027355855377512859,8592294641617768672,2002895936119103232,13338285065568504603,16098992477383098604,5095187958312349043,3419321884091729003,6918655388295654235,5404397293552420420,4463212224764330571,5022739931939087896,8923669288187544004,6981533090522722530,9596590399295594294,2644934461956685855,17371373181767655455,13238250999238734081,8537433318827245040,3919017189706872661,13240236967061072683,795989157271699143,17835344588126389215,16116199408413935677,14428958562871675779,6358504666877094763,4467152874832233439,4463717333607345144,12684302284102327144,2428003715494919671,125836133368799]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w0,w6,w8,w227,w21,w18],[w0,w8,w23,w12,w21,w234],[w0,w8,w3,w359,w18,w234],[w62,w0,w8,w3,w18,w234],[w0,w8,w3,w172,w21,w234],[w0,w8,w3,w554,w21,w18],[w0,w8,w3,w12,w21,w261],[w0,w8,w3,w63,w21,w234],[w0,w8,w3,w375,w21,w18],[w13,w20,w0,w8,w3,w21,w234],[w13,w0,w8,w23,w21,w234],[w13,w0,w8,w227,w21,w18],[w13,w0,w8,w3,w21,w261]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 475 [18187215067565522043,8865685510232721551,537017994194436156,2899754608225229614,4463907462729711089,16075948486744341576,14035536355803771539,4340407079325411375,2307283392718310155,2716198486948192843,7148934451910861403,13448645736565629795,7350168759296264048,318425947893555424,1010904916047457086,362065150348036932,6291727691664392368,12333999332715335175,16144156414215695115,12685248207387631249,515480785714297763,13332919352893870775,16555145049279148208,2357000745601314993,12733280002082161682,14578961013030433205,3316063642738630156,5911833005038801887,16077295791559213138,16102170769173116307,12360478799244212115,10511666486563122091,13767305109548105758,6625061133954399732,1117658154825877287,11042247624662749327,7710414353060460320,12851916684660843020,11822098090425541,18171463932674253431,12395884226301201904,14723076062526739423,10016195493581372922,17562564869925322224,14422981482505218365,11239593086717309066,12876147669578659257,18213316336546854335,6560353070424577325,4464671398257490779,373433]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w0,w8,w57,w3,w21,w234],[w7,w0,w8,w227,w3,w21,w18],[w378,w0,w8,w3,w21,w234],[w0,w109,w3,w18,w45,w234],[w20,w0,w109,w8,w3,w21,w234],[w0,w109,w8,w23,w21,w234],[w0,w109,w8,w3,w21,w261],[w0,w52,w3,w21,w45,w234],[w20,w0,w3,w21,w45,w234],[w34,w0,w8,w3,w18,w45,w234],[w0,w8,w23,w3,w21,w45,w234],[w0,w8,w23,w21,w45,w234],[w54,w0,w8,w21,w45,w234],[w0,w8,w17,w3,w21,w18,w234],[w0,w8,w17,w21,w18,w234],[w35,w0,w8,w21,w18,w234],[w0,w8,w227,w3,w21,w18,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 489 [12949321609546971963,1025542486153359539,13453012288421575506,3443313195357549242,7165933680629887515,2842445736532202806,2115895416245138771,230212575774645597,135422737746239025,288469236261860403,1446193407612728336,363176747465528163,4818952695506011829,6566911262770937330,17339948185044250635,3310662022446797137,3103361809911046645,12762800980281700635,3460248052507037631,3043854609296539827,5997285077049166667,5096480077838527285,1055049842652602282,11808166301510005611,4465522044506357238,4465895519212003226,17423287549144654010,4466906583628147261,6075606604953312234,17297193937784867908,4785705672451086653,16076511413199041090,2717272444480910003,17584030997241246244,16158921258021440317,7244119557344515137,4626414935533335909,2317000712578970962,7720779119371959792,16087988470595405492,12685310516123272531,2605231088876522304,11186375291544264484,2468635992392381407,3448551387553883,455953195572049003,4902812762795961102,17620413579842532319,11808156866397697341,18004052091093007857,17355252252136172349,30352996330301]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w0,w8,w3,w21,w261,w45],[w0,w8,w3,w21,w18,w266],[w0,w8,w219,w3,w21,w18,w234],[w53,w0,w52,w3,w21,w234],[w53,w20,w0,w8,w3,w21,w234],[w53,w20,w0,w3,w21,w234],[w53,w0,w8,w82,w3,w18,w234],[w53,w0,w8,w23,w3,w21,w234],[w53,w0,w8,w23,w21,w234],[w53,w54,w0,w8,w21,w234],[w53,w0,w8,w227,w3,w21,w18],[w53,w0,w8,w3,w21,w261],[w0,w397,w8,w3,w21,w234],[w31,w0,w8,w23,w21,w234],[w31,w0,w8,w3,w21,w261],[w0,w52,w8,w82,w3,w21,w234],[w61,w0,w52,w8,w3,w21,w234],[w0,w52,w8,w227,w3,w21],[w20,w0,w8,w3,w398,w21,w234],[w20,w0,w401,w8,w3,w21,w234],[w20,w0,w8,w82,w3,w21,w234],[w20,w0,w8,w3,w21,w93,w234],[w61,w20,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 498 [10708245283202811572,16235076292985204917,13813630549235064640,5527006701157636933,10499046503260832436,10439641429647332500,12267229947935066910,6574680120853115995,11210218895372467705,6043556601114311097,6565190458483757624,5419426100840125618,12919502625644524724,4464310998858322867,483198339200666261,3187972851886371632,4463283576267095540,14114000514918845530,7799660662514507522,5439290551797031499,4465815868475170560,16077851512615027884,7729780210459102147,4673678669130974212,35962688550858763,16189746045000111431,2035047115183947848,17559716632708455323,16072570783802539069,4676224810978506179,3117717239956052379,13812837228955245339,2107113720823985183,16149357636969780790,3636416345515564593,72957796545639253,15266960847561297488,49739372642173442,4412947162442238782,12772659003927893279,12732433826774604575,15275078674690031120,5407541348216851795,4254129441823052767,1962385517367769520,13295384426861289419,1853533024947413938,17415898809558317883,4464577030381063485,6747094562215550813,14011721807766044149,17929920484269317456,4464890469370768445,145834537538379181,4470109]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w34,w20,w0,w8,w3,w21,w234],[w20,w0,w8,w227,w3,w21],[w0,w3,w24,w21,w18,w234],[w111,w0,w8,w3,w21,w18,w234],[w111,w0,w3,w21,w18,w234],[w274,w0,w8,w3,w21,w234],[w0,w8,w82,w227,w21,w18],[w0,w64,w8,w3,w21,w18,w234],[w0,w8,w23,w21,w93,w234],[w0,w8,w3,w21,w261,w93],[w0,w8,w3,w21,w18,w402],[w0,w224,w8,w3,w21,w18,w234],[w0,w8,w260,w3,w21,w234],[w0,w8,w3,w333,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 481 [15267103598857891319,89494147064263100,13343901867764011999,15266959437671281081,1853532683907305077,14698972914329434415,16137872995458814943,4464091836666739843,17095094448944782140,7196524275755430368,2355998334610640433,13405985396577394720,6152727822179808016,3314606028916872374,17636048528451042582,16074948937714404669,18251732758669808099,17531725128430509899,2319303359693272637,18252298830594642400,7157157924902409649,6158203022121609803,15615062595172217527,2166762682669008563,1577349555178800095,2168151592722593265,1495502625538272635,16073597617775600607,7876019449103324387,16099557304400338797,9404198962522355171,4924218127411306349,5423562472177361887,2789006780560696287,44541169300226050,16310671921383634699,5015701228282473282,6563346320359415803,12877395203042906657,10461304020581855925,15266996282515841424,10380920777992315163,6221207800983499449,12696455856937919455,16419978985058680308,1084295420892298748,866577149077054307,18035690216628302560,6157934053761804349,13452721763841359351,17947405532038116026,4121671146106124705,13411503153155608121,2836038451396951539,10596427525398902535]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w34,w0,w8,w23,w21,w234],[w34,w0,w8,w227,w21,w18],[w34,w0,w8,w3,w21,w261],[w0,w8,w3,w68,w21,w234],[w67,w0,w8,w3,w21,w234],[w0,w8,w230,w3,w21],[w0,w8,w23,w227,w21],[w0,w8,w23,w68,w21,w234],[w67,w0,w8,w23,w21,w234],[w0,w8,w230,w23,w21],[w312,w8,w227,w3,w21,w18],[w332,w8,w227,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 448 [16069037037839246592,17514317693390556131,4463220063497307693,2170770661070582390,14861301394079544287,16419861393172139505,4463365661981144063,16075793556735507231,1097498026295826531,17370149368908084145,1264130581569474365,16014220879975878885,3103291696204551601,16243176975457521451,1562997123278943665,6242188859900032434,11593006689457998678,2497060529477501919,13453003238808450215,13052107143812702906,12331620263641032564,5461823234312461070,11808194454217809868,2518601954742903995,16302515098672110482,16293507899417369489,14114224056278007281,17501584272529735608,7124637208728506173,4466652401803076023,17306808848847085750,3076207077062859325,16190971109836991154,12704854020559613425,16288150849592538368,153316875466305712,16558613101149532228,147248849553931760,17360468033431019588,4466658426337867309,14114274901164602102,12836652977590308397,16292851569944998332,1947593519567846585,16071726331145876962,11395184440872137395,17572929145683375071,14668672534997819830,2016836363836710779,4465240739871176987,10321680367732095775,1706865474712583673,12723759437665989599,12876557882087289275,13596979371145313788,2489]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w0,w8,w227,w3,w348,w21,w18],[w349,w0,w8,w227,w3,w21,w18],[w0,w8,w227,w3,w21,w18,w315],[w243,w0,w8,w3,w21],[w319,w0,w8,w3,w21],[w7,w6,w8,w21,w18,w234],[w6,w8,w3,w21,w18,w59,w234],[w6,w8,w3,w18,w59,w234],[w8,w3,w21,w18,w59,w234],[w8,w3,w18,w59,w234],[w720,w8,w3,w21,w18,w234],[w249,w6,w8,w3,w18,w234],[w249,w8,w3,w18,w234],[w351,w8,w3,w21,w18,w234],[w171,w6,w8,w3,w21,w18,w234],[w171,w8,w3,w21,w18,w234],[w6,w8,w12,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 454 [13270728480940331449,10156707597121520129,17878023991094646811,10964060748966911805,9403021208080585145,16765668322095313179,10657798830862273201,4465348885895301915,4466924179017558073,16293611014162485005,7124446237341835957,12930924275507798463,2107121348701265441,12745382522431595259,16194294108137172999,558151545010536448,4903992344442748351,351032810393306335,16103500411833921537,1043480850093031155,306491597497559836,4612882621882445872,4629771068615179599,1447349688501294678,4931527318207232913,13740487480937284831,17312013224341583799,16069982585433600077,5618153468875748356,17315776193039319264,1246932720920950708,17311907354094991284,4746953545508860237,16154779064560665056,141775955617205744,1010971356748373883,12683848350609472379,16149405876585641918,1503922931397381617,1157953562612866585,2169632069537961183,8867138735021214843,17008701135527902003,17040461340071498975,14823518729830103931,16071970481717624510,2656858227979710468,6191412307530419888,6999965338025910139,16071952413027433270,12980745433138512420,2657102319577857735,10542355139995520502,17000223089733805279,14001110762685932767,1011903661721406960,16933546697337729248,15440643302623]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w6,w8,w3,w21,w18,w45,w234],[w53,w6,w8,w3,w21,w18,w234],[w6,w52,w8,w3,w21,w18,w234],[w20,w6,w8,w3,w21,w18,w234],[w6,w8,w82,w21,w18,w234],[w34,w6,w8,w21,w18,w234],[w6,w8,w23,w21,w18,w234],[w54,w6,w8,w21,w18,w234],[w6,w8,w227,w3,w21,w18],[w6,w8,w227,w21,w18],[w6,w8,w3,w21,w261,w18],[w8,w23,w12,w21,w18,w234],[w8,w3,w359,w18,w234],[w62,w8,w3,w18,w234],[w8,w3,w172,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 432 [5616123989453701952,3749158935827573523,17317883402404377823,154493856637743181,16069051021344631819,16095043593740089348,12684165009560696116,16103480318774562567,3809796798209831716,12723599100686044674,3809772325596028679,14073180615102824634,17572765178569601248,16132261033472745230,930139849421860,5836160303444739039,8863278340475943680,13408587214776978932,13052803826796353463,13886769945644216759,5618161034768633342,12717017375337839603,5620123863189684400,12704074145419288580,1951270295186620896,13330671303829806875,938119846527744279,8890754314846842896,4962820587462516859,7439366075302223363,554359954265845984,1503929266027355121,18226434893336076054,16103608163846381435,5617753311174063172,231054754907716468,17321774352894801119,18226997843111674957,6043729879755972475,12735281133615301360,16077486663952296720,1035474666574814228,13744617430605360363,13705825768340061888,17071997730073476791,1009053396197361935,16119594663224806155,5616235937776274500,5620124962061856996,17297775313859313908,16221415269587804749,1157953781656198705,5616303403238896414,6775118110203699477,13524505758582653963,17533884981758451456,50759289231656269,5815566635692150965,7353079895360733264,1228099877172457475,920329]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w8,w3,w554,w21,w18],[w8,w3,w12,w21,w261,w18],[w8,w3,w63,w21,w18,w234],[w8,w3,w63,w21,w234],[w8,w3,w375,w21,w18],[w13,w7,w8,w21,w18,w234],[w13,w52,w8,w3,w21,w18,w234],[w13,w20,w8,w3,w21,w18,w234],[w13,w8,w23,w21,w18,w234],[w13,w8,w227,w21,w18],[w13,w8,w3,w21,w261,w18],[w7,w8,w3,w21,w73,w18,w234],[w8,w3,w21,w73,w18,w234],[w209,w8,w3,w21,w18,w234],[w721,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 410 [701166888158383600,5617079527640271646,13515502957383508212,3318003985382069471,863559781658070011,6115677961188143374,1948681385681685268,13524520446670715163,6115607217442589440,5790720465940827336,5617080160843776736,17294779350584188853,17676050079657088333,5616099647707416849,919408186028248086,16126341666316803886,7371816310978508132,744465061273123771,7268975060199989150,13527516817468026976,13357128271729675771,18379161826767182779,16095303346887647216,13383542840720490612,2656854438456020475,16156186409393195789,63244244071014579,7268558582951803733,16095515925495417614,5616001887828556116,554038746491969335,11911454491269128203,12715033848385837824,17428991366016270512,16106928317526927181,17294082881287485812,75999381087518802,8421615089896185678,5617080306872597435,16077292619774602279,16121669212531719540,859039257475419764,11506945261491732747,14770415194627527903,13816674979979289823,8421466300870425807,18144102381397691903,217298905372343244,4629772848389627395,5693676123395286358,16110517248595419213,1027348755567739012,1804548403917164043,1012143864667835281]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_32 : List (List Nat) := [[w8,w57,w3,w21,w18,w234],[w53,w7,w8,w3,w21,w18,w234],[w7,w8,w23,w21,w18,w234],[w54,w7,w8,w21,w18,w234],[w7,w8,w227,w3,w21,w18],[w7,w8,w3,w21,w261,w18],[w378,w8,w3,w21,w18,w234],[w378,w8,w3,w21,w234],[w109,w8,w3,w18,w45,w234],[w109,w3,w18,w45,w234],[w109,w52,w8,w3,w21,w18,w234],[w20,w109,w8,w3,w21,w18,w234],[w109,w8,w23,w21,w18,w234],[w109,w8,w3,w21,w261,w18],[w53,w8,w3,w18,w45,w234],[w52,w3,w21,w18,w45,w234],[w20,w3,w21,w18,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_32 : LevelN true s17_T 6 s17_d_6_32 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 452 [13065142059659887877,13238631892769793584,5616697778782333936,301742140098338616,306380062076219568,12735826850406009611,49741566213337521,12685233740674742192,12731875504829762304,10376540589193556401,8867589122026082683,1009061070450400027,34621801400610939,10467525178949333983,13741011007432104731,833430572850720944,6184341553152396155,3928510175209655861,4419120975522057715,6715216725695995136,15407625319446813971,3833440743634320881,16365539962092904757,3509201598488121361,811786056486936331,13280535514902028595,2287565488358363360,16083313378266907441,17501243573400386948,1289188447703070797,2166676582013375711,3899285156237991750,17479841295646979083,10727297250848879933,12720502848494795524,2089925648537348865,5615994872285795551,2097923093145395049,1806419409911132481,1194825064084987677,15118847493532414417,63913636360675089,16088040136030499904,12199675562483992724,5617924834349998303,12973520545403389113,15658437444369249344,2181225757694399711,6004762900874085120,11880285418903129588,16445542693840297537,5018381395026003282,30]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_33 : List (List Nat) := [[w8,w3,w18,w45,w93,w234],[w34,w8,w3,w18,w45,w234],[w8,w23,w3,w21,w18,w45,w234],[w8,w23,w21,w18,w45,w234],[w54,w8,w21,w18,w45,w234],[w8,w17,w3,w21,w18,w45,w234],[w8,w17,w3,w21,w18,w234],[w8,w17,w21,w18,w45,w234],[w8,w17,w21,w18,w234],[w35,w8,w21,w18,w45,w234],[w35,w8,w21,w18,w234],[w8,w227,w3,w21,w18,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_33 : LevelN true s17_T 6 s17_d_6_33 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 429 [11880221647215739904,3675089363345096711,222047476566254592,2175243334365211456,16085631772577670367,14882112587824292,16083472807615586078,1009034990487342756,5618434320061124081,1246175420375494955,4658093165926211339,1708235810642741171,13033140277712932340,17343853306419301880,4901297715923364685,16883418859360351243,5455230534553991936,5671403963765535967,18352419517076161838,4818923832773180237,4901092875323786208,5616239786172891360,3754624683329511196,5617136371513901536,17709525153545732346,12898362317584697677,12899586200528694791,16092904289618681607,1259626655112476356,12740417301143031305,8863238333161014279,8929306818514633951,306332206756835339,14186072762919214912,16472282813404302842,14186192886656007860,16077303958477699917,12988575497820851076,13856999912407875248,14186132822266269444,13236594836125863423,6043765779272125943,17848958628371104773,4637948902937742669,4629946999669394767,13494048157315948382,16113120790291469535,15338991242725690068,16169398138157379771,16121564867786001905,16072869881315282644,16076325505370816820,2183667343724248468,14186218862939950576,4489521178691259891,16076528992312943839,631875366556797108,3673412131695615806,112923]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_34 : List (List Nat) := [[w8,w3,w21,w261,w18,w45],[w8,w3,w21,w18,w266,w45],[w8,w3,w21,w18,w266],[w53,w8,w219,w3,w21,w18,w234],[w8,w219,w3,w21,w18,w234],[w53,w31,w8,w3,w18,w234],[w53,w52,w8,w3,w21,w18,w234],[w53,w52,w3,w21,w18,w234],[w53,w20,w8,w3,w21,w18,w234],[w53,w20,w3,w21,w18,w234],[w53,w8,w82,w3,w18,w234],[w53,w61,w8,w3,w18,w234],[w53,w8,w23,w3,w21,w18,w234],[w53,w8,w23,w21,w18,w234],[w53,w54,w8,w21,w18,w234],[w53,w8,w227,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_34 : LevelN true s17_T 6 s17_d_6_34 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 475 [4905556124474538763,3120418472204301323,17648274736607114463,16491423125083536717,1964054438460297489,17369130368254956628,4273339976438257997,17648320845862723396,16464401525457079373,16937497865427176945,10727368686291356683,17586011981872368411,5620128073934740045,14186218725502108923,1446193684046331575,11407047093081161625,4243762232849073161,13582131762758400,40842176765450163,16072798297273335931,5617077586711459923,12899227472427496360,3846367720113221936,16491971503173283317,3459906154315965758,5756971753626611892,16088018188489776910,811832506869236468,10754019718274671839,23732838717519071,6867414311157056267,16088123741664398836,5401187338947524852,17524716664615030260,868637113786294093,5616902381698594191,3887978661649965091,103290741514032,16145974069698780657,3676063257059144513,17745323828735509508,18083495119909302365,17644822210234549727,288333667436983350,6770036691176981983,7562741027061609616,423233215561576884,16087971533653324811,13861499128092948468,64422988825298399,6769387102729929790,4630826595484098800,17501159382527839808,762480314096332365,6768934287660134841,12199672076821651217,17298765208624619280,1166817089707516253,16068967019235575263,2643]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_35 : List (List Nat) := [[w53,w8,w3,w21,w261,w18],[w397,w8,w3,w21,w18,w234],[w397,w8,w3,w21,w234],[w31,w8,w23,w21,w18,w234],[w31,w8,w3,w21,w261,w18],[w351,w52,w8,w3,w21,w18,w234],[w593,w52,w8,w3,w21,w18,w234],[w722,w8,w3,w21,w18,w234],[w723,w52,w8,w3,w21,w18,w234],[w20,w52,w8,w3,w21,w234],[w52,w8,w82,w3,w21,w18,w234],[w52,w8,w3,w21,w18,w93,w234],[w61,w52,w8,w3,w21,w18,w234],[w34,w52,w8,w3,w21,w18,w234],[w52,w8,w227,w3,w21,w18],[w20,w8,w3,w398,w21,w18,w234],[w20,w401,w8,w3,w21,w18,w234],[w401,w8,w3,w21,w18,w234],[w20,w8,w3,w21,w37,w18,w234],[w20,w8,w82,w3,w21,w18,w234],[w20,w8,w3,w21,w18,w93,w234],[w61,w20,w8,w3,w21,w18,w234],[w34,w20,w8,w3,w21,w18,w234],[w20,w8,w23,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_35 : LevelN true s17_T 6 s17_d_6_35 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 485 [10498375912034120721,4754669929100272969,14937864160505250059,4710191290380322271,16165219036420910916,12912349057788195633,5863106929418439472,1591423306122335200,1392548183466183470,80556686820106270,12714046509492875745,12689741966541000199,582616965336576014,1216165765507833614,12795037763794762516,12731870807670742512,76755854669118239,2656984477080084428,1576238778302902450,1576008653956106171,13042526869395344140,1265710853500712880,3522023505362411705,16520431636674961181,13624760329060888051,16071952757773684912,806185977056722660,16071953097566528991,17520655382707302949,4662928701455090269,1027669564245302772,8241007558267973811,1504081732750026207,16082631985669881614,6771649929005873701,942904952871680945,14695630351224477616,18272474948053513439,1576008953761566541,16087524158999736767,849972232527329829,5619408077751973808,1019466201255769493,16109743100328348427,16074294781292797204,17616727902820565557,11440646855649947949,8877542608880056593,13238247773154540524,9380421195607752397,3881924059228664916,6410786317863870262,6770586855640264883,3882018620027821971,6770268540357358652,6773191598058692579,16087778559699327748,12913049330446627141,17416903959152292016,5618437568345433181,5034888447538880505,15081975574501913945,3881821451248328459,11843900861137615600,13057307254137243103,5616170013203844592,15302657442486113647,17317994182765069791,16132841619398268253,6769567608109658437,1969583704738488117,504087598559]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_36 : List (List Nat) := [[w20,w8,w23,w21,w234],[w20,w8,w227,w3,w21,w18],[w20,w8,w3,w21,w261],[w8,w3,w24,w21,w18,w234],[w3,w24,w21,w18,w234],[w111,w8,w3,w21,w18,w234],[w111,w3,w21,w18,w234],[w274,w8,w3,w21,w18,w234],[w274,w8,w3,w21,w234],[w8,w82,w23,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_36 : LevelN true s17_T 6 s17_d_6_36 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 393 [13426602152997990629,10327701658973626112,1953167135424430262,6187677149185070559,5616196911855132155,16086662094239238953,800264030725912564,17322497786687141343,1956354379516703837,7340663286966640411,13338284847864590773,16072797476934622139,1804801347333632309,8421559014810129887,17392331066574523892,18210135626984704795,6772065699994793053,14647216702997520260,16071955486711472075,3881833650344476197,1948714270821391350,17345390624477409550,5616186187309602637,16072167628930867034,16123834379274401893,6771520339418414901,11988003528850661270,7340615723938178527,17644875414230663356,958997348352920382,12912015720455385902,3322924108801422672,3594132322125918387,80517674035110659,2164893267317895649,1602704437983731185,16155289344353964515,8313070216072338993,18240244734282826209,105235486661271549,17466049181729021712,5142532307290240861,135985491272007165,8601295850448516575,16073878367169098465,17343556941218977909,6391512034959464285,16082498640133819957,3881888736863977460,4470515181780263689,16074429758623407601,17923611694977653877,6004197569862887261,2175767018269056531,16282586267470672353,6772962898075459122,602910262158028823,291104358836231664,13236109036583075086,13236507974714469895,2079001607]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_37 : List (List Nat) := [[w8,w82,w227,w21,w18],[w8,w82,w3,w21,w261,w18],[w64,w8,w3,w21,w18,w234],[w36,w8,w3,w21,w18,w234],[w8,w23,w21,w18,w93,w234],[w8,w3,w21,w261,w18,w93],[w8,w3,w21,w18,w402],[w61,w8,w23,w21,w18,w234],[w61,w8,w3,w21,w261,w18],[w8,w135,w3,w21,w18,w234],[w224,w8,w3,w21,w18,w234],[w8,w260,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_37 : LevelN true s17_T 6 s17_d_6_37 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 436 [12787792957270782689,2168399133158170103,17786637037467665887,8493610875374121821,1014583009190829563,6367517812743069563,1202819807336367583,9754217588055897567,6769985587528056497,16086041007809970627,9646687840601291893,16145753294650652593,3552760183638917936,10918378431270744832,8812964385198704913,17429080494995162112,18052080526888556093,806147645539137629,50737928570735445,16132841592792681246,3526322094540327045,1009947085074095600,9646687330422883652,3881909038357786638,12772748451828489727,5265040354886045631,10755075415639782111,17601516358623895045,1224998459211842653,1801455333783657968,9646634874607472656,4674790174188897439,16087983884906399056,16431303732077277509,10498375908387930289,12975510301645161817,50437973748710174,801134821119832846,12732538166676884309,3331156152915342096,135447041950492127,16101034917045264176,6769191755145294917,10799371761304670489,808780896519184146,2728965478512538847,5985095192285229304,16072842741120589925,3473170407876400277,6769259942145634544,6769245527377908073,188793]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_38 : List (List Nat) := [[w8,w260,w3,w21,w234],[w8,w3,w333,w21,w18],[w34,w8,w23,w21,w18,w234],[w34,w8,w227,w21,w18],[w34,w8,w3,w21,w261,w18],[w8,w23,w3,w68,w21,w18,w234],[w8,w3,w68,w21,w18,w234],[w67,w8,w23,w3,w21,w18,w234],[w67,w8,w3,w21,w18,w234],[w8,w23,w3,w21,w33,w18,w234],[w8,w230,w23,w3,w21,w18],[w8,w230,w3,w21,w18],[w54,w8,w23,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_38 : LevelN true s17_T 6 s17_d_6_38 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 442 [18056584130811434463,2175767224427526493,3833440750681391585,89563888409768245,5616021939217325553,10546851860135928019,2166255910125697567,1288906966350889443,17296928908999235039,7196524540673919325,16815876615567421453,1055214474828322015,17357008205768422159,17662865254417107549,1147018655623606353,16073656436359508211,15662946202619351760,1241407983061214687,1223331888728487135,5358705082531442959,1223767049736183281,12791979897268854715,1953187934955233040,10799404244602321169,1086129334246395383,6773327987758882291,1094655908235304826,8866315605174774547,16107790357550718731,11952459256505063845,16935182070803226107,12972019690564684571,794046455458214064,3678308802289327886,794129110260465844,7196630230437158393,13740957817208168633,6769391687591391719,13105276307564257067,4852008474123941813,17942435808273023028,6771579158131731293,17705021754659535755,13604043926918680669,14758179289067028158,13501222916974140924,14583746151623472607,13105452229365989612,6769127801511495615,9970397492848626716,16119594692599985631,1953388363532187252,1958043277994287537,14662589670909508379,8866002135033438075,13669486858981808923,17850400156667994012,13238459610009695053,13600789536022679039,1016674825410821297,8961596733916995065,18426407169585806283,14684860816163543645,1031571208143896809,12949502226387679712,12961618229237325319,13386350774942719479,7687]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_39 : List (List Nat) := [[w8,w23,w227,w3,w21,w18],[w8,w23,w227,w21,w18],[w351,w8,w23,w21,w18,w234],[w8,w23,w68,w21,w18,w234],[w67,w8,w23,w21,w18,w234],[w721,w8,w23,w21,w18,w234],[w8,w23,w21,w33,w18,w234],[w589,w8,w23,w21,w18,w234],[w8,w230,w23,w21,w18],[w8,w70,w3,w21,w18,w234],[w176,w8,w3,w21,w18,w234],[w8,w3,w439,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_39 : LevelN true s17_T 6 s17_d_6_39 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 446 [8897876316807094139,14670390393079298816,72075302642195323,14258338208333627824,5618166532323098114,13105276307697426417,13530466586908407739,13596490823938400007,14662389281808563377,6769193575090211707,8920608255341787916,6772483363652286384,13131929984775998428,16089021755293465547,17040390971205570501,12733841848262796511,16103629123531880375,963198263878991380,8866316544630291323,6769438804481617419,13449401103972821941,16069040102098951664,12731743620312026436,15411294882363018832,16590681248283799988,306256918605401611,5619583957412502720,6769158415326374821,12731878151066479485,18216157818894634487,18356317307733329245,14716459559675693149,18146656209258272223,14769060188432354653,795734434149960462,12745388919276748479,13670597163530367159,4966729284159750368,17573116647141405707,16936945562716994909,12978000140252220932,13051151668625841,10727428193771380804,12817380054411375685,6770007412874037175,2116112201302113102,10727428890675500511,10474805410494369270,12854926774836599755,16564093599725629665,13746639502709750966,6771091490066685431,14644683428195589898,3314842894291165131,806147654656462347,10114504979283250005,49791512927580896,3675167359893396979,49786509710873979,11411540976969109184,5616005142341674463,14636146540911124484,13105504683542911771,917803801010331148,144]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_40 : List (List Nat) := [[w54,w8,w227,w21,w18],[w54,w8,w70,w21,w18,w234],[w54,w176,w8,w21,w18,w234],[w54,w8,w439,w21,w18],[w373,w8,w227,w3,w21,w18],[w8,w227,w3,w348,w21,w18],[w349,w8,w227,w3,w21,w18],[w374,w8,w227,w3,w21,w18],[w8,w227,w3,w21,w18,w315],[w424,w8,w227,w3,w21,w18],[w8,w230,w227,w3,w21,w18],[w243,w8,w227,w3,w21,w18],[w243,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_40 : LevelN true s17_T 6 s17_d_6_40 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 476 [16145434353862570720,18139298520141332496,914707623329189469,57362737563159326,6769103801240576203,6128024706281103500,792828911370493707,1012961233717997582,6769157623041156575,14222017841625690127,285379458921094654,6769719544585834176,5719004959909544190,2002727470245067707,12804222734215203611,17848022315266215100,9177763151529233421,16109197684777746841,8906841191246371317,3052868504788113609,13375512744957435771,13498499709412892571,13475154913438701947,8141302768342523678,6772202752724152336,17717085870961179564,1953418050164186620,52636992830302651,13527601326738764155,495114956408208561,13133868231592754065,17358244586311667191,495320765872935261,13530466650702085043,17389233450438561435,5795554041112641645,11273881489039089561,12944998424938150267,16071170997420449271,7925134364057207268,1997635464983482752,920386959893721345,16109534325903522736,17987497828394579955,16076473602582622317,10439662098564233971,11952289535774030096,495343654791022516,8904468446299683230,3322379296160183519,10439832914404261361,14668700873670592223,14662412371469256159,103015164372040601,16075510963462278683,13527598723891305203,1016612386539701983,18210793003402640399,13499643175817149533,13374767019080010619,12804321840739741179,12904747777045240593,5619568495542649083,16667254579670605620,6769724839557432543,13906185126347018033,11952478373595743711,13746639501334019254,57182567277572529]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_41 : List (List Nat) := [[w594,w8,w3,w21,w261,w18],[w724,w8,w3,w21,w261,w18],[w8,w230,w3,w21,w261,w18],[w319,w8,w3,w21,w18],[w597,w8,w3,w21,w261,w18],[w590,w8,w3,w21,w261,w18],[w0,w6,w8,w41,w3,w21,w234],[w0,w6,w41,w3,w21,w234],[w13,w0,w8,w41,w3,w21,w234],[w7,w0,w41,w3,w21,w234],[w0,w109,w8,w41,w3,w21,w234],[w0,w41,w3,w21,w45,w234],[w53,w0,w8,w41,w3,w21,w234],[w53,w0,w41,w3,w21,w234],[w0,w606,w8,w41,w3,w21,w234],[w607,w0,w8,w41,w3,w21,w234],[w0,w8,w41,w82,w3,w21,w234],[w0,w8,w41,w3,w21,w93,w234],[w61,w0,w8,w41,w3,w21,w234],[w34,w0,w8,w41,w3,w21,w234],[w0,w8,w41,w227,w3,w21],[w31,w0,w16,w8,w3,w21,w234],[w0,w6,w16,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_41 : LevelN true s17_T 6 s17_d_6_41 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 497 [13337764251670485787,16076602594044091281,3322409374107539557,1986572428778380985,10439828868622423919,18354773696771067419,7340616230203160397,17417983345900499385,1986898564501990278,13598304312021334299,8934010792024151265,2016277129991610363,13814721177809444654,16109579393646327009,14635451479208604950,7340616686444409273,10439829018904608443,2011876177591793931,6769390148006371611,1950534787779179718,12889051493753232283,2046629703362185986,1088792686246956902,13240828216297602555,7924778064532908216,16103923861272584065,13962860325157862166,12020509768466274737,12221152876381539946,12078850819121787610,14799038480505728503,11965579027393364147,12337112250015201894,18059758722638864182,11140122358669320813,7368910107154632886,13374182530292175972,16083198997885643590,6981072786968933670,2433738988387773095,901403797984164251,1648196989685096627,11704282739172571704,12857197177889223531,4663085551891672570,2801140060340113450,15056531471471704701,2801083462188610527,12722734015970908606,2584800738657901329,7924534042299678207,1648231074546245489,5939669732350324221,16100974665709357099,12795023348046723110,7052116808453454265,1030027673892598597,4272632806544262111,17468887598414533812,266750552671337275]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_42 : List (List Nat) := [[w7,w0,w16,w3,w21,w234],[w0,w16,w8,w3,w21,w45,w234],[w0,w16,w3,w21,w45,w234],[w53,w0,w16,w3,w21,w234],[w0,w16,w8,w82,w3,w21,w234],[w61,w0,w16,w8,w3,w21,w234],[w0,w16,w8,w227,w3,w21],[w0,w8,w3,w182,w21,w234],[w72,w0,w8,w3,w21,w234],[w13,w0,w8,w178,w21,w234],[w0,w8,w178,w3,w21,w45,w234],[w53,w0,w8,w178,w3,w21,w234],[w0,w8,w178,w21,w93,w234],[w0,w8,w178,w227,w21],[w46,w8,w183,w3,w21,w234],[w46,w184,w8,w3,w21,w234],[w0,w6,w55,w8,w3,w21,w234],[w0,w55,w8,w3,w21,w234],[w46,w6,w8,w2,w3,w21,w234],[w46,w7,w0,w6,w8,w21,w234],[w46,w0,w6,w8,w12,w21,w234],[w46,w0,w6,w8,w82,w21,w234],[w46,w34,w0,w6,w8,w21,w234],[w46,w0,w6,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_42 : LevelN true s17_T 6 s17_d_6_42 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 497 [4294538809855150950,3725523020530573115,17632918360546129588,16088101733258695533,5419149784544199235,4843303924764984787,4950781137665617396,3939351583245374617,307569383717944139,17734387754555099952,17470390161470866493,8317584629243274093,1951540639469076997,16112106752026120251,4263651193111942723,11029804431464183586,7922873738891049787,11796958082936552259,1020666246138844811,8226517919169998330,12370027748493997898,8602480342035904043,10028297746927367286,10053228389411413835,11776334840183840546,12835261146262930978,189153558386400037,663963900167989104,15157906255607543202,10681961081724253539,7731614991773087455,8578573196717326370,11178597442548207362,4465611374358890745,16331017559422376884,12835473815139442434,7718649753099217706,229685665856927339,13144706598115161630,2167976766090399974,5133523974131561216,6204955568560894406,14821845220691073878,17357371540328693233,3113486141722355600,7924029903961041835,17736497116307971844,5449554885567259757,2865493186694114807,16734812332802272756,3279710480895011691,16099079474285473268,1648081889876979523,14752029560177894330,443421667331]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_43 : List (List Nat) := [[w46,w0,w6,w8,w227,w21],[w0,w8,w3,w56,w21,w234],[w75,w0,w8,w3,w21,w234],[w46,w13,w7,w0,w8,w21,w234],[w46,w13,w0,w8,w227,w21],[w177,w0,w8,w3,w21,w234],[w46,w7,w725,w8,w3,w21,w234],[w46,w7,w0,w8,w227,w3,w21],[w46,w0,w109,w8,w3,w45,w234],[w46,w0,w8,w17,w3,w21,w234],[w46,w0,w8,w17,w21,w234],[w46,w35,w0,w8,w21,w234],[w46,w0,w8,w227,w3,w21,w45],[w46,w0,w8,w219,w3,w21,w234],[w46,w53,w31,w0,w8,w3,w234],[w46,w53,w0,w8,w227,w3,w21],[w46,w0,w8,w3,w24,w21,w234],[w46,w0,w3,w24,w21,w234],[w46,w111,w0,w8,w3,w21,w234],[w46,w111,w0,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_43 : LevelN true s17_T 6 s17_d_6_43 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 489 [13855007471547171328,16100771036553946051,9368452543321197334,12952993402885782568,14107159554653811661,4463159448974115783,8970060061319642231,10040219039424885135,1009728665062686192,8455227334197257766,5788539906173938475,3131505217781523040,17921672156466097067,7924292282820361005,4251508471776862292,5106810084722503154,10074954756277104646,7999452732314911291,13308945638889140502,12051052657903188952,7455257538685284832,3146796966715008610,2441992035089980987,4314850806751504034,8349458874004904743,17818174292530777003,2477841134485701229,6043619622511796736,668467354584322100,1400044032161195072,12989025943541724895,7730064183268848165,7730059622234407940,5107016478930267636,9512793915318009981,318425937045908984,17612248489596804868,13490214943028355693,14671449120183005625,9542563865331551131,6927208811178651120,6259783939943478629,17993077567164205984,267162492581155085,16071584264004318943,16116765618807369814,16087126849337583158,13070970809995034257,12268071467361604608,1089310226566436575,12913348401548324340,5106833570243272496,12330281922027524107,6218149001820419254,16121529820760722789,15444777486762504803,15123427100236919988,2163091588672482804,1161386865347998931,18437855]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_44 : List (List Nat) := [[w46,w0,w8,w82,w227,w21],[w46,w0,w64,w8,w3,w21,w234],[w46,w36,w0,w8,w3,w21,w234],[w46,w0,w8,w135,w3,w21,w234],[w46,w0,w224,w8,w3,w21,w234],[w46,w34,w0,w8,w227,w21],[w16,w8,w41,w3,w21,w234],[w8,w41,w178,w3,w21,w234],[w46,w6,w8,w41,w3,w21,w234],[w46,w6,w41,w3,w21,w234],[w46,w8,w41,w3,w12,w21,w234],[w46,w13,w8,w41,w3,w21,w234],[w46,w7,w8,w41,w3,w21,w234],[w46,w7,w41,w3,w21,w234],[w46,w109,w8,w41,w3,w21,w234],[w46,w8,w41,w3,w21,w45,w234],[w46,w41,w3,w21,w45,w234],[w46,w53,w8,w41,w3,w21,w234],[w46,w53,w41,w3,w21,w234],[w46,w31,w8,w41,w3,w21,w234],[w46,w606,w8,w41,w3,w21,w234],[w46,w606,w8,w3,w21,w234],[w46,w8,w41,w3,w608,w21,w234],[w46,w607,w8,w41,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_44 : LevelN true s17_T 6 s17_d_6_44 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 464 [8317573235895913489,13928552290626433356,5484852950759945460,1469263183686159404,1853608237775380254,12857201573924776974,16088078699788629835,5068066608979338595,13070963129636855988,5463550195749418496,10062569847434204758,13701884704706149873,6259790282863682488,17920845323720305946,1779394143211744045,13073374872872707039,16097722191797049055,7926149388822248790,16075156841245284614,7412797123025330790,12751211029114779827,7924944970613941983,17344890458675273606,7412656048131057261,838300609037679884,7412896871752327065,16098424103965745055,13071381076255034198,16130490299442490872,7922336486519497846,2046444005743271125,10055266992367481823,6299965868932822751,8565696330452098816,7924777196551892472,8565784291383671991,13343427240016081618,2050947595297517049,17829186286331206428,15019037323866179295,1760333568077651810,12750497959732142806,7349988669944302347,2913258949132383967,9718566157907684848,2119064524798349493,7524939311852478275,9830785720262218804,5217102750208182713,16069011068475040868,12136624186859992710,7925357737753996788,7922970191285249240,5058923840400067334,5289160280090035302,679468281442524942,16086443212473932100,5031531093919920534,13073376344214629877,2913248836793589532,7045416996010497759,4840765994928119324,18283978380448700724,14823482585129904493,17498022630713587895,7667061274920896877,17986000445237550987,690985374195923053]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_45 : List (List Nat) := [[w46,w609,w8,w41,w3,w21,w234],[w46,w609,w8,w3,w21,w234],[w46,w8,w41,w3,w21,w201,w234],[w46,w26,w8,w41,w3,w21,w234],[w46,w8,w41,w82,w3,w21,w234],[w46,w8,w41,w3,w21,w93,w234],[w46,w61,w8,w41,w3,w21,w234],[w46,w34,w8,w41,w3,w21,w234],[w46,w8,w41,w227,w3,w21],[w46,w453,w16,w8,w3,w21,w234],[w46,w453,w8,w3,w21,w234],[w46,w16,w8,w3,w74,w21,w234],[w46,w610,w16,w8,w3,w21,w234],[w46,w71,w16,w8,w3,w21,w234],[w46,w71,w8,w3,w21,w234],[w46,w109,w16,w8,w3,w21,w234],[w46,w16,w8,w3,w21,w38,w234],[w350,w46,w16,w8,w3,w21,w234],[w46,w31,w16,w8,w3,w21,w234],[w46,w6,w16,w8,w3,w21,w234],[w46,w6,w16,w3,w21,w234],[w46,w16,w8,w3,w12,w21,w234],[w46,w13,w16,w8,w3,w21,w234],[w46,w7,w16,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_45 : LevelN true s17_T 6 s17_d_6_45 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 321 [13147941390607484639,10019114832005524989,15821454682747624331,4931192336727045855,13361611195374968157,6068108716329187769,10871422084768122959,10871469009197952509,4730713708530658815,11690771251264841439,6099808187365631711,7922970193167531504,17921413768982619366,12024446550667419600,11077068236152823607,12280736094516442847,7412803382699334043,17944432183991021201,17615512843339940669,16138488712209078125,2202707580645405830,7921965257859634911,13380639780931043481,13433668858130623993,18283672066258065119,13964350589046151789,10616447624464086961,8997042438632487185,3274018931585361631,13961641391329162975,17561469174598900145,17489412335392048493,17498223317077674861,15807641817927501165,13177492450948956956,13177284962726837686,13177309786734816760,7224712162950596346,14658649125018221103,4975276870197098907,16099144773355303091,16964494303837670742,2048563938768959199,16072815823130051014,4818771195218755651,17633526586310261140,8956654652714069101,16081646649553045215,6945033171886071478,16099082173104112070,1132338148272895942]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_46 : List (List Nat) := [[w46,w7,w16,w3,w21,w234],[w46,w16,w8,w3,w21,w45,w234],[w46,w16,w3,w21,w45,w234],[w46,w53,w16,w8,w3,w21,w234],[w46,w53,w16,w3,w21,w234],[w46,w16,w8,w82,w3,w21,w234],[w46,w16,w8,w3,w21,w93,w234],[w46,w61,w16,w8,w3,w21,w234],[w46,w34,w16,w8,w3,w21,w234],[w46,w16,w8,w227,w3,w21],[w46,w6,w8,w179,w21,w234],[w46,w180,w8,w3,w21,w234],[w46,w181,w8,w3,w21,w234],[w46,w8,w227,w179,w21],[w46,w8,w3,w616,w21],[w46,w8,w3,w182,w21,w234],[w46,w72,w8,w3,w21,w234],[w46,w6,w8,w178,w21,w234],[w46,w13,w8,w178,w21,w234],[w46,w8,w178,w3,w21,w45,w234],[w46,w53,w8,w178,w3,w21,w234],[w46,w8,w178,w21,w93,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_46 : LevelN true s17_T 6 s17_d_6_46 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 480 [1458588891092036966,690249003276667787,17685065944303169008,5383735996223443124,16089595362707949279,19780369841934166,14730698637344159455,7925991056453955060,7923699785969755388,5105795498170012678,4856396917005743174,7923010462151661279,7922630948257919963,7923193898594459453,9038151429941560157,802730957130090207,13649841846411423221,16087988189808949689,18363109987340729558,7922000729611435373,7924398476925263739,16077456706973440790,13665855441823446595,15780678437685587453,16072342088838781937,7924020732012393670,11212588055532068748,1016799896758965983,11028755728084894144,7924014138734276832,7052670123710480462,17852515836694102790,3990552194342509,217271052737372171,11181879214935710000,648677336259729849,16184650657513275881,12817413561946005523,16162976990390492057,7545982249215205009,1048052756762898528,13154572473093557037,11003213291449245800,627698751834786585,1048008776342757259,4915116463300821983,16113437431796666771,10055339972620761830,7923352227863621046,2017747993253125222,10047088737412559078,17727864114916678539,12690018447032809069,2165799173303643656,16636125329619913661,988739463488105975,7412749819021420255,16070210475695291897,16131451795773716710,16636022171436600678,10439573667790991374,9]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_47 : List (List Nat) := [[w46,w61,w8,w178,w21,w234],[w46,w8,w178,w227,w3,w21],[w46,w8,w178,w227,w21],[w46,w6,w55,w8,w3,w21,w234],[w46,w55,w8,w3,w21,w234],[w46,w7,w6,w8,w21,w234],[w46,w6,w8,w3,w21,w59,w234],[w46,w8,w3,w21,w59,w234],[w46,w720,w8,w3,w21,w234],[w46,w6,w8,w12,w21,w234],[w46,w6,w8,w3,w21,w45,w234],[w46,w53,w6,w8,w3,w21,w234],[w46,w6,w8,w82,w21,w234],[w46,w34,w6,w8,w21,w234],[w46,w6,w8,w227,w3,w21],[w46,w6,w8,w227,w21],[w46,w8,w3,w56,w21,w234],[w46,w8,w3,w554,w21],[w46,w75,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_47 : LevelN true s17_T 6 s17_d_6_47 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 464 [289356612791895558,7922680776095917411,15783196988399421942,12797500612885056395,11075161390250527161,11068455943589099231,12024571097282374043,137882874546796734,11173027010555209439,13878124885163706801,7238375158282321329,14821856439158112284,4890659447753043441,13863778463411289596,7924384343822358113,8948491870604852239,13177311980256753375,560629847789973695,17788952161544046512,1503925474644693236,3315497066624804195,11043956713165407476,16160046059012821313,8565633224952266816,16144102215037709810,16202684194557488624,16072699322703935425,986341304794413558,17831685260714045492,18173395638826249325,12685601170616542269,4471219968451284493,17602658751170928508,68748011540285293,17853360735493486303,7924570468321853565,5507332208301153039,17946288659864682556,990142106932318481,18333577676416867118,4389441723235956447,14330239229118150367,16103812871856352752,8939088011799162963,17788955178396884955,567190211285552564,16071029333383216626,14197561544344992246,17332980613735964423,7545233644485318461,1816449344409567277,16069001931428736657,10232563190661515510,16148621803913666443,13116698231550183601,1266449610644244072,7730399882761]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_48 : List (List Nat) := [[w75,w8,w3,w21,w234],[w46,w8,w3,w375,w21],[w46,w13,w7,w8,w21,w234],[w46,w13,w8,w227,w21],[w46,w7,w177,w8,w3,w21,w234],[w46,w177,w8,w3,w21,w234],[w46,w7,w8,w3,w21,w73,w234],[w46,w8,w3,w21,w73,w234],[w209,w46,w8,w3,w21,w234],[w46,w7,w8,w3,w21,w45,w234],[w46,w53,w7,w8,w3,w21,w234],[w46,w7,w8,w227,w3,w21],[w46,w397,w8,w3,w21,w234],[w46,w109,w8,w3,w45,w234],[w46,w53,w8,w3,w45,w234],[w46,w8,w17,w3,w21,w45,w234],[w46,w8,w17,w3,w21,w234],[w46,w8,w17,w21,w45,w234],[w46,w8,w17,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_48 : LevelN true s17_T 6 s17_d_6_48 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 411 [16177068368747487115,10411751407818395731,567416022022093280,16199586381068975627,10583617654027722390,16132032381695942686,17789201476824907382,9074766287932021511,7924279123487092848,15617314416664480759,17297252006174646027,15794086222313295974,16096294839211884043,15025943339216995318,6919241233313149650,16109685058899306029,9074779499463046134,24301409825718289,4903860356176347908,14190912821791363472,4467822177221167364,7059690442344891188,16130656921068351712,13203988617232249990,2030857045474775264,1010529311396835584,2164462165007519027,806672469944308491,797152736350122837,6265029035616136691,3459635185857721155,5872114472562061587,16088039845341118017,16077291312255989271,1720253552766490647,14730705413387030778,16130486824135130614,3318505313831748691,2139660464660088027,15780825841177649297,17357292933909125087,16136817426238030205,4905121452812812327,16102741363512565723,17644098363976534918,15345263523881300605,16087559347605818804,15842415475815220519,15808336170561308943,1130356860772315]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_49 : List (List Nat) := [[w46,w35,w8,w21,w45,w234],[w46,w35,w8,w21,w234],[w46,w8,w227,w3,w21,w45],[w46,w8,w3,w21,w266,w45],[w46,w8,w3,w21,w266],[w46,w53,w8,w219,w3,w21,w234],[w46,w8,w219,w3,w21,w234],[w46,w53,w31,w8,w3,w234],[w46,w53,w8,w227,w3,w21],[w46,w378,w8,w3,w21,w234],[w46,w8,w260,w3,w21,w234],[w46,w8,w3,w24,w21,w234],[w46,w3,w24,w21,w234],[w46,w111,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_49 : LevelN true s17_T 6 s17_d_6_49 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 400 [14191983727034295296,16105573705461023200,4468875392271534375,4463274411164200436,1144110559400902757,947972390586056176,7922091701676990238,13806852949337694158,11488118771216973305,9077337196366598880,9074814683786893697,871410868895617299,10108691232983605054,1720109062094839692,4694966641436622328,16793382364945270980,1120424961470227193,2202616520110064665,216243776070563807,6978009904249583583,600068387324114911,217314133973938179,7169165117967374640,7922803154221551360,9075742251232452584,5736196215591199537,132538539366463929,15965560455900817119,4025941229906561501,4026098761005628918,439064756568944122,17713555707178905825,1395304495358753133,3698965137754248734,17348151034177073633,13853973876679952749,18174240141538504192,16128373185369340269,5819589728689458166,16357884813266252597,7922974214225522944,17973292637762097113,16199287275309067766,14192012164514004531,16253777469132444384,17586297601103175170,17302287804653577341,3594155206815797885,17734667225949663518,10871493089167805037,1022989876899738846,1288906911778746848,1186616774686]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_50 : List (List Nat) := [[w46,w111,w3,w21,w234],[w46,w8,w82,w227,w21],[w46,w64,w8,w3,w21,w234],[w46,w36,w8,w3,w21,w234],[w46,w8,w3,w21,w402],[w46,w274,w8,w3,w21,w234],[w46,w8,w135,w3,w21,w234],[w46,w224,w8,w3,w21,w234],[w46,w8,w3,w333,w21],[w46,w34,w8,w227,w21],[w46,w8,w227,w3,w348,w21],[w46,w349,w8,w227,w3,w21],[w46,w8,w227,w3,w21,w315],[w0,w6,w8,w183,w3,w21,w234],[w0,w8,w620,w183,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_50 : LevelN true s17_T 6 s17_d_6_50 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 407 [16169187052670672717,16365520162652413745,1677554646331366929,16090264628248044334,14813991874479462614,4473310139629486788,16081253966885963743,1293625099571558471,5178964618742986209,15483140695776288619,3593967326911192842,16097519356903162627,16085289948808178759,10592519319680236502,651102206874749201,77098923589501417,10030361902666613008,1082215682683545311,12024482491395681805,3915041382106790072,3521654319259800971,12024349134446199555,7923672799304838646,3522095756261657565,135422671964827123,7926008649257246561,64007235934019450,16073403145682805534,10600930227159899719,2175767613962444547,17425691333824209153,7924288770236217181,9673153302336736030,2297081077899850721,13372842805414440206,9077530176289086361,17986741196560522000,15967072232746771069,17356029643289194783,12823012568131798141,13501397715570908569,50366504662326681,11374155118860505375,12894940291105062393,12896518769499168731,689219919945791945,9074758780525853083,3854515985257586611,740805923774730257,17296357909791235329,385021623574807933]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_51 : List (List Nat) := [[w0,w8,w183,w227,w3,w21],[w184,w0,w8,w227,w3,w21],[w0,w6,w8,w185,w3,w21,w234],[w0,w8,w185,w3,w21,w234],[w186,w0,w6,w8,w3,w59,w234],[w186,w0,w8,w3,w59,w234],[w186,w0,w6,w8,w227,w21],[w189,w0,w8,w3,w21,w234],[w186,w0,w8,w17,w21,w234],[w186,w0,w8,w3,w21,w266],[w186,w0,w8,w227,w3,w348,w21],[w349,w186,w0,w8,w227,w3,w21],[w249,w0,w8,w2,w3,w21,w234],[w461,w0,w6,w8,w3,w21,w234],[w34,w0,w6,w8,w2,w21,w234],[w0,w6,w8,w2,w227,w21],[w0,w6,w8,w3,w21,w462,w234],[w226,w249,w0,w8,w3,w21,w234],[w226,w0,w6,w8,w12,w21,w234],[w34,w226,w0,w6,w8,w21,w234],[w226,w0,w6,w8,w227,w21],[w0,w6,w8,w693,w21,w234],[w0,w552,w8,w227,w21],[w0,w6,w8,w12,w21,w59,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_51 : LevelN true s17_T 6 s17_d_6_51 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 410 [1225009451641805595,312964394843002847,2690864680438272286,1989234306687922290,2842382178662325019,13283330817500319745,10772035280750642099,2689212302615402070,12817292555807580710,1503991880091894311,28810895100627715,9075407457500794372,9809878225855193237,6331795066750508546,6252542176138301706,3126103033085654373,724322272313846699,410431953922601579,5835917307502780480,6563628580496879505,1459475315772959505,1754116206882437321,17366361190860054296,1809066091481265533,6654032420930452400,1620718630600005148,2810742467090081759,3926559878567347563,16301688300964852315,16301947366451052481,9287051901091085808,127332476631629864,9076774986144185844,7981300471433184854,9076556307249749867,14971974797554834294,2322826606716420723,14876479332250493500,16150583904802343715,16221438811381919777,16221442177781920691,16261120227400434165,9074771176175246881,13094117501588463494,133]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_52 : List (List Nat) := [[w34,w0,w6,w8,w21,w59,w234],[w0,w6,w8,w227,w21,w59],[w0,w109,w8,w3,w59,w234],[w53,w0,w8,w3,w59,w234],[w0,w64,w8,w3,w21,w59,w234],[w0,w8,w82,w21,w59,w234],[w34,w0,w8,w21,w59,w234],[w0,w8,w17,w21,w59,w234],[w0,w8,w227,w3,w21,w59],[w0,w8,w3,w21,w345,w59],[w0,w8,w3,w21,w345],[w720,w34,w0,w8,w21,w234],[w625,w6,w8,w3,w21,w234],[w626,w6,w8,w3,w21,w234],[w249,w0,w6,w8,w227,w21],[w53,w249,w0,w8,w3,w234],[w249,w0,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_52 : LevelN true s17_T 6 s17_d_6_52 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 456 [17895934991903185698,17788990164664579901,215113936253844980,17814897768479600160,18115693777755703169,4615177925692681741,13095737498974597195,17761617354149458741,4188993389439792285,4900941895426226866,5418403218210437947,2486400270833540976,16087423530121184256,16285054027441513079,4630826593029210114,3998622199150486135,17448040895956141492,1017824543079982717,16081832767351824416,12806460585367502979,1659359859434201529,8637643192526877154,2481609223834755604,13093253381140832068,10107229293474381301,5022092318713587122,2443672487514568671,12747826108264766299,13313846398007583202,3998622190560551394,2845694572190899755,410076056289149506,3461911349216171952,16144012715438355200,2045133410573088688,13751789526564878,17852516154334581139,24626860396668797,2812532541888126780,2767425852457214600,2314856895179031519,12836297075089023505,11759200044458188596,8133913112752288003,13411143966573598737,9763226727830680287,16074336489104308191,8637806769694710548,81875646576451883]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_53 : List (List Nat) := [[w60,w0,w6,w8,w21,w234],[w60,w0,w8,w21,w234],[w0,w6,w8,w359,w21,w234],[w0,w6,w8,w554,w21],[w6,w8,w193,w3,w21,w234],[w194,w6,w8,w3,w21,w234],[w0,w6,w109,w3,w45,w234],[w0,w6,w109,w8,w227,w21],[w0,w6,w8,w82,w21,w45,w234],[w34,w0,w6,w8,w21,w45,w234],[w0,w6,w8,w17,w21,w45,w234],[w35,w0,w6,w8,w21,w45,w234],[w0,w6,w8,w227,w3,w21,w45],[w0,w6,w8,w227,w21,w45],[w0,w6,w8,w3,w21,w266,w45],[w53,w0,w6,w8,w82,w21,w234],[w53,w0,w6,w8,w227,w21],[w78,w6,w8,w3,w21,w234],[w83,w6,w8,w3,w21,w234],[w0,w6,w8,w3,w191,w21,w234],[w0,w8,w3,w191,w21,w234],[w31,w0,w6,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_53 : LevelN true s17_T 6 s17_d_6_53 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 494 [2839483328655000551,9075447519575287007,12951358428751725190,12742792156253418416,16071944894875547781,6559482821074615588,13094362908809255816,1019184609738733701,2348202728259188592,12851966179152457890,16071945985277016739,9371551635932172068,11540621060564788664,14219183473457213499,3462256421095277758,15195227666414376115,2038830759361871353,10455440799439118411,1114605298435535072,708385520239004480,11313069193140100878,13879311740174501855,1114604640239345423,510920037234881711,2918960384242814480,9790548185289580288,9790585568609570306,9633199830031957493,2717790293893570304,619383426571075058,7922171353823871518,1716118831987702943,13513015121708900366,9075331608147910403,15599902344781922936,16084744576581974843,9076768209401919367,4322394905649667928,9808841229900952124,12641027137512534962,9075099849011032288,15004651470782455671,3459620131683298389,11592275877372594143,6918258962055688416,11664335137063089675,1011636498410438704,17809267083324153724,14042181985420134781,218146930243757408,16173114940531541168,2481491743550832113,10943653821435969015,2989826927788473017,17624800873263610880,16068888011448809853,16077307374002372513,64874298079895]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_54 : List (List Nat) := [[w0,w6,w8,w24,w21,w234],[w0,w6,w8,w192,w21,w234],[w0,w6,w8,w135,w21,w234],[w0,w6,w8,w333,w21],[w0,w6,w8,w227,w331,w21],[w332,w0,w6,w8,w227,w21],[w0,w6,w8,w227,w348,w21],[w0,w6,w227,w348,w21],[w349,w0,w6,w8,w227,w21],[w349,w0,w6,w227,w21],[w0,w6,w8,w227,w21,w315],[w311,w0,w6,w8,w227,w21],[w53,w0,w3,w12,w45,w234],[w0,w8,w17,w12,w21,w234],[w0,w8,w3,w359,w45,w234],[w62,w0,w8,w3,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_54 : LevelN true s17_T 6 s17_d_6_54 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 413 [153124587108228875,3809801584648876576,2844164047797972474,2450044508799175454,12817028097667914587,9502320028850304961,16645312879214677503,9825547229503129632,9635486842287419483,9809377086899621506,9784215019049180962,9077049201909024776,9263226992847993033,16078387489240119336,8947278034753849719,4921871204455006943,9077041230449280991,16105486356120990441,9078843293499782279,9359200858081888425,8958871258710113374,2892129776925018079,4361747775387002910,9404210409587714015,4259828761994190606,16731011112352299900,4262694330700788259,7963131041755662303,16103779910767511431,17584268995711595155,17431226536356791677,10360675825029710925,12096530645440848142,16728702720768456835,4361835736316569633,17879714016114681823,9225661282403252861,17310470172131295528,11530236357647567485,16317227562405923598,2716333709700636672,16186141789171354414,8104124042723331634,12337464050951299856,2991635707322442]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_55 : List (List Nat) := [[w0,w8,w3,w554,w21,w45],[w0,w8,w3,w12,w21,w266],[w0,w17,w12,w21,w45,w234],[w0,w3,w359,w45,w234],[w0,w3,w24,w21,w45,w234],[w0,w3,w12,w21,w266,w45],[w0,w8,w3,w77,w21,w234],[w53,w0,w8,w3,w554,w21],[w53,w0,w216,w3,w12,w21,w234],[w53,w217,w0,w3,w12,w21,w234],[w53,w0,w3,w77,w21,w234],[w196,w8,w3,w21,w234],[w197,w8,w3,w21,w45,w234],[w53,w197,w8,w3,w21,w234],[w8,w3,w21,w25,w234],[w14,w8,w3,w21,w45,w234],[w53,w14,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_55 : LevelN true s17_T 6 s17_d_6_55 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 414 [3837160838506752,3130127590981967370,12181016538830832314,11593877717275904841,13092327033618193292,837672495747543730,9077752575373715423,155972375825809594,13447946275370625566,2165290097109573136,1289114152843993345,840496594634581983,1022631584372755978,12889683778474741306,6610365774476060864,13448221998330848698,2160053989727230885,3521897373424302923,8214717993836806919,3146796967735525490,9811979583746191545,268194938822199851,12096662543006764554,38982017523516351,9075891784654192691,9075230111020736539,16076473237159403563,16164637322669589687,506474079627117745,9707472927465344519,12715647484677539972,5417272124585298692,10051454790296008672,7929039711563669316,11037760726688774111,13387932828805347295,13144705523676807398,15816068718817648134,13301780944517531399,1040859712066066566,13369094149597163595,4261868864694]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_56 : List (List Nat) := [[w14,w8,w82,w21,w234],[w53,w0,w8,w3,w173,w234],[w53,w0,w8,w3,w235,w234],[w0,w8,w227,w235,w21],[w0,w8,w3,w375,w21,w45],[w53,w0,w8,w3,w375,w21],[w0,w8,w82,w375,w21],[w7,w60,w0,w8,w21,w234],[w0,w8,w3,w191,w21,w45,w234],[w53,w13,w0,w3,w45,w234],[w13,w0,w8,w17,w21,w45,w234],[w13,w0,w8,w17,w21,w234],[w13,w0,w8,w227,w21,w45],[w13,w0,w8,w3,w21,w266,w45],[w13,w0,w8,w3,w21,w266],[w0,w3,w191,w21,w45,w234],[w13,w200,w0,w3,w21,w45,w234],[w13,w0,w3,w21,w45,w201,w234],[w206,w13,w0,w3,w21,w45,w234],[w13,w207,w0,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_56 : LevelN true s17_T 6 s17_d_6_56 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 447 [3314866891816373355,8271004510634936427,5437848096929775630,3687889142951932839,14415894330690423,356100720120827450,17636904587543491039,16113336066924612733,4752108206757020359,9359038019033711089,17363909900327027425,5404426162774536441,2835944494174573024,9419326296895436551,41868370193188367,3136804810921142018,1216054383059591243,6642231995002727424,2585166827313292722,9809368147120234075,4262507906809784155,16656706167923766194,7817671713545384113,9076860454333677050,13386914211883692380,17295731180863533108,17297138557072223357,17102839558461836413,9076735427544926175,12683746095038356444,3324184428604521974,6281942516878389851,2162326093439615711,16150731239381758434,9074772761421840880,17420450114792054652,13459201033777407789,9076458651756919496,2369100653084213261,9077050045156411359,6664755525097031709,15888132995814049759,14153544744031534171,3104177905043093915,16080994564698387983,13428481249210397377,12879184820732753333,3278040011062935029,17356929371804522463,15555254433488063869,15555289617812107270,15555324802297749256,15960190658572811770,18147219434626013151,17431146077744004477,17730458968648048390,17812545073136553597,16708212222046232416,12573480508966403576,780255]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_57 : List (List Nat) := [[w13,w0,w17,w21,w45,w234],[w13,w0,w17,w21,w234],[w13,w0,w227,w21,w45],[w13,w0,w3,w21,w266,w45],[w13,w0,w8,w219,w21,w234],[w53,w13,w0,w8,w227,w21],[w53,w111,w0,w3,w21,w234],[w53,w13,w0,w216,w3,w21,w234],[w53,w13,w217,w0,w3,w21,w234],[w53,w13,w0,w219,w21,w234],[w53,w13,w0,w227,w21],[w13,w0,w8,w24,w21,w234],[w13,w0,w24,w21,w234],[w13,w312,w0,w8,w227,w21],[w13,w636,w0,w8,w227,w21],[w13,w0,w373,w8,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_57 : LevelN true s17_T 6 s17_d_6_57 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 411 [17429015761231323360,16104447855315373437,16032248321319766503,69770603376076767,17463652170874931167,16149947710259212157,1144545433119043105,75999394509315584,17352602425817398768,16708316675600043901,16077299710763630065,15490094694292911607,14685050770571623920,15555359155227269803,14692957700094478537,14909130898820287432,13572542092826491851,1010512075623489420,12835261146402905963,2483454209798724389,13459209182961927095,4259846362861930675,13814755641825103344,15253696024345008883,14402234190479094712,10367019533938699,136035083313296562,17861078197470199281,16162011837259183323,17860994903217931185,13798452774901653258,9075800893629652795,14919852585643798751,17931327072556474384,12252887409462673277,8480882494191829003,2585166929012415399,11578854835599040526,12817344742614237370,13092536821161692661,2371198590027936293,2918552321359208328,5804562135902324959,4463646161005305602,9434898231153626057,16072927119021760296,9384137167613755847,1045606609977380338,16789276426944626092,16106825960189897504,5617039673221980871,184803657433791927,2291106412699880]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_58 : List (List Nat) := [[w13,w374,w0,w8,w227,w21],[w424,w13,w0,w8,w227,w21],[w726,w7,w0,w8,w3,w21,w234],[w0,w8,w3,w73,w45,w234],[w31,w0,w8,w3,w73,w234],[w0,w8,w227,w3,w21,w73],[w0,w8,w3,w21,w588],[w7,w8,w727,w3,w21,w234],[w728,w7,w8,w3,w21,w234],[w0,w8,w693,w3,w45,w234],[w7,w8,w193,w3,w21,w234],[w194,w7,w8,w3,w21,w234],[w7,w0,w109,w3,w45,w234],[w7,w0,w8,w227,w3,w21,w45],[w7,w78,w8,w3,w21,w234],[w7,w83,w8,w3,w21,w234],[w194,w8,w193,w3,w21,w234],[w53,w8,w193,w3,w21,w234],[w109,w8,w193,w3,w45,w234],[w8,w193,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_58 : LevelN true s17_T 6 s17_d_6_58 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 442 [16072927119165349672,16080147037104645063,13674984537653783048,9412380219594968706,639274419967690975,8078886544850697004,15264661261901841,12250635459616926523,11721517685146821120,2162629077656199182,266277398605667227,63633926943567985,2171272829493997794,16293507843427196825,16335085942658607297,4268098577599703841,1009848314531872816,266507145529450507,268264975866280734,2495734040513012526,338813755137827072,12745269662519603203,16157557692371971584,16162171225114870961,13417079304801528386,13267334713337056771,13067883171447730435,639249063890427904,720692537515352077,16185937862067826691,3842447906195199154,16144895273676878305,6146062260794254897,3459973006272175620,3675134431460451147,1239334645888769803,5418675068994650123,10228803974836994787,112010843118625008,737]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_59 : List (List Nat) := [[w8,w193,w227,w3,w21],[w194,w0,w109,w8,w3,w45,w234],[w53,w194,w8,w3,w21,w234],[w194,w109,w8,w3,w45,w234],[w194,w8,w3,w21,w45,w234],[w194,w8,w227,w3,w21],[w53,w0,w109,w3,w45,w234],[w84,w0,w8,w3,w21,w45,w234],[w84,w0,w8,w3,w21,w234],[w0,w109,w8,w17,w21,w45,w234],[w0,w109,w8,w17,w21,w234],[w0,w109,w8,w3,w21,w266,w45],[w0,w109,w8,w3,w21,w266],[w84,w0,w109,w8,w3,w45,w234],[w84,w0,w109,w8,w3,w234],[w84,w0,w8,w3,w45,w234],[w84,w0,w8,w3,w234],[w0,w109,w8,w17,w3,w45,w234],[w0,w109,w8,w17,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_59 : LevelN true s17_T 6 s17_d_6_59 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 476 [12761194992057916219,1288284021513620979,16198042394715533568,1153168895496019985,3570779131610876833,16227790933815768758,12755096513050528577,4723699088513797936,7029539658107525343,16387309597939855616,1023640034172365664,13020772802625402544,13374452540858308886,17302426376465473689,1153731844976473981,1382609091533275150,11759251571441074993,1792207535678098227,16385597489343843081,3102475139446634277,3509226275357830059,3566274161334191327,2166481333003689475,17345249008881250307,1792151490666643837,17324204884022546683,830033425460134285,2715672826284549134,17358700287260362162,1720106138026889613,1786549023585439221,811801428024488257,1250623838356634609,17926792591101230379,16083552247131353496,810148888208936472,1792207358645014003,217099896887566133,11665347848731366163,17526330236868403380,2489921126604079757,16087576894423146656,11633516875838629160,795890897651928561,804137946385623263,10227988290125073904,17343373981728263138,1493506548735013517,16073650045403586465,1764833815305323064,10228863184114257402,11820722680252795731,1764832886364444895,8326575213488500960,178796767]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_60 : List (List Nat) := [[w35,w0,w109,w8,w45,w234],[w0,w109,w8,w227,w3,w45],[w0,w109,w8,w3,w266,w45],[w84,w0,w3,w21,w45,w234],[w84,w0,w3,w21,w234],[w0,w109,w17,w21,w45,w234],[w0,w109,w3,w21,w266,w45],[w312,w0,w109,w8,w227,w3,w21],[w0,w109,w8,w227,w3,w331,w21],[w332,w0,w109,w8,w227,w3,w21],[w636,w0,w109,w8,w227,w3,w21],[w0,w109,w8,w227,w3,w348,w21],[w374,w0,w109,w8,w227,w3,w21],[w200,w8,w3,w21,w201,w234],[w200,w0,w8,w17,w3,w21,w234],[w200,w0,w8,w17,w21,w234],[w35,w200,w0,w8,w21,w234],[w200,w0,w8,w227,w3,w21,w45],[w0,w8,w17,w3,w21,w201,w234],[w0,w8,w17,w21,w201,w234],[w35,w0,w8,w3,w21,w201,w234],[w35,w0,w8,w21,w201,w234],[w0,w8,w202,w3,w21,w45,w234],[w0,w8,w202,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_60 : LevelN true s17_T 6 s17_d_6_60 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 459 [10230500518537503456,14708175844782309426,10228845591926124603,9790548208984734483,11785343225485463554,11864479089572460767,17809730669566206987,3714890119375370365,16375985451349784799,14043185182274368,1446573657970413044,16171094114129754335,2167325563715395121,17311839042585760227,2165731002381563981,18390694270546972148,10727314900905902160,15244108723871039761,3103333366813723713,13600220921866504415,10228116214162503721,3786950808740763668,3117772915658570929,2961984582664719857,7245720229833182712,16113163194768590815,5095076654242501144,15555332419653335582,5352773986259495499,17345123583258550506,5251114212410379645,306280243585792684,17344565806676779611,5180421590371782013,30305338824279735,1964882565914444804,10230451561679112415,11847658596144308212,2427537916302294522,2716331240420405280,15555332420145540010,6404016797239911599,6605169151010246132,8470697732932280923,8743984171373354779,6404036816539279226,16541152801518433420,11593578285887346911,10228071538579121259,2371109609982699558,6403883517281695594,16439745476813032953,2443847173905472080,7389834183102638634,2495657592773634271,91]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_61 : List (List Nat) := [[w203,w0,w8,w21,w45,w234],[w0,w8,w227,w3,w21,w45,w201],[w0,w8,w3,w21,w266,w201],[w0,w8,w3,w21,w45,w637],[w0,w8,w204,w21,w45,w234],[w0,w8,w205,w3,w21,w45,w234],[w0,w8,w205,w21,w45,w234],[w0,w8,w3,w21,w45,w638],[w206,w207,w8,w3,w21,w234],[w206,w0,w8,w17,w3,w21,w234],[w206,w0,w8,w17,w21,w234],[w206,w35,w0,w8,w21,w234],[w206,w0,w8,w227,w3,w21,w45],[w207,w0,w8,w17,w3,w21,w234],[w207,w0,w8,w17,w21,w234],[w35,w207,w0,w8,w3,w21,w234],[w35,w207,w0,w8,w21,w234],[w207,w0,w8,w227,w3,w21,w45],[w207,w0,w8,w3,w21,w266],[w0,w8,w219,w3,w21,w45,w234],[w53,w31,w0,w3,w45,w234],[w53,w0,w8,w82,w3,w45,w234],[w53,w0,w8,w17,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_61 : LevelN true s17_T 6 s17_d_6_61 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 502 [6061285036591706592,17899802640725442650,1987369442751321741,17318837808293603295,16120227992795326093,12611320166308770136,12269048993924426166,17318837689757394911,18067416572457895565,4943733998282380941,12820140921525524825,10230706717029194661,13449110292397612838,7052685030355743410,506419791609594986,11576934574846512647,2442795941403944927,6559367510404074282,11864143741099598914,1697284251317346846,2495657592773310687,5363362720125437019,16116331078551450090,12269064187905176440,17627857198192995115,5094809959916012685,7923653495046928788,11758320284608290562,13366259257963734450,18060745642761227769,12563037002565030509,13094794441623023092,16708253922275801765,16108157027857436151,18018491596380873816,10055248530569676685,8709718060005278890,3665919711195336189,11018020580522308028,7279377718313908447,11420548871851679746,9862611114703943903,4900486707902302881,811891801185199536,17476463606319671263,16076561309368662157,10229232621804012680,17836751976003975016,4630833669906008205,8709710558043728776,10992723160095161845,10496107703878846687,1635564520668949339,13726391906737629739,759102791543219211,13513295882454802435,1878012740617778213,3209059926863688819,1009801709326706547,18341154927457918795,63629]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_62 : List (List Nat) := [[w53,w0,w8,w17,w21,w234],[w53,w35,w0,w8,w21,w234],[w53,w0,w8,w227,w3,w21,w45],[w53,w0,w8,w3,w21,w266],[w53,w0,w8,w17,w3,w45,w234],[w53,w0,w8,w17,w45,w234],[w53,w35,w0,w8,w45,w234],[w53,w0,w8,w227,w3,w45],[w53,w0,w8,w3,w266,w45],[w78,w8,w3,w21,w45,w234],[w83,w8,w3,w21,w45,w234],[w31,w0,w8,w17,w21,w234],[w31,w0,w8,w3,w21,w266],[w31,w0,w17,w21,w45,w234],[w31,w0,w3,w21,w266,w45],[w8,w3,w220,w21,w45,w234],[w221,w8,w3,w21,w45,w234],[w111,w0,w8,w3,w21,w45,w234],[w111,w0,w3,w21,w45,w234],[w500,w0,w8,w3,w21,w45,w234],[w500,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_62 : LevelN true s17_T 6 s17_d_6_62 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 479 [13448312093860168164,16088152328963994149,2994317281869169048,720609230678366431,72243275298109572,439065406942709983,10229250215820259598,1266717721972653000,3105182167181081691,12256767131295997764,11717599427892383217,4295723270286073760,11719673109743704287,11015703235695992740,483136269786385914,4251584966208234416,266764167718567995,16085623120571789371,4879818283451021208,18063031968829979210,11865255136708229517,64071716537259059,16076341125626564090,483756749206982824,16148375518786593584,10228800851654910739,16080667244294242553,334869622245426583,17586927023003994686,6565053781624556173,1881964383282473745,2163091073831570446,5833191618110947370,1237260513538281120,16357093232658385994,16149947996497306432,6562944311578866449,12911827512226689761,12903340836085960246,2543187587285849782,3797431693188173296,10228291568205122862,1254971512906187354,3687908996872533171,12168454239570560928,3967168062098673145,12877818226205467703,3593937592983403194,1218308935710]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_63 : List (List Nat) := [[w0,w8,w82,w17,w21,w45,w234],[w0,w8,w82,w227,w21,w45],[w0,w8,w82,w3,w21,w266,w45],[w0,w64,w8,w3,w21,w45,w234],[w0,w64,w3,w21,w45,w234],[w36,w0,w3,w21,w45,w234],[w0,w8,w17,w21,w93,w234],[w0,w8,w3,w21,w266,w93],[w0,w8,w3,w21,w45,w402],[w222,w8,w3,w21,w45,w234],[w223,w8,w3,w21,w45,w234],[w0,w224,w8,w3,w21,w45,w234],[w0,w8,w231,w3,w21,w45,w234],[w0,w8,w231,w3,w21,w234],[w0,w8,w3,w333,w21,w45],[w34,w0,w8,w17,w21,w45,w234],[w34,w0,w8,w17,w21,w234],[w34,w0,w8,w227,w21,w45],[w34,w0,w8,w3,w21,w266,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_63 : LevelN true s17_T 6 s17_d_6_63 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 476 [9983899856048989876,7875702912562400759,12168467433707892044,16072817830790860278,11136823404325117064,12168482078185990367,1277015735079020588,10122559219150129375,1785040260815293937,8104191567695619295,4613837621024700639,8104020684712379188,3677767648848163040,11664454583832982391,2594143791235400718,2170778425332563442,5306611744874279515,1565645371390334100,13092726858683916635,330047011601692082,8102668096132694286,4807738299096776720,16375985469244256270,3532800160340767744,3523700439168971076,16387247746012591630,1184570352913574656,4225747739462776499,17850262824083721786,12263358729313946509,10227685259006938615,17324035319443021739,1024344452953758269,10228574018315612983,13321492903500390921,3687229471308559036,11105757045280268048,12912121262171355679,2836119385243913779,1346905710661908231,15031008949241623310,10229662279401180670,268209643838979067,7750115105295955632,11808274557639024160,160724902230413063,16086314581584900578,13321381693557249976,13033162938747948538,15046824919981142289,16078353005297250576,3210494960278044600,11208887524996168472,13321573185682651359,1820095]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_64 : List (List Nat) := [[w34,w0,w8,w3,w21,w266],[w0,w17,w3,w24,w21,w45,w234],[w0,w8,w238,w17,w3,w21,w45],[w0,w8,w238,w3,w21,w45],[w0,w8,w17,w21,w208,w234],[w35,w0,w8,w17,w21,w45,w234],[w35,w0,w8,w17,w21,w234],[w0,w8,w17,w227,w3,w21,w45],[w0,w8,w17,w227,w21,w45],[w0,w8,w17,w3,w21,w266,w45],[w0,w8,w238,w3,w21],[w0,w8,w17,w227,w21],[w0,w17,w24,w21,w45,w234],[w0,w8,w238,w17,w21,w45],[w0,w8,w17,w21,w266,w45],[w0,w8,w17,w21,w266],[w0,w8,w17,w729,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_64 : LevelN true s17_T 6 s17_d_6_64 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 451 [17411365933952136209,9032834029404130189,1919623518374013713,1563061081567704287,10227681016031344050,10229021513802973500,9078064741400031324,10229584464206880682,17998881277047979132,10401309183740689485,18142997031071742175,9078075732231223421,10122277737058590702,14474551738977804046,3438744376555610365,10231836266692592365,288364026902667260,15627210163453820992,6561184837612113393,18361183052482347611,12830733957777603981,16086864297984888307,11682475482081658584,63619606801678848,1010776945042611035,11280944222887943687,11353003999268231391,17109717172644011912,16090321262420463090,10228053946565261591,344771120673120119,4098220195629817614,17113094803607314180,3303635718868304097,17359371043801585887,16115585533385631885,7822188305962684919,2173864858851603898,16334812568566206946,16135707172488027683,16293507929900371336,16077039207835274738,12961084723705018738,13942573004690836982,10231844506233087776,2820004482074419432,11582721538375165710,3354603279939928250,10230666390355304202,16094495774051379737,10231414055122107076,16780175326863482709,2201687955793153523,18367895683223898079,16116568868832375693,16056362772951069608,1048775595172728318,17998882182298118367,16080540074229361805,11671042857674623640,1127264263030513316,2187424123841337922,6575580770956795716,12857314748992642942,16303633231475582389,154294509862003776,3171215061060]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_65 : List (List Nat) := [[w571,w0,w8,w17,w21,w234],[w0,w8,w17,w24,w21,w234],[w0,w17,w24,w21,w234],[w0,w8,w238,w17,w21],[w0,w8,w3,w21,w266,w208],[w0,w8,w3,w21,w45,w730],[w0,w8,w3,w21,w45,w588],[w209,w35,w0,w8,w21,w234],[w209,w0,w8,w227,w3,w21,w45],[w91,w8,w3,w21,w45,w234],[w92,w8,w3,w21,w45,w234],[w0,w8,w3,w492,w21,w45],[w35,w0,w8,w227,w21,w45],[w35,w0,w8,w3,w21,w266,w45],[w35,w0,w8,w3,w21,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_65 : LevelN true s17_T 6 s17_d_6_65 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 424 [306285324487270434,3297443529372316386,802321529587544612,4791250237335997354,115087669022695458,2716333600682410722,17027530405058317166,2323329996442781407,6784024133633024126,3313649729234924607,17992970484890067692,16096566540649831757,10228289139695824215,16296994274679975377,13594759416511237625,17302260505064378300,12745364930139062314,13447766562525633445,5307848590184514226,12376633543150054346,13449138398855358687,15627220414669857458,18018491581639992481,17112919950661484173,16429851130903084013,4746866438991777280,17600314117291694303,7730574492528778893,13114617895737573483,16099029491440970598,10860062029456111576,10977769901443804041,15047054706854889695,6557277277682642944,15183612758101055711,16157517025817363134,3373215092273349107,6381029726292511488,13730895684775709965,14883826107127089375,15087330005636096248,10231836266700586711,16090175691019575262,12275434190052018920,13553538900792382529,16108404202499943211,18143811340710226311,10230995071791001229,141481795582]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_66 : List (List Nat) := [[w35,w91,w8,w21,w45,w234],[w35,w92,w8,w21,w45,w234],[w35,w0,w8,w492,w21,w45],[w35,w0,w8,w21,w266,w45],[w35,w0,w8,w21,w266],[w312,w0,w8,w227,w3,w21,w45],[w0,w8,w227,w3,w331,w21,w45],[w332,w0,w8,w227,w3,w21,w45],[w636,w0,w8,w227,w3,w21,w45],[w0,w373,w8,w227,w3,w21,w45],[w0,w8,w227,w3,w348,w21,w45],[w0,w227,w3,w348,w21,w45],[w349,w0,w8,w227,w3,w21,w45],[w349,w0,w227,w3,w21,w45],[w374,w0,w8,w227,w3,w21,w45],[w0,w8,w227,w3,w21,w45,w315],[w424,w0,w8,w227,w3,w21,w45],[w0,w8,w238,w227,w3,w21,w45],[w0,w8,w227,w3,w21,w45,w655],[w640,w0,w8,w227,w3,w21,w45],[w267,w0,w8,w227,w3,w21,w45],[w267,w0,w8,w3,w21,w45],[w267,w0,w8,w3,w21],[w0,w8,w238,w3,w21,w266,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_66 : LevelN true s17_T 6 s17_d_6_66 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 478 [306252303189467200,17933127136919428672,3315780209024667121,16069097114178215787,2163610193209852920,13285493509053180779,1083265103270688902,17919829187302985218,58784877533398669,17045551713421755312,12718745348928948447,18359169213714426691,11863794296676830605,17933130000019465246,9077756865690954562,10228204785140808856,16072866200174518254,5094815040408602580,2376248012058544780,17940334854565798132,17933099563042728717,17861165946569093818,10995582655600427699,12744616159554887560,16140775715755754114,711334547797753760,1117599371305652657,18193964193866063350,984174991952587579,16071130993708013791,16140142337778168585,16080961604464729639,16069072172379976713,15047137515454651816,10165383778635141136,1588045880965765343,6988328638868397552,17321110114868407099,5618251388746268768,14539325356284305166,16072550112002175673,12741295605752585896,3101020673983697843,3140009430760784568,16114053121357772840,1718175660192742153,15032448250561660971,14474431419954987697,14474358774574286881,16135710278143671803,13730897868010733065,2375895772564152077,3112160998737172703,17910989436038679007,16780182456051134333,1252265789826899452,10216661087263183536,2422365873768434143,2373714735654967775,4489511305136889725,18043918148506236895,11297418175955593101,4098134364968310751,13321382289612863946,18270531705421729264,9371859883344849119,9996276869012756703,17929357512539679518,16112787109762299693,9079053298707594931,17996921602473237523,9347466809426108192,16078124413200955934,3223607164104]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_67 : List (List Nat) := [[w0,w8,w3,w21,w266,w45,w731],[w380,w0,w8,w3,w21,w266,w45],[w380,w0,w8,w3,w21,w45],[w732,w0,w8,w3,w21,w266,w45],[w380,w0,w8,w3,w21],[w723,w216,w8,w3,w21,w234],[w0,w216,w8,w3,w218,w21,w234],[w0,w216,w8,w219,w3,w21,w234],[w53,w0,w216,w8,w227,w3,w21],[w53,w0,w8,w611,w21,w234],[w53,w0,w8,w612,w21,w234],[w53,w0,w8,w3,w21,w733],[w350,w217,w8,w3,w21,w234],[w217,w0,w8,w219,w3,w21,w234],[w53,w31,w217,w0,w8,w3,w234],[w53,w217,w0,w8,w227,w3,w21],[w720,w0,w8,w218,w21,w234],[w0,w8,w3,w218,w21,w591,w234],[w53,w0,w8,w227,w218,w21,w234],[w53,w0,w8,w227,w218,w21],[w53,w0,w8,w3,w667,w21,w234],[w53,w0,w8,w3,w667,w21],[w53,w734,w8,w3,w21,w234],[w53,w669,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_67 : LevelN true s17_T 6 s17_d_6_67 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 403 [6564660493699038299,14474425559896901594,17302258859805373884,134898660685957343,15555153695985021231,7556919468420386295,12938274157200203676,14474323911662690188,17933296942608202790,17107854027987193328,16336212271587638509,3255532558866783776,17977892458983297506,17302258855040529277,11381804751177291999,7625918304251431761,7726834751959708742,7034048008966026603,5788932479707978207,17992359589611306242,5458219777935761821,9820948568369661013,16522382250238730397,4261729854495343792,5425530379216138827,5445893960604793668,12949454991874371813,5416452780347143604,12948891395824501835,11381637378656034628,4924010316269112209,5578662653473471291,4295057119301474783,309569139378872203,11334158093142394032,3157478510142956032,17907352826333065643,13121764777704280477,4314903608684447923,73099625327770400,12358635012369693441,11383156815518247723,9418635911807712113,13317672117354083000,1010025997331872515,12889475342234071159,12747190282677001732,16183835914434895620,4064434]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_68 : List (List Nat) := [[w53,w0,w64,w3,w21,w234],[w53,w0,w8,w3,w21,w735],[w736,w0,w8,w219,w21,w234],[w53,w0,w8,w219,w227,w21],[w0,w8,w219,w21,w93,w234],[w0,w8,w219,w227,w21],[w53,w84,w0,w8,w3,w21,w234],[w53,w78,w8,w3,w21,w234],[w53,w83,w8,w3,w21,w234],[w53,w31,w84,w0,w8,w3,w234],[w53,w84,w0,w8,w3,w234],[w31,w84,w0,w8,w3,w234],[w53,w31,w78,w8,w3,w234],[w53,w31,w83,w8,w3,w234],[w53,w31,w0,w8,w227,w3],[w53,w84,w0,w3,w21,w234],[w53,w0,w8,w231,w3,w21,w234],[w53,w8,w3,w220,w21,w234],[w53,w221,w8,w3,w21,w234],[w53,w0,w8,w3,w24,w21,w234],[w53,w0,w3,w24,w21,w234],[w53,w0,w8,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_68 : LevelN true s17_T 6 s17_d_6_68 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 467 [5425561032925328564,13011427296472346848,6582937805718749332,16162062276969541707,12703263777722785810,6582855671186824691,16085593009482592736,2571601425639279129,4026128241848278843,3017323230855933972,3962297302844337,2845694591746384388,16096977439614458658,16076792872386670722,1298786973551295716,16070218143229931746,8226584117425453960,16114129756787732706,3694451718272974308,14693066444349920,7401303230619116451,3941893350778593331,2494417019544469518,17631791217270532575,1246154594345791901,12913143098555737245,3830838197252955632,16073380266712772666,11748499670129652265,3017186530290569987,10227739696399322677,4251462979615199507,2167148276531540240,5616067011141649152,11380986163989853151,16227671584939324274,7008499322315878401,16228354020936674155,3531726675216578225,1087665350519685303,4193730872063602868,10228588400125981153,3017187050805911577,3017149295312587801,14451473445998354199,16217565549377220833,16114616117911032753,16249252560410450729,29531632]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_69 : List (List Nat) := [[w53,w36,w0,w3,w21,w234],[w53,w0,w8,w3,w21,w402],[w53,w222,w8,w3,w21,w234],[w53,w223,w8,w3,w21,w234],[w53,w0,w8,w3,w333,w21],[w53,w34,w0,w8,w227,w21],[w53,w0,w8,w227,w3,w670,w21],[w53,w0,w8,w641,w227,w3,w21],[w53,w312,w0,w8,w227,w3,w21],[w53,w0,w8,w227,w3,w331,w21],[w53,w332,w0,w8,w227,w3,w21],[w53,w636,w0,w8,w227,w3,w21],[w53,w0,w8,w227,w3,w348,w21],[w53,w0,w227,w3,w348,w21],[w53,w349,w0,w227,w3,w21],[w53,w374,w0,w8,w227,w3,w21],[w53,w0,w8,w227,w3,w21,w315],[w53,w424,w0,w8,w227,w3,w21],[w83,w78,w8,w3,w21,w234],[w78,w8,w227,w3,w21],[w83,w8,w227,w3,w21],[w0,w320,w8,w227,w21],[w31,w312,w0,w8,w227,w3,w21],[w31,w0,w8,w227,w3,w331,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_69 : LevelN true s17_T 6 s17_d_6_69 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 477 [5268650688714851328,12701754315891675540,1156880026143209602,4747132688777037140,6989602238985613326,16228352332477655915,1167394582375610033,1347270231704969721,3535853726708511409,10068515984157717307,1419346508304855311,13317673380341693262,12693922800919984915,17560300276346835890,15994498046273708445,11226114032087724729,12744971314980356792,17910139007987056127,4170095947402703517,12876830621697805568,796560655915100305,10228395998473042399,14523538007985699700,1341501845577336847,993481292663873314,4291241684566545887,10205893362058300731,3115148623409754129,1025519939938923442,17382552126733958029,15691589873580314973,15169892518460562936,9417733500246555096,6025239816742761144,9419422319530224095,1576000067978864683,1393074499404247810,2167188210099856926,12807306864316582707,17374325640831742396,16110393981482791837,1153235976070302265,11212187429607899182,10456796613322709433,16212978313268686878,12101702236364476418,2581370831380599263,12837244824065016094,80538205084035866,3106139998665187600,14095687119907888075,624937177521]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_70 : List (List Nat) := [[w332,w31,w0,w8,w227,w3,w21],[w31,w636,w0,w8,w227,w3,w21],[w31,w0,w373,w8,w227,w3,w21],[w31,w0,w8,w227,w3,w348,w21],[w349,w31,w0,w8,w227,w3,w21],[w374,w31,w0,w8,w227,w3,w21],[w221,w8,w3,w220,w21,w234],[w0,w3,w220,w24,w21,w234],[w111,w0,w8,w3,w220,w21,w234],[w111,w0,w3,w220,w21,w234],[w0,w513,w8,w82,w3,w21,w234],[w514,w0,w8,w82,w3,w21,w234],[w0,w8,w82,w227,w220,w21],[w8,w3,w220,w24,w21,w234],[w3,w220,w24,w21,w234],[w111,w8,w3,w220,w21,w234],[w111,w3,w220,w21,w234],[w513,w8,w82,w3,w220,w21,w234],[w514,w8,w82,w3,w220,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_70 : LevelN true s17_T 6 s17_d_6_70 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 423 [11384600538396204529,1173714554364611571,4170127706174331691,134871055726141335,3109783375104417275,5322990990978394904,3791452860405816817,2919095686600974081,8506720440351954911,9419448193991854559,369951156722512066,16069439488791556693,6981270594127124041,1262307454535016546,63664015441344099,2441265672583590402,3511295542147686462,5819032447029959454,3314599087719145669,10708984593701207448,18281410447353880050,3311482546437087229,2441300857514418760,12818108569307127870,12926630506906344213,3739287264886727520,17819018948447254028,3818852233653385728,16074685273891594093,1894290713405954121,16099645071589984735,9403764585868111689,1019803018307166061,152581303559725088,3697654353225712610,16297987952982503771,16222262941532217858,16365541946907812017,5819180950292093713,17429526570051579381,2175618913570456989,3679763730823913953,18437696509800489307,16357885415340062109,1433039771375964689,12692001417019384155,6169357861702180336,4912848863417085427,69605541736738995,1911970271]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_71 : List (List Nat) := [[w8,w82,w227,w220,w21],[w8,w227,w3,w220,w21],[w0,w8,w516,w82,w3,w21,w234],[w0,w512,w8,w82,w3,w21,w234],[w221,w0,w8,w3,w24,w21,w234],[w221,w0,w3,w24,w21,w234],[w221,w111,w0,w8,w3,w21,w234],[w221,w111,w0,w3,w21,w234],[w221,w0,w8,w82,w227,w21],[w221,w8,w516,w82,w3,w21,w234],[w221,w512,w8,w82,w3,w21,w234],[w221,w8,w3,w24,w21,w234],[w221,w3,w24,w21,w234],[w221,w111,w8,w3,w21,w234],[w221,w111,w3,w21,w234],[w221,w8,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_71 : LevelN true s17_T 6 s17_d_6_71 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 371 [2397496035688444641,7322279971737165598,2369320692893164513,6784357420922167086,2166233392610003744,2382454922720096994,18076429326573637138,10781044813719635357,16079879531570437619,18060577678376090201,18207843234499437981,12827331722954858304,15195050863684104981,11381738780363922997,2166763402359476165,16090048915337581058,17642355924162369625,5468951027411537370,1288907054915051183,5550297310830742814,1629723767991054818,6475978994665964001,16090359912965739723,16074686056975614961,16545648754227746889,15855786764730277361,2158300877972203999,3839845651700523823,17683910741248496351,7628887725166257821,3311902081754808562,16230465091275993933,1563130730905615905,4682716527960646190,3471749614044473823,2167833538892734750,16090584538838688227,2171266525245526889,2441265672607371747,15738355894923468273,2441300856977923572,16073929687198458654,5088492267575843689,16291852874532118348,1975355211822108177,3960844916232674]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_72 : List (List Nat) := [[w221,w8,w227,w3,w21],[w111,w0,w8,w3,w24,w21,w234],[w111,w0,w3,w24,w21,w234],[w0,w8,w82,w227,w24,w21],[w0,w8,w227,w3,w24,w21],[w0,w8,w3,w452,w24,w21],[w0,w8,w3,w452,w21],[w210,w0,w82,w3,w24,w21,w234],[w0,w82,w3,w24,w211,w21,w234],[w212,w0,w82,w3,w24,w21,w234],[w213,w0,w82,w3,w24,w21,w234],[w0,w82,w227,w24,w21],[w210,w0,w3,w24,w21,w234],[w0,w3,w24,w211,w21,w234],[w212,w0,w3,w24,w21,w234],[w213,w0,w3,w24,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_72 : LevelN true s17_T 6 s17_d_6_72 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 437 [16145653170437732763,1306854232309490193,11381212152431976974,2598307652978170822,5549030761637617678,1022884335436254717,12779841563889622802,9430360727096339989,7875790021848804859,2438309910012621281,4754791713382588702,1008359775265677841,8006832374750319193,11176698343231095519,3960449555103771,7628960021298196705,8072440031738913423,9074947560603101707,2380397987780254468,16292099167476603739,1225135205054997936,6566786021673902507,11085150857147363931,4479709476824177441,1347172408975024033,2540294841932911195,17343496164984549552,17304221612603393437,13772069430472939421,17641742411907838259,12827108658512078749,4473052857852337648,11381011732154413538,16081811514649599783,8781788517148786025,12732239279684657428,818266840710974256,11380790545758227370,12735547186481848151,2244320869994925728,11380772318372077747,16275906930411167607,839271631165962809,4818750077430456482,1016224943385619953,13405995681109620154,10925163839193301232,795764952637536735,13092269450480725491,795788505467456416,3109176720718303]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_73 : List (List Nat) := [[w0,w227,w3,w24,w21],[w0,w3,w452,w24,w21],[w111,w0,w8,w82,w227,w21],[w111,w0,w214,w8,w3,w21,w234],[w111,w215,w0,w8,w3,w21,w234],[w111,w0,w8,w227,w3,w21],[w111,w0,w8,w227,w21],[w341,w111,w0,w82,w3,w21,w234],[w111,w0,w214,w82,w3,w21,w234],[w342,w111,w0,w82,w3,w21,w234],[w111,w215,w0,w82,w3,w21,w234],[w111,w0,w82,w227,w21],[w341,w111,w0,w3,w21,w234],[w111,w0,w214,w3,w21,w234],[w342,w111,w0,w3,w21,w234],[w111,w215,w0,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_73 : LevelN true s17_T 6 s17_d_6_73 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 432 [11382700583356855778,16293480156104351639,1225790616103263730,6567855407967035682,17752609949359934238,2716270034593011423,1192879622708733362,16114184811842708913,16073712577930860841,17604413812692360297,17369871388250193693,2187024446721729693,16076841177346304479,1302153896605392233,5619705860786008353,3809996130564414963,12804219447625599819,8576826363498115353,16131645322848923874,2327833250361487762,1297565558058910208,16282656647979589435,16100694378850934560,17428892022253794472,2967307567564267001,11381029324781182779,16079924283746226728,4079683062164485462,1234646683274742239,17861059976008870111,167742758966988314,13225347305585898511,16933486069903392720,1298957400054558755,10997210202628754267,13772065747832353807,12150136564781539124,17981148765112207839,16221440113491683485,11380954278011379188,7931368984482279702,1029932411029425682,1563677011050758733,2179166851682317745,12948899554456845133,14827174545056904404,158174778374356957,17703955469938184992,16134319377320233117,12897480623305654153,5452220821161053700,5430034153642177971,18001934818794622222,5569631114189543837,3311025345272696139,68914850867399972,11087706103966000095,415626249648338370]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_74 : List (List Nat) := [[w111,w0,w227,w3,w21],[w111,w0,w227,w21],[w0,w64,w8,w82,w21,w234],[w737,w0,w8,w21,w234],[w0,w8,w82,w21,w402],[w0,w8,w82,w227,w331,w21],[w332,w0,w8,w82,w227,w21],[w0,w8,w82,w227,w348,w21],[w349,w0,w8,w82,w227,w21],[w0,w8,w82,w227,w21,w315],[w0,w8,w82,w227,w315],[w311,w0,w8,w82,w227],[w0,w64,w8,w738,w3,w21,w234],[w739,w0,w64,w8,w3,w21,w234],[w0,w224,w8,w677,w3,w21,w234],[w678,w0,w224,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_74 : LevelN true s17_T 6 s17_d_6_74 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 371 [16296730396782616379,145489646349058564,148075778764833058,16134319368730251554,16094068407059476889,1943267412974577305,4463393347045268978,5179022396035030862,4930151944717988119,2163334972667556320,7730061390864834679,2175767614798773812,1565147903906198635,16311493486241667966,9934696877213748864,1766194467902709537,16105577245577216536,1765835583963237017,4465363569911568863,11087618783158881390,15601808460002551848,11381203497470418422,16105451170157163064,2414353299091094952,16833883746575425016,16090386174366374017,9804591658849960105,17547676860645285361,9824776250808505469,3351437464369160066,6769330519413956226,15601807921349995592,17409119494745223446,9415301808049355405,12240646217263652344,14412327139823157524,2404501217468100082,14850664307940557086,3211117055076865815,4472611164493439711,8387027740839241768,6172710389412489029,1788736694]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_75 : List (List Nat) := [[w0,w224,w8,w227,w21],[w34,w312,w0,w8,w227,w21],[w34,w636,w0,w8,w227,w21],[w34,w0,w373,w8,w227,w21],[w34,w374,w0,w8,w227,w21],[w424,w34,w0,w8,w227,w21],[w0,w8,w532,w227,w3,w21],[w340,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w293],[w311,w312,w0,w8,w3,w21],[w0,w8,w522,w227,w3,w21],[w0,w581,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w435],[w0,w8,w534,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_75 : LevelN true s17_T 6 s17_d_6_75 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 484 [4268122298527637307,12240567635145392863,16126895423282346119,16653827497941397909,10227984446118593456,11141327032910166907,11382863536028442385,11380852146576720298,12883283349038229626,84989146415700003,9811287449205270667,16756379021610753522,1739430670556629024,1045588351779912159,13266370790301552911,3052862804146130563,16722476323741796525,16072928954468041248,3085573367159884201,16073993161772533899,5376718653786608549,1419297566512327378,12470891412959912321,9300435565890133489,17572794514984901393,17456108221413338005,1018344297136619405,18084449574109351415,13315628911563991965,8134132233680302515,11174477109375694651,3110745941802064699,2500545597155815650,10453663130259676971,9915158312689281835,5804561686094364144,17933117952567671007,12745945795776082874,3290406323513189055,9417791920366102286,13262585500301113387,3310919473796193778,13382589403233237281,17572797813420569273,10228212180834183320,11381362079995387684,18228564787959638187,12878229630410144669,9916713047264703153,13393450718396449464,11381636294284678076,11182028417804110067,17572767267194336223,5251071373959834378,17563186284489580019,3137085956877245341,13393443508335800552,9921906860179818270,10227923372966983835,16335182432385757808,16074041345340542497,11381197356144652297,250]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_76 : List (List Nat) := [[w660,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w474],[w0,w8,w227,w3,w21,w258],[w0,w373,w8,w3,w348,w21],[w311,w0,w373,w8,w3,w21],[w281,w0,w8,w227,w3,w21],[w463,w8,w227,w3,w21],[w464,w8,w227,w3,w21],[w0,w8,w227,w3,w21,w465],[w349,w374,w0,w8,w3,w21],[w349,w0,w8,w740,w3,w21],[w0,w8,w227,w3,w21,w477],[w8,w227,w3,w741,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_76 : LevelN true s17_T 6 s17_d_6_76 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 421 [16302515648278838171,1418855842546400112,3110752254769707803,2500553293737210082,14684860882200867762,639273691443106233,11381637744436743672,4479712401341496064,16101055733962764770,16100190517625319609,12876276982605256693,12790367749658959650,16324491106065460002,13393549645979557361,13270870008267484018,3102560321445309314,3107071186186700843,11009346342710659551,9378889347551639595,12766344889347717560,1497973604321769602,6772558280993405057,10943735541036212191,17431205026357436303,12891584245947492765,14546569394635087500,4259983756031328693,17719452994706409951,7965068500398569885,3353380407904016825,13117260834701158367,11381414921682329075,12778928755572860938,14546516619701383609,3115148999605033880,9926691041783059120,16073883746078615595,16080962869713639881,13270734273670316745,9404239530122029954,1741629385037965352,14546514382931139608,9404126438751072954,16111671834259868104,3106246910869935110,11383140389231653419,2171828700184609092,5448782871301241311,10498375753973097143,3139821140791988225,1288044964454982174]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_77 : List (List Nat) := [[w742,w8,w227,w3,w21],[w0,w8,w227,w3,w508,w21],[w0,w227,w3,w508,w21],[w743,w0,w8,w227,w3,w21],[w743,w0,w227,w3,w21],[w0,w392,w8,w227,w3,w21],[w524,w0,w8,w227,w3,w21],[w0,w8,w283,w227,w3,w21],[w0,w605,w8,w227,w3,w21],[w630,w8,w227,w3,w21],[w631,w8,w227,w3,w21],[w0,w8,w632,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_77 : LevelN true s17_T 6 s17_d_6_77 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 412 [16145934758308329883,12754213944011139857,16794241942357217970,17357629435296201137,2171504446053002397,12766315165917061152,8102662798453896162,2202790311960248545,16081838678693977601,1306343157237201865,16337284500145897486,2202541772067245603,5068756692642560,2171265749116392113,16145934758299304224,1306345032246831889,4265240838322370993,1741635375517337311,3110606869277195051,14448596581102106753,11176557254976069512,11380850830389816200,17587364766235568332,9814889467144527405,6025247896314882015,1989214015157034888,10227923372966807263,16336308331505119936,9804749532661485089,4259168690403156657,3142112720331578315,12792495044853568062,4310118507091993266,14635514869034693163,16145942098456918043,5040549961852945,13374302794456531681,16081933285262289049,16251289901639567015,1153407152559298688,16751840237599890929,17488014100454568209,12682902324136959133,7698]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_78 : List (List Nat) := [[w0,w744,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_78 : LevelN true s17_T 6 s17_d_6_78 := levelStep_fast (nl := 2227) (nx := s17_x_5) (decHints s17_P 30 [9811954905317579675,12682895779307161643,4265414473858]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := ((((((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ (s17_d_6_7 ++ s17_d_6_8)))) ++ (((s17_d_6_9 ++ s17_d_6_10) ++ (s17_d_6_11 ++ (s17_d_6_12 ++ s17_d_6_13))) ++ ((s17_d_6_14 ++ s17_d_6_15) ++ (s17_d_6_16 ++ (s17_d_6_17 ++ s17_d_6_18))))) ++ ((((s17_d_6_19 ++ s17_d_6_20) ++ (s17_d_6_21 ++ (s17_d_6_22 ++ s17_d_6_23))) ++ ((s17_d_6_24 ++ s17_d_6_25) ++ (s17_d_6_26 ++ (s17_d_6_27 ++ s17_d_6_28)))) ++ (((s17_d_6_29 ++ s17_d_6_30) ++ (s17_d_6_31 ++ (s17_d_6_32 ++ s17_d_6_33))) ++ ((s17_d_6_34 ++ s17_d_6_35) ++ (s17_d_6_36 ++ (s17_d_6_37 ++ s17_d_6_38)))))) ++ (((((s17_d_6_39 ++ s17_d_6_40) ++ (s17_d_6_41 ++ (s17_d_6_42 ++ s17_d_6_43))) ++ ((s17_d_6_44 ++ s17_d_6_45) ++ (s17_d_6_46 ++ (s17_d_6_47 ++ s17_d_6_48)))) ++ (((s17_d_6_49 ++ s17_d_6_50) ++ (s17_d_6_51 ++ (s17_d_6_52 ++ s17_d_6_53))) ++ ((s17_d_6_54 ++ s17_d_6_55) ++ (s17_d_6_56 ++ (s17_d_6_57 ++ s17_d_6_58))))) ++ ((((s17_d_6_59 ++ s17_d_6_60) ++ (s17_d_6_61 ++ (s17_d_6_62 ++ s17_d_6_63))) ++ ((s17_d_6_64 ++ s17_d_6_65) ++ (s17_d_6_66 ++ (s17_d_6_67 ++ s17_d_6_68)))) ++ (((s17_d_6_69 ++ s17_d_6_70) ++ (s17_d_6_71 ++ (s17_d_6_72 ++ s17_d_6_73))) ++ ((s17_d_6_74 ++ s17_d_6_75) ++ (s17_d_6_76 ++ (s17_d_6_77 ++ s17_d_6_78)))))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 s17_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_9 s17_l_6_10) (LevelN_append s17_l_6_11 (LevelN_append s17_l_6_12 s17_l_6_13))) (LevelN_append (LevelN_append s17_l_6_14 s17_l_6_15) (LevelN_append s17_l_6_16 (LevelN_append s17_l_6_17 s17_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_19 s17_l_6_20) (LevelN_append s17_l_6_21 (LevelN_append s17_l_6_22 s17_l_6_23))) (LevelN_append (LevelN_append s17_l_6_24 s17_l_6_25) (LevelN_append s17_l_6_26 (LevelN_append s17_l_6_27 s17_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_29 s17_l_6_30) (LevelN_append s17_l_6_31 (LevelN_append s17_l_6_32 s17_l_6_33))) (LevelN_append (LevelN_append s17_l_6_34 s17_l_6_35) (LevelN_append s17_l_6_36 (LevelN_append s17_l_6_37 s17_l_6_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_39 s17_l_6_40) (LevelN_append s17_l_6_41 (LevelN_append s17_l_6_42 s17_l_6_43))) (LevelN_append (LevelN_append s17_l_6_44 s17_l_6_45) (LevelN_append s17_l_6_46 (LevelN_append s17_l_6_47 s17_l_6_48)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_49 s17_l_6_50) (LevelN_append s17_l_6_51 (LevelN_append s17_l_6_52 s17_l_6_53))) (LevelN_append (LevelN_append s17_l_6_54 s17_l_6_55) (LevelN_append s17_l_6_56 (LevelN_append s17_l_6_57 s17_l_6_58))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_59 s17_l_6_60) (LevelN_append s17_l_6_61 (LevelN_append s17_l_6_62 s17_l_6_63))) (LevelN_append (LevelN_append s17_l_6_64 s17_l_6_65) (LevelN_append s17_l_6_66 (LevelN_append s17_l_6_67 s17_l_6_68)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_69 s17_l_6_70) (LevelN_append s17_l_6_71 (LevelN_append s17_l_6_72 s17_l_6_73))) (LevelN_append (LevelN_append s17_l_6_74 s17_l_6_75) (LevelN_append s17_l_6_76 (LevelN_append s17_l_6_77 s17_l_6_78)))))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 1483 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w540,w0,w8,w3,w21,w234],[w0,w8,w3,w21,w27,w234],[w692,w0,w8,w3,w21,w234],[w32,w8,w4,w3,w21,w234],[w32,w8,w3,w21,w18,w234],[w32,w0,w6,w8,w3,w21,w234],[w32,w0,w8,w3,w12,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 417 [5940936556684923110,3108343752358568166,16610390754437311154,4263007920983552504,8283914185927768843,16599176780384958438,17347178617426273873,4975083012166270754,3673138063586579581,17508023441871385588,13184073445426229036,7633898209584041879,4551738417972099342,12370245843829832124,5989336040308892345,7077185873595217875,10259960449108861710,16229969332612914787,5900592991137104689,17755510999545239070,11868504006554150514,13405514849689321071,14942478586623385508,4277561722826337876,13373492828267289081,2237831679721181617,16597544798129163883,17344099954719778320,3337368219748862727,7711321417703985727,1953218606050410347,6420756022214803679,6230263162031852350,2471084714913123154,13071056377840603888,3022166802137658964,14937150559961893660,17632921527401520023,12949150326249440285,17922270941891050147,6595621747166307357,12733195021946649227,12734125552277435576,7740379309351941299,692177252008954763]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w13,w32,w0,w8,w3,w21,w234],[w7,w32,w0,w8,w3,w21,w234],[w32,w0,w109,w8,w3,w21,w234],[w32,w0,w8,w3,w21,w45,w234],[w53,w32,w0,w8,w3,w21,w234],[w31,w32,w0,w8,w3,w21,w234],[w32,w0,w8,w82,w3,w21,w234],[w32,w0,w8,w3,w21,w93,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 488 [5408368321698772583,13022352818900873445,13380674676772959414,5414651357405222065,341586416626872551,13024251017630025819,12862151954306631668,13308734610344720372,10055242014283510712,12806332347948157771,12731719518149913233,809427523800161027,5420992045924436781,6005070051572856525,4549467624223805003,13072209280255702192,5407121919506167380,13022352819009015627,13165351136788526259,12684023633202623668,1255138662710199344,11986988377561539595,13165348497915841366,13165918640745739952,5427978810494809784,13374313665245309771,12746934433254520420,5443460291608907348,7731433377817643835,13420520951167061579,5425097113135428788,4281549179214064398,12746606887937182523,7636056237325858400,795917301889715019,1251215441952178269,13101165629299886859,14357721249670805172,2157424566770462944,2788626152722767701,6570966463811119986,6971793439202237201,16099079310285288949,6882940525166510145,4908343830686528692,1953322782502073215,9163811460683839673,8233824126795779575,13115444510761333543,3744381034992986982,7740358122205286747,7749352778929755734,11028870784560630542,41256971035]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w61,w32,w0,w8,w3,w21,w234],[w34,w32,w0,w8,w3,w21,w234],[w32,w0,w8,w227,w3,w21],[w15,w8,w4,w3,w21,w234],[w46,w8,w4,w3,w21,w234],[w0,w6,w8,w4,w3,w21,w234],[w0,w8,w4,w3,w12,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 445 [5829349426806326882,7713658233441438565,8233824128490125675,6698078675909493543,16110210090176787563,10050292241700126016,13143950012407769271,10432789432636060596,1048100161036426123,12909417388737456955,1563655861749879800,17777599682520331697,7749405830901631767,2204996596085534091,11181198293666077643,13785395980494550930,11173036713718647193,4177541213909129657,2273063586676074907,16840787750175355826,13344037568272866960,7054155948606523896,14223798147823891446,17316136186888505037,6277552903562547097,14447508221237255982,1996816442971311558,16614255910911532827,6728904708630856690,12246806727440393742,6864704067369499007,5768646438759898008,1033873391163953934,13429614582497080657,7573677545872028081,12809558701079156299,17518907987334119652,12307492032203222065,2058621916519089231,8266345363511101980,17706048927091834919,15562295026661490532,16643768780777349343,11918048952521997226,1054046138523971765,3074094734603643500,8527379691076222671,6595621768354878038,17990273875594103404,160192517605405]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w13,w0,w8,w4,w3,w21,w234],[w7,w0,w8,w4,w3,w21,w234],[w0,w109,w8,w4,w3,w21,w234],[w0,w8,w4,w3,w21,w45,w234],[w53,w0,w8,w4,w3,w21,w234],[w31,w0,w8,w4,w3,w21,w234],[w0,w8,w309,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 439 [7848767437755274950,14548865706129084364,13311375920930546102,14730267289874855668,13311251676557867983,1008419253923784392,3444130525878476721,17782125988160232202,1034252068507857165,7445898616233436778,10498375663177362598,9154423709827656203,12252314103272124922,9633452464891471650,5896741748962031032,13605549622202660342,17671875474392740068,5700828280694411176,1989087244512412919,17627246536710478107,14988735650135516186,17373355998548270385,5738727925549191080,5827475769708121664,2207238028910455362,12579080677108847071,6243777261598297930,11574778400208904019,2157965153411967823,5340699242783629114,6103897344723499547,7801819909790954597,13011376209436220916,8133235161418320708,17629990139154688838,7425858834859588125,1034251699402503185,7662089003419215466,12806452807787506854,1511533450077277073,12252945545309391627,2160097305324071807,18132019496874541226,15716993226404393802,3339805073723314399,1021981912047182450,2159372529139839663,16869906076002280106,3110494940744003810,801061166391358178,1762]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w0,w8,w694,w3,w21,w234],[w26,w0,w8,w3,w21,w234],[w0,w8,w4,w82,w3,w21,w234],[w0,w8,w4,w3,w21,w93,w234],[w61,w0,w8,w4,w3,w21,w234],[w34,w0,w8,w4,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 406 [6981492375945624037,16797849580705382643,16511167587554300131,1288921449480523312,5644803771077959184,10511230426064847092,12817091100479005755,12329636538035004707,16081884568809443551,1215706226126379105,16571610392014298713,18132019085021254111,10452276055813185354,1215790608623645151,16794168317981695481,15044610864260952496,16097339883714252275,15856197911995312049,17348080303380516669,2159953069970684484,7276351477607686059,2158303105806228831,15502020295642963931,1563676087644530547,14491206560388498865,1654598831930000454,2180784990696394975,1005786393565258860,13969956870057014439,3765897085517604002,6077454140592742212,7802135491768947035,1964050756794377324,10352164025515002139,16086928603409818659,5030319689571780176,8234467095281458206,7801460584615265063,16531706464700210676,14378900672664200896,16082625596774247542,13171169695870765505,12950306070346514657,14324489628389794744,12902677752402882806,11664080109069400248,6565671078372797567,17781456279985788339,1907428293575949]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w0,w8,w4,w227,w3,w21],[w0,w8,w318,w3,w21,w234],[w0,w8,w3,w21,w37,w234],[w0,w8,w321,w3,w21,w234],[w117,w5,w8,w3,w21,w234],[w117,w116,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 370 [13596856221516799897,17999510648467349404,14635463701199304221,16130800890169501177,11487676424427380417,17559317372552026367,12806209298337749533,7814221106464472242,14684860751313336267,7708207746376970719,16099267989853773305,16597144222398072769,2820632279371867728,17357485520479135525,16095053580622314781,15122844697940076241,12874430904484957735,15122821642215960098,17502867345962855977,4563807114327670045,12670611413527553622,1017250367725706743,17573572697403810271,16105140909928210314,17789745854429091297,3075850922097591368,11221555732012803188,13382887087866437531,13378958279379193497,7155768107879190114,3593964315944739678,8134378409852542451,4229912552469308275,1360964566783222571,15122874659627267429,6836991099435044458,11869882875069210101,13596245992564636235,1953206669177248499,16529778199842226399,6117785080156288609,17428742976635526958,16072093124334804564,12806279587276305905,2159910332589412241,12806437993205930879,145]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w117,w8,w3,w21,w18,w234],[w117,w0,w6,w8,w3,w21,w234],[w117,w0,w8,w3,w12,w21,w234],[w13,w117,w0,w8,w3,w21,w234],[w117,w7,w0,w8,w3,w21,w234],[w117,w0,w109,w8,w3,w21,w234],[w117,w0,w8,w3,w21,w45,w234],[w53,w117,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 513 [7048660144645628133,1217755663974153998,17345879908253823206,5816036898892390173,16109852750717383135,2158876916180237553,207045624407651823,13354960460776059312,12890727298060620209,13965608706615919796,9825448969185163054,2038816394382194267,2057896471614475036,3471706490332978972,12185363539298315115,17726976618745465739,4111214726082228269,16080681337344277116,406845026805637841,13449358746546262495,818061212482505640,206935410093034379,7758016467241248953,10055299581645396394,14462862362321579215,13380245030568508065,13021236488102851000,630453228604434120,10037269624906287195,16721294463773826955,15000923023111596683,17306765851285652191,5933059676586806155,16069452662078874554,1034250907626283233,1359988930754029162,805476631930674064,3312592045187345675,3313757298459991825,57888174095064865,14788926044420428255,7291659803850497809,16126629187968259789,13799275333279217137,1359959042414212790,18044634706038463140,65983546075861293,17557888929410915824,6509573218334334493,822932409007599898,822850683792681835,1359839313935740410,1359991132109594534,11143796160828878328,8428124660957946297,7767983015241016907,1953324918646991755,6709782931436778681,4950741178131362883,16072902245120128180,12014762540114244752,1285190331528890]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w117,w31,w0,w8,w3,w21,w234],[w117,w0,w8,w82,w3,w21,w234],[w117,w0,w8,w3,w21,w93,w234],[w61,w117,w0,w8,w3,w21,w234],[w34,w117,w0,w8,w3,w21,w234],[w117,w0,w8,w227,w3,w21],[w0,w1,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 476 [11581661023359882806,4476008718032371726,7534767443436808367,3313113370922192474,11581755325629127361,12748014190846479197,17357093488441765366,16132225852358681869,16648720614869987090,5257637963100201152,1012284146354162700,6200441847017729199,14924348689186819179,3313013449862089740,2512782290013314834,206972266285772276,13338285064135816894,16081336319018972856,4930152056646137634,8605084445768361842,1250736455449753206,7740433677238430555,10439180481422780086,10020064468487788795,7717930673642376043,2788298473993771803,12012882975556810336,12806385122918791930,5094458975213808529,7735795867536017839,2237843716733513540,10439177870138324663,13225788698685826684,12157019353107861096,13334185890223894010,13900564315346940344,4094298902116141862,10041638877644055007,17921719641628687118,3310586490887331613,12505207036873247584,1215724069991264703,3004667902567823799,13389728536879396761,3357909170970622217,11077053780921086431,207053123198359993,9236310002514172336,16073679118350125963,3313262702283846930,16096478535195990993,11408109936588666658,3341427792093831647,16078731264214069858,12333866427848990770,16085486996459233970,3312083285419733554,811680333619779]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w0,w8,w3,w21,w38,w234],[w0,w697,w8,w3,w21,w234],[w46,w5,w8,w3,w21,w234],[w5,w0,w6,w8,w3,w21,w234],[w5,w0,w8,w3,w12,w21,w234],[w13,w5,w0,w8,w3,w21,w234],[w7,w5,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 414 [5993720345794572773,17491768018213926629,16110270836063040301,18172832932550277682,17746386426441749293,16076473428553749293,17312645404796253824,17808409345130632237,1004779575359531021,13150756164595670888,13452730058848289201,6038858939828488881,3967167756454028094,12946506085204644407,2167150809817751042,7374171475769561571,6220911861795021759,16072888723507662862,17946370687082845490,17961163974502212653,1953325574911206445,16113108568500350457,1988649357652639298,6293347625446193435,2643867291190867494,6222717234644696834,5412283639134905675,4950494911767175148,13022469602968526667,12948221522319828147,10063921442525673939,16070109262737011339,13441938154018027314,12949173561218979496,13020104107073004468,4268080067058578356,8726598643635006969,6104159968379161429,12991542482660903694,10714311679834140148,5414651349083509471,3665649939706589415,10037199051027055800,3311184647426133067,12950191848874003317,7368415786295687635,12988580013538522709,8584902928980712339,6595621725834239746,13022513323258722875,1041996440646835]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w5,w0,w109,w8,w3,w21,w234],[w5,w0,w8,w3,w21,w45,w234],[w53,w5,w0,w8,w3,w21,w234],[w31,w5,w0,w8,w3,w21,w234],[w5,w0,w8,w82,w3,w21,w234],[w5,w0,w8,w3,w21,w93,w234],[w61,w5,w0,w8,w3,w21,w234],[w34,w5,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 499 [6103895604215844683,16090010924733478454,5418757565157603890,5428609299269459217,16481559312352398667,1953313969178719152,16481576905199563961,17295066437327763920,1246968524623258413,7324370639224283359,3311354592678163818,16090045212527971237,6628545345426312274,17667050986729087199,7371078998177199131,7255551111679141451,13349992784123192502,3724477874112795057,3311072939816645707,4950664678516804420,795794884855641012,12990176488070013535,13351848010182800304,3665648682028143025,16073640849022574387,12983297982628672672,5336189737616061295,16086094867782098699,7124480563569804880,15146517402045787634,4463962177929023091,14623403291509331379,13890619001511689558,17779942273923806160,9668655979059439149,4270684779022835467,16085525516721961275,1007226178803464546,2842452023910129540,17601603873771172931,4877649476226627117,5425820362144572772,4877649342089786427,1964052945907759931,7300374716904450331,9515530191749035605,8585744235371804996,12614096233186935858,11592254643106422349,13203279495294571893,13021704983999636819,13367824934295090099,13169571219050127795,3665687864403503288,6562126409614155572,3527359811166092171,17560725996909183711,1042003942926861]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w5,w0,w8,w227,w3,w21],[w0,w8,w127,w3,w21,w234],[w44,w0,w8,w3,w21,w234],[w0,w8,w3,w21,w33,w234],[w703,w0,w8,w3,w21,w234],[w15,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 424 [3106092409988041499,13203183784066922699,12917132744251816817,16112132461286964401,10500454318880822001,3312709667745549083,4268045951156435767,7124478401640118415,8277497861228257713,3311195084868169205,1037356658291850230,14565343123348602469,16106893146078442022,12836866126162819442,8277425310239368629,3313931206259505723,6605420223188908775,2519533035756896811,17358662016862560479,8410256053826315637,12791031117909281618,3124147403694288372,8498545570744052402,12948452450115647462,13151319431696396836,2717280822422416884,4261453644163298738,1004913507946889951,16641915964705059572,16093022590917142018,144152461176102018,3314230270161858036,16090361871874580472,2716395012155634306,16069441850367419826,371271374862623890,16078529265725418999,16551333042827173968,12333269066758827504,16585450845588753906,10583193256824558896,3978707321493589561,7112216505112268389,10583233861915665294,16213295238777736763,1037643066500001329,14424450052411130591,16072890834590445798,5794843026304515232,16071406550653263662,10905253555062312338,388730827914806639,65376283]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w15,w0,w109,w8,w3,w21,w234],[w15,w0,w8,w3,w21,w45,w234],[w53,w15,w0,w8,w3,w21,w234],[w31,w15,w0,w8,w3,w21,w234],[w15,w0,w8,w82,w21,w234],[w34,w15,w0,w8,w21,w234],[w15,w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 440 [3485902380859799040,3516550229886104755,5789071716632023808,14775761533763802630,13296226999516704992,16115769213152013813,7506926096339413106,17540198398211568452,14352402926691334445,1255143298053879462,7728181818259644639,16068938489720952427,7721059481968902562,11592047934973899378,6568618278542960319,13021211503098553931,1033207668214869494,2480091922752890475,7731273578441304939,5434555741127668447,17372269718144516831,13165147914472721165,7740286581657505286,6703153994517619423,1031340120956445407,9825447181462210144,51935292862300251,1572653533765764563,796580580627385841,16289083210156863968,2670112470501699058,9154810332044254990,12705184866153580216,12717637635461950966,17831406851311404726,7958527350089508816,12118620413946220786,1090100848852072114,14929704053941151885,13001728310136338106,7740286674641408246,1041941773225067952,13271528534530978018,2821271154057773746,16112102716717850382,2587073791961709409,8246803541267935120,2812114096976949278,130769496103]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w46,w8,w3,w11,w21,w234],[w0,w136,w8,w3,w21,w234],[w137,w0,w8,w3,w21,w234],[w0,w8,w3,w11,w21,w45,w234],[w53,w0,w8,w3,w11,w21,w234],[w0,w8,w3,w745,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 295 [5899748917664622310,2164440175367201503,16516245770095145401,17374424068024034560,11736104644292662545,806275619190431320,5418052650454983391,281241457921800235,9258971854766361355,8536026056129973752,16874419193807876871,5959312034255518256,16658350627757119310,9258972609444559363,6200898195181735416,2513079003767308374,13518526198984180,3312965995104957443,1958490453469103594,3111413072100053249,2842334750064740424,312161593719648331,16160525722216280799,4468700784786333760,1491500008781918211,5644752027780648720,3869400281924451923,8506861958374798047,12946457156980209166,31664954]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w138,w0,w8,w3,w21,w234],[w0,w8,w3,w704,w21],[w0,w8,w146,w3,w21,w234],[w0,w49,w8,w3,w21,w234],[w0,w8,w3,w21,w149,w234],[w0,w8,w3,w711,w21,w234],[w0,w8,w3,w712,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 320 [1012363094995068165,6302354532933214943,16513304246951784462,17428964041036391794,9267975585211640589,3107050166708725000,338578229834034056,9419326099272727223,16097680251607733990,16782962255095730,18028040525267310729,3139864029061417773,10988922121990408888,12334789722032722150,3310998352103897062,3520458062881284027,281241445257151161,17841160558194929136,7453010466313861933,2190190213016215566,16077288556726190567,8757407863931865266,4500632107586969200,12360894622103765222,1037286301403865776,3585673505400118883,16227528146423038687,3523677984054906481,13718495714755193614,13295384655888171743,12353492722529787650,3107052471788743543,33464]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w10,w8,w3,w21,w18,w234],[w10,w0,w8,w3,w21,w45,w234],[w53,w10,w0,w8,w3,w21,w234],[w10,w0,w8,w82,w21,w234],[w0,w8,w155,w3,w21,w234],[w51,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 358 [12334779827137409254,16597544797926744293,3312591998265265937,16181910344754913356,6043881658692620883,16071665574254600278,16113985445052812978,43960633911175346,415139972718270417,16171051895528415296,16172552133468449570,412227493248284336,3310228997713980262,1040366725491482843,13296227451914809963,17294667316217277189,17365946331188694061,30449852217229696,17503001855438568964,17705874479168092973,360864574052465709,169879336420450309,2370964370036228638,16070249014486217352,3310753455976373698,3310377585567726316,8698603886122220061,16086063996655034210,12838455468979254482,17477107524638059306,2475620458828033325,13124022848382756187,15194875988793576312,2501102030268789943,17428717607904260779,10025626683804974675,17634639146331611723,2932506510486125869,2990635493138231947,5972571]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w0,w8,w3,w21,w39,w234],[w0,w746,w8,w3,w21,w234],[w46,w116,w8,w3,w21,w234],[w116,w0,w109,w8,w3,w21,w234],[w116,w0,w8,w3,w21,w45,w234],[w53,w116,w0,w8,w3,w21,w234],[w31,w116,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 426 [17646513898819285477,4492020867834174765,3314318231082115074,16108581969195824381,2475610194913915106,3310832244165313056,2715922546017903150,13094975314624624050,1023413598642462290,3905996224480928479,12338368618379491127,2175767614800798387,17754708286338302258,16577276229097774637,15194879463635488337,3523465472872113497,4673329981355790565,16347945566081235204,648993389871569670,361834080847483728,924559393828064051,391163214762422275,16198708016937525349,818397681723863619,17344681316421223648,11841180872704568621,5252005600133632735,4901046741097307921,16158927559080694870,16113367056852132896,6568579613726756528,16088189252445427019,28781801096169682,5404420194049468274,17632790815003454964,16073702505316662573,306315448111026096,18090392230039696398,5778185267027051859,177650320104378469,12734667574214165936,12736425010498896640,962262335712]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w116,w0,w8,w227,w3,w21],[w0,w8,w164,w3,w21,w234],[w165,w0,w8,w3,w21,w234],[w747,w0,w8,w3,w21,w234],[w170,w8,w3,w21,w18,w234],[w170,w0,w6,w8,w3,w21,w234],[w7,w170,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 408 [16072826807259111655,8264856878461955282,13330903584983802482,2443239871769189553,7939276368850904871,11398030245504387104,8248386866152989407,3311243386183673374,3720502080762799838,8083929305993261898,10752360911627037296,10592522096596398379,3544363752945152735,505048770860617313,6017078172545393591,18007128103493243577,3691577325123936045,16110220537142391988,7003431861308429042,6921504922460841230,12327111201538593550,2172113850490104497,2464351024095309827,16009717121325146641,64740233009033446,16578003387379180005,16365537771662729232,5900654846452776529,17500713440534183998,3310183135389363700,13296226999516573934,500707897282749797,8011324159459667971,13142067208852586720,6128941834140049155,1266356128244953094,2842399229062622473,3310392065502239488,188527]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w170,w0,w8,w3,w21,w45,w234],[w53,w170,w0,w8,w3,w21,w234],[w170,w0,w8,w227,w3,w21],[w46,w8,w3,w21,w18,w234],[w46,w8,w3,w18,w234],[w0,w6,w8,w3,w21,w18,w234],[w0,w8,w3,w12,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 437 [1022370116286517059,6200950993473973748,17500777106734514262,17528820713709977098,1387636671554961197,217099894589965086,3693796180377145571,1093794175448055824,583219111768485889,11074352722557804843,1011390210121513371,80510583044172033,1036126985232854544,1039754128826102495,1036125258955820640,3459854134124867871,279014286318175199,3338578956487221043,505493019396801503,279004390709789663,3340549281441636186,17374328671388819280,10761652245529964561,16597191729038164959,1431864572090144341,13339190491130969585,17415906566001234353,17752843830370916625,16135317699274625341,2018113666896808177,13740728759047156447,1431916741953238967,16084627918844845894,16092809932405745939,833475655080266259,18164107239295224576,8246913550314885437,161554747914844140,6583114885810550063,440791878161567432,17332947935906123862,13478021400851648829,13419334910810786571,515400739597713571,4463313668397010439,5788660593469358898,1950081882470248565,830390623508597504,23432]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w13,w0,w8,w3,w21,w18,w234],[w7,w0,w8,w3,w21,w18,w234],[w0,w109,w8,w3,w21,w18,w234],[w0,w8,w3,w21,w18,w45,w234],[w53,w0,w8,w3,w21,w18,w234],[w31,w0,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 489 [1062961685068056160,13859112416646987824,16109395319018634748,921533542277052451,1004549150281337662,12745199043521268893,18213120471144381636,18001132931877675581,4464682175754711613,5815942302397155522,4521807567318765749,4275364462657741636,12817448024798387979,17294912232382050311,12733840804471124285,8217708380705262336,15906960046667795314,6568512725426679986,15478682074039408182,16085964180227484401,3472332701536497923,3508639731952852238,4464388657728467935,1432183430460736275,3320054383471836371,17600986537284514923,7234264673865113661,4463923751374206277,16089754828502938627,8304063990590551347,17956941606309543412,16086929007550178109,5052561799270759475,16132725458262710870,4736653505661771315,7369389090491634097,7371060000131646515,7751004360721872212,4464267089974871732,811492637410386736,4890710464031311027,4464268163496009538,4890698365651514452,4900747901044801015,3783288950953472047,3473461012868715366,12768050481751330352,4629123221434532320,837866391374532835,3548285942547284746,811182922468107]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w0,w52,w8,w3,w21,w234],[w20,w0,w8,w3,w21,w234],[w0,w8,w82,w3,w21,w18,w234],[w0,w8,w3,w21,w18,w93,w234],[w61,w0,w8,w3,w21,w18,w234],[w34,w0,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 460 [13771433602671572453,4261731143897708517,7257000170510578871,15758581843516240651,17344685653601071801,12805053915915570116,13710047138702817745,8570827000898352883,17790756683437797179,17845237812100719907,17772996462198789437,12329636538041439037,10583263764500626719,16560287054598987356,4466042775388896753,4463704807130921491,2683575947320490548,17677718450844423135,1067900332233973713,16086017970884516635,3847029786679696625,879096988100921013,3509181592535842291,10754019238826431455,4464267756506791411,1022372451222109652,2369739139870613309,1969162723790058045,13000535420037827633,1024573171609821254,1255185251556152838,6043607765161848900,15365705934869409804,7209704511696733991,16094533720289408352,17671554315830173267,382899454195380481,6158217293471155302,5094814730928158034,7714165900521517792,6043624972037129233,1010784506059358260,3919076299131018052,7196524276633391957,3681197859560894512,1087604345791525297,319481464701787635,1216992512259601198,4266654730087030558,17451504997265289999,16073470706949807920,16074208071629476963,3020131]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w0,w8,w23,w3,w21,w234],[w0,w8,w23,w21,w234],[w54,w0,w8,w21,w234],[w0,w8,w227,w3,w21,w18],[w0,w8,w3,w21,w261],[w6,w8,w3,w21,w18,w234],[w8,w3,w12,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 389 [2802689112109085157,3340267805983949535,16318298411130286306,17303571105248853490,1031854301885985597,7196518156509274738,1018572916119481128,1018767750382572511,16518690163902735327,16540646052689026545,18042509873152802290,17884883887674537533,2716275011485656125,7196509641413858015,3338770573748793900,17306872689245183207,17908685995232957245,14635355157944631430,15437769748422602233,17999511011412527899,16111919092020142166,18402798324293565955,10097851404715837,3737721762980445680,2014303088843963901,16264279324957023179,16126030790645767936,18210528479278119011,4463314299757012797,1977245429392395078,206917440745813762,6273283791572135505,16094671264716939099,4465675134383813427,6043649465650981828,13286708702896584126,1953202328005637557,13897905306562781227,4464883483663004428,17336393424746831735,8349528261116798781,8349628895279668940,3421354392963708862,8349527534487199493,4463093885031407364,13240217333494770728,9502329151330127543,9502322193019566005,10970193851842426807,18443048971347883952,18356303173537488834,16072983335671670845,814602605119278963,6773620207254560542,16197264176375890911,5829977819452030450,1117982929435353168,77650938655870977,13477876471608434462,12112095]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w13,w8,w3,w21,w18,w234],[w7,w8,w3,w21,w18,w234],[w109,w8,w3,w21,w18,w234],[w8,w3,w21,w18,w45,w234],[w53,w8,w3,w21,w18,w234],[w31,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 406 [2162622836991405824,2971796946538221653,11316965325855986144,5621780821624198111,16098466498989102047,17645276023421123024,10655407926633593149,15050781473967656456,14542369194463804921,3482114240418614796,10655248133618570207,5815567521493857036,8920520289554784011,4465245092130263217,16071940009773555783,827268061001879443,16069037028493734368,1006466737215353251,3548262694446297292,12732700753637607344,1022369011700862455,4464373309578939952,16082882107450385242,11808189972310079139,2175768147577131480,2166251077391740976,11808175638077234995,17513124563521576475,3732345522069137981,16878911635641851659,11808160094068338915,4463546476248560399,17632682411620843563,34689551924419389,4465516800910114292,1022055067613540251,14695297544689268980,3410461133020336915,18315944173607009790,17357395498166635325,16087108432870568418,18103906125595150707,4559126366044277748,16069670505569857350,13781929189019877763,4463564069064138556,3408167135185159212,16068944891597746448,4651160649519281859,1273460896439221744,3401066400393199663,2000687863195177744,16357324410492027633,4450646925077832448,4463879898683814158,1022373319655076620,3683399214209711600,16283958458468008927,1]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w52,w8,w3,w21,w18,w234],[w20,w8,w3,w21,w18,w234],[w8,w82,w3,w21,w18,w234],[w8,w3,w21,w18,w93,w234],[w61,w8,w3,w21,w18,w234],[w34,w8,w3,w21,w18,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 397 [53044697458667749,4463863135593419743,820732515096507274,1979041143812513619,803960666414846385,16072091693837816799,5814925431907679651,800263556516011854,17857862607738098655,13390291819093658941,6125985484779221425,17345303313887901551,4463079371856402749,18290207912101142461,15267013183738874723,15127902386315529044,13156104175760571679,4467188058765802992,6112474656995008316,17095084406550109998,5900805189048194015,2246825502273889247,15131284524317425149,2241415828125793781,16370116132739347805,4464050460196486640,5205580848799019918,15266980377187463648,230213465035494357,1025663889997427427,14861298426560187953,3687918009400168928,16280017808794256351,16069705091883671041,18320063829669856979,17371176369173426912,17572767775766818061,16077288888005238273,3246516099210938371,15050836854297865712,18807004947496434,17366127824879145183,4463314170908041328,361702071006855369,16155502708094197518,16088121473904688624,3472278880497086691,16077288904638545392,1251787385536067843,16388385673838842079,17572815055580249584,2177225514364648952,3593969525695921649,1120619987095731699,208043069975507187,4463349934262050563,1361107700329669071,8084471281]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w8,w23,w3,w21,w18,w234],[w8,w23,w21,w18,w234],[w54,w8,w3,w21,w18,w234],[w54,w8,w21,w18,w234],[w8,w227,w3,w21,w18],[w8,w3,w21,w261,w18],[w0,w8,w41,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 381 [18284596061654998907,15653940219472707661,16072084689111998331,1962988939383388051,16946550561275626463,2327783767603354395,17849178403609805535,12761864672788820045,16072554852377547505,356873994971843811,17851511704028705759,12803857220876853325,16095072376963453681,5617085957769550595,351175552708960128,10105499993254804987,15200743715000730591,351226061594237723,6723693871677591036,18243830422042443055,1953386816329348562,16208540755856088367,436289516278468080,17294111805385232467,3316764644400750470,1983538652256510943,16561131133149409051,1954001576998137858,17311364041520711791,5715595973194953037,1504069168179294301,2184417609170280197,15005419493397739631,7011528362022673157,17948216161430082783,9889324280433313853,12411351798550537183,17646193831355170288,798508917841727088,16126206367776904415,16203456614107053332,8092394606249852400,5755668433721035952,16071444891411917822,4466343634618153363,1504198143712157627,4463881978737963455,17572816214338821982,4633624732311174645,16515348485917055771,16092527909152714995,7187567320086437635,3310961821259556142,10439166283292304990,18042068772480552559,12188112242318406221,12404285230590600415,8803733389352606617,6501268077995238623,13454981870363193823,238126889148586681,3696884799167870175,11077088853475957659]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w0,w16,w8,w3,w21,w234],[w0,w8,w178,w3,w21,w234],[w46,w186,w8,w3,w21,w234],[w46,w0,w6,w8,w3,w21,w234],[w46,w0,w8,w3,w12,w21,w234],[w46,w13,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 420 [4543680323988181222,12847501372695740004,16370007724608932723,13380961076747654325,13057306733601012154,3809846699660391603,5618580143770652151,13417595040677206339,11223900429181210099,7393144470114459547,16596580624449233375,1019193330635105824,16086345723631449311,91443102034702132,12858430400150528482,4962722883180866338,17682660609698512418,1031858738889637677,1032807414360196319,1217397851706887760,16213273333089579488,7227698810342874673,14173428112052143327,12808736676886236657,2457855378391780852,17681631708465327132,17421571896442717261,986290269431209129,13842940720428801820,15655883399010307505,46247628317606962,18177899961469453535,8990027377945662541,434077785668619008,630298197569730167,5474329304518854747,361801332071358944,13145878669723299979,16153582875715790584,8505523991686086708,536034322514118838,16645950235005023408,9825456629357684912,13863774345488654427,11025263855851810817,626810108331675531,3426028722719953887,5619317919458390027,37]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w46,w7,w0,w8,w3,w21,w234],[w46,w0,w109,w8,w3,w21,w234],[w46,w0,w8,w3,w21,w45,w234],[w46,w53,w0,w8,w3,w21,w234],[w46,w31,w0,w8,w3,w21,w234],[w46,w0,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 439 [7184988864433542694,9389435870307689005,803736829344068314,6115719163987647243,5615995756887258452,9164140354205850772,12743779766334517978,3242788629633842672,16071452471460025887,14786269707906253140,13607948290542026227,6005046655954263556,3313757895842289206,3679509012890640548,17379688037129400801,16115079244385838413,5203029155841878564,7324370750725742336,7730072033572504938,3756070208536577716,1255189650676667974,5616238613932929028,6115677464850986101,4726825001597357561,13070683367252859313,2657038353052676948,5615993766045594700,6144708817059898388,13064361994904552788,30195563220769092,4690133162362094644,18254460639854412544,12276025274796301596,7142166997525345503,217091313304294710,3311791005095891171,3693019808517972148,14065027257205993953,3515680591715651056,3513501531825595359,7801042747811480033,866579219220870499,16227437293719007968,5620304177781858097,3509515716075057926,5616271185285287472,4390]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w46,w0,w8,w3,w21,w93,w234],[w46,w61,w0,w8,w3,w21,w234],[w46,w34,w0,w8,w3,w21,w234],[w46,w0,w8,w227,w3,w21],[w46,w8,w41,w3,w21,w234],[w46,w16,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 454 [1040370769979110451,7310857735674060580,7730065582606058855,445997366621969924,17586956012643307606,16357923102824347213,6207659792217484800,1391036361189258839,297871886286802420,382899454201237851,7710471525681595494,649607980381128372,17549120579192297139,13308757983551006013,16228917481531568707,16084152336818333233,12762691404193281380,4818723185937158969,16084803079522682557,3678390720727824899,11172868925540995120,14073178849134567321,187791743910488987,13372107443859294073,4818739020093299132,16184161253307881918,16158345435061346193,16128601866912729791,384177219547696708,65778099756356831,7268543727044329625,9677662102518451815,7850582732161544934,18042791260247351086,16129164861893490253,5616117240589844068,8421510636125871895,16112080234489531892,16071223773399742068,16120439129293916532,18263467977084973172,1851432004155138033,9574643247166578585,16112642689257303024,7268641134031249296,17500828071633030760,16089195377082715757,17835625643386013060,18051798644543162445,11042755211127903021,5619794005909418395,10727303068023840744,4129230782443638257,17768072004536407263,17840129874755033595,17989995920848030029,13374090964748712269,39353]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w46,w8,w3,w179,w21,w234],[w46,w8,w178,w3,w21,w234],[w46,w6,w8,w3,w21,w234],[w46,w8,w3,w12,w21,w234],[w46,w13,w8,w3,w21,w234],[w46,w7,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 377 [16069377860496132070,16081806252437277844,64908267597205140,16163476103981037918,17365897799584514096,209019694309695505,12819196369984422118,17920285672305348093,5619854020674529869,11880229411538010170,1038532281530732021,11038425756553153328,550810248107635099,5618691669802656991,698217049540374698,2074556321555767753,18042791319718198710,16739314137126712909,4201292963139940380,12809696397506900703,15730508009601954253,13809408554847897119,12815869848696392957,5619842386605502621,3387750215309979866,16162097384208055740,14048614961179741680,877933852038247647,17923311528313024731,5616095252178860109,10044989453983674507,441139465556002415,229124745653022542,80800914959818640,843544267302307406,16108204122593822214,1431868312692588692,3386903701144701698,1292847567037734412,5616798849075576848,12895459530501316827,18108400351707051231,15813510324953335007,5616797309630565874,4466919931590795033,2246676149412552448,15730508009595597526,12881666146846313519,1594157853809855997,983156752883062303,16090321262105386766,17734926851112895940,7057147347946466381,25072]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w46,w109,w8,w3,w21,w234],[w46,w8,w3,w21,w45,w234],[w46,w53,w8,w3,w21,w234],[w46,w31,w8,w3,w21,w234],[w46,w8,w82,w3,w21,w234],[w46,w8,w3,w21,w93,w234],[w46,w61,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 426 [16126787999319739891,16082882689064816756,63926650552791299,3593891070118920419,80556686552122591,8421475451781657057,17295029068157476674,5066038446363269709,18126726014093444677,5616917057915333453,1985856786344657804,5619019947960416497,17582295172765769660,18180467392272940109,17585306473398664079,16120900059897585436,1985821434737299924,4991764232728559903,6435068029669962975,16088727996516963551,4675612659889140483,5570376409729073359,14924394027475029492,3874466899449667473,14931074194828746563,5616498015425327377,5616854132616794477,15381164219416048509,16227599614472158197,16357323439569695537,15339029647594677011,2175767489914462517,17544139520049733388,2161939611309542733,5616238453645655539,17563279830794761117,3593955300756147533,1216838190052270366,3323046154581762819,618364581212799459,6919785083895602990,1004607132071387216,1068724215574814974,16073907881142181678,76564367649292256,16216985040051180334,5791875827479212288,17501156712047463924,1085719973431642701,3459825401042358025,3459677116550995982,217017428518967567,5120196880]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_29 : List (List Nat) := [[w46,w34,w8,w3,w21,w234],[w46,w8,w227,w3,w21],[w0,w8,w183,w3,w21,w234],[w184,w0,w8,w3,w21,w234],[w748,w0,w8,w3,w21,w234],[w186,w0,w6,w8,w3,w21,w234],[w7,w186,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_29 : LevelN true s17_T 7 s17_d_7_29 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 379 [13802334656288148979,3594102234692843710,16491915967848907743,1505050221889916466,5616074831995744543,3471767205693218907,17950841108276572417,16069663402497747021,16116779951107018644,17790590267916287491,555314306036104781,15338986298487295472,5616004205541936624,5616235976430979470,17718643410494023006,17525399730880814669,505157758150053645,17741947686370030247,3655422178694467341,17373731634193232640,165382290697883405,1102112434000475911,13392211790250948152,16162062631511768658,15065863692446020529,2082034252223021113,16311564172085104113,3974187187620078080,13714220263253551910,3607703260244356688,85904985516356131,16131416609856499692,712939841256447716,6222717234568458827,5616833919935316054,10455444085267099902,5617098001064440032,2518883298626895903,216366323362779168,11586651268723054896,412226356906501040,12348752048]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_30 : List (List Nat) := [[w186,w0,w8,w3,w21,w45,w234],[w53,w186,w0,w8,w3,w21,w234],[w186,w0,w8,w227,w3,w21],[w0,w6,w8,w2,w3,w21,w234],[w226,w0,w6,w8,w3,w21,w234],[w7,w0,w6,w8,w21,w234],[w0,w552,w8,w3,w21,w234],[w0,w6,w8,w3,w21,w59,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_30 : LevelN true s17_T 7 s17_d_7_30 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 402 [16357922030613311299,7152614720723410752,4625212434048615781,5616345188592252127,7302198865531429199,3472067634177105971,3544629981847270251,85849928901854019,125623532824624304,3100754743296675312,13338413055901528097,656963824032226193,5616154713794760185,1013313081550430239,5425520687179763968,2792480826841809378,2172974584449345052,13846160795036843719,17644859833118051838,8440240356016910889,14696616685698751724,5408297337445974529,10019983351271596619,16077337149986746594,5616603314534624756,3323911246867325695,16090141334926525919,17961726710935238386,13106053747888085581,7157155919068548004,5417880879052313443,2252348684219855330,2500530486735217460,16073929687198458654,16079737577211302149,5617804988269852179,3369201328061734890,423090025702744576,16287129476528803362,423182719152840177,12851934286070096499,2261637]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_31 : List (List Nat) := [[w0,w8,w3,w21,w59,w234],[w720,w0,w8,w3,w21,w234],[w249,w0,w6,w8,w3,w21,w234],[w249,w0,w8,w3,w21,w234],[w0,w6,w8,w12,w21,w234],[w0,w6,w109,w8,w3,w21,w234],[w0,w6,w8,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_31 : LevelN true s17_T 7 s17_d_7_31 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 458 [1431933712748426347,11880294004534230519,13062203937274519311,5791048724153479717,15309711913706184516,6769514636958172935,6769518295084310656,2956014403145756064,12817944988300805599,3152623028386538933,12357048288479610335,2477633258794998699,3076568945455476256,135753862860681899,4647187105508179444,35516449823793227,98500574060077036,1019792771869892384,9173254271815284487,8349401115609855199,1233458751598501898,16078415691098677762,3698393398195921173,3967168855965660006,14928089933196177975,212845608436751607,4284013106798998304,1576011594702381342,6769193029681144114,17644834102197805361,16071941788120271661,6557721405055434611,6770952436521065352,2821648112192189009,6770981205975546375,12891397106739439457,17006925702260701317,17334739726577524208,8215252310339636052,5791048901591761011,8080777820056007424,1010416575737634830,18001697644223679307,9502391479478301021,16207360959410032112,17372669707626494624,5449740310737324673,16081533895175958752,6771145950655622677,9365269588863360770,2271421363822480203,373384]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_32 : List (List Nat) := [[w53,w0,w6,w8,w3,w21,w234],[w31,w0,w6,w8,w3,w21,w234],[w0,w6,w8,w82,w21,w234],[w34,w0,w6,w8,w21,w234],[w0,w6,w8,w227,w3,w21],[w0,w6,w8,w227,w21],[w0,w8,w3,w12,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_32 : LevelN true s17_T 7 s17_d_7_32 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 418 [8596002019759352907,5408388510374836080,4951066249822948130,16157593787816692587,5431444454423901360,5448530138568192843,12908969118231710464,16672179856462771,7088087195573411820,585195435337080304,15400205916795504418,2162695081876115637,1004609896709096202,1004830804618043510,17441348579840352118,5971579789252707357,17619172256983825953,1040861498741601357,11396365313708577250,16123271427111134687,6807157913461850917,2515192625749501407,16127657250947183847,9167971012905400820,16132243442215431676,6558847305499145603,6769761120755866504,10295474080465154704,269395600483606312,12745850536618330203,13187348717364193580,1431865605038966819,7732114607514861055,3110501539424374384,2309830963104720679,4252064284200608232,8584115046647493232,17626860195322744306,6769514069255970775,4465304595943776226,13033386870183288578,12333866383893810679,6769543962111106850,6768969472420470545,6769529668479868691,2728972870454992817,11580221249354587945,840637113648459962,447508972271447562,18023416762572267278,6769770088215573341,10879011781337997443,18154255320013743879,17706640840392287069,393134781277]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_33 : List (List Nat) := [[w0,w3,w12,w21,w45,w234],[w53,w0,w8,w3,w12,w21,w234],[w53,w0,w3,w12,w21,w234],[w0,w8,w3,w359,w21,w234],[w62,w0,w8,w3,w21,w234],[w0,w8,w3,w554,w21],[w197,w8,w3,w21,w234],[w14,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_33 : LevelN true s17_T 7 s17_d_7_33 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 335 [846410582543350752,2309279941463640845,17294700036120066016,17717213848230945629,3882031470430151517,4254647843578383791,314671685841322123,3313346659404503818,3315968756884913040,15253698766348877883,216227623730017208,9291208693229875423,235840000613020592,6768914938078563842,16199181725104058467,932490921928232443,14264482758331859902,3905156567497573087,2467395580737238325,6770913626959658483,4138589731719079777,3881883207845427215,12746037960779046461,5787231203987008314,641534389687218272,7730062282290018347,9502317191375101556,16068876956311690765,1006705084833073461,10989310377611356047,17306075711877173983,699429718354514493,196050284394405367,8623109144309282271,16113413460677814187,17745835105989842245,17356741705624220765,17863139854364212857,10690965104048374877,12996816334167360991,159909863]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_34 : List (List Nat) := [[w0,w8,w3,w21,w173,w234],[w0,w8,w3,w235,w21,w234],[w0,w8,w3,w375,w21],[w13,w7,w0,w8,w21,w234],[w13,w0,w8,w3,w21,w45,w234],[w13,w0,w3,w21,w45,w234],[w53,w13,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_34 : LevelN true s17_T 7 s17_d_7_34 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 399 [362062590132008043,137158057057977861,3467909281083678494,16647467022137618655,9995786654231488261,3314226581206118571,6004251710683537328,3595875898245735267,5635163342469561614,16077260361140356575,12946506085209898565,7290757940954865202,17880380148369502695,3107044811421071677,24171613661440904,16651318514769427127,16079361362050646705,4261445928577037589,17225690232174682343,12703434417038553736,15802552014338604528,9825452209045276080,7232204858999724891,3461050438321662720,36695046671500032,2882099112246777809,12684197996467715967,5408271326698323144,8550836972379632,8102668790784155122,16089969518379491568,9827127707332622421,6187664622950539355,16124397374928838154,5621026765882129749,16149908701299695090,6187750180941422833,16577510938376084996,8296276210146309889,1040366735686681783,13296227311962419787,6770792635081637893,884358093746778276,14994751520946642736,15000925893952888313,6187669567070003275,11316993722884075524,288223]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_35 : List (List Nat) := [[w53,w13,w0,w3,w21,w234],[w13,w0,w8,w82,w21,w234],[w13,w0,w8,w227,w21],[w7,w0,w725,w8,w3,w21,w234],[w7,w749,w0,w8,w3,w21,w234],[w750,w0,w8,w3,w21,w234],[w7,w0,w8,w3,w21,w73,w234],[w0,w8,w3,w21,w73,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_35 : LevelN true s17_T 7 s17_d_7_35 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 398 [12898876814023581440,146197522629942772,12701661610119651102,229124470908172756,3467202002088484830,7928980628221851104,536622922164389095,4031097559274385527,16152251185056578911,6768951714385223713,6579198307717738662,10439106992041057160,8160768121590285749,2298065007715683831,7340736546483468786,16119014120910354572,16072982990628452499,8457180616200851045,677192812305933791,2573052795371773824,4477618446279583291,13219107607874839210,9367898301535516451,13142158686090366504,16301665817354509859,4254496983705154483,12836051351597385760,7364321441080348195,12339355226199387955,3594448277554805427,2166762622825914686,7720332920565666275,4463597402030219266,2356424610649792425,2814229953399890866,10251050548735527,4624156630877860866,16151511513658967366,3989609013156200481,12836867779083923504,2810852007515128357,12817913171182646751,13453003202474914341,693]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_36 : List (List Nat) := [[w209,w0,w8,w3,w21,w234],[w7,w0,w8,w693,w3,w21,w234],[w0,w8,w693,w3,w21,w234],[w7,w0,w109,w8,w3,w21,w234],[w7,w0,w8,w3,w21,w45,w234],[w53,w7,w0,w8,w3,w21,w234],[w7,w31,w0,w8,w3,w21,w234],[w7,w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_36 : LevelN true s17_T 7 s17_d_7_36 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 457 [17081625768713409122,12370018370219794210,12280004869971126962,14186141549229776420,4251958937848898051,16078519301365048242,793215305457541125,16174499872859708912,16318547654993197937,84988603392731265,167586889393726267,9291894576959972128,16083234840721093235,3978664403197114485,2441842954087382578,12813792974443778067,217492197239358387,17296922852993392432,644198768617297757,9633202313668649019,825811340970210744,11781973038327286302,3640982124865478132,2157534809698758771,11581746089994161040,11677282666489618592,10384733898976948850,16166559990928878139,11706860952886490032,1010693382180734394,12761514552273881931,5405645309927308787,2812272720747735552,3503801309153670944,16073807971673825034,792870332887206657,153138262235313631,3317464125536765360,1042880373821935114,17809250713946784434,63691813535486989,2918960453460791099,16080733581212582375,2819790067664287060,2821227799537189607,510818344]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_37 : List (List Nat) := [[w0,w109,w8,w193,w3,w21,w234],[w109,w8,w193,w3,w21,w234],[w8,w193,w3,w21,w234],[w194,w0,w109,w8,w3,w21,w234],[w194,w109,w8,w3,w21,w234],[w194,w8,w3,w21,w234],[w53,w0,w109,w8,w3,w21,w234],[w53,w0,w109,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_37 : LevelN true s17_T 7 s17_d_7_37 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 332 [5427786935772696803,16365521620788502301,16357922037475515921,3511915707175211792,17523789691461165070,64017371759839325,2110799417830473955,1755826739970498379,3594222361552753379,6769443632763175198,17475619366964756609,17356610588862777437,17356644279129628245,1370766502461464053,13608346777744651027,4383750790068772356,13609701374903154143,3474161104293404164,63974388029001264,14841037206360284977,6769809508348846155,16362671464115135320,16225966456065613840,6333783125520358961,4212518220006814950,4112229942508881375,13843485917234303744,2165339381101048112,9646486315693830987,13165230303962150576,1427674012199161396,1024997583911772179,4039504888654266849,3594217224756388011,16357973115020632126,8105365531]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_38 : List (List Nat) := [[w108,w0,w8,w3,w21,w234],[w31,w0,w109,w8,w3,w234],[w0,w109,w8,w3,w21,w45,w234],[w0,w109,w8,w3,w45,w234],[w0,w109,w3,w21,w45,w234],[w0,w109,w8,w227,w3,w21],[w200,w0,w8,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_38 : LevelN true s17_T 7 s17_d_7_38 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 416 [176327453035352674,1923365946113073891,12975679238525072043,207747375337512483,2536128238105854002,1374492896850480658,11870331488920319715,14996409729769407674,3761034566314100195,7725790879519245791,5617857764181362356,15911741759626802021,18052079933415502897,16083675745197733981,16069688109619362181,3797400767227100293,16282867746325000497,16089212960695585586,3311476251055306373,13447942757316485029,17980022600747817200,6769075024998672909,1374505386942783257,4284576498969861963,6771601436809579278,17768353138996535113,11020476449425842072,16158416941606278623,16391481907709080369,6770567217682652737,6768963421205815193,9646485131062534329,12979278946840121,9826274464203927755,16085539751981955841,6773297153514012053,2247014815854878730,423093254150520875,16085450571518121729,12780635382302880165,2166249977060127456,4874788847596134656,1255189569036615787,5090820604090534564,17585164841181896459,17621253121931233885,16429445865101290077,10563929880976]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_39 : List (List Nat) := [[w0,w8,w3,w21,w45,w201,w234],[w206,w0,w8,w3,w21,w45,w234],[w207,w0,w8,w3,w21,w45,w234],[w53,w0,w8,w3,w21,w45,w234],[w53,w0,w8,w3,w45,w234],[w31,w0,w8,w3,w21,w45,w234],[w31,w0,w3,w21,w45,w234],[w0,w8,w82,w3,w21,w45,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_39 : LevelN true s17_T 7 s17_d_7_39 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 463 [11935565817374337962,16882523160573295173,11952457366434430451,16121301147307604649,6771736043438714021,11863833877919686634,13105420000102623823,18221810014033256880,16116776301135731549,6771727969859316260,11937396594476179259,6583695173528681754,6771806810457533354,2208080301654305643,12158215643134932447,5467615874736829919,11865465191239752106,5063229345233913523,16115104670118734609,12746325925116819125,17603645014136971072,18425879652442889053,14258132666059853853,292226981114364336,16476997515764063728,13028958836935664,3658575715065787211,5502822275273318158,17781864170792967668,15324076052173519965,1448124844621034569,9646511685305583631,9292117125475571961,12271074557788138365,13000566818756389707,6187747303180880710,11867765533134682788,13450780801287191115,14726201925426765299,12253718144033463611,3722964924258698719,4595324646327082484,12279929783847170096,11593142854261715764,963200781306846707,6769381938473145312,12357136514406342941,2167544529221976547,16213273131037426147,15411056117284729649,17540198239633088019,881874515329768797,3951310415714296637,16365531383989786079,6769159837184712176,2369739139862355853,6769199442217850335,2077812253468594621,188763]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_40 : List (List Nat) := [[w0,w8,w3,w21,w45,w93,w234],[w61,w0,w8,w3,w21,w45,w234],[w34,w0,w8,w3,w21,w45,w234],[w0,w8,w17,w3,w21,w45,w234],[w0,w8,w17,w3,w21,w234],[w0,w8,w17,w21,w45,w234],[w0,w8,w17,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_40 : LevelN true s17_T 7 s17_d_7_40 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 491 [288281228826894084,6769153635480978190,2522877627502035181,1009711245320674804,536065854476127748,1446189702834170487,85108737229915576,1011636476708128721,8102717283429908531,3747854716186263828,1010784506059358238,17596508367455214404,1023695763058933341,16072837128179879482,1384805429533341413,16084100152183809503,17514370518314332339,3471769207478210909,8102673807310740978,16074256577122918160,13000535455280602341,5617312406783159110,13105345576812535724,18367332568480308727,17342823263392293725,12634249543666352989,12253742381576525279,16135832719467754563,12492421144289022197,11682159286911622980,17716949131839528706,14258166542320402132,2717279117322771956,16071691160465908461,5936397842727695890,2498422414886432994,8452682228544257520,17480425578917774559,2825409593056850582,14997556709665627634,15050791764917771774,12862102357745798695,6769158914966204970,6769159478466109966,13018335587685556879,5617232549016529734,12224422666112550092,7730073299749221855,6187839639020199412,10799570737425636853,6771914509242686965,12597366261687384621,18007044171170183917,18363182237800673117,16094842471387606877,13789457824546216645,17090842632343904091,16100700700225566138,17505313621945560146,16103533041709723437,2716784242545522772,16068964416567059890,17138551676028712533,6566911319628695007,7922586413023911410,1603249868972560]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_41 : List (List Nat) := [[w0,w8,w3,w21,w45,w208,w234],[w209,w0,w8,w3,w21,w45,w234],[w35,w0,w8,w3,w21,w45,w234],[w35,w0,w8,w21,w45,w234],[w35,w0,w8,w21,w234],[w0,w8,w227,w3,w21,w45],[w0,w8,w3,w21,w266,w45],[w0,w8,w3,w21,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_41 : LevelN true s17_T 7 s17_d_7_41 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 494 [16186465101300802560,141264845870592160,16069020354943649543,495186081040345397,495186080881478274,15712501255055937555,1920503935176847070,16447266781172572541,189729570583235232,134932539222974368,25652303593450063,578395252825550324,216225593555094030,7922411193565709037,12276241594146909072,11808703608956247947,17716931539702397696,17442165408908996723,4251434272243621997,1120277962709206751,7713829292678903938,1087020078858110687,17144429029210054430,17324769487837143280,5617267733441063531,12368537858483372268,7730075498772542943,16193921662781349636,17781864213216108786,103004513815805021,2373977039249994255,16424680510757413112,960075416497988063,17966230671340614623,1081443937864973389,148486987780480498,3311168132394127240,17516433135375859601,16376079323185517,12339296953292153567,8817467585394791647,16112390589675888121,17804663786405937077,16114281858306376045,1009129431255350038,14365903806217541087,14258251688186568176,16123289018765749772,1107307981644434710,175069676353091039,7922437435884494635,13717384888080789554,10330683556617319903,8792960995254787952,12014695471562343903,5527006420122495818,18056134546742695135,2728913496885037917,7340732556397371298,10799501468252888994,12093244581089763148,16086116737293986429,17592995071801969877,16096548917862141789,17705609325368440614,11675265017957039965,1648247567236390747,6770115117801631216,16112385126776037260,3111413119660823713,5618763069384529337,17704417124899151661,17896730670598697821,9019334968182431613,6770513215674329981,7923438921136942046,47817970887570]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_42 : List (List Nat) := [[w723,w53,w0,w8,w3,w21,w234],[w53,w0,w216,w8,w3,w21,w234],[w350,w53,w0,w8,w3,w21,w234],[w53,w217,w0,w8,w3,w21,w234],[w720,w53,w0,w8,w3,w21,w234],[w53,w0,w8,w3,w218,w21,w234],[w736,w53,w0,w8,w3,w21,w234],[w53,w0,w8,w219,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_42 : LevelN true s17_T 7 s17_d_7_42 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 424 [3809846596426091339,1493575790731723961,7256629575718058449,13349992784207078582,2182903608898197945,6105234985226318772,17632276386339491397,16072768390634455661,12991555275640741451,4690133167464540982,17585224376451745247,5432665778398679661,17315015742666880180,5472557390684545645,12790488247428132340,5428327711417170388,4272573604066192884,4950786200667731019,13061629944975897524,5536071204916119140,11077088460797768843,3747112861638544203,16459332049742246724,4933233741261653680,5845096407907907295,4272524083096499968,5448530139625157707,12705619852560188596,16160141566030426660,16108033617950979248,3953884151961336614,9816443875885086469,12683262910256264927,12698796560780828164,36994130494049795,1888942918026145795,7922957802023685904,7923151997861363891,9291208349631766739,309416583160110337,12703514827437078302,17560625985547262084,13194986392938857069,16085718147592290852,13000562495526908357,16155490346497603254,12703312416058094768,13019971647458107140,4916543059324519476,4268009942319947579]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_43 : List (List Nat) := [[w0,w8,w219,w3,w21,w234],[w53,w31,w0,w8,w3,w21,w234],[w53,w31,w0,w8,w3,w234],[w53,w31,w0,w3,w21,w234],[w53,w0,w8,w82,w3,w21,w234],[w53,w0,w8,w3,w21,w93,w234],[w53,w61,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_43 : LevelN true s17_T 7 s17_d_7_43 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 414 [7078428458126270267,201586600232247890,18110346271732548575,4751903588880502093,2465261143794532850,16079924487073324528,12333866427916101121,7922924746846642866,13285041882321576484,1414658269180005213,16099017661961483038,12768002018702013766,16072289284252789574,1022845112199101524,1166435731187818298,16101615472274772755,16089966511424141382,1246154594343334710,7922029194625725341,3475266942852266660,6498118919829664048,337964710196349696,5107029329629498272,4343404291388469531,14258169783928919519,3594011248845513010,2175767489914462526,4415461895025016076,6769604062414890463,7774459748318843708,3766098933293805043,16082449785356141535,2728958610862551382,16357323695023398403,1321488800730321680,7922466055416651329,321734076573352980,18020656641081823,952193582511697924,63898132590560176,17366237976699461422,2470066577075384448,12700753543567716836,292176180864725269,14114004159879459598,52790252740102]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_44 : List (List Nat) := [[w53,w34,w0,w8,w3,w21,w234],[w53,w0,w8,w227,w3,w21],[w31,w0,w78,w8,w3,w21,w234],[w31,w78,w8,w3,w21,w234],[w78,w8,w3,w21,w234],[w31,w83,w0,w8,w3,w21,w234],[w31,w83,w8,w3,w21,w234],[w83,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_44 : LevelN true s17_T 7 s17_d_7_44 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 396 [12948710445935358779,12859755921209967416,12913323023459803443,5408317037340880374,6259743138560205571,16373735709371205303,17958967203842818817,10679969630330278509,9491500514139156704,9470489627543099103,5106835991226445943,17561748014370676210,16119911334825615162,3314181895149714518,17889387386989641834,12712903073582787645,7922870125365390835,16159581714210283286,16772353833197040,13001312459829003743,7412703357481943280,9614605624997179396,807664816334655971,12912155543655691318,801097450877139616,12912349126449957802,16083310186775908400,3548326393908444869,1433022094913876238,16229080656572964894,7630538343226351153,4428691001063633637,9155241092742825439,9155240799778168593,3544472604596659935,6227898513027828529,3544629981847400931,2166762613742674099,3594187177179458059,3698975777775169715,4481097228793923039,16365518897470836273,4199289092067827219,16581745720480903649,8493507844727170647,1266448751640567614,2157531427092234297,20000785]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_45 : List (List Nat) := [[w0,w320,w8,w3,w21,w234],[w31,w0,w8,w227,w3,w21],[w0,w8,w82,w3,w220,w21,w234],[w8,w82,w3,w220,w21,w234],[w8,w3,w220,w21,w234],[w221,w0,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_45 : LevelN true s17_T 7 s17_d_7_45 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 379 [16080373633668764258,3593927349477702674,2513977133008822546,12874413308003956519,3607703260227568162,2384769110893605411,7412866772683133710,1715879596447031318,1688852139557879851,17761915560177639431,16075086484912200221,7925041080044484966,18259527007086960838,17295913837649716845,13001313643963388509,3886905549358374416,17513388666635083581,16366116359709726573,7922525395464953363,6299955488074101559,3894542987272600893,16368059235023532302,6589671227930833184,17548115354443453873,13217488381832042349,4412902484918526515,3684843763063944927,16289769526757783263,2195187137108976386,152614281342608174,16460081412518831392,17452015072274617779,7054090093540276077,607406245899482341,508384699274944268,12816976387897520759,16082572205747990727,2175803777084174710,17547958406199849441,3616429363487262829,7524935675957817614,17]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_46 : List (List Nat) := [[w221,w8,w82,w3,w21,w234],[w221,w8,w3,w21,w234],[w0,w8,w82,w3,w24,w21,w234],[w0,w8,w3,w24,w21,w234],[w0,w82,w3,w24,w21,w234],[w0,w3,w24,w21,w234],[w111,w0,w8,w82,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_46 : LevelN true s17_T 7 s17_d_7_46 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 428 [17548396828956221196,16230465090763298669,4217303539247943217,2171645995291215583,3548328751543739168,15595386209465151758,10386364358865633,1563862248740740914,17374472705367094705,16106312564110169869,17513151770231961777,4145245915145275245,7922644545835961346,2314323418002879480,17901231426021614368,515396218076935199,3967980706677711655,11844197837568039795,3310341588968387039,5816018101365375590,5620022703608950963,3037078876709041053,2501289931215597792,16070371783934452451,6582888358923678038,17798831622162079522,1236640459678525021,1082392196741802351,10871455551153616696,3124279519971748628,7922719522621166355,3722345983412925335,17768634955026530786,3594222390388685165,1433061608013116195,1302352981775225059,16238592548843132639,7924812379370692145,4464150722066702265,15339248571067391861,2305963896891071290,16820366479923240432,6259971999719321361,6599727421935541041,16083212151426913043,8248068999958445958,16121512245566773043,17525597367362778146,4289361111811073901,679467367124886274,2166762622859223267,16073925628269749027,69798]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_47 : List (List Nat) := [[w111,w0,w8,w3,w21,w234],[w111,w0,w82,w3,w21,w234],[w111,w0,w3,w21,w234],[w61,w0,w8,w82,w21,w234],[w0,w8,w82,w21,w93,w234],[w0,w8,w82,w227,w3,w21],[w0,w8,w82,w227,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_47 : LevelN true s17_T 7 s17_d_7_47 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 393 [12024422666911741515,17812342387257697122,13093996079945182557,6193771881132305170,17519811563898974687,3602924107014558253,17322215868791804895,2162332213594799437,5439607239664939810,6565709176892646879,17590842913421656923,3545493046647933549,8821978441660919281,2985658502518187743,7922081462833324062,17534886042688942919,16230465090761246829,16366944038271787825,17429825670562648594,16125822343357377133,6771115719368125862,16082917381178241878,5616381121903065427,16078730509619147725,4751613883423260326,207731702818357746,7730063589619970279,1040860921018293812,8126638000588633571,16648521357246718238,16364794579442408977,8266039457873097585,3311872917267439406,2967721380360102294,3346863402103244511,17449599117928030226,16892424110103259501,1153241355773313569,16656329209222496945,2193849469538670354,11974498713391789951,7524950338914708977,13177316378108856031,5619898459986194724,16073450360254291750,7922015223826739606,16078407494936223562,18146655543764055478,1041082595020973421,7922157985419980273,155]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_48 : List (List Nat) := [[w0,w64,w8,w3,w21,w234],[w36,w0,w8,w3,w21,w234],[w0,w8,w3,w21,w402],[w0,w8,w174,w3,w21,w234],[w0,w175,w8,w3,w21,w234],[w61,w34,w0,w8,w21,w234],[w61,w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_48 : LevelN true s17_T 7 s17_d_7_48 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 416 [13167238837458302539,10316653770575924052,6043551319928468661,17099590974775901692,10267873858944830960,165363310261559088,8266879077701563571,17635768348297785406,13177385005555438445,4281495040028606064,2158265497263781285,13454692464727173728,7124478718325797555,7268545082304765565,831056096847023604,6259787966457709543,2159617302034135811,137214624580630913,1030753939756110815,3341090512143155888,7923849933218928351,9812071141612906283,5791717494241233707,3325259774884323330,154725637215494656,13092816268392867591,2314888372385131298,361983082744644128,13812321205828847109,16310668250730070052,3490413063250669617,2462162412001962843,10610449139638784,8480882494762131458,2306420317808418672,8349971058355209695,1433066847141262238,2309820918233424670,13270735972016726030,9093013330304609162,3311992339219164942,2918963686383583990,9405810870723929895,3043960]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_49 : List (List Nat) := [[w222,w8,w3,w21,w234],[w223,w8,w3,w21,w234],[w0,w8,w135,w3,w21,w234],[w0,w224,w8,w3,w21,w234],[w0,w8,w3,w333,w21],[w34,w0,w8,w227,w21],[w312,w0,w8,w227,w3,w21],[w0,w8,w227,w3,w331,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_49 : LevelN true s17_T 7 s17_d_7_49 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 369 [4494015315287829477,2157526663967364831,5649060263508830001,10621016194819240423,4299313747396032785,806680155008640571,3667301558354637791,2728933368566190559,11606817699412524668,4286761876538416631,12299800154138163215,13177361746907096875,2158549456985186140,4463945142392512396,16492012845512515334,16716532721141210931,4039530392600834872,8266879047629452467,1491593857440101182,16964496643938220497,4583188736760689383,2755625913317793399,6770938722383492063,16564013690596222930,16693568022039064056,8641121225838604594,17915287491829317855,13177294112992246813,16088614824332621967,16075006093382515955,13717385213166256582,3104043231434266335,1020993775606085675,13294871440923150047,11074367063369576674,3326914075589132767,11068676070862170242,16081340380169248299,7925023485627071893,8966089488630229910,1986573400180008994,3116071696298326315,13295384460707084558,17955439597419093890,16124414931698182493,9995883100459928166,209482726178859911,8949992]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_50 : List (List Nat) := [[w332,w0,w8,w227,w3,w21],[w636,w0,w8,w227,w3,w21],[w0,w373,w8,w227,w3,w21],[w0,w8,w227,w3,w348,w21],[w349,w0,w8,w227,w3,w21],[w374,w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_50 : LevelN true s17_T 7 s17_d_7_50 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 384 [17359279167520640555,12359996732101663853,13374284517732118760,4504366173943180185,9812105108018559387,17968784071079098411,10044962126662211295,5435265205259545358,14330188119355339240,17450933763125076667,16338433684487755021,10584217485030045952,12806439302534300203,6769708888980857314,7412895772101238538,17881579833442611900,3110741291133766765,5618683123503116777,17450933446450932065,16338715159464502797,9377306687441939200,4278822014424604152,16081838747414259423,16109876005350547670,9419422327883406785,16138154457793726766,3125302389215565588,16105631722967647967,1020960873019047989,17876721449162614239,16782221940728264045,9766821788769813171,209517910550935723,7925407253772759272,9287183117046638637,9995870800972589870,13970042961159184142,16109912615746747294,16104395051535036531,6732303892269414132,16731820360938158123,17562374846358090674,16080962903525496429,16747600520762066646,9417793241296724657,16072831485265194539,2441709562288584662,16334812658760520328,7340735597975006706,7412838597455634223,2441709846463475186,11926471298]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_51 : List (List Nat) := [[w0,w8,w740,w227,w3,w21],[w0,w8,w227,w3,w21,w315],[w424,w0,w8,w227,w3,w21],[w311,w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_51 : LevelN true s17_T 7 s17_d_7_51 := levelStep_fast (nl := 1483) (nx := s17_x_6) (decHints s17_P 264 [13319078326202184169,3140102653009144722,7922080994885183618,14802754438814444461,7885226677768740651,3326770346770047531,1347341734097653234,10453559598897965867,9419422332178372271,16112213565271568414,13295396526543603940,13938060435639361410,17503501008343623391,3110582934124952941,4506052498148947176,3132386218944936107,16636031128807061822,17450933015800767152,2173864884044555021,3101180332373715074,7921867435178205726,16335166262183649233,1045183031539147267,16636174874953834443,16636165171884034067,8579771443822268037,16109606625242954424,9417282441949918578,16721141880617566494,1153236537066881712,1733933322505759518,73258350303]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := (((((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5))) ++ ((s17_d_7_6 ++ (s17_d_7_7 ++ s17_d_7_8)) ++ ((s17_d_7_9 ++ s17_d_7_10) ++ (s17_d_7_11 ++ s17_d_7_12)))) ++ (((s17_d_7_13 ++ (s17_d_7_14 ++ s17_d_7_15)) ++ (s17_d_7_16 ++ (s17_d_7_17 ++ s17_d_7_18))) ++ ((s17_d_7_19 ++ (s17_d_7_20 ++ s17_d_7_21)) ++ ((s17_d_7_22 ++ s17_d_7_23) ++ (s17_d_7_24 ++ s17_d_7_25))))) ++ ((((s17_d_7_26 ++ (s17_d_7_27 ++ s17_d_7_28)) ++ (s17_d_7_29 ++ (s17_d_7_30 ++ s17_d_7_31))) ++ ((s17_d_7_32 ++ (s17_d_7_33 ++ s17_d_7_34)) ++ ((s17_d_7_35 ++ s17_d_7_36) ++ (s17_d_7_37 ++ s17_d_7_38)))) ++ (((s17_d_7_39 ++ (s17_d_7_40 ++ s17_d_7_41)) ++ (s17_d_7_42 ++ (s17_d_7_43 ++ s17_d_7_44))) ++ ((s17_d_7_45 ++ (s17_d_7_46 ++ s17_d_7_47)) ++ ((s17_d_7_48 ++ s17_d_7_49) ++ (s17_d_7_50 ++ s17_d_7_51))))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append s17_l_7_3 (LevelN_append s17_l_7_4 s17_l_7_5))) (LevelN_append (LevelN_append s17_l_7_6 (LevelN_append s17_l_7_7 s17_l_7_8)) (LevelN_append (LevelN_append s17_l_7_9 s17_l_7_10) (LevelN_append s17_l_7_11 s17_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_13 (LevelN_append s17_l_7_14 s17_l_7_15)) (LevelN_append s17_l_7_16 (LevelN_append s17_l_7_17 s17_l_7_18))) (LevelN_append (LevelN_append s17_l_7_19 (LevelN_append s17_l_7_20 s17_l_7_21)) (LevelN_append (LevelN_append s17_l_7_22 s17_l_7_23) (LevelN_append s17_l_7_24 s17_l_7_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_26 (LevelN_append s17_l_7_27 s17_l_7_28)) (LevelN_append s17_l_7_29 (LevelN_append s17_l_7_30 s17_l_7_31))) (LevelN_append (LevelN_append s17_l_7_32 (LevelN_append s17_l_7_33 s17_l_7_34)) (LevelN_append (LevelN_append s17_l_7_35 s17_l_7_36) (LevelN_append s17_l_7_37 s17_l_7_38)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_39 (LevelN_append s17_l_7_40 s17_l_7_41)) (LevelN_append s17_l_7_42 (LevelN_append s17_l_7_43 s17_l_7_44))) (LevelN_append (LevelN_append s17_l_7_45 (LevelN_append s17_l_7_46 s17_l_7_47)) (LevelN_append (LevelN_append s17_l_7_48 s17_l_7_49) (LevelN_append s17_l_7_50 s17_l_7_51))))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 359 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w32,w0,w8,w3,w21,w234],[w0,w8,w4,w3,w21,w234],[w117,w0,w8,w3,w21,w234],[w5,w0,w8,w3,w21,w234],[w15,w0,w8,w3,w21,w234],[w0,w8,w3,w11,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 359) (nx := s17_x_7) (decHints s17_P 378 [14479326174566568166,12747071443536441574,7583874250159074154,7306653843748906326,17451405611483919717,11212726393009487619,8039716953139385337,11212724416703740346,17718635335775417689,5716807728473527734,16644582698257417727,17415902517107752815,17358404467987673357,1004555136928900428,1870629187096327537,1976225988342182559,1004779565229334299,17358685947131127409,1725131562639484451,7356645344398717158,6232125800229499365,1005821581997654495,2158806848742137624,13350905836259671940,16428356662678493625,13371610466516435705,17358404469278480825,16530445825402267105,17574497161304562352,8787337976690894137,6885146621435048799,1953198903847249397,11501341529527714015,1004779593013923320,4495297073789996584,16577280057728200511,7687898112767427824,6225047079657273003,7306550489654912782,17906178106628449637,4550238873655041964,17472452721601639028,6286556353481102605,6615596430987460494,1004450005274754862,6334126318369605691,12744938864373553503,385826006167266547,61923208]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w10,w0,w8,w3,w21,w234],[w116,w0,w8,w3,w21,w234],[w170,w0,w8,w3,w21,w234],[w0,w8,w3,w21,w18,w234],[w8,w3,w21,w18,w234],[w46,w0,w8,w3,w21,w234],[w46,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 359) (nx := s17_x_7) (decHints s17_P 427 [6982169251380786150,12330412466342960910,7228131226851915435,7412068909984408933,828474246739354981,6451415156050598025,16529719708104412990,6534975774936910320,16536357899930039723,17471471649402512756,2718065173217517548,1005006194548876722,7948587697275516808,1039066934058843918,7687897513327529575,6221254863633643179,11742403089354628878,1266368013225778944,4327379870403461177,4746528299890585904,2188132654372556372,1098405037605215903,10511390489382424151,2157979701833856246,16081894200485433273,11886986350566637201,16092102400733651423,16093382734459655073,17415902040373130657,17415902510519357296,6536264703315760496,2157944654851127989,18276134275988447146,6128024701737363997,17488004149893247455,16094490630132022045,17920349950514689713,16649714492599409437,17502975076819002865,17574830319691217693,8135430698533571357,12325895770768011494,6227193326778411702,6869794277231514079,501396612001912427,17397375628186088806,13969984567807777821,13365590726048226804,16112786521066543545,11226380929567947457,2159082094332891035,2159030680126617308,6998425660498534157,2158017927660305999,15122908456976244541,2298235290147167734,15122978825879622129,17847735594575011322,1292848716863053585,3663]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w186,w0,w8,w3,w21,w234],[w0,w6,w8,w3,w21,w234],[w0,w8,w3,w12,w21,w234],[w13,w0,w8,w3,w21,w234],[w7,w0,w8,w3,w21,w234],[w0,w109,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 359) (nx := s17_x_7) (decHints s17_P 426 [16567931524644663525,2157476494568136176,16094375964646462734,16275760909161222896,4084551685402718209,3459660675676303583,17356610584836239583,10328691144960185090,8787824647457428068,1653858959174346610,6566911391569138143,2158040119161856231,16121464714486787998,12831896575313575393,18311063325463718698,2161076682514964711,16079453919598731055,17428690803713275121,1004997547570499062,3412358917237110548,7126724267120461297,17478304256155412311,9971214778202266653,17575295475499011576,11465593944067794445,9846572962941894319,1043975156918804703,2160145482683118047,9801938056355952623,9219395478946996447,1445083115912390517,2318774258365232103,4674586516616032743,17699080554385780211,12258225679478785309,3750918209955611103,8359489248948182920,8083387398396849648,1006698831360295647,3750922240551417652,3750927294088741599,7783028650856865634,3310730726326870247,3310972756396531664,1004902148058832641,3451461500331012838,2842411247383594738,16094452891020229983,11165086629321176273,16082686284273676519,2717380175513646098,17471454029051012530,3311893615230838285,3312981227307136385,17671301265099716273,9664153944019791619,13969966971014270720,16073824318049295860,17509734629004671776,157045940629151219,2368672886938545651,14626320357413595931,2512764697842999040,17378825894101134835,1004614019875745267,5921665203664061362,20972512010001]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_3 : List (List Nat) := [[w0,w8,w3,w21,w45,w234],[w53,w0,w8,w3,w21,w234],[w31,w0,w8,w3,w21,w234],[w0,w8,w82,w3,w21,w234],[w0,w8,w3,w21,w93,w234],[w61,w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_3 : LevelN true s17_T 8 s17_d_8_3 := levelStep_fast (nl := 359) (nx := s17_x_7) (decHints s17_P 464 [17906125147759639103,16080946481501392723,2159143828624113057,16093370136318369598,18279862936175339554,16091412020122849053,3310747018337318402,862034686688550706,3312240154235445983,16137010931138723282,3310764609751609394,8268418897711128371,8661230229546021599,3665786761507320543,9036753233857603547,9066641017401433902,16104166018816769451,5783430471465528882,17378825894103171807,3313434520786247903,4818636059496544052,18388182949847628534,18388182962220804992,6894156018050101042,18127515213419755512,17919679009924311581,3395150273599508466,3312119210961665711,1360053199990611840,3312273607376239359,16137233160294313876,3313596954405894722,9293195303777677268,7202091499590315823,5986741810871878367,4984911070833562335,15000913655563677887,1309970613803185008,12946467327355592927,5183818766402772762,4071780732268050303,2159407714065578319,17829996190864634765,2512786571774672669,17838560199621676017,8578777948190905389,1253458612066398211,6697203472032821471,16093422912827290207,5971608535086725202,3420277150077758971,10096492785409782564,2158168776543687135,18398013013946982302,16079590034342086189,17496535075212096354,2013998550680555293,7778379636525384415,12818104301997994207,7124544952598637370,1006381752319917862,17862135877839544291,9158631207688463117,2157402200692200181,8534511638122979131,4674605313863022197,811457114125901436,16115618837882613239,7124544819455102016,1006695800486477430,13237818716145547204,370709310960482170,1359854415649681190,16361004322267520768,3076709714619212007,14975579954828226783,16089987058910787369,2716274966275160769,12737356155779482231,2864041383392817701,2717908141369942751,1458]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_4 : List (List Nat) := [[w34,w0,w8,w3,w21,w234],[w0,w8,w227,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_4 : LevelN true s17_T 8 s17_d_8_4 := levelStep_fast (nl := 359) (nx := s17_x_7) (decHints s17_P 118 [8355997376526514023,3976098921623449831,8843576427800294119,14935957259230869419,15428760070489311218,16094490621273649639,16073879293631134657,3311023642965409344,17374395739991629587,4674586312490607629,12029450174382681598,16097885933541717711,12247946965981984626,2159091050671492983,17717688128371810219,16124907548810651437,17831987191541005682,16091974957745020973,16912796572195879730,589407995103227376,8674741530938933983,5990934078175]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := ((s17_d_8_0 ++ s17_d_8_1) ++ (s17_d_8_2 ++ (s17_d_8_3 ++ s17_d_8_4)))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append (LevelN_append s17_l_8_0 s17_l_8_1) (LevelN_append s17_l_8_2 (LevelN_append s17_l_8_3 s17_l_8_4)))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 27 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w0,w8,w3,w21,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 27) (nx := s17_x_8) (decHints s17_P 34 [17811617758048418959,4540739136636661697,10312868299032965882,13183108850188810494,14338404714591682383,426363601086250351]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 1677032605505484004
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,10,[3,1,2,0,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,10,[3,1,2,0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,5,7,10,12,13,15,17,18,21,38,42,49,54,57,60],[0,1,3,4,8,9,11,16,19,20,27,37,46,48,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,32,128,1024,4096,8192,32768,131072,262144,2097152,274877906944,4398046511104,562949953421312,18014398509481984,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [1,2,8,16,256,512,2048,65536,524288,1048576,134217728,137438953472,70368744177664,281474976710656,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w21,w234,w751]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [274400]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16769711468204067611
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 11]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128899__k13

theorem PEqualNP.Outside.V_meta_128899__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16769711468204067611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16769711468204067611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128899__k13.upper, PEqualNP.Outside.V_meta_128899__k13.lower⟩
