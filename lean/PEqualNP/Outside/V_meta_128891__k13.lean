import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128891__k13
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
def w6 : Nat := 12731870419501494448
def w7 : Nat := 16927600444109941482
def w8 : Nat := 4919131752989213764
def w9 : Nat := 13889313184910721216
def w10 : Nat := 3472328296227680304
def w11 : Nat := 18377781652132396810
def w12 : Nat := 17654379923751630080
def w13 : Nat := 18085043209519168250
def w14 : Nat := 18374966859414961920
def w15 : Nat := 12249977906276641280
def w16 : Nat := 47851476196393130
def w17 : Nat := 18442521884633399280
def w18 : Nat := 1080880403494997760
def w19 : Nat := 2459565876494606882
def w20 : Nat := 11719107999768421026
def w21 : Nat := 11574427654092267680
def w22 : Nat := 17364456273855836410
def w23 : Nat := 18422818335611355050
def w24 : Nat := 6124988953138320640
def w25 : Nat := 17149969068787297792
def w26 : Nat := 5787213827046133840
def w27 : Nat := 18446462603027742720
def w28 : Nat := 9838263505978427528
def w29 : Nat := 18374742559042843392
def w30 : Nat := 187647121205930
def w31 : Nat := 17578658688232845552
def w32 : Nat := 14700029562624999168
def w33 : Nat := 9838301035402668714
def w34 : Nat := 18229723555195321596
def w35 : Nat := 12297827174859843752
def w36 : Nat := 18374689782484697856
def w37 : Nat := 12153140206344118432
def w38 : Nat := 12297818344407081120
def w39 : Nat := 18446687779573189836
def w40 : Nat := 1080867209355461376
def w41 : Nat := 18442508690493862896
def w42 : Nat := 18446727516610621680
def w43 : Nat := 864707621330882304
def w44 : Nat := 3689292520605548544
def w45 : Nat := 14699976786066853632
def w46 : Nat := 18446500132451983906
def w47 : Nat := 37529424241186
def w48 : Nat := 225176545447116
def w49 : Nat := 14757432788391882478
def w50 : Nat := 12153149036796881064
def w51 : Nat := 14757170082422194176
def w52 : Nat := 18446740762289765628
def w53 : Nat := 278159262022908
def w54 : Nat := 2459715994191571626
def w55 : Nat := 18229710309516177648
def w56 : Nat := 12297679264776069666
def w57 : Nat := 17361654726817545468
def w58 : Nat := 3689345503322124336
def w59 : Nat := 12297641735351828480
def w60 : Nat := 868082074056920076
def w61 : Nat := 1085086035472220160
def w62 : Nat := 67555025218437360
def w63 : Nat := 6148909172203540560
def w64 : Nat := 6148820867675914240
def w65 : Nat := 18446650250148948650
def w66 : Nat := 6148909172119326800
def w67 : Nat := 18446516685255999488
def w68 : Nat := 1085101488764554766
def w69 : Nat := 2516987647930278638
def w70 : Nat := 18446744069414584320
def w71 : Nat := 18446728616122253312
def w72 : Nat := 18446741813684390912
def w73 : Nat := 1012762419733073422
def w74 : Nat := 15453528133134
def w75 : Nat := 18446724286493289984
def w76 : Nat := 17433981649917313024
def w77 : Nat := 18446462598732840960
def w78 : Nat := 18374929475163966464
def w79 : Nat := 18446728620164575472
def w80 : Nat := 14699973487531969536
def w81 : Nat := 18446650248717314730
def w82 : Nat := 18446739679890963456
def w83 : Nat := 18446738554592361210
def w84 : Nat := 18446518892869189632
def w85 : Nat := 3689348813882916864
def w86 : Nat := 18446727512315658240
def w87 : Nat := 18446740709877795840
def w88 : Nat := 6187190370340524252
def w89 : Nat := 9799986723067825152
def w90 : Nat := 11040929262250
def w91 : Nat := 6148913587143590980
def w92 : Nat := 18374963560024427520
def w93 : Nat := 18446465910152626176
def w94 : Nat := 18446740761430772940
def w95 : Nat := 18446727563868635340
def w96 : Nat := 18446740989050670080
def w97 : Nat := 3544668468240449536
def w98 : Nat := 18302063727208090828
def w99 : Nat := 12370169552430956544
def w100 : Nat := 18446687778714209484
def w101 : Nat := 18446727516357980400
def w102 : Nat := 6148914691152302160
def w103 : Nat := 18446744009268330240
def w104 : Nat := 71777201406345420
def w105 : Nat := 12297830483416317952
def w106 : Nat := 17361644792558186736
def w107 : Nat := 16496952672000
def w108 : Nat := 18374964659536055296
def w109 : Nat := 18446733031348633600
def w110 : Nat := 71777205701312716
def w111 : Nat := 18389322293680602880
def w112 : Nat := 14699975687410876160
def w113 : Nat := 18432386430971727052
def w114 : Nat := 3689348806148633344
def w115 : Nat := 2521773894474399744
def w116 : Nat := 15987177093391506652
def w117 : Nat := 62206914760278236
def w118 : Nat := 15924970178631228416
def w119 : Nat := 12297834898642698240
def w120 : Nat := 18384537158946979584
def w121 : Nat := 15924970179218439936
def w122 : Nat := 15924971278159633664
def w123 : Nat := 281470681743360
def w124 : Nat := 18446478056320077326
def w125 : Nat := 18446725308997431022
def w126 : Nat := 262705969688302
def w127 : Nat := 3746751821465461486
def w128 : Nat := 14699992179229646080
def w129 : Nat := 18446481363444957184
def w130 : Nat := 18446650245854003200
def w131 : Nat := 15924971277874416640
def w132 : Nat := 3674993371882992384
def w133 : Nat := 17216961131453612032
def w134 : Nat := 17723342345244569840
def w135 : Nat := 1075813776603614958
def w136 : Nat := 3741985438557942766
def w137 : Nat := 1008821709928664576
def w138 : Nat := 12297828652328593920
def w139 : Nat := 6148914326164296960
def w140 : Nat := 1152656445263515374
def w141 : Nat := 3674430413339505406
def w142 : Nat := 13249115114700
def w143 : Nat := 15397441044224
def w144 : Nat := 187649984473770
def w145 : Nat := 18446742978476179200
def w146 : Nat := 280379743338240
def w147 : Nat := 71776119077928960
def w148 : Nat := 18446744013563297536
def w149 : Nat := 18230849471460199424
def w150 : Nat := 18446706543426325708
def w151 : Nat := 18446743051490623232
def w152 : Nat := 261688045666048
def w153 : Nat := 17433981653959635184
def w154 : Nat := 17216961075317108224
def w155 : Nat := 17216945738306420974
def w156 : Nat := 12587190073825341102
def w157 : Nat := 1009384668472151554
def w158 : Nat := 18312478461087907362
def w159 : Nat := 18446689987186380494
def w160 : Nat := 227384158637774
def w161 : Nat := 14902075601174134784
def w162 : Nat := 14974414673675275982
def w163 : Nat := 18389318784695663616
def w164 : Nat := 18158790778715962368
def w165 : Nat := 275955859520250
def w166 : Nat := 18446740757994799104
def w167 : Nat := 14757395255531667456
def w168 : Nat := 3746767223218188528
def w169 : Nat := 57421771435671756
def w170 : Nat := 18374910784321932288
def w171 : Nat := 56294136348672
def w172 : Nat := 14699973488387620608
def w173 : Nat := 18446738553244920490
def w174 : Nat := 278159262010572
def w175 : Nat := 18446468117765816320
def w176 : Nat := 18446733035390955760
def w177 : Nat := 17361647000171376880
def w178 : Nat := 17723071912712929280
def w179 : Nat := 225179981368524
def w180 : Nat := 226503673577216
def w181 : Nat := 14757397466580831950
def w182 : Nat := 10999394533120
def w183 : Nat := 18374955864047022080
def w184 : Nat := 270432615792640
def w185 : Nat := 57430570951298252
def w186 : Nat := 14699975729504898570
def w187 : Nat := 940422246878153740
def w188 : Nat := 17723342341202247680
def w189 : Nat := 279266504527052
def w190 : Nat := 6172840429334713770
def w191 : Nat := 15991963344547138764
def w192 : Nat := 15996747380040719612
def w193 : Nat := 18446556057221201920
def w194 : Nat := 18446733013916119280
def w195 : Nat := 18446706470411881676
def w196 : Nat := 18446556422293422080
def w197 : Nat := 868084281670110734
def w198 : Nat := 18374779942438196480
def w199 : Nat := 14700010870927322624
def w200 : Nat := 864706564768927242
def w201 : Nat := 922128439283814126
def w202 : Nat := 17361652519204354810
def w203 : Nat := 243941257563340
def w204 : Nat := 14700010871782964992
def w205 : Nat := 93823560581120
def w206 : Nat := 18446732348180459520
def w207 : Nat := 269745421086720
def w208 : Nat := 17294092318550323200
def w209 : Nat := 12297818344238653600
def w210 : Nat := 18432351246599638220
def w211 : Nat := 18446649520004529920
def w212 : Nat := 14699975686605557504
def w213 : Nat := 18442510889265459440
def w214 : Nat := 1085097030588501760
def w215 : Nat := 18374966855136706560
def w216 : Nat := 14700011601071763114
def w217 : Nat := 15987178196928613580
def w218 : Nat := 18388759343730327344
def w219 : Nat := 3544668469048913968
def w220 : Nat := 18432388626559008768
def w221 : Nat := 15925252757146094592
def w222 : Nat := 14352921709772
def w223 : Nat := 12249977907702726400
def w224 : Nat := 17723341292977582080
def w225 : Nat := 18446742974197923840
def w226 : Nat := 18446731979081646080
def w227 : Nat := 17654379923667742720
def w228 : Nat := 2454780729159070464
def w229 : Nat := 12273903645795352320
def w230 : Nat := 6148914689804861440
def w231 : Nat := 6148913587429921876
def w232 : Nat := 17294086455919964160
def w233 : Nat := 4557427577379044412
def w234 : Nat := 15948895895271365712
def w235 : Nat := 15987177093408349404
def w236 : Nat := 18446550907555369040
def w237 : Nat := 15010726603536781392
def w238 : Nat := 18432388630850633676
def w239 : Nat := 17361652519372782330
def w240 : Nat := 18446726485550100480
def w241 : Nat := 18446732344153866240
def w242 : Nat := 15987177024670981324
def w243 : Nat := 12297835242240081920
def w244 : Nat := 17216958927276395724
def w245 : Nat := 1085099281100835852
def w246 : Nat := 18446744073456906480
def w247 : Nat := 3311419785216
def w248 : Nat := 18446741865237368012
def w249 : Nat := 3689346606269726720
def w250 : Nat := 18374955860020428800
def w251 : Nat := 18446744030743166720
def w252 : Nat := 71777171328204800
def w253 : Nat := 71777214277877760
def w254 : Nat := 2459566979728539648
def w255 : Nat := 12249983400982609920
def w256 : Nat := 47851497660088320
def w257 : Nat := 8574984534393648896
def w258 : Nat := 7378697629483820646
def w259 : Nat := 66992066674950382
def w260 : Nat := 434041037028460038
def w261 : Nat := 18446575191300466278
def w262 : Nat := 112588272723558
def w263 : Nat := 8608461803019003494
def w264 : Nat := 8608472841084956784
def w265 : Nat := 18384537154654240546
def w266 : Nat := 18446742978492890880
def w267 : Nat := 17216960113260031488
def w268 : Nat := 17365582190942810366
def w269 : Nat := 1083695196212432650
def w270 : Nat := 3684563667122271010
def w271 : Nat := 14766965554206919918
def w272 : Nat := 15982393049595305420
def w273 : Nat := 3689330050029789730
def w274 : Nat := 17149969798931738282
def w275 : Nat := 12297829379609722880
def w276 : Nat := 70932776479359228
def w277 : Nat := 211109453807616750
def w278 : Nat := 17150532027330784770
def w279 : Nat := 18374403900871474942
def w280 : Nat := 18441958926089912302
def w281 : Nat := 1224997790627664128
def w282 : Nat := 18378907569219370766
def w283 : Nat := 3940709804408846
def w284 : Nat := 17366145149486297344
def w285 : Nat := 15453292334606
def w286 : Nat := 280375465148160
def w287 : Nat := 1084821113299406606
def w288 : Nat := 17433700174704734704
def w289 : Nat := 16204198715729174752
def w290 : Nat := 18446742969902956286
def w291 : Nat := 280366875213566
def w292 : Nat := 17361623820232876256
def w293 : Nat := 17361656934430736126
def w294 : Nat := 18302908165848628736
def w295 : Nat := 71495735022846206
def w296 : Nat := 18446463702539436032
def w297 : Nat := 18374403896593350656
def w298 : Nat := 2449995581255328256
def w299 : Nat := 1296755218007916544
def w300 : Nat := 12316969972951591662
def w301 : Nat := 18446481294725419264
def w302 : Nat := 18374948167717285376
def w303 : Nat := 71777141280145646
def w304 : Nat := 18379752007033487104
def w305 : Nat := 17149969069072514816
def w306 : Nat := 3688504376926679856
def w307 : Nat := 17361658034195005440
def w308 : Nat := 12538212680541974016
def w309 : Nat := 48977393283367086
def w310 : Nat := 14844090874664635904
def w311 : Nat := 57984729979158734
def w312 : Nat := 18375529817958448898
def w313 : Nat := 18230849472282295552
def w314 : Nat := 3675556330426479362
def w315 : Nat := 14757958217511128270
def w316 : Nat := 18446727585330098432
def w317 : Nat := 18374701877112606208
def w318 : Nat := 71776179207471118
def w319 : Nat := 18442803363889348352
def w320 : Nat := 1008821713972035328
def w321 : Nat := 1012762359603531264
def w322 : Nat := 17433980618889359616
def w323 : Nat := 3689348595698578176
def w324 : Nat := 14771750701823216844
def w325 : Nat := 1291989857302614510
def w326 : Nat := 1085101428635012608
def w327 : Nat := 1085102528146640640
def w328 : Nat := 1011636502646099466
def w329 : Nat := 18446725304702468096
def w330 : Nat := 17361642584944996592
def w331 : Nat := 247256719618288
def w332 : Nat := 1229782937960972288
def w333 : Nat := 17216962235260207104
def w334 : Nat := 15457300967150
def w335 : Nat := 17433981649681510896
def w336 : Nat := 18302063723772116992
def w337 : Nat := 1081443362038484738
def w338 : Nat := 2459791053040053998
def w339 : Nat := 18446537661876225092
def w340 : Nat := 18446475848706886668
def w341 : Nat := 6148895926524396612
def w342 : Nat := 1085099281151364108
def w343 : Nat := 12297904441321516782
def w344 : Nat := 18446500128157073408
def w345 : Nat := 17361655830624137456
def w346 : Nat := 18446706539990351872
def w347 : Nat := 15987178193492639744
def w348 : Nat := 2521491316278174462
def w349 : Nat := 15987163847729205456
def w350 : Nat := 2459563668847730720
def w351 : Nat := 15987163847510249680
def w352 : Nat := 18446473641093696010
def w353 : Nat := 14902075604643794638
def w354 : Nat := 360293467831665920
def w355 : Nat := 18446733035643535360
def w356 : Nat := 14846905667382070794
def w357 : Nat := 723618074473451214
def w358 : Nat := 14902075601342564874
def w359 : Nat := 6196760605450260720
def w360 : Nat := 1085097073538173450
def w361 : Nat := 17361646996129054720
def w362 : Nat := 270432615854320
def w363 : Nat := 18446739679958006784
def w364 : Nat := 287948901242044416
def w365 : Nat := 18374963560880077824
def w366 : Nat := 18446740762289700864
def w367 : Nat := 18158790778766294784
def w368 : Nat := 18446465914447527936
def w369 : Nat := 278159261958144
def w370 : Nat := 14772032181098302720
def w371 : Nat := 3617008641903833650
def w372 : Nat := 18446686903399861248
def w373 : Nat := 14700029536855195386
def w374 : Nat := 14757450449297407742
def w375 : Nat := 18446687775278235648
def w376 : Nat := 16557098926080
def w377 : Nat := 275951648832250
def w378 : Nat := 17216961134316923562
def w379 : Nat := 18229723554993205488
def w380 : Nat := 18446687779573137408
def w381 : Nat := 3689347710935314994
def w382 : Nat := 18446738550381608960
def w383 : Nat := 9838267921204808844
def w384 : Nat := 12249983403834781440
def w385 : Nat := 14757398566951452672
def w386 : Nat := 14757398570387426508
def w387 : Nat := 5519032975360
def w388 : Nat := 14829735431788874956
def w389 : Nat := 18446468122060718080
def w390 : Nat := 12297818344407083690
def w391 : Nat := 17510262536618963712
def w392 : Nat := 202102117111825102
def w393 : Nat := 3689294728218739202
def w394 : Nat := 18446473636798791680
def w395 : Nat := 14757386425078906880
def w396 : Nat := 8833888734412
def w397 : Nat := 11038065953290
def w398 : Nat := 18446725162968542924
def w399 : Nat := 1085101480174620172
def w400 : Nat := 18446649520004508160
def w401 : Nat := 18446649515709562880
def w402 : Nat := 17361647043121049840
def w403 : Nat := 1234568085866942754
def w404 : Nat := 94188632823210
def w405 : Nat := 6172840427897487360
def w406 : Nat := 262413911912106
def w407 : Nat := 15996747380057693436
def w408 : Nat := 47944934684775850
def w409 : Nat := 6196760605365391600
def w410 : Nat := 18374873400926579200
def w411 : Nat := 18422818331321958400
def w412 : Nat := 14719114078010526788
def w413 : Nat := 18446556061516125440
def w414 : Nat := 18398876083111915600
def w415 : Nat := 17578659787744473584
def w416 : Nat := 17721934948886180080
def w417 : Nat := 18398892597507587840
def w418 : Nat := 18446556426588323840
def w419 : Nat := 17678305661760368640
def w420 : Nat := 287951830409740970
def w421 : Nat := 1085101471584685578
def w422 : Nat := 3689405108878272102
def w423 : Nat := 14757320200119158920
def w424 : Nat := 14757414020243783680
def w425 : Nat := 187647121162240
def w426 : Nat := 1085102571096313610
def w427 : Nat := 71870307710752170
def w428 : Nat := 93462766616320
def w429 : Nat := 1085101488714025996
def w430 : Nat := 18374948166861638656
def w431 : Nat := 262705969679564
def w432 : Nat := 18446556061516168960
def w433 : Nat := 14757432784955899904
def w434 : Nat := 13889348506721771744
def w435 : Nat := 18229725762808512254
def w436 : Nat := 57459300859912942
def w437 : Nat := 57421917464559854
def w438 : Nat := 17578659791988912368
def w439 : Nat := 13892726266572628206
def w440 : Nat := 18229723550950883328
def w441 : Nat := 868084281670110220
def w442 : Nat := 3689311284458684416
def w443 : Nat := 18446567417661361920
def w444 : Nat := 18374779938159984640
def w445 : Nat := 186921254977280
def w446 : Nat := 3689346607078191152
def w447 : Nat := 176613097533680
def w448 : Nat := 1085091554252554240
def w449 : Nat := 17361553176610795760
def w450 : Nat := 18158793707883658922
def w451 : Nat := 18374403899456662186
def w452 : Nat := 868260890725363374
def w453 : Nat := 13835305036302835872
def w454 : Nat := 1012762419699387404
def w455 : Nat := 17149969068216863744
def w456 : Nat := 66992066672722124
def w457 : Nat := 1085101488764554252
def w458 : Nat := 17216961134889585868
def w459 : Nat := 18085043209350738160
def w460 : Nat := 6148913590293232892
def w461 : Nat := 12297922099363773692
def w462 : Nat := 6148909175066849520
def w463 : Nat := 62206919054196940
def w464 : Nat := 18446706544285306060
def w465 : Nat := 18446481367739858944
def w466 : Nat := 15982393049310088396
def w467 : Nat := 18446556061516103680
def w468 : Nat := 3679778519501517568
def w469 : Nat := 68962421576827120
def w470 : Nat := 3689311285317664768
def w471 : Nat := 14757414023679757516
def w472 : Nat := 14844090874681413376
def w473 : Nat := 12297828653760249600
def w474 : Nat := 18230849472265518080
def w475 : Nat := 71214255751037180
def w476 : Nat := 279263068617980
def w477 : Nat := 18446516689550913584
def w478 : Nat := 54086523170864
def w479 : Nat := 18446731983376609280
def w480 : Nat := 18446733035643597040
def w481 : Nat := 3688785856198357808
def w482 : Nat := 18446473598144024320
def w483 : Nat := 720586935747219200
def w484 : Nat := 3689346607128719408
def w485 : Nat := 14757449345490812156
def w486 : Nat := 723401685515308800
def w487 : Nat := 17363048877496791280
def w488 : Nat := 17578659792039440624
def w489 : Nat := 6149100129312898300
def w490 : Nat := 18446732348448829440
def w491 : Nat := 15987177093122018508
def w492 : Nat := 8608478358972608560
def w493 : Nat := 15987178123914169548
def w494 : Nat := 17723342323769733360
def w495 : Nat := 215613122155512574
def w496 : Nat := 18303471124392115714
def w497 : Nat := 14844653833208122882
def w498 : Nat := 18446555322781750356
def w499 : Nat := 18446555318486827008
def w500 : Nat := 3746767274757796092
def w501 : Nat := 12297922102227042046
def w502 : Nat := 17508573660988502778
def w503 : Nat := 191968863329059498
def w504 : Nat := 12297922099363708928
def w505 : Nat := 12297922102227020458
def w506 : Nat := 12297643942965062314
def w507 : Nat := 12297830486279629482
def w508 : Nat := 12587187866212150444
def w509 : Nat := 18389322289388977968
def w510 : Nat := 18446478039140208138
def w511 : Nat := 17216958927849057516
def w512 : Nat := 17216960989433360076
def w513 : Nat := 11038234380810
def w514 : Nat := 18446740762239237372
def w515 : Nat := 1083694096700804618
def w516 : Nat := 6149063705126886620
def w517 : Nat := 12297818341543772160
def w518 : Nat := 6148909170771886080
def w519 : Nat := 12297817657033400320
def w520 : Nat := 18446738210989734570
def w521 : Nat := 11725439634090
def w522 : Nat := 6148908828516700160
def w523 : Nat := 12297834901506009770
def w524 : Nat := 6148920210269493850
def w525 : Nat := 18398892576038322000
def w526 : Nat := 15924970178648005632
def w527 : Nat := 62206914760343772
def w528 : Nat := 3689358749001268284
def w529 : Nat := 13527611216913742522
def w530 : Nat := 1012762411143138828
def w531 : Nat := 6148915419949301760
def w532 : Nat := 17723342388194242800
def w533 : Nat := 15987178124200496332
def w534 : Nat := 3689347710918472242
def w535 : Nat := 14757397466614517454
def w536 : Nat := 18398892576037994320
def w537 : Nat := 12249983403918667520
def w538 : Nat := 18374963560829746176
def w539 : Nat := 71777201409491196
def w540 : Nat := 9838265713625303690
def w541 : Nat := 3689345503271596080
def w542 : Nat := 18389322289388781360
def w543 : Nat := 14699976786117185280
def w544 : Nat := 47862471480445610
def w545 : Nat := 12249977949226969610
def w546 : Nat := 14771750688941460732
def w547 : Nat := 4919132856795808836
def w548 : Nat := 17940362863843014904
def w549 : Nat := 18446736347063384312
def w550 : Nat := 18446612720724707464
def w551 : Nat := 72340172821233664
def w552 : Nat := 1012762419497271296
def w553 : Nat := 1085102592318504960
def w554 : Nat := 144680345676153346
def w555 : Nat := 18446724286795214336
def w556 : Nat := 17197820544983690922
def w557 : Nat := 17298590124267859984
def w558 : Nat := 18764712116224
def w559 : Nat := 262705969627136
def w560 : Nat := 18374403900635672816
def w561 : Nat := 18446725308997369856
def w562 : Nat := 16204198715998662896
def w563 : Nat := 16208139425533583598
def w564 : Nat := 17216945682169913568
def w565 : Nat := 1229781834440708112
def w566 : Nat := 1229782865232859392
def w567 : Nat := 18446729724223812338
def w568 : Nat := 940422246676037632
def w569 : Nat := 18446464810640933378
def w570 : Nat := 18446499986423095808
def w571 : Nat := 18446705595097537792
def w572 : Nat := 1085088243085410818
def w573 : Nat := 243941257510912
def w574 : Nat := 18374929476019608832
def w575 : Nat := 15924971278730067712
def w576 : Nat := 18446500132451975168
def w577 : Nat := 18302063727814439152
def w578 : Nat := 18446706544285253632
def w579 : Nat := 15987177248027172096
def w580 : Nat := 18432388629994982604
def w581 : Nat := 37529424232448
def w582 : Nat := 17361658038237327600
def w583 : Nat := 17651002172490708212
def w584 : Nat := 18446731931837002996
def w585 : Nat := 13527600178847789232
def w586 : Nat := 17721934948970067440
def w587 : Nat := 216176080698999552
def w588 : Nat := 217020518463700992
def w589 : Nat := 18446467018254124036
def w590 : Nat := 18446517793357509170
def w591 : Nat := 14829735428352901120
def w592 : Nat := 18226345803934399728
def w593 : Nat := 18373277983784500986
def w594 : Nat := 18446738554676574970
def w595 : Nat := 18085043205308416000
def w596 : Nat := 361700864106168320
def w597 : Nat := 18085047624745549566
def w598 : Nat := 18374403900804102906
def w599 : Nat := 16492674420480
def w600 : Nat := 1080880403243335680
def w601 : Nat := 18014673391583296000
def w602 : Nat := 18374950366740541440
def w603 : Nat := 14757382013288497344
def w604 : Nat := 18446737480934750720
def w605 : Nat := 18446468100585882880
def w606 : Nat := 18374403900029324492
def w607 : Nat := 18446738554676510720
def w608 : Nat := 275951648768000
def w609 : Nat := 14178673876263027908
def w610 : Nat := 18446678949120427204
def w611 : Nat := 18446473598144023040
def w612 : Nat := 18446731983376610560
def w613 : Nat := 14902075604610108620
def w614 : Nat := 18446473641093693440
def w615 : Nat := 723401728212336640
def w616 : Nat := 17577817561837401072
def w617 : Nat := 17723288258805613764
def w618 : Nat := 723671108729634570
def w619 : Nat := 18442521884381737200
def w620 : Nat := 11038065950720
def w621 : Nat := 17207390840222969548
def w622 : Nat := 18082228416801733360
def w623 : Nat := 18446738511726902000
def w624 : Nat := 3689329904000901632
def w625 : Nat := 1085097030588500480
def w626 : Nat := 94553705021440
def w627 : Nat := 18446649520004464640
def w628 : Nat := 6196766165990113280
def w629 : Nat := 281105609588650
def w630 : Nat := 17365019232399323388
def w631 : Nat := 18446463479201071308
def w632 : Nat := 6196765072216249600
def w633 : Nat := 12297922840961417130
def w634 : Nat := 18398892593229332480
def w635 : Nat := 93458488382720
def w636 : Nat := 18446706471270866380
def w637 : Nat := 18446733014168761840
def w638 : Nat := 3689311212303225088
def w639 : Nat := 1085091533030360320
def w640 : Nat := 188012193382400
def w641 : Nat := 6124988951712235520
def w642 : Nat := 12321755117702348800
def w643 : Nat := 18446650250148904960
def w644 : Nat := 12259548201515919906
def w645 : Nat := 12321744061030441200
def w646 : Nat := 6124988955990490880
def w647 : Nat := 217019414707634690
def w648 : Nat := 18446654665375329966
def w649 : Nat := 17578572591318409890
def w650 : Nat := 18446725016939654826
def w651 : Nat := 3746751529407685290
def w652 : Nat := 1084258154755919628
def w653 : Nat := 18446650542206724846
def w654 : Nat := 18389228770771053090
def w655 : Nat := 18446669010566119424
def w656 : Nat := 75058848482372
def w657 : Nat := 18389322229259435810
def w658 : Nat := 17578660895846036210
def w659 : Nat := 3689330049170800640
def w660 : Nat := 2459565878785256106
def w661 : Nat := 18446725308997413546
def w662 : Nat := 3689330053465746090
def w663 : Nat := 71776849222369450
def w664 : Nat := 1085097073285529600
def w665 : Nat := 18446743708637331370
def w666 : Nat := 18446650610926223360
def w667 : Nat := 14771750628812115182
def w668 : Nat := 14699973779589745732
def w669 : Nat := 17365863648739717370
def w670 : Nat := 17365863670213570800
def w671 : Nat := 18446725308138441932
def w672 : Nat := 18446738554423931120
def w673 : Nat := 1080880446444670730
def w674 : Nat := 14757432788391873740
def w675 : Nat := 57608834441325294
def w676 : Nat := 18446518678120772352
def w677 : Nat := 14757432784955943594
def w678 : Nat := 18446725308997422284
def w679 : Nat := 16204198715190198464
def w680 : Nat := 18374403900837788924
def w681 : Nat := 18446738554676572400
def w682 : Nat := 1083695196211777280
def w683 : Nat := 3689330050029780992
def w684 : Nat := 1085097073538170880
def w685 : Nat := 6076574518398440532
def w686 : Nat := 6148914329027608320
def w687 : Nat := 11574427655439708400
def w688 : Nat := 18302063728016555260
def w689 : Nat := 23925738092625920
def w690 : Nat := 18443929280991789040
def w691 : Nat := 1082287799853387520
def w692 : Nat := 1085091554505195520
def w693 : Nat := 6869501625552080640
def w694 : Nat := 12297818345838735600
def w695 : Nat := 6148914324732641280
def w696 : Nat := 18446648042535757992
def w697 : Nat := 6293595035447328768
def w698 : Nat := 18350759642045021866
def w699 : Nat := 71777201409687804
def w700 : Nat := 144680348505778858
def w701 : Nat := 12370169555294268074
def w702 : Nat := 18375811297229995776
def w703 : Nat := 192062347587246
def w704 : Nat := 18446641419696186018
def w705 : Nat := 16186184042337591456
def w706 : Nat := 18446500716567536298
def w707 : Nat := 2497847057451721386
def w708 : Nat := 18446740710750158064
def w709 : Nat := 18446650104120060552
def w710 : Nat := 18446556353573901636
def w711 : Nat := 187939178982126
def w712 : Nat := 18446649666033396258
def w713 : Nat := 17940925822386501882
def w714 : Nat := 6148839559373590784
def w715 : Nat := 18085041001905977592
def w716 : Nat := 17723341241522189556
def w717 : Nat := 12659529142856822446
def w718 : Nat := 18422799643913678506
def w719 : Nat := 18446725307565779626
def w720 : Nat := 18446740762037121264
def w721 : Nat := 723406143607148046
def w722 : Nat := 12250052673067347456
def w723 : Nat := 47851768254169326
def w724 : Nat := 1012762419665701386
def w725 : Nat := 262705969670826
def w726 : Nat := 18446500132452018858
def w727 : Nat := 18446740762289762544
def w728 : Nat := 3689345506758095088
def w729 : Nat := 3689345502463131648
def w730 : Nat := 18446650207199275680
def w731 : Nat := 18446556405113509200
def w732 : Nat := 12297834880031174570
def w733 : Nat := 6148925727870812160
def w734 : Nat := 12297833797699415726
def w735 : Nat := 12297820552020271778
def w736 : Nat := 18446730823735443456
def w737 : Nat := 13245679143948
def w738 : Nat := 17361657973812822000
def w739 : Nat := 18422812838053214890
def w740 : Nat := 15987178124200500684
def w741 : Nat := 12297829744681943040
def w742 : Nat := 723407225938906890
def w743 : Nat := 18085032214402887930
def w744 : Nat := 18446463693949501440
def w745 : Nat := 17364456274023611130
def w746 : Nat := 6148914326164275200
def w747 : Nat := 188012193426090
def w748 : Nat := 18446649520004508330
def w749 : Nat := 18374950366488883200
def w750 : Nat := 18446744009284059120
def w751 : Nat := 16492926078720
def w752 : Nat := 71777149869097200
def w753 : Nat := 17361652519204352240
def w754 : Nat := 12297829747545254570
def w755 : Nat := 12297828652328594090
def w756 : Nat := 17361641545562910960
def w757 : Nat := 2459565875921944576
def w758 : Nat := 13474975696904305408
def w759 : Nat := 289360691352306692
def w760 : Nat := 720586935663331840
def w761 : Nat := 186916976765440
def w762 : Nat := 12249977903424471040
def w763 : Nat := 18446463333172183210
def w764 : Nat := 14757245141270676548
def w765 : Nat := 18374967589559402410
def w766 : Nat := 18422818335600213760
def w767 : Nat := 12288259087233755784
def w768 : Nat := 6144129543616877892
def w769 : Nat := 281251638476748
def w770 : Nat := 13522827173100698538
def w771 : Nat := 9847833801217706154
def w772 : Nat := 56075093029632
def w773 : Nat := 3674993371027341312
def w774 : Nat := 14771750698387243008
def w775 : Nat := 12297791853048793224
def w776 : Nat := 71776995251257548
def w777 : Nat := 3674993375305596672
def w778 : Nat := 12295014589755599520
def w779 : Nat := 6147507294877799760
def w780 : Nat := 281406257299440
def w781 : Nat := 18442521880339415040
def w782 : Nat := 12297642465496268970
def w783 : Nat := 14757451334060670924
def w784 : Nat := 280375465082880
def w785 : Nat := 18422818334185269930
def w786 : Nat := 47851479048563370
def w787 : Nat := 18446742978492825600
def w788 : Nat := 12321755120565660330
def w789 : Nat := 12249977906287782570
def w790 : Nat := 18446463698244403200
def w791 : Nat := 1095216660480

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

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w5,w6],[w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w2,w3],[w8,w5,w3],[w5,w9,w3],[w10,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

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

def s4_T : Nat := 7378697629483820646
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 2 2 4 5 15 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_1 : List (List Nat) := [[w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 2 := lowSearch s4_B s4_l_1 (by decide +kernel)

def s5_T : Nat := 572528838726256626
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(12297829382473034410,3,[3,1,2],true),(1085102592571150095,3,[3,0,1],false),(6148914691236517205,2,[2,3],false)]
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
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s5_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s5_d_3 : List (List Nat) := [[w5,w0,w3,w11],[w5,w0,w3,w12],[w4,w0,w3,w11],[w4,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [481]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w3,w13,w14],[w4,w5,w0,w3,w14],[w4,w0,w3,w14],[w15,w5,w0,w3,w14],[w16,w5,w0,w3,w14],[w5,w0,w3,w14,w17],[w18,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 23 [2382986279397827123,18036850]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 7 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 7) (nx := s5_x_4) (decHints s5_P 23 [185353979372257760,48221184064]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 2170205185142300190
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16]
def s6_QM : List Nat := [1,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,5]]
def s6_d_1 : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w2,w3],[w2,w3],[w19,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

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
def s7_d_1 : List (List Nat) := [[w20,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w21,w5,w0],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12801]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 574780672900204538
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(6148914691236517205,2,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s8_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s8_d_3 : List (List Nat) := [[w5,w0,w22,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [3]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w15,w5,w0,w3,w14],[w5,w0,w3,w14,w23],[w16,w5,w0,w3,w14],[w24,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 12 [2410552624416]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 18 [144264052683579872,1970782]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 1945021767747508990
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096]
def s9_QM : List Nat := [1,256,1024,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s9_d_3 : List (List Nat) := [[w2,w3,w13,w14],[w5,w25,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w5,w2,w3,w14],[w5,w0,w3,w13,w14],[w26,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 9 [14046864128]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 15 [6773943126941631232,481]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1152376138517843966
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s10_QM : List Nat := [1,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2784]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 139050760241283566
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,256]
def s11_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2272]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9006847069519790
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (17361641481138401520,5,[0,3,1,4],false) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,6,[0,1,4,2],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,3,1,4],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,4,6,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def s12_QM : List Nat := [1,16,64,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_7 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 18 [16306991358602652128,505689139]) s12_cfg (LevelN_nil true s12_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 9404222468949967490
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,128]
def s13_QM : List Nat := [1,4,8,16,32,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,2,1]]
def s13_d_1 : List (List Nat) := [[w4,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w28,w5,w3],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12167785958927542492
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,6,7,11,13,15],[0,1,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,32,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9226327569208082442
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,15],[0,2,4,5,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32768]
def s15_QM : List Nat := [1,4,16,32,64,128,256,512,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 8191 3 13 8192 67117057 549755813887 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 48414434739880108
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128]
def s16_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9851774511022115000
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,128,2048,32768]
def s17_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9836041496057389984
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,5,[3,0,1,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (12249977906276641280,4,[4,2,1],true) := mkSlice (w := 9) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1080880403494997760,4,[1,4,0],true) := mkSlice (w := 8) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (280375465148160,3,[1,2,0],true) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,6,[4,2,1,0],true),(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,5,[3,0,1,4],false),(723401728380766730,4,[3,1,4],false),(12249977906276641280,4,[4,2,1],true),(1080880403494997760,4,[1,4,0],true),(3689348814741910323,4,[0,3,2,4],false),(281470681808895,4,[0,2,3,1],false),(56294136361779,3,[0,3,2],false),(280375465148160,3,[1,2,0],true)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(1,0,2)]),(0,[(1,0,2),(1,0,1)]),(0,[(3,0,2)]),(0,[(1,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[5,7,8,9,13,15,23,27,31],[0,1,2,3,4,6,10,11,12,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32,128,256,512,8192,32768,8388608,134217728,2147483648]
def s18_QM : List Nat := [1,2,4,8,16,64,1024,2048,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 14 14 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,3,1,6,0,7,8,5,9,4,15,25,16,17,22,24],[14,19,20,21,23,26,27,29,18,30,31,10,28,12,35,41],[42,11,32,33,34,36,37,38,39,40,43,44,45,13]]
def s18_d_4 : List (List Nat) := [[w19,w5,w3,w29,w27],[w30,w5,w0,w31,w14],[w30,w5,w32,w0,w3],[w33,w3,w34,w14,w27],[w35,w0,w3,w14,w27],[w5,w0,w3,w36,w27],[w37,w0,w3,w14,w27],[w38,w0,w3,w14,w39],[w40,w5,w0,w3,w27],[w5,w0,w3,w41,w27],[w18,w33,w0,w3,w27],[w33,w0,w3,w14,w42],[w18,w5,w0,w31,w27],[w43,w5,w0,w3,w27],[w43,w5,w0,w31,w27],[w44,w38,w0,w3,w14],[w38,w0,w17,w27,w42],[w5,w45,w0,w3,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [134]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 18 = s18_d_4.length := rfl
def s18_d_5_0 : List (List Nat) := [[w5,w0,w3,w14,w27,w46],[w47,w5,w0,w3,w14,w27],[w19,w5,w3,w14,w27,w39],[w48,w19,w5,w3,w14,w27],[w5,w0,w49,w3,w14,w27],[w30,w5,w0,w3,w14,w39],[w30,w44,w5,w0,w3,w14],[w50,w0,w3,w34,w14,w27],[w50,w0,w3,w14,w27],[w5,w51,w3,w34,w14,w27],[w44,w5,w3,w34,w14,w27],[w5,w0,w3,w14,w27,w52],[w53,w5,w0,w3,w14,w27],[w54,w5,w0,w3,w14,w27],[w5,w0,w3,w55,w14,w27],[w18,w5,w51,w0,w3,w27],[w18,w5,w0,w3,w27,w39],[w5,w0,w3,w14,w39,w42],[w56,w5,w0,w3,w14,w27],[w5,w0,w3,w57,w14,w27],[w5,w0,w3,w29,w27],[w48,w18,w5,w0,w3,w27],[w33,w5,w0,w3,w14,w27],[w33,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 18) (nx := s18_x_4) (decHints s18_P 48 [193956168851412402,7798185235500499675,8338896357199919936,6128074754053516091,8]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w5,w0,w3,w31,w14,w27],[w5,w0,w31,w14,w27],[w5,w32,w0,w3,w27],[w18,w44,w5,w0,w3,w27],[w44,w5,w0,w3,w14,w42],[w38,w0,w3,w14,w27,w42],[w38,w0,w3,w14,w27],[w58,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 18) (nx := s18_x_4) (decHints s18_P 32 [13266287049565751992,7831771892606417787,70726161886079784]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (s18_d_5_0 ++ s18_d_5_1)
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append s18_l_5_0 s18_l_5_1)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 32 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w28,w5,w0,w3,w14,w27],[w19,w5,w0,w3,w14,w27],[w59,w5,w0,w3,w14,w27],[w30,w5,w0,w3,w14,w27],[w5,w0,w3,w34,w14,w27],[w60,w5,w0,w3,w14,w27],[w5,w51,w0,w3,w14,w27],[w5,w0,w3,w14,w27,w39],[w48,w5,w0,w3,w14,w27],[w44,w5,w0,w3,w14,w27],[w18,w5,w0,w3,w27],[w5,w0,w3,w14,w27,w42],[w61,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 32) (nx := s18_x_5) (decHints s18_P 372 [6008809369113726499,1240347047326982946,11940613028314091043,5841927077213823541,1308652552279250482,12908892261414228194,5936352633279284141,1157874933736845538,1009650883751033009,12733211369754610587,7166430985264963930,2523705066392654163,6018008682707759803,7041038831834379163,16936928049673938539,4666961518993803003,3675935666312716515,1023077305769799908,6614315667293455045,1028316073902785798,6018608692209118341,2193782456292001875,16213273126931165412,1360170912003595777,14967152688247995422,373238941590162229,6005041175512511605,364234534302467184,0]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 13 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 13) (nx := s18_x_6) (decHints s18_P 33 [12833884832241197659,13310302816640544802,16477264418840660403,1]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 12456020733192875228
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[3,1,0],true),(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,6,7,10,11,13,15],[0,1,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,64,128,1024,2048,8192,32768]
def s19_QM : List Nat := [1,2,32,256,512,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4]]
def s19_d_4 : List (List Nat) := [[w24,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [2]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (decHints s19_P 12 [4473728379777847776]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 9260105081817301122
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,128,32768]
def s20_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2016]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 628261734531467448
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,128,2048]
def s21_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[2,0,1,3]]
def s21_d_3 : List (List Nat) := [[w28,w0,w3,w14],[w62,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 4 [12816]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12451517064844979404
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12304021926451391168
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s23_B s2_B s2_L (by decide +kernel)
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
def s23_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12304051613265348032
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (18374966859414961920,6,[2,1,4,0],true) := mkSlice (w := 8) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3689348814741910323,5,[3,0,4,2],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1085102592571150095,4,[3,0,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (868082074056920076,4,[3,0,4],false) := mkSlice (w := 2) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (3674993371882992384,4,[2,0,4],true) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (281470681808895,4,[1,2,3,0],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (280375465148160,3,[0,2,1],true) := mkSlice (w := 8) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,6,[2,1,4,0],true),(3689348814741910323,5,[3,0,4,2],false),(6148914691236517205,5,[1,2,3,4],false),(1085102592571150095,4,[3,0,4],false),(217020518514230019,4,[3,0,4],false),(868082074056920076,4,[3,0,4],false),(3674993371882992384,4,[2,0,4],true),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[1,2,3,0],false),(18446462603027742720,4,[0,1,2,3],false),(280375465148160,3,[0,2,1],true),(17361376567555522560,3,[0,1,3],false),(17294086455919964160,3,[0,1,4],false),(93823560602965,3,[1,3,2],false)]
set_option maxRecDepth 16384 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(1,2,3)]),(0,[(3,0,3)]),(3,[(0,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,7,8,10,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,9,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,128,256,1024,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,32,512,2048,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 18 18 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,3,5,4,1,2,8,13,12,7,9,11,18,10,6,14],[19,20,21,15,16,17,22,23]]
def s24_d_4 : List (List Nat) := [[w63,w5,w9,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w5,w9,w13,w14,w27],[w64,w5,w9,w3,w14,w27],[w5,w9,w14,w27,w42],[w63,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 30 [3929256978513688371,1960024094017283960]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 4 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w5,w0,w3,w13,w14,w27],[w5,w0,w3,w14,w27,w65],[w64,w5,w0,w3,w14,w27],[w5,w9,w3,w14,w27],[w5,w0,w3,w14,w27,w42],[w61,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 4) (nx := s24_x_5) (decHints s24_P 176 [3610535057797751009,11980825223235962149,9951281825848976054,4950217634850295896,11702081365068551211,12761530846906747716,1022795617267329461,3883525671410643945,1689950532450597166,361736243550255894,7238049184314712123,5912667437082022436,3678045761523966565,12198498]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 6 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 6) (nx := s24_x_6) (decHints s24_P 24 [12779830238122807776,14639990856856140550,996]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 12153153658181692636
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,6,7,10,11,13,15,19,21,23,27,29,31],[0,1,5,8,9,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,64,128,1024,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s25_QM : List Nat := [1,2,32,256,512,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [110560]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 9836005083324646018
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,19,27),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,7,9,15,23,27,31],[0,2,3,4,5,6,8,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,128,512,32768,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,8,16,32,64,256,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [159712]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9259542131863748738
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,5,[3,4,1,2],true) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,5,[3,4,1,2],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,7,15,23,31],[0,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,128,32768,8388608,2147483648]
def s27_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [16352]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 9586367006904
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,128,2048]
def s28_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2528]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 9836574630347966594
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,128,2048,32768]
def s29_QM : List Nat := [1,4,8,16,32,64,256,512,1024,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 4 12 4096 68736258049 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2272]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 12154274953883855020
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s30_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 12144159292287137928
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[0,3,1,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,7,11,12,13,15,19,23,27,29,31],[0,1,2,4,5,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,128,2048,4096,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s31_QM : List Nat := [1,2,4,16,32,64,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 12144132869648326784
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[7,13,15,19,23,27,29,31],[0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide +kernel)
def s32_PM : List Nat := [128,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s32_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_4 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 12144146390205377740
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s33_B s30_B s30_L (by decide +kernel)
def s33_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,10,11,13,15,19,23,27,29,31],[0,1,4,5,8,9,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,1024,2048,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,16,32,256,512,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 16918030114510924480
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s34_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_4 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 16918030148870662856
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s35_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 12948046500200494
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,32]
def s36_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 4095 4 12 4096 68736258049 281474976710655 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def stop_T : Nat := 12297831954643979264
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,10,14),(3,2,10),(4,32,48),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,1,3,4,0],true) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[3,0,1,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,3,1,5,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,1,5,4,2],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[5,0,4,3,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,5,4],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681743360,6,[2,1,0,3],true) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592318504960,6,[1,3,4,0],true) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348813882916864,6,[2,3,4,0],true) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (71777214294589695,6,[5,0,4,1,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,1,5,4,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,0,2,4],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,5,2],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214277877760,5,[1,2,0,4],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374966855136706560,5,[2,4,1,0],true) := mkSlice (w := 40) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4222189076152335,5,[5,0,4,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,5,[5,3,0,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14355442858917939,5,[5,0,4,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (361700864190383365,5,[3,1,5,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (280375465082880,4,[2,1,0],true) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (56075093029632,4,[5,0,2],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (216176080698999552,4,[5,0,4],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (844437815230467,4,[5,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14355442855575552,4,[2,0,4],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3674993371027341312,4,[2,4,0],true) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (56294136348672,4,[0,2,3],true) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4222189075169280,4,[1,0,4],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1080880403243335680,4,[4,1,0],true) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18446462603027742720,5,[0,5,1,3,2],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17361641481138401520,5,[0,3,5,4,1],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757395258967641292,5,[0,3,4,5,2],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (12297829382473034410,5,[3,5,4,1,2],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (18374686483949813760,4,[0,1,5,2],false) := mkSlice (w := 24) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,5,4,1],false) := mkSlice (w := 5) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,5,4,2],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (93823560602965,4,[3,5,1,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (868082074056920076,4,[0,3,4,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,3,5,2],false) := mkSlice (w := 18) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,3,4,2],false) := mkSlice (w := 34) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (16557098929935,4,[3,1,5,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (868082073854803968,3,[0,3,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (868068828377776128,3,[0,3,5],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (5519032976645,3,[3,5,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (360293467831665920,3,[1,5,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1080863910820577280,3,[0,1,5],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (16557098926080,3,[0,1,3],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,8,[2,1,3,4,0],true),(281470681808895,8,[3,0,1,5,2],false),(1085102592571150095,8,[0,3,1,5,4],false),(18374966859414961920,7,[0,1,5,4,2],false),(3689348814741910323,7,[5,0,4,3,2],false),(1080880403494997760,6,[0,1,5,4],false),(281470681743360,6,[2,1,0,3],true),(1085102592318504960,6,[1,3,4,0],true),(3689348813882916864,6,[2,3,4,0],true),(71777214294589695,6,[5,0,4,1,2],false),(6148914691236517205,6,[3,1,5,4,2],false),(3674993371882992384,5,[5,0,2,4],false),(280375465148160,5,[0,1,5,2],false),(71777214277877760,5,[1,2,0,4],true),(18374966855136706560,5,[2,4,1,0],true),(4222189076152335,5,[5,0,4,1],false),(56294136361779,5,[5,3,0,2],false),(14355442858917939,5,[5,0,4,2],false),(361700864190383365,5,[3,1,5,4],false),(280375465082880,4,[2,1,0],true),(56075093029632,4,[5,0,2],false),(216176080698999552,4,[5,0,4],false),(844437815230467,4,[5,0,4],false),(14355442855575552,4,[2,0,4],true),(3674993371027341312,4,[2,4,0],true),(56294136348672,4,[0,2,3],true),(4222189075169280,4,[1,0,4],true),(1080880403243335680,4,[4,1,0],true),(18446462603027742720,5,[0,5,1,3,2],false),(17361641481138401520,5,[0,3,5,4,1],false),(14757395258967641292,5,[0,3,4,5,2],false),(12297829382473034410,5,[3,5,4,1,2],false),(18374686483949813760,4,[0,1,5,2],false),(11574427654092267680,4,[3,5,4,1],false),(6124988953138320640,4,[1,5,4,2],false),(93823560602965,4,[3,5,1,2],false),(868082074056920076,4,[0,3,4,5],false),(14757170082422194176,4,[0,3,5,2],false),(14757395255531667456,4,[0,3,4,2],false),(16557098929935,4,[3,1,5,0],false),(1085086035472220160,4,[0,1,3,5],false),(868082073854803968,3,[0,3,4],false),(868068828377776128,3,[0,3,5],false),(5519032976645,3,[3,5,1],false),(360293467831665920,3,[1,5,4],false),(1080863910820577280,3,[0,1,5],false),(16557098926080,3,[0,1,3],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(1,[(2,1,2),(3,5,0)]),(1,[(2,1,2)]),(8,[(1,0,2)]),(8,[(3,0,3)]),(8,[(3,0,3),(0,1,3)]),(8,[(3,1,3),(3,0,3)]),(1,[(1,1,2),(2,5,4)]),(20,[(2,1,2)]),(8,[(1,2,3),(2,4,0)]),(1,[(1,1,2)]),(2,[(2,0,2)]),(8,[(1,0,3),(1,0,2)]),(8,[(1,0,3)]),(1,[(1,1,4)]),(1,[(1,1,4),(3,1,2)]),(16,[(1,2,3)]),(2,[(1,0,4)]),(13,[(1,0,2),(2,4,1)]),(33,[(0,0,3)]),(2,[(1,0,2)]),(2,[(0,1,2),(1,0,2)]),(2,[(0,1,2)]),(8,[(1,0,3),(3,0,3)]),(33,[(2,0,3)]),(2,[(0,3,4),(3,0,2)]),(2,[(2,3,4),(3,0,2)]),(10,[(0,0,1)]),(23,[(3,0,1)]),(1,[(0,0,1)]),(17,[(2,1,2)]),(8,[(3,0,3),(1,1,3)]),(24,[(3,0,2)]),(4,[(2,1,4),(1,1,2)]),(8,[(3,0,3),(1,2,3)]),(1,[(1,1,2),(0,5,0)]),(8,[(3,0,3),(3,2,3)]),(0,[(3,0,4)]),(1,[(3,1,3),(1,5,4)]),(16,[(2,2,3)]),(8,[(0,0,3)]),(10,[(2,1,4),(0,0,1)]),(8,[(3,0,3),(1,0,2)]),(8,[(3,0,3),(3,0,2)]),(25,[(2,0,1)]),(8,[(0,0,1),(3,2,3)]),(1,[(0,1,4),(0,0,2)]),(1,[(3,1,4),(0,0,2)]),(16,[(0,2,3)]),(8,[(0,0,3),(3,2,3)]),(8,[(1,0,3),(2,4,2)]),(16,[(2,2,3),(0,2,3)]),(16,[(2,2,3),(3,2,3)]),(1,[(3,1,4),(0,0,2),(1,1,2)]),(2,[(3,0,4),(0,1,2)]),(4,[(1,2,4),(2,5,1)]),(5,[(3,0,3)]),(8,[(1,0,2),(2,4,3)]),(25,[(3,0,1)]),(2,[(0,0,4),(0,1,2)]),(8,[(1,0,2),(0,4,3)]),(2,[(1,2,4)]),(18,[(0,0,1)]),(1,[(1,1,2),(0,5,4)]),(22,[(0,0,1)]),(22,[(2,0,2),(0,0,1)]),(22,[(2,0,1)]),(22,[(0,0,2)]),(22,[(2,0,2)]),(1,[(2,0,4)]),(23,[(1,0,1)]),(1,[(1,2,4),(1,5,1)]),(8,[(1,0,2),(3,4,3)]),(25,[(3,0,1),(2,0,1)]),(29,[(3,1,3)]),(6,[(1,1,2),(0,4,3)]),(23,[(1,1,2)]),(19,[(1,1,2),(2,3,0)]),(19,[(1,1,2)]),(19,[(3,1,2)]),(6,[(3,1,2),(3,4,3)]),(23,[(2,1,2)]),(24,[(1,0,1),(3,3,2)]),(25,[(0,0,1)]),(24,[(3,1,2)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,5,4)]),(1,[(3,1,4)]),(2,[(3,0,4)]),(20,[(0,1,2)]),(1,[(0,1,4)]),(1,[(0,1,4),(1,1,2)]),(1,[(3,1,4),(1,1,2)]),(1,[(3,1,4),(1,5,2)]),(33,[(1,0,1)]),(23,[(1,0,2)]),(33,[(2,0,1)]),(1,[(2,0,1)]),(10,[(2,2,3)]),(25,[(3,0,2)]),(0,[(3,0,4),(1,1,3)]),(6,[(3,0,2)]),(1,[(1,2,4)]),(18,[(2,2,3)]),(16,[(1,2,3),(2,2,3)]),(6,[(1,0,2),(3,0,2)]),(1,[(2,1,4)]),(33,[(3,0,3)]),(7,[(0,0,3)]),(1,[(1,1,4),(1,2,4)]),(6,[(1,0,2)]),(2,[(0,1,2),(1,2,4)]),(7,[(1,2,3)]),(1,[(1,2,4),(0,5,0)]),(0,[(1,0,3),(1,5,4)]),(8,[(1,2,3),(1,4,0)]),(8,[(1,0,2),(1,4,3)]),(25,[(1,0,1),(0,1,2)]),(6,[(1,0,2),(1,0,1)]),(20,[(1,1,2)]),(2,[(1,2,4),(2,5,0)]),(25,[(1,0,1)]),(16,[(0,2,3),(1,2,3)]),(7,[(1,0,2)]),(1,[(3,2,3),(1,1,4)]),(1,[(2,0,4),(1,1,4)]),(6,[(3,0,3),(1,0,2)]),(26,[(1,0,2)]),(33,[(1,1,3)]),(33,[(1,1,3),(0,4,0)]),(7,[(3,2,3)]),(25,[(0,1,2)]),(21,[(0,0,2)]),(1,[(3,1,4),(2,1,4)]),(19,[(1,0,2)]),(25,[(0,0,1),(1,0,1)]),(1,[(2,1,4),(1,5,2)]),(1,[(2,1,4),(3,5,0)]),(1,[(2,0,4),(2,1,4)]),(19,[(3,0,2)]),(1,[(2,1,4),(3,5,3)]),(6,[(3,0,3)]),(27,[(1,0,1)]),(1,[(2,0,1),(2,1,4)]),(1,[(3,2,3),(2,1,4)]),(1,[(2,0,4),(0,0,1)]),(20,[(0,0,1)]),(1,[(3,2,3)]),(1,[(0,0,4)]),(0,[(1,0,3),(3,5,4)]),(25,[(0,0,1),(2,0,1)]),(27,[(3,0,2)]),(8,[(2,0,3)]),(1,[(3,1,3),(3,5,4)]),(6,[(3,0,3),(3,4,2)]),(1,[(3,2,4)]),(33,[(3,1,3)]),(7,[(2,0,2)]),(1,[(1,2,4),(2,5,1)]),(2,[(3,2,4)]),(26,[(2,0,1)]),(2,[(3,2,3),(1,5,0)]),(6,[(1,0,1)]),(2,[(3,0,4),(1,5,2)]),(21,[(0,1,2)]),(20,[(0,0,2)]),(25,[(3,1,2)]),(1,[(3,2,3),(0,1,4)]),(1,[(3,2,3),(3,1,4)]),(24,[(1,0,1)]),(23,[(0,1,2)]),(13,[(3,2,3)]),(23,[(3,1,2)]),(1,[(1,0,4)]),(1,[(2,0,4),(0,1,4)]),(1,[(2,0,4),(3,1,4)]),(0,[(1,0,3),(0,5,4)]),(5,[(3,0,3),(1,4,1)]),(1,[(3,1,4),(3,5,3)]),(1,[(3,2,4),(3,5,0)]),(19,[(1,0,1)]),(29,[(1,2,4),(1,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,15,26,27,31,32,40,42,43,45,49,51,53,55,57],[0,2,8,13,14,19,23,25,29,30,33,34,35,41,48,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,32768,67108864,134217728,2147483648,4294967296,1099511627776,4398046511104,8796093022208,35184372088832,562949953421312,2251799813685248,9007199254740992,36028797018963968,144115188075855872]
def stop_QM : List Nat := [1,4,256,8192,16384,524288,8388608,33554432,536870912,1073741824,8589934592,17179869184,34359738368,2199023255552,281474976710656,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 228 228 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[18,5,21,16,7,8,12,9,6,10,13,11,3,15,4,20],[25,33,17,26,29,37,22,2,1,30,28,23,19,0,14,32],[31,36,41,38,50,27,43,24,39,35,42,65,49,40,59,34],[46,58,54,90,44,74,141,45,84,147,113,62,85,101,53,103],[55,66,69,56,86,127,169,78,156,144,67,73,68,118,106,63],[48,60,114,102,115,108,122,185,76,149,81,83,107,94,104,52],[188,116,173,167,176,143,47,198,51,112,178,174,75,88,64,159],[152,153,148,186,82,162,110,70,193,175,265,267,228,256,155,194],[242,142,261,310,157,158,128,243,245,215,251,252,258,358,244,246],[264,409,459,223,170,234,237,238,239,140,250,255,259,260,262,269],[344,363,446,171,184,241,249,254,257,263,268,286,314,316,164,329],[346,367,407,421,427,437,451,643,182,190,231,80,233,235,240,247],[248,253,266,270,271,274,280,285,296,304,315,320,327,328,330,345],[353,359,381,382,388,444,449,454,462,57,109,642,131,205,201,229],[230,232,236,177,89,281,287,295,297,299,300,303,306,308,311,312],[317,334,338,339,160,360,364,370,380,383,389,394,401,402,408,414],[415,417,418,422,426,433,442,443,450,504,505]]
def stop_d_3 : List (List Nat) := [[w66,w0,w14,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [487647]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w68,w69,w15,w27,w70],[w5,w3,w27,w71,w72],[w73,w5,w27,w71,w72],[w74,w5,w0,w75,w70],[w66,w0,w76,w14,w77],[w5,w78,w27,w79,w70],[w5,w80,w13,w27,w67],[w0,w13,w81,w82,w70],[w5,w0,w83,w82,w70],[w38,w80,w13,w84,w42],[w63,w80,w13,w84,w42],[w85,w63,w80,w13,w86],[w63,w0,w13,w87,w70],[w88,w89,w13,w42,w70],[w90,w85,w80,w13,w86],[w91,w13,w92,w27,w70],[w5,w13,w14,w93,w94],[w90,w0,w13,w95,w70],[w91,w13,w92,w86,w70],[w5,w3,w27,w67,w96],[w97,w66,w0,w14,w77],[w66,w0,w98,w14,w77],[w5,w99,w14,w100,w101],[w102,w42,w94,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 19 [10164181434960502669,3672528126221349199,13672001562206068668,23387]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w102,w92,w86,w42,w94],[w104,w102,w86,w42,w94],[w5,w105,w3,w92,w86],[w5,w106,w86,w94,w103],[w107,w5,w106,w86,w94],[w5,w106,w92,w86],[w5,w0,w108,w101,w109],[w110,w5,w0,w101,w109],[w5,w0,w111,w101,w109],[w5,w112,w0,w101,w109],[w5,w14,w113,w101,w109],[w114,w5,w14,w101,w109],[w115,w5,w116,w14,w101],[w117,w5,w118,w101,w70],[w115,w5,w118,w116,w101],[w5,w119,w0,w120,w101],[w5,w119,w0,w121,w101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 14 [13497257289376841051,6582992708495996341]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 41 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w68,w5,w122,w14,w27,w70],[w73,w5,w122,w77,w70],[w123,w73,w5,w122,w70],[w68,w5,w122,w27,w70],[w5,w80,w13,w27,w124,w70],[w5,w0,w76,w13,w14,w77],[w68,w15,w5,w80,w27,w70],[w73,w69,w15,w2,w27,w70],[w73,w69,w15,w27,w70],[w69,w15,w3,w27,w125,w70],[w126,w69,w15,w3,w27,w70],[w127,w15,w2,w3,w27,w70],[w68,w15,w80,w2,w27,w70],[w126,w69,w24,w3,w27,w70],[w73,w5,w128,w27,w70],[w5,w0,w3,w14,w129,w130],[w73,w5,w131,w27,w70],[w132,w5,w133,w134,w14,w27],[w73,w69,w5,w25,w27,w70],[w68,w69,w5,w14,w27,w70],[w135,w69,w5,w27,w70],[w73,w136,w5,w27,w70],[w73,w127,w5,w14,w27,w70],[w73,w38,w80,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 53 [12374973119230381692,12361374290425973806,15202948113118971663,14680529519947087151,14607649398460889784,16195480483737090857,206343357865505]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w73,w63,w80,w14,w27,w70],[w137,w5,w80,w27,w124,w70],[w73,w5,w80,w14,w27,w71],[w73,w138,w80,w27,w70],[w73,w139,w80,w27,w70],[w127,w5,w25,w3,w27,w70],[w68,w5,w80,w25,w27,w70],[w140,w5,w80,w27,w70],[w68,w69,w5,w27,w70],[w73,w141,w5,w27,w70],[w73,w127,w5,w27,w70],[w5,w80,w3,w27,w71],[w73,w38,w80,w27,w70],[w73,w63,w80,w27,w70],[w73,w5,w80,w27,w71],[w126,w68,w5,w80,w70],[w68,w127,w5,w27,w70],[w126,w63,w80,w3,w70],[w132,w5,w14,w27,w79,w70],[w73,w5,w0,w27,w75,w70],[w74,w5,w0,w25,w77,w70],[w73,w5,w0,w77,w75,w70],[w5,w0,w3,w14,w77,w71],[w142,w5,w3,w14,w27,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 120 [12357070945789017213,14394848882952674594,12325943700016457412,2192315197592031852,1007695040921578380,13898043341929418060,17355379887160215775,985158486120404493,1004972180620815117,971666999824132902,12325695831741869052,14322795610205695885,17636330099542771908,15217465559442273805,11310789912178794720,2375789453]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w143,w5,w0,w3,w27,w71],[w0,w3,w76,w14,w77,w81],[w144,w0,w3,w76,w14,w77],[w5,w0,w76,w14,w77,w101],[w5,w0,w3,w76,w77,w145],[w146,w5,w0,w3,w76,w77],[w73,w38,w0,w14,w77,w70],[w73,w63,w0,w14,w77,w70],[w73,w5,w0,w86,w103,w70],[w107,w73,w5,w0,w86,w70],[w73,w5,w0,w14,w77,w71],[w142,w73,w5,w14,w27,w71],[w147,w73,w5,w0,w14,w71],[w73,w5,w0,w27,w71,w148],[w143,w73,w5,w0,w27,w71],[w73,w5,w149,w27,w70],[w74,w5,w0,w76,w14,w77],[w73,w5,w0,w76,w77,w145],[w146,w73,w5,w0,w76,w77],[w68,w5,w128,w27,w70],[w5,w14,w27,w150,w79,w70],[w5,w3,w78,w27,w129,w70],[w63,w0,w3,w14,w129,w70],[w5,w0,w3,w14,w129,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 49 [2591451685649944461,1007031021320576155,8970075498528840742,1048772101706460045,10204219476636761019,17406215250271575196,13453863641089268504,9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w5,w0,w27,w79,w151,w70],[w152,w5,w0,w27,w79,w70],[w123,w5,w0,w14,w129,w79],[w152,w123,w5,w0,w3,w129],[w5,w131,w153,w27,w70],[w5,w0,w154,w3,w86,w70],[w5,w0,w155,w3,w86,w70],[w5,w122,w134,w27,w39,w70],[w156,w122,w42,w70],[w157,w5,w0,w158,w27,w70],[w5,w80,w13,w27,w159,w70],[w160,w5,w80,w13,w27,w70],[w5,w0,w13,w14,w27,w67],[w123,w5,w0,w161,w13,w14],[w97,w5,w0,w13,w14,w77],[w5,w0,w13,w98,w14,w77],[w5,w80,w162,w13,w27,w70],[w5,w0,w13,w163,w27,w70],[w5,w13,w164,w27,w100,w70],[w5,w0,w13,w27,w82,w70],[w123,w5,w0,w13,w164,w77],[w0,w13,w164,w77,w81,w70],[w144,w0,w13,w164,w77,w70],[w5,w13,w164,w77,w100,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 28 [12361374288544730765,7834921624029347147,6892181154948889438,10990022906]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w5,w0,w164,w77,w83,w70],[w165,w5,w0,w164,w77,w70],[w5,w0,w13,w77,w82,w70],[w123,w5,w0,w13,w14,w166],[w123,w5,w0,w13,w14,w93],[w38,w80,w13,w39,w42,w70],[w63,w80,w13,w39,w42,w70],[w48,w38,w80,w13,w42,w70],[w48,w63,w80,w13,w42,w70],[w38,w80,w167,w13,w42,w70],[w85,w38,w80,w13,w42,w70],[w168,w63,w80,w0,w13,w70],[w63,w80,w167,w13,w42,w70],[w85,w63,w80,w13,w42,w70],[w63,w80,w0,w13,w86,w70],[w88,w0,w13,w27,w42,w70],[w88,w0,w13,w42,w70],[w169,w63,w0,w13,w86,w70],[w38,w0,w13,w170,w42,w70],[w63,w0,w13,w170,w42,w70],[w171,w5,w0,w13,w14,w86],[w38,w0,w13,w14,w84,w42],[w63,w0,w13,w14,w84,w42],[w38,w172,w0,w13,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 42 [2310200331636111279,8947631072170004495,7858090290096860429,3158698511515375090,13164780971559941695,217684825732821]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w63,w172,w0,w13,w42,w70],[w85,w63,w0,w13,w14,w86],[w85,w0,w13,w14,w86,w173],[w90,w85,w0,w13,w14,w86],[w85,w5,w13,w14,w86,w94],[w85,w5,w0,w13,w86,w103],[w107,w85,w5,w0,w13,w86],[w91,w13,w14,w27,w94,w70],[w5,w13,w92,w27,w94,w70],[w104,w5,w13,w27,w94,w70],[w174,w5,w13,w14,w94,w70],[w5,w13,w92,w42,w94,w70],[w104,w5,w13,w42,w94,w70],[w90,w80,w0,w13,w86,w70],[w90,w169,w0,w13,w86,w70],[w91,w13,w14,w86,w94,w70],[w5,w13,w92,w86,w94,w70],[w104,w5,w13,w86,w94,w70],[w123,w5,w0,w14,w175,w176],[w5,w0,w177,w14,w175,w70],[w4,w5,w80,w3,w27,w67],[w5,w0,w3,w178,w14,w67],[w5,w80,w3,w27,w67],[w5,w0,w3,w14,w77,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 58 [17787018868497502763,13041966623351336276,18180966806629354349,13177039808005880333,14150105508484961528,10181695341313624823,14474508543736831885,18198479074992126164,2335045405837]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w64,w5,w0,w3,w14,w67],[w179,w5,w3,w14,w27,w67],[w5,w0,w14,w27,w67,w79],[w180,w5,w0,w3,w27,w67],[w97,w0,w3,w14,w77,w81],[w144,w97,w0,w3,w14,w77],[w97,w5,w0,w14,w77,w101],[w97,w5,w0,w3,w77,w145],[w146,w97,w5,w0,w3,w77],[w18,w5,w80,w181,w27,w70],[w18,w5,w0,w14,w77,w109],[w18,w5,w80,w0,w27,w109],[w182,w18,w5,w0,w27,w109],[w5,w0,w183,w14,w27,w109],[w184,w5,w0,w14,w109,w176],[w185,w5,w3,w14,w27,w109],[w18,w5,w186,w0,w27,w70],[w187,w5,w0,w188,w14,w77],[w0,w3,w98,w14,w77,w81],[w144,w0,w3,w98,w14,w77],[w5,w0,w98,w14,w77,w101],[w189,w5,w0,w3,w14,w77],[w5,w0,w3,w98,w77,w145],[w146,w5,w0,w3,w98,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 27 [10662202364016799147,17066894099020837407,4574541186217003472,705317711810377465]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w18,w5,w188,w14,w77,w100],[w190,w5,w191,w3,w27,w70],[w5,w192,w14,w101,w70],[w123,w5,w0,w14,w193,w194],[w5,w14,w27,w195,w194,w70],[w18,w5,w0,w14,w196,w130],[w5,w0,w14,w196,w130,w176],[w197,w5,w80,w198,w27,w70],[w5,w199,w0,w27,w176,w70],[w200,w5,w199,w0,w27,w70],[w197,w5,w80,w199,w27,w70],[w201,w5,w80,w27,w70],[w18,w5,w80,w49,w42,w70],[w5,w0,w202,w164,w77,w70],[w5,w0,w78,w27,w176,w70],[w203,w5,w0,w14,w176,w70],[w5,w204,w0,w27,w176,w70],[w205,w5,w0,w14,w206,w70],[w123,w5,w0,w14,w196,w206],[w207,w5,w0,w14,w206,w70],[w5,w0,w208,w14,w196,w70],[w18,w5,w0,w14,w196,w86],[w5,w0,w14,w196,w86,w176],[w123,w209,w0,w14,w196,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 13 [15548614795577509167,3163345948]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w5,w14,w210,w27,w176,w70],[w5,w0,w14,w211,w176,w70],[w184,w5,w0,w14,w196,w176],[w5,w212,w0,w27,w176,w70],[w123,w5,w0,w14,w213,w196],[w214,w5,w0,w14,w196,w70],[w5,w0,w177,w215,w14,w196],[w5,w0,w177,w14,w196,w130],[w18,w5,w216,w0,w42,w70],[w5,w217,w134,w218,w27,w70],[w219,w5,w131,w134,w27,w70],[w5,w217,w134,w14,w220,w27],[w5,w131,w134,w27,w39,w70],[w5,w221,w3,w27,w70],[w90,w0,w217,w3,w14,w86],[w222,w5,w0,w3,w14,w86],[w5,w0,w217,w3,w86,w103],[w107,w5,w0,w217,w3,w86],[w223,w5,w0,w224,w27,w70],[w223,w5,w0,w134,w27,w225],[w5,w0,w134,w14,w27,w226],[w5,w0,w227,w14,w27,w109],[w184,w5,w0,w134,w14,w109],[w228,w229,w5,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 34 [14757184976564911828,14757289293534489708,11815675993171909467,7275765027265256619,62839754]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w230,w5,w3,w92,w86,w94],[w104,w230,w5,w3,w86,w94],[w5,w99,w3,w14,w77,w100],[w5,w99,w0,w14,w77,w101],[w231,w5,w80,w232,w27,w70],[w5,w105,w0,w3,w14,w77],[w233,w5,w45,w42,w70],[w5,w0,w234,w232,w27,w70],[w5,w0,w234,w232,w42,w70],[w5,w234,w3,w39,w42,w70],[w5,w234,w235,w3,w27,w70],[w5,w0,w234,w3,w236,w70],[w5,w0,w237,w234,w42,w70],[w5,w0,w14,w238,w101,w109],[w5,w119,w0,w14,w238,w101],[w88,w5,w235,w3,w27,w70],[w132,w5,w0,w14,w101,w109],[w132,w5,w119,w0,w14,w101],[w107,w171,w5,w0,w3,w86],[w85,w5,w0,w239,w14,w86],[w85,w5,w3,w86,w94,w103],[w107,w85,w5,w3,w86,w94],[w5,w0,w14,w240,w241],[w5,w242,w14,w240,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 54 [6880563326426774699,3458190513711821567,15136505835796103135,17035781452912861424,12737955848555109133,13095992671507284725,14560033081215933397,994664294019483591]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w5,w243,w0,w14,w240],[w18,w5,w235,w14,w77,w70],[w123,w18,w5,w235,w14,w70],[w18,w5,w119,w0,w14,w77],[w123,w18,w5,w14,w86,w94],[w18,w5,w244,w14,w86,w70],[w5,w92,w27,w101,w94,w70],[w5,w3,w14,w93,w86,w94],[w91,w5,w3,w92,w27,w70],[w5,w3,w14,w93,w94],[w185,w5,w3,w14,w42,w109],[w5,w92,w101,w42,w94,w70],[w104,w5,w101,w42,w94,w70],[w245,w5,w42,w94,w103,w70],[w107,w245,w5,w42,w94,w70],[w245,w5,w92,w86,w42,w70],[w102,w14,w86,w42,w94],[w5,w42,w94,w103,w246],[w5,w92,w86,w42,w94,w246],[w104,w5,w86,w42,w94,w246],[w245,w5,w92,w42,w70],[w102,w0,w86,w42,w103],[w107,w102,w0,w86,w42],[w5,w244,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 117 [15901381225917414524,12740928929846361308,14191863731956085493,13454439839542264671,18265680534707237621,12336973148061916124,14208579729367252907,7561649039955784955,1061966313703611995,15906112128852905821,17708107213334862685,13611561116143414376,16991887591806492604,1016840508600464624,14683511093743868763,16355893176151336187,136872489434556]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w5,w105,w3,w14,w86,w94],[w91,w5,w3,w92,w86,w70],[w5,w101,w94,w103,w70],[w107,w5,w101,w94,w70],[w5,w92,w86,w101,w94,w70],[w104,w5,w86,w101,w94,w70],[w5,w92,w101,w94,w70],[w104,w5,w101,w94,w70],[w245,w5,w86,w94,w103,w70],[w107,w245,w5,w86,w94,w70],[w245,w5,w92,w86,w70],[w247,w5,w3,w86,w94,w103],[w247,w107,w5,w3,w86,w94],[w247,w5,w3,w92,w86],[w5,w106,w14,w86,w94],[w5,w0,w14,w101,w109,w248],[w249,w5,w0,w14,w101,w109],[w5,w0,w250,w14,w101,w109],[w5,w0,w14,w101,w109,w251],[w182,w5,w0,w14,w101,w109],[w252,w5,w0,w14,w101,w109],[w5,w118,w116,w14,w101,w70],[w5,w118,w116,w101,w70],[w117,w5,w116,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 139 [6901476912832462683,14685057285193982964,6583098120968385789,13825423815294902109,5430034810533828021,14396837886938726268,13038175783806816215,14460913671634377565,8960856918141161431,1008576548577130287,17730097512243469630,3435075500546637375,4592964070830758583,17853878357564970958,13456034043811483398,17392657629574444474,12835106047632587798,2447353188479073990,14933749412113665647,15548554003355005143,4093102016]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w117,w5,w116,w101,w70],[w5,w116,w215,w14,w101,w70],[w253,w5,w116,w14,w101,w70],[w254,w5,w119,w0,w14,w101],[w255,w5,w119,w0,w14,w101],[w256,w5,w119,w0,w14,w101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 5 [18295250799284031]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 294 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w73,w257,w5,w2,w14,w27,w70],[w73,w257,w5,w14,w27,w70],[w73,w258,w5,w14,w27,w70],[w258,w5,w25,w3,w27,w70],[w259,w258,w5,w3,w27,w70],[w126,w258,w5,w3,w14,w27,w70],[w260,w258,w5,w14,w27,w70],[w258,w5,w3,w14,w27,w261,w70],[w262,w258,w5,w3,w14,w27,w70],[w73,w28,w5,w25,w27,w70],[w259,w73,w28,w5,w27,w70],[w126,w73,w28,w5,w14,w27,w70],[w73,w28,w5,w14,w27,w124,w70],[w126,w28,w5,w25,w3,w27,w70],[w263,w5,w3,w14,w27,w70],[w68,w28,w5,w14,w27,w70],[w28,w13,w14,w27,w52,w70],[w28,w13,w14,w39,w42,w70],[w264,w0,w13,w14,w27,w70],[w264,w0,w13,w14,w42,w70],[w73,w5,w0,w265,w27,w70],[w73,w5,w0,w122,w27,w70],[w73,w5,w122,w2,w14,w27,w70],[w73,w5,w122,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 229 [44081886514578107,13518852511569574779,917533088131300203,5425445735459851020,11293826101307703500,18139301591242944542,3452974656175026130,6659623369916302068,7763180134081448811,9060375946714635371,2866172699374587836,17357554827990721211,13505005726300558093,12838523554305392866,2449996525814678203,12838355223528496604,2480091568653120187,2368930797791748608,13454717371375717408,1061490214162296331,10154416405981412331,11379395167198935979,6776714396500540347,11365832822552767419,3404607]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w5,w122,w3,w14,w27,w125,w70],[w126,w5,w122,w3,w14,w27,w70],[w73,w5,w122,w2,w27,w70],[w73,w5,w122,w27,w70],[w5,w122,w3,w27,w125,w70],[w126,w5,w122,w3,w27,w70],[w5,w122,w2,w3,w77,w70],[w123,w5,w122,w2,w3,w70],[w73,w19,w5,w25,w14,w27,w70],[w73,w19,w5,w25,w27,w70],[w259,w73,w19,w5,w27,w70],[w73,w19,w5,w215,w14,w27,w70],[w73,w19,w5,w14,w77,w70],[w123,w73,w19,w5,w14,w70],[w68,w19,w5,w14,w27,w70],[w126,w18,w19,w5,w14,w27,w70],[w73,w5,w80,w13,w14,w27,w70],[w73,w5,w80,w13,w27,w70],[w126,w5,w80,w3,w13,w27,w70],[w73,w132,w5,w13,w14,w27,w70],[w5,w0,w13,w14,w27,w124,w70],[w5,w0,w76,w13,w14,w27,w70],[w73,w5,w0,w13,w14,w77,w70],[w123,w73,w5,w0,w13,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 266 [12734805385924398956,11365937143801907403,16973200219278384363,12745305695592442764,14324462568397723339,13523108593503094471,13019832433393843132,7796658166929471690,13749348836506856428,13743508047311584974,13020122846452436686,14218076018073652932,17072102715408564430,12369994059732610172,899730562794433404,14606773913802986764,13741023104123777536,13391372998809340862,1019442810803108302,16699449379396553820,17359348826905299904,16914336888792592179,17359891993970854082,17200881635956207411,13527417694608889072,5616255284141013760,8138234147138366364,9038990590448484834,17354841921356147627,237579427948990320,8141583092280986894,10141187276269522891,508813971314362127]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w123,w5,w0,w133,w3,w13,w14],[w5,w0,w133,w3,w188,w14,w27],[w5,w0,w2,w3,w188,w14,w77],[w126,w4,w5,w80,w3,w27,w70],[w4,w73,w132,w5,w14,w27,w70],[w123,w4,w5,w0,w133,w3,w14],[w15,w80,w2,w3,w27,w65,w70],[w73,w15,w5,w80,w2,w27,w70],[w73,w15,w5,w80,w27,w70],[w15,w5,w80,w3,w27,w125,w70],[w126,w15,w5,w80,w3,w27,w70],[w259,w73,w15,w5,w0,w27,w70],[w73,w15,w5,w0,w27,w266,w70],[w68,w15,w5,w0,w14,w27,w70],[w15,w5,w0,w267,w3,w27,w70],[w69,w15,w2,w3,w27,w70],[w73,w15,w80,w2,w27,w70],[w15,w80,w2,w3,w27,w125,w70],[w126,w15,w80,w2,w3,w27,w70],[w259,w73,w15,w0,w2,w27,w70],[w259,w73,w15,w0,w27,w70],[w15,w0,w2,w268,w27,w70],[w68,w15,w0,w2,w14,w27,w70],[w73,w5,w80,w23,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 192 [6641855451233090667,4235839703635164316,14395693235007796418,12818013245977369897,10140837230948330427,15201856405959946171,5419168323065563934,6640199016144157623,4268123432551172027,2953160368118767115,12736404457650630587,13514280102367644603,17091017088781422523,17550286668659291313,8897878257005448133,15554228884558719922,13164217564277747898,14728095375495471383,10339556436887747644,147407305240466627,12861473717359684530,1006504541237075754,212]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w269,w5,w80,w2,w27,w70],[w73,w270,w5,w14,w27,w70],[w269,w5,w0,w25,w27,w70],[w73,w5,w271,w14,w27,w70],[w5,w271,w25,w3,w27,w70],[w5,w0,w25,w22,w27,w70],[w16,w73,w5,w80,w2,w27,w70],[w16,w73,w5,w80,w27,w70],[w16,w73,w5,w0,w25,w27,w70],[w73,w5,w272,w14,w27,w70],[w30,w24,w80,w2,w3,w27,w70],[w73,w24,w5,w80,w27,w70],[w126,w24,w5,w80,w3,w27,w70],[w69,w24,w2,w3,w27,w70],[w73,w24,w80,w2,w27,w70],[w126,w24,w80,w2,w3,w27,w70],[w259,w73,w24,w0,w27,w70],[w73,w5,w80,w14,w27,w65,w70],[w73,w5,w80,w27,w65,w70],[w126,w5,w80,w3,w65,w70],[w5,w128,w2,w3,w27,w70],[w73,w273,w5,w14,w27,w70],[w73,w5,w0,w14,w27,w130,w70],[w5,w0,w25,w3,w27,w130,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 295 [15051223516266470434,156716402219463860,1979239181655613474,2369029172255017758,13454717371375717408,13236556152524906976,3110613000429194023,13527542023107103948,3150182707539683794,3398179761693975227,13742654762609745444,13474975695766270587,16337858352483317952,15833173813349104385,13478060047149353911,12964749942345137533,13498739110880338100,12736402324524305851,842422423654550459,15833452091764617442,5451311710025013200,10097839121494080379,14031857149427940795,12325626669133639919,12335149233793105166,18064096072870137330,3805473393731218184,6583132684186662323,4268018320692420219,13028550126089255867,12682390218972646331,10352522465069940411,2880092352]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w5,w0,w3,w14,w129,w65,w70],[w126,w5,w0,w3,w14,w130,w70],[w73,w5,w0,w14,w27,w196,w70],[w5,w0,w25,w3,w27,w196,w70],[w5,w0,w133,w3,w14,w27,w196],[w30,w73,w5,w80,w14,w27,w70],[w30,w73,w5,w80,w27,w70],[w5,w0,w25,w274,w3,w27,w70],[w73,w132,w275,w5,w14,w27,w70],[w73,w275,w5,w0,w25,w27,w70],[w259,w73,w275,w5,w0,w27,w70],[w68,w275,w5,w0,w14,w27,w70],[w275,w5,w0,w3,w14,w27,w129],[w5,w131,w2,w3,w27,w70],[w73,w5,w217,w14,w27,w70],[w259,w5,w217,w3,w27,w70],[w132,w5,w2,w134,w14,w27,w70],[w5,w0,w25,w134,w27,w70],[w259,w5,w0,w134,w27,w70],[w126,w5,w0,w134,w14,w27,w70],[w5,w0,w133,w134,w14,w27],[w73,w132,w230,w5,w14,w27,w70],[w132,w230,w5,w133,w3,w14,w27],[w73,w5,w0,w164,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 171 [6612677112202292059,13167039607886576052,12838556041687182242,10660721445562665659,18200166190551839403,13454855365647379452,6573937110396028594,4254789748396030827,6898366445780695931,13892403843377577651,18140146016161543616,14198948762364930869,14320532900972682432,11244587523477913797,10055262173896889586,14250566849703653036,12491977648292230122,6169011392866065500,1014043367959113039,10101206906659844778,171]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w276,w73,w5,w0,w27,w70],[w277,w5,w0,w3,w27,w70],[w5,w0,w278,w3,w27,w70],[w73,w69,w5,w2,w14,w27,w70],[w73,w69,w5,w14,w27,w70],[w69,w5,w25,w2,w3,w27,w70],[w69,w5,w25,w3,w27,w70],[w69,w5,w3,w14,w27,w125,w70],[w126,w69,w5,w3,w14,w27,w70],[w69,w5,w2,w232,w27,w70],[w73,w132,w5,w14,w27,w70],[w73,w5,w80,w279,w14,w27,w70],[w73,w5,w80,w25,w2,w27,w70],[w73,w5,w80,w25,w27,w70],[w73,w5,w80,w280,w27,w70],[w259,w73,w5,w80,w2,w27,w70],[w259,w73,w5,w80,w27,w70],[w73,w281,w5,w80,w27,w70],[w73,w5,w80,w14,w27,w125,w70],[w126,w73,w5,w80,w14,w27,w70],[w73,w5,w80,w17,w27,w70],[w73,w18,w5,w80,w27,w70],[w73,w5,w80,w14,w27,w42,w70],[w73,w5,w80,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 398 [14467447575867409890,12805913735952054968,868084387541646118,13889677542996867963,2427929261745758384,2949901447635186283,947672069308702477,12693906253242264699,12662887403252214542,12326625721407564247,11285067993263676843,12997313186758359867,2356424631620186295,13454424428661227714,13114113507047748951,14267060261378550797,14391167812510927471,7807262318453567680,2453349621494975740,1061630757579129376,5040297073075993501,5827582199368199090,15833161966327286711,13484356533629799351,13506051794549846242,13454717794004413226,7816887560616786375,12838014048590606971,4824072253533261355,4824533381514121698,13527418806508632866,13315931404114836395,13544003956282804427,2382400608574057394,13487069230946986930,13487069393015978786,12879099730021002162,3743833527263370017,3149391332463326015,4554247542722507451,13487070025420328755,842784124014046130,3148615170896571312,3698700126499515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w73,w61,w5,w80,w14,w70],[w137,w73,w5,w80,w27,w70],[w73,w5,w80,w282,w27,w70],[w283,w73,w5,w80,w27,w70],[w73,w5,w80,w284,w27,w70],[w73,w5,w80,w14,w27,w124,w70],[w285,w73,w5,w80,w14,w27,w70],[w73,w5,w80,w27,w266,w70],[w286,w73,w5,w80,w27,w70],[w5,w80,w25,w3,w27,w125,w70],[w126,w5,w80,w25,w3,w27,w70],[w136,w5,w2,w3,w27,w70],[w287,w5,w80,w2,w27,w70],[w5,w80,w2,w288,w27,w70],[w127,w5,w2,w3,w14,w27,w70],[w68,w5,w80,w2,w14,w27,w70],[w5,w80,w232,w27,w125,w70],[w68,w5,w80,w14,w27,w70],[w126,w5,w80,w232,w27,w70],[w135,w5,w80,w2,w27,w70],[w135,w5,w80,w27,w70],[w38,w80,w2,w3,w14,w27,w70],[w63,w80,w2,w3,w14,w27,w70],[w138,w80,w2,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 419 [18229651149531794637,12826825338037936827,2866483656348842795,14540922190288333746,15833173816302579241,13525078462887938999,989441662965868795,2517779077246743359,2937046429832323771,12838014048590265468,17477388039684500411,8915932058053829312,14397945070986441230,1061490183833186854,13315931405473790891,12879006757468301259,8042508792433537579,2520927347826286540,2451913631709512300,18066140131393597965,13545907854894482112,13478758819919936381,13527629874247613324,798815456251787227,12948887626589207579,8011536640881336496,12745974519167235259,12735278979367446990,16698437833551295678,16943363661836892961,13527419154300902587,8067619141084449804,6866002423362299597,13899433120500076209,1654165511568929988,5534163613847866443,14582581635377359948,5832694569035158724,5407428200736001100,5827460329127083083,13025734710685643979,18183554833032726247,18194115051050040428,9024786072284757100,891285282693709052,12948095010174892862,809306512836392887,17486107692494037515,14174150519912352518,12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w139,w80,w2,w3,w27,w70],[w69,w5,w289,w2,w27,w70],[w69,w5,w3,w279,w27,w70],[w73,w69,w5,w2,w27,w70],[w73,w69,w5,w3,w27,w70],[w73,w69,w5,w27,w70],[w69,w5,w3,w27,w125,w70],[w126,w69,w5,w3,w27,w70],[w5,w80,w289,w27,w125,w70],[w126,w5,w80,w289,w27,w70],[w141,w5,w2,w3,w27,w70],[w73,w5,w80,w279,w27,w70],[w141,w5,w3,w279,w27,w70],[w5,w80,w3,w27,w290,w70],[w291,w5,w80,w3,w27,w70],[w73,w5,w80,w27,w125,w70],[w126,w73,w5,w80,w27,w70],[w5,w80,w3,w27,w124,w70],[w285,w5,w80,w3,w27,w70],[w73,w5,w80,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 467 [4259027813816552763,17486107692494037531,14174150519912352548,11307250640348916188,12361410021054704748,14541761220303970973,16630307731789493958,14896159132073184944,14895883068987062472,16408517469070216888,14023459009456761632,11357352749097933270,13896620565093466732,16701257024115033798,14323357589243873744,14395416145455138505,14544895932536113350,10127642358300981721,2201306999917616540,13971182729646771868,16999741441224947398,13066547716630244204,12336297532207383011,15252385010405525187,1147026391060119216,17451088786930711217,16117235088910756642,18206684378679656272,2572376976519770671,13208895043438152734,14607643948451019454,8430376829894544934,16973200086134418347,13170997858186144652,10154398812461626622,14181465859050810252,5516042356630927046,13028848576172845964,13839363768820485822,16628626899048595700,17002229851475140274,14895878662619050863,15176193943802658488,10136454781594058535,18064178562999074731,7796694586637238163,14179236826154224765,5506913131513171636,1025497231543532620,15196499486676422476,9078145573169522424,15047880698973196108,18167770951084736448,967337050018458476,13453764650102270891,2382169675988119770,13243592332790526635,736799433722]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w73,w5,w80,w42,w70],[w73,w61,w5,w80,w70],[w73,w5,w80,w27,w124,w70],[w285,w73,w5,w80,w27,w70],[w127,w5,w2,w3,w27,w70],[w126,w5,w80,w3,w125,w70],[w68,w5,w80,w2,w27,w70],[w127,w5,w3,w27,w125,w70],[w5,w80,w292,w27,w125,w70],[w68,w5,w80,w3,w27,w70],[w68,w5,w80,w27,w125,w70],[w68,w5,w80,w27,w70],[w5,w80,w3,w293,w27,w70],[w126,w5,w80,w3,w42,w70],[w38,w80,w2,w3,w27,w70],[w63,w80,w2,w3,w27,w70],[w73,w132,w5,w25,w27,w70],[w259,w73,w132,w5,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 498 [15474617024884009997,8965677764362173472,12369995151539491436,948766442507734541,8983313398947063746,7786156465386687915,8944384988173593613,18193976231012891756,8970059389006234364,13894203881642635260,1039224247666397671,3345237105394412669,1091773802461728636,14467470526454876849,12333610927084522166,7812666393532653325,10344112672694119339,13819250135551428295,12743692570823411402,12912861621261373690,13902248891799487283,3946760432809883382,2176845776192718259,14246486853555064555,7793143523767660774,13046801182382521708,14897539298255120126,10154364728146330868,16964193291832779691,18352398166519398255,14199827001028438818,17781124717085249204,8956652834433788752,15352608866060561516,16124791848328816327,14179232578527610560,8064628583260741302,16973025259915490511,7817523814124612492,13894947083011933455,1103654410569304006,10110853656653322197,14400212275171757964,14466904573338515656,18158777649003122932,13894959194366283772,17356819933097807812,14177577663121849344,14970200137713110708,16551822949410198724,12897197909888709553,16911262637253546202,13453130924444483520,953543912927059914,2466630149215042317,1007322740594904491,13027435153655245622,18431749707480364234,1004913713509774861,8911370892465060725,13898929914829021819,700648]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w73,w132,w5,w14,w42,w70],[w73,w61,w132,w5,w14,w70],[w73,w132,w5,w14,w77,w70],[w123,w73,w132,w5,w14,w70],[w68,w132,w5,w14,w27,w70],[w132,w5,w3,w14,w27,w129,w70],[w123,w132,w5,w133,w3,w14],[w132,w5,w153,w14,w27,w70],[w132,w5,w2,w14,w101,w70],[w73,w5,w0,w25,w27,w70],[w259,w73,w5,w0,w27,w70],[w5,w0,w289,w14,w27,w129,w70],[w123,w5,w0,w289,w133,w14],[w73,w5,w0,w294,w27,w70],[w295,w73,w5,w0,w27,w70],[w5,w0,w3,w14,w27,w296,w70],[w123,w5,w0,w3,w297,w14],[w259,w73,w5,w0,w25,w27,w70],[w147,w73,w5,w0,w25,w27,w70],[w73,w59,w5,w0,w25,w27,w70],[w73,w298,w5,w25,w27,w70],[w73,w299,w5,w0,w25,w27,w70],[w73,w5,w0,w25,w77,w27,w70],[w73,w5,w0,w25,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 286 [15141139340089143825,13989524916488813232,2364988084854443983,13900579915038910402,13247295181797574859,13902870124744458986,13551027042276646059,17344968314279906539,912960081288240008,17199775600559187212,13748003976380008896,13020719494378471652,5433528859783840756,13218833999629383622,13454727854763486907,6642442087260104631,14657861436603862156,2209978149707137713,1008631354806271100,913011988614851574,11293671874333162252,12817979417707465650,12709404076329950254,12370256969808591293,8970233312431545243,12391106815249583244,8626134348777340221,7848382312595844027,16985280621297003371,12361427407342996976,11271221779704277868,12089854632320285675,14785173042436634570,13632130594163062984,48320980822391482]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w123,w73,w5,w0,w25,w70],[w259,w135,w5,w0,w27,w70],[w259,w73,w300,w0,w27,w70],[w259,w73,w5,w271,w27,w70],[w259,w73,w5,w0,w77,w70],[w123,w259,w73,w5,w0,w70],[w73,w5,w0,w14,w301,w70],[w73,w5,w0,w302,w27,w70],[w303,w73,w5,w0,w27,w70],[w73,w5,w0,w14,w27,w129,w70],[w123,w73,w5,w0,w133,w14],[w73,w5,w0,w304,w27,w70],[w73,w5,w0,w305,w27,w70],[w5,w0,w3,w14,w27,w71,w70],[w5,w0,w3,w14,w27,w71],[w5,w0,w3,w76,w14,w77],[w73,w306,w5,w14,w27,w70],[w73,w38,w0,w14,w27,w70],[w73,w63,w0,w14,w27,w70],[w73,w5,w0,w14,w27,w86,w70],[w73,w5,w0,w14,w86,w70],[w73,w5,w0,w307,w14,w70],[w73,w5,w308,w0,w27,w70],[w309,w73,w5,w0,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 383 [13632302048716000939,3349459501438925498,13236607928188069810,14005102105910754087,13970864389398657221,13892110514326806057,14466740183719822064,14398262854224959449,10123385038834956232,17348086512707972878,14540632463755685186,13514330576462739399,12361461493013379003,3011697501359553467,13164630582055636155,16975185974857100070,899730565455723298,12514813472701914124,3365282573522345131,12361293131215035406,3011697501359553467,1958392093058239675,7780931098898920135,13025762999685323691,18130168498750143167,1287831911966546843,16699786185655691508,14272434233602136785,14539812812668712903,13463450371456296905,10339275851785379321,2315415540781875130,5740732739016760350,13455086489078289919,17577654533719704041,9923042666602277803,12369990472463987263,8974419809241291675,17852804083084729243,12370020319090589475,8965328322023920095,14395394156568252011,13382929836418243319,7740768273375636402,14678862567501950059,14031980775550207439,13970900784824956871,243031077]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w73,w5,w0,w310,w27,w70],[w311,w73,w5,w0,w27,w70],[w73,w5,w0,w312,w27,w70],[w73,w5,w0,w313,w27,w70],[w137,w5,w0,w14,w27,w124,w70],[w147,w137,w73,w5,w0,w27,w70],[w73,w314,w5,w14,w27,w70],[w73,w5,w315,w14,w27,w70],[w73,w5,w0,w14,w316,w70],[w73,w5,w0,w317,w27,w70],[w318,w73,w5,w0,w27,w70],[w73,w5,w0,w14,w27,w71,w70],[w73,w5,w0,w14,w27,w71],[w73,w5,w98,w14,w27,w70],[w73,w5,w0,w319,w27,w70],[w320,w73,w5,w0,w27,w70],[w73,w5,w0,w76,w14,w77],[w321,w5,w0,w14,w27,w70],[w5,w0,w322,w14,w27,w70],[w73,w138,w0,w14,w27,w70],[w73,w139,w0,w14,w27,w70],[w73,w323,w5,w14,w27,w70],[w73,w5,w324,w14,w27,w70],[w325,w5,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 294 [11293671874455384763,12745921823669537714,3009002694538606798,12104419285579970,13486534524513449771,7793073975123033067,2170772413056343995,11250554965198605468,3151128288868142114,12352454218612438827,7786367150976646059,8965583593290712546,13484599229361650859,16843399632392322956,13384638417192204976,17504004729875378662,16073942937236384698,7826146112351760929,16121738685899140075,7795214978205528865,11253290162499207650,14538437387931595451,2159414220381798631,8983410756615445570,9186354349628759196,8225299012477909680,7812750444370667191,15141224139274234748,2720778660284082871,7812657573515109618,144725111176552960,12804220518285295842,3300176422]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w287,w5,w0,w25,w27,w70],[w5,w0,w25,w268,w27,w70],[w68,w5,w0,w25,w14,w27,w70],[w68,w5,w0,w25,w27,w70],[w5,w0,w25,w3,w27,w129,w70],[w123,w5,w0,w25,w133,w3],[w5,w0,w25,w153,w27,w70],[w326,w5,w0,w14,w27,w70],[w327,w5,w0,w25,w27,w70],[w328,w5,w0,w25,w27,w70],[w326,w5,w0,w25,w27,w70],[w5,w0,w25,w101,w70],[w259,w5,w0,w288,w27,w70],[w259,w68,w5,w0,w27,w70],[w259,w5,w0,w3,w27,w129,w70],[w123,w259,w5,w0,w133,w3],[w259,w5,w0,w153,w27,w70],[w259,w5,w0,w101,w70],[w126,w68,w5,w0,w14,w70],[w126,w303,w5,w0,w3,w70],[w5,w128,w3,w27,w125,w70],[w68,w273,w5,w14,w27,w70],[w140,w5,w0,w14,w27,w70],[w68,w5,w0,w302,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 298 [7713271758863407991,14709331543991196427,13244043166744251340,7743916563986958204,16956317991332174955,13166058055121210603,868186936741637026,14218081162058665131,15203789257257107680,3132160685655190428,14720889611774298956,10055168741663517483,7740363447275891575,10024567791707458379,7731426450023336734,8912213869188574027,13892403849395382139,13028560455650821312,5516042425273635070,13026123920585112155,14722492335715150522,922125272819193292,12983855648190790780,14251287797079001550,5430887801421351109,2026139475056159518,16999782979026549598,14969884616762085196,14897554369686004920,7731815155638140598,14749090931623652347,14683079244418301880,5511363933681010374,1102515404908751735,67525066421]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w303,w68,w5,w0,w27,w70],[w68,w5,w0,w215,w14,w27,w70],[w123,w68,w5,w0,w14,w70],[w123,w5,w0,w3,w14,w329],[w5,w0,w330,w14,w27,w70],[w5,w0,w133,w3,w14,w27,w129],[w126,w5,w0,w14,w27,w79,w70],[w152,w126,w5,w0,w3,w27,w70],[w5,w3,w14,w27,w129,w150,w70],[w5,w0,w3,w14,w129,w42,w70],[w5,w0,w14,w27,w129,w79,w70],[w5,w0,w14,w27,w79,w70],[w331,w5,w0,w14,w27,w129,w70],[w5,w0,w3,w27,w129,w151,w70],[w152,w5,w0,w3,w27,w129,w70],[w5,w0,w3,w215,w14,w27,w129],[w123,w5,w0,w3,w14,w129],[w126,w63,w0,w3,w14,w70],[w126,w5,w0,w3,w14,w86,w70],[w126,w139,w0,w3,w14,w70],[w126,w323,w5,w3,w14,w70],[w126,w327,w5,w0,w14,w70],[w5,w0,w133,w153,w14,w27],[w38,w0,w133,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 192 [13046905361123724364,1005938484436127670,12159982574964641719,14178755823817937146,13971769968764708276,8641259042977525988,13164802046157429755,13668379849181313238,14671561397697904058,12650005491753108145,13700477194471611903,16777798370616325820,13220557840583526641,1733306318226774457,6560573737103797010,16103494972208455599,6613269905475288353,5484921641460718363,14041697931129281451,16139770336967920628,5496349546657466913,18116642876337128478,13814442094997069819,5415593943812585679,16959620909223402571,13381073371738643612,2742]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w63,w0,w133,w3,w14,w27,w70],[w5,w0,w133,w3,w307,w14],[w5,w217,w153,w14,w27,w70],[w5,w217,w3,w304,w27,w70],[w332,w5,w131,w3,w27,w70],[w5,w0,w153,w304,w27,w70],[w5,w0,w305,w153,w27,w70],[w5,w0,w333,w3,w14,w27],[w334,w5,w0,w3,w14,w27,w70],[w90,w0,w2,w3,w14,w86,w70],[w334,w5,w0,w3,w14,w86,w70],[w5,w0,w2,w3,w86,w103,w70],[w107,w5,w0,w2,w3,w86,w70],[w5,w0,w335,w14,w27,w70],[w123,w5,w0,w330,w14,w70],[w5,w0,w1,w164,w27,w70],[w5,w0,w1,w14,w86,w70],[w5,w0,w3,w336,w14,w77],[w337,w5,w0,w122,w27,w70],[w19,w5,w0,w265,w101,w70],[w230,w5,w0,w134,w265,w27,w70],[w5,w0,w134,w265,w27,w70],[w5,w0,w265,w101,w70],[w5,w122,w3,w14,w46,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 332 [7740313763642556661,13971774352067091291,13742371139504159159,13744580566260762302,13890727139684825294,14757183641625870540,5820071342561323883,12388254585818363148,868188039523658731,6659675868749393004,13385876681170640045,13098361868924276414,12361386932379112190,4255456812390476779,13094982137449396123,14463794381060776437,13093853866978417537,17420417253597322744,14481520038044716005,14535850973304606603,13317073427664714424,1216722094018065610,13315633238369832481,13167339711715784650,16700551073225948102,13243319282805947328,14900645058361014409,14618348802231299784,14468036706240614094,14900646278081334990,12758749210124143038,14107069211976249520,13746321714696733875,13965323583565514932,14685888623099033537,12465993200760471239,14680266596504308416,17058769241247101162,13971487546318658748,118876580766177]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w5,w122,w3,w46,w39,w70],[w338,w5,w122,w3,w27,w70],[w19,w5,w0,w122,w101,w70],[w269,w5,w0,w122,w27,w70],[w5,w122,w3,w27,w339,w70],[w230,w5,w0,w122,w134,w27,w70],[w5,w0,w122,w134,w27,w70],[w230,w5,w122,w3,w27,w39,w70],[w5,w122,w3,w27,w52,w70],[w156,w122,w3,w27,w70],[w5,w122,w3,w27,w340,w70],[w60,w5,w122,w27,w42,w70],[w60,w5,w122,w42,w70],[w341,w5,w122,w3,w27,w70],[w5,w122,w3,w39,w42,w70],[w342,w5,w122,w3,w27,w70],[w123,w5,w122,w3,w39,w70],[w5,w343,w122,w3,w27,w70],[w5,w0,w122,w101,w70],[w18,w19,w5,w14,w46,w39,w70],[w5,w0,w134,w14,w27,w46,w70],[w123,w5,w0,w3,w14,w344],[w5,w0,w345,w14,w27,w70],[w5,w0,w3,w215,w14,w27,w346]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 325 [8893742764809997131,16986376077551856651,971911427742481388,13748309662221355851,15327085227121559736,13530998279865355983,813773960684176050,8897788962763754571,885813894851546043,3683375810258001963,12739472997732813741,2644945296206576590,12950013539337812162,14174735425270980103,198154045887066592,868151343293598830,795813026962557804,280542658500955211,1048014399930772286,12818003065817840384,13525641965818133428,5421924237971423714,5470954404847533291,13529254044313041995,13525635948569413323,13239377585058665659,13495963638451413179,1061649648710286155,8956389427820301643,16117058479034444668,16191765261776728464,12948060923154802608,14176130680265358259,13309461470363173079,3797071854176030408,15325986771854314379,16553799243244287936,14249043655225692082,17831099749420155108,28965712]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w123,w5,w0,w3,w14,w346],[w5,w0,w347,w345,w14,w27,w70],[w63,w0,w347,w3,w14,w27,w70],[w63,w0,w347,w3,w14,w42,w70],[w5,w0,w347,w3,w14,w86],[w19,w5,w134,w14,w27,w39,w70],[w5,w0,w3,w158,w27,w70],[w348,w5,w0,w3,w27,w70],[w348,w5,w3,w34,w27,w70],[w19,w156,w14,w42,w70],[w18,w19,w5,w14,w39,w42,w70],[w18,w5,w0,w349,w14,w27,w70],[w18,w19,w63,w0,w14,w27,w70],[w350,w5,w0,w14,w101,w70],[w5,w0,w351,w14,w101,w70],[w19,w209,w0,w14,w101,w70],[w19,w66,w0,w14,w101,w70],[w123,w5,w0,w345,w14,w70],[w8,w0,w13,w14,w27,w352,w70],[w5,w80,w353,w13,w14,w27,w70],[w5,w80,w353,w13,w27,w70],[w132,w5,w353,w13,w14,w27,w70],[w5,w0,w310,w353,w13,w27,w70],[w311,w5,w0,w353,w13,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 314 [5497869692253789019,13381703780873833612,14247237870751013637,13600233220137057415,8988195426149297084,13600163869816036251,13237701298699943003,2427916016160322087,12731870488513819103,2355592271219441329,850066846604119234,2391043113734157490,2453067396259441422,5620742660889035499,5425548628578189243,13504988354779528043,7731479119250832203,7740476558998723452,17044733071405550539,10288120168076722406,13381209577143461832,4681129742855517878,14462862417541379087,11184335382060582590,11199305398545496499,14081466527227112462,12839519501367174846,13383514747026785974,16623690807873960905,4681123363260121040,15055452996931859471,16116778515180796120,17450247548915390096,13989540365753967344,10119860007504203561,13528548338868621196,81398010474131698]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w5,w0,w13,w14,w27,w159,w70],[w160,w5,w0,w13,w14,w27,w70],[w5,w0,w161,w13,w14,w27,w70],[w97,w5,w0,w13,w14,w27,w70],[w5,w0,w353,w13,w14,w77,w70],[w123,w5,w0,w353,w13,w14,w70],[w24,w0,w13,w14,w27,w352,w70],[w5,w80,w0,w13,w27,w352,w70],[w169,w5,w0,w13,w27,w352,w70],[w354,w5,w0,w14,w27,w352,w70],[w123,w5,w0,w13,w14,w352,w70],[w184,w5,w0,w13,w14,w27,w70],[w5,w0,w13,w98,w14,w27,w70],[w5,w0,w13,w14,w27,w355,w70],[w5,w0,w188,w13,w14,w77],[w5,w0,w356,w13,w14,w27,w70],[w4,w5,w80,w13,w27,w39,w70],[w4,w5,w0,w13,w170,w27,w70],[w357,w5,w0,w13,w14,w27,w70],[w4,w5,w0,w13,w14,w27,w84],[w5,w0,w358,w13,w14,w27,w70],[w4,w85,w5,w0,w13,w14,w77],[w184,w123,w5,w0,w13,w14,w70],[w359,w0,w13,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 120 [17026980684746247148,13344692667167260604,1133867799164288188,17613852764749791047,14809233975626666781,11283504901105904649,5120571471389480719,1729259029677181726,4966604459008302268,3155649965205482732,2483683346978909131,1728457633950840591,17045527549486501676,16336441171916864962,13164778178758227010,146322098]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w360,w5,w80,w0,w13,w27,w70],[w169,w360,w5,w0,w13,w27,w70],[w5,w0,w162,w13,w14,w27,w70],[w5,w0,w361,w13,w14,w27,w70],[w123,w360,w5,w0,w13,w14,w70],[w219,w5,w0,w13,w14,w27,w70],[w362,w5,w0,w13,w14,w27,w70],[w50,w0,w13,w14,w77,w70],[w123,w50,w0,w13,w14,w27,w70],[w123,w50,w0,w13,w14,w70],[w5,w80,w13,w14,w27,w52,w70],[w132,w5,w13,w14,w27,w52,w70],[w5,w0,w13,w164,w27,w39,w70],[w5,w0,w13,w164,w34,w77,w70],[w123,w5,w0,w13,w164,w34,w70],[w5,w0,w13,w14,w27,w363,w70],[w44,w5,w0,w13,w164,w27,w70],[w5,w0,w13,w164,w27,w363,w70],[w364,w5,w0,w13,w164,w27,w70],[w5,w0,w13,w164,w77,w27,w70],[w5,w0,w13,w164,w77,w70],[w123,w5,w0,w13,w164,w27,w70],[w123,w5,w0,w13,w164,w70],[w276,w5,w0,w13,w34,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 144 [14753442424538903167,14640077502535116795,14463512302144917451,14978935865489743566,10051044871922381038,12878953196998303627,17281636341200330532,868757073947047088,11670711955394087692,7755746876874956699,11176051507343963319,11181929761372289567,16127565276724984351,12844792889732098239,13127768742072465592,6061269237273092856,7749298547635380138,4183264197305023007,16768906311901421342,5475811495908783283,19372]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w123,w276,w5,w0,w13,w34,w70],[w5,w0,w13,w365,w27,w70],[w123,w5,w0,w13,w14,w52,w70],[w5,w0,w13,w14,w27,w166,w70],[w5,w0,w13,w14,w27,w93,w70],[w53,w123,w5,w0,w13,w14,w70],[w5,w0,w13,w14,w27,w366,w70],[w5,w0,w13,w367,w27,w70],[w5,w0,w13,w14,w27,w368,w70],[w369,w123,w5,w0,w13,w14,w70],[w247,w123,w5,w0,w13,w14,w70],[w291,w5,w80,w3,w13,w27,w70],[w123,w5,w0,w3,w13,w297,w14],[w5,w370,w3,w27,w39,w70],[w18,w371,w5,w14,w27,w39,w70],[w371,w5,w0,w14,w101,w70],[w5,w0,w13,w14,w372,w42,w70],[w5,w80,w13,w14,w39,w42,w70],[w38,w80,w0,w13,w14,w42,w70],[w63,w80,w0,w13,w14,w42,w70],[w5,w373,w0,w3,w14,w27,w70],[w5,w80,w374,w3,w14,w27,w70],[w5,w80,w13,w39,w42,w70],[w38,w80,w0,w13,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 181 [3108129480245714827,10063987689550220062,13337965220158467467,6558225745802103750,10024497246305951531,1120142496596982667,11496383495494667598,14533132816838500561,13236619948543882199,12933227926721183943,10055266994347358649,7745202384811964851,1043827529714744334,2500397978341841819,3104030980828019643,3108243204012683819,9041466325429164843,16145137486855826459,17785620684536236016,2025600460499505920,12978798528018436717,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w63,w80,w0,w13,w27,w42,w70],[w38,w80,w0,w13,w42,w70],[w63,w80,w0,w13,w42,w70],[w5,w80,w374,w3,w27,w70],[w169,w38,w0,w13,w27,w42,w70],[w169,w63,w0,w13,w27,w42,w70],[w169,w38,w0,w13,w42,w70],[w169,w63,w0,w13,w42,w70],[w132,w5,w13,w14,w39,w42,w70],[w132,w38,w0,w13,w14,w42,w70],[w132,w63,w0,w13,w14,w42,w70],[w38,w0,w13,w14,w39,w42,w70],[w63,w0,w13,w14,w39,w42,w70],[w5,w0,w13,w170,w42,w70],[w5,w0,w13,w14,w375,w42,w70],[w171,w5,w0,w13,w14,w42,w70],[w5,w0,w13,w14,w39,w86,w70],[w376,w5,w0,w13,w14,w39,w70],[w35,w0,w13,w14,w27,w39,w70],[w5,w0,w13,w365,w27,w39,w70],[w123,w5,w0,w3,w13,w14,w375],[w5,w0,w13,w14,w84,w42],[w48,w38,w0,w13,w14,w42,w70],[w48,w63,w0,w13,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 237 [2500267734248059435,10019680126182231309,18249112485252406667,15047136768900803435,9365438494674063904,16077303061884753951,15546158788546261073,16938309511334380064,13811287079573490764,18168117506643762472,4576212168631885308,9363213320678874614,11317865151287207967,17677155880451935133,937377914110128739,7710772931955186843,13483950341967692927,2891158257296933104,13209584807441457842,13962903437765195960,12725972348515694769,14683264674775980806,6583085038898235067,13167996914948680843,9947882891880281813,7726503485429555423,17786636746990766971,2797341002526195529,13174959319757314862,15031806221991146969,215633055864821]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w377,w0,w378,w3,w14,w27,w70],[w377,w5,w0,w379,w14,w27,w70],[w5,w0,w13,w14,w380,w42,w70],[w38,w167,w0,w13,w14,w42,w70],[w63,w167,w0,w13,w14,w42,w70],[w85,w5,w0,w13,w14,w27,w86],[w85,w38,w0,w13,w14,w42,w70],[w85,w63,w0,w13,w14,w42,w70],[w85,w5,w0,w13,w14,w86,w42],[w85,w5,w0,w13,w14,w86],[w18,w381,w5,w0,w14,w27,w70],[w18,w5,w0,w14,w27,w382,w70],[w18,w5,w0,w374,w14,w27,w70],[w18,w5,w0,w14,w27,w175,w70],[w286,w38,w0,w13,w14,w42,w70],[w383,w13,w14,w27,w42,w70],[w384,w0,w13,w27,w42,w70],[w286,w63,w0,w13,w14,w42,w70],[w5,w0,w385,w13,w14,w27,w70],[w123,w58,w5,w0,w13,w14,w70],[w123,w5,w0,w13,w14,w86],[w5,w0,w13,w14,w27,w94,w70],[w5,w13,w14,w27,w94,w70],[w5,w0,w386,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 187 [4746523185589440527,5899444708717279181,15018217602672866992,9364873508619099641,2157595717846979039,15356704880359861205,6576501264567075437,11212676013724752795,18325674149177224557,7885111824396055837,11238935965422706571,1678789749228827167,9089025753801494967,14257769551623241323,7727819886300411581,8976432988995398462,1039027002984913728,4938682667773005756,6610365660596039100,13586106343624633691,3100401606856371502,3899549685290658924,7052388920859589756,4034031607677853172,1033]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w38,w0,w13,w215,w14,w42,w70],[w383,w13,w14,w42,w70],[w384,w0,w13,w42,w70],[w63,w0,w13,w215,w14,w42,w70],[w63,w0,w13,w14,w86,w70],[w5,w45,w0,w13,w42,w70],[w5,w0,w385,w13,w14,w42,w70],[w5,w0,w13,w14,w42,w94,w70],[w5,w13,w14,w42,w94,w70],[w142,w5,w13,w14,w42,w70],[w107,w5,w0,w13,w42,w70],[w0,w13,w14,w86,w173,w70],[w90,w0,w13,w14,w86,w70],[w5,w0,w13,w14,w86,w94,w70],[w5,w13,w14,w86,w94,w70],[w142,w5,w13,w14,w86,w70],[w5,w0,w13,w86,w103,w70],[w107,w5,w0,w13,w86,w70],[w123,w5,w0,w3,w14,w382],[w5,w0,w14,w27,w175,w176,w70],[w5,w0,w3,w215,w14,w27,w175],[w387,w5,w0,w3,w14,w175,w70],[w123,w5,w0,w3,w14,w175],[w5,w0,w388,w134,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 375 [13106141679373394092,11437909586743570918,4808378488330067563,10046241639672647275,16103736146733829696,12742123662540129617,11212798537330580489,10078172144113691435,13527770166933000587,4649896706589805532,15399415369734863963,18142406694338232550,14395686113897143410,7633853963032185819,3684702040562059967,12912431210454435810,2173867403238950325,10055373431209966523,3425984834275425211,2160900348690858744,13599863083205618661,14317194034718477195,4676628366668711643,13593585482190535694,13555390628945801148,8965466662709717948,440784380637305691,14829730925827021659,17855583327931364091,6561389230226701488,2160530516264836028,4589444065294925014,15834910095385746368,15054354722373617366,13092223394561902293,10055397756221123525,13586142414139866300,18071475102096773052,13554739827831520345,10046702336794725259,13599898408125770766,10069130664872779403,13961661028728201695,14037642796743572427,16581683996696824498,18130291623818539227,7052371263937588475,11857180967646]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w5,w0,w134,w14,w27,w389,w70],[w123,w5,w0,w177,w13,w14,w70],[w376,w171,w5,w0,w13,w14,w70],[w123,w390,w0,w13,w14,w70],[w123,w5,w0,w386,w13,w14,w70],[w376,w123,w5,w0,w13,w14,w86],[w5,w0,w161,w3,w188,w14,w27],[w5,w0,w353,w3,w188,w14,w77],[w4,w5,w353,w391,w14,w27,w70],[w4,w60,w5,w310,w353,w27,w70],[w4,w60,w5,w310,w27,w70],[w311,w4,w60,w5,w353,w27,w70],[w4,w18,w5,w80,w353,w27,w70],[w4,w5,w80,w3,w27,w159,w70],[w160,w4,w5,w80,w3,w27,w70],[w4,w73,w5,w0,w310,w27,w70],[w311,w4,w73,w5,w0,w27,w70],[w5,w0,w310,w3,w178,w27,w70],[w4,w5,w0,w3,w14,w27,w67],[w123,w4,w5,w0,w161,w3,w14],[w4,w97,w5,w0,w3,w14,w77],[w18,w5,w80,w353,w27,w70],[w392,w5,w353,w3,w27,w70],[w5,w80,w3,w27,w159,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 163 [2263998838435986975,13165911602626934206,17922271335871859129,15626944549016787725,14538825262230440901,13453036883188358210,13525069150324665032,5697664522663803067,13765003718582697272,14032018777358529731,16139577217040656841,6427163867022750065,12745955564916408188,5497854045143048475,3365548815167594157,10092262533280093394,14433943950350642284,16938310700503350966,14199827003169533004,1060814078986208968]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w160,w5,w80,w3,w27,w70],[w64,w5,w0,w310,w3,w27,w70],[w5,w0,w3,w14,w27,w67,w70],[w5,w0,w3,w14,w27,w67],[w123,w5,w0,w161,w3,w14],[w97,w5,w0,w3,w14,w77],[w5,w0,w353,w14,w101,w70],[w18,w5,w0,w12,w27,w352,w70],[w18,w5,w0,w12,w178,w27,w70],[w18,w5,w80,w0,w27,w352,w70],[w18,w393,w5,w0,w14,w27,w70],[w0,w378,w3,w14,w27,w352,w70],[w5,w0,w379,w14,w27,w352,w70],[w18,w5,w0,w14,w27,w394,w70],[w123,w5,w0,w3,w14,w394],[w60,w5,w181,w14,w27,w70],[w5,w80,w181,w3,w14,w27,w70],[w5,w80,w181,w3,w27,w70],[w18,w5,w0,w181,w14,w27,w70],[w5,w167,w0,w3,w14,w27,w109],[w18,w5,w0,w14,w27,w109,w70],[w5,w0,w3,w215,w14,w27,w109],[w184,w5,w0,w3,w14,w109,w70],[w123,w5,w0,w3,w14,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 262 [13741836806973766459,14971020469083366606,14177629923144634612,14806686911845419215,16081353407905773783,8205553218059481969,18107932640618277556,16119725318563933099,16090320210370174450,15828934410773591921,3593727970753031131,14468582064579397577,18101970169281304520,15769292254142573483,13901127098565074426,2160276232802580937,7740522257560075431,2590202538013439028,14306682008575376508,14449733002533058151,15081636771249591511,13025661147828785020,13901132995072541167,7825864212505084132,11217213417153358592,140653614613666685,7786419729700965484,14323362957869625615,13231428082268161736,13391398024909657777,13360856874922209721,3309562899803609865,1079627625958960123,13901119866652077100,48156900]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w60,w5,w0,w14,w27,w109],[w5,w80,w0,w3,w14,w27,w109],[w5,w80,w0,w3,w27,w109],[w169,w5,w0,w3,w27,w109],[w5,w395,w0,w3,w14,w27,w109],[w396,w5,w0,w3,w14,w27,w109],[w18,w5,w0,w14,w27,w109],[w5,w0,w14,w27,w109,w176],[w5,w0,w3,w250,w14,w27,w109],[w182,w5,w0,w3,w14,w27,w109],[w184,w5,w0,w3,w14,w109],[w5,w186,w0,w3,w14,w27,w70],[w397,w18,w5,w80,w0,w27,w70],[w4,w5,w0,w3,w98,w14,w77],[w4,w18,w5,w0,w188,w14,w77],[w187,w5,w0,w188,w14,w27,w70],[w5,w0,w3,w188,w98,w14,w77],[w5,w0,w3,w98,w14,w77],[w97,w5,w0,w3,w188,w14,w77],[w5,w0,w3,w188,w14,w27,w375],[w18,w5,w0,w188,w14,w77,w27],[w18,w5,w0,w188,w14,w77],[w4,w5,w308,w0,w27,w70],[w4,w132,w5,w156,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 286 [11240136513164394651,15623245186981343712,13744981993481505464,5497784277431087322,5497925358829932028,12361814238961576845,5498135512619880012,18198479074988305229,13380349565822782605,11169152517518450383,5542789713395253405,12889386288863633228,11175715433571999449,10858189394758721517,14968188392255381419,11173144166744464894,16911823710695914395,15536060989868926144,16050681709994940919,14135947082140731868,14324482241445153225,14189853469308614598,13459218314677570233,8970318300956969658,2159055869062261675,11284946080339241848,9358389301666880683,17352255143645198280,10127377619903887389,775914126741121916,12442335863578069836,12514848654876230795,17922860715494845579,13508313073348005001,13486921387430640827,10055149884070985147,10227746]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w4,w308,w156,w0,w27,w70],[w309,w4,w156,w0,w27,w70],[w4,w132,w156,w14,w27,w70],[w4,w18,w5,w0,w356,w27,w70],[w4,w18,w5,w80,w27,w39,w70],[w123,w4,w5,w0,w3,w14,w375],[w5,w80,w3,w27,w398,w70],[w399,w5,w0,w14,w27,w70],[w5,w0,w134,w14,w27,w400,w70],[w5,w80,w3,w400,w39,w70],[w123,w5,w0,w3,w14,w401],[w5,w0,w402,w14,w27,w70],[w403,w190,w5,w0,w3,w27,w70],[w404,w190,w5,w0,w3,w27,w70],[w405,w190,w5,w0,w3,w27,w70],[w190,w5,w0,w3,w77,w70],[w123,w190,w5,w0,w3,w70],[w269,w15,w5,w0,w77,w70],[w123,w269,w15,w5,w0,w70],[w15,w5,w0,w3,w65,w372,w70],[w15,w5,w0,w177,w14,w27,w70],[w15,w5,w0,w134,w27,w266,w70],[w230,w15,w0,w177,w14,w27,w70],[w328,w15,w5,w0,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 181 [7740558267795012475,6682140268490859132,8898123700442561723,8965378214866956923,8898124044840583442,8970322719148810875,3133515967856967952,16968212768254741515,5439077224474692539,10140905607091654156,14101813530188996859,14461551816858710208,9202747520854041282,13655440833761556663,13431576369512650416,7389031091017574580,2190073994979019605,17747361350478613308,2500108855302642913,35723]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w406,w15,w5,w0,w3,w27,w70],[w5,w407,w3,w14,w27,w70],[w5,w407,w3,w14,w42,w70],[w123,w139,w15,w5,w0,w3,w70],[w123,w327,w15,w5,w0,w70],[w408,w5,w0,w3,w27,w70],[w409,w5,w0,w14,w101,w70],[w123,w5,w0,w402,w14,w70],[w123,w15,w5,w0,w177,w14,w70],[w269,w5,w0,w410,w27,w70],[w5,w0,w134,w14,w411,w27],[w269,w223,w5,w0,w27,w70],[w230,w5,w271,w134,w14,w27,w70],[w5,w271,w134,w14,w27,w70],[w5,w271,w14,w101,w70],[w5,w412,w3,w27,w413,w70],[w16,w328,w5,w0,w27,w70],[w5,w0,w14,w414,w101,w70],[w5,w0,w3,w14,w193,w65,w70],[w5,w0,w3,w14,w413,w130,w70],[w5,w0,w134,w14,w27,w413,w70],[w5,w0,w415,w14,w27,w70],[w123,w5,w0,w3,w14,w193],[w5,w0,w14,w27,w413,w194,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 207 [13527875999013530555,8983290079866481851,12948888958706375867,2159420785523537506,10044834264511208680,10046241850782353470,2200971091343293710,2009162511462309883,14462688780689804059,12453594231523031226,120537518613142299,4823545055828525808,16581774083024976812,5431870891049602755,2044178903121310182,7760744158661594142,3110710931512277947,3425984920414700002,7740451408478683892,16603415461271123531,7714134582644074160,13527536879618763820,11586268473246657420,2456431583829498]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w5,w3,w14,w27,w193,w195,w70],[w5,w3,w14,w27,w195,w70],[w5,w0,w14,w27,w193,w194,w70],[w5,w0,w14,w27,w194,w70],[w30,w5,w0,w416,w14,w27,w70],[w123,w24,w5,w0,w3,w14,w130],[w24,w5,w80,w49,w3,w27,w70],[w123,w24,w5,w0,w3,w14,w196],[w24,w0,w134,w417,w27,w70],[w123,w24,w5,w0,w177,w14,w70],[w18,w5,w0,w14,w196,w65,w70],[w5,w0,w14,w196,w65,w176,w70],[w5,w0,w3,w215,w14,w196,w65],[w5,w0,w3,w14,w196,w130],[w5,w216,w0,w3,w14,w65,w70],[w30,w18,w5,w0,w14,w130,w70],[w30,w5,w0,w177,w14,w70],[w273,w5,w0,w134,w14,w27,w70],[w5,w0,w3,w14,w418,w130],[w5,w0,w419,w14,w27,w65,w70],[w420,w5,w0,w3,w164,w27,w70],[w5,w0,w3,w164,w27,w130,w70],[w421,w5,w0,w14,w27,w70],[w18,w360,w5,w80,w0,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 109 [12325462735180567007,930851407790869563,1048144625573945118,15841612585242690015,13155551861227962335,12433220910410412240,5485379456510700046,14246496599025766863,5095466473794247931,13681864997314998735,13025753406541317322,12735817670178289343,13098103487831128601,846937115554469066]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w360,w5,w80,w0,w14,w42,w70],[w68,w5,w80,w27,w65,w70],[w360,w5,w80,w0,w42,w70],[w5,w80,w162,w3,w27,w70],[w169,w360,w5,w0,w42,w70],[w422,w5,w3,w14,w27,w70],[w68,w5,w423,w14,w27,w70],[w68,w5,w0,w14,w27,w130,w70],[w5,w0,w3,w302,w27,w130,w70],[w5,w0,w424,w3,w215,w14,w27],[w360,w5,w167,w0,w14,w42,w70],[w123,w5,w0,w232,w14,w130],[w5,w0,w208,w14,w27,w70],[w123,w18,w5,w0,w14,w130],[w425,w18,w5,w0,w14,w130,w70],[w360,w5,w0,w215,w14,w42,w70],[w426,w5,w0,w410,w27,w70],[w427,w5,w0,w3,w27,w70],[w428,w123,w5,w0,w3,w14,w130],[w429,w5,w0,w14,w27,w130,w70],[w5,w0,w3,w430,w27,w130,w70],[w431,w5,w0,w3,w14,w130,w70],[w429,w5,w0,w14,w27,w70],[w5,w0,w3,w14,w432,w130,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 189 [14181770092113767211,14398259525591549135,14199652041526146244,14466904572516431044,1239612134677198388,2183308670524922908,7793477725992956175,17780473802209015055,7812878441384962896,7398057719716670604,5425514065870721331,14967096216904971259,13473516989724738756,13911345168609558223,15114873989690081505,5509957315616436946,15912415683892944685,13961668201323545308,6967264000525862577,10110847000367545116,8600684460456455083,5833586398269774747,191856700395]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w5,w0,w177,w14,w418,w70],[w5,w80,w49,w3,w198,w27,w70],[w197,w5,w0,w198,w14,w27,w70],[w197,w5,w0,w14,w27,w196,w70],[w5,w199,w0,w3,w27,w196,w70],[w5,w0,w433,w3,w14,w27,w196],[w5,w0,w49,w14,w27,w176,w70],[w30,w197,w5,w80,w14,w27,w70],[w30,w197,w5,w80,w27,w70],[w5,w199,w216,w0,w3,w27,w70],[w5,w0,w49,w134,w14,w27,w70],[w5,w434,w80,w49,w14,w27,w70],[w5,w80,w3,w435,w14,w27,w70],[w197,w5,w80,w49,w14,w27,w70],[w197,w5,w80,w3,w14,w27,w70],[w197,w5,w80,w14,w27,w70],[w5,w80,w199,w49,w3,w27,w70],[w5,w80,w49,w232,w27,w70],[w18,w5,w80,w49,w3,w27,w70],[w5,w80,w49,w3,w14,w42,w70],[w436,w5,w49,w3,w27,w70],[w5,w434,w80,w49,w27,w70],[w5,w80,w3,w435,w27,w70],[w197,w5,w80,w49,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 194 [18148833576998402908,15687226202886053369,3119057179609915064,17623112614305041082,4115721302042063553,1129134309214284971,14473083491219659441,12326627817603907535,14463788026826972971,16099272920711743450,15474847426331719313,13895512261802383047,9042512329551824854,10195493884477041421,7789904151046884492,16628631987316756959,5434838131424327665,13910841829027052619,14246502722493955318,7787003816618341172,10154364454862298476,13911596627012690603,14607652684347389638,1116307677492719846,14895883068987063985,179883704]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w197,w5,w80,w3,w27,w70],[w197,w5,w80,w27,w70],[w5,w80,w49,w3,w42,w70],[w197,w132,w5,w14,w27,w70],[w197,w5,w199,w0,w14,w27,w70],[w197,w5,w199,w0,w27,w70],[w437,w197,w5,w0,w27,w70],[w197,w5,w0,w215,w14,w27,w70],[w123,w197,w5,w0,w14,w70],[w5,w0,w438,w14,w27,w70],[w201,w5,w0,w14,w27,w70],[w18,w5,w0,w49,w14,w42,w70],[w5,w439,w0,w49,w14,w27,w70],[w5,w80,w202,w34,w14,w27,w70],[w5,w0,w202,w164,w14,w27,w70],[w5,w0,w202,w164,w27,w70],[w5,w0,w202,w440,w14,w27,w70],[w5,w80,w0,w202,w14,w42,w70],[w5,w80,w0,w202,w42,w70],[w169,w5,w0,w202,w42,w70],[w5,w167,w0,w202,w14,w42,w70],[w5,w0,w202,w215,w14,w42,w70],[w5,w0,w202,w14,w86,w70],[w5,w0,w198,w14,w27,w176,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 294 [16999765246993120108,7785894090121169996,7786067409231482220,1043828564007189612,7817523741401574413,7817242536732027917,13247286691514641548,976309653605964474,1120424877915614077,3714813888304314321,7796659195032816159,6571696728943889694,9073362086434466846,8632128044946862351,17831658365748633469,1224616886334616845,1044110172675051243,15476269443624856555,1057093597590507193,10208441605304384652,10200067784628218765,8556958776055819243,7812751359924504428,8154678556804086908,8120184814304959775,3653175803327675047,13452551221414669132,4594704279082943690,17420417154012892236,1246455494437809026,14424779038364224588,126218441347237556,9437345088577170244,13590609732517477564,70927007191107739]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w30,w5,w0,w14,w213,w27,w70],[w441,w5,w0,w14,w27,w70],[w30,w123,w5,w0,w14,w196,w176],[w30,w362,w5,w0,w14,w176,w70],[w30,w5,w0,w177,w14,w196,w70],[w5,w0,w3,w164,w27,w196,w70],[w5,w0,w3,w440,w14,w27,w196],[w132,w5,w0,w14,w27,w176,w70],[w5,w0,w14,w27,w150,w176,w70],[w5,w0,w3,w78,w27,w196,w70],[w203,w5,w0,w3,w14,w196,w70],[w5,w0,w438,w14,w27,w196,w70],[w5,w204,w0,w3,w27,w196,w70],[w442,w5,w0,w14,w27,w176,w70],[w85,w5,w0,w14,w27,w196,w176],[w5,w0,w14,w27,w196,w206,w70],[w5,w0,w14,w27,w206,w70],[w205,w5,w0,w232,w14,w196,w70],[w123,w5,w0,w232,w14,w196],[w18,w5,w0,w14,w196,w42,w70],[w5,w0,w14,w27,w196,w443,w70],[w205,w18,w5,w0,w14,w196,w70],[w123,w18,w5,w0,w14,w196],[w5,w0,w14,w196,w42,w176,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 134 [13742972713868685467,13816725720639649998,15018261968139779097,12186169767708439800,12388131235015023647,16135320680642810335,12361478316182002577,2160636743261131231,18018776271010976457,16865714577261713693,1126170176495089520,15644937499956867082,3250522633569311772,17487806230852457679,13965459918185886866,18217556221543858625,10590391483960528800,2096679835]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w5,w0,w3,w215,w14,w196,w42],[w387,w5,w0,w3,w14,w196,w70],[w5,w0,w3,w14,w196,w86],[w362,w5,w0,w3,w14,w196,w70],[w123,w5,w0,w3,w14,w196,w176],[w209,w0,w14,w27,w196,w176,w70],[w5,w0,w444,w14,w27,w176,w70],[w445,w5,w0,w14,w27,w176,w70],[w5,w0,w215,w14,w27,w196,w176],[w205,w5,w0,w14,w196,w176,w70],[w362,w5,w0,w14,w196,w176,w70],[w123,w5,w0,w14,w196,w176],[w5,w0,w14,w27,w196,w109,w176],[w209,w0,w14,w27,w176,w70],[w446,w5,w0,w14,w27,w176,w70],[w5,w0,w183,w14,w27,w176,w70],[w362,w5,w0,w14,w176,w70],[w447,w5,w0,w215,w14,w27,w196],[w205,w447,w5,w0,w14,w196,w70],[w447,w123,w5,w0,w14,w196],[w123,w448,w5,w0,w3,w14,w196],[w5,w3,w14,w210,w27,w196,w70],[w5,w0,w14,w213,w27,w196,w70],[w123,w5,w0,w3,w444,w14,w196]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 146 [13297946392040627472,11199591268872794597,13383514779826243535,6741803815490735583,481949060496216792,8988578471690412511,15470655900202487815,15987089889735576829,17094008311824439503,17090366330354240909,13897997528387775469,26280095740857844,18048894091124407327,17144530731761604637,15929402974406548379,15194532563689847748,3119338668126356546,9952386501474122426,12818235233318940]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w5,w0,w3,w14,w196,w211,w70],[w445,w5,w0,w3,w215,w27,w196],[w445,w123,w5,w0,w3,w14,w196],[w205,w5,w0,w3,w215,w14,w196],[w205,w5,w0,w177,w14,w196,w70],[w5,w0,w3,w177,w14,w196,w70],[w5,w0,w177,w14,w196,w70],[w205,w5,w0,w449,w14,w196,w70],[w205,w5,w0,w3,w14,w196,w130],[w30,w362,w5,w0,w134,w14,w70],[w5,w0,w3,w450,w14,w27,w70],[w5,w0,w3,w164,w450,w27,w70],[w30,w0,w3,w451,w14,w27,w70],[w452,w5,w0,w14,w42,w70],[w30,w200,w5,w0,w14,w27,w70],[w5,w453,w216,w0,w14,w27,w70],[w200,w5,w216,w0,w14,w27,w70],[w200,w5,w0,w14,w27,w70],[w18,w5,w216,w0,w3,w27,w70],[w5,w216,w0,w3,w14,w42,w70],[w30,w328,w5,w0,w14,w27,w70],[w30,w18,w5,w80,w0,w42,w70],[w30,w18,w5,w0,w14,w86,w70],[w454,w132,w275,w5,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 106 [1093789960829270143,9174098290019180794,15194497336483624633,12370136442224115165,13816720190658681755,7763246950895078879,16393940134228967124,15905684235009202,13382083134803272555,7743829175804230834,13592391215718759710,2157982653107845564,2056927032091332554,670230302532]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w275,w5,w455,w3,w27,w39,w70],[w454,w275,w5,w0,w455,w27,w70],[w456,w454,w275,w5,w0,w27,w70],[w457,w275,w5,w0,w14,w27,w70],[w5,w458,w3,w164,w27,w70],[w454,w132,w5,w14,w27,w70],[w5,w455,w3,w27,w39,w70],[w454,w5,w0,w455,w27,w70],[w456,w454,w5,w0,w27,w70],[w457,w5,w0,w14,w27,w70],[w5,w0,w459,w164,w27,w70],[w53,w5,w0,w459,w14,w27,w70],[w5,w0,w459,w14,w39,w42,w70],[w230,w275,w5,w0,w131,w3,w27],[w223,w275,w5,w0,w134,w14,w27],[w275,w5,w0,w134,w14,w27,w418],[w460,w5,w0,w3,w14,w27,w70],[w231,w275,w0,w3,w14,w27,w70],[w5,w461,w0,w3,w14,w27,w70],[w275,w5,w0,w3,w14,w27,w93],[w18,w462,w5,w0,w14,w27,w70],[w18,w63,w275,w0,w14,w27,w70],[w230,w5,w0,w131,w134,w27,w70],[w463,w230,w5,w0,w134,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 138 [11352620958062918959,1039383695183627535,868327268905852428,13740601674723781740,8897894109211847438,7790678129883659110,15203799111803857678,12361514066622999452,4827505560220797964,10092262876345310443,16999799946829343502,11673251957269925708,8577962209786825579,14461963124129630993,9436183890972691066,940597793720836779,11826939759915]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w219,w5,w217,w134,w14,w27,w70],[w5,w217,w134,w14,w238,w27,w70],[w5,w217,w134,w14,w27,w39,w70],[w5,w0,w131,w217,w134,w27,w70],[w5,w0,w131,w134,w27,w70],[w463,w5,w0,w217,w134,w27,w70],[w463,w5,w0,w134,w27,w70],[w5,w0,w134,w14,w27,w464,w70],[w203,w5,w0,w134,w14,w27,w70],[w230,w5,w217,w3,w14,w220,w27],[w230,w5,w131,w3,w27,w39,w70],[w276,w5,w217,w3,w27,w70],[w5,w131,w3,w27,w39,w70],[w5,w0,w217,w3,w14,w86],[w132,w230,w5,w153,w14,w27,w70],[w5,w0,w134,w304,w27,w70],[w5,w0,w305,w134,w27,w70],[w5,w0,w134,w14,w27,w465,w70],[w332,w132,w5,w134,w14,w27,w70],[w5,w466,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w467,w70],[w468,w230,w5,w134,w14,w27,w70],[w468,w5,w134,w14,w27,w70],[w5,w0,w227,w134,w417,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 176 [13312255530066648564,12817065293834207432,15049553146419926464,16869915587952896176,15616726388194718175,14617236105069718218,18420249531929330666,14703142186656664349,13601082860467383086,13604467062331197110,13236619948806856926,9634807873677680839,7740488725350287032,13093852762980135391,12815751204428232118,2157482304916076986,17632119599869426747,6648149545592819623,12397297131408015020,4578906792256244652,15053486045942000329,17595471500196493178,13889316663891832000,32978287306]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w5,w0,w134,w14,w27,w211,w70],[w469,w223,w5,w0,w134,w27,w70],[w223,w5,w0,w134,w27,w266,w70],[w470,w5,w0,w134,w14,w27,w70],[w362,w5,w0,w134,w14,w418,w70],[w5,w0,w471,w134,w14,w27,w70],[w230,w5,w0,w134,w218,w27,w70],[w230,w5,w0,w472,w134,w27,w70],[w230,w5,w0,w134,w14,w220,w27],[w473,w5,w0,w134,w14,w27,w70],[w230,w138,w0,w134,w14,w27,w70],[w230,w5,w0,w224,w14,w27,w70],[w230,w5,w0,w134,w14,w27,w225],[w50,w0,w134,w14,w27,w70],[w5,w0,w134,w164,w27,w70],[w276,w5,w0,w134,w27,w70],[w53,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w39,w42,w70],[w38,w0,w134,w14,w27,w70],[w63,w0,w134,w14,w27,w70],[w58,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w474,w27,w70],[w475,w5,w0,w134,w27,w70],[w476,w5,w0,w134,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 145 [7718595572685194688,5278090859852050911,1142258418437885933,706961648005131292,18072017637951195918,4613851917497166621,16116428126898287616,836274975121390224,12433184103424887707,10046314350920829726,616249521206954924,4612894144194559851,11212639320093548288,1034873105960164701,15524153617974412736,12289016376140084693,8847525666715318923,14117316686503262887,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w219,w5,w0,w134,w218,w27,w70],[w5,w0,w134,w218,w27,w70],[w219,w5,w0,w472,w134,w27,w70],[w5,w0,w472,w134,w27,w70],[w5,w0,w134,w14,w27,w477,w70],[w478,w5,w0,w134,w14,w27,w70],[w219,w132,w5,w134,w14,w27,w70],[w5,w0,w134,w14,w220,w27],[w132,w5,w134,w14,w27,w39,w70],[w5,w0,w134,w14,w27,w479,w70],[w5,w0,w227,w14,w27,w480,w70],[w362,w5,w0,w227,w14,w27,w70],[w481,w5,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w482,w70],[w362,w483,w5,w0,w14,w27,w70],[w484,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w109],[w5,w0,w485,w134,w14,w27,w70],[w138,w0,w134,w14,w27,w70],[w139,w0,w134,w14,w27,w70],[w5,w0,w224,w134,w14,w27,w70],[w5,w0,w224,w14,w27,w70],[w486,w5,w0,w14,w27,w70],[w5,w0,w134,w14,w27,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 109 [6821980499420679307,10127341758167358604,14612167347642064013,15765344085209565642,16115158327516381352,16918915133593012657,11208487146078710947,15688518064145490061,17077665848474073304,13903820175638580175,12412178735185018540,14371526028395548588,10055320537875921610,9113260]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w5,w0,w416,w417,w27,w70],[w5,w0,w416,w14,w27,w418,w70],[w229,w5,w0,w3,w27,w70],[w223,w5,w0,w487,w27,w70],[w223,w5,w0,w177,w14,w27,w70],[w230,w223,w5,w0,w3,w27,w225],[w214,w5,w0,w14,w27,w70],[w327,w223,w5,w0,w27,w70],[w5,w0,w419,w14,w27,w418,w70],[w5,w0,w488,w14,w27,w70],[w5,w0,w3,w14,w418,w86],[w230,w5,w0,w208,w14,w27,w70],[w205,w5,w0,w419,w14,w27,w70],[w489,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w39,w86],[w5,w0,w419,w14,w27,w490,w70],[w207,w5,w0,w419,w14,w27,w70],[w5,w491,w3,w14,w27,w70],[w492,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w86,w109],[w90,w230,w0,w3,w14,w86],[w230,w5,w0,w3,w14,w86,w94],[w230,w5,w3,w14,w86,w94],[w142,w230,w5,w3,w14,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 222 [12433220842631756714,13309188922047925418,12953408818525620406,10086773951337199484,13383025994065714059,13314750180954267321,13456669811807794874,14179734883240561610,12825160253533048763,18134744330552728669,11597021601976777979,16624702393063260224,9288315475949435072,13532122944334576584,13900848166380227258,13167346357944175035,7749441003214046645,17779018250071433067,13529348403141680929,13968987027979094982,10041762601207512007,16911557286684294316,3439818793726756800,16987647871194033095,15789051432604009456,6610190506725875132,13550758346407075675,13572649422193212860,188]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w230,w5,w0,w3,w86,w103],[w107,w230,w5,w0,w3,w86],[w5,w493,w3,w14,w27,w70],[w5,w0,w494,w14,w27,w70],[w486,w473,w5,w0,w14,w27,w70],[w141,w5,w3,w34,w27,w70],[w495,w5,w0,w3,w27,w70],[w5,w0,w3,w496,w27,w70],[w5,w497,w3,w34,w27,w70],[w5,w80,w3,w27,w498,w70],[w5,w0,w3,w14,w27,w499,w70],[w5,w99,w0,w3,w14,w77,w27],[w5,w99,w0,w3,w14,w77],[w231,w5,w80,w3,w14,w27,w70],[w500,w5,w3,w34,w27,w70],[w231,w5,w80,w3,w27,w70],[w500,w5,w3,w27,w52,w70],[w5,w501,w80,w3,w27,w70],[w132,w231,w5,w3,w14,w27,w70],[w328,w5,w0,w164,w27,w70],[w5,w0,w502,w164,w27,w70],[w503,w5,w0,w3,w27,w363,w70],[w5,w0,w164,w101,w70],[w276,w5,w0,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 327 [14870857333719637020,13586205570394472682,6849602009896356780,14610182716184579022,13457011553718102202,1048042347354912952,13550921970718936764,14766048698676644796,8848464740153518862,4264543475002428103,16942023690930794722,12892428193999105714,2654503517693028785,4479595925337943730,13313249293396315243,13970794121003810346,3692424885311949496,12911622438433009442,12840606631769983806,3457976162906819510,17775971437807219452,14978743026517277469,16373737198934946235,1147269307028267808,1084594488328007890,1012536911245398226,12908129398414177295,2567297035808816677,2366693611590787282,12747204607326818078,3128642375519476498,12745944589268465842,5439094406950820024,2200935767634307883,7257747934723907227,5443527704967859083,4244183651199946379,12817739223929239014,98681316]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w5,w105,w0,w3,w14,w27,w70],[w123,w231,w5,w0,w3,w14,w70],[w5,w45,w3,w27,w52,w70],[w123,w5,w0,w3,w14,w166],[w5,w504,w0,w3,w14,w27,w70],[w123,w5,w501,w0,w3,w14,w70],[w123,w5,w0,w3,w14,w93],[w123,w5,w505,w0,w3,w14,w70],[w123,w505,w0,w3,w14,w70],[w123,w506,w0,w3,w14,w70],[w123,w5,w507,w0,w3,w14,w70],[w5,w308,w0,w27,w42,w70],[w5,w308,w0,w42,w70],[w132,w5,w156,w14,w42,w70],[w38,w156,w0,w14,w27,w70],[w308,w156,w0,w42,w70],[w309,w156,w0,w42,w70],[w132,w156,w14,w42,w70],[w5,w508,w0,w14,w27,w70],[w60,w5,w45,w27,w42,w70],[w58,w233,w5,w14,w27,w70],[w60,w58,w5,w45,w27,w70],[w58,w233,w5,w14,w42,w70],[w60,w58,w5,w509,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 353 [13525211347833975823,12818850688723629243,4493234642702484927,17463652363315948364,11469590997340714626,14178944287389364946,13166325677102052788,2183263907253051327,12888756690118979067,3116757955171893482,7740363309296012075,4488812425060125579,3102570349880617771,10024567790955612990,5430825552178129726,10068724659718409147,1157706640598780734,13094147677097341667,7753799738028963781,12684019877225674672,18433165307557168822,1061499015936080930,13164562347159434059,13020441674628117691,14320238158438708411,5419162636433614519,6803614587662578478,12703280620926361163,2183044526772204004,8961683237275119212,7710280744464767868,13219947298962190560,12747369367628377206,16337579250883933924,14894302168666911925,6582924226346661051,13532952618681546163,13316779819992331444,13170438145901279924,5448190459165007099,3119793584829320044,188964278127435]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w60,w58,w5,w45,w42,w70],[w60,w5,w45,w42,w70],[w406,w328,w5,w0,w14,w27,w70],[w328,w5,w0,w14,w27,w510,w70],[w63,w5,w0,w3,w14,w372,w70],[w18,w5,w80,w39,w42,w70],[w18,w38,w5,w80,w0,w27,w70],[w18,w168,w5,w0,w27,w70],[w18,w168,w5,w0,w42,w70],[w5,w80,w511,w3,w14,w27,w70],[w5,w0,w234,w3,w14,w27,w70],[w5,w80,w235,w3,w14,w27,w70],[w5,w186,w0,w3,w14,w42,w70],[w5,w80,w181,w3,w14,w42,w70],[w5,w80,w0,w3,w14,w42,w109],[w5,w0,w234,w3,w14,w42,w70],[w5,w80,w235,w3,w14,w42,w70],[w5,w80,w512,w3,w27,w70],[w38,w5,w80,w3,w39,w42,w70],[w63,w5,w80,w3,w39,w42,w70],[w5,w80,w511,w3,w27,w70],[w5,w0,w234,w3,w27,w42,w70],[w63,w5,w0,w234,w3,w27,w70],[w5,w0,w234,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 241 [14683647642291891387,14395959303966342086,13527604624138484413,13525641965818130914,13675948542628379572,2501701114465006056,14078587858746812219,14174627604870771137,5529659803747598788,3652748374178795677,13558978705526631211,12910433324069764683,4806098444501385906,10055170951848250308,13510547583842085915,15686267105609299649,16124224607087324176,16074107705051109040,12742584636429882561,8897756831622935475,17519632315967524044,3630523356401192007,13741841131733566367,14323362957824879422,16200027697918827192,971684552106822128,940444119814052622,940479305570382639,4256783]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w63,w5,w80,w235,w3,w27,w70],[w5,w80,w235,w3,w27,w70],[w5,w80,w181,w3,w42,w70],[w5,w80,w0,w3,w42,w109],[w5,w0,w234,w3,w42,w70],[w5,w80,w235,w3,w42,w70],[w209,w5,w0,w14,w238,w101,w70],[w5,w0,w14,w238,w101,w83,w70],[w513,w5,w0,w14,w238,w101,w70],[w66,w5,w0,w14,w238,w101,w70],[w88,w5,w0,w3,w27,w42,w70],[w63,w88,w5,w0,w3,w27,w70],[w88,w5,w0,w3,w27,w70],[w169,w63,w5,w235,w3,w27,w70],[w169,w5,w235,w3,w27,w70],[w169,w5,w0,w3,w42,w109],[w88,w5,w0,w3,w42,w70],[w169,w5,w235,w3,w42,w70],[w132,w209,w5,w0,w14,w101,w70],[w132,w5,w0,w14,w101,w83,w70],[w513,w132,w5,w0,w14,w101,w70],[w132,w66,w5,w0,w14,w101,w70],[w132,w5,w14,w101,w514,w70],[w38,w5,w0,w3,w170,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 281 [1002979369752263839,14325590608666604047,14608189280623442118,14177562415970305220,13242491427793323972,12743703428334672570,16123144711375733962,985158755449881792,17369558995277324284,17586311301726080800,955031466768436253,15476270540998380876,13170433795849729728,17777518396037318602,15450080775315132194,13130175511409848783,1129310530974410424,17442289562783026164,17879074058459364225,4260677237066567553,1039241892277129068,11321570810819029900,2237914410394602748,13025008240070807490,17523367554491311090,9365269806832951139,17586331111160607247,4570063966044295041,13454440973194094278,4021091803632022712,10037269030865648703,4019661355714051147,14533360942676303644,13130175258486421691,3798729385358258632,13135705833474874382,3696160605237396916,111179300306044]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w63,w5,w0,w3,w170,w42,w70],[w5,w45,w3,w39,w42,w70],[w171,w5,w0,w3,w14,w86],[w5,w0,w3,w39,w86,w103,w70],[w107,w5,w0,w3,w39,w86,w70],[w515,w5,w0,w14,w27,w70],[w38,w5,w0,w3,w14,w84,w42],[w63,w5,w0,w3,w14,w84,w42],[w516,w5,w0,w3,w14,w42,w70],[w5,w119,w167,w0,w3,w14,w27],[w5,w167,w0,w3,w14,w42,w109],[w5,w119,w167,w0,w3,w14,w42],[w85,w5,w0,w3,w27,w86,w103],[w107,w85,w5,w0,w3,w27,w86],[w85,w38,w5,w0,w3,w14,w86],[w85,w63,w5,w0,w3,w14,w86],[w85,w5,w0,w3,w86,w42,w103],[w107,w85,w5,w0,w3,w86,w42],[w85,w517,w5,w0,w3,w14,w86],[w85,w5,w0,w3,w14,w86,w173],[w90,w85,w5,w0,w3,w14,w86],[w85,w518,w5,w0,w3,w14,w86],[w85,w5,w3,w14,w86,w94],[w85,w5,w0,w3,w86,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 261 [13579793179617702764,5457161305959648187,8915855932484438797,12746797247710416322,3267069039621498303,9821308843987844699,1006749979349196620,16552067568483219005,917974621456029616,13097232369599750027,2304516940354862002,18425773892858690227,1111240259838634784,17777592425315501748,13962760510174547776,13437470089353614771,12347517729718580917,1140851043486899051,6578452063960425972,13165635477383789501,2247851170079292086,4604119178158716595,13329561959737629690,6566795950753183414,1120178359107283883,16553738920647111124,17918604133274866129,12347495503040874013,12361005616680001371,16572788524754635659,12442571636321754140,12442418782368223023,13458373270271032143,2025577379140388277,2341186732]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w107,w85,w5,w0,w3,w86],[w519,w5,w0,w14,w240,w70],[w5,w0,w14,w240,w520,w70],[w521,w5,w0,w14,w240,w70],[w522,w5,w0,w14,w240,w70],[w123,w5,w0,w208,w14,w70],[w123,w18,w38,w5,w0,w14,w70],[w18,w5,w0,w235,w14,w27,w70],[w18,w5,w235,w14,w27,w70],[w18,w5,w119,w0,w14,w27,w70],[w123,w18,w63,w5,w0,w14,w70],[w123,w18,w5,w0,w14,w86],[w18,w5,w14,w27,w42,w94,w70],[w18,w5,w14,w27,w86,w94,w70],[w18,w5,w14,w27,w94,w70],[w18,w5,w14,w86,w42,w94,w70],[w18,w5,w14,w42,w94,w70],[w18,w517,w5,w0,w14,w86,w70],[w90,w18,w5,w0,w14,w86,w70],[w18,w5,w14,w86,w94,w70],[w123,w18,w5,w523,w0,w14,w70],[w123,w18,w390,w5,w0,w14,w70],[w524,w0,w3,w14,w27,w70],[w63,w0,w3,w14,w27,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 349 [10041773018646797147,13535771773223414798,7052466591500909528,13690130456959826098,14576987045319466123,6720512884865764973,15834917749387743455,1005948483402534389,1070938467654753421,2268771309505870623,1061840618818155003,5466486704586869535,16437783112882814076,14685608166580878272,13608959690160537035,13676802949559147595,17134698776303019188,1005659374093078081,6754516244866317485,15050851477540688095,3306188466828668362,15193637505260801100,15122924182858081858,2158487689025625589,2039035844513801837,14142910009838789660,10168549377950921153,3448873699594935485,15122822280037387221,2187461258307104952,15843623722788175036,14829180599591064315,14324772008850347197,13572542313879422390,15548613047359429820,11321470891585167323,2056890609004387581,14687697897891166644,13093423562714447309,15840618958502480837,15005991748578857723,698245162618584027,12684864420422921115,13027137372565527561,12752975115614621190,13530167537965927945,15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w383,w5,w235,w3,w14,w27,w70],[w5,w0,w235,w3,w525,w27,w70],[w384,w5,w0,w235,w3,w27,w70],[w63,w5,w0,w526,w3,w27,w70],[w5,w235,w3,w525,w27,w70],[w384,w5,w235,w3,w14,w27,w70],[w384,w5,w235,w3,w27,w70],[w63,w5,w526,w235,w3,w27,w70],[w527,w63,w5,w235,w3,w27,w70],[w5,w526,w235,w3,w14,w27,w70],[w5,w526,w235,w3,w27,w70],[w527,w5,w235,w3,w27,w70],[w5,w235,w3,w215,w14,w27,w70],[w123,w5,w235,w3,w14,w70],[w5,w119,w0,w3,w215,w14,w27],[w528,w5,w3,w14,w27,w70],[w123,w5,w529,w0,w3,w14,w70],[w123,w5,w3,w14,w86,w94],[w142,w123,w5,w3,w14,w86],[w123,w5,w0,w3,w86,w103],[w107,w123,w5,w0,w3,w86],[w5,w0,w3,w27,w94,w103,w70],[w107,w5,w0,w3,w27,w94,w70],[w5,w3,w27,w94,w103,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 226 [827319969238707292,17560114531239256591,18064698632681810720,14257764092583481289,17358761681645270717,1114072145785393097,6849389459636928690,14895879774614240952,14438517891042690758,13315656144207266022,5425460331566058170,13456128667457575730,14684754824679769525,6605474281287450061,6605494618470210780,6757006222082923452,13093017297455209660,5484272585478507573,13962879220240370716,14826924057327090794,14246488471809148349,15705700943700019377,13594318584700177180,926629631564242059,17568788282842287324,6582885359621463026,13608959616594287675,14110022887477656796,14929167629386797821,100447974879997]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w107,w5,w3,w27,w94,w70],[w5,w3,w92,w27,w86,w94,w70],[w104,w5,w3,w27,w86,w94,w70],[w174,w5,w3,w14,w86,w94,w70],[w91,w5,w3,w14,w27,w94,w70],[w5,w3,w92,w27,w94,w70],[w104,w5,w3,w27,w94,w70],[w174,w5,w3,w14,w94,w70],[w5,w0,w3,w215,w14,w42,w109],[w5,w395,w0,w3,w14,w42,w109],[w396,w5,w0,w3,w14,w42,w109],[w5,w0,w3,w250,w14,w42,w109],[w182,w5,w0,w3,w14,w42,w109],[w5,w526,w235,w3,w14,w42,w70],[w5,w526,w235,w3,w42,w70],[w527,w5,w235,w3,w42,w70],[w5,w235,w3,w215,w14,w42,w70],[w5,w235,w3,w14,w86,w70],[w5,w119,w0,w3,w215,w14,w42],[w5,w119,w0,w3,w14,w86],[w5,w0,w3,w86,w52,w103,w70],[w107,w5,w0,w3,w86,w52,w70],[w5,w0,w31,w509,w42,w70],[w5,w45,w0,w31,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 270 [17135015456302548783,16095263626172894704,7821727101567290065,6583043827981614460,13455267810167152863,15050956416104117680,16094577531481683376,13169758824185066337,16964053457227816446,8284029328865062123,10136350330422291435,7052614420484403179,13742392103255729861,13901117700493195470,13823454644394597880,1196557542309815742,13617648331697795179,17086088196932104735,13170301833385279643,940526702101393622,15124988427260944236,14396520123715009456,17781969914055800774,12356870760300440675,8970163150962519147,15861233533162576860,7740523223826828907,13456123358944540337,4681137531768047290,14320815586663056399,4399441472822492621,6754007851453914203,7835248471066075069,13970660713929859857,13525073570500589259,13309461517070419122,703944]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w5,w0,w385,w3,w14,w86],[w5,w0,w3,w42,w94,w103,w70],[w107,w5,w0,w3,w42,w94,w70],[w5,w14,w101,w42,w94,w70],[w245,w5,w14,w86,w42,w94,w70],[w5,w14,w86,w42,w94,w246],[w5,w3,w42,w94,w103,w70],[w107,w5,w3,w42,w94,w70],[w5,w3,w92,w86,w42,w94,w70],[w104,w5,w3,w86,w42,w94,w70],[w376,w5,w3,w14,w86,w94],[w245,w5,w14,w42,w94,w70],[w5,w3,w92,w42,w94,w70],[w104,w5,w3,w42,w94,w70],[w142,w376,w5,w3,w14,w86],[w5,w0,w101,w42,w103,w70],[w5,w0,w86,w42,w103,w246],[w376,w5,w0,w3,w86,w103],[w107,w5,w0,w101,w42,w70],[w107,w5,w0,w86,w42,w246],[w107,w376,w5,w0,w3,w86],[w5,w0,w386,w3,w14,w86],[w5,w244,w3,w14,w86,w70],[w5,w0,w239,w14,w86,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 490 [2187618690860346219,13680960248806628572,6625637617320614876,13092345771401195867,7274087299196236469,15914802702565817483,18239013117734411453,13899724481803379167,14255500022181640141,16275760692534822326,14247894871741177330,2158861307582598093,1070834294311956302,2187480711179657149,15905691184981146844,16275743919562349756,14258923489453080001,15410692508316004589,2115526836390577585,16275743919564446908,2158875481243239890,2120665407841856765,6565419963631057755,12343097870897963487,12383962039623335083,13676799023914990763,14609055669656865466,14246786564079596982,16099369172248933814,7634503954541758689,14607086564866485356,14352809819669131750,14396521223292696262,7830623712468292342,8939201592027818860,13595148047013993899,15905830824572771260,14943189703298112701,15905795640747913725,6994624906556292683,2079744647271160862,15917121731540335644,2043425802816971231,5529345143990946574,6894075053556386909,14610184915207966158,12808732887985207482,13676248778222061752,12808745107849071547,14246496069856309938,13312020149768335585,13536900936470412232,10077960976992091100,13599934153219595022,14464366733946146653,17730106368357612493,13382084247352188892,13094697200779247542,12370131003047795381,13573107499998608520,6619181481769860316,18288495565062581163,2223789604322721309,3412421659582573483,18166954715915256568,13590606502986222475,10197948]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w5,w491,w3,w14,w86,w70],[w5,w0,w3,w86,w94,w103,w70],[w107,w5,w0,w3,w86,w94,w70],[w91,w5,w3,w14,w86,w94,w70],[w5,w14,w86,w101,w94,w70],[w5,w14,w101,w94,w70],[w245,w5,w14,w86,w94,w70],[w5,w3,w86,w94,w103,w70],[w107,w5,w3,w86,w94,w70],[w5,w3,w92,w86,w94,w70],[w104,w5,w3,w86,w94,w70],[w247,w5,w3,w14,w86,w94],[w142,w5,w3,w86,w103,w70],[w142,w107,w5,w3,w86,w70],[w5,w0,w86,w101,w103,w70],[w5,w0,w101,w103,w70],[w107,w5,w0,w86,w101,w70],[w107,w5,w0,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 476 [6619302426155163243,1039166162255784875,5754592534883757020,17352896431292936958,13961657695919348964,2158877731805324724,7275764007213710621,4568616919061257180,14685057294113113072,15876030688173870029,15924198308312965599,6565999702416801244,13095840710322406174,15834726366587510213,17854463332481486283,15005954502066682883,3421746358703087051,15860933909559582197,6727071469099777053,8960856473804168060,2115385450940824667,2157293883677760347,17428785916141494095,12818857203980552134,14829170282795486154,14191369155750272509,14929167629386797821,16095120824978928381,2115526836390578161,16131009921190517948,6763385322604449761,18360996863533715164,12247484081658166459,3395134615734500732,12813277256493252220,13245041628071883509,3457911064001759930,3421746650084923333,14821873574416358901,17719346702510398967,14608182126473608434,12330043303657414135,13852795341558005675,8286288509279058615,18287624789885439915,17507134103022940084,15874023529444596924,15054906685823900747,14978934726884449743,14685622520331097565,15054913282870332365,13599987356765580741,14866184166283459804,15914678592759275005,2025745659399093071,5466312341401050251,16267537164772629534,5417298318615241905,2043327041991984102,14829170282743318044,2161107549674847691,10087461581016071678,2025647365219425469,2025547708406598620,13600233755386842763,2025647712585440509,2025647713676024971,597472086923]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w530,w5,w0,w14,w27,w70],[w531,w5,w0,w532,w14,w27,w70],[w5,w0,w532,w14,w27,w70],[w5,w533,w3,w14,w27,w70],[w534,w5,w0,w14,w101,w70],[w5,w0,w535,w14,w101,w70],[w5,w0,w14,w101,w109],[w5,w0,w116,w14,w101,w70],[w5,w116,w14,w101,w70],[w5,w0,w536,w101,w70],[w537,w5,w0,w101,w70],[w5,w119,w0,w14,w101],[w5,w0,w538,w101,w70],[w539,w5,w0,w101,w70],[w540,w5,w0,w14,w101,w70],[w541,w5,w0,w542,w101,w70],[w5,w0,w542,w101,w70],[w541,w5,w543,w0,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 359 [13892386093908653826,13164282083445229434,13382925041650158790,13381192349045909448,11212673806663973945,3941509954214263932,8970081881609215643,13143692340147035035,16624977034889370424,2445989757947472309,16078398362266497567,18154536909792722113,16077272230982180641,12682945787441639903,13166752464732860905,4681429982558353350,13308954668818744335,8965316020204371048,3310430361626573960,8953206580961049632,206917553304116843,5412881862978160581,7161253105411155486,16268662245940939550,13107923590508112049,13252037507956651494,17714630817650638310,16624432205868662829,17586464314553745649,13165347613341507392,12819691956580431030,13022638502943886132,13021226936145851577,11177454193949435368,17032081757196655646,12937547102706840427,13746870761105930681,1085638809434373830,13676250968655050417,13965034300017786308,2189845347532224449,16588479386777074908,2169712894978155697,14827621611827150044,4019665792616673495,59135345843]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w5,w543,w0,w101,w70],[w544,w5,w0,w14,w101,w70],[w545,w5,w0,w14,w101,w70],[w5,w546,w14,w101,w70],[w425,w5,w0,w177,w14,w70],[w123,w441,w5,w0,w14,w70],[w425,w123,w5,w0,w14,w196,w176],[w123,w5,w0,w177,w14,w130],[w123,w5,w0,w449,w14,w130],[w123,w547,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 294) (nx := stop_x_5) (decHints stop_P 148 [13608835172040121995,13310585833909902524,971734351602207588,5659700418366410059,13382036615317080003,10055249256732199785,7389118073368439659,13382930841919075507,13165821287903822280,7053963810858713542,13122958098589080606,14260118376231411300,13681864997366378977,15755781486422963402,15626007160190319288,13816956678495662013,982653358006]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))) ++ ((stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21)) ++ ((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ stop_d_6_25))))) ++ ((((stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28)) ++ (stop_d_6_29 ++ (stop_d_6_30 ++ stop_d_6_31))) ++ ((stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34)) ++ ((stop_d_6_35 ++ stop_d_6_36) ++ (stop_d_6_37 ++ stop_d_6_38)))) ++ (((stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41)) ++ (stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44))) ++ ((stop_d_6_45 ++ (stop_d_6_46 ++ stop_d_6_47)) ++ ((stop_d_6_48 ++ stop_d_6_49) ++ (stop_d_6_50 ++ stop_d_6_51))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))) (LevelN_append (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21)) (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 stop_l_6_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28)) (LevelN_append stop_l_6_29 (LevelN_append stop_l_6_30 stop_l_6_31))) (LevelN_append (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34)) (LevelN_append (LevelN_append stop_l_6_35 stop_l_6_36) (LevelN_append stop_l_6_37 stop_l_6_38)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41)) (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44))) (LevelN_append (LevelN_append stop_l_6_45 (LevelN_append stop_l_6_46 stop_l_6_47)) (LevelN_append (LevelN_append stop_l_6_48 stop_l_6_49) (LevelN_append stop_l_6_50 stop_l_6_51))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1212 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w5,w0,w122,w3,w27,w70],[w5,w0,w548,w14,w27,w42,w70],[w5,w0,w548,w14,w42,w70],[w5,w0,w3,w14,w27,w549,w70],[w5,w0,w548,w14,w27,w65,w70],[w5,w0,w548,w14,w27,w549,w70],[w257,w5,w2,w3,w14,w27,w70],[w5,w0,w3,w14,w550,w42,w70],[w258,w5,w2,w3,w14,w27,w70],[w258,w5,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 399 [1979080771668702185,12732435568511856823,11581582016709898999,273535947161909735,12914973212706146608,12951716679898575538,5425492357346442685,12923976541468145587,914234023792170421,5418678282216148144,193693417797274419,576701764622887694,11190078047315603976,649363439597869853,237286958172463881,3582362210590372323,3524448428674997040,2163047457141493305,6176039933912484731,4268902894246299061,410077168999084979,6570805421835531083,16192614444702586203,1508706643582510000,795812544848284400,16400380369930573056,4374314906537377202,12766318117365103792,4373904588998422704,13237961936027409288,414859462147552183,13096678270644782511,2185117688030522096,17428963798101818235,17478249910866784421,12818808666075321210,3521876170686642103,35554596939308624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w73,w28,w5,w2,w14,w27,w70],[w73,w28,w5,w14,w27,w70],[w28,w5,w25,w2,w3,w27,w70],[w259,w28,w5,w2,w3,w27,w70],[w28,w5,w3,w14,w27,w125,w70],[w126,w28,w5,w2,w3,w14,w27,w70],[w126,w28,w5,w3,w14,w27,w70],[w28,w13,w34,w14,w27,w70],[w28,w3,w13,w14,w27,w39,w70],[w28,w0,w13,w14,w27,w42,w70],[w28,w0,w13,w14,w42,w70],[w4,w28,w3,w14,w27,w39,w70],[w28,w5,w3,w14,w27,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 357 [17708400555769995488,18137627031617466458,17711473969475207861,11284996592922025173,7726196446762612704,5401470290525711292,13487070026052677600,13238834456733273026,796710489001355198,13509526794599643918,911686228422384827,8876044061974969100,16192322320129003019,885885065255198241,12746290016619377164,13020811101985528884,14722087323078244020,6898416172779975861,7726834677462050557,14066062029151755371,1009768712589659851,16153019893202030239,14853820854116040771,13898738735382347196,3369299233468255782,3886623031984897038,13550816388511420642,14186386294128517181,15347073331606341117,2995421664716960482,7907315701818064958,12745234287256535552,2657194423847169538,15836312833032874846,17018753513946859190,9042451967406957292,12746290003903046331,13989129487365401396,13485379148850705861,95626059]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w28,w5,w3,w14,w39,w42,w70],[w264,w5,w0,w3,w14,w27,w70],[w264,w5,w0,w3,w14,w42,w70],[w5,w0,w2,w3,w265,w27,w70],[w5,w0,w122,w2,w3,w27,w70],[w73,w19,w5,w0,w14,w27,w70],[w19,w5,w0,w25,w3,w27,w70],[w259,w19,w5,w0,w3,w27,w70],[w5,w122,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 454 [14451418861751121603,2543209112870407979,6571792248594608867,12948098978390477147,5439431030141078323,3525387064977329691,6845527900279299035,5406258006256005124,2163332234899829507,4448637996623603379,3151127835482774491,10308179197848990507,12746149031075065348,15873863799450763830,13887140871250438507,1156082854128193168,12948046502972943105,14288597121433187249,14172828786416141260,651781393974242972,13237125712281057548,13240221923122067863,800298714361022398,1058393376177764279,11584589469741923183,7782901856539246794,17438196202670109408,770303601887871064,12721748665451462796,13743237696417548750,14895883060665564858,8879822751182928568,13527602382090472251,12739171262844810418,13889700174079966896,13742659185612927920,13892403873289652151,12804773550916415920,12817442110956613856,14755564016250261694,13988374775668196291,12829572312370716864,10428501907965002932,10643053807669034640,5614717652392341513,8863099989869485947,899397742566768763,920699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w5,w122,w2,w3,w27,w70],[w19,w24,w2,w3,w14,w27,w70],[w73,w19,w5,w2,w14,w27,w70],[w73,w19,w5,w14,w27,w70],[w19,w5,w25,w2,w3,w14,w27,w70],[w19,w5,w25,w2,w3,w27,w70],[w259,w19,w5,w2,w3,w27,w70],[w19,w5,w3,w14,w27,w125,w70],[w126,w19,w5,w3,w14,w27,w70],[w18,w19,w5,w2,w14,w27,w70],[w19,w5,w2,w3,w215,w14,w27,w70],[w19,w5,w2,w3,w14,w77,w70],[w123,w19,w5,w2,w3,w14,w70],[w5,w80,w2,w3,w13,w14,w27,w70],[w5,w80,w2,w3,w13,w27,w70],[w132,w5,w2,w3,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 453 [4508154456186532585,13031093725910067468,13031082885291640755,8001892881302794439,16994045887681129472,1584923887711030412,10428379131424738316,6453793760353155854,34757059266592773,1010978611674221580,16937035400732515563,16966452258709816768,13456398064846609899,4470588778121967822,14318850553590898796,9081164186959398582,13455559623554039631,6898561956209687498,8895658146521467573,8884800460288145787,13221296626476989230,13741837889484599783,12388123802891892663,4273260241030474636,5578811280671435534,14757207509812583947,14756816806910562027,17361010678349346492,16624689744251604741,16999814253823049392,7740313626202663916,15489725262642539499,13164109656103906540,12817446539168376758,8863338812730226620,868074285849620492,16558835222339943212,17011767938484585153,17072033535229711852,14468030816821611605,13746884673173245646,17035828055577259718,1653043966423253733,1057032047785966677,2957752596950892412,17382539340617071538,15195843380068945392,15697815229127855392,15262932043367166931,4268636102338212048,15691618453755339698,13453163844321997280,827282505501850938,3447223053394493]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w73,w5,w0,w13,w14,w27,w70],[w5,w0,w25,w3,w13,w27,w70],[w126,w5,w0,w3,w13,w14,w27,w70],[w5,w0,w133,w3,w13,w14,w27,w70],[w5,w0,w2,w3,w13,w14,w77,w70],[w123,w5,w0,w2,w3,w13,w14,w70],[w5,w0,w2,w3,w188,w14,w27,w70],[w4,w5,w80,w2,w3,w14,w27,w70],[w4,w5,w80,w2,w3,w27,w70],[w4,w132,w5,w2,w3,w14,w27,w70],[w4,w73,w5,w0,w14,w27,w70],[w4,w5,w0,w25,w3,w27,w70],[w126,w4,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w133,w3,w14,w27,w70],[w4,w5,w0,w2,w3,w14,w77,w70],[w123,w4,w5,w0,w2,w3,w14,w70],[w15,w0,w2,w3,w14,w27,w65,w70],[w15,w5,w80,w2,w3,w27,w70],[w73,w15,w5,w0,w2,w14,w27,w70],[w73,w15,w5,w0,w14,w27,w70],[w259,w15,w5,w0,w2,w3,w27,w70],[w15,w5,w0,w3,w14,w27,w125,w70],[w126,w15,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 515 [187967051609971659,13380214143117372619,14677477621698207225,17795709005425483269,12734774611404715119,2160196867322845961,10019993895589061169,13478071966489055627,3124419707096476459,12347827338953321323,2565867676050819915,4591059797343453243,4261702444609465410,15835801840766072500,6396423137731041222,6324975645830596788,12995897797779930539,11049522055520058056,10039698027219532779,2743219235434127276,13527443940637194162,14538658507025084828,4231891874661409721,8944378468416378268,11244658810902367612,15049281486670728462,13326760158699841984,842208456072101920,13878858238070419627,13836257290627100681,804784910060024297,3124496154365770683,2489270734294854475,1264257137934863915,10055178469541395243,14344492493926412857,8953808198274565446,17855276550176087147,8979311658928534541,17854158686104700060,13385996051469337613,837983942507952840,8879703233959519980,3637707261222796155,13236273666468314027,2158546640785432759,13031079625750486945,18163544769385331643,13892403843376906184,1287760869026986768,13478059990325066683,12691390844465802103,12730841343194082059,13527353666285211147,12691671222308642299,16936748985584638683,13741532432476998411,8194037966837631220,18152938860271307531,56355189939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w15,w5,w0,w2,w3,w27,w266,w70],[w15,w80,w2,w3,w27,w70],[w73,w15,w0,w2,w14,w27,w70],[w259,w15,w0,w2,w3,w27,w70],[w15,w0,w2,w3,w14,w27,w125,w70],[w126,w15,w0,w2,w3,w14,w27,w70],[w5,w80,w2,w3,w23,w27,w70],[w270,w5,w2,w3,w14,w27,w70],[w73,w5,w0,w14,w23,w27,w70],[w5,w0,w25,w3,w23,w27,w70],[w269,w5,w0,w2,w14,w27,w70],[w5,w271,w2,w3,w14,w27,w70],[w5,w0,w2,w22,w14,w27,w70],[w16,w5,w80,w2,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 503 [16069439343405304587,13238247201239577121,4502230630987248560,12732557813410912181,12733840774403698871,12979900924140433591,5431937039234714411,3149338558809718284,13890421492698297019,8893337660521719488,52790558570979360,12619345314787081147,12732215834313592620,12619288125516144823,875863131747901629,10316813402974784379,881645650984613405,5917154542331671730,8908715931321715692,15128915742589668107,8866315677603696825,946331014866340876,1953219850733873906,17361573156183821179,807467024055929611,4308901455542881099,3187170965066550027,2453066771054922555,2158045702927420171,14720942386513177554,8227166899659279308,2317994515951790519,17449994738540224544,946282717367100138,15171549688356810992,800263557158256887,12732433378044864286,5416471227008070320,16332879783556500235,135302744836261312,53142424397024779,17344981405250030347,13117608142611145245,14721084366080730292,10430540185489944809,76626113089702670,2011121935425728747,14728095375371737867,14720859854433172540,11295231313945080041,8865247980627364622,1948681032688514737,4340568873778940699,8897718460860795852,12732251240474021387,6128045270585249568,5551544211915803596,14174150954020093730,877436546252]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w16,w73,w5,w0,w2,w14,w27,w70],[w16,w73,w5,w0,w14,w27,w70],[w16,w5,w0,w25,w2,w3,w27,w70],[w16,w5,w0,w25,w3,w27,w70],[w16,w18,w5,w0,w2,w27,w70],[w5,w272,w2,w3,w14,w27,w70],[w30,w24,w0,w2,w3,w14,w27,w70],[w24,w5,w80,w2,w3,w27,w70],[w73,w24,w5,w0,w14,w27,w70],[w126,w24,w5,w0,w3,w14,w27,w70],[w24,w80,w2,w3,w27,w70],[w73,w24,w0,w2,w14,w27,w70],[w259,w24,w0,w2,w3,w27,w70],[w126,w24,w0,w2,w3,w14,w27,w70],[w5,w80,w2,w3,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 471 [2860273521001200507,555851163337956336,2306053161434725243,17333232428980904092,16150155045984993984,1018712775134031648,13238259326022286717,3166795461796346806,13236326413890358135,12732012456122714992,11580074831981490864,3110710858648435211,13207666218055179178,13238243932669387442,1303536436106473696,6920626080788253451,12737500030437837643,13236678198163648691,10931282121162014919,3593797648806287289,13239081790715164597,12734015223360109495,1962227585487967152,8915855244196018955,833382911527594802,3151308137667729337,15542450924542692683,13766725588131494836,12835470919265730756,18139286410873256889,13524320412971520797,12731037934756625338,6678095514939996939,13464315635198573499,13784181125398885987,809399647519092916,1962192279810280251,16696386793845698171,827267579655691760,12860885783988079483,17938071179924861419,13020675885777161291,14173039978530126635,13525008399740903616,10140905266199858731,16983496114069879739,6678095515071175712,827287991210454445,1953170305867189115,2720376144736754443,5425466188366816706,12743517746348225292,8934080858648477379,752395]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w5,w80,w2,w3,w27,w65,w70],[w273,w5,w2,w3,w14,w27,w70],[w73,w5,w0,w14,w27,w65,w70],[w5,w0,w25,w3,w14,w27,w65,w70],[w5,w0,w25,w3,w27,w65,w70],[w259,w5,w0,w3,w27,w65,w70],[w126,w5,w0,w3,w14,w65,w70],[w5,w0,w133,w3,w14,w27,w65,w70],[w5,w0,w2,w3,w14,w27,w130,w70],[w5,w0,w2,w3,w14,w27,w196,w70],[w30,w5,w80,w2,w3,w14,w27,w70],[w30,w5,w80,w2,w3,w27,w70],[w30,w73,w5,w0,w14,w27,w70],[w30,w5,w0,w25,w3,w14,w27,w70],[w30,w5,w0,w25,w3,w27,w70],[w30,w259,w5,w0,w3,w27,w70],[w30,w5,w0,w133,w3,w14,w27,w70],[w30,w18,w5,w0,w2,w14,w27,w70],[w132,w275,w5,w2,w3,w14,w27,w70],[w73,w275,w5,w0,w2,w14,w27,w70],[w73,w275,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 511 [6561246248669528547,16911926118942683995,2158256885782675392,13092873634893216755,6573764501730114229,12948891176514835803,11492038270782290751,13093571391335609136,18090655224828440814,6677690419182894059,12852318322284063595,6627804302455541254,16977546033871335903,3148784784561786546,10113998574345981696,13216935036591714396,7137725319202212720,8486870756822346507,12352014077859162955,6677206700895706972,6633346735934943974,13935479410215923942,4340375049170479893,13672847919604816668,14250587551154625343,18107917685182172725,5434713680480300027,15806327646368948043,6580705025226127611,2032282258175409243,13068476028195970552,7214186318259788122,7746929510078071199,141776186328197968,12912861643092260943,6175467714149223987,12914832780581287349,3719968957165024693,12712542115502339507,6632588528270904841,14780549846236334272,12338161483336330767,826158792762920875,5425661072686122763,843331977119263499,12300955397312131767,18186462580309694970,7357663471954476319,14317237108397008411,3342167644022660116,6349062053006421603,5452552221111571244,16077386044966296863,2159969275174734913,12251973085049569236,770321153579200736,13883763950255604495,11285110399175344136]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w275,w5,w0,w25,w2,w3,w27,w70],[w275,w5,w0,w25,w3,w27,w70],[w259,w275,w5,w0,w2,w3,w27,w70],[w259,w275,w5,w0,w3,w27,w70],[w275,w5,w0,w3,w14,w27,w125,w70],[w126,w275,w5,w0,w3,w14,w27,w70],[w5,w217,w2,w3,w14,w27,w70],[w5,w0,w2,w134,w14,w27,w70],[w132,w230,w5,w2,w3,w14,w27,w70],[w73,w230,w5,w0,w14,w27,w70],[w230,w5,w0,w25,w3,w27,w70],[w259,w230,w5,w0,w3,w27,w70],[w126,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w133,w3,w14,w27],[w73,w5,w0,w34,w14,w27,w70],[w5,w0,w2,w3,w164,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 500 [12309496635515538956,12877774471562005515,11944877422751692984,6179196573816851468,911322016420248229,16411596161690872846,14753990170113752144,14275316124691992764,13899175847161545669,16551788331151772357,14822850766221467456,4274960255919922674,4255427486793773285,16939478523317564716,13605013557095623547,13899774948572658894,16555403776957526208,13837245833421375152,5027185631157940713,6677805934698677700,2158857927049469868,4925888438103465077,6447760058779138908,17626901081032184757,13098090912113144407,13240560210495785638,12347950036193912270,14615799942183325532,11261798329614359557,8838044940107491996,13310588061940931627,911350784681358002,11912560172570749452,16411596161756477626,14249584812825001040,14249682841285463036,13962867128033156602,6677901515228470369,9816506041660874300,6627947176978758325,5964221721601959259,14606798418214607916,14251274630782436693,13164233665277743296,12883401865069214502,307004205622626748,14317473221658550306,16072835462871523336,3004512631555763025,827443576939590299,8867067262520781691,827268062562225275,2860005338008499122,1259630559230865937,16954677459645361019,2453189716356123563,12632588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w276,w5,w0,w2,w3,w27,w70],[w69,w5,w2,w3,w14,w27,w70],[w132,w5,w2,w3,w14,w27,w70],[w5,w80,w289,w2,w14,w27,w70],[w5,w80,w2,w3,w279,w14,w27,w70],[w5,w80,w3,w279,w14,w27,w70],[w73,w5,w80,w2,w3,w14,w27,w70],[w73,w5,w80,w2,w14,w27,w70],[w73,w5,w80,w3,w14,w27,w70],[w73,w5,w80,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 468 [1962226981269080843,5899692469809519371,13889700350408122558,5899485379205968048,14716704530900497948,16978205435939304626,8884795277670174029,10600901437025362399,2160003039037857109,5614623270599237382,6144631672749915115,13390561605014485868,13348198340772878807,3331286661936550064,2734506456455514914,816641693385956219,3148827587792646667,11324522040225637051,12745885664324206818,14829714830246261287,12878935606047078671,11365883841735102251,7826336010310644381,13487753257896577915,15171655980224228274,16352836508222164521,14180623228461591475,13487070026052916180,8866192914916824018,13485641136336515298,7786175563503024930,13237980183407939810,16121674033256333831,13943068636340081697,12709685867279141064,3366829809990368958,13541123354403693023,15456325462545752543,13911526525182798279,16289021914792904905,12804211045358004720,17429495748940317899,3148627136129178870,16078678558523555003,2409952616784207985,2159425596023622642,13487070027939693127,3011151003062643634,16079664722792800187,8205415065369425777,11241581277342014969,3363955901948698780,17708009956423447007,13989862429628857671,2382329007292193833,13479540711355019743,22126751508972188]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w5,w80,w25,w2,w3,w27,w70],[w5,w80,w2,w3,w280,w27,w70],[w259,w5,w80,w2,w3,w27,w70],[w281,w5,w80,w2,w3,w27,w70],[w5,w80,w2,w3,w14,w27,w125,w70],[w5,w80,w3,w14,w27,w125,w70],[w126,w5,w80,w2,w3,w14,w27,w70],[w126,w5,w80,w3,w14,w27,w70],[w5,w80,w2,w232,w27,w70],[w5,w80,w2,w3,w17,w27,w70],[w18,w5,w80,w2,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 488 [12948103674745260923,13889700144065065904,12732346708444374960,12909488873635557808,13815841943537268666,903525465054903226,2458414592972012300,858792300321115003,13430260955446427403,1084009393297862839,5413469547063718079,14173027437309636787,13238243903459602620,17441046216954065120,13602366979461286896,12736393192668450992,7042488966285698256,5416919697541450571,12734345189813636171,8897732005856786352,12913992469082009842,12736393196963153239,15428764695053188791,868275240211098603,2158176257665475039,5425564309568605480,13237066525200139243,15327082758177601456,11093692738326695472,15331593763932687179,13020386742551442636,3798140553220370878,17847959626262623052,9209093907698115101,4594600343434398198,1966749555021265723,3870196595070540619,3696412908539903980,13021738168640877387,6570246850669231316,13236273599285517131,13821482058388791479,816873332190470340,827267579654114171,17849878443932191611,18431438237462136861,5439920906334595101,12685244921792891916,12731882514314043616,12733031504050630843,12734966374441472544,14755116997405683889,12732996330589304764,12837431284224537947,1707910683325245367,12932969285261858738,1018060562497217879,2861960424251769357,13892721742647861458,247119030848800]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w5,w80,w2,w3,w14,w27,w42,w70],[w5,w80,w2,w3,w14,w42,w70],[w61,w5,w80,w2,w3,w14,w70],[w5,w80,w2,w3,w27,w266,w70],[w286,w5,w80,w2,w3,w27,w70],[w69,w5,w2,w3,w27,w70],[w5,w80,w289,w2,w27,w70],[w5,w80,w2,w3,w279,w27,w70],[w5,w80,w3,w279,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 451 [14695473836354943922,12950983846253421761,946005523784249527,15830921398004199650,15123707248699093200,13479591631274499872,2174973784235002956,3148784885835707149,6570244080365851323,5457038640591810611,4166774529790294859,5457033567430058571,5425471638566147249,13029108012272630706,13511325595458478304,868288859093389488,2157975334166416651,1953167074183033783,860452176974892267,13068545356800766475,12948750204889511856,8884330362406914919,13885524906621995851,3723123121400635582,13890013569437383611,15696406874704526256,1025446683291104964,15759058733513927757,16135227713190618420,17334882697473347201,10511308265046141724,5824117549082862899,940441058885313150,14487813557235938018,16109649710429557224,1092336837439729025,2367400939854296777,16135178639733034492,1120529175295997073,10136211402239037113,16950859107532345259,16963122451244286431,12325832658401358066,7848521718932679659,10104598391786609899,16302253445267385173,18066946434395067345,15263229364268711168,7865750317167688947,13983020613984296044,7349516940320973023,14894486775049346987,277737507727335096]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w73,w5,w80,w2,w3,w27,w70],[w73,w5,w80,w2,w27,w70],[w73,w5,w80,w3,w27,w70],[w73,w5,w80,w27,w70],[w5,w80,w2,w3,w27,w125,w70],[w5,w80,w3,w27,w125,w70],[w126,w5,w80,w2,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 381 [14322485724916182172,14099482075156587449,13895507470184793431,16099414895407933129,1091778529659895953,18226334785112297151,1039342419401571436,10118477840596602283,7826249466193542252,18379027818058914924,10118599268969020656,13896624869835971692,14985760680626481353,14468035671454562753,18067194721034369721,14896157974025980189,13315649766516443337,4261447270023154122,15528248928813629666,14181831761053798339,13990932278739060678,17356608183699646921,18163284413861633094,3009139155790466556,14023135852615025308,17712391239496801319,17370117667816606237,11276059270288360044,18378959856108076046,11664178934695501040,16365501669248340211,13971011562573460383,3242225986704389830,10511239813122621107,16423424004482580148,7790764522033069744,14982187533407873827,2176845374628817720,3595478766388579692,13898967435867971454,17784352501622513142,3683482253524965917,3725518465884108927,16945567388738990907,12352366754976322995,12912824946437502387,16139963917011910602,12746180852081933457,24481804773]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w126,w5,w80,w3,w27,w70],[w5,w80,w2,w3,w27,w42,w70],[w5,w80,w2,w3,w42,w70],[w61,w5,w80,w2,w3,w70],[w73,w5,w0,w14,w238,w27,w70],[w73,w132,w5,w0,w14,w27,w70],[w132,w5,w289,w2,w14,w27,w70],[w132,w5,w3,w279,w14,w27,w70],[w73,w132,w5,w2,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 410 [16139859063347559219,12936576719593458849,8150944197904315365,2187357708600947708,3595474370188672483,4594511703204649774,12387746687581662123,3870210156757978539,13901120266684326827,2158256719682297087,5524621470014813146,12890185272053904591,13066549675819152821,1012503073027904309,15761104257078468818,3517559600594407632,12923978340849824547,16072517402887982373,7786067404939534497,2369770180153384316,13092476316407716699,12890178448566377141,4493222492682481205,7785998134519467315,2716302086471879949,13475468806402286171,11250760436635806507,3148785368747602402,3148615010648568507,3148264661152688910,12878935606047813152,12817979074177577515,2354130171959896878,14115109104859025410,12837431239584196808,12361514066637427227,4405113079611785760,2171403433952199650,14895872159551462331,153258155779214008,14893614984485535931,13742955040274000329,13527352230223224315,14895883060665564858,2744]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w73,w132,w5,w3,w14,w27,w70],[w73,w132,w5,w14,w27,w70],[w132,w5,w25,w2,w3,w27,w70],[w259,w132,w5,w2,w3,w27,w70],[w132,w5,w3,w14,w27,w125,w70],[w126,w132,w5,w3,w14,w27,w70],[w132,w5,w133,w3,w14,w27,w70],[w332,w132,w5,w3,w14,w27,w70],[w132,w5,w2,w3,w14,w42,w70],[w61,w132,w5,w2,w3,w14,w70],[w132,w5,w2,w3,w14,w77,w70],[w123,w132,w5,w2,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 468 [13957133443136729617,11258471448987550916,10127502834490994914,16139812733170922466,12838549672197628849,12838549649277892859,14467470509592727499,1052751746438400950,2502642064578818747,14718290788067540411,12878935606042425544,18066412782623882539,12950012900902927271,16789050733926528947,795743005411511163,12817169685661055867,13892403843377577648,827270400918466736,800264055155321611,16943117994371517211,13020535702340480242,2011717261709982916,5425794437426662171,13742366888253254635,13313982721768599985,12805088079961436350,5470883015939112625,13899433106910274318,5814341460916561076,895209428003142414,1953291805607978252,6325236135851936844,2003128895064987004,13380721626792135694,13741820297667727038,13891008632449666142,5405822339365520720,2099323162072252491,14608185028349414219,1995853156864632775,5425468025435081746,8956290649736856188,2462959926851712176,2157906066281286475,5407816532744059707,5425445939892849678,1048306401874312277,13021678251577302908,5457505918582568276,13454438761202300206,14106976954360728660,6128286921743291340,13172009432990355115,211953829142362]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w73,w5,w0,w14,w27,w39,w70],[w5,w0,w25,w3,w27,w39,w70],[w126,w5,w0,w3,w14,w39,w70],[w73,w5,w0,w2,w14,w27,w70],[w73,w5,w0,w14,w27,w70],[w5,w0,w289,w25,w2,w27,w70],[w5,w0,w289,w25,w27,w70],[w259,w5,w0,w289,w2,w27,w70],[w5,w0,w289,w14,w27,w125,w70],[w126,w5,w0,w289,w14,w27,w70],[w5,w0,w289,w133,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 461 [1061080152092947052,6633441468242173036,12892657416158281195,2382381918644529962,10136349464269337275,16999764693208501483,8866315785740172107,3967243614496181003,13486956777341417399,12270915126148418347,13672847988324293388,18104104757029034815,18107649420785136867,14627733120722619187,6682140141477198715,12749331871539716236,13455553504545524987,13316784346184465086,13475028616394595338,11199497264130929191,144679147353709420,14005075264951140539,12892436150396002537,3148784886042782510,13387716023152132795,10113974443981335339,13240226369351252914,12763970709193931703,14895858871409753786,11670483266682170040,12767189403829054300,3148784885832553138,71542407924493243,13485944357137825419,16945011038802879019,16981925940184088242,16959618918508178572,17200533267253291868,16945691893376136897,13316786421496983851,12826287069398845642,13741240107094423228,6677638521793301182,13455266474852461404,18220076138449002174,10098315477941791737,16773035861673675842,14487957924325901760,14320521836901611720,13673686112502460608,14608191539432180410,30456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w332,w5,w0,w289,w14,w27,w70],[w5,w0,w289,w2,w14,w77,w70],[w123,w5,w0,w289,w2,w14,w70],[w73,w5,w0,w279,w14,w27,w70],[w5,w0,w25,w3,w279,w27,w70],[w259,w5,w0,w3,w279,w27,w70],[w5,w0,w2,w3,w294,w27,w70],[w295,w5,w0,w2,w3,w27,w70],[w18,w5,w0,w279,w14,w27,w70],[w5,w0,w3,w294,w279,w27,w70],[w5,w0,w3,w294,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 448 [16945810006537362667,13743506887586787553,16354196144411692730,16974340842331069532,13595114293133315307,15620525161168244364,10444666464265437151,8983462520726014223,14321340622173936780,14612151954444961463,4939477896567572666,7740314108548849548,14393762489626799787,10120141553071820279,12370140200877075340,10055318661274315644,8037988051335293868,12880297801896209223,14252691814124489659,16999813119568711176,2157957800613886875,11208504733971757836,13487914453127961484,13524940504999248610,14982274272095616699,12161050222045936572,12745817232625946298,12865759588912341691,14289054524594187054,13238254932583498696,12736399337985206206,13526477590293102263,3169159729859244722,13454252627080214395,13238244014006647486,12732714844432681915,12803929113068024752,2453911951412787120,17504120741842111692,14108869759334419485,8914632248235076803,1017849662685689627,13484340768673938208,7262536473540434807,3149757091534882351,12865759451422974699,11173074003096708059,13452729462835622367,13454725690302249657,13099316681780670951,13218547721509447114,4479742913330183025,16816959978]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w295,w5,w0,w3,w279,w27,w70],[w5,w0,w3,w14,w27,w290,w70],[w291,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w297,w14,w27,w70],[w551,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w279,w14,w77,w70],[w123,w5,w0,w3,w279,w14,w70],[w73,w5,w0,w25,w3,w27,w70],[w259,w73,w5,w0,w3,w27,w70],[w73,w5,w0,w25,w2,w14,w27,w70],[w73,w5,w0,w25,w2,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 452 [3364795555948778466,13970055172518075438,12953417707262009888,14897825991782742217,18130169366080873972,8194294518631865243,10158868398341880603,61883962665675820,8192531352610659291,13455572196200812283,5497955191238604239,5547198869656103931,14323356429702230239,12969028996242246690,10088837412018883676,11181571371761941821,1977618680082373420,14535857903568271131,11194994147105356472,12745672618692811755,13315382404550866809,10114060993089355454,1052554698440916459,16103882769502612364,16093347186055104320,15053497069029868912,7131390399147063987,12162454345651117979,6272943418476235882,17685881529813470427,13329418612669896461,8970060686450011023,14467566902349152479,13243602935751961272,7689521066858236362,3218715686264814140,12829483734846384940,13189842026545000626,14602557538638805950,14677999931905223606,3011697091990501045,7740486798201818811,12833988436947594171,16191023275331954609,7261146403070677280,13970846789645646955,13165115228453480117,14395389432217121318,13487075508696364983,16946687777996577979,13526482022667369343,14250211375379235515,17820496247823007416,14896428426685574071,11788858478264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w73,w5,w0,w25,w14,w27,w70],[w73,w5,w0,w25,w27,w70],[w73,w5,w0,w14,w280,w27,w70],[w259,w73,w5,w0,w2,w14,w27,w70],[w259,w73,w5,w0,w2,w27,w70],[w259,w73,w5,w0,w14,w27,w70],[w259,w73,w5,w0,w27,w70],[w73,w281,w5,w0,w14,w27,w70],[w73,w5,w0,w14,w27,w125,w70],[w126,w73,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 482 [13532032817222628027,175565033410620535,13487070044055347292,2160526813980441500,12748477448201354134,13523671469173832634,15832628467228195755,13741023108318802154,14319119610303724478,18137903037601466038,17711456355558878133,17711168345553746731,16112959572991071261,14554430905456904545,16986429611904330683,13315938766561192891,14607920032225557211,13509526896074685112,14250157840541033138,15140523478041358888,10099536204790406946,14896700061843634370,11339161104614628281,14390916926295422575,18000525352462174965,2720471205421247415,3962814422933693163,16973200086134418347,13509399988843752332,860436027746402823,13992950858731078176,13990352762750897960,10316531965576591286,17449417493929378349,1092882112432956091,8500195480755670060,12622677020680631986,17450817295353043195,2937047529337691323,16999714370315795471,14318850553591285426,15142069431203290918,1048314432025441735,9073397220252758620,2520922854099959199,2160526814642383793,18067240749740309331,14678092840794000669,2160526874121915320,7740382276436605910,14895039628348124012,10511373071807930037,16135195785061068475,12334547934195163601,11235228638711090411,12830388111628939372,18066412825789313579,14325894474535550237,17762103868552631798,1129255529016445213,11219187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w73,w5,w0,w133,w14,w27,w70],[w73,w332,w5,w0,w14,w27,w70],[w73,w5,w0,w2,w215,w14,w27,w70],[w253,w73,w5,w0,w2,w14,w27,w70],[w73,w5,w0,w2,w14,w77,w70],[w123,w73,w5,w0,w2,w14,w70],[w5,w0,w3,w14,w27,w124,w70],[w285,w5,w0,w3,w14,w27,w70],[w552,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w76,w14,w27,w70],[w73,w5,w0,w14,w17,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 467 [13889313024585198700,10127570821024696006,6668859477907548352,13315114166814518962,12370034659087335102,16108438720489450380,868186872377423057,3367487181314284779,13173556383232414175,17200875142033357502,13387458660322888400,16644195211114237630,13905914690831891356,3364924407638920204,10092140338468213165,11276041708971802820,17514408436767133324,14540373621972306992,2160277336505303272,3528796392934640796,12902585277285076876,868150951839057642,10136949288850074524,13387454290091289484,1129184887312142570,15122960742686137852,17783530452889025204,1039272356925407517,13816116514221317964,13815284162028162748,8948933632802668477,12808151265263466348,11507474161324249023,12950544630470818811,16339604492789709247,13166504268424675248,14607912160416151990,11190439000681499892,18099293571715431419,11172933263795883852,1953288701886436276,13242493571132538295,14318837509507365302,12747379138772973512,2157477967235170793,13172103970789551121,14658210238095535452,11271643226337668331,3214563647756725404,7821642714628004716,13670525764699080603,2159423011659038655,8914799764159888541,842738288010441255,2484978929785090562,2157754856635396575,3148785501901357229,13260664058555]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w73,w18,w5,w0,w14,w27,w70],[w73,w5,w0,w14,w27,w42,w70],[w73,w5,w0,w14,w42,w70],[w73,w61,w5,w0,w14,w70],[w73,w553,w5,w0,w14,w27,w70],[w73,w5,w0,w3,w14,w77,w70],[w123,w73,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 472 [13239205361114838971,8984730445556878124,13158194743633621426,3323704563706025033,16153201005456177920,13484545989391807009,3155839306021186989,11230586158349785899,12745337423312886747,13878894613113105158,6700441090222062005,16945271250534706091,1080911957213295291,10131934907530201779,2450839828342354075,13484388319865379787,11212796553059867435,144678597600971192,482056250314043579,729006385104417387,12869918507489443618,3148784885909580841,12717773840453317307,12838548718439377337,11180661126700591547,2158044163821253275,196753345295286525,17468191947963284411,2382160579255197456,13487074455245271519,13380979212480526770,14035954964739788377,2864460454583536050,12747926594160597995,13524874890229901754,16702102552983923467,5677003142758497345,12902668740271443084,2159414177599834061,14396260400443997341,14468028272941390551,16702102552984406215,13243634907439679936,14533977582939615481,14970826289299638471,13820069305690853303,5174574166090365369,12342883012222969212,11275936136610343595,15548618078175575676,14607366807095921370,12501078806587099591,2089585788]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w73,w5,w156,w0,w14,w27,w70],[w73,w156,w0,w14,w27,w70],[w73,w5,w0,w353,w14,w27,w70],[w554,w73,w5,w0,w14,w27,w70],[w137,w73,w5,w0,w14,w27,w70],[w73,w5,w0,w14,w282,w27,w70],[w283,w73,w5,w0,w14,w27,w70],[w73,w5,w0,w284,w14,w27,w70],[w73,w5,w0,w14,w27,w124,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 460 [8864984031384158363,6638343699798125691,6700436103463618240,14005170630412754172,2369420874770943673,12348022158937420380,11285013911031282780,13170427338786892908,11203754254793385673,7817293945605155948,2794138076286053531,7808235406182476987,14539522149223001180,14009615157322760745,3148784885842013222,2162461341664427644,148250316224904123,2160514985620000432,13455546094392881710,13316784346184465086,16275762825796780554,12324857248529231876,13492228957961717952,16977617228421360827,14252679108697558030,12325994979412541993,12878847671157329851,3151318158357358523,13178059843484459675,13526204942060730329,16072990102971464630,3004511020887033825,2502596245989800718,16078416489210081759,10099254729898076385,3010025264427550658,13988354294045391618,1092336425122860585,17357554021725576748,1116184770227894045,13486920929417867964,18170250398913407931,7834975456228867180,2157483374385279008,13527372781527677831,1043915426753478603,14330980742312300140,4104962782342592950,17974393244305703020,7835114425096629372,14852298462362067423,7821745935544523675]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w285,w73,w5,w0,w14,w27,w70],[w552,w73,w5,w0,w14,w27,w70],[w73,w5,w0,w76,w14,w27,w70],[w73,w5,w0,w14,w27,w266,w70],[w286,w73,w5,w0,w14,w27,w70],[w73,w5,w0,w215,w14,w27,w70],[w253,w73,w5,w0,w14,w27,w70],[w73,w5,w0,w14,w77,w70],[w123,w73,w5,w0,w14,w27,w70],[w123,w73,w5,w0,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 493 [17337497119961947035,13524920674697788701,17994618058164516553,13818936736117415453,14605430601494999273,16115882754132326847,3529334222919218081,8961207824633475855,12838550938943490482,13382105133978663355,14535308113414305734,14540372528225434040,14614997494969844199,6631209365564475830,7795697829722916288,13505288802472356764,2160521390847816300,18202313827405229087,14371593099815280508,2792834240661273279,2314887453001183711,2806269396059025887,16077333632468327922,17490785727240939505,13171817850279537456,12879093308652784059,3150228051106868155,13815842430583028599,3529616882894171069,13221365325828897707,18136207886739629819,13518696378514193344,13514192125582617390,764383399009438146,3008654058364994140,2842382359149587214,13900862464206840477,15548898444344674247,1115820660069596330,17854742586892730595,14222240683810107165,11249482773139282649,10132145387568139404,11284948611378754015,16361468098728693388,11254770113851214275,14471695837495585947,2502645414508694197,18206501318234647483,13453113741625043883,1098504048256692474,12902703716514839219,15762540111548959418,13903433079279237336,14396259523484233131,12310531009621248455,8974702624461557628,18075706451798236316,16845935175196741568,12361439772525841074,172127468432268]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w5,w0,w25,w3,w280,w27,w70],[w259,w5,w0,w25,w2,w3,w27,w70],[w259,w5,w0,w25,w3,w27,w70],[w5,w0,w25,w3,w14,w27,w125,w70],[w126,w5,w0,w25,w3,w14,w27,w70],[w298,w5,w25,w2,w3,w27,w70],[w259,w5,w0,w2,w3,w27,w70],[w5,w0,w25,w3,w27,w125,w70],[w126,w5,w0,w25,w3,w27,w70],[w5,w0,w25,w133,w3,w27,w70],[w332,w5,w0,w25,w3,w27,w70],[w5,w0,w25,w2,w3,w77,w70],[w123,w5,w0,w25,w2,w3,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 482 [1043439880993704827,2355579077097672459,5407498563803537163,13236295568156462091,16046854044126789303,8897718113842739124,12735774073850104587,13771429364820020080,5407498288929377035,12733031503781476875,13988374719832895665,12732151898773237952,8884301404741638071,885884355803858870,13170332275842875059,13189759868440801974,11523646067111211440,15132028759314717368,8879826858535272223,13892403848326057963,13743785085587339184,13527419154300914171,4254506621197814796,16194576888779967291,12831088149769798176,4380987264836738862,13742114983208209468,13168787763931067572,3164670903521162422,13456177205682580459,13239103763514046670,13771850150067614896,12388253771730987888,6655383083076935594,2304976506728974835,14609430262446160573,8866597697281900736,6179467308071694538,1012196162604389644,7740327792617418951,7713798972014021419,16072409238414756971,13892690944492359665,16999681415853290163,930921223545367339,868170443042646798,16196833980686094533,14393755856941925552,6128361981983322615,5425445623158279180,10055284580261347526,14175284069477944460,2263917162174083576,12964368862034773695,14042446499175642806,868162339558442951,10064151038988651691,13311164814260415371,57034739019542730]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w5,w0,w3,w14,w27,w555,w70],[w5,w0,w25,w3,w27,w266,w70],[w5,w0,w25,w2,w3,w27,w70],[w5,w0,w25,w556,w3,w27,w70],[w5,w0,w25,w3,w27,w555,w70],[w5,w0,w25,w3,w27,w42,w70],[w5,w0,w25,w3,w42,w70],[w61,w5,w0,w25,w3,w70],[w5,w0,w25,w3,w77,w70],[w123,w5,w0,w25,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 384 [8870819625344021687,14640018399971212059,1040616149914209067,1043229669768357707,12690892080462086378,13218593435104428208,3101588348503555517,12065709508667312907,12735811099240827662,13237118071709163703,12803928073786864563,18140142725272156087,12253251887927339980,8577962061638384396,12948898561565714187,2173962136272811952,13097790098217315164,17633749968376210618,13236281302707821569,16336707280457070512,13165123933632854709,12876096752826115762,13524516048731290404,13165344297516233698,13448567283697366194,16336442484575681320,3110600522951943856,3148784847337743025,12876555211274695355,13021794057384420024,13020670352105268406,13527604611203250360,3110600522952204980,16337850791500112561,2200886535589512377,12273129546441498443,2254978554599852965,17719989078313714879,16136952412034624241,2246918758251148546,13889294899550661551,11725324707584176304,6193006642588525754,2280142924365307404,3759]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w123,w5,w0,w25,w3,w70],[w287,w5,w0,w2,w14,w27,w70],[w5,w0,w2,w268,w14,w27,w70],[w259,w281,w5,w0,w3,w27,w70],[w259,w5,w0,w2,w232,w27,w70],[w259,w18,w5,w0,w2,w27,w70],[w259,w300,w0,w2,w3,w27,w70],[w259,w5,w271,w2,w3,w27,w70],[w5,w0,w25,w3,w27,w70],[w259,w5,w0,w2,w268,w27,w70],[w259,w5,w0,w2,w557,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 423 [907209220442611627,913984038223604254,6531678107499358750,14893652461614129354,16194576888867328537,2157418554565905602,13470793202722867976,14288597121433186481,12731883699742950348,854259746803343542,8866192845796330507,17428661637524992529,5425536492404519355,5408272489409400006,824353069674990540,17472577560463324939,13022077033767460909,5413541997735995319,13221173755026017355,13236326372041865136,14389308349788242119,13890872887800625078,12731892439916266435,8624640366079959223,7713270959136910971,13021713067779296779,796093750059994212,8866245416183348091,874276719616199547,2157888468575587084,14106343609893347788,809273594064096044,2369103075185954795,3364770763830512834,4380987264836944351,13236286857873116220,12347826871287574711,12733676669788875339,11580919269796524210,16192668537976683019,17428766791019722416,2453911401338183867,12860909523875646668,14716704530900497943,13524519753179974731,2453911272489164978,2792813940194397388,4340568873778943839,54839784140]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w259,w5,w0,w3,w27,w125,w70],[w126,w259,w5,w0,w3,w27,w70],[w259,w5,w0,w133,w3,w27,w70],[w259,w332,w5,w0,w3,w27,w70],[w259,w5,w0,w2,w3,w77,w70],[w123,w259,w5,w0,w2,w3,w70],[w259,w5,w0,w3,w77,w70],[w123,w259,w5,w0,w3,w70],[w5,w0,w2,w288,w14,w27,w70],[w5,w0,w2,w3,w14,w301,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 433 [12746509884316666699,5542539485642486270,3314287251061387595,4340498400197430128,6967268852691049451,16939382562148272907,13022161480353336395,6677481773024889652,922195909973642827,14389489824582913221,13888187229169304044,14754017533375852739,7714926474230281664,13167626692883931499,3313746338076081350,14757258919479610512,13820679793480092757,2215412588213955352,12736404934407965793,13604467062331196870,13406173020482655412,13022096478850041316,14466094960315777220,13163135469145869002,5434661934442767540,2039193485643238251,922194811000921164,1066403961585323205,868205700433292107,8983462639840242636,10389237863061373407,16597144291625454652,7055664954179839570,16412214484851899422,2191848802238227634,2045693911940603452,4351536902526774430,14290981298758243900,5421317754512499651,5412829904583249100,16968291665725639628,12736399338145713787,8897732005789679287,8875359821582086832,12355065786617527159,8897719413301292011,8929366454605495227,8866475490882075406,16986217886386977771,13221296863599255483,13236302096854135988,3234577335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w5,w0,w288,w14,w27,w70],[w5,w0,w3,w14,w27,w301,w70],[w5,w0,w3,w14,w301,w70],[w126,w5,w0,w3,w14,w125,w70],[w68,w5,w0,w2,w14,w27,w70],[w5,w0,w2,w3,w302,w27,w70],[w303,w5,w0,w2,w3,w27,w70],[w273,w5,w3,w14,w27,w125,w70],[w5,w0,w232,w14,w27,w125,w70],[w18,w5,w0,w14,w27,w125,w70],[w5,w0,w292,w14,w27,w125,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 404 [13098668831804169851,8624928878149674442,16878976000630333051,13024339430212263537,8924778194272104637,14640018344136637403,14045170172498732843,12819248034877252290,16653795882693538996,11809198978151606193,3185165799512205086,9796668274088119547,13816960939187945139,18107650271406325686,13382083246541308639,8897928718547073486,16135091309132933995,8718615629437192737,16073043110745202667,16090494966981065969,17004238671567566594,13316784346238214139,12747366966566238414,13742647129975274427,12876560682273978291,8609522516705918651,13816960880329034619,14680529409917231300,12948043214500180160,8624588658868007347,14757207522711117323,3251021597717490443,15000915033753806001,14720942462625631430,3738038219949650923,18157225049735312172,13745531141377489771,1030086203987641535,14649307212192377676,5507923094543321932,5425794231670895031,14360587690804804684,5434555345567576436,13020389326256032830,5495713110129165489,11664126136331070300,13168442592845688504,1346906121321906102,12990861517816574459,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w68,w5,w0,w3,w14,w27,w70],[w68,w5,w0,w14,w27,w125,w70],[w68,w5,w0,w14,w27,w70],[w5,w0,w3,w302,w27,w125,w70],[w5,w0,w3,w302,w27,w70],[w303,w5,w0,w3,w27,w125,w70],[w5,w0,w3,w215,w14,w27,w125,w70],[w123,w5,w0,w3,w14,w125,w70],[w5,w0,w3,w14,w27,w329,w70],[w558,w5,w0,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w129,w70],[w126,w5,w0,w133,w3,w14,w27,w70],[w126,w18,w5,w0,w2,w14,w27,w70],[w5,w0,w3,w293,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 485 [18143766960830886859,18148340584093431803,7740610429648108443,16977334110015691534,14533369751203204460,16843385364494600628,14178131838270813888,14895036466374620852,1075125511312105397,1237926624629022715,13813123760301865979,10158868396490370559,11235244581876177915,11212686305962466156,7825968192284261371,16094872203832348541,18157160154800701729,17858400649318883164,13046731220266762064,10154486843168202238,16090512625433808107,12902585285338252050,5470567607385962703,14181763477872624459,12880209995709726644,18094138713673957302,2196625953201556731,11871417925571649067,8895092438064835358,8208441626288319006,1029973338261547614,13816956678294517755,1360082050001009428,10158796741961299122,1566250875058076732,6564968181372490463,6569726205180508942,3870193946673754924,18108890866482109260,12011023520327774932,3193384144288862134,6571529401562573915,6569726203314199388,13383771989066349582,12880777737839950268,17430541092054741701,14653581851671351597,13600800188403784699,6628023196763028348,6627975169852726267,12817028946555802894,9236318725592653309,13191851806849457036,3194664799305402037,4590775177476699611,2235189628121511595,15793480364090246333,18221494664424765106,18157225538030979613,13230444977690745645,15824518773766582705,16126595985167887835,185712]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w559,w5,w0,w3,w14,w27,w70],[w126,w5,w0,w3,w14,w27,w129,w70],[w5,w0,w3,w14,w27,w129,w70],[w126,w5,w0,w232,w14,w27,w70],[w126,w18,w5,w0,w14,w27,w70],[w126,w5,w0,w3,w14,w42,w70],[w126,w553,w5,w0,w3,w14,w27,w70],[w126,w5,w0,w3,w14,w266,w70],[w126,w5,w0,w3,w215,w14,w27,w70],[w126,w123,w5,w0,w3,w14,w70],[w332,w5,w0,w133,w3,w14,w27],[w123,w5,w0,w133,w2,w3,w14],[w5,w0,w3,w560,w14,w27,w70],[w5,w0,w3,w14,w27,w561,w70],[w559,w5,w0,w133,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 484 [4294529165058880952,18118458178847611851,6578684128275463003,1034696911888338011,3311178559921007756,18157169075892727169,2158872791920951775,13093573466231036677,6618985076211185085,13095081093197598478,18211733220384176572,9286241208106737965,16100860230599669170,12881897072493293602,17430541092054741701,819849429455151661,12805927593497529088,14175659563114253425,2182952922195997903,8149065743746222893,1977274072775569590,14817111350244067099,17316141879037472205,3664606689669958609,11212832550240181211,18143642876541402107,13480082414106299166,3615827232187986406,13813881298625020131,17632918233062622414,13813555202663072301,18107698647960367829,13097792295059585911,13124297722755689972,16083324235974881764,3310927737596981888,18112289189284339474,6752513982751684019,18099207920305421749,13813317161511970468,2187618083095588341,5491495091980422139,7776357621815108878,2188391742325662431,13893237497792322667,12347651029867083440,14394601358041508699,14220874373355585735,16103935120493759154,14771558222829106385,13312887652448455851,14533900746967594678,10118299408550472738,4412837153334922395,8943756869493296268,18148224131523120283,10127640276077698043,6569709649689494316,18143696658667166508,6627991450035919819,3314004691337882638,188411542395761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w5,w0,w133,w3,w14,w27,w42,w70],[w5,w0,w133,w3,w14,w42,w70],[w61,w5,w0,w133,w3,w14,w70],[w553,w5,w0,w133,w3,w14,w27],[w123,w5,w0,w133,w3,w14,w27],[w123,w5,w0,w133,w3,w14],[w5,w0,w2,w153,w14,w27,w70],[w5,w0,w2,w3,w304,w27,w70],[w5,w0,w305,w2,w3,w27,w70],[w332,w5,w217,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 444 [13094817210158675907,13676798473636985269,7735700599562883007,16623731265256315739,6587459066173585345,6565435779270051947,8939253197653699708,18157224155390135243,6587459328162926187,6582888727329856363,2187460084145806299,13273712863605367519,12818852829719128885,13093573535059705990,13164779354791197116,6248119710302778805,13165531059967282357,16624242333517407930,7767438589415180225,1034538646919498636,15847000901401533276,12736399407002774363,12818840061155654325,13892960239109389749,13892690906005026224,2185853007675374268,6605614465240751019,922336377149565803,14604963713552730597,5818875898341935047,14467753088342155230,13892704079308442816,15404209263302587840,13387443498870228426,11284872345672158910,18356302657597860843,13456398064956923840,10154468729186471614,795918379016514460,868080970619554795,1300198042204105483,8122155466478512929,7256625058416364315,13020481617980570828,13525127437259095236,13237121331347112139,1948787017877520055,13541122498711223163,14896428426552857055,2184457800534510240,13902255957702601516,16999870247682059772,14894900131479859429,7740295833226194416,85]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w332,w5,w0,w153,w14,w27,w70],[w5,w0,w3,w153,w14,w27,w70],[w5,w0,w153,w14,w27,w70],[w332,w5,w0,w562,w14,w27,w70],[w332,w5,w0,w3,w304,w27,w70],[w332,w5,w0,w305,w3,w27,w70],[w5,w0,w305,w3,w27,w70],[w5,w0,w3,w14,w27,w465,w70],[w135,w5,w0,w2,w14,w27,w70],[w135,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 418 [13743898507959033067,13772816630453025974,16981925218819432126,13744625572700285867,14541763406392382918,13171543198206443193,13381823667274102454,7740470985380026812,14671544423877930124,11212674911008746731,7786331696536525676,12805874956217618075,3183038728725322609,7736317657090915483,1106950289348074348,14252139970214548940,12820005111366862280,16981837373060532686,13217197996905393067,7825968192282015433,14704160062228360347,14607648252561508553,12878543072664080057,16981925390583533086,3412721278653361067,13335036445363389902,14607643879327977150,13740995033040859328,868088533149167094,12736404934407965799,6182405177471976902,868294006523236044,7776356576764103915,13741241945373553375,14251274749471276730,7740295830695596224,17429689114084183052,1977619395125221133,2207300043587132279,15806503838520884199,15806327699671834037,14653582117697215323,1977563317083556859,8888746857276898139,12686212906207660830,17849929195182932967,13213415536563288093,16695935388086620103,7853283479691950969,16694894924982414588,13889114496620887045,287803250746386352,15884]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w306,w5,w2,w3,w14,w27,w70],[w5,w0,w563,w2,w14,w27,w70],[w38,w0,w2,w3,w14,w27,w70],[w63,w0,w2,w3,w14,w27,w70],[w5,w0,w564,w3,w14,w27,w70],[w565,w5,w0,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w86,w70],[w5,w0,w2,w3,w14,w86,w70],[w5,w0,w2,w3,w307,w14,w70],[w138,w0,w2,w3,w14,w27,w70],[w139,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 476 [4259158065117442233,802215826491640587,12474393634588593163,14757252864934615995,13238257182710041355,7744797231938922422,2386480263069113979,14320556998760823569,13330911545265468384,9358387026909813143,17323941128934399481,2513004174353612061,10956677810821465785,6700013996782402475,6664021625904577339,13808563179333092688,14780244111268367034,17519811771114393180,9286156813619470893,10642541054034418362,13170437063570012475,1980666528701136054,14823229754261223195,16625801900590285517,13100613690431552962,1070708596629438142,9129044653923617771,13744351304900066743,16938933170113405646,6664390166627183851,13677959025356289465,16995604379101528520,6318747551737721567,12746795211913083568,3687874934649373158,6587495680496589675,12330148228356709646,15122976960202173355,12401905244215929678,13242469884919274635,6565803487314775686,16092256431158703795,12746149248831501874,1034538676609463990,11188185555516371819,6595622052665727851,7749318811295910763,6583005207089831771,13347424344283503467,16071952448386470032,17428660833989213057,14174149303973558965,14104364393222421708,122636991651360949,818541694487146672,2720773068334161675,13020382275010228703,850279082996577732,54839783947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w323,w5,w2,w3,w14,w27,w70],[w5,w0,w267,w3,w14,w27,w70],[w566,w5,w0,w3,w14,w27,w70],[w327,w5,w0,w2,w14,w27,w70],[w5,w324,w2,w3,w14,w27,w70],[w5,w0,w2,w14,w101,w70],[w559,w123,w5,w0,w3,w14,w70],[w558,w123,w5,w0,w3,w14,w70],[w5,w0,w1,w34,w14,w27,w70],[w18,w5,w0,w1,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 452 [4259158065117442233,802215826491640587,9159744308843908107,5470548958319942635,5413521077035213535,2440734511199931467,14636893098032083122,8844141619661419211,14761523988227210679,13021228183147260972,13740676787908427952,13596973324431178928,16995309470262954876,13601648009492607207,17775957096295768544,13164550237150330653,12735278975072776416,1954612750159229110,7731385657806494475,14716704530941271883,802297191786466379,12949416496074544395,1949193266815712083,795823541032000267,3330049856201118898,2187463451122318699,12813254646766201707,12928487300894339892,13043233260714023733,10046317105234266980,2093729192043286123,5434519900658186331,7735877301322861341,6595621771409906683,13815467665687136347,2187618083095588341,18090480583908744187,3310954641801023067,13131493459317488515,1034509797250022063,12691671576920087547,14629576163786820796,10586592995024178352,17448144191778008267,12361425650159096621,13338379762686070825,792829259226488833,3220191531114367947,699871793291657419,108809500181510]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w5,w0,w1,w14,w27,w42,w70],[w5,w0,w1,w14,w42,w70],[w553,w5,w0,w1,w14,w27,w70],[w5,w0,w3,w14,w27,w567,w70],[w568,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w1,w14,w77,w70],[w123,w5,w0,w3,w1,w14,w70],[w5,w0,w3,w313,w27,w70],[w5,w0,w3,w14,w27,w569,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 409 [656975446398513184,3078980813860871065,15781372576488931948,10212435366330085600,13528826181406370744,1009419885824620490,11181887792005972171,15135666016255765248,2792965322307981862,1012659190193369196,13487070025454452955,10514139532735753138,14496010339440234651,1009063304720268210,1010689483609983746,3171308926087777227,12698747629740260476,12952268651090987711,123597750018284302,12952267603053624256,11185705533363127369,13816970775927421120,16171026243753020941,17014172784295135168,14147028835193617532,10106615000791505863,14900097570107279556,11204001207354062798,15815723642994195580,9006280872557292668,18130255886263516412,6327011287561441208,10120141552279176572,8970232895162264460,7397100566993480619,10513511045392418762,13218547778686167902,4479742913330183025,13392349129743430634,18148358587975183117,13896716124826954715,17076502554439956232,16460844]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w5,w0,w3,w336,w14,w27,w70],[w554,w18,w5,w0,w14,w27,w70],[w554,w5,w0,w3,w14,w77,w70],[w123,w554,w5,w0,w3,w14,w70],[w5,w0,w3,w14,w27,w570,w70],[w298,w5,w3,w14,w27,w39,w70],[w5,w0,w122,w3,w265,w27,w70],[w19,w24,w0,w3,w265,w27,w70],[w337,w19,w5,w0,w14,w27,w70],[w5,w0,w3,w265,w27,w46,w70],[w5,w0,w347,w3,w265,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 492 [13900795847879071945,12882757903018732946,202308734130500302,10092015707214351500,15851540233384474368,12911249273756987289,2369016609882213612,4638791623337777927,842736226302700244,17206805963444302368,12592318462229924032,16343227480838950330,17045258944005066432,17045259190964878350,12501055420576308876,17045153291007945883,11173056359324953358,16913567106655366043,12369887771549738944,14848223573223156780,13973183966406694855,9059512981171784407,3132108248465477243,9056993025920322347,795908716504971227,13670597219423583099,13024050091314886589,13022075565849163703,1988632867647041712,13229058444506476985,8120002338927382720,11031479398064764683,3101920473817527478,14064161850238118667,13405821958441618176,10488901919094916272,12731897408637942027,207359625397864368,49733252235183280,792881684217335307,14106329977669300959,795730515260539068,12732996336588206284,10716607008662142144,13020105210922110014,1029918043595801776,4389967624354364187,10389400585782250556,14703069756342192396,1225133067883826261,11053175743580937083,8266976448]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w19,w5,w3,w265,w27,w39,w70],[w48,w19,w5,w3,w265,w27,w70],[w337,w19,w5,w0,w265,w27,w70],[w19,w5,w0,w3,w265,w77,w70],[w123,w19,w5,w0,w3,w265,w70],[w5,w0,w3,w265,w27,w65,w70],[w230,w5,w0,w3,w265,w27,w70],[w5,w0,w3,w265,w77,w70],[w123,w5,w0,w3,w265,w70],[w5,w0,w122,w3,w14,w27,w46,w70],[w19,w5,w122,w3,w14,w27,w39,w70],[w5,w0,w122,w3,w27,w46,w70],[w5,w0,w122,w347,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 435 [5470584023252929291,16954676130467277670,807072232184225355,12829608462047202059,7471673756414685360,1301622896085549510,3310339287423168514,850120658162857667,918928594128908464,14702857825421036299,8983638834944920651,14288597162660769004,14174163679431607244,6104841229019953102,5463761302008882357,12370011914721086510,8983780392017046396,14106343626012142763,14755982351897638076,5448454797248868576,13130557427498445065,6922056843983369392,4340375049234134555,16073554657678015516,12952651660758289970,868796825608634801,14106770370481867017,7055664954241957891,7306622133564488862,16098897410883730510,14108060325246820418,1036890470980700641,4340377866233236555,4380959878332431462,14289425077790070373,12968971672093908835,13236280564594209213,10931556117941974196,13997996800468857694,17008729094502792894,21797505784998779,12316408113619185707,16792965389804956075,796023694082230530,824377594962771980,12875800957730622476,13889111785203217586,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w19,w5,w122,w3,w27,w39,w70],[w48,w19,w5,w122,w3,w27,w70],[w19,w5,w0,w122,w3,w77,w70],[w123,w19,w5,w0,w122,w3,w70],[w5,w0,w122,w3,w23,w27,w70],[w5,w0,w122,w3,w14,w27,w65,w70],[w5,w122,w3,w14,w27,w39,w70],[w5,w0,w3,w14,w27,w571,w70],[w5,w0,w122,w3,w27,w266,w70],[w8,w5,w122,w3,w27,w70],[w5,w0,w122,w3,w27,w65,w70],[w230,w5,w0,w122,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 441 [13541036256297450363,13744619113075764043,5470724716496860340,14894733005629078319,13237995473475941566,17020279464035794631,827391207871855483,5471007454948733470,931202011603082764,10082570603907559775,5407884222355270731,17040754627610086636,931133019820657900,14142111986683276302,14900924369192665326,4327057740897366240,868255799035264139,6128286921742224555,3141145775374404779,5417279681539578487,3101585047873623819,12732998527098216203,794316477523796148,13189759128139455483,430010977706292144,8901477757963959115,13496086847369726734,8884330254039743307,5407428196407409483,8194611322662729484,3132107423819173499,8408474679578970923,1054097007548291854,10428378990851533868,3317828061828422477,12731925428637785051,796758286567256242,13236281274495897786,16103477517566543792,12733840774520682050,13249764357233983127,5417426559381323972,14893613762908402873,5570367231600829694,11025568536491552951,867957415296674796,8371614150340053772,12343006667431226864,11137571825023273899,765833225699349774,2720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w5,w122,w3,w34,w27,w70],[w60,w5,w122,w3,w27,w70],[w5,w0,w122,w3,w27,w39,w70],[w5,w122,w3,w27,w39,w70],[w48,w5,w122,w3,w27,w70],[w5,w0,w122,w3,w27,w571,w70],[w5,w0,w122,w3,w27,w42,w70],[w5,w0,w122,w3,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 374 [1020930505553501739,16121523145801196209,10068689438570654274,8897718182761729163,3101588690014842352,16103477173971266315,12733840774520683586,13105522211336270007,16338570027251662562,12736396009631166662,12949179250111332023,13239370038784799671,13237407204320456891,13221288059300005812,13020675848892298855,13236302113531015344,14176134034584223428,5470506848743636686,10677455002459390687,5439129522894781307,8866597438895338363,17634882635885660940,17634893562286656434,1043564881480717613,2679073007322476363,5971626922038987851,13236281274466283699,843002057676535728,8866192916382186363,5471007454948733563,12879093492851875340,14173044337771490228,5589170608647156944,13238254927818700727,11869037868467926960,193901343678915255,3119634630853593374,2329169885976675039,13421535768187965115,13198770550588554160,3137684216451740386,16335647163863173902,3110600539986864899,3162703358875394737,13487070028459203506,16337004129000873515,256176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w61,w5,w0,w122,w3,w70],[w5,w0,w122,w3,w77,w70],[w123,w5,w0,w122,w3,w27,w70],[w123,w5,w0,w122,w3,w70],[w5,w0,w347,w3,w14,w27,w46,w70],[w19,w24,w0,w3,w14,w27,w46,w70],[w19,w5,w3,w14,w46,w39,w70],[w18,w19,w5,w0,w14,w27,w46,w70],[w24,w5,w0,w3,w14,w27,w46,w70],[w230,w5,w0,w3,w14,w27,w46,w70],[w5,w0,w3,w14,w46,w39,w70],[w5,w0,w232,w14,w27,w46,w70],[w18,w5,w0,w14,w27,w46,w70],[w5,w0,w3,w14,w46,w42,w70],[w572,w5,w0,w3,w14,w27,w70],[w553,w5,w0,w3,w14,w27,w46,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 438 [13495963940327567840,13310587378431110699,12817348079313795252,13525634466628446994,870866830688959412,14899229080223878219,12737510544591725758,5454691155595805880,12335146764576901900,4984916544192203598,11147239116868651915,796024478118080735,5452218177220737703,6570659135286725306,875156257326024885,12335258988411218446,16649239093303028494,12335258124203728396,10024626707751701516,10019397176659208734,12968969213974285836,3716794285934621389,16367257460003507947,7806196066976904625,12388341800441277420,13236280194737571328,3312838116760043440,3237126634314117221,12960035014595288755,7852953161646161853,13095826893776675835,2182944779376024373,914235879575997195,14178651048282648779,103987466953081931,5407498564705585950,13020389326256032523,16162368693832298497,12818365599140494768,14649099904496811965,3100080979124996864,13603977049713218225,15825013272139856776,512033154712443883,15186922710137166811,12748684479004618242,3665578918688848649,49187302710267]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w5,w0,w3,w215,w14,w27,w46,w70],[w123,w5,w0,w3,w14,w46,w70],[w5,w0,w3,w14,w27,w344,w70],[w573,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w574,w27,w70],[w5,w0,w3,w14,w27,w346,w70],[w47,w18,w5,w0,w14,w27,w70],[w47,w5,w0,w3,w215,w14,w27,w70],[w47,w123,w5,w0,w3,w14,w70],[w5,w0,w575,w3,w27,w70],[w5,w0,w3,w14,w27,w576,w70],[w19,w5,w0,w347,w3,w215,w14,w27],[w5,w0,w347,w3,w14,w27,w65,w70],[w5,w0,w3,w577,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 407 [10648546311438954719,14509466663589075803,15806989498536084914,12991842982463003443,5971592766296829263,15807289126296072903,14248740396376374709,12825056456830467518,13572613200805583804,12880778635404820919,3310679808675713733,4277162196537703285,16112748942140857102,1953292013507950674,16555150547447300023,16671922187010360513,8194143078323019409,16878975863191379579,13371971436913778289,1081116466552686005,914454528861712394,14247510014354896654,16553197802011936178,12745311291634429425,11597965631371811700,1979679983419973789,16977850275839472327,12913438272994522547,7189710541150832063,6627906860279900923,5484891425184830175,8582587557029734732,16653926488556615451,15806989937999602361,342374569377209947,13371670097124068528,12747768966831849701,426813011507482270,3211841217037598827,13380722718172785819,12721697989108378633,12684873991193664265,13670424998726114057,632976939209834431]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w5,w0,w577,w14,w27,w70],[w5,w0,w3,w14,w27,w578,w70],[w573,w5,w0,w347,w3,w14,w27,w70],[w5,w0,w347,w3,w14,w27,w42,w70],[w5,w0,w347,w3,w14,w42,w70],[w61,w5,w0,w347,w3,w14,w70],[w5,w0,w347,w3,w215,w14,w27],[w19,w5,w3,w14,w27,w339,w70],[w269,w19,w5,w0,w14,w27,w70],[w19,w24,w0,w3,w14,w27,w65,w70],[w19,w24,w5,w3,w14,w27,w39,w70],[w18,w19,w5,w0,w14,w27,w65,w70],[w19,w230,w5,w0,w134,w14,w27,w70],[w19,w5,w0,w134,w14,w27,w70],[w19,w230,w5,w3,w14,w27,w39,w70],[w19,w5,w0,w3,w164,w27,w70],[w276,w19,w5,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 474 [10118191676924823216,482002836602422960,14535331017849015403,11208504600825723320,9118875529184783616,3196197131432792777,14698565404772289627,6583131649053144987,13055369850184188617,3873017377011908288,13672006737663490428,14247365843616645055,2163995038679674971,410061959382364284,14321699360919173134,3155839167364582582,15051272929492609809,8988196270461639435,6618890364240417503,9465165319755226075,410077090277426011,14627914989663795214,2185862303233806635,5818871774368595068,14740529767426839820,6188788316013075227,4818706381118585659,13237182345924853446,6141567917179483831,12745380588538696208,6938750988778668257,12685244873213985728,5407498288390521056,5433505778436033484,3312900830460425904,12996313235627106275,10016272950077948937,4673898941279388383,8983847554530544068,8897878065652812224,17667050228554243228,17504110484481160556,3312325717854950189,5470654511275801350,17441170231355288076,2355594569127617185,16968221421513440011,13982588375782947707,1951798060421066944,4254506621248150283,13021615305731546635,858793125756062820,13885917829842870795,877436543164]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w18,w19,w5,w34,w14,w27,w70],[w19,w5,w3,w164,w34,w27,w70],[w276,w19,w5,w3,w34,w27,w70],[w19,w5,w3,w14,w27,w52,w70],[w53,w19,w5,w3,w14,w27,w70],[w19,w5,w3,w34,w14,w77,w70],[w123,w19,w5,w3,w34,w14,w70],[w19,w156,w3,w14,w27,w70],[w19,w5,w3,w14,w27,w340,w70],[w60,w19,w5,w14,w27,w42,w70],[w60,w19,w5,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 458 [12950021228788284161,12685708523399002035,2368968357534940348,2788426362576178811,12788950858527875707,13912440644580348206,16944714093345579200,16288431535320468514,16135037063215066800,1238121608566940258,12817925329607791339,3225176226604565038,16999738030324237035,17202135255392971707,16963770461546089971,6571612135815339243,14027494082745199451,1020825347412409125,6570237034537661115,4939477117362259282,4939530196715605004,10141134994097880188,12736392938661874700,13900577226120149958,6587476726804820203,12370056305606452651,8954434845655370820,12385456129984417311,13453748250656181260,12685368544670573498,5980845463551281072,795849034811170846,13236612803227515756,16139775403894026423,13236276385056555874,8893566356796702288,3874594778663109343,4268020734324603771,12682901690442253141,5094099150360030706,3797857658426556468,12686177486544010107,1009710312396096262,3869554387521844403,3310905351934632795,13249660747458470116,5457038641291009542,7740380831460051899]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w19,w341,w5,w3,w14,w27,w70],[w19,w5,w232,w14,w27,w39,w70],[w18,w19,w5,w3,w14,w27,w39,w70],[w18,w19,w5,w14,w27,w39,w70],[w19,w5,w3,w14,w39,w42,w70],[w342,w19,w5,w3,w14,w27,w70],[w19,w5,w3,w215,w14,w27,w39,w70],[w123,w19,w5,w3,w14,w39,w70],[w19,w338,w5,w3,w14,w27,w70],[w19,w5,w343,w3,w14,w27,w70],[w19,w5,w3,w57,w14,w27,w70],[w48,w19,w5,w3,w14,w42,w70],[w18,w19,w5,w0,w14,w27,w42,w70],[w18,w19,w5,w0,w14,w42,w70],[w5,w0,w349,w3,w14,w27,w70],[w19,w63,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 487 [5470830433704145900,14101812134316819167,13092868691449820853,5434825398614995120,7803361687650397286,5407428195655568203,7729916352369730060,17760924842827086667,2046406005336266029,813827081867328284,7834975188709821195,13165919125666511724,3948469996319329725,5056969307183082347,3700651795215201971,6644721190818245435,16999737547803585331,3945525867549838155,12928509942593968987,8870996544081736502,16553168839929416840,13452464177603132080,15806416274896842954,12325239705111333083,17072155657229099867,12948903148868788091,13748002812309976758,3312325846277927395,17031623659593874229,8929770943088909397,2788409021439896443,6640194106133557883,2480193838127494066,12745868277833445973,1020825292386274854,12334172502648140475,806754641092223659,7124423788657926833,7720404372851388421,1346623636617277963,16193574474748002818,11169686495052180256,2163048200339195568,2502636564424387330,4255342753357741499,1060232380194728939,13598279028171258544,14631552091449769405,16071854769971245070,414537920037258594,14606225080607374110,557263037582783419,460175311270577488,703424]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w5,w0,w349,w3,w14,w42,w70],[w19,w63,w0,w3,w14,w42,w70],[w19,w5,w0,w3,w14,w86,w70],[w376,w19,w5,w0,w3,w14,w70],[w19,w5,w0,w3,w307,w14,w70],[w5,w0,w579,w3,w14,w27,w70],[w19,w139,w0,w3,w14,w27,w70],[w327,w19,w5,w0,w14,w27,w70],[w19,w5,w3,w14,w580,w27,w70],[w19,w5,w0,w3,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 491 [30235680281153027,486642449426853995,3155857699357051851,482073764423543569,482002836826123115,4418839379709921712,7762805739447610219,12712254765552155499,13164139387383626422,14153524294061898758,10035282877587782071,15891949075280174204,14393760030444518588,8960873992431152631,7763287655647706300,7735894825326312539,8983462707749149469,6587417931997277117,7780930891684801371,6592261994677431291,5382058525628001115,13311147133039720628,13093853858215004856,7714203728763929062,6587495611777117019,6577992915030324059,10051015973505031048,8950260715919793035,6582980586529053564,3705155635092085611,814337048297802573,13020153578023226139,12735537033820384432,14712183341079583613,13601065164831066891,12732275061523791044,12951451773628109025,1011943606749728771,2390501782587312971,12803928039329149473,14106343609893347505,13898307258476310716,13525819055725133004,13220242767872773243,14703825220959297210,1043633409539537787,7724611776068041659,11199215990208785515,8965196246449159323,9834854002341940107,7745183567394026364,12924023673164954654,7740336994037477606,6582991840617384828,7044203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w19,w5,w0,w14,w101,w70],[w581,w123,w5,w0,w3,w14,w70],[w573,w123,w5,w0,w3,w14,w70],[w19,w5,w0,w3,w582,w14,w70],[w5,w0,w583,w13,w14,w27,w70],[w5,w0,w3,w14,w27,w584,w70],[w5,w0,w3,w13,w14,w27,w339,w70],[w4,w5,w0,w3,w14,w27,w339,w70],[w5,w0,w3,w14,w339,w65,w70],[w5,w0,w3,w14,w339,w42,w70],[w4,w8,w0,w13,w14,w27,w70],[w8,w0,w13,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 433 [3311474755443798243,3313477568542144211,8515742589584902980,14439349356457597803,12912338862176842206,13021238988070663862,16072902412892290006,3797439048495057506,6572940655074161843,13020421878886155699,16555151646791550133,14338235237367398320,13426039025302174563,13813882294114431205,9634809654576438101,4970843373606985652,13814601501256689258,13093306353735152869,13296232055299225269,13310590737743071413,13165628882024773765,7742239395229906886,2187459753425984347,13983116964146585091,2451000191718509317,3155681027477414461,4419574380147940139,14554389327723803453,5418871843501850165,8194100726672011851,2716447679670592283,18143766408690613084,2566978893335558963,15797982919622630507,5475034897455559907,12950021249055325003,13164881920774091469,4482717375514008358,5425495304365257547,3109087809205220299,12883614615358608049,11034541353328692019,13373174771629290128,8138602679282875580,3155839166658842402,2797333521288716843,14989073094717911134,439014]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w8,w0,w13,w14,w42,w70],[w8,w5,w0,w3,w14,w27,w352,w70],[w4,w8,w0,w3,w14,w27,w352,w70],[w273,w8,w5,w3,w14,w27,w70],[w5,w585,w0,w3,w14,w27,w70],[w5,w0,w353,w13,w14,w27,w70],[w5,w0,w12,w13,w14,w27,w70],[w5,w0,w13,w14,w27,w352,w70],[w5,w0,w188,w13,w14,w27,w70],[w4,w24,w0,w13,w14,w27,w70],[w4,w5,w80,w0,w13,w14,w27,w70],[w4,w5,w80,w0,w13,w27,w70],[w169,w4,w5,w0,w13,w27,w70],[w4,w132,w5,w0,w13,w14,w27,w70],[w4,w5,w0,w13,w14,w27,w39,w70],[w48,w4,w5,w0,w13,w14,w27,w70],[w4,w5,w167,w0,w13,w14,w27,w70],[w4,w85,w5,w0,w13,w14,w27,w70],[w354,w4,w5,w0,w14,w27,w70],[w286,w4,w5,w0,w13,w14,w27,w70],[w4,w5,w0,w13,w215,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 492 [1018573050723742176,2306478811051647531,144690105637806082,7736663749020790891,13672593907121023853,13911506850424996799,6121495876180782591,12933067009733376827,7731356109789607614,16315191162003086131,14644354943354091184,15812615169620635059,6569674729457773746,3797420362148656099,661110751479589211,8138040673348078521,3312133532242764511,12714470761742250230,3310834978896948722,14677327040486760247,14639363103036464904,13517749002905197745,12811556839589903147,1662594290095018396,10420312350307957409,8722905940784345823,16115900340965965065,13596379863027991154,8277594782728653020,13027630565458575052,3310397070711769932,8139992014276190183,8277382107232945355,13971301497256226303,16256781980463718222,13596978103561170417,17922269515676402076,13342788927723477037,1085696449160555298,18330459109509263607,2276338652740521840,940446048161067248,3110599258660761842,1040596150950633682,1293343918306331531,8277364401257902561,12442338710139491546,17490134834292239394,12835574508884325933,12663098089308368381,17623855136575036160,7506927798277855277,3312803179612455625,1112654132027337815,2499745299564080631,8277353382043468075,11004740488035610635,11151679226676763435,172]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w4,w5,w0,w13,w14,w77,w70],[w123,w4,w5,w0,w13,w14,w27,w70],[w123,w4,w5,w0,w13,w14,w70],[w18,w15,w0,w13,w27,w70],[w15,w0,w13,w14,w27,w42,w70],[w15,w0,w13,w14,w42,w70],[w5,w0,w586,w13,w14,w27,w70],[w24,w0,w13,w14,w27,w42,w70],[w24,w0,w13,w14,w42,w70],[w5,w80,w0,w3,w13,w27,w65,w70],[w169,w5,w0,w3,w13,w27,w65,w70],[w360,w5,w0,w13,w14,w27,w70],[w123,w5,w0,w3,w13,w14,w65,w70],[w5,w0,w217,w3,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 424 [13308915691449147204,13871895331648491208,4966604573163942142,17648741009683619004,17024992992064927789,13878851386300404750,16132174026222546418,14472561560591923330,3189921789473918542,10035270076103691147,10047802415087633547,12961864479830787211,16335366373730529553,2369099014251154961,10046980680982442683,13339146505598151502,16983842895901809810,3110630654985906960,16335656120623477217,9430306907269226786,12762641366857724601,13487070026052804114,3319911456828469985,3102448743247527563,8897753571105247921,13380507515180749099,13311128769117336242,13034175073224434360,3102622989650408518,4506799313693731585,3106552326799896107,12982543686162375345,3148612155113388802,12690601354535350971,16768556774846393094,3310441635735339251,16075105608660595624,701635842221566850,14632121220267696075,9430427189933452076,12683755056502168589,12725777828791463417,7754779506627948559,15803058243403465856,12958522349439245500,1883649514147001]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w5,w0,w134,w13,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w418,w70],[w50,w0,w13,w14,w27,w70],[w5,w80,w13,w34,w14,w27,w70],[w132,w5,w13,w34,w14,w27,w70],[w5,w0,w13,w34,w14,w27,w39,w70],[w5,w0,w13,w164,w34,w27,w70],[w5,w0,w13,w164,w14,w27,w70],[w5,w0,w13,w164,w27,w70],[w276,w5,w0,w13,w34,w27,w70],[w587,w5,w0,w13,w14,w27,w70],[w5,w0,w13,w14,w27,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 474 [4650812022853514688,17337621681415363358,13596618156071653232,774693942124458674,11199148529958891659,16790520331953044427,3017620803045724850,17053176795217521758,12686124724933268191,10055149469729693970,4905177627431217979,1348072804190993211,12766344953779753695,49736064899922104,1306347637054360331,1348072808528787633,7710761695805018847,11179784612328717627,12876093060636851147,13310583186013228578,10024470378888002336,12870051314790347442,3004634467726835888,2923644819672248971,1346905229813846290,14630800508406403761,3130132768312339403,3310475212137107825,3103737893788265369,3035262469985211057,12878640629565558290,10061594321773896178,13411450489018673950,12190666299918127394,13411609132317747378,13411609335314390898,3150599934843718568,3312594032273429215,17955280761751003097,1293111514253796063,12405641133565587682,3080771866767526828,3004112885437739186,3139750969331284402,1349268652067756331,10024468384146202911,7749441146367708043,11212762065656296946,15686945370110925721,13989749305805188598,10636301324573473211,12944154136556559161,3311450705573849522,39770]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w53,w5,w0,w13,w14,w27,w70],[w5,w0,w13,w440,w14,w27,w70],[w588,w5,w0,w13,w14,w27,w70],[w5,w0,w13,w34,w14,w77,w70],[w123,w5,w0,w13,w34,w14,w27,w70],[w123,w5,w0,w13,w34,w14,w70],[w5,w80,w3,w13,w279,w14,w27,w70],[w5,w80,w3,w13,w279,w27,w70],[w132,w5,w3,w13,w279,w14,w27,w70],[w5,w0,w3,w13,w294,w27,w70],[w291,w5,w0,w3,w13,w14,w27,w70],[w5,w0,w3,w13,w297,w14,w27,w70],[w5,w0,w3,w13,w279,w14,w77,w70],[w123,w5,w0,w3,w13,w279,w14,w70],[w5,w0,w3,w13,w14,w27,w589,w70],[w5,w0,w370,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 446 [3004511365106486169,4031533913769157343,2557831471049094015,2484348667479939854,5527416760802289988,2314886372599313611,2488852264479113760,10761708211109859556,16112241137392661173,5457153569657043618,13525515531057550676,4930804139060633163,13312603946504682988,13570960122243396856,4887337480884022596,17348083383472504094,16108101730499252020,3815480768171212434,12841997205911064388,16092814120819732997,3816698289125719954,13415649025761272703,17570463904608068319,10583302985335729633,4419237092540801267,5239613496249687893,17600279299879162836,3039349905870784813,17793735028516078731,2457753922428788495,4412820083221516813,8006852158110376914,2467195300955087060,10105234215763185467,136196105347874188,2575003013079093518,13310585385541350066,12876103285571302075,8696700167764632249,10059822877587745579,15797255971430894506,13815281839170632892,4677477168572540617,13612743374266413762,12174312587445460860,1006488381649630619,10039387644848979332,12959868456116871084,8876871784632990137,16149392723540422779,4479799287050870433,2207018627668867963,543915424231]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w5,w0,w3,w14,w27,w590,w70],[w5,w0,w591,w3,w14,w27,w70],[w371,w5,w3,w14,w27,w39,w70],[w48,w371,w5,w3,w14,w27,w70],[w18,w371,w5,w0,w14,w27,w70],[w371,w5,w0,w3,w14,w77,w70],[w123,w371,w5,w0,w3,w14,w70],[w5,w0,w13,w592,w14,w27,w70],[w5,w0,w3,w593,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w372,w70],[w5,w80,w3,w13,w14,w27,w39,w70],[w5,w80,w0,w13,w14,w27,w42,w70],[w5,w80,w0,w13,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 498 [17004269115452439296,914235950993505243,14968768900095504587,13313831871158862539,16180323156496759555,13742955031534940864,13243902332422900926,17357114839194628529,3365227860513980514,13808845130803411771,13672569743326756541,3312061856230586509,2516363870376586251,2516137964479884172,13238256004924908091,1009394654542073277,12805739297083535371,1010547135596512881,3395910790014967298,14467123370975912694,12159972485637110856,14034000174734101946,14977784646631932136,13529069225253587915,12889228034124008122,10356795608832522177,6398130427986098427,13241897556825400491,14608176041004022346,14396516910860124866,13243600826710061559,10572500439615916730,4290675975853879993,13347327415333669691,1233725392881652403,12876093394110298545,10055178026161940664,13387427845630963739,13816400559000220386,10570204179908312511,18089689465272590172,70856593057577782,10583242717986274363,12876130841896466356,13529572711892658978,5273137074708495305,2173851797283023659,12758946290354794603,5417252769542253330,12745944615148171999,14031442588049924793,3320035889995072187,12759455494870011179,1346905163295828754,599333712171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w5,w80,w0,w3,w14,w27,w594,w70],[w377,w5,w80,w0,w3,w14,w27,w70],[w5,w80,w3,w13,w27,w39,w70],[w5,w80,w0,w13,w27,w42,w70],[w5,w80,w0,w13,w42,w70],[w5,w80,w0,w3,w13,w27,w594,w70],[w5,w80,w0,w3,w27,w594,w70],[w377,w5,w80,w0,w3,w27,w70],[w169,w5,w0,w13,w27,w42,w70],[w169,w5,w0,w13,w42,w70],[w169,w5,w0,w3,w13,w27,w594,w70],[w169,w5,w0,w3,w27,w594,w70],[w377,w169,w5,w0,w3,w27,w70],[w132,w5,w3,w13,w14,w27,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 489 [5497976210916621563,12889085647615687739,1953282096212425478,16288097723871118535,15548608307077644528,68631325549245395,10028935894937939868,15262945492405907471,13141480679668468835,4405150821830033662,1255702549427333918,16069388895366729743,1781378930033424818,950513314059838129,2932651502605579987,963786943610297965,140508855267293727,16634248319024087494,15141861395530953392,940714465197215958,7911467682994303711,13173788332778135179,12877711867173589682,3950537405171806904,13173712175481934445,67783599292509480,12747110784618247891,12997633719825520824,1128202218995777786,16116976722530495152,4251673702540426576,13025764491706448811,16950225440536317619,17359898612833366031,1241504009489984256,16981731947388662710,18164059336760734431,12323552777621647787,18206729807893016591,71999022227737676,11317865126063825323,16047133944096347711,2797355135280033268,6921924204956552813,7859093733014661590,13697370479280368812,3312908666274671906,15114888919895129868,3013795263972240073,4555908698381668973,14610181634394225110,9364908710356379345,16484947726319875647,15330733350600362672,16950400262451819721,17636112694878469196,1967030817382537741,14970312520806129942,16483281148496989204,71992490166897328,17699391811765121612,68949574102061]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w132,w5,w0,w13,w14,w27,w42,w70],[w132,w5,w0,w13,w14,w42,w70],[w341,w0,w3,w13,w14,w27,w70],[w18,w5,w0,w13,w14,w27,w39,w70],[w5,w0,w13,w14,w39,w42,w70],[w5,w0,w13,w14,w27,w39,w52,w70],[w553,w5,w0,w13,w14,w27,w39,w70],[w5,w0,w3,w595,w14,w27,w39,w70],[w596,w5,w0,w3,w14,w27,w39,w70],[w5,w0,w3,w13,w170,w27,w70],[w123,w5,w0,w3,w13,w14,w39,w70],[w5,w0,w3,w13,w14,w27,w375,w70],[w171,w5,w0,w3,w13,w14,w27,w70],[w5,w0,w57,w13,w14,w27,w70],[w5,w0,w3,w597,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 468 [12876401712701655810,7374976382942442274,3103261803642235691,7859537825349546539,3188304737378415147,13025218521870754062,1014071543719737528,2025604644196199487,6655418193475046283,3110804041928264651,17712304072315333444,1005928575177530880,1006199584363277146,1005930200203750250,7713454684835950547,12725765961008996107,13527421487028317124,17775724681579462896,13562528459336408109,10028939894802201651,1139676700611895149,12914547587084434365,1712176003519385021,16126028781130412331,18069250516842727618,14042059814936230957,67570548216958780,17920095375841936095,15383288091472346157,13742785948972243715,4317734381586953171,12959043882275812252,3326972594937277128,13478071966489086859,16069108327073655569,7434083407268853698,3310401614509439995,4443742420008686780,12433101288865309407,3313457289185116895,14042015872114727820,12758616039496586702,7714148702351127506,13599946007992504978,4261480443619785507,11178667834803991481,2467195610377976699,12743829833868698204,1020541276310903565,12804326891622407067,3182987051678817137,16309836567428283803,15051657929124402898,1019364785533034019,13237153403084077407,15371868529913999536,1027455779]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w48,w5,w0,w13,w14,w42,w70],[w0,w378,w3,w13,w14,w27,w70],[w5,w0,w13,w379,w14,w27,w70],[w5,w0,w3,w598,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w380,w70],[w5,w167,w0,w13,w14,w27,w42,w70],[w5,w167,w0,w13,w14,w42,w70],[w5,w167,w0,w3,w14,w27,w594,w70],[w377,w5,w167,w0,w3,w14,w27,w70],[w85,w5,w0,w13,w14,w27,w42,w70],[w85,w5,w0,w13,w14,w42,w70],[w85,w5,w0,w3,w13,w14,w77],[w599,w5,w0,w13,w14,w27,w70],[w600,w5,w0,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 484 [155859836311971504,13596976072874463531,16355998484812153388,2102601389530033088,16315735216740330861,7892800080848542658,4399493134390805613,3223649056375746786,16310951819314246203,795865458890159792,14220048947257656187,4675460528626714565,4908409832836113332,795865253184517049,3106994722975626107,3326385384518228779,4405086409919204444,12745920985671774434,14825779319868693369,3311228507936441032,11170812805761440589,7907366278129704736,4903892367861788808,136353932893151010,2499799815327168946,4766728304259220123,698159389881721358,631541953585740603,1081940190765965115,16099731419531249328,10806535575592225218,491146032239685108,25785040631432256,13530733813111549227,18139290120332495289,13173930826663955757,10068835885898979032,15297552415768895262,7879810245106484950,3311349514608000365,15663402924500903032,7871601026856039747,3406835538556706699,17969233029551658486,13342806258748881045,12876038912025727675,10055149469729624616,1272942069784738683,10573248589897239435,2454791289973587004,8515819423416801]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w18,w5,w0,w14,w27,w594,w70],[w377,w18,w5,w0,w14,w27,w70],[w18,w5,w0,w595,w14,w27,w70],[w596,w18,w5,w0,w14,w27,w70],[w18,w5,w0,w13,w14,w77,w70],[w123,w18,w5,w0,w13,w14,w27,w70],[w123,w18,w5,w0,w13,w14,w70],[w38,w0,w13,w14,w27,w42,w70],[w63,w0,w13,w14,w27,w42,w70],[w58,w5,w0,w13,w14,w27,w70],[w5,w0,w601,w14,w27,w42,w70],[w354,w5,w0,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 468 [11176651942703176603,17346089751474724891,13380677296528543021,12992272356537200641,3310346712524460409,4655322452823421165,5514364039322217972,14648871500463042699,64329255868452020,14299405691427106571,10019976648388249092,12425635564039652471,4641439655484132891,10055138006941338507,13459782542033160368,10064494492656241576,10064435258586955076,17633333391334504559,12289024809982521186,16458527463679879878,30138389075901121,14297393399049788188,14559568910353392836,9723769406979088607,12000871152277842100,5124940184701152316,7130522334498187444,11801309447667986251,11181877891287876068,16131026548029579076,16184772523558041026,15914610773848869265,15896402510783185051,13599940562716636850,7740331159446795954,14966270438008963552,14536988283657530877,16105432743691721485,14257763143396475874,11212200265534784989,13532123566732722331,2657932729201245122,7885015132357245726,13572542763877804994,12961407129997402847,1346835441459997490,8604087346996697899,8264634366725855366,3103740090765970193,3110821701511535579,482002812898171867,13105772587679617712,1000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w286,w5,w0,w13,w14,w42,w70],[w5,w0,w13,w602,w14,w27,w70],[w5,w0,w13,w215,w14,w27,w42,w70],[w123,w5,w0,w13,w14,w42,w70],[w5,w0,w13,w14,w27,w86,w70],[w376,w5,w0,w13,w14,w27,w70],[w38,w0,w13,w14,w42,w70],[w63,w0,w13,w14,w42,w70],[w5,w603,w0,w13,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 442 [3108253068973271851,12762270242406361526,3103737784762122940,10055198960070614801,15842274990900718387,1234702677692197768,8897858918205330105,6996068735323417531,10028127604039662246,9231265193411029777,6702115710681399992,14042171900971257451,1237223851639406633,15480205399751963691,16001111221897573446,16089723156923888709,1142748144299718114,16347868497842834878,13531268164857087046,12818541730158001094,12406849379902010806,10245121563261123693,13586106070651419836,9818053946329775259,3151441859330214811,13564363467075138748,11068611571758280180,3110731187417113311,13310586914501598020,3310399531668226534,9361216404051684796,2513041898616834232,43628806308803040,13487705508130194436,11185866086566305181,10173057432064024350,6745739329226258912,16078667273641827229,13167593592904682466,12745413642199164594,17337621643591894710,17879151968016882477,3310684163666811949,12725775973360688493,16839129472648720393,17994166797026078194,16286898754430955053,11182493038359984566,4799467971811531555,12912350762232919764,163300789]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w58,w5,w0,w13,w14,w42,w70],[w5,w0,w601,w14,w42,w70],[w354,w5,w0,w14,w42,w70],[w5,w0,w13,w602,w14,w42,w70],[w5,w0,w13,w215,w14,w42,w70],[w5,w0,w13,w14,w86,w42,w70],[w5,w0,w13,w14,w86,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 402 [11171664516431865520,13529061478912539678,17500782251816660466,8965430576382942752,13527576509126896947,1233434050026648475,3124938158757319115,12878924810370069278,7125452359159954219,1347105340553440043,12768517142869871406,3110820821541268242,16225081923941925560,3105426054281468673,1995863381235147233,7714150564321200990,13310592905884263088,16334884787866219700,2047362246785042864,12761147742682688284,3146937592219142930,18078257119047626924,12878935161781411373,193685757874606770,14031741655596929323,10035264326028500506,13165904882179682443,12818632320633712873,13975477951590151606,13564611161981136379,10064751271402511292,9924157575403253899,13919389559973538232,12433054229654678299,11189671444105964683,12746433154855431612,17779024649708554424,6793318242186977069,10069023590778125419,17500913984011545709,5461163064593165815,13459791132100845358,13898034353184426168,12433201931035232691,16477755340809237215,18866]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w376,w5,w0,w13,w14,w70],[w5,w0,w3,w14,w27,w604,w70],[w5,w0,w3,w14,w27,w605,w70],[w123,w5,w0,w3,w13,w14,w594,w70],[w63,w0,w3,w14,w27,w594,w70],[w381,w5,w0,w3,w14,w27,w70],[w360,w5,w0,w14,w27,w594,w70],[w5,w0,w3,w215,w14,w27,w594,w70],[w123,w5,w0,w3,w14,w594,w70],[w5,w0,w3,w14,w27,w382,w70],[w387,w5,w0,w3,w14,w27,w70],[w5,w0,w374,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w175,w70],[w377,w5,w0,w3,w215,w14,w27,w70],[w377,w123,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 473 [12442473294160502427,16437693807644488843,4488040141080279216,7893573589651905435,14463505798450228396,208437186456500938,8879707013615649200,14640018399971212091,15815991976792935211,14966806963525053047,8879707013645016501,15792957496764103483,13901054984422745899,9430358674358969026,3174492044081745342,11239748048638397611,14969331858534300571,13816959813470633915,16937505946810825148,10100497455788383095,18157365719834778859,13454725686343425900,18112351990591370441,13028837532663787743,14341092681566830607,18157276814617099379,6754549707593200320,5497957672664476667,3313822473311157037,3223659220267904207,1004761071759404124,13595148926958910234,12883024788544410335,201468745604624617,16127671464568274988,13816678300026649842,17273304700692316083,13381536767903386560,986529115665398207,16995228160693889806,17359984296998992875,1953413366603832112,12881078670243904951,12685154435464355598,6980304604378749773,16071863548447208368,13681358282842705874,3310628529579809549,3241233632761548783,1151791004789170171,1978139920811703805,18087776479263716039,15799995268017827067,7700024162292578997,18235069454549253030,18130361781925380157,61415865595]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w5,w0,w3,w606,w14,w27,w70],[w5,w0,w3,w14,w27,w607,w70],[w5,w0,w388,w3,w13,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w389,w70],[w596,w5,w0,w388,w3,w14,w27,w70],[w5,w0,w388,w3,w14,w27,w70],[w596,w5,w0,w134,w14,w27,w70],[w596,w5,w0,w3,w14,w27,w389,w70],[w5,w0,w3,w14,w27,w389,w70],[w5,w0,w13,w14,w101,w70],[w205,w123,w5,w0,w3,w13,w14,w70],[w171,w123,w5,w0,w3,w13,w14,w70],[w376,w123,w5,w0,w13,w14,w70],[w608,w123,w5,w0,w3,w14,w70],[w387,w123,w5,w0,w3,w13,w14,w70],[w387,w123,w5,w0,w3,w14,w70],[w5,w0,w353,w3,w188,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 482 [198206773928046816,15266836464335581419,3171324380692147891,16933643384477385408,13816400558902942583,772589105703341503,13813583264707510976,13187313954110312115,3183126826021034865,11186113110157647099,12747915018560617419,13382380334075199420,4430486897579389881,16950400406866603147,3450591598086931380,15262961585056434382,13382935295038242483,15812615199258017468,3417109252749917179,4465798738535365046,12442472892763773712,17585951478544046987,1089379127951383664,12827341649173246199,13032112183339499449,5542589716627237709,13230410205098670924,3174964138669185905,10020018680111738924,16446753912849738891,1958495960415549875,2205509745692667275,13310015323374137828,5192172851225803192,6736904318580470856,16283829860269491167,11736185051199109995,3312602884418682812,1100071923238559724,4464478865694512606,10241054577556381536,17790026974167534475,15059508688507854305,10241024200349126509,12442473313048574107,10055205829810655115,9839111113023380292,12346894417321851899,18427153701294409211,18157354810960240592,6705381195694996269,18426968393879061471,18113401514420534241,3313822474317786413,18428652426439359439,13373660937367366608,10082225599201713198,10393728069054750636]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w4,w60,w5,w353,w14,w27,w70],[w4,w5,w80,w353,w3,w14,w27,w70],[w4,w5,w80,w353,w3,w27,w70],[w4,w132,w5,w353,w3,w14,w27,w70],[w4,w73,w5,w0,w353,w14,w27,w70],[w4,w5,w0,w310,w353,w3,w27,w70],[w4,w5,w0,w310,w3,w27,w70],[w311,w4,w5,w0,w353,w3,w27,w70],[w4,w5,w0,w3,w14,w27,w159,w70],[w160,w4,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w161,w3,w14,w27,w70],[w4,w97,w5,w0,w3,w14,w27,w70],[w4,w18,w5,w0,w353,w14,w27,w70],[w4,w5,w0,w353,w3,w14,w77,w70],[w123,w4,w5,w0,w353,w3,w14,w70],[w230,w5,w0,w353,w3,w14,w27,w70],[w5,w80,w353,w3,w14,w27,w70],[w5,w80,w353,w3,w27,w70],[w132,w5,w353,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 475 [10123260388479918235,13599186283712612784,4466449187490250236,17562229423242226640,13527451789455775277,2174679930421484699,18378910750478605468,11245763949269870125,17429665702286757004,11262743440178220801,4467293611932519694,11033427716981169153,17482018389352117170,16112976796709823160,17851912346679505171,12699581136607315757,13509438971200795313,17487511930564737979,13450197185080306433,10028156282606891560,278989784803381643,13387152970101154492,17443029792839348770,3635213183107584061,13383782215992462316,16087207465803524370,13840652288168801138,16108328229885100614,5854112965267302403,14671543872974091973,12299554719908529,13692032563654343435,10117105622176267282,13385840056951440351,14396241875535088328,1052797533872413369,13313855725056342468,14518571699660929838,2572595702013928905,12838551679562821106,11267483804447324971,14677708039095302594,17429758430751081668,12878935605251305789,3011151310608317227,1018853807309310402,17505758507279712015,13972639674945743617,3009013416405627113,13385432741376174770,16135178247834354654,11280650244418353427,14047002882812382443,11276041673823678719,13371795996486183836,4268050993152496049,2489518755300957986,14893881274864628459,772581243151628484]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w5,w0,w310,w353,w3,w27,w70],[w5,w0,w310,w3,w27,w70],[w311,w5,w0,w353,w3,w27,w70],[w5,w0,w3,w14,w27,w159,w70],[w160,w5,w0,w3,w14,w27,w70],[w5,w0,w161,w3,w14,w27,w70],[w97,w5,w0,w3,w14,w27,w70],[w18,w5,w0,w353,w14,w27,w70],[w5,w0,w353,w3,w14,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 459 [12879084040110387899,14031816957920522935,13743785063659284680,13525067157292065259,12388183401958341566,13514382997619117291,17429689114084223884,13195172060087429889,16870056761123518321,11258480005491695217,1202779059921255346,2938812205776183819,1432671548129600235,2516171047567675062,2823192636829516428,17004251560986528620,14965724040421919758,13600800216924009668,1981504037902679993,14967941783793676727,11365180261914559176,1953292026291994041,13924566758083129271,3258123427840332767,11618711723094933499,3313325844121472076,14469992482214743180,17781258906740996936,10127660622410434349,10132144847978678572,10131862815719025548,18157347604033686475,10123103146989054939,13600329775564172046,13600517642535220574,2011838817152649662,16995454677950130958,14322980493852404620,14537882074562091734,14467469427463863993,16333337526204418742,9413450399624112,2161935288403758002,12833987568212369186,12485294715287531953,17045258920378704571,3312336800550798476,15563736271178988647,10122982060855168140,10136384073074777244,14315408614062868676,13316508028726126184,9003045268852105930,11203832438260210605,48321165176835212]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w123,w5,w0,w353,w3,w14,w70],[w5,w609,w0,w3,w14,w27,w352,w70],[w4,w5,w0,w3,w14,w27,w610,w70],[w5,w0,w3,w14,w27,w611,w70],[w5,w0,w3,w12,w14,w27,w352,w70],[w4,w18,w5,w0,w12,w27,w70],[w5,w0,w3,w12,w14,w27,w65,w70],[w5,w0,w3,w14,w27,w612,w70],[w5,w0,w3,w188,w14,w27,w352,w70],[w4,w24,w0,w3,w14,w27,w352,w70],[w4,w60,w5,w0,w14,w27,w352,w70],[w4,w5,w80,w0,w3,w27,w352,w70],[w169,w4,w5,w0,w3,w27,w352,w70],[w4,w18,w5,w0,w14,w27,w352,w70],[w123,w4,w5,w0,w3,w14,w352,w70],[w184,w4,w5,w0,w3,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w352,w70],[w230,w5,w0,w3,w14,w27,w352,w70],[w60,w5,w0,w14,w27,w352,w70],[w5,w80,w0,w3,w14,w27,w352,w70],[w5,w80,w0,w3,w27,w352,w70],[w169,w5,w0,w3,w27,w352,w70],[w393,w5,w0,w3,w14,w27,w70],[w5,w167,w0,w3,w14,w27,w352,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 497 [11212744331041156011,5382943584843246507,8970175597129676101,12356802791930113453,14396524441346219164,14608054770358463305,12334282593164934648,13749410293724523900,17022217873357258685,13386590505060381691,8875428411235801532,13220232832744482743,1043325199320986290,733009280805746651,15802562723280810719,1707070397038925595,12250393377104977665,3108242322981851531,9061161870434190413,16119727955056727835,1043559348035984276,14639842805866527547,16693431134312975147,11728148492891946416,5742878694262762905,1349258194959265004,1129014822218595755,17370219592468082161,14184776279248854800,6922663727395196004,14352396534301141965,3313727646008405211,13507103487145414615,8185418625236972767,5712901609243077915,18193699154076564634,13599940552496540780,12388254322554632154,12361725105563970429,16051884275599914960,13200681626485703879,18201066932414389105,16124228920896303135,12758481875980319415,16950225512125415658,18353211659181612876,10231081805229566736,13067434772822469628,13024890354639365322,7011064467440923841,5542589647913986913,5498046931862340092,15842419689525657871,13743219966776164281,15814367062365273533,17072174408814812057,14133385714795749099,5926168381975219910,18357727284571553273,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w18,w5,w0,w14,w27,w352,w70],[w5,w0,w3,w215,w14,w27,w352,w70],[w123,w5,w0,w3,w14,w352,w70],[w5,w0,w3,w14,w27,w394,w70],[w184,w5,w0,w3,w14,w27,w70],[w5,w0,w181,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w109,w70],[w5,w0,w3,w14,w27,w109],[w397,w60,w5,w0,w14,w27,w70],[w397,w5,w80,w0,w3,w14,w27,w70],[w397,w5,w80,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 440 [925451083531095757,13171654558588432752,17344699947511177068,1977560479463916093,5518862320459848524,13977416175530222559,13815350389870378096,12882877666366123961,15802484776221146831,5497957672664436395,7667991399934720987,12884713631595359739,16779231013355253455,18143519377037636528,15847212557681848893,1977563731849894892,18153144313208171564,13600800197278952955,13816678330021165199,8989114203377745075,15505329196715416347,12746524959837130541,18123609562200724191,12682674467742214651,16114510580922179342,1060826134691625763,13222213033244143819,15851540233384476337,54674250428853388,10577033778532237452,18353222585441374238,16302450847368598077,10168568091878894592,17455373499499667693,3241233753985314124,18123609558129827835,648115048374205420,16083266795862880736,17053815939533161523,4466082314407705595,17717305236166585203,17640529048484483901,18358021404719096637,11172361812696693635,12684709270096053007,2539459340913017522,11240136513164394651,9011327993781072352,16085623340197981053,3737801989677103651,13705544365726604035,12948898623247811066,4268194100659748538,17931839364437638315,15762528460425872189,18428987750654198976,16125906685382118416,2870017992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w397,w169,w5,w0,w3,w27,w70],[w397,w5,w167,w0,w3,w14,w27,w70],[w397,w18,w5,w0,w14,w27,w70],[w397,w5,w0,w3,w215,w14,w27,w70],[w397,w123,w5,w0,w3,w14,w70],[w5,w0,w613,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w614,w70],[w615,w5,w0,w3,w14,w27,w39,w70],[w615,w18,w5,w0,w14,w27,w70],[w4,w5,w0,w3,w98,w14,w27,w70],[w4,w18,w5,w0,w188,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w355,w70],[w4,w5,w0,w3,w188,w14,w77],[w5,w0,w3,w188,w14,w27,w65,w70],[w5,w0,w3,w188,w98,w14,w27,w70],[w5,w0,w3,w98,w14,w27,w70],[w97,w5,w0,w3,w188,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 497 [16950226611809831963,13899549140948106219,5524525088876918996,5524697716381011230,11007840655513521660,10861877317714283579,31540706637050011,1953162607424954123,2584785690391480176,15686051592233238014,14858464915730583561,8735985785701069284,700709905198401307,13068618165136456699,18157289297642479546,13812878568985398828,18356935662125510582,3282295423249362400,11435682045549785321,1058346915519631374,10136211791435066268,9132378382628860139,18157347604034138551,13838102513526279387,987655294440672264,13901270625026878379,8194027740145233924,18098890398845671707,13014395304977972203,12990352619501963449,7453487186194402000,14461070225572913228,16477698709824478794,3187395345945376449,3142329038518459465,13874258443737710065,8277339304241474330,13899397708210167743,3311531784752086526,17044907071783060488,17044870177000561710,14272997879877059820,4890702500003236297,6672398323038284864,14189976320673111035,14896159102338517193,14462097733483678153,7848539312699489786,14496220333411824351,17201719550321807026,13743237576963770048,12883024809902913738,13170995667353915065,18148224131642013566,16108438614019005435,14102068173951644483,16968556846727952570,4689557720732]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w5,w0,w3,w188,w14,w27,w39,w70],[w18,w5,w0,w188,w14,w27,w70],[w5,w0,w3,w188,w14,w27,w355,w70],[w5,w0,w3,w14,w27,w355,w70],[w184,w5,w0,w3,w188,w14,w27,w70],[w5,w0,w3,w188,w14,w77],[w4,w5,w80,w0,w3,w27,w65,w70],[w169,w4,w5,w0,w3,w27,w65,w70],[w123,w4,w5,w0,w3,w14,w65,w70],[w4,w5,w0,w217,w3,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w418,w70],[w4,w5,w156,w0,w14,w27,w70],[w4,w156,w0,w14,w27,w70],[w4,w5,w0,w391,w14,w27,w70],[w4,w60,w132,w5,w14,w27,w70],[w4,w5,w0,w356,w3,w14,w27,w70],[w5,w0,w356,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 497 [15320291813575396754,16105992432327064376,12398000397942998339,13027539613646302231,10064713580088975436,14179153177919276972,5063135892140146788,15194827189880570847,16101177124642996158,13901119776939237298,16119725358323839924,1977881615888528066,14524372401098043831,17067321886860562354,14429513394181500205,16473214076070001102,14612132090947841520,4606201649307367610,2611517981772893896,1431938239501124575,18359128161612581055,3406107269774458755,5205895393507761728,16735354824973650718,14429405130082795201,1012682155059526330,14255137023566236770,14165708226684696270,13329268111077656246,13236198198160165197,1010424806400593863,414432345496158722,16081048921618296924,4463605734842943555,13865576103824628884,18229453894384594982,3011149467300126656,2496188244683676828,14253828841917858783,11250727013587600839,2792913632655326706,11253284610877078380,278961067868847260,18229464595211685418,3103750611849612171,2460639647688602689,10064325937940574763,3189638788895871371,10035317473764500146,14637456914556595083,4890675668483582763,12951424251444638253,12876387455043760818,3108243200940292280,13385465288539157035,13816400559000220348,12962125755437333951,146322104]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w4,w5,w0,w3,w14,w27,w372,w70],[w4,w5,w80,w3,w14,w27,w39,w70],[w4,w18,w5,w80,w0,w27,w70],[w4,w5,w80,w3,w27,w39,w70],[w4,w5,w0,w616,w14,w27,w70],[w4,w132,w5,w3,w14,w27,w39,w70],[w4,w5,w0,w3,w617,w14,w27,w70],[w4,w341,w0,w3,w14,w27,w70],[w4,w18,w5,w0,w14,w27,w39,w70],[w4,w342,w5,w0,w14,w27,w70],[w4,w5,w0,w3,w170,w27,w70],[w123,w4,w5,w0,w3,w14,w39,w70],[w4,w5,w0,w3,w14,w27,w375,w70],[w171,w4,w5,w0,w3,w14,w27,w70],[w4,w357,w5,w0,w3,w14,w27,w70],[w357,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w84],[w4,w5,w0,w358,w3,w14,w27,w70],[w5,w0,w358,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 492 [13598259720199313147,12841107999233127097,1719886735258147771,3158217344303554993,17448937130540916494,1015764843025609277,12889631010935976235,17603377634275558066,11257629139401892925,3912586167864736668,1147170225548887007,17343096262594511665,8939917736559497876,15064423041638243452,2494039890347479255,8264792384744791708,2500105516999160087,3155839764097215275,1856114959523791073,12758534792962342269,13098102409781492156,13099119101053681599,15472068427786270156,10168682718621136855,12847367586749058429,13380524227186569234,13518657240361021689,11194993806245886907,12989114885010607003,15548321178369883430,9046925148821714903,845475011705408893,18157219757784480895,3154756910997743798,2173850740723518238,18157164105210473355,12433186544328169923,4890772412583330783,4464417001181058741,2069889375645579764,2630910476950674475,15823920431661566876,18148224131526238923,17015334055700126715,16329098002214084386,12838014050478467521,12733842563211178531,3009910645722941360,16329098002230861582,12838006491333929409,14638531534096288203,12948477622291766172,14466092415166069548,14637433392261272264,13194169755867603596,3364966039300325309,37727931422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w4,w0,w378,w3,w14,w27,w70],[w4,w5,w0,w379,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w380,w70],[w4,w85,w5,w0,w3,w14,w77],[w4,w18,w5,w0,w14,w77,w70],[w123,w4,w18,w5,w0,w14,w27,w70],[w123,w4,w18,w5,w0,w14,w70],[w4,w618,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w14,w619,w27,w70],[w4,w5,w0,w14,w101,w70],[w620,w123,w5,w0,w3,w14,w70],[w184,w123,w4,w5,w0,w3,w14,w70],[w184,w123,w5,w0,w3,w14,w70],[w205,w123,w4,w5,w0,w3,w14,w70],[w171,w123,w4,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 470 [12733842580194402875,6155073467350726576,2723747767068542076,8946033295182474187,16328709999125283964,16084518867219755952,16328660412687562275,3110654883068517953,14607921957128424395,17383325796644359769,14575762614819403076,11285051446287442883,11285149788183764036,18338529637941390836,17922578056045249767,9216604439619869927,12487149883127934126,8028414787170487213,16086932494800557817,5386561043298826051,18070898876005006020,10877398967110643094,3103097975959460868,14515009980463367846,2288383566679425476,4340533963785812684,14576935578718480566,12442472832735688298,14464093819625016971,14344452700273079370,1234624683617776314,2499826839949388843,11185167845292720353,12433184238481712095,3358519408242420422,16624082859287766235,2180843624194558129,11208091657692135307,6794463692398388254,3313347206372462331,13812878568985437802,18356935662125510582,3282295423249362400,1144195500164859352,13041293708287200990,18124168988694919311,16121310692094242093,16122340273056529918,15601277817173634994,15407615666890533554,18116821286011031253,17922853233854511963,10782507922493]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w4,w5,w0,w582,w14,w70],[w5,w80,w621,w3,w27,w70],[w5,w0,w3,w14,w27,w398,w70],[w5,w0,w622,w14,w27,w42,w70],[w5,w0,w622,w14,w42,w70],[w5,w0,w3,w14,w27,w623,w70],[w15,w5,w0,w3,w27,w413,w70],[w230,w5,w0,w3,w14,w27,w400,w70],[w5,w80,w0,w3,w27,w400,w70],[w169,w5,w0,w3,w27,w400,w70],[w5,w0,w3,w14,w400,w39,w70],[w624,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 410 [5240724079826809060,12964088606878559038,10024620374944828104,12818523937152092591,13236615171951741640,13020437259096208311,13395811368182266554,4465239533691581154,9125386532336597765,16103600345981905787,13526482039765184595,18427529814827842740,13020389326305301821,14033991323006515121,1347468650148052144,3160166915792120754,9861614062844762894,1282137339529311713,1347453885123518923,12878935606039798059,3160135145053961755,281674955412912171,12948108081381441968,8264879041207317435,14033472293086279451,3106106567988508850,3101584979425778731,8048691557369018142,8911265682380307675,4285007239780739915,6043632217331823543,377727082319820723,12766345579923733307,8603745905087556370,13122165940703834598,7761870084371807073,14218358556741802929,3836494826054797233,2046599313575607163,5438016608070733435,885814998385013687,13527629639100251577,9058840777265035211,13240214305053396407,13023197256687347643,196]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w5,w0,w3,w14,w400,w42,w70],[w625,w5,w0,w3,w14,w27,w70],[w123,w5,w0,w3,w14,w400,w70],[w5,w0,w3,w14,w27,w401,w70],[w626,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w627,w70],[w628,w5,w0,w3,w14,w27,w65,w70],[w190,w5,w0,w3,w27,w70],[w269,w15,w5,w0,w27,w70],[w629,w15,w5,w0,w3,w27,w70],[w15,w5,w0,w3,w23,w77,w70],[w123,w15,w5,w0,w3,w23,w70],[w230,w15,w0,w3,w14,w27,w65,w70],[w15,w5,w80,w0,w3,w27,w65,w70],[w169,w15,w5,w0,w3,w27,w65,w70],[w18,w15,w5,w0,w27,w65,w70],[w123,w15,w5,w0,w3,w14,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 479 [13020673559626453680,12876548810984864690,14297169266455261884,14631770446013575857,16769303556547619787,12951151533891509008,9060594528076657343,3100924893105862443,1020925937584909056,10019994097670659067,8824674947434322315,13176191544332569132,5238999236410154157,4989419921825708683,15825009089393642028,4254840739606605514,13311710074283018764,9057246514342766780,13901049399605382586,1983866077315325857,16108245342508289083,1953292013390050643,13889605905654200999,11362838177628338849,8625439693739636699,1041101939732034231,13415145831481063387,801108221187245574,2167270142833020219,12287295287088510166,801101875231451469,7485277299746933579,16259470138320442335,804737717297590319,793693200394683915,793693190359485184,16099454646207515467,17036083708154858323,795762860759911287,11869911992795993836,5434309331213696502,13059865573021425894,2191196700635739787,12157672063476999354,14212784042337878218,12347936446829677116,6689320942831787875,7357576032415369463,482701096927015019,822763911129727072,10861182340256497852,63414411113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w205,w15,w5,w0,w3,w14,w27,w70],[w230,w15,w5,w0,w134,w14,w27,w70],[w15,w5,w0,w134,w14,w27,w70],[w15,w5,w0,w3,w14,w27,w418,w70],[w230,w15,w5,w0,w3,w27,w266,w70],[w230,w15,w0,w134,w14,w27,w70],[w230,w15,w0,w3,w14,w27,w418,w70],[w205,w230,w15,w0,w3,w14,w27,w70],[w15,w5,w0,w556,w3,w27,w70],[w15,w5,w0,w3,w27,w372,w70],[w15,w5,w80,w3,w27,w39,w70],[w15,w5,w300,w0,w3,w27,w70],[w15,w300,w0,w3,w27,w70],[w15,w5,w0,w630,w27,w70],[w15,w5,w0,w3,w27,w631,w70],[w18,w15,w5,w0,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 410 [12802725609219546908,12700340381949963784,15615177125971353352,12736726068376416266,16771215756604143800,4368767097297932208,12433220773393421279,13978082027644169645,10035299299956132608,2062914473730682159,13216688441992963039,3110710938554315696,7196518404422572827,13234437919306806721,6138660511462699952,13021530215046654763,13449844030623035568,13526477607472967856,8897764029015504423,4014871467099126582,18139293923737425843,13496086755309013960,1949015254915287883,8897717699849435950,14105492068489093387,13889405634087448771,12733848453804777904,4340479826272329235,6657412113616276347,801096216707384909,9085925059322055547,796603922921013446,13142595781303958331,13237553010172125879,7266195426493196208,12817539261162851340,16247592433186027440,12804209561892031589,6128950156671542195,1954025061093891089,1346889317556013851,5416441784801943851,13198776308615788075,2934060777166547826,12761988289254896315,146449128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w18,w15,w5,w0,w42,w70],[w359,w5,w0,w3,w14,w27,w70],[w359,w5,w0,w3,w14,w42,w70],[w632,w15,w5,w0,w3,w27,w70],[w139,w15,w5,w0,w3,w27,w70],[w327,w15,w5,w0,w27,w70],[w123,w15,w5,w0,w3,w266,w70],[w15,w5,w633,w0,w3,w27,w70],[w15,w5,w0,w14,w101,w70],[w626,w123,w5,w0,w3,w14,w70],[w205,w123,w15,w5,w0,w3,w14,w70],[w269,w5,w0,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 446 [3322725423815707409,12839247751756701995,194828249349927650,12878935605242629040,4258997989622397739,12951151532583140316,1953273046898687155,15792732784081729323,194412053470653579,15874673078797306638,13673790492449123115,14639834302905728507,7722490131196402635,52789239211764497,10019949187585728299,7718654153629350699,3110697800787782443,8579650907495173003,16260104347318688539,12732153049841253025,15402505002844385552,18356977491267404052,12731924293410182717,14106037281838117563,5578658893240776883,6968388822195487958,4394121215066455051,8614010084432671174,4362734081287627238,17566484838796846047,8520237058772198973,12734673839178872759,3797069033662786400,12963808664431082891,2056891063505840313,17058908935757201864,7749440477790096317,5443597527461628702,13568056273521174155,13310026459190664267,10023918255586286696,18105891123997738666,9846074643560259467,13961668693233479610,14601174263150457280,14636449116258188785,6922790857775933109,12732996343473004558,13122189396736433252,7947528215224417]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w5,w0,w3,w410,w23,w27,w70],[w629,w5,w0,w3,w14,w65,w70],[w30,w269,w5,w0,w14,w27,w70],[w269,w275,w5,w0,w14,w27,w70],[w5,w0,w134,w14,w23,w27,w70],[w223,w5,w0,w3,w23,w27,w70],[w269,w230,w5,w0,w14,w27,w70],[w230,w5,w0,w3,w14,w411,w27],[w269,w5,w80,w0,w27,w70],[w269,w5,w0,w14,w77,w70],[w123,w269,w5,w0,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 362 [3102531201884691227,8520237057454783990,13672848047159877862,12746977370268610993,2016323985675602788,821514479387919899,4325151205629145163,13141615890243853372,14141492051992233572,1953220881551504323,4327044706027554364,14462688776894070846,12453594206523394826,12878244877932735644,2282442104494140482,14144333935432231628,8340920546228285674,15437763115212851127,1446414049393519403,12953412769897596076,13898587578375654592,13862574187765167045,13971221636402957507,18070074259838919628,6636928423269549629,872603403563047724,14568085057174211340,359744582917016770,1012178453743541771,2003042166097884342,13172006412756060942,10055320451193529284,16412214633483869771,4350032298060670129,16594408089330169374,1036890471116424137,5461965072929369260,14720893051174544444,16412924999481707468,1755253876092100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w123,w5,w0,w3,w14,w411],[w5,w0,w14,w23,w101,w70],[w5,w80,w271,w3,w27,w70],[w5,w271,w3,w14,w27,w65,w70],[w230,w5,w271,w3,w14,w27,w70],[w5,w271,w3,w14,w77,w70],[w123,w5,w271,w3,w14,w70],[w24,w5,w412,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 325 [4340527115556134428,10037341372343346907,4340531498802982060,14298025895788301226,2178803677657971875,10033569952206383722,3667701830311339702,7754743230643876582,7387739693806891238,4254506622053457436,14106343609893347809,12961744604391072188,13149979598172500144,10849335028049798084,13020106958412617230,13122187561479333040,4331403170490902929,1036917602204565689,13957134361977381855,14486122933201411171,13835308523831508115,4368036349499192259,3331676795364592414,2188876822308316747,14612458697002458684,922194548879680449,4484571737846885451,4352390651397786699,1016515844269434462,7197098600017115915,4358191103064924027,2167895248446520124,1707061899042716427,13316072195710]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w5,w412,w3,w14,w27,w65,w70],[w286,w5,w412,w3,w27,w70],[w5,w0,w22,w14,w27,w65,w70],[w230,w5,w0,w22,w14,w27,w70],[w5,w0,w22,w14,w77,w70],[w123,w5,w0,w22,w14,w70],[w5,w0,w3,w14,w634,w77],[w24,w190,w5,w0,w3,w27,w70],[w16,w5,w0,w3,w27,w413,w70],[w635,w16,w5,w0,w3,w27,w70],[w16,w24,w5,w0,w3,w77,w70],[w123,w16,w24,w5,w0,w3,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 372 [3725386614821184233,7039379109572534374,2025610006983132699,7366494155488762965,801184306220317451,4340375057695050547,12952552688300712220,10849335025135509808,5407498290650846734,14310499397425758566,14703007868903473601,1962462919214042060,11295284471517297691,4340418970277985424,14548469078280642123,5417333915279208931,11412653361254688326,12746942205120093244,14463515583347215556,14176422003955098563,14140289371806786508,14612124586871644899,12963114808684472506,7256112371579183588,8206033853255400606,8824368987150268283,8622737493586993594,7332957605787578598,8553679622188505883,825978852502608999,7384631315799635755,12747058955238925867,10044901513070796996,11594072388164806283,12296302502569478940,13431489167276903996,2341185716]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w16,w18,w5,w0,w27,w65,w70],[w16,w230,w5,w0,w134,w14,w27,w70],[w16,w5,w0,w134,w14,w27,w70],[w16,w18,w230,w5,w0,w27,w70],[w16,w5,w0,w556,w3,w27,w70],[w16,w18,w5,w0,w77,w70],[w123,w16,w18,w5,w0,w70],[w16,w5,w0,w14,w101,w70],[w5,w272,w3,w14,w27,w39,w70],[w5,w0,w3,w14,w27,w636,w70],[w5,w0,w3,w14,w27,w637,w70],[w5,w0,w3,w14,w413,w65,w70],[w230,w5,w0,w3,w14,w27,w413,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 396 [13812785574897018550,13899804329446414086,13962854614090582785,11305792053020052129,17743615249036184394,309071119306759168,17342311091224572076,4823508630266101826,11802468751531341740,13885136511054920782,867512596027191488,4268017214733889184,13448507938241032423,13020596874929906097,16620088464604089124,2182872133684600847,7371036496597263334,16599736194497789034,14107029112823102624,11867196969303304803,521842176759129694,16072900341512614374,2182869679139087219,13122957281180693222,12818966495472852580,5470531297465871974,13239932988863511419,13238252548493400957,12733003787350553787,16695328821848622256,13597699543414132660,5412044410080443579,3182932283589622555,13361049024085072652,4255544494409849745,3137877741114440635,1047978802437797646,13670354908665818156,13025755614088443503,15816562707005421247,8349668517569476396,14967280340400209845,2747800451]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w5,w80,w0,w3,w27,w413,w70],[w169,w5,w0,w3,w27,w413,w70],[w638,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w413,w42,w70],[w639,w5,w0,w3,w14,w27,w70],[w123,w5,w0,w3,w14,w413,w70],[w5,w0,w3,w14,w27,w193,w413,w70],[w5,w0,w3,w14,w27,w193,w70],[w640,w5,w0,w3,w14,w27,w70],[w5,w466,w3,w14,w27,w70],[w5,w0,w416,w14,w27,w70],[w5,w0,w3,w14,w27,w467,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 457 [12906019910269449431,13020665972727723633,12084204207625188279,1055938742899094202,7039661092625082965,8879721196776900123,7456749025140374331,15783722354751118364,13219155329470397435,8867265833600859067,13892962395933629303,12819413536227771074,13025169570028369083,12877113728502455069,12876556284361685819,7620005618056475324,1044187216436441542,13297085375574690763,13527603533039120616,13669189973930327987,13308914016265382781,12876560653064780210,12745954128369463531,13240496905142842040,14352025090914824647,2063719239509648994,13441917453601624261,14568167594910276525,7113844490098156226,5133540325355923303,13961662682550295324,13507385616805970864,2056924626038272195,14688276864177245131,9057246514342775691,13901049399605382586,9345453766623879073,14666970316447419451,11659743550344638903,12820090675442490396,14803577297019515367,12819248034880015029,4479742913330183031,16335092083366719978,6694387497010404977,16696949514189320682,16653926467115622049,4385165573957041829,13220232832744482743,15784679898758296242,2863317503147447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w30,w641,w5,w0,w3,w14,w27,w70],[w5,w642,w0,w3,w14,w27,w65,w70],[w230,w5,w642,w0,w3,w14,w27],[w24,w275,w0,w3,w14,w27,w65,w70],[w24,w5,w80,w0,w3,w27,w65,w70],[w169,w24,w5,w0,w3,w27,w65,w70],[w273,w24,w5,w0,w3,w14,w27,w70],[w123,w24,w5,w0,w3,w14,w65,w70],[w24,w5,w0,w3,w14,w27,w130,w70],[w24,w5,w0,w49,w3,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w196,w70],[w30,w24,w230,w0,w3,w14,w27,w70],[w30,w24,w5,w80,w0,w3,w27,w70],[w30,w123,w24,w5,w0,w3,w14,w70],[w24,w5,w0,w3,w14,w27,w643,w70],[w24,w230,w275,w0,w3,w14,w27],[w24,w275,w0,w3,w14,w27,w643,w70],[w24,w5,w0,w134,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w418,w70],[w24,w230,w0,w134,w14,w27,w70],[w24,w230,w0,w3,w417,w27,w70],[w24,w230,w0,w3,w14,w27,w418,w70],[w24,w5,w80,w3,w27,w39,w70],[w24,w644,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 371 [13668679122336554012,3202841279666960015,3216352598719105884,868817289321956042,4229894453135641514,1003305119902298551,1977563354985773323,13284618042109640118,8349458951022950815,10504773458239897087,7449996034647651932,9735505522211025081,17758169881406965292,4110388147127851069,13329274176606471417,11109302877331944397,13898210269131461948,12433191450284444325,48489062411775371,12990841863621828491,17919975786882454984,10055262178191826113,14463504698942303367,12505104462269565113,12863370750346365788,12505242020831676600,4368713856324438954,12157663473547566250,10024515843818038730,8897770407424731676,2863083970633382703,4014876293906019510,13240239546274502579,13526104911903775675,14173044290492873652,12733848453804777904,4340479826272337427,801101874694580603,9085925059322055547,52015907014]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w5,w645,w0,w3,w14,w27,w70],[w24,w5,w0,w14,w101,w70],[w640,w123,w5,w0,w3,w14,w70],[w425,w123,w24,w5,w0,w3,w14,w70],[w205,w123,w24,w5,w0,w3,w14,w70],[w5,w0,w3,w14,w196,w65,w70],[w30,w5,w80,w0,w3,w14,w65,w70],[w30,w5,w80,w0,w3,w65,w70],[w30,w169,w5,w0,w3,w65,w70],[w30,w5,w167,w0,w3,w14,w65,w70],[w30,w18,w5,w0,w14,w65,w70],[w30,w5,w0,w3,w215,w14,w65,w70],[w30,w5,w0,w3,w14,w130,w70],[w205,w30,w5,w0,w3,w14,w70],[w646,w5,w0,w3,w14,w27,w65,w70],[w18,w275,w5,w0,w14,w27,w65,w70],[w5,w0,w134,w14,w27,w65,w70],[w223,w5,w0,w3,w14,w27,w65,w70],[w5,w0,w3,w14,w418,w65,w70],[w273,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w232,w14,w27,w65,w70],[w230,w5,w0,w3,w14,w27,w130],[w5,w80,w3,w34,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 467 [1021028194571751865,4304239733301275499,12805927451244587979,10077695933709802353,1061490220065303596,16612524543462546987,12919573388339131568,14463511074235331560,15052917509998517377,16624592784115414203,13022361396141668529,13165348497953379944,7045471948959236548,4362484670475580956,9964417260145657222,935372714795531176,12257859325892697116,4052668367973375772,12812662836928593035,17342101805652807101,9430655646454270013,9933677223171490783,10989873292940015852,4233317314465874715,14099413888105034163,14296032427501794100,7376392294166324431,484519780500110412,16171098317873946211,3192093627765802594,13288833359792210911,8664354952911293885,13595106915633388507,16788130262289056735,18133812029595091648,14246495923641313294,7189863882532304068,13897270376113242560,17709782938574975205,12996335083922110525,5683223665392007880,8342555662117176772,5497869691756853467,15817431033247919099,6186688906738072456,17705562752306890120,13547984667700942909,9288048290531293316,12882595674315326431,3196576958654100917,7740487485124018888,3108828431584586888,4785]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w5,w80,w3,w34,w27,w65,w70],[w273,w5,w3,w34,w14,w27,w70],[w5,w0,w3,w164,w14,w27,w65,w70],[w5,w0,w3,w164,w27,w65,w70],[w276,w5,w0,w3,w27,w65,w70],[w647,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w440,w14,w27,w65,w70],[w5,w0,w3,w34,w14,w27,w130,w70],[w5,w0,w3,w14,w27,w648,w70],[w5,w0,w3,w649,w14,w27,w70],[w60,w273,w5,w3,w14,w27,w70],[w60,w360,w5,w0,w14,w27,w70],[w5,w0,w3,w14,w65,w372,w70],[w5,w0,w3,w14,w27,w650,w70],[w651,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 484 [12914830472826260907,18166026912586218291,16943881441229320755,6581266877856832347,18143819737925892923,3110839362914077675,7740618333722733380,10158990375148804878,14410249695060281003,16480558558286541182,13024355905887581746,18068378730884699830,17778731952597546819,3343565036363688771,1037165908736456291,12797847283035753227,10503453992905231465,11203189776871709659,11230739263662001691,16977422067706899500,6677690821621017835,13742099582637267721,12834405983215794867,6788547153724218153,13024326332856912715,18130309008031694772,1966695837509317391,4277060840141307827,12955464411232711603,5425601474892336700,13375047795412624235,3946097984697189821,12948890435457346652,12877696456462351550,7725560899053204546,3529055973070822195,43800129577917435,14685002520833293467,12365524668170103707,5834377866078100224,13642493971765464828,5420991508752078436,5438091550627068747,6574010481195567923,12905942368897053531,13600796880883370801,9202834525442915519,14246490887758657307,13957708292612797122,14671491507724946996,13375048223403652279,17026771835032880573,4306773597192643516,23326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w5,w80,w0,w232,w27,w65,w70],[w18,w5,w80,w0,w3,w27,w65,w70],[w5,w80,w0,w3,w14,w65,w42,w70],[w360,w5,w80,w0,w3,w14,w27,w70],[w5,w80,w0,w3,w410,w27,w65,w70],[w5,w80,w3,w27,w65,w125,w70],[w5,w80,w0,w3,w65,w42,w70],[w360,w5,w80,w0,w3,w27,w70],[w652,w5,w0,w14,w27,w65,w70],[w300,w0,w3,w14,w27,w65,w70],[w644,w0,w3,w14,w27,w65,w70],[w5,w0,w630,w14,w27,w65,w70],[w5,w0,w3,w14,w27,w653,w70],[w5,w0,w3,w14,w654,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 468 [5475302304578751484,796657731060938510,13020105193849572427,14177263440409644996,3516744694107194559,1211675951897515799,13529587004805845983,10655250620250012623,4295076401342255794,3286221940921416653,4463511295929187820,1980260250721123113,5506834464189402163,10655319889877466188,3869703814827428915,3745883535842849715,16369233010208189197,3801569206729587377,4466092819020977587,1056957965218296649,5836598808734328241,14894973932543949627,14605490022115423167,5836612088538012351,18216493217724662495,5832706622077304316,4466092879576562940,18181312917536549705,5505113645553970027,13122192649382572774,13962218506725772385,7907671949089551973,3725386626948249115,8889092676462726246,6132808016017339931,12915025662726347036,7040816172863874611,7399912617680476443,4265947774759357454,13899967834572613299,14275392353628960692,12746977072075512932,7150365691825294959,13814681682387365814,13961659102803663729,13668906575092368066,4265953616370494897,5520229638265882211,15809353557069929334,127820615470865305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w169,w5,w0,w232,w27,w65,w70],[w169,w5,w0,w3,w65,w42,w70],[w169,w360,w5,w0,w3,w27,w70],[w132,w5,w0,w3,w14,w27,w130,w70],[w5,w423,w3,w14,w27,w125,w70],[w68,w5,w0,w14,w27,w65,w70],[w5,w0,w3,w302,w27,w65,w70],[w303,w5,w0,w3,w27,w65,w70],[w5,w0,w3,w14,w27,w130,w125,w70],[w5,w0,w3,w14,w27,w65,w329,w70],[w5,w0,w3,w14,w27,w65,w655],[w656,w273,w5,w3,w14,w27,w70],[w5,w0,w3,w657,w27,w65,w70],[w5,w128,w0,w3,w14,w27,w65,w70],[w5,w128,w0,w3,w27,w65,w70],[w5,w0,w424,w3,w14,w27,w65,w70],[w18,w273,w5,w0,w14,w27,w65,w70],[w5,w0,w3,w658,w14,w27,w70],[w273,w5,w0,w3,w657,w27,w70],[w273,w5,w128,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 496 [1036309620586754278,7261122789333067340,12257703504956363969,7420916181648007964,13928591395847556173,5484289672408331471,16551223160386505745,14762731326419222960,14178385778160264735,6129140500466311108,2232833224016265157,18181312916304944972,13212413468340110607,16950059894611577712,8736419997692084147,18426125755512212299,5502061409069664573,6659693532069718860,16090424664757566222,9889341534137271187,13028635408033643515,16139547564603396031,13813865860815632787,14181474310685077732,18119866687178588084,10655512260178326711,1973058648325208746,5407498288447336678,13963124113200060155,4466380839630128065,13060965799296229273,14091692580584536159,5426344640128594866,18096584028507583291,12969013117445453490,4004790699268855221,14174995936553691996,13971924939322144702,7370997632063442532,7040845229943690828,13813036777658762828,5440286454073897917,3523150560501875895,14972989674321005238,8926184990911739076,3146657060145036108,7753135509121736428,13024609953284015024,12950579813696191428,13816127461759763385,16840869656071163580,13194169742883665601,14396234233495269389,16963956705638899895,16936713609343712945,5470481891608771644,1993770047350131507,29069981516]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w273,w5,w128,w0,w3,w27,w70],[w5,w128,w0,w3,w27,w70],[w659,w5,w0,w3,w14,w27,w70],[w5,w0,w424,w3,w14,w27,w70],[w273,w5,w0,w232,w14,w27,w70],[w18,w273,w5,w0,w3,w14,w27,w70],[w18,w273,w5,w0,w14,w27,w70],[w273,w5,w0,w3,w14,w42,w70],[w273,w5,w0,w3,w215,w14,w27,w70],[w123,w273,w5,w0,w3,w14,w70],[w0,w378,w3,w14,w27,w65,w70],[w660,w0,w3,w14,w27,w65,w70],[w5,w0,w379,w14,w27,w65,w70],[w5,w0,w3,w14,w27,w661,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 441 [16941217210847456379,12879932931853967339,14895878619283766983,14899823804427449150,16695019171357817534,2208099512590918320,12962127079768224183,16335094671375267767,14653564600427314851,9129044653923605403,17780463936248323511,12949458867357183153,6569726202505626549,14667269114646285102,15806328315250325451,4464676688642202603,5425724183974665145,13898588626526956747,14394708102383449974,13169852158515266742,13600533124629382324,7740644784384817593,7353053747293787927,5407540785686727691,14174722620166107312,18103834643696575675,14684949819964509179,9766647197953067,12928484221316007618,12913709984922154678,8194084277411366325,17000199148472098604,5996174454577399219,11865714282248657883,3183019825222108843,2268744781097839451,14822247643493375547,13669334430361304501,827372766468945076,6581266877773974395,12696688840710675419,11028043401787212548,4482967522350839219,2644936085464103755,7723875330564928155,3191748345672873395,13816115648747221699,13093084732640164284,95601349]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w662,w5,w0,w3,w14,w27,w70],[w5,w167,w0,w3,w14,w65,w42,w70],[w360,w5,w167,w0,w3,w14,w27,w70],[w85,w5,w0,w3,w14,w27,w130],[w123,w5,w0,w232,w14,w65,w70],[w5,w0,w232,w14,w27,w130,w70],[w205,w5,w0,w232,w14,w27,w70],[w18,w360,w5,w0,w14,w27,w70],[w18,w5,w0,w3,w14,w27,w130,w70],[w18,w5,w0,w410,w27,w65,w70],[w663,w18,w5,w0,w27,w65,w70],[w123,w18,w5,w0,w14,w65,w70],[w18,w5,w0,w14,w27,w130,w65,w70],[w18,w5,w0,w14,w27,w130,w70],[w205,w18,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 461 [3687388007728657331,8192531282280565548,16382736638521612763,7712051193257964723,4272952733390338864,5832331970607815564,13165631970375144415,9493504132505961909,6574036353839684523,14035517213056695355,127439720322697906,14173337934010270148,14038929783746184372,15653933707258405585,2045870889821290948,14321647753771032508,13532386469029334977,2036109835216473036,14813428919775790084,14749487545367716292,14684914903186010836,2025577616835195319,1016771300818746444,6672958039638258103,14842732977788459981,836487606348204955,14752023787728910775,16077301825668952068,8044832855337783699,13167330628750597337,15308217483119081916,6947775248276567740,13581533192672036459,12302792653686971238,16624840174092072524,5407431603576196112,4340375049153694475,14131240219814510620,12306679914795198017,17632934728666128300,14178389110835956401,2070560997486706161,14793229957769453318,2025700739767909581,17345246480004907999,8194213699076950961,13881183685232935963,1497196518048657889,14636429529341971470,5509956292579193012,2047761303822158876,471616540]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w360,w5,w0,w14,w42,w70],[w5,w0,w3,w215,w14,w65,w42,w70],[w5,w0,w3,w14,w130,w42,w70],[w5,w0,w3,w14,w65,w86,w70],[w5,w0,w162,w3,w14,w27,w70],[w664,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w361,w14,w27,w70],[w360,w5,w0,w3,w215,w14,w27,w70],[w123,w360,w5,w0,w3,w14,w70],[w553,w5,w0,w3,w14,w27,w130],[w5,w0,w3,w410,w27,w665,w70],[w426,w5,w0,w14,w27,w65,w70],[w5,w0,w3,w14,w27,w65,w666,w70],[w635,w663,w5,w0,w3,w27,w70],[w635,w5,w0,w3,w14,w27,w130,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 497 [16839973914921515440,15824289057429232432,11207692126162452731,13380312161070024368,10655352919858846479,13156104455269727730,12378493193677683130,11808328254549109741,14968205640865862849,3106405234687089665,16626648652319207708,13289056812119321473,14752022963280067530,1346905503171198139,18090554756562961644,3340381787338630840,13531831151143705451,10212153556815092550,13599776358556986126,18099549897239512171,14694062423372969656,13382108205252558003,4466689819794849465,1124751998635141977,8192538867660668083,10149983176170920939,10131863093298015276,16950227099714292844,11200929150394907547,11181764817310047195,13569615124653411947,15961566242326453915,16057807868932230322,14974103442694324946,16119177797760037583,13230218155993447634,15793556524482916785,16053151162871552987,16071570719246138482,15190782897877397923,13037054699593477378,7709031554272808381,16033623008500051366,3265387712222315218,7748075820734438492,13288833649333746891,9707152488300462790,13957143191033179083,7714226041271290725,16589640305421729270,6638219659257471424,13020106956209107174,1973054528672195760,14106331495865737654,18131970140655304113,7713271320493815547,7384631315799669755,4422494928631547]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w5,w667,w3,w14,w27,w65,w70],[w5,w668,w3,w14,w27,w65,w70],[w5,w0,w669,w14,w27,w65,w70],[w5,w0,w670,w14,w27,w65,w70],[w123,w5,w0,w3,w14,w130,w65],[w123,w5,w0,w3,w14,w130],[w428,w5,w0,w3,w14,w27,w65,w70],[w205,w5,w0,w3,w14,w27,w130],[w5,w0,w3,w14,w27,w130,w671,w70],[w5,w0,w3,w14,w27,w671,w70],[w5,w0,w3,w14,w27,w672,w70],[w428,w5,w0,w3,w14,w27,w130,w70],[w425,w5,w0,w3,w14,w130,w70],[w5,w0,w177,w14,w27,w65,w70],[w5,w0,w471,w3,w14,w27,w70],[w205,w5,w0,w177,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 478 [820975535259011915,13928532264939621195,13961658351184386926,3523587763400197059,5506713098887870006,7040844816242002966,6132808011717770060,12731929362386610972,1975305191232417972,14106331495854268854,5407431603576551089,1973058917078813451,12747469824127165638,6627907061660106175,5543082300806024428,3192637336053414684,13613356845679455368,10336850881582738924,2043327647478143774,3309120617745963804,17959788866853245919,11808188551889009900,2051514643037270468,9290845490960314600,6583131819461084127,12746797710816529484,14313529619393530558,18123534623360124337,6571529401562622811,6623403464928943083,13744059959524420699,13225451419974023612,14245661596095814526,14033469046141404594,14533897435580118450,1007620741103012274,14894452574074756890,8771816809344133563,12694524514961307419,16139542260270300105,9557728720133523875,9502470706014107320,18143516751339196039,6669756044798593597,18134672626077667067,18116692653089008635,18157190967810890747,5836593510267651039,18112215153693682683,11226152652848716779,1953413366603828123,12881075302821117367,6699964656455382725,14658086128287742861,11808433804735630587,12746535770103144378,264099519]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w5,w0,w3,w177,w14,w27,w70],[w5,w0,w177,w14,w27,w70],[w205,w5,w0,w449,w14,w27,w70],[w205,w5,w0,w3,w14,w418,w70],[w5,w0,w49,w3,w198,w14,w27,w70],[w5,w0,w49,w3,w14,w27,w196,w70],[w30,w5,w80,w49,w3,w14,w27,w70],[w30,w5,w80,w49,w3,w27,w70],[w30,w197,w5,w0,w14,w27,w70],[w30,w5,w199,w0,w3,w14,w27,w70],[w30,w5,w199,w0,w3,w27,w70],[w30,w437,w5,w0,w3,w27,w70],[w30,w5,w0,w433,w3,w14,w27,w70],[w30,w18,w5,w0,w49,w14,w27,w70],[w230,w5,w0,w49,w3,w14,w27,w70],[w5,w80,w49,w3,w14,w27,w70],[w5,w80,w49,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 470 [7749772242369354603,4295092277863984491,5520056328560377067,1052711585280896411,15812615168815110957,3183442247882111899,14606797635430751020,6693824547016783541,9502590797952670796,11181694952621921738,1102339919391468443,12344642280084912821,15536095570075235599,15686839843893657522,17640270779196426674,16119808015676034128,15474283637589266366,13099776076864885437,18132889302867430079,10358202880966261640,13094370414599058120,16086497807895413957,8510461660655434659,4466906583660190567,18031838654426193130,12338624564636106232,14275071594876324683,12352436978606366271,13024660446172538291,6582911541148893418,12745357398757815211,7713720440082967310,14780549877945272512,4463546478940073487,12804713075025095467,15132038806138211187,13238132347493632843,16911784883497975486,12691050617494174368,18206729811399788084,12733472432388226847,2045972667123676340,7260618655558024252,17704691112889181382,15933466102823385661,4465416042016330233,10649442216077463627,9502396524302414777,16094525808109112368,4465516802964584115,12805055030305742747,4464394090904239793,4464400611362425787,6572077543987536859,2279374206811747299,12961134458066319040,4467218659666599486,16081296478015810572,16083267255877415875,410640235560318147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w132,w5,w49,w3,w14,w27,w70],[w5,w434,w0,w49,w14,w27,w70],[w5,w0,w3,w435,w14,w27,w70],[w197,w5,w0,w49,w14,w27,w70],[w197,w5,w0,w3,w14,w27,w70],[w197,w5,w0,w14,w27,w70],[w5,w199,w0,w49,w3,w14,w27,w70],[w5,w199,w0,w49,w3,w27,w70],[w5,w199,w0,w3,w27,w70],[w437,w5,w0,w49,w3,w27,w70],[w5,w0,w433,w3,w14,w27,w70],[w442,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 463 [16364833863489598649,17780473784440054960,5425460185502800957,12343042132230794124,12817475369040786656,12749338374399802878,12838374864078421690,48287163112762046,17776798354807566555,12695921887825038397,8192533370102198281,11181360958351866843,14780755704732756876,4467201423182597638,18355177770532986747,17860922868672457789,10154398813526920253,16409350863755906283,12805714771623852288,3183090405771828081,12961197041621721196,11171654330387021304,698229032274860800,7784954395367341211,8559573535209614235,7825968192284224667,12712261727962589952,17370240186418490118,1222690687521102653,14896428426604044267,1129184358506745528,17514355518475091443,13347195811089132336,16081206015168421633,143305313820653251,12339290909612974059,15129492980067724083,16999728686077513451,13456394714844749676,8843036425516132551,12370063394447719198,13722944046218996299,11594445907625188907,5419154953635506974,7976126418650870603,2212592048114021899,12732111819314740913,13172663613573346484,13094281179606725812,13094429108978094787,13194169755817852085,11598956788333262269,6186638961610021756,14114171194233842651,1016665061877266875,6623628862408062955,64658748625185582]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w5,w0,w49,w232,w14,w27,w70],[w18,w5,w0,w49,w3,w14,w27,w70],[w18,w5,w0,w49,w14,w27,w70],[w5,w0,w49,w3,w14,w42,w70],[w5,w0,w49,w3,w215,w14,w27,w70],[w123,w5,w0,w49,w3,w14,w70],[w5,w0,w202,w34,w14,w27,w70],[w5,w80,w0,w3,w202,w14,w27,w70],[w5,w80,w0,w3,w202,w27,w70],[w169,w5,w0,w3,w202,w27,w70],[w5,w167,w0,w3,w202,w14,w27,w70],[w18,w5,w0,w202,w14,w27,w70],[w5,w0,w202,w14,w42,w70],[w553,w5,w0,w202,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 508 [16090036557274199552,486612832526580659,13020389718573761503,4934831709700714929,1701471999005864044,8987418751665430295,15129787757221507099,820183029897959191,13221758295999381686,813826670194701489,12684968117939751439,17357718123490564877,13596486248911854397,1347340228942130188,9834788186644746604,13240683182765764716,8774101783451995642,9635467187224788028,6752544745327930203,4948236862766709595,12298005412593839019,14245662725815167670,12698912674864472311,17359898561645055491,4912067353458751799,11212587849139609499,12336759825728797691,18429819307223658651,8346260810510330685,144044887985560347,71998014519776787,14972990758339951612,4254843916852116159,13817061236022131708,18206730847170579130,1296099547933061116,1053274968968615420,18229475753282280956,12366317323622895005,18179990368994147243,9439491788031385420,17681063004269236161,12948020000454610818,11211831385126798265,1986570239782661008,14658291675227224832,12689867217124920064,8042096380893449073,13177755713956351192,16086081545844239881,11217161817577276627,15058549325172571131,1012659190193369259,11239853938306449627,16112556552191726559,13454954410480220371,11210296968753196185,16198263688245517307,3174486504810673489,56099926720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w448,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w202,w215,w14,w27,w70],[w123,w5,w0,w3,w202,w14,w70],[w30,w673,w5,w0,w14,w27,w70],[w5,w0,w3,w198,w14,w27,w196,w70],[w30,w5,w80,w0,w3,w198,w27,w70],[w30,w5,w0,w3,w444,w14,w27,w70],[w30,w5,w0,w3,w198,w215,w27,w70],[w5,w0,w674,w3,w14,w27,w70],[w425,w18,w5,w0,w14,w27,w70],[w30,w18,w5,w0,w14,w27,w196,w70],[w30,w5,w0,w14,w27,w196,w176,w70],[w30,w5,w0,w14,w27,w176,w70],[w445,w30,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w3,w215,w14,w27,w196],[w205,w30,w5,w0,w3,w14,w196,w70],[w30,w123,w5,w0,w3,w14,w196],[w5,w0,w3,w34,w14,w27,w196,w70],[w132,w5,w0,w3,w14,w27,w196,w70],[w5,w0,w3,w14,w27,w196,w150,w70],[w5,w0,w3,w14,w27,w150,w70],[w442,w5,w0,w3,w14,w27,w196,w70],[w85,w5,w0,w3,w14,w27,w196]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 473 [11185705534128604379,13672288239851634128,9437344962720020927,678865954148321712,3249131886577180571,11212832344621542251,15835457404239722747,13090745092117618930,14784750211426986842,17492758145941704493,793953731827798224,15115140005403668918,2046405982252197385,5512883992866182111,1980381236500416118,12483401661581900857,10644323181446918576,14628225671867248649,9132380663055298763,6583096561691963831,45300270647499739,724810161555200859,11320925489355405067,14989184890682066144,4464409488836186617,924328002903379288,17348411728000704286,1067523564823944509,15627157404864336013,15987002412780999160,18145548373154267373,14304522693204450523,13816706926301383058,18112347039789384406,9821255798186965805,5497869695201282092,13453306199484978143,12869917536637881529,10556683453297737209,12325068738700304219,12344681305147880376,14043313992552373129,5637935378737282550,10576063104395262891,6623488127324150572,13171357018262072126,8194276955113766069,3196197130643172123,16110152987134651227,4464112745471280611,13170746183727668218,9360092665779690165,2187494548529976248,13407212084478557099,3183062865584316298,171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w5,w0,w232,w14,w27,w196,w70],[w18,w5,w0,w3,w14,w27,w196,w70],[w18,w5,w0,w14,w27,w196,w70],[w5,w0,w3,w14,w196,w42,w70],[w5,w0,w3,w14,w27,w196,w176,w70],[w5,w0,w3,w14,w27,w176,w70],[w5,w0,w14,w27,w196,w176,w70],[w5,w0,w14,w27,w176,w70],[w447,w5,w0,w14,w27,w196,w70],[w448,w5,w0,w3,w14,w27,w196,w70],[w5,w0,w3,w444,w14,w27,w196,w70],[w445,w5,w0,w3,w14,w27,w196,w70],[w5,w0,w3,w215,w14,w27,w196],[w205,w5,w0,w3,w14,w196,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 502 [12811422483698042368,7898624285521600,917296023695388875,4738281275154030795,16270348626197333020,9327370224649780721,14671543535937646749,66661822179770523,13941472578481549680,5063765927627065809,1088922165690960640,13958802553230334842,16419873835204755905,10210188186294018511,3523416348850784475,14690247138408317804,9803404877406092784,9436130915646115456,358950130821646639,4465486727332465608,17900644138584431903,4469994939754700605,11172870790863989769,1059394518913699995,13380205186044768411,1979807989925714697,13813331373893796279,16110150114836667865,9168755653966943619,17929643613676699885,10321679578601193021,1126177119588449311,16099012823676304890,1071240151542709235,4463081181012025325,482002836602421487,13831644100512738155,10199926407546366729,2223967042507693087,15125568067873774477,2268048083261452781,13384097616805551836,17144410883733978585,1011637687984665567,9286141232661192157,18229564305409838577,17623415494102135083,10589093980438451346,15924816578205396269,13623118052747853304,6588851982866337270,13957421552732996831,16114143969305850308,11474602370241628676,13857007263617763115,12810603755437068745,3404142707814286778,1954143345281285624,13476141296806236601,16131979595154251649,5617101299386285828,9502456764930230289,16117122707012778119,13543414159353183203,15009926007052324342,36792]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w123,w5,w0,w3,w14,w196],[w30,w230,w5,w0,w134,w14,w27,w70],[w30,w5,w0,w134,w14,w27,w70],[w30,w223,w5,w0,w3,w14,w27,w70],[w30,w18,w230,w5,w0,w14,w27,w70],[w30,w5,w80,w3,w34,w14,w27,w70],[w30,w5,w80,w3,w34,w27,w70],[w30,w18,w5,w0,w34,w14,w27,w70],[w30,w5,w0,w3,w164,w14,w27,w70],[w30,w5,w0,w3,w164,w27,w70],[w30,w276,w5,w0,w3,w27,w70],[w30,w5,w0,w3,w440,w14,w27,w70],[w452,w5,w0,w3,w14,w27,w70],[w30,w60,w5,w0,w14,w42,w70],[w30,w5,w216,w0,w3,w14,w27,w70],[w5,w216,w0,w3,w14,w27,w70],[w30,w5,w0,w556,w3,w14,w27,w70],[w30,w5,w0,w3,w592,w14,w27,w70],[w30,w5,w80,w0,w232,w27,w70],[w30,w18,w5,w80,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 476 [13453856036096061416,16209262168656500154,12347496344978398236,12347493711483743067,14763889390692051803,17572813814510703041,5617401466808385014,2071741529445424992,338859717021778061,6631744704151663772,10663909157151560768,3552774807228643647,15127718451630042589,17785271082947697659,4463626048650921681,4265876154035122795,18355179059257883443,6175467679456627773,12325853773350745525,12779867422066977587,18239416668044434178,1258637438242327869,13740681151467486311,13380708925237301438,7740415302724186394,5475429367119063723,7731550687683373931,1993762025948372843,12757373155142933350,7044689479160568249,2046407082934952750,16419915990395179999,4268765225397865968,13892211466892587790,4447052961921830662,3521873950491917747,3706829674453683038,16388966225106646448,4668836144756101815,15842338776215991732,13164948728872698760,9502396937582369589,13669477903649529608,11032473851212268019,5618729528866430747,4268845902256380833,13669337150645803895,16090036686833238725,13092214604861586452,1854003193466542900,13021989734089202105,13023200519105809268,14177263444290482356,13818816055374379695,18167041493837811300,1504045148396014588,16011386363210620796,4048417548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w30,w5,w80,w0,w3,w14,w42,w70],[w30,w5,w80,w0,w3,w42,w70],[w30,w652,w5,w0,w14,w27,w70],[w675,w5,w0,w3,w14,w27,w70],[w30,w300,w0,w3,w14,w27,w70],[w30,w5,w0,w630,w14,w27,w70],[w30,w5,w0,w3,w14,w631,w70],[w30,w169,w5,w0,w232,w27,w70],[w30,w169,w5,w0,w3,w42,w70],[w30,w5,w0,w3,w14,w676,w70],[w30,w5,w0,w677,w3,w14,w27,w70],[w5,w0,w677,w3,w14,w27,w70],[w30,w5,w0,w378,w3,w14,w27,w70],[w30,w0,w378,w3,w14,w27,w70],[w30,w5,w0,w3,w379,w14,w27,w70],[w30,w5,w0,w379,w14,w27,w70],[w30,w5,w167,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 474 [4446142633140870955,2175567447733818335,3653319468166471676,18206665586509738923,2209875550119711711,12392958342536780561,13899141090037604267,12760863669289857844,1953261192637101671,5619397480083645638,16264428018379047142,11212779154103327584,7905817475289664715,1037184448623398326,2021664086938248035,14317289781613436006,14218363598663693844,5484930676725343441,13380541059120372838,7261973361928660505,7162496259643430172,14275318336939555854,1016528954748810849,7044124261207448571,13972131001898591995,5407528045451615329,11657088337763699531,5480440694009913802,16385805395884919910,1496538489980472337,6565153534254140430,3803805302055884259,13814340738051327587,8645586435311849700,16480294691800145915,15795165453494384305,14065783815380647347,11226122893873720466,15795209599477861275,3709922980070698075,2536568049773589339,3875260277418257259,13672282719883318619,10708323262665241780,4265818204283283867,7744796128132577714,13020719522283537843,16082490839423208245,53236232111827]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w30,w123,w5,w0,w232,w14,w70],[w30,w600,w5,w0,w3,w14,w27,w70],[w30,w18,w5,w0,w14,w42,w70],[w30,w18,w553,w5,w0,w14,w27,w70],[w30,w123,w18,w5,w0,w14,w70],[w30,w63,w0,w3,w14,w42,w70],[w30,w5,w0,w3,w215,w14,w42,w70],[w30,w5,w0,w3,w14,w86,w70],[w376,w30,w5,w0,w3,w14,w70],[w30,w5,w0,w670,w14,w27,w70],[w132,w275,w5,w458,w3,w14,w27,w70],[w275,w5,w458,w3,w14,w27,w39,w70],[w454,w275,w5,w0,w458,w14,w27,w70],[w454,w275,w5,w0,w14,w27,w70],[w275,w5,w0,w455,w458,w3,w27,w70],[w275,w5,w0,w455,w3,w27,w70],[w456,w275,w5,w0,w458,w3,w27,w70],[w456,w275,w5,w0,w3,w27,w70],[w275,w5,w0,w3,w14,w27,w678,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 500 [14174624374872874012,14584525090369877191,14763889316078698945,14971764794582155713,11203175157206205137,63334864896522001,13020148681312447275,12684864212112040194,14773704414036495548,14042374115994645248,5618573817307811316,14810678586530417666,5480390097042330104,14559939024636267036,5480390097136690356,7044968755024355100,12690194810240031958,1013222919902202550,1010693931847609181,18087794190570007403,9024650418836189291,3404149645981631153,6592280687129247772,4953004721133173700,9530157515872672907,6682422995639122990,12361197635891542108,10212153556654677948,18108896018022820622,9870759385084444596,18106088685546039547,2025647060811488155,14177865674850953355,12254493274226976900,2036784150624279393,5902279772230557005,16072946509168989109,13837802473959162404,7783386597043337673,11245119798562504859,7712643794911412464,16843472229995495904,16936926165406469617,2656995396341599355,13234522056013888163,16117163716330961074,13311128398530214256,5616209416389856936,12289101519422884898,881803978630499493,16411596161647173548,14753990170113752144,15428237629298839740,15052097351768392644,3185104637116140228,1066879774120795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w431,w275,w5,w0,w3,w14,w27,w70],[w5,w458,w3,w34,w14,w27,w70],[w132,w5,w458,w3,w14,w27,w70],[w5,w458,w3,w14,w27,w39,w70],[w5,w0,w679,w458,w14,w27,w70],[w5,w0,w3,w680,w14,w27,w70],[w454,w5,w0,w458,w14,w27,w70],[w454,w5,w0,w3,w14,w27,w70],[w454,w5,w0,w14,w27,w70],[w5,w0,w455,w458,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 473 [13812630076117433176,10418727957198882229,13388053574488998123,3164670630797483196,14894899306754816827,16549579696424242672,13959218325357333649,12948100771816034508,1075046446294395987,12807324405334335340,9608085386211710158,17200858154733192581,15806363568620566448,4268246542403099627,6560719823581219852,66162029422644315,16180505408551781380,14605436070160039602,13740483290373754552,12388183401485243058,12745375567189413099,12725768196460822542,16999748554585933494,1979220988156037552,14825779319868693403,64962139650179784,12748299319481518862,10136949562905901518,12326048288039698572,13743056281012005772,13743506919566328062,5384280647658950330,11226235594383178651,13672857815261846384,7782337864083358409,7784957596564632288,43639274728103068,11171654533036153755,11199337053985733756,11202362910000742635,30570188251110252,482002836602421483,11307164946603094123,13456398032390056860,18066958320896227534,10136211451863145664,14559588848994393259,13891008631957781408,931096184961174608,16936925612161764587,13341033655085771563,13892092810334485170,12633798]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w5,w0,w455,w3,w27,w70],[w456,w5,w0,w458,w3,w27,w70],[w5,w0,w3,w14,w27,w678,w70],[w431,w5,w0,w3,w14,w27,w70],[w5,w0,w458,w3,w14,w42,w70],[w61,w5,w0,w458,w3,w14,w70],[w5,w0,w459,w34,w14,w27,w70],[w5,w0,w3,w459,w14,w27,w39,w70],[w18,w5,w0,w459,w14,w27,w70],[w5,w0,w459,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 444 [12322396011412004475,13218547723628765099,13268976123581967217,9125386566649159911,8124710730139503820,4380942563705360076,868188039489993739,16937700561714408396,13121841006321068817,7812843801395619022,14063715984856566988,5498045617318812466,11226343349672434683,1977564002123046907,3182934824865963003,14689503777685485659,6628016284712565659,18152984648635788302,18107932157007375963,9261002685117365083,12732784918657348480,15120186832407365050,14629600113023436209,3110699589364531403,13172958243664762561,8936748806276823174,13670040832087972779,9261002686409147829,3316262580120826755,917802330499063387,7787483203865522284,5094099337267063569,4939052108941151179,10046839645142233147,14639842548579023172,13310877040225524683,15472547261645475321,10029792573526265331,1988211333925484972,12701430421084934583,5238214461663940166,1946038205677154484,12686161573713058663,10417354300770208582,5619303586043546041,12694288063740538338,15825013271604956685,10055320308930038731,1508]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w5,w0,w459,w14,w42,w70],[w5,w0,w3,w14,w27,w681,w70],[w682,w275,w5,w0,w14,w27,w70],[w646,w5,w0,w3,w14,w27,w643,w70],[w5,w0,w3,w14,w27,w432,w70],[w646,w5,w0,w3,w27,w266,w70],[w18,w275,w5,w0,w14,w27,w643,w70],[w683,w5,w0,w3,w14,w27,w70],[w5,w0,w232,w14,w27,w643,w70],[w18,w5,w0,w14,w27,w643,w70],[w5,w0,w3,w14,w643,w42,w70],[w684,w5,w0,w3,w14,w27,w70],[w230,w275,w5,w0,w217,w3,w14,w27],[w230,w275,w5,w0,w134,w14,w27],[w230,w223,w275,w5,w0,w3,w14,w27],[w230,w275,w5,w0,w3,w14,w27,w418],[w132,w230,w275,w5,w0,w3,w14,w27],[w230,w275,w5,w0,w3,w14,w27,w39],[w18,w230,w275,w5,w0,w14,w27],[w286,w230,w275,w5,w0,w3,w14,w27],[w685,w275,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 478 [345445435332539104,13579285136706350,11208172686036273923,15781370521100346398,14462407833696448736,198206764234754234,12952268642417881132,123597750018284302,12758612819076692928,918931977376148504,432845000659385355,14700562548471414844,4357357699147173436,8895093167314940359,3110711338792073998,15815991973313719243,12733796704046869111,4358245406111202749,16895038683495541547,18112841862457876481,16266640989225732955,14034832418682666672,1034540051016639922,814037851768644608,8133724182384066668,15115277587695384347,7233939893010828508,8194102138709429259,2036768444901956635,6561666634091444224,12685712988938679054,10460475114819156748,16779246234003098571,12950591882523302720,10420693678324561679,14533925432097283035,698068661148782543,16079222116152847852,3809865259529547332,14149185110088568304,3809948160992500741,9805266541777005712,13068206811538741708,12991954618113504693,10212476110239753382,14036211804919087244,3437358325348306610,3395163534483469052,49916]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w275,w5,w0,w3,w164,w34,w27,w70],[w275,w5,w0,w3,w164,w27,w70],[w276,w275,w5,w0,w3,w34,w27,w70],[w276,w275,w5,w0,w3,w27,w70],[w275,w5,w0,w3,w14,w27,w52,w70],[w53,w275,w5,w0,w3,w14,w27,w70],[w132,w275,w5,w3,w14,w27,w39,w70],[w275,w5,w0,w3,w14,w39,w42,w70],[w553,w275,w5,w0,w3,w14,w27,w39],[w18,w275,w5,w0,w14,w27,w42,w70],[w18,w275,w5,w0,w14,w42,w70],[w18,w553,w275,w5,w0,w14,w27],[w462,w5,w0,w3,w14,w27,w70],[w63,w275,w0,w3,w14,w27,w70],[w462,w5,w0,w3,w14,w42,w70],[w63,w275,w0,w3,w14,w42,w70],[w686,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 478 [12736913786743258091,840550304226189816,796024850491689503,13311555141139296635,13022926557833490712,11594721885304917158,10055317875285846830,1851189154443473130,13492588413180295602,14212300842190615489,12442338273592914915,12736395004429999201,14105778462621157560,18013152330067985354,14581304628533273421,6002720824064532371,818445612789658539,2656902527926895995,12996081238603182894,12994486347079834501,5504156895162339557,5615995559481028704,1346623636617473139,2198959164708536459,12686094978477969476,16171023313783161522,10064572103214696625,727911962536699052,14631268074537724588,11533332444926066756,16950190001800126666,12805928210597100523,3196670632543705969,16069986141975108908,13569552788578240052,14033228244621477308,4680859460239755954,6754306557449536527,13599938724061478920,193956860800120509,17586393052769453744,13836947773968527424,4637418350140896957,9799986082640250548,12745462983169204395,7712045204937599750,12804515200250590896,14613252514381017793,14823454927134358714,14182894901653586627,14108304019789243340,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w139,w275,w0,w3,w14,w27,w70],[w327,w275,w5,w0,w14,w27,w70],[w230,w5,w0,w217,w134,w14,w27,w70],[w5,w0,w217,w3,w134,w14,w27,w70],[w5,w0,w217,w134,w14,w27,w70],[w596,w5,w0,w217,w3,w14,w27,w70],[w230,w687,w5,w0,w217,w14,w27,w70],[w687,w5,w0,w217,w14,w27,w70],[w230,w5,w217,w3,w14,w238,w27,w70],[w230,w5,w217,w3,w14,w27,w39,w70],[w230,w5,w0,w131,w217,w3,w27,w70],[w230,w5,w0,w131,w3,w27,w70],[w463,w230,w5,w0,w217,w3,w27,w70],[w463,w230,w5,w0,w3,w27,w70],[w230,w5,w0,w3,w14,w27,w464,w70],[w203,w230,w5,w0,w3,w14,w27,w70],[w5,w217,w3,w34,w14,w27,w70],[w5,w217,w3,w14,w238,w27,w70],[w5,w217,w3,w14,w27,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 507 [3212425295610330172,2025242885880597548,2066041983343549468,12401437469407226940,850278778293470380,7737678691955317564,4353641893507943484,11266999786594401340,13345537350847547844,7740417096727118854,4295102104743825077,6655366334528654283,15692727601968300188,5618739463372393178,5616245794305711267,3809844871717362883,14930804598280943805,17385266604170038778,13889312651732657229,14124917645326666185,2721801219319837655,14324482261959589980,13890997593707034294,7784126459190621872,8970294139157922820,7823026395804359772,1639639204842208508,13854205787595719345,13891013528614819783,4266120461901517004,16092978531143529695,16103723329572799556,13895026109890088244,17348095320830036643,3809811615574647341,3110733400559712440,16133879560604119263,10063871762234126116,10062630493635272587,10055164268871212812,3809776917147329962,12952841552233547471,14753987971091850177,310179691440836796,4345236700362026156,12402416728132029452,14498988551913094172,17018218139856184754,6031927110876153055,13100618058213799227,13600515451977253070,12876564002468838590,13164233664549335742,6074789437253793110,13898327007057783787,899813312727924940,13898333578842328183,12890722757520545478,13742089668687903571,16995278206601022967,4268246877916060635,14725464473027218444,16732871628]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w5,w0,w3,w688,w14,w27,w70],[w187,w5,w0,w3,w14,w27,w70],[w5,w0,w131,w217,w3,w27,w70],[w5,w0,w131,w3,w27,w70],[w463,w5,w0,w217,w3,w27,w70],[w5,w0,w3,w14,w27,w464,w70],[w203,w5,w0,w3,w14,w27,w70],[w5,w0,w217,w3,w14,w42,w70],[w61,w5,w0,w217,w3,w14,w70],[w230,w5,w0,w153,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 451 [14535820158789479403,10118299379339832466,11212815094434733035,11176658409667599212,3214936539254954779,13381401429105232172,8771249255235761075,3174404142608620315,13382105129364668460,7848537803023180537,8978889696882891534,13406225559771090044,887421086563175591,14897382962504683717,14894162341932355248,14600897293394293430,2159396516123821760,1004833445593905941,13195175758054271975,8897773845203324529,13395744477440001247,14723899733512725474,14765909877007106245,4380942556474379020,14766155064872299628,14895117894564105451,14730268104836500580,6569726203425831372,18143696658667207438,13813022860856761291,13343088817502926257,13600226241905145987,16555152082290393017,16555150547446981312,13165906160986145985,7790782631754881845,13165910352625843759,15399713364380071605,13598274686226444753,12877705282569288124,7781089218915298322,8965292861204203648,13668958916958438623,13164274283699355061,7740427410832307637,13093853837510753839,14752026274535159493,612536903149990582,14253536728645836380,14657890452255394249,15405325358149144412,14615806649777636808,12287031389073228261,40092]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w230,w5,w0,w3,w304,w27,w70],[w230,w5,w0,w305,w3,w27,w70],[w230,w5,w0,w3,w14,w27,w465,w70],[w332,w5,w0,w134,w14,w27,w70],[w332,w687,w5,w0,w14,w27,w70],[w332,w132,w230,w5,w3,w14,w27,w70],[w5,w0,w3,w134,w14,w27,w418,w70],[w219,w230,w5,w0,w3,w14,w27,w70],[w362,w230,w5,w0,w3,w14,w27,w70],[w641,w5,w0,w134,w14,w27,w70],[w230,w5,w0,w134,w14,w417,w27,w70],[w5,w0,w134,w14,w417,w27,w70],[w689,w5,w0,w134,w14,w27,w70],[w230,w223,w5,w0,w134,w14,w27,w70],[w223,w5,w0,w134,w14,w27,w70],[w230,w5,w0,w134,w14,w27,w418,w70],[w5,w0,w134,w14,w27,w418,w70],[w205,w5,w0,w134,w14,w27,w70],[w219,w230,w5,w0,w134,w14,w27,w70],[w230,w5,w0,w134,w14,w238,w27,w70],[w132,w230,w5,w0,w134,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 518 [14781622995793951804,4962874825802562764,7188221865857043145,14609889138259139612,14212324562791809994,14391995620381081827,17921444386285531328,12347791744367830093,12253182592357031772,13311133419889789835,6570105678331558568,1034802464466634235,5619020950875626652,17711044211494399124,14226761670551450701,14395129258920293833,11284908015256203753,6641520884427025244,14250187203152298209,13164233666478982605,7817224607222843078,4358495344507549967,14755339652043765051,15605805506290906448,13329398930925336254,14250607190852091071,10123085482325413027,18099365868366153884,13311174612191170525,11285048198962215640,10080267563053460619,8623702292146588637,5239314446022676107,17595463341841554604,16108070388368182082,10055212798785028739,18071478327583622191,12255787655570107584,16917676019178687148,14708664976100082160,12433184770022984394,16916286253887573007,7196660588014780912,1004840080809249500,6668471015278554324,759854499852465375,14750548582580400196,12850140890354125690,16108069709756501464,16102492730918744116,14038538849682944852,15649987897304405445,17083083521981269454,17996741313144551743,6115850502452237645,14612134362275420998,6655199081844823493,13099218451096886413,6668613530326666742,17334124465254915293,5030201723113381640,10758528128264816068,17999138141877449951,15770139995896853325,11911451195728381386,14704072860939385012,2456041686956489]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w230,w5,w0,w134,w14,w27,w39,w70],[w230,w5,w0,w227,w134,w14,w27,w70],[w469,w230,w5,w0,w134,w14,w27,w70],[w362,w230,w5,w0,w134,w14,w27,w70],[w230,w5,w0,w134,w14,w27,w266,w70],[w286,w230,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w34,w14,w27,w70],[w219,w5,w0,w3,w134,w14,w27,w70],[w219,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w134,w14,w27,w39,w70],[w5,w0,w134,w14,w17,w27,w70],[w18,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w42,w70],[w5,w0,w134,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 455 [13926501534667650271,13319635358578170069,13009515373118401608,5240136399764302008,14142933145118288922,13974086753943679701,6115796675274821114,13642775102595878395,6668636947183128054,7712917665660781041,6632042297529402084,11185704778360130459,11188220879052708932,14639842546346048315,14536142286771428299,7268699699422842362,13014166266376505778,16841150087656159939,13741994002653755841,13387441085114596540,8641015823118155449,10100497455804840923,15476285330506443755,13384339371386784474,13383245426136304078,14317092520163985609,11189673611370559943,4930225173669330867,10019041016600529072,10064608983161455755,10064608896707381131,10064572394335061111,10055320450101404844,1984815063332600512,10035176295697528748,5527126969619876780,10064713502779564046,11197949424489171884,3335699152860038732,5618715983841625224,4635978601315998534,17538388989771398963,13142875471997623587,13672278561723626162,13599953542285475257,5388762325438741192,1028703538574039870,13380347371213587528,11185166742439303945,4588231390880445339,12406162560593279154,15784725111483632556,12433220910573734724,1045017316]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w61,w5,w0,w134,w14,w70],[w5,w0,w3,w14,w27,w480,w70],[w362,w5,w0,w3,w134,w14,w27,w70],[w362,w5,w0,w3,w14,w27,w70],[w5,w0,w134,w688,w14,w27,w70],[w219,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w238,w27,w70],[w132,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w39,w70],[w5,w0,w227,w134,w14,w27,w70],[w5,w0,w134,w14,w690,w27,w70],[w469,w5,w0,w134,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 458 [12442473315119983024,7740287779141313675,2205389740078531556,16468426864345067403,7753894849912948913,3241233365885086715,16950417854646950827,11212832344635054924,18157136497892760571,5272865432724569053,11235897938246146971,16950365410930981787,18157349984689404923,3182935509751150555,16915447438566940652,15627413465204843712,633238131423821266,13385994692963131291,15688775053245792489,8524743146201528762,13679886611526753196,14537695036567866873,13387453166767594569,18071648841591311864,5619891335345194573,14538826645623857126,13387435639365486791,10136948583164930505,6632325248565681260,8911910141992668060,12442455641340816507,8421465963017055644,17710599111700687937,10064572928051874752,17922576887852272539,2159674245809933248,12715033511422827589,10059958883477735608,14939248777390421899,15624605985976158663,15928840624681380296,11208750818433752476,13459245911737591007,5315447032068496072,12158078147593024684,12500775936831827339,8421465821264194955,16769637771944777907,6290953037313865584,10019033526347283487,14540658712970003595,8421639773047409098,12442444015386278326,12395114309298924765,14613072123573875884,15766010543400859833,12448225110085880525,189857076587659]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w483,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w480,w70],[w362,w5,w0,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w266,w70],[w286,w5,w0,w134,w14,w27,w70],[w230,w5,w0,w388,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w389,w70],[w596,w5,w0,w3,w14,w27,w418,w70],[w230,w687,w5,w0,w14,w27,w418,w70],[w687,w5,w0,w14,w27,w418,w70],[w205,w687,w5,w0,w14,w27,w70],[w230,w687,w5,w0,w14,w27,w39,w70],[w230,w5,w466,w3,w14,w27,w70],[w230,w5,w0,w416,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w467,w70],[w641,w5,w0,w3,w417,w27,w70],[w641,w5,w0,w3,w14,w27,w418,w70],[w468,w230,w5,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 473 [13463716422153554096,8596792146076940744,3145960846086167947,12505279536725469370,17995292895536183179,11173021290155706189,17991998622637190043,10203904728430298701,5618650513858600077,10028723192196733767,11235880306867997612,6647388483758645229,14944315441902371932,13382651672845475289,1075671625800896217,6290950236782518237,15626885673822745823,12462935691136785874,18070060928204667584,18071478327621703501,17820175065205929920,15614126004301966508,17431966003292195005,10041913107313596493,17922559300173748400,2200928209578396609,13677687943061879839,17563111996500001256,14572958198772011069,14665122659937828339,15929193380007710683,7767915041630045645,4637683334328863595,12766416482447719488,13854201485524229138,12852266346096744117,12888112199251439890,3289034895728689382,1733311665677692060,8911124528138536384,4962838542368312332,13098625450831820989,12736402246297581002,10063869711802345656,4807505469271829131,16115506517033661579,6645146968194196100,12289068892078591007,13710328488261773916,12515987411489812930,16108145173126493130,11656587829861851780,2056770899939195694,7121181530653400234,14716862034436950988,6115796984272075836,7188221865857043136,14108311724861299740,271273479186400467]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w18,w230,w5,w0,w417,w27,w70],[w691,w230,w5,w0,w14,w27,w70],[w230,w5,w0,w487,w14,w27,w70],[w689,w223,w5,w0,w3,w27,w70],[w223,w5,w0,w3,w14,w27,w418,w70],[w205,w223,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w211,w70],[w230,w223,w5,w0,w3,w27,w266,w70],[w5,w0,w3,w14,w27,w211,w70],[w223,w5,w0,w3,w27,w266,w70],[w470,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w232,w14,w27,w418,w70],[w18,w230,w5,w0,w14,w27,w418,w70],[w470,w5,w0,w3,w14,w27,w70],[w5,w0,w232,w14,w27,w418,w70],[w18,w5,w0,w14,w27,w418,w70],[w5,w0,w3,w14,w418,w42,w70],[w692,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w471,w3,w14,w27,w70],[w230,w5,w0,w177,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 513 [13889306463289612826,14585859303055990960,11800488661205557440,5388752094026668746,12952560115909903300,14107163114636296625,13886255468625775820,14633474242466856140,9574437698884287548,13604463828579130469,14754324292774906568,14601941987853845571,4340441232786573235,14464049834152967196,8195910287760743073,8265940261071724792,12876447603162295612,7731142603302613455,14250150447567023340,13813040905620006339,4286084403760208769,3155664115505788795,15784686256068963275,12806597058117467575,12804797912638229361,14106033468097283009,5902661757649011379,13743363487312362936,9574471781030645237,14560081642145301210,15788671373353459953,16112731350502202197,2011838808646597508,6618984527433296654,7807935444630055980,7233278809300453903,14039620770933624772,1977885855455495361,15007121790046683575,2062914098877881564,1084043746620087372,4675234224645020538,18157262147769035524,5506846482908314460,11239748595441453900,13599955742404817384,16109297646548332783,13741535470133218436,13382194622676054969,3182934153750363581,13382924442041497264,16959199197360273855,6176343106321636184,6677446661824165304,14657890452255393039,13098093365262306396,6691748012771393023,449785771608838125,11893814196335230556,63851378362]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w205,w230,w5,w0,w232,w14,w27,w70],[w230,w50,w0,w3,w14,w27,w70],[w685,w230,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w164,w27,w70],[w276,w230,w5,w0,w3,w27,w70],[w53,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w220,w27],[w132,w230,w5,w3,w14,w27,w39,w70],[w230,w5,w0,w3,w14,w39,w42,w70],[w230,w5,w0,w419,w14,w27,w70],[w5,w0,w419,w14,w27,w70],[w230,w693,w5,w0,w14,w27,w70],[w518,w5,w0,w3,w14,w27,w70],[w694,w5,w0,w3,w14,w27,w70],[w230,w38,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 466 [16739312212867150278,13742955724791368749,4997183657067087550,17946680699696878745,10446397332060024976,11836873541881310300,14897544478337451466,3401044576268039621,16626779526087557886,12736391654189023984,1781367599918705424,12012427019116063345,7758029300066618380,12157672413273833962,14106697059125697310,4962910074505673811,16117374885880974533,13122394617637683556,16413008995377267654,3424106961409526465,6621120648518544220,6115622569792984411,1953344718520580810,10055224172261466553,12811274918223399338,6623442821371680688,4593587109538772677,16087110431759773820,16918691320989368468,2299173348139057649,11665460635373716492,868069656035109388,13974907404265890788,16197772335495824356,5619401004882206273,2207296814037917465,1882716586557220836,12013564071829662625,14117214360036983822,16949664428952106437,6633480492756450140,13219684356865903563,14255526376020686285,13900005949692769733,13744620720672773597,8988541357332936371,13164281980415056667,17779580100621905053,14044121149286326065,17324058776322825677,11095580834533492301,3211841594068669525,30121255025160236,97898603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w63,w230,w0,w3,w14,w27,w70],[w58,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w86],[w230,w5,w0,w3,w14,w86],[w695,w5,w0,w3,w14,w27,w70],[w230,w473,w5,w0,w3,w14,w27,w70],[w473,w5,w0,w3,w14,w27,w70],[w230,w138,w0,w3,w14,w27,w70],[w139,w230,w0,w3,w14,w27,w70],[w327,w230,w5,w0,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w225],[w5,w0,w3,w14,w27,w696,w70],[w697,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 492 [4924059221710744668,13898888829997532618,11193219658767780533,17586275469269621852,16135092744240192832,17628153912052593812,13454650902287902285,13584228145762813622,6583030900413983622,9707148956316616372,5618256320386602681,9531986584615263497,9548910817291512862,4676626769504856846,7749477440890488500,15471757764259536747,13308950997285070513,5616523891355339464,12402222084596722537,5618122748829834668,7723193740145139081,12199682705484966724,14101830133993496459,4268230251786403013,13459796475641617611,9058810394356513980,14609927659787242935,14532189443989947329,12881070862044326722,14752871829207827377,8984827352817683962,3183092448057875419,10440401437738650825,897587469810126028,10684044173562196400,64119956577004698,4994967949689471936,14249638551525014692,12442556600437558476,4349382248262998844,12410860766969609420,12398555869269990081,850278778293470380,9574437763308796988,13604463832605662313,14756189193393726406,14610104762379881980,13369067770012087242,14531580576983191777,12144742150022184083,3323897995357429992,4374062864506532411,13747679553150656619,13343088860402470607,14684836880062854211,16851339489873867191,17946570393112338947,144]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w50,w5,w0,w3,w14,w77,w70],[w123,w50,w5,w0,w3,w14,w27,w70],[w123,w50,w5,w0,w3,w14,w70],[w5,w80,w3,w34,w279,w27,w70],[w5,w0,w3,w164,w279,w27,w70],[w276,w5,w0,w3,w279,w27,w70],[w554,w5,w80,w3,w34,w27,w70],[w554,w5,w0,w3,w164,w27,w70],[w276,w554,w5,w0,w3,w27,w70],[w5,w0,w3,w14,w27,w498,w70],[w5,w99,w0,w3,w14,w27,w70],[w685,w5,w80,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 420 [17009637039945411820,14901776537462924964,16122021266794279618,16793848866191360402,13824864549838180032,17206223145183657673,13669839635516854512,13329507183742533567,17037673441261576079,16541990074115140588,3183078441782374896,3312151102093965583,8211162798172348217,14043045309018851103,1022199329878583496,3365010457367846123,13067409461969072875,16328683266912205006,13380443245581485748,3004511532053372462,5452622520459852210,2581656237839723148,3327793032243157774,3193579468294884459,14534175689542507362,3364933150067272376,6824056980937829181,16324576830913652933,3078437609990662593,13344974016244296114,13022645082755751721,14317473845972880041,16112519064875392552,13026144819305390244,3004150043390024553,3004150450976811790,13816399135637678988,2572085602248959437,1977682542172758587,11880491195852530103,14533896387976938180,8986190558380930501,2174605025332370203,16123719704414923823,1307119404089276068,5616237478960751122,951097223657415226,3670675793445444127,14047623361189392141,3270566703]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w685,w5,w0,w3,w14,w77,w70],[w123,w685,w5,w0,w3,w14,w27,w70],[w123,w685,w5,w0,w3,w14,w70],[w5,w80,w3,w14,w27,w52,w70],[w5,w80,w3,w34,w27,w52,w70],[w5,w80,w3,w27,w52,w70],[w53,w5,w80,w3,w27,w70],[w132,w5,w3,w14,w27,w52,w70],[w5,w0,w3,w164,w27,w39,w70],[w18,w5,w0,w14,w27,w52,w70],[w5,w0,w3,w164,w27,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 441 [6611535440081423500,15906960018355406164,14051179034987978175,1006778579989996767,3673863910445866868,15906960162447699965,13897998487964741871,18437507744191608508,13010820331523263501,13601116284757458877,16126279731920829327,1029143842898229056,14348369913185589023,12385456114664403650,14050157181705666783,17807007510355374895,2635414731436819469,4009575088919366587,10733399755666443022,16367682910367664971,12805055060269710257,12830292659616330939,12908176263885958846,2532117145908301310,6582910486539084003,2175815920027654997,11118807894380768013,15268234413564173915,3328779541147696689,3678925932726472283,2531924260395299121,16551259824120355630,6570243753350716977,13525634252717050811,6426068996821660081,3797180224715488946,12847444941805921715,7578993813066663108,2357547220292514994,827267580455254843,12829483731912457035,3540041395570035476,885813895300323249,3984317034636552779,13165353984345618203,15687414875336410299,5412044411153474747,12991711491350313803,13166759179926104873,16977196356818062116,13020639958373911330,43816142540382820]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_108 : List (List Nat) := [[w588,w5,w0,w3,w164,w27,w70],[w5,w0,w3,w164,w34,w77,w70],[w123,w5,w0,w3,w164,w34,w70],[w5,w0,w3,w698,w14,w27,w70],[w5,w0,w3,w14,w27,w363,w70],[w5,w0,w3,w164,w698,w27,w70],[w503,w5,w0,w3,w164,w27,w70],[w5,w0,w3,w164,w27,w363,w70],[w5,w0,w3,w164,w77,w70],[w123,w5,w0,w3,w164,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_108 : LevelN true stop_T 7 stop_d_7_108 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 450 [873912231771466651,1019143627239310028,16288434987800370155,13227880848164659394,13020122850982940632,904250509057395800,4578786753859324686,7256619241648470452,11584595079237518399,16769910547063419082,9884832394203294384,1012309337939845003,16197390401828603275,13238244014005931207,1980206880032453298,13597137700841305979,1949621800605959618,14036273063962309042,18107692868131819170,16696949569667184971,12876556009316266416,8837384892330062524,8812378428765850382,3133233904748653070,13448002936073235307,12787825008633935794,3159923810509073170,11870000655164221995,13240318453164898110,3164427393081216535,11870005053222490411,8134268520020802334,3132173805500921707,12104072687378411751,12392303048649158138,8875305874653049919,12877893263646844855,12270984258070326034,12964190395754131687,16802359256978342084,12988174568595787403,885884267883339428,14174023519866038874,13309460616594760880,13022361391630074872,12368080152381316776,1202673034496797547,12281624840467614635,4897875232303659687,16196444770002774955,4898310277095275169,234]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_109 : List (List Nat) := [[w123,w5,w0,w3,w164,w70],[w276,w5,w0,w3,w27,w52,w70],[w276,w588,w5,w0,w3,w27,w70],[w276,w5,w0,w3,w34,w77,w70],[w123,w276,w5,w0,w3,w34,w70],[w276,w5,w0,w3,w77,w70],[w123,w276,w5,w0,w3,w70],[w231,w5,w0,w3,w14,w27,w70],[w58,w5,w3,w14,w27,w52,w70],[w5,w0,w3,w365,w27,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_109 : LevelN true stop_T 7 stop_d_7_109 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 404 [10024463611624730539,11835229622976950155,16767080493702913548,18349259561355730592,16479573412185590531,13164756095639746992,2647757808932927929,10109537884527332939,5919175359103450172,876151036274389541,14703735678539877474,13063618487088365794,3335936699329238196,15620963845993062284,13899437436304417983,13022638511728409292,14108869759334400196,16918542529107115203,14755116954775831744,14559588717087738972,13454257236095138492,10073579624187261434,4380889784467049676,1145694304432737340,2191206598829008048,12890361951582625340,4332007321047320164,11393090849836131870,4340453833301171372,14107054983094221910,14720926206215863395,2178769893485923276,18157209937892854859,13100614528254303291,3294131457314995379,6641487780533095858,16139770335366700267,5618140338405622580,13159764171160686490,12949220896097810870,16121738688793786046,11194641544154952884,13092214375846726763,13743789488103997365,3797861320451603385,13541193485779678139,13518414424917625787,12289474062473448267,251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_110 : List (List Nat) := [[w5,w0,w3,w365,w27,w70],[w699,w5,w0,w3,w27,w52,w70],[w123,w5,w0,w3,w14,w52,w70],[w5,w0,w3,w14,w27,w166,w70],[w247,w5,w0,w3,w14,w27,w70],[w5,w501,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w93,w70],[w53,w123,w5,w0,w3,w14,w70],[w5,w0,w3,w451,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_110 : LevelN true stop_T 7 stop_d_7_110 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 399 [16335579352788573819,12820142834888416880,13194270493084463586,4513700513859936743,16479573412184761831,13814425289742842800,5414662382555543231,4363138439171971854,18112170612640447292,3687360427412577115,18149773493382654811,14076945176831778811,12913162385014896052,18103621036602533301,12881075255844855643,6583301447916072437,6569726405179759467,13535502596399894412,6572355783335527865,3196196856933096222,13093335338150798018,8135119107421672895,18112346819132267515,2187600697072786267,2720704338648079180,15842300298094443310,8627730453922252224,15851540233384473115,5616593203706115295,17849136788165354170,6002724123545070125,13102338138455532123,4479886319889472301,16310672098747332059,13988663933283736432,16553197802011936178,1021291662485966321,16212879171036863483,11991638119634650331,13033236980969528155,8803960258754241976,6582939073897358125,6666167348075646028,14251858486916158687,3180317745981959170,13816970775927419618,2472568426776781]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_111 : List (List Nat) := [[w0,w3,w451,w14,w27,w70],[w700,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w366,w70],[w5,w701,w0,w3,w14,w27,w70],[w588,w5,w0,w3,w702,w27,w70],[w588,w5,w0,w3,w367,w27,w70],[w5,w0,w3,w367,w27,w70],[w5,w0,w3,w14,w27,w368,w70],[w5,w0,w34,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_111 : LevelN true stop_T 7 stop_d_7_111 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 316 [10114112880663320802,16773061274331024476,3305851179191565971,16108404914795637854,2716200937725700258,3657734728431315998,6566841381877560108,16999852309991926798,12949049276690832283,13816400558895707484,18171799037167807935,13817289861711998914,13166761898914986422,5505417113191888569,14003139496576689819,13166762573209284140,12835482898198476473,16985803366178929073,877844640740784976,16080994304369888443,13166466055895431586,13198778502442034874,4499634919360804721,3311247842440003115,5493929048813415850,5502091759068076891,6582958315982814028,14004888601362133431,11199215537013072578,2205509598034225966,13020808886107714788,10033538081759140664,11190148409243700123,11230741119415045622,12990712351420375963,404879881400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_112 : List (List Nat) := [[w369,w123,w5,w0,w3,w14,w70],[w247,w123,w5,w0,w3,w14,w70],[w5,w308,w156,w0,w3,w27,w70],[w5,w308,w0,w3,w27,w70],[w309,w5,w156,w0,w3,w27,w70],[w703,w5,w0,w3,w14,w27,w70],[w132,w5,w156,w3,w14,w27,w70],[w5,w156,w0,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_112 : LevelN true stop_T 7 stop_d_7_112 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 410 [5618720884219665403,13311318877208837035,9633451784237944399,16553179301814183530,6570112137881305011,6582939171166047294,16212884668595002363,12661373852959267835,18104007999784075194,14115885267757764187,13237686467725473204,14390627746142347447,16121581252471664822,2165189068110637635,4286084597027638027,827356640625495675,16275933585291815867,14600886319870948016,13901405570758850480,3101606282193170656,14250711601572470574,16661927136545645759,12732435568595742907,17357640472943112375,11430666637949262669,12948043214614113803,2170935959192133811,14754325310421725788,1204080342114025664,13021615034397475346,12829360935306841188,15838117329716426420,14644467095684834227,12969084560050224027,4485501301805990597,12913143923459437387,12760863647890649269,4463597393887824656,5418358885104611988,8873765187046232907,795823541031996187,3595362667236029618,7714158070074191918,5617871160437049011,3595480812364012300,15802553534176611275,15796013669096303435,5426332539659230827,16551673318168048459,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_113 : List (List Nat) := [[w5,w156,w0,w14,w42,w70],[w308,w156,w0,w3,w27,w70],[w309,w156,w0,w3,w27,w70],[w132,w156,w3,w14,w27,w70],[w156,w0,w14,w27,w42,w70],[w156,w0,w14,w42,w70],[w5,w0,w3,w14,w27,w704,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_113 : LevelN true stop_T 7 stop_d_7_113 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 375 [3312045711045100003,13495885882635334454,7740450850639098043,12928545193979130320,7763021789835082934,13526197219240501035,9633453288304588466,12913141546327914587,3869554400418287092,13496086642285067099,822922173598231371,4254510195419085598,827373834721803899,7808198505075436466,8866316059808762955,827267579654114171,2433315975261277051,917375034257525691,795743006099246155,809305626986089339,5415228778557997310,5457812769423019038,16293543155531559499,16192605310004018370,13970762331067638711,3797857327403174694,5617310671300506085,2164892579387886396,16483109438507333605,13818929593075830321,5430833063338691001,8884251088017965027,1022936339294407499,7812370091633337179,13020404462902272735,7753962070452489716,5412514433850891132,3946168345155291955,13525641965818196827,15687644652349209524,15797461166859685521,14641284865831711459,13092976884847152304,95601349]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_114 : List (List Nat) := [[w5,w0,w391,w14,w42,w70],[w60,w132,w5,w14,w42,w70],[w60,w38,w5,w0,w14,w27,w70],[w60,w58,w5,w14,w27,w42,w70],[w60,w58,w5,w14,w27,w70],[w60,w58,w5,w14,w42,w70],[w5,w0,w705,w556,w14,w27,w70],[w328,w5,w0,w556,w14,w27,w70],[w328,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_114 : LevelN true stop_T 7 stop_d_7_114 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 424 [1020992389310100659,13094416825380680161,16225081646406899893,3104303178753198897,3135270786154291889,1781373444717852129,14186333663476888334,3797461588404751155,12903570508321436491,1347749753956643554,6596581560856362782,13093574595114535771,481890403730503864,15528657166331331807,194412213993080501,7718614166138785483,15528656835702075616,568486214032881109,12924290735556309680,13164984243916432170,3595195538514295225,7804161129230588722,12735312691337367523,3687177394145505972,2175771547710579485,6570243764686888539,12942108622302714779,4157837531641756089,13524325533830460251,14186263284659647666,5023414518727701178,16842253919818597467,13525641974307468977,13092484962009267124,10028148451829201333,8774633519482732939,3268729507109069495,1021010958065371996,6641503415964956619,6633410987154967339,2827682618596843307,13386330613361704235,16407383898604292280,8266836200644194992,14464928408426453787,13382922255406248642,3108094571174371810,12876558491843736107,255854300543417]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_115 : List (List Nat) := [[w328,w5,w0,w14,w27,w70],[w406,w5,w0,w556,w3,w14,w27,w70],[w406,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w706,w70],[w707,w5,w3,w14,w27,w39,w70],[w707,w5,w0,w3,w27,w266,w70],[w286,w707,w5,w0,w3,w27,w70],[w5,w0,w3,w14,w27,w708,w70],[w5,w0,w3,w14,w372,w42,w70],[w5,w80,w232,w27,w39,w70],[w18,w5,w80,w3,w27,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_115 : LevelN true stop_T 7 stop_d_7_115 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 469 [3006647592363515035,13674300227340871467,11266926309843515353,12858866698567938738,10060017790384195538,13991448339819486347,2500108692841733161,11280263196430217771,13022928826239146908,4294529532452133695,18118458178847611851,5415083727434991027,3696117964545909755,4265994322177661275,8127603915537527731,3183019484010100507,3421588150852205403,12837658501546098107,8887066529326089399,4264411609033325643,1953167289196434747,10029247320703097819,12732435568478441656,12948045789231363280,8990160170838438691,13218825440741521227,15842285918036801392,13448507909284301704,12876558461759074994,3653311399544307636,13092859304748456718,13020389326221423074,6569674727310287540,3529472675081794271,15786008615812653051,12879365514961599921,16335055452804788924,5425556307437600177,14639860072986655531,12733848440923338883,11093690477160653287,8866193606278123083,12732210558536481547,13323818195915092151,13020119579350491360,12860916801054294468,8884301001964107699,12850312433703891254,13237412867556191175,18180456318171356775,795743094576401227,206244939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_116 : List (List Nat) := [[w5,w80,w3,w14,w39,w42,w70],[w18,w5,w80,w0,w27,w42,w70],[w18,w5,w80,w0,w42,w70],[w38,w5,w80,w0,w3,w14,w27,w70],[w63,w5,w80,w0,w3,w14,w27,w70],[w168,w5,w0,w3,w14,w27,w70],[w38,w5,w80,w0,w3,w14,w42,w70],[w5,w80,w0,w3,w14,w42,w594,w70],[w397,w5,w80,w0,w3,w14,w42,w70],[w63,w5,w80,w0,w3,w14,w42,w70],[w168,w5,w0,w3,w14,w42,w70],[w5,w80,w3,w14,w42,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_116 : LevelN true stop_T 7 stop_d_7_116 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 463 [13021238796806388675,2919673302557275339,14186139972263300939,3680316228788695615,13023201465756004657,12758235069980849339,3126308666630517426,3110599419991122401,5472240718987964624,13126605206595884255,5619859990029230306,13024345109675328541,1264119836972895012,1347105216143264587,16225081646406898353,3099007269172286133,16767430081485263435,12876588339623038481,2471083271810984770,10859222038037078603,8192530836010360635,15145441760448059057,5617027588591848948,1978124587228683341,14899278713913612059,13356652387224199421,17128257125098599617,8586986918556512944,3196389338527771611,3653179868519881516,15339012026654700331,3110635710763414193,12768563846972618163,338578169046151442,11169166085970529691,5480243218663324923,12766342914722743116,15339026164188392210,17704407779031375671,12745121803046784333,4239258526844538354,3310374884819938145,16078115505075499099,16306426404344484960,13597124760122994960,10054439198511932092,15182526236182981564,5616519465324982961,3110618118577400621,13484545984100993931,8956574169780391244,6570242584387842274,1304832349086362546,5484623609503396539]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_117 : List (List Nat) := [[w138,w5,w80,w0,w3,w27,w70],[w139,w5,w80,w0,w3,w27,w70],[w5,w80,w3,w39,w42,w70],[w38,w5,w80,w0,w3,w27,w42,w70],[w38,w5,w80,w0,w3,w27,w70],[w63,w5,w80,w0,w3,w27,w42,w70],[w63,w5,w80,w0,w3,w27,w70],[w5,w80,w3,w27,w42,w52,w70],[w38,w5,w80,w0,w3,w42,w70],[w5,w80,w0,w3,w42,w594,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_117 : LevelN true stop_T 7 stop_d_7_117 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 447 [2250457357420796699,4268017216912224432,12735270848554295777,1202667266975138288,12759174643764737201,12807327705305493684,4254507136152032177,7052983616263638331,13029108046794376823,1228088277512270032,5409134433662683979,2442020045758139147,4129564804936235343,17637447255337087187,3589421555527703885,3725421763798348382,3723155671012848413,12889209590108066097,15213103800917289657,12690900705158541536,1003156261261333427,6990138795592071995,3599871572851089677,13736506264207356463,2234341084606099674,15212880200254271696,17352984047330194644,17451383744942366498,16111080054813691185,4229653921052884048,12334790588782154593,946035012464877227,2373648651054197518,17357913166863000799,2377535448888847949,16232677257488972603,17586368807412502000,12392250287208927008,5827453468589219597,1099146657219607229,5827390795900907746,940479305582185981,14178453185747570911,16360816641305218356,3617997668466504904,4493250144991818530,951019417274919851,1022547132611825004,15399411446807597325,984895971822530768,15761104325741567758,17352984668203201008,1012520411499203874,940595970351653087,5497957317681548796,3146656747933929468,3802376052654389823,13420564388453895276,957364542961795018,6603397156494355452,43867]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_118 : List (List Nat) := [[w397,w5,w80,w0,w3,w42,w70],[w63,w5,w80,w0,w3,w42,w70],[w5,w80,w3,w42,w52,w70],[w5,w0,w3,w14,w27,w709,w70],[w5,w0,w3,w14,w27,w710,w70],[w123,w5,w0,w3,w14,w220],[w5,w0,w14,w238,w101,w70],[w711,w5,w0,w3,w14,w27,w70],[w300,w0,w3,w14,w27,w653,w70],[w711,w300,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_118 : LevelN true stop_T 7 stop_d_7_118 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 445 [12336127603511070123,14606082573154443116,12325889417440738815,18162187901927813663,1007764308795173803,12835061352565051051,1056975919884451786,940529178242911531,7817771725354117931,942150430132876045,946020715329182478,15903018485650492843,1084594530719281376,2373626614201131250,15280468292512538847,2103414188046938336,14177561227559772957,15046760279713042644,5490507121971017137,5635607712966435283,15118834072327402930,13092482819241129393,13668914915066369221,14654825866928536423,13963016037859790000,15788454191447589569,12950016855072209691,7402734419945698919,3178446668779188663,14610206889056541740,6752705310140032673,4370297636539632414,5900782752888382750,3344999034421293854,16492074418179465067,12963108080391704058,16581182642921452388,13899967786166707760,1976431394740004961,13383769802267276814,3178538269241212095,7161681062388374572,7332113476647058206,14295334735493423886,7041296406221799780,14218358556282959387,7011096452264080993,5556409620723276571,7371300102316907622,28]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_119 : List (List Nat) := [[w5,w0,w3,w14,w27,w712,w70],[w286,w644,w5,w0,w3,w27,w70],[w644,w0,w3,w14,w27,w712,w70],[w169,w38,w5,w0,w3,w27,w42,w70],[w169,w38,w5,w0,w3,w27,w70],[w169,w63,w5,w0,w3,w27,w42,w70],[w169,w63,w5,w0,w3,w27,w70],[w169,w38,w5,w0,w3,w42,w70],[w169,w5,w0,w3,w42,w594,w70],[w397,w169,w5,w0,w3,w42,w70],[w169,w63,w5,w0,w3,w42,w70],[w5,w0,w713,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_119 : LevelN true stop_T 7 stop_d_7_119 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 425 [7904307392024371433,14654825559699972963,13963016037859790000,12747011097018680001,15814141718136830823,16794316708827072731,7364426883332794722,11032519146502971488,17731060280484544966,1955391153254883104,13971520776081054541,16594941911894308036,6113158267076482256,1030652845078819317,2520277597884861516,17518759531878784413,5575762420513754701,1088519749447430879,2373888368818671090,17442394137698635547,18356642253609126944,7355420193778765645,6143181046140116833,14544409639710798863,2243060960781978068,15125851296077136120,1399612558100523472,11322324139686376349,18003661480794201116,11357317724844657709,3598991404165616415,5524525088318365597,14546563296591659340,3802071262635815140,17767790476650151020,11814290095711517795,11334457197473831964,14254983520261031619,16078401257772007908,14542656230958350836,14972985196789679311,4548900932934420692,2171000144180235766,7202184118949515021,2248176883209658220,1125228201391370520,17744089808880386500,14544409639560339329,1090139456175131092,4681526176469975538,9142507256090104847,3335863351913156107,204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_120 : List (List Nat) := [[w5,w0,w616,w14,w42,w70],[w714,w5,w0,w3,w14,w27,w70],[w132,w5,w3,w14,w39,w42,w70],[w123,w132,w5,w3,w14,w39,w70],[w171,w132,w5,w3,w14,w27,w70],[w132,w5,w343,w3,w14,w27,w70],[w132,w5,w3,w14,w27,w84],[w132,w5,w378,w3,w14,w27,w70],[w132,w378,w3,w14,w27,w70],[w132,w5,w379,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_120 : LevelN true stop_T 7 stop_d_7_120 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 354 [16216946910054522443,14632699942082308529,3115952064168012561,9419326088004119515,14821540660426170667,8985293400000487605,16671441226310802187,13023498364364108976,14720942415866541508,13668738989606980539,3183473760404552637,7371043155051066562,13020946914954386460,2053843789692781764,16522313222440858956,5425862128931990960,5427741776004520988,16959407600030562389,5412855426886343452,5427713089126303772,4259854920683584341,2473966355989865006,816641693385956219,12818288941146092043,2164857192384385504,5418921831316108467,11408146385766921394,3594068087638015499,5411949210567396171,16191941158946690379,12817840826460791733,4470700398189687264,2164857395015787699,5899910003910817765,13020783980757468485,6001973605996553524,33908722462]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_121 : List (List Nat) := [[w132,w85,w5,w3,w14,w77],[w132,w38,w5,w0,w3,w14,w27,w70],[w132,w63,w5,w0,w3,w14,w27,w70],[w132,w38,w5,w0,w3,w14,w42,w70],[w132,w63,w5,w0,w3,w14,w42,w70],[w132,w5,w3,w14,w42,w52,w70],[w132,w5,w0,w14,w101,w70],[w171,w123,w132,w5,w3,w14,w70],[w5,w0,w715,w14,w27,w70],[w68,w5,w0,w14,w27,w39,w70],[w5,w0,w3,w302,w27,w39,w70],[w5,w0,w3,w574,w27,w39,w70],[w5,w0,w3,w716,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_121 : LevelN true stop_T 7 stop_d_7_121 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 423 [12258329700648430677,16768391255222708811,5418932288747675297,13362381367929381662,4317804346016276230,17345345097731910422,3146634170385290509,7844315131271981899,13564626770840341323,5434733185666823346,13564644363026477409,5425635909901699883,5488832118805044146,1277658637303688255,13021252070614021298,16361125223639082168,12746515915256411313,14937090539892015560,17644904767782859963,9173259547603586548,3904873985981815947,14173755238715285323,14275395652971875121,9495933870271138657,893432690354445190,5484404372517729611,16797332080866669852,16388845815658852399,6570243764686888449,7853147022607285115,6700225389152562045,12749322274405580283,18425572765785305327,13812839104124812048,13240504631790909647,12950016842419647678,16695060111952046003,8319470930886966192,14175000325973849979,13401479627953317040,13020442756705137588,13525071349280720055,12803935739292382386,7723896169629530039,4265855303222516891,11190120382808863667,12915680633421149619,100286190503357]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_122 : List (List Nat) := [[w18,w5,w0,w14,w39,w42,w70],[w38,w5,w0,w3,w14,w39,w42,w70],[w63,w5,w0,w3,w14,w39,w42,w70],[w5,w603,w3,w14,w39,w42,w70],[w58,w5,w3,w14,w39,w42,w70],[w342,w5,w0,w14,w42,w70],[w5,w0,w3,w170,w42,w70],[w5,w0,w3,w14,w375,w42,w70],[w171,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w14,w39,w86,w42,w70],[w5,w0,w3,w14,w39,w86,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_122 : LevelN true stop_T 7 stop_d_7_122 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 439 [3103740091737258930,5056967030096113969,14186073066605398971,14177530298029618367,1491020310977360321,12883614410270788539,3804368249676412080,14042130440340560748,16112487265243959221,13496121653528746484,17364591732992494371,585379226017914189,3796785156743482035,12890185364761279246,7835256421007176485,15834460558356433843,14324763505784107771,13092871985275024580,7724794708785565237,1023077750065115619,4051044880749540139,13816966355493284654,4157635318858769849,16374625755709978035,16090846330988180145,2187534793556605428,12766344928019291691,13092723550168243762,12933366358894557410,13298488527658738438,4160398843974681949,3103738704220638107,13091980073699001425,14653581851668219919,12876554055905389515,3312464307135667036,6146346645926931612,17644979859330190472,15806307427835820172,5526801554555493256,17853887098994842523,17896034344825039917,8951898751532468557,5465054040733473595,10212153009770181723,14461551971326290139,6842339884061275569,16106476353032125508,9420020]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_123 : List (List Nat) := [[w376,w5,w0,w3,w14,w39,w70],[w35,w5,w0,w3,w14,w27,w39,w70],[w231,w5,w0,w3,w14,w27,w39,w70],[w5,w0,w3,w365,w27,w39,w70],[w5,w717,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w718,w27,w70],[w123,w5,w0,w3,w14,w375],[w5,w0,w3,w14,w27,w719,w70],[w5,w0,w3,w14,w27,w720,w70],[w5,w0,w14,w27,w720,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_123 : LevelN true stop_T 7 stop_d_7_123 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 378 [12987074591122520891,3313160281977994063,5498433332877929916,6579675884700353000,6565275309415565326,12955494102340855899,17775746186298011134,13743239090087349538,14042201076916223935,13238248365326908349,13237400813459191731,13020668190901383364,8321439079014251442,14175000325973849979,13097413426060895408,3870196493746550217,18143697551642315723,12805833587489217372,12924272915615166900,1029985340137588157,3700610573327053723,12932826195211791147,12879365557974145841,16657456022284518076,14617334032512020912,14448321866547241666,17599503031755152978,11408149242839845677,13020401048294254667,12818171751722425908,5418607896686376373,1979821017126890315,12924260844488016311,13382928659212584373,3184972229482486678,12941992812510655171,3178258993342262841,3196248663926780611,7718661669666380588,3797910105302473627,13207733296817200030,208769648121754340]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_124 : List (List Nat) := [[w721,w5,w0,w3,w14,w27,w70],[w722,w5,w343,w0,w3,w27,w70],[w722,w5,w0,w3,w27,w70],[w723,w5,w343,w0,w3,w27,w70],[w5,w0,w57,w14,w42,w70],[w5,w0,w3,w14,w84,w42],[w48,w38,w5,w0,w3,w14,w42,w70],[w48,w63,w5,w0,w3,w14,w42,w70],[w48,w58,w5,w3,w14,w42,w70],[w724,w5,w0,w3,w14,w27,w70],[w725,w5,w0,w378,w3,w14,w27,w70],[w725,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_124 : LevelN true stop_T 7 stop_d_7_124 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 469 [4294529463290671819,13816970775927419547,12837143680297126333,5632245988034551337,12745388954040274587,12731873748151678897,932796811963646135,827356641967700748,13771827663448292139,8124717734761767108,8866354511135324974,13771827663220706171,8866227618375736996,16878976422747273995,4254506623020622005,5425467608285449019,2381009318264376332,14716704530900497938,2465352331760546994,18157276904626971291,12911172980416670619,2532345929392075565,12876040038260519474,2511657488544900276,5414648687814125608,16078468749788404635,13092476812567392194,423333945457635797,3696079956190896945,2171617044054573643,2371160758871542603,2110821198546543179,246514196827298589,12335365836264550507,12907311091091682011,6704083493978136060,13525644154086950367,2498127870339919354,12374954022244770459,16338083303958229539,14636949146006041392,13194169712356596027,2793008890650804157,11249473753071131406,3725518664005956578,1025481183379807451,13815280812034342323,3183019365857172348,5425486574357820251,24481412091]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_125 : List (List Nat) := [[w725,w0,w378,w3,w14,w27,w70],[w0,w378,w3,w14,w27,w42,w70],[w0,w378,w3,w14,w42,w70],[w61,w0,w378,w3,w14,w70],[w5,w0,w3,w14,w27,w726,w70],[w660,w0,w3,w14,w27,w726,w70],[w660,w0,w3,w14,w27,w42,w70],[w660,w0,w3,w14,w42,w70],[w61,w660,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_125 : LevelN true stop_T 7 stop_d_7_125 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 342 [8873980992260092731,3870093683633883915,13021229466085706526,2176562308995828534,12928545019588227899,16366983421542970822,8866315757709108658,6581266877772931851,12813360116081566499,1018696574536299316,6570306711774683755,2369775535705451355,12847402710187517362,9094657389075351220,16293518492040916530,2171267948083274929,13669472957874380363,337826816937835955,4148298060269292723,4121050236836404059,2162577400896109358,6176039933912484731,6787083599485076917,12890150083293852475,827267580345758469,241880855855084291,12911876220455477296,3315267466870174516,12847398509975965234,14246495064882826020,136052942569355207,33309049217950]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_126 : List (List Nat) := [[w5,w0,w379,w14,w27,w42,w70],[w5,w0,w379,w14,w42,w70],[w5,w0,w3,w14,w27,w727,w70],[w5,w0,w3,w14,w380,w42,w70],[w38,w5,w167,w0,w3,w14,w27,w70],[w63,w5,w167,w0,w3,w14,w27,w70],[w728,w5,w0,w3,w14,w27,w70],[w38,w5,w167,w0,w3,w14,w42,w70],[w5,w167,w0,w3,w14,w42,w594,w70],[w397,w5,w167,w0,w3,w14,w42,w70],[w63,w5,w167,w0,w3,w14,w42,w70],[w728,w5,w0,w3,w14,w42,w70],[w729,w5,w0,w3,w14,w27,w70],[w85,w38,w5,w0,w3,w14,w27,w70],[w85,w63,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_126 : LevelN true stop_T 7 stop_d_7_126 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 418 [13382928649425728155,4265948861825955974,13669307618843341891,13600223516749050813,4663390242198997820,13020437153626334078,3695278823221140260,16439021705364812242,3664560870958770979,12847402817588317619,4482711086450835012,13020851221239182155,3582362206565446196,15194963913052216114,13320386235316810532,12843338925636563901,12948177762961067580,16779246234047818940,484536392900588464,12950315914028626479,481986522933019808,3657823162774360591,1953292017603431371,14034832390515010999,3617715093978727858,7730481997402023347,12712309282651844080,14501021525777298185,16106794073003853763,13241464646676165637,423210498297920566,148347993553045173,15837975887816452971,14065499280265559475,3683421003834706054,13743274520814142043,14653322147880743157,13744343392565968567,13171838958192406764,13083772440731370469,17618960582889093470,6630964818382741297,1101705410823387167,7146996]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_127 : List (List Nat) := [[w85,w5,w0,w3,w14,w27,w86],[w729,w5,w0,w3,w14,w42,w70],[w85,w38,w5,w0,w3,w14,w42,w70],[w85,w63,w5,w0,w3,w14,w42,w70],[w85,w5,w0,w3,w14,w86,w42],[w85,w5,w0,w3,w14,w86],[w5,w0,w14,w240,w70],[w425,w123,w5,w0,w232,w14,w70],[w205,w123,w5,w0,w232,w14,w70],[w5,w0,w3,w14,w27,w730,w70],[w5,w0,w3,w14,w27,w731,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_127 : LevelN true stop_T 7 stop_d_7_127 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 442 [13093166657604971355,10156988824934701957,5175444370513156923,6595718353930336952,13637943880144107611,6943979479246996552,325037818575783391,7839554150311422827,16243406110308634331,14395410643114178240,13971779950070838987,15031725830824463037,16082909328889623033,11199051180946143237,18136703951407383024,7740439117767351597,11179541435952421768,18134759828414480306,13260250190320720795,15615587070097881786,12347499996360783281,423072840897833819,9848400058346659322,4677088731019828139,14246496070432277940,13383204774203471290,13631820227443078581,13861508709266010340,5694203458622391775,13457275436508928798,98510425267156405,9355185695106997595,6771356747256597262,11991479472945343521,17660266985645348319,5449573710403232093,4969335997760031500,8956267798659483306,5523218836575505228,13962497782865714972,13961952485041095873,13026596711173505745,4955304386766916676,5537525325426747044,3250750228718689820,15788453830257875996,7371050409426990635,1978877648867997227,2030046031284638135,3106317280694220331,3127269709292718950,13194269699756702902,126877876955261793]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_128 : List (List Nat) := [[w5,w0,w14,w17,w101,w70],[w5,w732,w0,w3,w14,w27,w70],[w18,w38,w5,w0,w14,w27,w70],[w18,w63,w5,w0,w14,w27,w70],[w18,w58,w5,w0,w14,w27,w42,w70],[w18,w58,w5,w0,w14,w27,w70],[w18,w5,w0,w602,w27,w42,w70],[w123,w18,w5,w0,w14,w42,w70],[w18,w5,w0,w14,w27,w86,w42,w70],[w18,w5,w0,w14,w27,w86,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_128 : LevelN true stop_T 7 stop_d_7_128 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 448 [12891144014836145739,7146760392038017464,4748636122549996334,1030680598096492094,3110715737841223752,13237128993770527863,6636914404659868599,8803460496114956059,8102001749275670395,12684029703704981505,7429533897648178864,16171136826906569904,14182069282628568257,1576203854445597917,17775911936404320632,12733565906783801693,13165841862346107760,7760086936675811564,5617326068123198175,7044014636896578419,2648317567300710707,5437165765066378139,7713454822585512471,13478740745661296747,4953127582176059575,3151758582879075261,14179214177131609265,2644376840020866740,7934137185412559547,1741639243950395716,2038728486520272910,12876284882701720652,13458001144217652034,15842322801548870456,17637442036952763272,13640079781906858333,16088199555658983610,13697099608740482325,14649281722616322756,6583008853787692100,14347367924263230532,5617873031045611889,14462945625113631746,6772235926796751297,5463072852983275505,8192542191776570557,14647055418394942347,20755574937469924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_129 : List (List Nat) := [[w376,w18,w5,w0,w14,w27,w70],[w18,w58,w5,w0,w14,w42,w70],[w18,w5,w0,w602,w42,w70],[w18,w5,w0,w14,w86,w42,w70],[w18,w5,w0,w14,w86,w70],[w376,w18,w5,w0,w14,w70],[w18,w5,w0,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_129 : LevelN true stop_T 7 stop_d_7_129 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 397 [795367678252292999,8696927732535892925,4925631272908862535,2025647349120600860,5497800154031082572,3104301085761490460,12836140968514235323,1013920324165266187,13638233702666021819,2502634397953483451,14645163597753990587,16335325210928597777,2173864827999169281,1995863381235147442,4506743417604877070,12762099926907456428,9851819657895524530,11199162574864943902,18146334169804073883,13631222558771581533,12399179246492949501,10023902861097218737,11181955953202080796,13092501480671852980,1047946851955093736,10046331665288546372,12908969697908366475,13310022442861878774,6772252586620862920,14464386508108201298,13014081592664570561,14462722755325102264,13309433535425268417,5021769451589647048,2056890617589942318,13963613718845303836,10064435259548154561,13310594069857807374,15784707017863652404,5434555346368889060,16437746714144050059,13381519107110253745,12423380282552240564,2532]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_130 : List (List Nat) := [[w376,w123,w18,w5,w0,w14,w70],[w425,w123,w18,w5,w0,w14,w70],[w205,w123,w18,w5,w0,w14,w70],[w38,w0,w3,w14,w27,w594,w70],[w286,w38,w5,w0,w3,w14,w42,w70],[w5,w0,w511,w3,w14,w27,w70],[w733,w5,w0,w3,w14,w27,w70],[w38,w5,w0,w3,w215,w14,w27,w70],[w123,w38,w5,w0,w3,w14,w70],[w5,w0,w3,w14,w27,w42,w109,w70],[w5,w0,w3,w14,w27,w42,w109],[w397,w63,w0,w3,w14,w27,w70],[w5,w235,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_130 : LevelN true stop_T 7 stop_d_7_130 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 460 [2728984185396824644,5425919782813562054,1576054031807570378,14179614800306014397,13970663855588754625,6596555477754110410,4907950648643306587,5412232372064754764,17421271800774707727,14775778540663869245,11656654809122745805,5412232369938541644,5504460995901573919,16268355987979390122,16148978015758245074,13027429039875162034,13812787013650202554,18139650321469361161,16074105574357604043,2203308306013860066,13750861016663506608,14645340726121513198,3294131459167320043,30133983442947506,12950430773566554219,14684840384756170430,12990269029690225079,7711041286441033373,1698920862080592640,7780958377495511147,17031940252255480827,13102196973891222508,3183022005973012717,3599473269107567453,6743531141113797902,13672855559945821083,18099117597245029327,10416988532613381052,13027429040143597488,774548469648965562,13878962695961698459,346706479447785396,13533241906155207616,18094912138846890767,12712372649569145056,12343429361159288009,14965633064326770939,13098356423543209412,13454163823085401786,16625801870376351422,13167907156101287364,14609055682691255750,112772797]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_131 : List (List Nat) := [[w383,w5,w3,w14,w27,w42,w70],[w384,w5,w0,w3,w27,w42,w70],[w286,w63,w5,w0,w3,w14,w42,w70],[w63,w5,w0,w235,w3,w14,w27,w70],[w63,w5,w235,w3,w14,w27,w70],[w5,w0,w235,w3,w14,w27,w70],[w5,w235,w3,w14,w27,w70],[w63,w383,w5,w0,w3,w14,w27,w70],[w63,w383,w5,w3,w14,w27,w70],[w63,w5,w0,w3,w525,w27,w70],[w63,w384,w5,w0,w3,w14,w27,w70],[w63,w384,w5,w0,w3,w27,w70],[w384,w5,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_131 : LevelN true stop_T 7 stop_d_7_131 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 463 [16347827723612436451,14318569064197992993,12908920595545371829,12908173580075480244,16335447944676989749,3327582566192982899,3124490285148220203,2174037385237180091,10019994098744388459,12324582064296536622,13097561589452484939,6772048105390104062,3336587862653824194,16557519018408273119,7736176303797329392,6655443242573585500,12347845447874717151,14467195627307651295,12746812804434347477,13994336691397446602,14897551075891537597,13172675647987758005,16492002950021822142,13740751703970332339,13742961556058717882,12807869791951696700,16945968481371872113,14607643879467769708,14251277935918890683,14252403866158745035,18354067023606629835,16106559692311835485,13316786476520748341,7812369924416780494,13170415056482328427,13456129749973124790,14438413464963513802,3882010024481394173,8866282143839665847,14249968805100586434,16114545726789198075,13098633973977172864,13898772794393870560,15882995615741074485,15856712954195014159,6655717778820717756,16311469565485517660,2259705719086079068,14106899506483545720,13899734309059020243,16626658769555016644,17833113634804719040,13267424645581855873,16123552926138746305,14317708165020762165,14827469428132004533,14683355530344651429,13165653170252531381,8336417151631351238,13572965536557333406,2207300043586792028,99237419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_132 : List (List Nat) := [[w5,w119,w0,w3,w14,w27,w70],[w63,w5,w0,w3,w215,w14,w27,w70],[w123,w63,w5,w0,w3,w14,w70],[w5,w603,w3,w14,w27,w52,w70],[w5,w0,w3,w365,w27,w42,w70],[w5,w0,w3,w14,w27,w86,w52,w70],[w5,w0,w3,w14,w27,w42,w166,w70],[w734,w0,w3,w14,w27,w42,w70],[w735,w0,w3,w14,w27,w42,w70],[w5,w0,w3,w14,w27,w42,w736],[w737,w58,w5,w3,w14,w27,w70],[w5,w45,w0,w3,w27,w42,w70],[w5,w529,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_132 : LevelN true stop_T 7 stop_d_7_132 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 465 [14253364359180606508,8987087760045028277,15799855981067180827,15205805186951896156,3881854851702715861,6763296193525958104,1665051771943663071,9537856381067321132,18148623159275794683,6749615314020193787,6729440373721783109,16562755869696247258,12952737313700397297,3882097442248981302,12851881570806216121,13816963060531868859,2383726600756639414,16337854090085905083,8278382151292531891,13311130768930682667,10068724246729408181,6628038593916773148,12887945017229007787,7728095268993994687,13165143192074171035,3725008279117877183,2716483265605448507,2525247305313203379,216273204276835763,232836662030829872,5425483344272962379,12923976541468145587,4593587136664786357,2176562309277416299,2536851172538692411,827312907256967907,6572356197264591739,16398553999518422363,13022073895139795744,5425476034858825659,13456125373328339747,16334870080003100106,5616750357095328627,16983847486307938908,13509474305419491248,12817490053218155387,13448567283697366194,14829163655291072184,13597421430524726213,12685997052425714105,13839281235467357133,179624051009211]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_133 : List (List Nat) := [[w58,w5,w0,w3,w509,w27,w70],[w58,w5,w45,w0,w3,w27,w70],[w5,w45,w0,w3,w27,w70],[w5,w0,w385,w3,w14,w27,w70],[w123,w58,w5,w0,w3,w14,w70],[w5,w0,w738,w14,w42,w70],[w5,w0,w3,w14,w739,w27,w70],[w123,w5,w0,w3,w14,w86,w42],[w123,w5,w0,w3,w14,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_133 : LevelN true stop_T 7 stop_d_7_133 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 406 [7255663948667272427,1013885462104853262,12879323224720739147,14173459469988416292,5457496045106449192,12877116107582544715,8875270276662557630,14468568856870661051,13023201465755450299,10092209624221240827,16335092074731506875,8194051739880174769,17849933434469161742,11809196791742275085,14394879757941852542,13598308680875558331,13194169755867920517,8961015210564144565,4676345132106874045,11194641575586776504,16211474549222093659,12368064274180103163,6569674728643716038,3870197002751304415,3342203867574818755,11239853938676248875,2166989114781867548,15784586390531743307,12783582333262241201,13238245212845465106,13237125729233040050,13597137700841289651,986771121887163842,13329389265384943024,16779090293051100815,5606910882869969986,12347739175329140315,10024040648906015940,10156988450548738076,6569771676821521470,1028759013453179819,15905795639378451595,6565153535498236388,6770523454881618827,12963841728823208899,14859028337218417096,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_134 : List (List Nat) := [[w5,w3,w14,w27,w42,w94,w70],[w142,w5,w3,w14,w27,w42,w70],[w107,w5,w0,w3,w27,w42,w70],[w376,w5,w0,w3,w14,w27,w86],[w5,w0,w3,w14,w27,w173,w70],[w5,w0,w3,w14,w27,w86,w94,w70],[w5,w0,w3,w14,w27,w94,w70],[w5,w3,w14,w27,w86,w94,w70],[w5,w3,w14,w27,w94,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_134 : LevelN true stop_T 7 stop_d_7_134 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 452 [12384015705242918076,14246801064578571435,12347562914993257926,12384015705242865243,7830471591106174123,16981855784195107692,13106507749449816923,4308752061197138739,3617317714906627292,12733843607378877230,13066549675819151543,13559057234476610229,13599987815369464875,13509597644967324636,13961928163133759019,13166478719469019825,11181461818890500799,13814807642188282756,13972493202152532879,13572802854758680762,2187865809850493788,4258731729069497532,11181327830747921387,3196478331909806892,14036538131098632896,13673447222394863538,6594877042955564469,6565275207672477151,13275393081785960556,7817736536652166591,1034678986306526905,6623403464926845931,7790765471805676846,3657816092452809917,13740965266802019931,16554865182892208833,14685620235003937472,14685057285152951755,15914714063032114685,13674544484060287199,14827872331632592309,15885024118099956477,5034800486717474271,13479234839710123444,6772789101369675205,15761977538243189844,2209925305721904629,12751603458606349420,12370081350911602620,13530578958519352411,7832035795663910325,14632102121720118031,16554874955182962102,13455266637559477952,5980427049555161845,13479092659112396255,13350322597484278005,13094439182105555189,3765]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_135 : List (List Nat) := [[w142,w5,w3,w14,w27,w86,w70],[w5,w0,w3,w27,w86,w103,w70],[w107,w5,w0,w3,w27,w86,w70],[w107,w5,w0,w3,w27,w70],[w5,w523,w0,w3,w14,w27,w70],[w5,w0,w386,w3,w14,w27,w70],[w38,w5,w0,w3,w215,w14,w42,w70],[w38,w5,w0,w3,w14,w86,w70],[w381,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w215,w14,w42,w594,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_135 : LevelN true stop_T 7 stop_d_7_135 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 434 [14683341975140986459,14685057259114579389,13676805054064739773,15856711624249684821,13673130459932864347,15863185664720619440,16551239790713002834,2066233431788051952,2079622599081245884,16090782866989886652,16131035550129966895,13962774855246983493,6997621492353621489,2047663255540471324,14186840964204702742,14347496252825985482,13961977645025833412,14829170282743972273,14688696655520975821,5034879097506844157,15887534531928784320,15891973730982027147,2025646885266239711,13310999525379848843,15916668830974470322,13539855737969371019,11658636093420646887,16335094740084992798,11212744113121885859,16950243181257882460,8192531281964907499,14034867580104399708,13382083265171617218,11398036479534290393,14672265358840912748,13740965693044065720,13669637307657580977,16553468436491190981,13466571211597328770,12996223503364233993,10023918255093780102,9709134859635026908,7753962070468356878,7772120505006152718,423160093164565279,13384072155717090760,700799908583425721,13972906850634656619,3128891332034870454,7740417309938811435,7790835296166964123,8965574611085032300,14029174492571397019,115377]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_136 : List (List Nat) := [[w5,w0,w3,w14,w86,w594,w70],[w5,w0,w3,w14,w42,w382,w70],[w5,w0,w181,w3,w14,w42,w70],[w5,w0,w3,w14,w42,w109,w70],[w5,w0,w3,w14,w42,w109],[w397,w5,w0,w3,w215,w14,w42,w70],[w397,w5,w0,w3,w14,w86,w70],[w5,w0,w235,w3,w14,w42,w70],[w5,w235,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_136 : LevelN true stop_T 7 stop_d_7_136 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 399 [13577063816897784731,11194748817150459803,13555443163068071003,2056945173077442203,18139650457209674891,16840848727550701800,11815681534562167680,13531833324513540671,13599688559983112425,13583185310551622121,11212832755888621576,2164455572901002235,16492038134260412571,14629600134648219332,3110699589364723915,9782658396907968193,11203840666127501000,2277464648595387104,12972019957578801650,12739446436868625146,700785696558594489,17638987714943593246,11239735317935705234,18130361085888901019,11195396376817081243,17637439627483500016,16112749149915127629,12889490993413012293,18130100159680983049,16455577775959415803,13815284118543375180,3103736728246894073,7753801836773268984,15267092353368423515,13383512512754993336,11194064081446964873,13556382570932612715,11221878025734564796,7781089569249410062,7740595307054871326,12487908658722754783,17644969160004330719,14323635701129066179,13172100057777618102,8936021454981173938,7745184337077496968,6769445366302443262,6187811707865653236,13170714196522219201,12812986742644477430,13285474298410955494,130647678454]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_137 : List (List Nat) := [[w383,w5,w3,w14,w42,w70],[w384,w5,w0,w3,w42,w70],[w5,w119,w0,w3,w14,w42,w70],[w63,w5,w0,w3,w215,w14,w42,w70],[w63,w5,w0,w3,w14,w86,w70],[w5,w0,w3,w365,w42,w70],[w5,w0,w3,w14,w86,w52,w70],[w5,w0,w3,w14,w42,w166,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_137 : LevelN true stop_T 7 stop_d_7_137 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 396 [5418712375389991459,7714141845552581427,7720494341621165554,2471151431744969518,2644258524073435363,16336444490392056395,7722313397055662902,12819128976746405675,13108767659605012968,12745952973053932210,7796829091018801640,14684933326943073132,12720535346571055403,6770052911536133814,16099063815636606288,7734191245529306197,2025541766036709227,16009720900031263019,6771099048582164635,9707584224683060021,13310021233132615860,12747556856268908550,11199252067566613974,14825967649933943519,14127581984574269115,11199287410996665805,15882906826931202923,3151308745680411803,18157277082715630379,3110785705876294555,12878935603622884017,10028156941570390827,7753909291803446827,2093710994266889067,13673523543990360861,11204018525024275129,13093575661068704542,13382647872179494393,13093576867083497928,1052710977880444863,2093710994257129579,17854178067459365661,14323636796427585712,13596624271743236535,3142205887836011701,13242187652557968049,17316129128383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_138 : List (List Nat) := [[w734,w0,w3,w14,w42,w70],[w735,w0,w3,w14,w42,w70],[w5,w0,w3,w14,w42,w736],[w58,w5,w0,w31,w14,w42,w70],[w58,w5,w0,w3,w509,w42,w70],[w58,w5,w45,w0,w3,w42,w70],[w5,w45,w0,w3,w42,w70],[w5,w0,w385,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_138 : LevelN true stop_T 7 stop_d_7_138 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 414 [13483260179468979747,7754068241506519883,15146488670295120731,2531906049358902449,2716269685162855182,15687359437846235934,18303473558593320369,5418757459125744384,63933165770842915,2644258552198071728,2565920782506892107,11179258851144442418,3705155566647901179,2644515344537035570,5412802410196382243,5412805249132077643,2133382115596379314,11212589144796257115,14304943104379833139,14449448538160888758,1025054571257838007,14246490065390384027,13917472803164441021,12878906574966742822,3154703102003950770,14173735969985180235,13673628081473856692,13505189361805412042,13526937375194491661,14395959303970403003,14027672649379036091,12383979219493567270,16080994361289088555,13675948542611603426,2297593434322678248,15830763727922314160,3110785763986094880,12745952973053616351,8939414322898732008,7799772740557765820,13599947013911989100,7793628449128755474,14395508949161704556,137287109048269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_139 : List (List Nat) := [[w58,w5,w0,w3,w14,w86,w70],[w376,w58,w5,w0,w3,w14,w70],[w5,w0,w14,w619,w42,w70],[w5,w0,w3,w14,w86,w42,w94,w70],[w5,w0,w3,w14,w42,w94,w70],[w5,w3,w14,w86,w42,w94,w70],[w5,w3,w14,w42,w94,w70],[w142,w5,w3,w14,w86,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_139 : LevelN true stop_T 7 stop_d_7_139 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 455 [10215460947966520284,2066058062611110670,14245746001511680988,14579805096042728909,15687649067120639435,14608196990240404913,6600928716888062941,6583026374059793243,18095018948064664371,12361048760125076731,9848118442163219484,11212656420080819068,13524973079955790683,12745945345191698731,2173864310766191081,5467684733074481843,2067466349495300785,2151610243388162507,2137991409993309292,6187863828124252251,12370081448562706620,2246717693888286648,7790502070314250348,7790415208913923163,6587828764080414043,7817242333282049451,11226186116817993068,3128923512487916491,6573048102640161457,15914802971735206780,13608959693352123580,18288492194687868092,16077529740569531741,1071000595313053269,18286636516354409775,15885028421606839901,2093853002836370911,14605698916760074930,12999041492883124471,7835189326261963450,13674951278100990735,13547943437743803066,14632108288365263996,16118662076659904758,7340601777625415888,13675111921653106373,14323247675279788730,8970239134427730678,2137921662198921999,8984956949661159388,1142820421665324140,14682251408685782459,14685057293742755277,2151836802939079629,12814356971607238066,13536900385217428933,14246501696756767819,17716533876731266525,34397]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_140 : List (List Nat) := [[w142,w5,w3,w14,w42,w70],[w5,w0,w3,w86,w42,w103,w70],[w107,w5,w0,w3,w86,w42,w70],[w107,w5,w0,w3,w42,w70],[w376,w5,w0,w3,w14,w86],[w517,w5,w0,w3,w14,w86,w70],[w5,w0,w3,w14,w86,w173,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_140 : LevelN true stop_T 7 stop_d_7_140 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 401 [3696104145446708003,17429548634356196171,13608792532503904045,5413921980271090876,5412805249132077643,13092489428617340082,14685057280857200085,18071760914990484941,458801786822544356,3415239237090597963,13952254977234025935,13962867217857904074,12401970396289624769,12442403620426292252,5484447685384281116,13900560042016759724,13599987467466738458,10069076647069146332,1611723295724387261,15516554230864010427,15891843746597748175,14463506709642765791,15861268690461309117,16338608508945313419,16080994305457400630,13676248778005460210,13108767659605012968,3137649032215524018,11239695612712487694,13384627061832547227,12747592319017619081,12442472764000190950,2128876277247929227,7340774881352330412,5310558335968080340,13503444989900655028,15878492567204421112,4743906473899581308,13965038696269932764,14682551416229052874,3602247374225655485,18287998643755342862,13677098778265072221,16626671652792817334,1039028790056369088,2192052482490526652,6610365765537196988,13605477803943025515,11238374121882263147,13577152671191369400,1039130969818041276,2737469093604284]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_141 : List (List Nat) := [[w90,w5,w0,w3,w14,w86,w70],[w518,w5,w0,w3,w14,w86,w70],[w5,w0,w3,w14,w86,w94,w70],[w5,w3,w14,w86,w94,w70],[w142,w5,w3,w14,w86,w70],[w729,w5,w0,w3,w14,w86,w70],[w5,w0,w3,w86,w103,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_141 : LevelN true stop_T 7 stop_d_7_141 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 485 [13531165670655122652,2056887998461992441,13900478565145348892,13561233435730612987,6633234678821347086,7740488039447387324,13898706294099802415,6772232989302782923,13167333168702581570,2192053161093243382,13165906779994614619,13309340524414190037,14319398110030905798,15865736551665620669,15870953433924922219,13972063590817947100,13167907138971952829,8970939499475880902,13228443730966244284,13673447187865001413,13241095095287140821,13240844321174175173,1576115470576187338,9634802492655785920,6582991681439250556,8974345151307964284,6583044929386912907,13383203756040825771,1142995728583085513,14685612967762000843,13571419320894606795,14453423055303282556,2729094503289827581,6770728693405699525,12753572988761005175,17856148506180115580,18287727737619357104,14588812252841107282,5978466707027489533,15784972093944002015,14396617428718440673,15401595903403667703,14246488527691564465,17357389415211972029,15860933909561433008,13550765905536016316,14685057302601347004,11046751361123597261,15914804081252482524,12814356960209735197,18388158503823200485,12816628219742381917,15860981200783005109,15873798340551142251,14610184928068219112,17856145481872752065,3340470793090671965,15906112088823323612,15878385913208446428,18141962610456374030,14464096297737292786,13961663305061486026,12199682675853871818,6772790134330797195,14877043178748632887,14612709308207839949,12433050291623021249,1016714407625220012,14464096086782560438,13900565621002848961,33108505550330]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_142 : List (List Nat) := [[w107,w5,w0,w3,w86,w70],[w5,w0,w386,w3,w14,w42,w70],[w376,w5,w0,w386,w3,w14,w70],[w5,w0,w512,w3,w14,w27,w70],[w531,w5,w0,w3,w14,w27,w70],[w123,w138,w5,w0,w3,w14,w70],[w5,w0,w740,w3,w14,w27,w70],[w5,w741,w0,w3,w14,w27,w70],[w123,w139,w5,w0,w3,w14,w70],[w123,w327,w5,w0,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_142 : LevelN true stop_T 7 stop_d_7_142 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 416 [6812638979353685643,15836401076210142124,15856764991244384447,13516673772653690044,16088931538380247528,3354017302499547765,16080205758803875295,12721514863753999237,11194818356020210438,18112346365485620059,13297362560217738364,6569363637317842636,13170434645701467011,11238273238971835833,8978821254687226779,13814433080737228255,14246497203525367231,13453528188382984887,9784275531954505912,12806431623142165176,13640823488193474995,6769168679875644171,1953167075999206216,14034004572762521015,14033705466815623356,6772485563128983986,13243902331824500824,14754330983916073393,16269439075193192675,14610905125646920384,4335889180375497290,14716704094021274828,1962192003066957372,13601069555025898251,12732159376512658608,3228196356323242417,14755116955955088428,14754836656568844722,1953292005103416252,16414709996186152375,12151243729629465280,6686936281169060296,4463328587172989636,14757385320244955734,4340453844379892426,4352232739673357516,14176430872226087142,14755113870980572739,5637493422873101500,428527729766]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_143 : List (List Nat) := [[w123,w5,w0,w3,w14,w225],[w742,w5,w0,w3,w14,w27,w70],[w5,w0,w743,w14,w27,w70],[w123,w5,w0,w3,w14,w744],[w5,w0,w745,w14,w27,w70],[w746,w5,w0,w3,w14,w27,w70],[w747,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w748,w70],[w541,w5,w0,w3,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_143 : LevelN true stop_T 7 stop_d_7_143 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 311 [5416854176234392040,7677419846854495436,14613138231716101286,12278688480915342956,12951428374632865340,2141209952602272948,12878520059491896753,7111718360213818978,6815827027190029326,8135319648588423648,215752540604465638,16581843840251234348,10657771809902027957,2026122982009158830,13970237391096396830,8673366383707303907,14676295274565717196,15814349915329246151,4380907445118839868,1953395915148274702,10055354048561495003,11728158938149009355,11666165156217792251,13135710227453909913,14631269427995456691,3218500958272845408,12992262299424569900,14462258914948660665,10215070745915468909,1052495109233752008,14534130907923200435,13093580137834001597,638409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_144 : List (List Nat) := [[w209,w5,w0,w14,w101,w70],[w5,w0,w14,w101,w83,w70],[w513,w5,w0,w14,w101,w70],[w66,w5,w0,w14,w101,w70],[w5,w0,w14,w101,w514,w70],[w541,w5,w0,w14,w101,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_144 : LevelN true stop_T 7 stop_d_7_144 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 393 [8515727344070758043,13165828649594041195,9707627662682482360,13381011126773300843,7776887459852380598,3600879549349568286,7753962068642755359,11212673559590982431,17081579260601229163,7753894999710473067,18032164880532586139,5618873458602860451,16112525872139770719,13384646402875586693,17769950254330327785,17431668066210353051,13302377355238349723,13368336926700384745,11198682727611838697,17994616764281822091,16840620070406142989,17446700804298356402,13183407346109361741,13897860626662945257,5664186986942898675,9646631640561529707,7740433676733900476,17921712661777112566,13166391743793064029,17430829989481680374,11199060958585267757,1099144282251517803,17644893282041220596,6727604846783477431,5192077222973191183,5192077200544718173,7724208494195993499,3358395795055004491,2097889537611754347,4157729505362522955,15212415419681925555,13310868883364230577,7257754992101645817,3798140536575352731,6565574923331017486,13214370395254916536,15856781939990839782,13012552317166111627,7592498005603761508,15548778343269515491,13165346329242397489,3942256866930309558,12914557585796052147,15328481533890878265,699665143779669169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_145 : List (List Nat) := [[w5,w0,w749,w14,w101,w70],[w5,w0,w14,w101,w750,w70],[w751,w5,w0,w14,w101,w70],[w752,w5,w0,w14,w101,w70],[w205,w425,w5,w0,w3,w14,w70],[w123,w5,w0,w674,w3,w14,w70],[w123,w5,w0,w3,w753,w14,w70],[w425,w123,w5,w0,w3,w14,w196],[w376,w425,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_145 : LevelN true stop_T 7 stop_d_7_145 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 426 [10046139385213905739,13166474037955106271,3798981731541236153,7544858379174002059,14176703503911926742,2056890548713206209,10055301457764909512,2025647363166968934,11177484257558498187,13122957610869765662,14173644097399234148,10044747416880964065,10044863929456386502,15614907256201243406,12746891786366531771,13022361423433550008,13310026309631784630,7544858349352301033,14175560011819039702,13122533969027969473,10023918256284807624,7536174804419798667,7049011280599796510,16479170792515865390,2169727436557327969,16581721794459624630,9812367351035619763,1045098698207342075,13025753406545591147,12746799609986908901,12890914840968005002,17855288956174054842,11801308348189817181,12887630310454078555,13382938572214163126,3295559096978676623,13090656499821481487,17500094110491463626,13623155966075103952,3313343087330926223,3208898418130497019,13092220285720525704,13041067488869401797,18157354811043609423,5025940998688668552,2056813503873522683,2187392492586634012,8932428]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_146 : List (List Nat) := [[w123,w5,w0,w471,w3,w14,w70],[w205,w123,w5,w0,w177,w14,w70],[w123,w5,w0,w3,w177,w14,w70],[w123,w5,w0,w177,w14,w70],[w205,w123,w5,w0,w449,w14,w70],[w205,w123,w5,w0,w3,w14,w130],[w376,w171,w5,w0,w3,w14,w70],[w123,w5,w523,w0,w3,w14,w70],[w123,w390,w5,w0,w3,w14,w70],[w123,w5,w0,w386,w3,w14,w70],[w376,w123,w5,w0,w3,w14,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_146 : LevelN true stop_T 7 stop_d_7_146 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 492 [6582973321161748059,6605649648969669547,12342056179052792923,12881075287901255338,13444898535937013701,16121408624927496415,16135829347990567746,16122806121675079061,16122553388618795709,10354577885086988722,16081753032064219291,14605974346387084035,13816990651334220479,3265376760120001247,18153214241256401645,15625484892167116255,13381003436044763070,17137550857537247679,15623784320583028976,9502397630865339102,14605981548182306515,5833503767996201663,14568488733905325995,16056129882696766660,18112649748833957070,12433291978038049707,18152143102758587308,12368291675535974158,13815554582635023948,18157345320204222389,9566140181511528237,12747715801240285896,4997664420135224757,14937869298265604021,12746792818093808635,12809840177890739647,14115885230730478053,18150069141246363780,15688770717451932765,5901363382354687445,14256820427241663403,6770550776800858818,13168446449268786274,14899554321048131263,16743615593250275262,6713789925238130128,6723942369866001323,6733547703225229102,16553059916086926173,16117164674078063024,6627991866354565013,12300606408899845035,6569674728528063338,18112909822240996732,14461313885248641980,13329405520164467137,5236710773002664847,12325889579658638056,6411455349853]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_147 : List (List Nat) := [[w123,w5,w754,w0,w3,w14,w70],[w123,w755,w5,w0,w3,w14,w70],[w123,w5,w0,w756,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_147 : LevelN true stop_T 7 stop_d_7_147 := levelStep_fast (nl := 1212) (nx := stop_x_6) (decHints stop_P 111 [13972044132546911260,14723326863766899916,14108239023544485324,14458983503926379202,14149409276282192097,4335889180288240330,14716704094021274828,16590247537862774332,7188284610962048176,7191339020036793286,7125754799123063750,1596]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)) ++ ((stop_d_7_13 ++ stop_d_7_14) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))))) ++ ((((stop_d_7_18 ++ stop_d_7_19) ++ (stop_d_7_20 ++ stop_d_7_21)) ++ ((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ (stop_d_7_25 ++ stop_d_7_26)))) ++ (((stop_d_7_27 ++ stop_d_7_28) ++ (stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31))) ++ ((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36)))))) ++ (((((stop_d_7_37 ++ stop_d_7_38) ++ (stop_d_7_39 ++ stop_d_7_40)) ++ ((stop_d_7_41 ++ stop_d_7_42) ++ (stop_d_7_43 ++ (stop_d_7_44 ++ stop_d_7_45)))) ++ (((stop_d_7_46 ++ stop_d_7_47) ++ (stop_d_7_48 ++ stop_d_7_49)) ++ ((stop_d_7_50 ++ stop_d_7_51) ++ (stop_d_7_52 ++ (stop_d_7_53 ++ stop_d_7_54))))) ++ ((((stop_d_7_55 ++ stop_d_7_56) ++ (stop_d_7_57 ++ stop_d_7_58)) ++ ((stop_d_7_59 ++ stop_d_7_60) ++ (stop_d_7_61 ++ (stop_d_7_62 ++ stop_d_7_63)))) ++ (((stop_d_7_64 ++ stop_d_7_65) ++ (stop_d_7_66 ++ (stop_d_7_67 ++ stop_d_7_68))) ++ ((stop_d_7_69 ++ stop_d_7_70) ++ (stop_d_7_71 ++ (stop_d_7_72 ++ stop_d_7_73))))))) ++ ((((((stop_d_7_74 ++ stop_d_7_75) ++ (stop_d_7_76 ++ stop_d_7_77)) ++ ((stop_d_7_78 ++ stop_d_7_79) ++ (stop_d_7_80 ++ (stop_d_7_81 ++ stop_d_7_82)))) ++ (((stop_d_7_83 ++ stop_d_7_84) ++ (stop_d_7_85 ++ stop_d_7_86)) ++ ((stop_d_7_87 ++ stop_d_7_88) ++ (stop_d_7_89 ++ (stop_d_7_90 ++ stop_d_7_91))))) ++ ((((stop_d_7_92 ++ stop_d_7_93) ++ (stop_d_7_94 ++ stop_d_7_95)) ++ ((stop_d_7_96 ++ stop_d_7_97) ++ (stop_d_7_98 ++ (stop_d_7_99 ++ stop_d_7_100)))) ++ (((stop_d_7_101 ++ stop_d_7_102) ++ (stop_d_7_103 ++ (stop_d_7_104 ++ stop_d_7_105))) ++ ((stop_d_7_106 ++ stop_d_7_107) ++ (stop_d_7_108 ++ (stop_d_7_109 ++ stop_d_7_110)))))) ++ (((((stop_d_7_111 ++ stop_d_7_112) ++ (stop_d_7_113 ++ stop_d_7_114)) ++ ((stop_d_7_115 ++ stop_d_7_116) ++ (stop_d_7_117 ++ (stop_d_7_118 ++ stop_d_7_119)))) ++ (((stop_d_7_120 ++ stop_d_7_121) ++ (stop_d_7_122 ++ stop_d_7_123)) ++ ((stop_d_7_124 ++ stop_d_7_125) ++ (stop_d_7_126 ++ (stop_d_7_127 ++ stop_d_7_128))))) ++ ((((stop_d_7_129 ++ stop_d_7_130) ++ (stop_d_7_131 ++ stop_d_7_132)) ++ ((stop_d_7_133 ++ stop_d_7_134) ++ (stop_d_7_135 ++ (stop_d_7_136 ++ stop_d_7_137)))) ++ (((stop_d_7_138 ++ stop_d_7_139) ++ (stop_d_7_140 ++ (stop_d_7_141 ++ stop_d_7_142))) ++ ((stop_d_7_143 ++ stop_d_7_144) ++ (stop_d_7_145 ++ (stop_d_7_146 ++ stop_d_7_147))))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)) (LevelN_append (LevelN_append stop_l_7_13 stop_l_7_14) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_18 stop_l_7_19) (LevelN_append stop_l_7_20 stop_l_7_21)) (LevelN_append (LevelN_append stop_l_7_22 stop_l_7_23) (LevelN_append stop_l_7_24 (LevelN_append stop_l_7_25 stop_l_7_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_27 stop_l_7_28) (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31))) (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_37 stop_l_7_38) (LevelN_append stop_l_7_39 stop_l_7_40)) (LevelN_append (LevelN_append stop_l_7_41 stop_l_7_42) (LevelN_append stop_l_7_43 (LevelN_append stop_l_7_44 stop_l_7_45)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_46 stop_l_7_47) (LevelN_append stop_l_7_48 stop_l_7_49)) (LevelN_append (LevelN_append stop_l_7_50 stop_l_7_51) (LevelN_append stop_l_7_52 (LevelN_append stop_l_7_53 stop_l_7_54))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_55 stop_l_7_56) (LevelN_append stop_l_7_57 stop_l_7_58)) (LevelN_append (LevelN_append stop_l_7_59 stop_l_7_60) (LevelN_append stop_l_7_61 (LevelN_append stop_l_7_62 stop_l_7_63)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_64 stop_l_7_65) (LevelN_append stop_l_7_66 (LevelN_append stop_l_7_67 stop_l_7_68))) (LevelN_append (LevelN_append stop_l_7_69 stop_l_7_70) (LevelN_append stop_l_7_71 (LevelN_append stop_l_7_72 stop_l_7_73))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_74 stop_l_7_75) (LevelN_append stop_l_7_76 stop_l_7_77)) (LevelN_append (LevelN_append stop_l_7_78 stop_l_7_79) (LevelN_append stop_l_7_80 (LevelN_append stop_l_7_81 stop_l_7_82)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_83 stop_l_7_84) (LevelN_append stop_l_7_85 stop_l_7_86)) (LevelN_append (LevelN_append stop_l_7_87 stop_l_7_88) (LevelN_append stop_l_7_89 (LevelN_append stop_l_7_90 stop_l_7_91))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_92 stop_l_7_93) (LevelN_append stop_l_7_94 stop_l_7_95)) (LevelN_append (LevelN_append stop_l_7_96 stop_l_7_97) (LevelN_append stop_l_7_98 (LevelN_append stop_l_7_99 stop_l_7_100)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_101 stop_l_7_102) (LevelN_append stop_l_7_103 (LevelN_append stop_l_7_104 stop_l_7_105))) (LevelN_append (LevelN_append stop_l_7_106 stop_l_7_107) (LevelN_append stop_l_7_108 (LevelN_append stop_l_7_109 stop_l_7_110)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_111 stop_l_7_112) (LevelN_append stop_l_7_113 stop_l_7_114)) (LevelN_append (LevelN_append stop_l_7_115 stop_l_7_116) (LevelN_append stop_l_7_117 (LevelN_append stop_l_7_118 stop_l_7_119)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_120 stop_l_7_121) (LevelN_append stop_l_7_122 stop_l_7_123)) (LevelN_append (LevelN_append stop_l_7_124 stop_l_7_125) (LevelN_append stop_l_7_126 (LevelN_append stop_l_7_127 stop_l_7_128))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_129 stop_l_7_130) (LevelN_append stop_l_7_131 stop_l_7_132)) (LevelN_append (LevelN_append stop_l_7_133 stop_l_7_134) (LevelN_append stop_l_7_135 (LevelN_append stop_l_7_136 stop_l_7_137)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_138 stop_l_7_139) (LevelN_append stop_l_7_140 (LevelN_append stop_l_7_141 stop_l_7_142))) (LevelN_append (LevelN_append stop_l_7_143 stop_l_7_144) (LevelN_append stop_l_7_145 (LevelN_append stop_l_7_146 stop_l_7_147))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1875 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w19,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w548,w14,w27,w70],[w5,w0,w548,w14,w27,w70],[w257,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 277 [12747730990210293307,17841321711370868636,16562848088228477204,16409162365295940288,4490627018736545424,5637189487998024507,1009786509857618811,13251010101704254723,14630383235235418595,6021479522813915289,4308553118490966814,3709694087041612782,6796779562693078784,12932000227471177595,5963018636205457165,4286952645177070892,7708328098731198750,826322638936859961,12906844848253270795,1977556219695511472,4268035012534614935,4308588530164812663,1035177995741804302,4298109372561802540,10513419321264486702,12876833344808635287,4479742926107490531,33908748773]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w5,w0,w3,w14,w27,w550,w70],[w28,w5,w2,w3,w14,w27,w70],[w28,w0,w3,w13,w14,w27,w70],[w4,w28,w0,w3,w14,w27,w70],[w28,w5,w0,w3,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 329 [11059592434333326907,16562895404070943123,13668675272912659377,4014871865867088355,14645564411891362035,3508500969735447859,4259932116968648887,4268098720719365390,17934384159878525881,16824144808117156773,12742355453688684113,6644984761297877239,13236612788631434575,5778364851825979575,10520547614681772830,11461112106251256011,4652377374775585694,16150999893847105609,3314905847571635746,276655099794624002,15836578080566164910,11290781326534874067,10563646674532471310,16801574085551385035,16336515050385262915,14900662732052413956,690932048504723913,14545381991598429215,13333350443062481406,4264399067042492052,337826816940373443,12941387627327331843,95770037]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w28,w5,w3,w34,w14,w27,w70],[w28,w5,w3,w14,w27,w39,w70],[w28,w5,w0,w3,w14,w27,w42,w70],[w28,w5,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 347 [13597180624592976699,4484225331538146236,166084869716239284,16514703660568771358,13236273607949214643,12732374604093382711,3595335056566221600,5905261138815974155,15784619556758851131,13983179329873591099,795865185652590075,8871617253279523707,4561921552987917179,12901460417389223726,1025446682175779632,3696030587705898981,4448909004464966603,12915158090868009203,18285524005496552243,5255701740194923269,3473876240441541376,6875646100594708318,3328216521896571839,13236281285532135515,411329179860807728,241770378290135822,3098811906283784974,4035285253935968259,6409431716498251016,3466930792892063456,2531646079551878323,1010407209271746595,2142670143703688370,493575003]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w61,w28,w5,w0,w3,w14,w70],[w19,w5,w0,w2,w3,w14,w27,w70],[w19,w5,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w13,w14,w27,w70],[w4,w5,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 366 [13178390007876828595,14631685276613935925,9475823390635930291,231298626913056179,652523997314812643,502073965004167433,13333309371997985465,13740732809151231319,6034458182363820259,13740523080262747451,4013093247756523255,6125031261943868395,10551677710272052795,3355232922221761838,3959473939632002895,17644750668829878000,17796730734815013752,16160871360700452075,6381404595149342036,1287936402578654421,2369052361276063888,4252436449343163312,10309053955046390763,6632883816134210522,16990897476858879472,6686661288463655152,13558950190317166379,4931756008374656860,12745305052876413276,5778219716173674422,16950187366888830405,13365435443548689337,10529022380390847386,16819743486516455714,13915554477829286656,9153197682008559516,12760582010694974640,2440787179894914754,2157341871050241089,52551458]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w15,w5,w0,w2,w3,w14,w27,w70],[w15,w0,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w23,w27,w70],[w16,w5,w0,w2,w3,w14,w27,w70],[w24,w5,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 465 [13347277965360345321,10636017410346356912,651064337253338197,10674058434560233657,16103600789864368459,7070070945976136993,2006619404283005680,11585125341151061787,13740201050324316362,12734376219534999751,8874265530762059955,8888231793746491662,13236281274465825001,827267579646835447,12716770595912223611,13238243950409413099,8870714549015196080,8880549035391369035,13524343194820217723,827460615436716811,885814374809930619,1012061665720290060,899325173693462818,12732012455585880332,17343559736514098096,13921503799897297435,4283400093059694453,1953219850999118603,14747824662678763387,12829360474477824779,5407479088398147056,8906374360786652171,13347327451189000507,10812871760509769655,12747944888169183499,1049550579233786768,17298608402653448971,2880044201099170589,14288597148971502363,414061788334443180,12948043253490692272,4268140843885262775,13221286134785749943,12941383507047986097,10930439758253078458,10573250300065828731,2158847859691846523,11491914771730287603,18137627035839215536,12805354109229143069,14600887850358916721,211981260273584]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w24,w0,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w65,w70],[w30,w5,w0,w2,w3,w14,w27,w70],[w275,w5,w0,w2,w3,w14,w27,w70],[w230,w5,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 415 [809375845460949771,1962192279810280251,16696386806730600059,8866315580648158448,12733840744381538171,12733840774403698871,8875385685672901415,12805213541717707643,4471031423443518647,13496016476742318971,13239372046547595963,14173029996958889904,12746193620307325120,1024913458612532678,12336097263131122523,9177468783256362043,4176725565436265924,6659770378029495744,18148340313160424950,13672281671162919772,15842312959096324030,64950100837745119,17983075281714720860,13372811617308224384,833324893058342579,16795363324951566265,3524615493451856176,771113857391323483,2160232782179117854,8439172492778659669,13296156465497365419,12746782890613055242,10428376346652816723,10512968220864592251,6337098581230816400,5499421859707290688,2158295497480950239,16094168111105654005,5764818984721810017,6140128081617825360,16513664934147865403,7052473584413029056,12731878139140359620,12818811230074219319,17430499447481091526,6875690807464842781,13779990374392683586,16092989390551632042,12736396539716618849,349878]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w5,w0,w2,w3,w34,w14,w27,w70],[w5,w80,w2,w3,w14,w27,w70],[w5,w80,w2,w3,w27,w70],[w5,w0,w2,w3,w14,w238,w27,w70],[w132,w5,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 400 [10440024675201322555,4275459189706976034,5917231847436073728,14656669129205658171,12722833939274448050,3652720682946247868,13237121320888806379,801847164751139367,12962823088289702367,17370910575642252003,17849209941880123677,8884459333755014138,13770304740828623007,4316170225410368823,17325874595298180926,8205337648026294045,16103507163113528820,16071969962338596721,17557034622002510193,16517126979678353181,2157433951137888179,8869872416005753608,11093249347845365235,9358334872704463333,1148689362949845174,4544115514462415103,16085515632959550111,17906839819479398273,9358400989432879133,17577829179386764796,3661176841640605725,1101444515830379493,16950207036326534975,13236282761924447803,4317609906087361424,12831079140446374686,12805905804738813742,1948786553013776816,5425543939877878043,827267579646778966,3522858012195388171,8867037446169918219,800366896580966667,827284691072038683,5816311726856670075,802254518506896158,4261445642841969931,4272573865038383886,12787956758627898293,13021720380575954807,24007976795891044]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w132,w5,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w39,w70],[w5,w0,w289,w2,w14,w27,w70],[w5,w0,w2,w3,w279,w14,w27,w70],[w5,w0,w3,w279,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 492 [8903810766301346171,1982975477248274617,827288195497134971,2453963766828305275,827390345883095519,9172613818264288011,18353240665927654997,16120949303175769189,12803942174831619217,13100948550464523504,13066859570323398138,8897717632744783102,11664124176324602699,8866315580655555876,10158631301184949077,8897742933330705211,18353212265485742905,3725336964591663953,17784361646742746037,831510031096773149,16950913151057726283,4520978181130952179,13080808187040602127,12732207273828861879,144183717293928631,196753079129997856,632122824181463995,16109642077802880140,14927479080883187825,17779845102075833123,8872134905337335648,7712045387322144432,1358431165989642171,11505337755507498482,12732203551281774271,13009859987819526654,12878935606040403454,12361443347619880747,14680528492156989919,2157630903025535173,9195201865783896984,2788255642526879242,12388184021725475563,14982187244803820779,10024440743980349129,16949219896234601227,2308860956926067627,12690616946960498923,6630917527939297323,4405048347275608204,12854947055777152191,17730561692384029486,850934202429439911,13380364958990113691,12817000115759205627,8042263089161286077,16108491430176881335,13400938741548822721,8133267498698781371,3236599520025845]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w73,w5,w0,w2,w3,w14,w27,w70],[w73,w5,w0,w2,w14,w27,w70],[w73,w5,w0,w3,w14,w27,w70],[w73,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 432 [13396866564375164601,12731878176448098307,146021014104140855,14005186985911038434,16963949327254535094,13267027747708660587,9195201865789959276,5484816683364191930,14321389321563612850,14318850557886318271,13899998239546328758,14251280139520755382,13172675652065080774,13170696556892872950,14318850553591346886,8064711931850049206,7070081635043624387,16094900925202506207,5899535927934514241,8008806093950600651,2158475326636484339,13443772565715479496,18354647574486105786,13970038629465186249,14708183948343508665,13817571335816987103,2160233386728960250,16946233927126739741,3527393692822047900,10127554453076683691,14607093197952111071,13170421626490976952,17783785614068097971,13118888930607927392,14824081662708658811,13171289343539355126,3214211604331493821,2450075982670978924,17312151360844751088,13527408907959463943,7745074009115133616,14006459394572626368,3009017536857972217,14009615157323076063,2742424793623432966,2159961675003711967,17994613961941704685,705294992215760688,12878935602394799004,14394315707744697131,5628919538576654279,17998089870014538207,10240615764593700381,13699381489557183991,1143384327357149431,14979499699351723507,18000446965247104505,17384421330584199114,2158085435970264880,2159979332965801157,11285010343828512615,14385024549280151423,1089293931157139705,14538448488006545887,11263254122846952953,122174471004060]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w5,w0,w25,w2,w3,w14,w27,w70],[w5,w0,w25,w2,w3,w27,w70],[w5,w0,w25,w3,w14,w27,w70],[w5,w0,w25,w3,w27,w70],[w5,w0,w2,w3,w14,w280,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 455 [4286155331821570939,16695442711916884921,4254789004307264960,6880259677561240443,16077423471293347765,13524564431353200017,8878770470417793255,13591787994519112789,17428662187622931963,17633694531688590583,14600886303431044893,13524564474487433136,8866598045559207867,17581691977135230476,13525127440876969595,12348010341831456203,13237699850986970972,8879826859499920883,13240371622121894367,14393143488876885947,16077287513281054640,8915855658666654491,12738344442992229291,18356005636116454907,5484812333256239901,17001645713860968927,2300212538928722399,16978792748078201039,13167318831497020127,207150149895506870,8866233265446502594,4283406186544827259,8586102982702472747,16882681215386246987,3101703728231029617,826264810645039883,14661363832844913531,9057275185462425547,8268863843878568671,12819262635961198380,16667872733591151586,8885216031546012144,8083389017459393247,3151100346406498943,17435213028921311007,13237125395577197023,16103512703014498743,8578418839551195297,17435545417296869163,11542155210749880231,10063904352998727467,18231380166010863391,2453911951094046765,796024956750859019,17429133357136677867,12802640769871581723,800263094979653822,14108869759334812539,12733381536367295683,795812424444742432,6182328805411910111,13388555]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w259,w5,w0,w2,w3,w14,w27,w70],[w259,w5,w0,w2,w3,w27,w70],[w259,w5,w0,w3,w27,w70],[w281,w5,w0,w2,w3,w14,w27,w70],[w281,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 409 [809376419416355001,8866245416192593675,49733191000436919,6128045270587454991,10313821538331855820,818541377940746429,12733031504050209247,1235339925756780016,859327556618450418,3310355396516954063,14716704530900497937,17343937257386406066,13885917841262260525,17708361287785562300,856279854017626413,2157418513262644027,207162279210990487,824490724381765110,813756574613974514,18352373467636829132,5414007745507363704,13973771694369385308,12829383936246677173,3224784869048497328,7744816963924173279,12767035736654135775,11614214686850935652,14716862743692494411,2789615739066116924,1359888536173701963,12545868774566575309,1584688584181291835,8439179736124612875,2169256435958291958,2071853468859714315,3310645166140683902,13704980862503619330,1309979833114144944,207019877719899003,4014873455675276086,13740684432960370703,13236291268854816992,13509527464920463294,13817571129956182827,1237910174396020658,8866648736171551563,8578080808894184315,16659428492080625531,15813847890788138161,12819305221656338295,12734617096106704317,6650442749226039223,8264301788193770411,11580919269796838174,6805478064667916811,1002]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w5,w0,w2,w3,w14,w27,w125,w70],[w5,w0,w3,w14,w27,w125,w70],[w126,w5,w0,w2,w3,w14,w27,w70],[w126,w5,w0,w3,w14,w27,w70],[w5,w0,w133,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 476 [13888921390704145244,3481260433063218741,17361011491796120031,13744633814740364103,18082480183223066102,13335966963760623389,7074591784265793214,13172665752199475427,16963668596535001318,829275853416768223,14896422276918086523,13741976968739998392,15777735353587401982,11465671793912335179,17527644622573385141,6698175584688791515,6573604948649357795,7731356413958997427,13165142576929186527,13218060284178857142,18384502791406533823,13020868987778237229,12840570761055259700,12912628389948404148,1151596985200094705,17704595169520791032,12881902638778307373,10643054248750723781,7740295447884458811,6538873405141202864,13899141150515867125,13098093077508716230,14950248680127116725,12817013280940469041,12370012816185932464,5452535332953911775,2513004104817185503,6583017105976671926,18065827866077035691,4287705845169917824,18122760593212126131,13489089221716859705,13022153697627282943,17735984553627071665,14245665983424363392,12925117843801058802,16096179471974333114,16090037253370466337,17874575500194296385,12338000266096485917,12913142636020447923,17526217404895075828,13777319595976536960,3314564681300759732,16094557944333728532,1095697709153333826,9291853311672331768,6164395810000057179,14321698856844375355,6031792542764286150,7710938703654181061,12370042033521799275,14468036795424333491,206897905669053943,6560813568244632768,17720290512347520908,6248018165554242605,31186705077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w5,w0,w133,w3,w14,w27,w70],[w332,w5,w0,w2,w3,w14,w27,w70],[w332,w5,w0,w3,w14,w27,w70],[w5,w0,w2,w232,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 345 [6137372430048609509,1305471123143294011,868294004923202684,17718668738166906715,18150962313216501277,9524542345098814828,14731499475177693052,17928185489418603547,6612179230797042733,14754004333287568859,4818768235798249676,3310961375537641420,3312368715505077476,16095496615949628916,5971610288024540001,17347504807242284721,3698263967341946157,12818910361330903979,12818910361096865222,7776567752004124350,1165852649312211423,13092188498202258380,2186008196269062846,4984908529244245004,5971585286818021045,3312040871502097910,10749525817446615941,8814352663816444699,14208288092128498399,4818673161353748459,7808233898653732438,6654926123485105164,14259941165639228331,13165623427803693248,922125348147410630,794798162244527564,13869814764783172398,8866474963759024911,13236281274465824891,827267579646831607,1043440361767897979,17851515615940692939,826264828270863661,8624870139770112795,3665926463908398667,868140038969124031,8866315580648177275,3391216184740619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w5,w0,w2,w3,w14,w17,w27,w70],[w18,w5,w0,w2,w3,w14,w27,w70],[w18,w5,w0,w2,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 422 [13477868650068183819,845428490860301067,2157418491656539323,4254559192402823944,12883614563137686283,1957794513574551334,12732433416807193355,7111390183482765745,1011916578515995467,13020100812863114107,6177543730807681200,10932402504155810571,1303646354080773042,4014871865756579767,792835510983407538,1043443298102993422,827267084210718640,14638871086807060091,15933157601252109259,1953191935266831538,16695059601154730855,12837148664745623728,13891267459186560036,8624595285985978288,7124439212335019899,8033026983448181520,6624989330004959412,16196268756724054907,1012037829640304563,827267579654114171,1359817823273553531,3312035011224514995,14288518838280708034,12733840813382713568,13890421453707784375,7719419363350070448,10858296399728984683,16099063091230334827,9358214150116192866,13169207191036042738,13383779685707792051,16081065418057185718,15842373946925848834,12773017764108172139,16948784785306533302,16977759154375979003,7748641268357586795,6571714163892055036,827267580194634587,6209895128500801280,27477]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w5,w0,w2,w3,w14,w42,w70],[w61,w5,w0,w2,w3,w14,w70],[w553,w5,w0,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w266,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 425 [12684019052794872320,12734977991722274598,8937031379396003510,17424997270391218283,16078363199197362205,487070623167357857,11199163213659491179,16081065348766355935,7722471669543021058,4818585981641530126,2742418079939790524,7718332718091496224,16099009339610346171,7711125095131297378,3345008176293327587,16094516752146969779,1009372440468404066,6582868181076654850,11471516124936844720,11664124243592420857,7767525642848131892,14627939940200835995,5410154673387301819,13637708273019457899,12691226242137480069,14319559758002744069,4275388827548633029,13381579099405773723,795865365349710334,5778372011519863675,13509715548317831182,14657946019282440379,13596897100509715403,3312037577987558310,3193841872369268772,12890716890137150764,858764901990322352,13099013662108072206,814319254002609648,12948046500151148299,2383149869074265008,207019008763753131,15842339065890386357,13456108361448401739,1948681066742427120,14451150029346040603,819919772146774204,16191298099848720907,13068545363872824514,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w286,w5,w0,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w215,w14,w27,w70],[w253,w5,w0,w2,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w77,w70],[w123,w5,w0,w2,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 458 [13203282501777732793,8891432189630396023,13067107116805815115,13236678404372215732,8879611585090794679,12374503898054296031,5412050747681529787,9281273095450467099,795787740006822088,16539739358764709043,13603045487397343776,16517888110450594023,13496476625144625074,4340568954416329183,1979186314351492300,3311327561649953740,8866382280167020612,808322205279304462,796024478027002341,6801243924987955467,11583453614050620341,2355587166003464987,13020105881152064268,802219441070082864,2382979377732314379,12037017833606336991,6362261942238382875,16504367863205014572,16120907303513069814,14174148269273760289,11021967665568624832,8966200731023964645,16103989328572821983,5243581807019816657,7258679858933456652,11587501117064535883,1035180364239785395,14174148269232538924,7124554932661727424,17632470323813218255,10772877374972185472,13065986751638277723,6594880377783498163,7735785974142263275,12746652971084855216,12347476051133992538,16549354630566730667,6853915454108617393,11657193170183105204,13056743854518819675,12383732785686115770,887986228663954933,922125611565800204,61606941644]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w123,w5,w0,w2,w3,w14,w70],[w5,w0,w2,w3,w14,w27,w70],[w5,w0,w3,w1,w14,w27,w70],[w554,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 387 [12818752363655027627,1670266706532445690,14246779765128869979,16081888142189972672,2160231920471789585,922336375825267762,10158402227471246604,9199521753250382309,2158316996433672139,3313013449755503471,17567999948832427232,16093405320487633453,888665070394691666,16408272657311386636,13238648383170558865,4268941399589354384,17320346534673627451,11310427693684345696,6930467791381722639,17428661293730049527,9295075259444212157,3193827179217031083,12933066042292009813,13236276247726851766,16857141770382310992,13387798372737354128,651257268470336259,2162417073698470921,2467163409739739339,10863364164897481277,3310392253716029454,464679375203393351,3310386549256887047,198206822475161719,13487070026053219039,16139912039143177154,11058880900089420402,11201260936452709147,1053192405990111707,10533529695168940332,1051805921626198094,12838005697401176544,3310955976776149806,3148784758436520167,14609522022278738619,137231038]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w298,w5,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w265,w27,w70],[w19,w5,w0,w3,w265,w27,w70],[w5,w0,w3,w265,w27,w70],[w19,w5,w0,w122,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 367 [1041096548390762871,9430394370020927435,12046129276158414449,12876548579952326633,17847967062688969392,16690544777514126090,16807053271463355059,13338284539492962480,4365840412963358704,17344462814983396553,12734274927020689453,12948046509545394375,792827804562535600,6353999288179818672,850066846606137600,13068532101013507020,10417279414421996720,16072943891975344398,17359472272021034626,3355232921419610157,49796659333595871,12948043214500135088,9430268824251576496,12731690168516392121,5407498782302723840,9430338658777156619,14337710988515917003,15577380731282657465,1954032835770960233,13886298917980478267,6781152287793135795,661450554022047222,10417301722085437673,16077459789228505387,796733379894284690,10418998269141301563,12950016860886891326,556109422882880263,14220031690603597947,15541930799568840624,63269956861876148]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w19,w5,w0,w122,w3,w27,w70],[w5,w0,w122,w3,w14,w27,w70],[w5,w0,w122,w3,w27,w70],[w19,w5,w0,w3,w14,w27,w46,w70],[w5,w0,w3,w14,w27,w46,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 451 [2001842966712742633,10583193672540029161,16072953507655650963,3357348763092817042,13237125700224040592,13236087757467005879,13742332801512451582,15542057587016446151,9079476410857609140,3313154817912922092,4285087879467088265,8266686495859634615,10583344197330460430,13221286164715621274,8264862547726874481,3312310352988306190,13231780263693585337,17859902268160551804,14351862045524609325,3102543324333898354,1044152175337531966,8040308582661389103,3312372434593195760,11498498619892922777,8879814935129529135,8870452975117998971,16085219560985371359,12086306089343628450,8548640726494965962,16103233938150554415,11725582186499455138,3313148092398893242,651239700377558970,1814380649736260505,6601630073786438367,3312689106594180601,3461398478636947946,4317805227022405299,1059400085048126699,827267580501734111,11149130738063633561,11032462260912033939,3727252038708599291,264360746968005083,3725285253186800435,14822332634494095859,5417250201330209278,3314565054962913355,8277611489513123947,17319445256825785095,13021960636818754349,13022636468823883697,17704594967651849397,12881908686098574125,872650093253]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w47,w5,w0,w3,w14,w27,w70],[w757,w5,w0,w3,w14,w27,w70],[w19,w5,w0,w347,w3,w14,w27,w70],[w5,w0,w347,w3,w14,w27,w70],[w19,w8,w5,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 344 [14631791242174853865,16103062166849689977,3211841592603811250,3472328295048752633,410772245031630003,3665983836379078446,5430016291407874891,16509120867332739571,10924801311032186257,3183472748585398713,10798240559343312313,5902262180772746469,13971641591977215742,3174573392758099136,14526223020828723465,10788894273333439984,6030571944050615701,13059064912302609723,13874465537918914643,13453231799253278216,16522631641743513914,3194095827172479927,908813196423923657,6798559367096301836,14749294269994951980,17854453512582068424,14731499492054435629,17928185489418603547,6614431028463242285,54255178135999963,3311747423272616671,16094951153955104204,4302612995915013570,5902505170284636430,7942946438239697694,6406662479991980767,250929491616693022,16504420547441263374,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w19,w15,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w23,w27,w70],[w19,w24,w5,w0,w3,w14,w27,w70],[w19,w24,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w27,w65,w70],[w19,w230,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 462 [11041579135638649753,10273195751673731451,11025631278150170892,794798169368291707,827267100489513851,8866315580648160011,8898552008344079118,5407551066827619083,1202717338463046668,11037750463389331856,11297747409940492473,8866339380907281166,809252906309716236,12685244873000749899,13020103992455998960,795902127753223360,10439829308621435113,12738899289886816631,554078249571531664,11028283575227437977,12747730154702720891,10432953097165672080,1043459821818851340,13208911532346051584,9430268860987846807,3312814769581437364,12736400799791626730,209333479273903024,12733846012706664681,12733840774520683447,12733840774403241904,556107351932252343,13524515339944115131,12733840774403698871,6633398458771357892,16112146833817012489,11365392056843106962,662285727340988723,674195451453189625,357419016841511728,16153617951209774139,14609335864630753203,11045364342447584606,9269216902683746108,12818700483356177119,15194867871990920531,13453231799253278212,16541942473259571514,3383597481387265,85]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w19,w5,w0,w3,w34,w14,w27,w70],[w19,w5,w3,w34,w14,w27,w70],[w60,w19,w5,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w238,w27,w70],[w19,w132,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 421 [2823176478776113979,6985659976715586304,12686094980637985033,1025505996302924722,2346534363103028144,12698747850836129714,12951987155688431843,556110663424627646,801841750480725328,12962823088289338079,16198054447183233251,3310905351935409330,1053681802701627418,12690671925143142990,16523153784649416931,3085774034461127169,16991287489717993138,2691941719246550354,17090591817811025852,13822355401266445115,16406862890960356323,804873070728491015,14252828218863792,3318764857985418579,3459744707147168635,4014871865867088869,216223556980367104,12950071090998883301,1016418721433108147,13338284457452877691,6218146619233644977,795767396964711198,2690813605507207353,13059114056098192955,12731878116200329395,12732536219333275831,10498366508436967607,4317609794358418203,8867054452295734911,1012062955697911415,8866315784936819579,2184447788820871947,6128003959618267963,12949172412942103474,5861322459987]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w19,w5,w0,w3,w14,w27,w39,w70],[w19,w5,w3,w14,w27,w39,w70],[w48,w19,w5,w3,w14,w27,w70],[w19,w5,w0,w232,w14,w27,w70],[w19,w5,w0,w3,w14,w17,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 454 [8876232860939008827,11736235403387800395,13669326137342213555,4123468718956862365,4317560315815779291,16401750549465866811,12746241049596507472,12914973409497113524,1059250568770698067,6031361347800838627,16964192749430389566,10583260697602601135,5345204940989607410,5905322996158877107,5905321943099093979,13613410278739532763,3590177367457033452,17576147462679424236,7808447860810399277,16095352647295754975,2249204841147217634,16347854148795886389,12746114156818945736,4272602809355154612,4243199382302880526,12951194601833323349,13682744007569845747,3373128424621209315,17847969295008234363,17067294186501007661,17058550743970984940,6047468123583461298,12933066042292009758,12906847174577237498,12716773414800504752,826336533223880631,538100654295593392,292177683103801094,13236273347354627076,4469743124695345072,13236281304413167628,12731878116083347639,8866316059809820151,827267579659582219,868151343293598587,827730000079751947,1948810388739984923,339506148186110235,1009000586689659910,12722872406644928523,12732715050578529200,827270396971888819,13477878726772064379,14173027432746234035,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w18,w19,w5,w0,w3,w14,w27,w70],[w18,w19,w5,w0,w14,w27,w70],[w19,w5,w0,w3,w14,w27,w42,w70],[w19,w5,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 425 [8904057881646602135,4286154966281452320,6319530094456670987,57362654150986533,13596621459517829855,6975345161633116284,144127810996323392,12731689869012087326,3310963422271823623,3310146482218105694,13838440908979363838,8896773930924255152,13236277112538363825,5113750381123842231,8624869038611725179,3310245978987224928,13890231600505310203,827267355983786160,16071015762022309499,868069656035525330,13236280390370143755,13236281304413614263,12736396009478862768,16069067130933395652,63334879402656882,18424467809345134379,12722842385380305709,17500894732286897663,2162572498445502465,12324391790039511292,16347788483893588703,12333075554858967857,3312044255053013727,18315560152690539453,3148116415508316208,13528814069564814011,7723122185032349642,14636141829927341232,17487478457154842827,17500722111770036781,4470881318263590403,17501193958449962498,16069360105564426029,13164621847151641314,17501107065688189734,1009316511921213229,16121808812723909307,31294260083340786]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w61,w19,w5,w0,w3,w14,w70],[w553,w19,w5,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w27,w266,w70],[w286,w19,w5,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w215,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 444 [18159359063977037235,2235227095338004483,12924013661050417925,14629573957422886389,4522292047295200,16071104126655848235,844671427700538562,5418674982866519472,13525963738224741171,16071574677088418740,11024948260686612594,8866192915747788091,17500895155909161835,8277335513351737398,10061057032326000646,383583071800864248,5777644136182177877,805670306550479918,16262699542926544139,13021241044545533136,1953315055755398045,13603277469168634701,10439542750829393104,14551938585626458379,809252975029199040,12731688261371431739,3317799129985256224,816784085242051532,12747834000212191127,5439006376514525108,13021410314002051195,5436332637444288688,15801807123533991451,2453190396588361740,8915733135057714043,12732603838280452915,6381412708301622064,10647579101136403377,8867055279569090876,6161138555879815287,6756207946148810284,13388211910821107855,8886646305922644887,3310397769087972063,13527421827377771934,5814680430254539605,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w253,w19,w5,w0,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w77,w70],[w123,w19,w5,w0,w3,w14,w27,w70],[w123,w19,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 365 [1948681641009461531,10426027479275727115,796047177439073209,5815003960806014987,1016418721433210126,5963546030350313228,16511692328657048789,7949052019091395760,17048145456618297743,3311476187931308767,3310363755705923256,5908385932694649465,3193827179216838636,14683932437945840357,13890425821959014350,6796866417302957104,895746969914168031,3313456407374416652,3827915506278801359,2254986149848044831,6595967735257294133,6600193252328650168,12698837288765598478,6004840965535894197,14315716899106040590,15842356969399298913,3311758412028533675,13065719624008162076,13453853803871192410,16347885427026646458,6605561686001454682,1032766134317534220,17500895267907624875,6583043689200453055,16116975957591110117,2256528593092196082,17853583183189061205,884887520132441901,13876398854031408330,14568575836701639628,80487434467590373,14397462521949176037,6796143823543124167,14757183327590863583,98896908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w5,w0,w3,w583,w14,w27,w70],[w5,w758,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w339,w70],[w8,w5,w0,w3,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 335 [4571700690689595,13236691390847699714,16407146913607430320,4262063021937114294,2556772500830387086,800245967535547138,2459033509813517083,807642714984046003,1977281565019147131,16648531556402346871,1949560827569457968,16648537573919759163,1040533667042278576,18319329558114919899,16518687961700689664,17429977177271613297,278994744535411757,278998305479555876,5998147645155778101,4313162269088168734,795865527879457550,14636195229258185595,3683473065404022259,13200526283642483467,5964706605782946224,278944775388943660,17306414948229623809,1237306595444013920,4414701647762944555,278951737380380681,6630917527776140807,1009846707995813312,483767664043506978,415310878015712014,263022466307]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w8,w0,w3,w13,w14,w27,w70],[w4,w8,w5,w0,w3,w14,w27,w70],[w4,w8,w0,w3,w14,w27,w70],[w8,w5,w0,w3,w14,w27,w65,w70],[w30,w8,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 389 [3220297072107106784,3102455344623460366,2306406929867621346,17441001258803535886,4463665511114240061,2315414129235713920,14109878812319686717,15479949259779693573,10537184394829091798,11546659328752159035,14684832011399813433,16078608313699909664,10524518447426839555,13342240491576356910,11244960966053030806,1092626212880130082,278944077617434406,10941970549893048615,3220089787248123036,4891519484989459202,784360869598462530,14331019172398629378,7363445535750763497,13669327584745478987,3726746263396135869,4123427574543921979,12746193244674288476,4265950339294705077,246373393341740483,4148017226432557148,13373455832496560987,10932782285947386163,7134549595821659539,4133046881624110262,16382849912067035289,6267167507633]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w132,w8,w5,w3,w14,w27,w70],[w8,w5,w0,w3,w14,w27,w42,w70],[w8,w5,w0,w3,w14,w42,w70],[w61,w8,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 348 [833413016425532219,12948382320865196830,12804547045205174259,16309191990793449907,810176565822480563,801170912755102526,3223645924093322526,15842311850310807779,13672281007578144563,12914951807070059315,3700701314454350643,482767519249230640,5421830055955881107,231008162788127203,827312907256967907,6150610002299259771,3223648452087587419,3551980270764499762,3941251773103256753,144152584845277218,5404884740540933808,7711765445648756768,3797047077388825451,5413365385919669427,5408295778270458400,13092481663316468914,11402464324253824693,4373526762716098098,3112322911324278322,13561607061995747,411428777221947906,337803183858604891,130109415499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w4,w5,w0,w13,w14,w27,w70],[w15,w0,w3,w13,w14,w27,w70],[w24,w5,w0,w3,w13,w14,w27,w70],[w24,w0,w3,w13,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 426 [14631805978846760651,11092434022164933646,1242423143458411487,1268061037005763305,2164294368656178681,17371531511999623324,8159958226555588925,16088143464327812063,3317767399004965395,4463561177496814052,16088231425257587153,3139768397906968339,3106952341901586706,1347865103356734353,3103227237022702513,1995863381235147233,4463314699189346705,12745621725318995746,12817679319080966929,3151159717339541010,13596670894307196082,1949515141071227676,3151441793285475275,16075895815544015684,6629827701686276627,13477896789886174656,1636689997443805195,1274994900943473422,3326768742759007686,2067656965243390738,3103738582055719195,63537552174527550,12834716542608522171,1431882702116797227,16240611329329557010,13840037819431196854,16252236549871131653,6637752836593805493,14053113597983574281,6640597093159137333,12684026269361871810,658615556969122572,16211793017391439979,13123483875617324464,3124521834086714124,5461216941988975281,1476]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w230,w5,w0,w3,w13,w14,w27,w70],[w5,w0,w13,w34,w14,w27,w70],[w5,w0,w3,w13,w279,w14,w27,w70],[w759,w5,w0,w3,w13,w14,w27,w70],[w371,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 431 [6686479626172047588,13597717248830750196,12883869175531717324,13572954540545847570,5299331467783290953,10681760984425851678,4340522143305123508,3182992430127406218,12835266348151996644,2957103691622580460,7712045732262427394,12869945247172075072,2243882492999020547,2392501156466074577,12948886884073087823,557233694209419529,3737752059752591515,4463370918721437170,8304067832505561683,4941361328356015602,1995581837664313243,3737781752369991444,2315941069509049852,3315245302660512514,16086280891620646717,11170072627862437955,2322485883167160752,13380364958837705648,14029022562575315641,4846963481401751995,17304311769442679220,6985119322561708128,3153192906331459883,2331779252130692420,2467165614431208368,11172878418681306112,6125750584622123899,917801953964932507,16198047146266263755,1946031883591397520,4890642771863271168,17306210495507402248,4470870327926232125,16943171965385367692,16946688348023047135,13510249417804746418,4890834616215874482,250954850552509]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w5,w80,w0,w3,w13,w14,w27,w70],[w5,w80,w0,w3,w13,w27,w70],[w169,w5,w0,w3,w13,w27,w70],[w132,w5,w0,w3,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 417 [2157802751822836409,12745522562542395921,1781370126626532114,13596683126374055089,377732489683317692,17487806107781638971,1336236669076706621,18317229453834396639,4463826860713851851,2238624631895040549,16232448547220303377,12804045018756200624,7295256711989236401,1346905122968787126,12957932217920172331,2581193332291150514,1446745173467984189,70403319703539502,12957614658849508157,4263568805431295250,10028176251189673277,15077243545559599915,936524281414499107,16086052836734129074,7865734464754493267,1292886302471036733,2240914509071773983,15614414477466730737,18110064427388829939,12957932554061864865,15265154011143441240,1949515157268684307,16077307690615973857,18003178953735279891,16230147586318441728,2583328623758752544,4463373799787844157,2185336351165047121,7196740376040652142,4439810425571113424,4444116178186192300,1013471212348815677,8986427139648768971,12685358905910409003,4912057967202603696,1431881958942695202,1167521999162650134,12842970844982354865,10025617767956294435,16084111223982996977,13119462565607248995,15991598443194]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w5,w0,w3,w13,w14,w27,w39,w70],[w48,w5,w0,w3,w13,w14,w27,w70],[w5,w167,w0,w3,w13,w14,w27,w70],[w85,w5,w0,w3,w13,w14,w27,w70],[w18,w5,w0,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 466 [4463651014427669180,6629315813032649329,17854456280467437001,13741533337203184445,6043617000578338483,13556507638798564850,16074188264410508226,2239122873561315091,11226174205868785142,12767647164440011743,12733850310008830396,11183297416897869744,4463975087942889467,16069110357106329766,7057739853972839523,7196546485234525151,8349430490021911711,17992508348535976480,1237082675957405501,16086049608238756395,9312864461080371827,12842898010439865058,3324732033193720867,2237770130662768060,12733844181143207414,15601557349766903728,2317461814643560675,16438717296884532238,14684906151463890097,2573371641306525755,8349430378086269499,1018853908300348455,2634955375721587261,13411237502376164852,10048621102985945264,14111403642984776388,4887755568581744341,13086141166481191903,1015230440945613246,14944033444789562221,12746490132828398635,16950400262312577979,16077360886359886701,4466572333237094931,12370132581547631831,16662743121224543304,10439734529024430404,1219544973331796401,16215278564171570974,17366177903729357313,16431014264164127293,17296966964505937585,8009198797322306621,1232604280875074600,109176674411682587,16444962142118118367,16106831465265625521,541522019023603075]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w5,w0,w13,w14,w27,w42,w70],[w5,w0,w13,w14,w42,w70],[w553,w5,w0,w13,w14,w27,w70],[w5,w0,w3,w601,w14,w27,w70],[w354,w5,w0,w3,w13,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 453 [14663788516449405168,2584902432467054606,17944230632447455237,685637221371054141,4463130700459454948,16128865746201861941,8520236684703155043,13530537023722354207,18051517732585946617,9502327430581618493,11230570955811696923,15780854830561165467,13278934813253868507,15581880899067837385,8349562789531991057,13550991616092921631,13549429081214174751,17305431185828189151,1066104332609416024,442442839355440624,329852848545436639,17302156433936527844,16518624099348464957,16112642899441902559,969363830502979219,12720766765111940063,17994211754558294461,1448632816571095357,16112547722967094239,10685410101147815315,593899196818670276,5590056930723095569,14644979239809453771,12712263962521546766,10017584037525078086,15664609384346751293,12729619072021745907,4810623143020632841,16695939018480202123,1275023446368067089,8867902821873410507,8176069033875697889,14635767634170720737,17357284049988399329,1664764059811035197,16706963179470552503,11736787317890511552,17378021776691355966,13389959440821731901,16213259962103806914,8870878002371302064,1951148259283073979,1662594282291960590,65507393555509278]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w354,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w13,w14,w27,w594,w70],[w5,w0,w3,w14,w27,w594,w70],[w377,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w595,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 380 [8159131057249808609,1044716226669385489,2196533052618893275,13843527669338993121,1665794961450884101,9502434761996401438,4514262308373478908,1007030469361796544,16071580910976261224,16193864208712858195,4465794984244349360,11186389178554888338,3103747261378443696,11188274126470758401,25902032403301824,4464616302423310587,16071580912357589018,7196554621903304019,12950869011175488176,17484064104921134847,12979104458233063229,12726041155991477001,12725769174425661673,2016333646826288329,1102337638707546107,13533235652686906573,14967330592945487359,986422725095640002,11808160806112899275,15783161821050637832,441071769995030640,18305342338643274766,5497986115028901640,18068371038750729183,16081803126514628413,16090512625426629251,13123414877290154659,4887215636159118287,12989160652734213198,2179828264494378508,10016070496746931120,7196678035782544445,4810095280438100954,121721014978862926,1012645669630930971,9100306701612221659]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w596,w5,w0,w3,w13,w14,w27,w70],[w596,w5,w0,w3,w14,w27,w70],[w286,w5,w0,w3,w13,w14,w27,w70],[w5,w0,w3,w13,w215,w14,w27,w70],[w5,w0,w3,w13,w14,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 406 [17625727465414402276,11181049377001357885,4925816541112411103,12702879816931614272,11189672679478987193,12725774726958539931,810071486959453193,17598727837847761887,13959689394852211517,17560625506346906042,15839432172665260861,4486664675949085700,6630917731938650288,12959893820215452676,7948025675103728600,12433220911405237215,2502790526300624868,14697284014966619313,13116297096841294519,16073666526601481746,13308438925997382675,1237288181700434872,15581880899012924383,1953174341386023137,13310539047240711601,16073666527792668178,3142037797537193235,13500583438566101680,15077472190116051755,593897571313562059,1016287256077267169,4340348280333890228,5349704687265347371,3104179447453623263,15835853940956343212,4463599657380788467,13311174612087923937,5460086492191509448,4464681375184969566,13637990096561884996,7060457515628807128,4463881678425937439,9502364651650761959,13250816325311204933,14824665298560789672,1030686349348069883,10043584383937594412,77099734582815]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w123,w5,w0,w3,w13,w14,w27,w70],[w123,w5,w0,w3,w13,w14,w70],[w4,w5,w0,w353,w3,w14,w27,w70],[w5,w0,w353,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 421 [17440573685193098713,1102463490874138576,11204973176022097741,1348837409516273592,16088051102347707057,4464790764778311443,5490977855489580962,15952839557333605045,7511429070487577075,7396005741417865028,18424406257434321402,2286207929459628605,13459205588211580342,18311370304247286472,15059508749435473872,17502181651398856509,16132444554102344509,12961266535251376563,2254256993612653051,4412931676691053894,14463506895660249572,5563035560772680394,6042563324841114894,12442387541556854303,17502116516976692029,12410984513698822205,4486363872311806780,4463229625891197593,14544368037063633376,14671797530614030232,10938039533561879737,16112994625901035534,55133485781614259,14629925918625287115,4463414942463345631,4464689972115083596,10105501727955348588,12411340700918758896,13340394281519268831,4263986614223200508,10547694888762147474,11348959708506198715,65808236112612492,11250098494995755676,17481886251593090015,16946679171012295741,16275846742186703296,15267127742521368822,3260027903631679344,4467216490042170139,17928195375489854269,16135039070545599805,564039707521910483,10127476327771934635,13487070026053175488,18066412800374200306,40253]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w4,w5,w609,w0,w3,w14,w27,w70],[w760,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w12,w14,w27,w70],[w5,w0,w3,w12,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w352,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 369 [2202888294844276969,10636046427265502096,10532173077575081045,12686246261268845086,3103309771730717884,43985063993228786,11241020002937248770,16680052874949544384,4465278835836261296,8270627681439115213,2167895317286035098,1290877757329707387,13383450232387148478,1664391301149094295,12212370181355075870,12811365111940946105,13524759042368015900,12811365112244546482,15266954363455613724,5560623012418990366,1259767341848937515,14632672150245278687,18013622224712831409,13193209216177371917,8871553705459546995,14631663789315058206,1665797903594952465,16706963120683187639,16807053247984202432,89492115387554480,14550073343712662729,4465633757049494974,14670808104841570736,4464162202738072761,17016222130270101326,17081221872641523184,9096706964035670704,38182798572]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w5,w0,w3,w14,w27,w352,w70],[w397,w5,w0,w3,w14,w27,w70],[w615,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w188,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 338 [89492111897893561,11069353075064184585,14672093978336991739,2236850714525162476,14861299045267131060,12388907746425955295,16139559578386562028,16140406278957544403,343433602599137523,17006753255787847629,17067241947289814047,4752457655331521567,12808157403601959756,14903751419551763583,18428395102615113364,14037637523063979837,10642543989724525262,10921397575300346847,13972771859139246363,4465305697234227906,717162085631388047,16090319952950260703,4467236302844771571,17239201995415202783,5547303670108837344,6052491341845230559,13334665936372493563,10706247147915108243,5618763454152776599,5315067011295930656,16437743584131565838,10060105524999571911,16099892346363371500,16477698709834843140,1431944143519866778,16420010689647789121,5280973169984400785,11004911503841053876,14114040460056576740,14628518625594165704,212201759738973364,17799597832702864196,9245314905751195197,68]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w5,w0,w3,w188,w14,w27,w70],[w4,w15,w0,w3,w14,w27,w70],[w4,w24,w5,w0,w3,w14,w27,w70],[w4,w24,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 369 [1029575857659574729,12989160652223353823,13310859889133013836,14475858850471010200,12704085022714076233,10046754496356236188,351171419401137308,17307126849554274765,13712903272795390978,17111622199866476427,1503922235067654107,14462347975694695921,1504000236761827514,1275023489754017346,1954026848756931019,14632809372735574449,4893470081330241937,12878924810371864905,16225065372941990699,1804707295336327346,12207462253973320113,13596686939560417465,3105737380157532956,11221153071470816077,16253932036985657618,13481729493713906577,10439778840752611627,16222315438795242427,16110189366409367984,16337010755336117680,16334997624750649634,2441279949893806915,359755474694550203,10849333794937847435,12747997141949993951,351149475946785693,7714268933060651929,16082721466236712633,14627809300834886676,14524437632515771568,117943766699518]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w4,w230,w5,w0,w3,w14,w27,w70],[w4,w60,w5,w0,w14,w27,w70],[w4,w5,w80,w0,w3,w14,w27,w70],[w4,w5,w80,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 412 [4365278439362483172,4810623447597971625,5097145052540301854,12876093411458039855,5096185733110124022,14539505141896777289,17996524414734461769,17996400378633633943,1707035961912515389,13708381000810609585,14538826588148940272,10470297477240875785,2385150846470719938,13971337859830519007,7713453469617008649,13911876270180009648,16440885890686181161,11246644619613288897,17560582857340765340,13342931033984319821,15870107754093929394,8154632526354922274,17758022201116832177,10040084235766713917,1287784176596783801,12766316471902080555,12745621850274574610,3103750599207492796,1780121139796645087,3392581795866853665,166054710253525170,3103737891767028497,2205702973610834097,11311703032010521387,4268176775157040095,16082388617288085791,13780434454486840547,11265954079099859215,2462109572923075484,1856217699761381276,2238604660873040369,10059934291140365808,1856242507321547806,10028262014690499627,11250289407881587137,2934590610098693343,17374624712561368220,11285048268847362321,2627505035]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w169,w4,w5,w0,w3,w27,w70],[w4,w132,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w39,w70],[w48,w4,w5,w0,w3,w14,w27,w70],[w4,w5,w167,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 424 [17156964025080091057,17382533112210768818,4464725154216366397,14183542755059256814,15691149998293801673,5552398565685203492,2210226252354426079,14023129253357412764,11284910270140488746,795773162433064108,14114064703402250425,4464109233541209888,13162802769475342689,11036962737561843032,14632514382457457425,4805951180503067595,1590860357009207844,13480644853323500318,2168679084591091218,13744620690550075787,12731878139415838195,14114162062938586551,2657017923117121461,14773178453701030708,3418581702527381294,15472516294745242401,16072956178607525367,2532394751904055060,10439107601121592044,12767444317008499442,5618198464761214940,9389425845595839602,5617465525762200241,4301586305703534482,4310593538692686777,3220681929676891058,4765141706780884146,2466603576281645582,8866192914990227259,16329076556225575899,14538150116846612160,3326417136210681385,16085516002163016348,16407337540524125988,795910702877618720,3191045793120509834,2965923055100728364,12818408117293151246,3155839457413690412,4913077769114626833,4486220807821443298]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w4,w85,w5,w0,w3,w14,w27,w70],[w4,w18,w5,w0,w14,w27,w70],[w286,w4,w5,w0,w3,w14,w27,w70],[w4,w5,w0,w3,w215,w14,w27,w70],[w4,w5,w0,w3,w14,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 441 [10105502902926483129,13744620699645108203,12360704271906323955,11271274652634990763,5315545857047239787,3142402143801883828,2607244593524960412,1030123322795614018,2180458674358295708,4918860932277462189,12771629216855863777,4465815868244290737,1954017648894144637,4464763909569450417,10880401888909713262,17727539354320297734,13898584804684849229,7710520869953150489,4901799218078875936,2656879555461902699,16255445631515586342,5617190728629678405,9461489393726709603,3139772761177009014,1014080334988454843,845475011275473963,18148118578297836511,4463386688387537915,1781368346464948673,12817573399553452987,4464681018801567922,10649109025183470033,3404149648241293099,17375523716637651935,3142037797537435965,12878935641894752953,14669154116036137650,3146937604863040689,4464734289015202220,11310559561478561708,12423965221714124613,18358149742580246710,3189325624155827283,11307449383118720500,16072865251237962207,10064608982599618067,17029234739152481419,11289588154262734820,14213250833415400587,3809814680258424398,13250895558853201477,3335695350732421832,17727]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w123,w4,w5,w0,w3,w14,w27,w70],[w123,w4,w5,w0,w3,w14,w70],[w5,w0,w621,w3,w14,w27,w70],[w5,w0,w3,w622,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 401 [17934424412645792251,7776990181274967869,15902969282256083293,3103309772523629896,4464663357892652100,16130728249677751537,18428183489544173539,4810623800551735373,10055206395952012444,1031005522084363791,16091037976571616924,17054159462131975732,15795495950302335988,10236632809933692814,16001257925198667279,17096962654204778958,13459791102710402548,13564267703581359944,6467312962967819231,12410984513700773364,14142081473394150204,5317007399748237769,12433184089608281870,11280190814561209260,8308568349023710380,8870843017825196004,13198802096938400059,16648851886042748816,5618094792689299632,827267564345953044,13598534101882243963,8898183440944052156,1980188671942405623,12845637760223770395,12883158782900547815,13525074325576052935,827460164649267899,14600886255199416503,1950500511254876352,651084729711008945,12948606362196183465,16225082641260657586,1998093809375492017,1460537594914201969,3103484942322076526,13668674137241889755,6780365719972127410,599343664011]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w24,w15,w5,w0,w3,w27,w70],[w24,w5,w0,w3,w14,w27,w70],[w15,w5,w0,w3,w14,w27,w400,w70],[w5,w0,w3,w14,w27,w400,w70],[w761,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 386 [1707681256498269723,5653782108776657591,6805351455602970139,16796617608805317529,1290877757138579878,13036260738987010859,12770817075677196513,17859993778527088156,8270627681439115170,1963024868857052058,12293324402850980279,827267180489978337,1981042746299490486,8896781450920765022,12095374911601341111,1988636625776245671,13236273814107165113,3103739566074066864,8196201341705286321,10932958222200806158,10851981413711293328,17990151399284669211,5618006870589142093,5617315267200640644,16139559089414241188,8913835319073681988,5620411483918109866,16139717075491236804,3158234995444856132,9058558986755214250,11619112110627740519,12629465463589302726,8752470233378376236,3133580905016702779,3174599303519580391,3125095614352356039,16890670921796413214,8208420965956599409,2859116126]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w762,w5,w0,w3,w14,w27,w70],[w628,w5,w0,w3,w14,w27,w70],[w15,w5,w0,w3,w23,w27,w70],[w15,w5,w0,w3,w14,w27,w65,w70],[w15,w275,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 352 [13203162639904766327,17859902268160551804,8496506330291836237,13221194605559933214,2207857504646242791,10577315747942278631,14673776571851192859,3217677608806822634,382226434894557898,13333324033585741242,11032854080377035378,1055860448062843290,877816856420267788,2029869486906518135,16895156671585839755,12817538760215421364,8753160887023377297,16239577521966682857,6968388801491612081,16076465154883107339,13066313739311912020,5616488627998515937,6669990011765582197,5618391608970574811,7199401549009903397,5618615329112324457,2237742285828590501,17072021391273184763,14524591880919171511,11336932087208168958,10777598984366244281,14189058554372330766,4508154426261318802,13973013823755499803,16862860310964083872,13099699158530]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w230,w15,w5,w0,w3,w14,w27,w70],[w230,w15,w0,w3,w14,w27,w70],[w15,w5,w80,w0,w3,w27,w70],[w169,w15,w5,w0,w3,w27,w70],[w15,w5,w0,w3,w14,w27,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 431 [1202673034488695100,8147028583107155167,15370205419320843035,9985764902243212950,908086844918809823,16112377098186821833,909984002043844692,13973005317865269770,10026787350891072675,17422768489871486990,11898107538251396685,12225318763857483177,16861688938472484009,13036262909445710017,16900632850421788328,3310399968600240143,16103595989821155169,8266094587154428228,8290696201231036695,16669596796065248526,13812394174788907186,17631907186562086839,1016475017952597325,16674100395541736305,17847960121698364180,840496905431250509,11646637575354102186,7268543834791549774,1216454851745435128,1996869194644874463,4254630027094898558,7473605169233950177,16695038201757858678,14289258946978779313,8866213348711768256,893930969648641547,4268140359223876714,2863083970515373691,13422098304764443515,16090089829672269751,14449714981324419652,13023209145326090160,868151968803565744,6969240946678397819,16696171718158378507,8625717861762251696,795759768557959035,54396652619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w15,w5,w0,w3,w17,w27,w70],[w18,w15,w5,w0,w3,w27,w70],[w18,w15,w5,w0,w27,w70],[w15,w5,w0,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 309 [12757302956676025883,3127498338195934748,52636620704872039,432454093247865099,16263256581939595936,13524514239023460529,1957691566451006225,2067460855760991790,1661290799363617227,16263309083611634462,8174538871686246000,8391463474427317009,77192248929894011,12788831045543657697,5616517731989303575,2283570331512004550,12789292157526481422,8174439530696741244,17311409938087653745,16695946607584130381,13597259782843104929,1350161457022820114,13566214247412390699,18424990422947181026,7268770402765591629,2584802353663738558,10016164527477566994,13478072106181899441,7053136529511791371,1237130068229493055,16767202366076334363,572066]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w15,w5,w0,w3,w14,w42,w70],[w61,w15,w5,w0,w3,w14,w70],[w15,w5,w0,w3,w27,w266,w70],[w286,w15,w5,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 310 [12763450639722393825,13596896433489914652,17357640083207957276,10028252722293896781,3620314662356171520,1995624098864216033,3148784885831701169,1242731634306179515,7199200684515662001,444497209455487963,12961663129621935622,3102444345116887906,12889806891213634318,12878090967025003292,3315416651952533512,2025576524944695691,13221173710527652283,13670253140935315632,840053989612932593,7268464818493120175,5618984704614018587,8870790220211151126,1963024907521170971,8192576756091302206,12931205743219308059,9056993780535095777,3130418930329640718,16649274689992110455,8636547827890614578,14272437944462309496,8890434603390234318,1348285697129096827,174746138]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w15,w5,w0,w3,w14,w77,w70],[w123,w15,w5,w0,w3,w14,w27,w70],[w123,w15,w5,w0,w3,w14,w70],[w5,w0,w3,w14,w23,w27,w65,w70],[w30,w5,w0,w3,w14,w23,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 409 [13423630605495935206,11619196561080454824,5452219376418347882,7299761319522803212,5421954537909559526,5434169535455054604,7683355276195705151,16074464967228565131,17753729090549495156,8836413928870684179,10986537123437120135,796042070347538204,16621222382859235777,15784734788467428433,13668964610327300827,14463504545372449965,2080940469295818337,2063142038429352170,17422915991900373226,16891335318495180621,17423881095456094849,10023900185221691213,16867092116739623708,13423630605495935936,14601455233266880168,10279277994000823264,16900706071179042316,7333714613247456442,7365156824712898921,2260919485438036811,13935483551280969316,1988143478518410005,16072904781703373239,8193767203140385396,11054228006031702011,13351781539602612678,11742739221095485456,6983122917387774313,13142458883805079913,825530236837168740,14296819737616562582,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w275,w5,w0,w3,w14,w23,w27,w70],[w230,w5,w0,w3,w14,w23,w27,w70],[w5,w80,w0,w3,w23,w27,w70],[w270,w5,w0,w3,w14,w27,w70],[w269,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 352 [12805731557731778793,906289403320248689,14756495643117676809,4883094187400313939,9912488753883902912,11593324007545904188,16117358393408929978,1016472597380648308,13957437525855172444,2045412422020346818,11139856747589113372,4347043206632477162,4371943848374086853,2034652390930478303,3187471050450650056,826704151006034988,1954017845556928267,13603875592092737975,8121990187499524321,12948328182807836427,13602525316208702945,16076464055377664785,13020154682104746372,13122111973472649441,8133698498693547684,14640670985399515915,854288902801550875,3173854713704303374,1216167333790952459,4380987264839064350,12961835479822617660,1432633714545045680,14707740179609557886,6781489622493017569,1948928538085285643,17903180030196077791,16085798795764741965,801107574919380852,16266087832420223819,9574402547603791717,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w629,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w411,w27,w70],[w5,w0,w3,w14,w23,w77,w70],[w123,w5,w0,w3,w14,w23,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 336 [16589866689304096182,13597178487309907120,2044882435692412337,813826670001414854,7358348894363824609,2034567222863230175,5431536733566120417,4475201489300317707,14702876394118035425,14034276237935971276,4350971773214041027,1954017451192394698,809588257307106252,11580455706914733115,2067501993051294524,13898586470192630542,13122379068792758706,2034610851912147389,14612124586842840892,5650397291721222330,3342997064643291708,4369551457354321509,7209810435441472458,5617867139954112172,15834203061863179864,16585740131255562982,14584522335628411841,5408374810439344579,18053713388316118220,14601728728157025613,4352391132307309747,11803023975981142986,7222722440049894346,14088630986002417212,4353408796750760611,14034283155830398734,15458]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w15,w5,w0,w3,w14,w27,w70],[w5,w0,w271,w3,w14,w27,w70],[w5,w271,w3,w14,w27,w70],[w5,w412,w3,w14,w27,w70],[w5,w0,w22,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 282 [1418888400030076443,9058739350790136267,3202834387058979135,4475238897080310183,12817727341570190999,4475347375637968816,3322374364382458289,13373526004718004902,1418835727574732976,14500630465733335838,16076455506999304636,16191761039457629828,12811630481377200992,1962191797174873628,15784566160929524574,2002988218066931211,14284375019063075134,16263027169327815873,5618588627606232979,2169442329485762952,13601068514928184075,10974698751020372961,16221468501883340348,14433466950769369521,16263538056952407401,13249901350905832369,10656974790370128353,16110468446135489471,16282850185616727684,4326658196194320817,16270113591340551179,2045690401392026037,103647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w5,w0,w3,w14,w27,w763,w70],[w5,w0,w3,w14,w634,w27,w70],[w16,w24,w5,w0,w3,w27,w70],[w16,w5,w0,w3,w14,w27,w65,w70],[w16,w230,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 372 [7607109399706571961,4367847848107677337,801107793109979593,7183440100423590070,5626088513074348214,15802598096072925643,7044446127749008923,836764754537491470,4366570411964608993,16230016110791084332,14106312735897469361,6967562015489634483,1432623796660603659,1957970303899460043,13899179059215805454,10727359246440848225,10727322641208469154,13033900123635404275,8624595519709662711,8400584728702421771,4472612811232875743,11580455908766782953,14314292152885120011,8668853902721502705,16739299933287216025,14545385290631082137,16792035775134372852,820984563766454624,618364653982649163,6661305552924053526,12257703525537387743,9574596275980642588,5305104979533846936,4335889575043415188,11046750493992553370,8192530480817065456,1049497871400944070,18015465296882473626,16954590566070605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w16,w5,w80,w0,w3,w27,w70],[w16,w18,w5,w0,w27,w70],[w286,w16,w5,w0,w3,w27,w70],[w16,w5,w0,w3,w14,w77,w70],[w123,w16,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 372 [12817720291710409499,1962227063144861168,12745663167437320478,13898588997232419252,1012026496528616316,7256625139849147583,825250607451122380,4472275689742055243,7485488759954934539,12804045021793512011,12708015471882804081,10727479780310310752,6971776781199388859,2011224409413358815,825945773067104694,8534569456558082934,15586381402192589238,1953395717038624283,2166430108916703672,13117611401409577446,11810265687538666336,6133455761928054358,4908466836404463174,14033751742914343398,16479397673014013026,10727343864765139121,13123009088130403942,16594423926147022436,16098897991940664003,14548382348117700500,16269361147381824611,6983410022342576841,16412990944904987589,1823389142864913744,11801186103648641990,13604464850741937708,18031404281005525172,13602194457478461773,14601736777636818116,16811368603474225827,457048894012]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w5,w0,w272,w3,w14,w27,w70],[w5,w0,w3,w586,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w413,w70],[w5,w0,w3,w14,w27,w413,w70],[w635,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 462 [13236281332350286603,12805901666992829360,13021888991362530226,796698199674107098,826330454021618555,12728544166422215435,3133274689187067824,13243726938569931723,12805898342671404919,8870488142494807921,8875647956179213070,13527453696023820044,8122166792538508075,912555390949963531,4773236264134212364,12761825516074086881,1781912984112602642,12879084044262931230,13526475586478977715,12385304814155185079,3160166918952629217,11723641347414074591,10055234053205051948,13221292760676141994,8520377583210539890,8264870265913769398,12257551036123477207,13220229534159267767,13194155419073450674,3133183364668761969,16097664204104486301,17796882459161687188,1967470483774224034,13239372018515683917,7451854254100504434,18425272494886439803,13232947531651684941,16139607447851551399,18427800288021887140,13377062180972341837,15809735272116566690,11742588980372026999,16121283555029359722,15730510216836197540,13203162639904765559,8804306909611371388,16335092111425088526,8052355274886815345,8892211359956251114,13118470472656135803,2998000551403170]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w641,w5,w0,w3,w14,w27,w70],[w5,w642,w0,w3,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w65,w70],[w30,w24,w5,w0,w3,w14,w27,w70],[w24,w275,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 379 [16883422945374321783,16081078610159710695,9057275188090929060,16697790351153345759,13033237122473124529,8624928878149673409,16878976000630333051,11730218565342223985,10055178400517880603,14182597046891620139,13900988774132690593,8987648901514935200,17359929225884871847,8915767228548962893,14389220398443964203,10055178385995800225,8825499129620405291,242256730080835495,5620410755167837291,13672286198672718650,6691182582542310241,6633008359743479688,17358731342168811883,7732106292455295821,7760255989144312843,13194269032667529486,17921194708278818241,16072949499402296141,8192530515183246004,5564597239182693833,15851540234045883307,716949703123645663,5619565307441878681,13033314998390115803,5333486867803523502,1052202033263990937,10888326698660575500,10432883869872010463,10715434667228434576,909943589631076636,2852782250]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w24,w275,w0,w3,w14,w27,w70],[w24,w230,w5,w0,w3,w14,w27,w70],[w24,w230,w0,w3,w14,w27,w70],[w24,w5,w80,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 327 [4677632874367302826,13891813514810401001,12180189199026883728,11657880231651424539,13972981621735867615,10018233302291061920,8929102243730407563,13957432355869956986,5371463537375617459,1021378726435092633,12736391654046752682,1781370211258817552,14186171125160696945,12186330602887800259,10505970902164613390,13447960601167678970,11730236747385055416,16879749008290634267,10033470944860881607,5618982605447028619,7804159581901953884,11664545189086239836,9124786254146833438,12686616558518045468,12819237889237545185,1419673915318811507,6507121911841368945,10585613442618962151,3755430002258807671,5409353879350115195,12964257882617263327,12876549303794340065,12733862935534441136,3110609245257643959,5403506291377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w169,w24,w5,w0,w3,w27,w70],[w24,w5,w0,w3,w14,w27,w39,w70],[w24,w5,w0,w3,w14,w27,w42,w70],[w24,w5,w0,w3,w14,w42,w70],[w61,w24,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 416 [10110010852380449563,8897770904939338523,16103578546348275639,11922619994673477284,16096956931024554764,868255796899927732,12734503406370075105,12731889205421440535,8897716818785317808,13238245874174999355,16090089829671875773,14449714981324419492,13527541270992893872,885966442418867067,13238251685869746956,13524564431625128800,1977563452259023636,12270915126148406091,14684852088516317452,3103750611064001201,16336988930185092059,5620407359760088497,13386069643835389738,2584809706698094722,14513701577351672085,12831516962975341717,7197239338571905835,1232598387289514347,12745944378169241227,12745692493461381819,3103738579060514578,13262585691451923214,1349685414076296066,16225112755158324913,13308290328108755714,13484306334421294616,1255200394208553906,7722507208209523083,7256994907841281462,2045136390585758027,3522584226949030283,1020930295356857521,13478072676759863992,128546301308887371,2038756321974651787,165788444]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w24,w5,w0,w3,w14,w77,w70],[w123,w24,w5,w0,w3,w14,w27,w70],[w123,w24,w5,w0,w3,w14,w70],[w30,w5,w0,w3,w14,w65,w70],[w275,w5,w0,w3,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 377 [13423630605495935206,12263211307794435752,5452219376418347882,17358748999347805708,4514474871906265421,7641595548277607499,11584078892888633163,5618855761484097130,3415451077373037484,8622883632965118570,14521731262745528488,12808530961856435649,887744221294999320,14617517871499621466,3219437880483663345,7045504178260593196,16869617024340647708,12811229939248513472,12009463746861844664,14721696173570107422,13889594664400772892,3399832618621061297,11893620456889781930,3216348494774832036,5616809239629401258,16864888385205234297,15802726740883517471,16855933239474859022,14186090377535090105,12814112358562352639,9812584919912660682,613862003134619819,14448907560045771596,15339255418946715332,17971905723225577606,10212344871905688909,9562513720894654734,14220667071126300824,11565314521217425166,588894092226972220]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w230,w5,w0,w3,w14,w27,w65,w70],[w5,w0,w3,w34,w14,w27,w65,w70],[w60,w5,w0,w3,w14,w27,w65,w70],[w5,w80,w0,w3,w14,w27,w65,w70],[w5,w80,w0,w3,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 421 [5617877422332097416,16097655356357631133,13297956381229169364,1045618158496091581,6659516922698980140,16758149955222787295,16126631556895061425,14585828528545512916,17099596436507999395,14513811874069530668,3521867814819355797,12950860552476808415,2183672693264397238,13596620986320048043,3336594159249767609,7732203331000722655,18130127274546822107,6795358690204133231,84181594025682143,10859383649827779568,3940900347890877891,3725387129419418470,17776617247492857851,3942532268584836685,4265951948160885507,5419443218773914547,13598263602794687307,6583064522393238713,12989988480675393835,13354544199278091413,8053807651471881396,16083439810248094510,12914973246439505124,16135328409858231807,7151668789066088164,3728346400538354531,13827422273383641915,3599747515648177332,8206454957807058417,8842566402762339551,17531206353678977819,4482688383842516045,5617998505081451167,12890161186886384689,6787963553383854565,17644878195674113247,13034326839773437428,12330786387552760629,13183408283093521375,16551541226821857765,24523397969]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w5,w0,w3,w14,w238,w27,w65,w70],[w169,w5,w0,w3,w14,w27,w65,w70],[w169,w5,w0,w3,w27,w65,w70],[w132,w5,w0,w3,w14,w27,w65,w70],[w5,w423,w0,w3,w14,w27,w65,w70],[w5,w0,w3,w14,w27,w65,w125,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 455 [1036688165213423977,17727967706184136267,1606799139887867457,15788337950383653196,13122189380913912678,5505237248806860735,5617614439597588934,7738933067518666383,7905616280309920991,13784955192059477430,9830501326539306523,7380078135117930268,4265953616003655244,5507012212115337155,13237424138237332502,2025319899073026913,2041568914357772742,3342574942769341238,14043177340758274843,7165161126097993215,12808736187373932019,4255395543468351029,2288782915090473955,17645099031118208844,2111611212247713215,13050395709142164278,7257915133233173941,5425671030086257414,9202836780498208731,5452534824219396875,7161651030502585931,12949484230160370507,13453576700851172276,13020389326440213268,13378880578099262650,7727683008783506333,17022965841206338307,18425320550739490079,7731355870733996125,3510468737784523555,3523439666105005036,3801969706668450811,2513004104654381051,13165921343781191370,7714582736157458367,14177248840427888635,16139616517898502068,4591436776399156229,16139594137360790451,263751173]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w656,w5,w0,w3,w14,w27,w65,w70],[w273,w5,w0,w3,w14,w27,w65,w70],[w273,w5,w0,w3,w14,w27,w70],[w5,w167,w0,w3,w14,w27,w65,w70],[w85,w5,w0,w3,w14,w27,w65,w70],[w5,w0,w232,w14,w27,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 496 [7363445524109784515,4039723595891422027,3874063653325180547,12912861623849205683,18096584028512607743,12969013117445453490,13815315068091717045,423178724266699535,15830256018629061737,6771319010928474619,7714172222937259200,3314577531003941739,423334518259168162,13749145286495090365,13096127627708906164,12960020242225871541,14753431806597267123,13170184335701073398,12804225247533039292,16100674190371058100,12942981527831786005,3196197130731388605,4518376974327340940,13746902287338177503,17023270980489704628,16492159006956018523,12913143113582960433,12923979982737371956,1576061181462705861,7818633759425650166,13020887679475929587,2248621901768679220,17536060467806156213,16107190131927658845,4401669862337708756,15819134808022589187,3728441593245709115,12818234037113897787,17632915315974943668,2728981760737542749,1045632119905848225,6559643887031823404,12746794824007069803,13056320143544400013,3844762582908623701,12336966534899085544,2304733066640972603,837875123438783163,6771350643911723704,5408753345341434914,3341677549334192864,12703524310264775104,7259227414733934068,12839187221205896011,13962483850312158027,2255293096377769921,12700701584129127940,2189909411189879516,14275315049330075468,16076832265579061345,4738943779270804261,86368076]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w5,w0,w3,w14,w17,w27,w65,w70],[w18,w5,w0,w3,w14,w27,w65,w70],[w18,w5,w0,w14,w27,w65,w70],[w5,w0,w3,w14,w65,w42,w70],[w5,w0,w3,w14,w27,w65,w594,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 452 [7255551914845759840,16574566818735502947,14671543844820969136,7041126415197136539,3119989272152753691,13958373970796459547,10503592531441641601,12338976134230006891,9061171796715660139,12784338335937795947,16574950879912581254,14776114650721727664,2291494476407597835,7400758567406821476,12791312886786649035,14799494639752361164,1978971107518782492,2233966820932891063,14775865369169886425,14793035930512747371,14369689832358278175,14779719323391314964,16118933590214929227,10517712217233058644,10182061403239478470,13021678275312426012,13023322564897491812,13962486049332551152,8657571551251968497,1986753678353416630,4417460722341103132,16114545709677318646,5494888648167783205,481892514908677599,13330916265914271408,17324089954027507638,17644856284661312321,12856558605552633029,13166297559937824447,17342104333867990975,18116797155723201601,16311464702901006491,18098643550475390683,5547303670221291441,13598266908071634399,6770806554050019260,1395542724315310083,18112627846180240264,13453600867762568028,13025758896625205183,16139664131631023807,14181764534912856995,14627968375612439396,70800564413070268]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w360,w5,w0,w3,w14,w27,w65,w70],[w360,w5,w0,w3,w14,w27,w70],[w553,w5,w0,w3,w14,w27,w65,w70],[w5,w0,w3,w410,w14,w27,w65,w70],[w5,w0,w3,w410,w14,w27,w70],[w5,w0,w3,w14,w27,w65,w665,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 487 [18157166498179562937,10447185496058455659,14250190244156542393,14971850621533088773,13165907230550572751,11808433391240459967,13168176587878693635,17035969697437060806,14631554988862386283,5618717954568698779,7058165221797080414,11201245818704287643,12722673482485980059,3214211331705928125,17295705392641597229,482002825572815421,2235668238756218544,3408645193131997620,18230375565100512479,16123209784633404908,2729070365188755406,17357539221754845958,12979108979238738753,14795272549613887177,17500639423164632557,3943661879566099293,13320481709962455944,4843022627576179590,5094831485164827899,6593285799677750144,9707144094166725918,1880831739913018315,14424030553997805576,17031589989122147010,17645081576415847622,12703544899799594179,5513072199742047430,15851540305217858411,13026818884809636347,7492714577847349183,8884664096774704204,8194259328473901854,14179036391637219291,8626428971572128356,16890670921796544315,8264923127167306609,2193791965536106030,3174612986087339995,12278192557061206727,7332114159311899302,7154824849949768239,6947681697093018806,18116070209691739167,18090504187965617631,2051102779777539942,7181656931388]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w635,w5,w0,w3,w14,w27,w65,w70],[w663,w5,w0,w3,w14,w27,w65,w70],[w5,w0,w3,w215,w14,w27,w65,w70],[w253,w5,w0,w3,w14,w27,w65,w70],[w123,w5,w0,w3,w14,w65,w70],[w5,w0,w3,w14,w27,w130,w65,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 420 [12752904434681065702,1974329593326187727,18113730357934131451,14607354712132595942,8553109416621094084,18157303538977761275,13401492872243427887,3921850083668565437,7418376325413352927,8414654394760839664,12746959797839054982,17756398428336360292,1039981096504955485,5506554205502027291,1016847885867794886,16739121119797297609,3665738531385580592,13963041329166802772,16074653148583714289,14406027539656508725,7188241743944597955,15339126252711123832,13156805170055351940,17322537818344809316,7040845697148225601,1046705134180088571,7371078353177077836,7041126765318379596,9910219547762541032,3174618585346108350,15400827165267047112,5616785970912443890,9290284693311986885,2043327647478143774,5993727833492118300,17497021807075177819,15719216146439483997,16081597485966949186,12660676052073219637,6771184433491360796,9866294430720509988,12924024006609058011,10287827960624573498,482033298481069227,7982270716479073387,14714912672820970975,17044414358196293041,14447905904173372639,19243622363729842]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w5,w0,w3,w14,w27,w130,w70],[w205,w5,w0,w3,w14,w27,w65,w70],[w205,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w49,w3,w14,w27,w70],[w5,w0,w49,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 419 [14685892857962815323,16761076138923445198,3210424610790919665,5617605931701276088,6565153535506013054,5034808170963273183,1576238134283492853,4782255190614945411,9854542250713750556,16121984980795536863,16731820389549459269,1953575709665615346,9422348573551904223,16759123435279411244,3596199472841121269,13422379919313468331,10355119626297216959,18090554751225418975,14180346211640652008,2039123461291085748,18124856882122726651,18064982318908726776,12949457732707791965,18250239099471838399,6770801004263498845,12808714287699446772,5034892465056281793,7736176301376822148,2199377031158095708,12347580842733130975,15413758132477516635,2729017667688226290,4122457237291972749,10472522338372487483,11365276032167164331,16083864945052215771,770644384120779861,6770693508933440991,13671442297796605557,17342104965228642239,11437342844000445789,10643091772013394233,11149130703915683984,16947302362970151827,5464377061237797635,17546291597289671475,13787171049841570688,7340704692239776956,16125986626800606705,5433133317356385381,9129273320902970139,15796392922280017331,12881898871435157388,17315116114754559486,7340774193532745309,13020887311536157453,1095700397250961204,16930213410232]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w30,w5,w764,w0,w3,w14,w27,w70],[w5,w0,w3,w202,w14,w27,w70],[w30,w5,w0,w3,w14,w765,w27,w70],[w30,w5,w0,w3,w198,w14,w27,w70],[w5,w0,w3,w198,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 379 [2203169769854546153,6581328710325735568,3472338617276152283,3870988857216027494,674188664451058462,13387809405669513481,648676714822093581,17310462580055019017,16075420680357676637,18229506268452602485,15059971689498291501,1010343292824513020,8601302307014833695,17297675739335864432,13847458406437347425,18141294090404617986,7060458792120325981,5408430033564711981,10816268748165484729,13392466264933886326,460693599906307741,10811864932688463366,9807955323319862889,10932793063636540518,13972813088742255504,16851235863493843604,346062349887914851,15851540234043935822,6773343147768313311,10932905449396063479,13248307763315128619,13446225203247521393,12963395437770535394,13243804380789454455,16336278176309693298,11743095477198531424,8823333612007829735,47968010021348087]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w425,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w3,w14,w27,w196,w70],[w5,w0,w3,w14,w27,w196,w70],[w30,w230,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w3,w34,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 378 [12747729419955310824,1988230044145273747,9844473616388297145,12808736199382421129,9806691486327016117,10788695467882839680,16107624748692574352,9841183877753245380,4229824923738945755,17296077142912317611,6771212636712286301,13287974013182539495,5618106255369886605,2159908715085555821,5618553417348004117,14473195426022394043,6768943815891409794,17704144665071082392,13285042437512276061,16129745366734898655,9646444894988700005,9806972951463920079,4133737866083866079,474530910678848991,16107508882260484043,2051835891839699061,6771191848881217307,9421785698329094329,11013937674465140216,10705132847722615784,12902393755562780988,17968782973372218042,9270061037649785312,11364504766203354075,9842840521369279384,9230793673155485321,17297397841265373966,11171471121558013789,12759456547228116447,10511569059579980546,16082600766958743696,10590982752656290469,18064038162188857395,6770787547156011613,11952513811373337466,736385218696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w30,w60,w5,w0,w3,w14,w27,w70],[w30,w5,w80,w0,w3,w14,w27,w70],[w30,w5,w80,w0,w3,w27,w70],[w30,w5,w0,w3,w14,w238,w27,w70],[w30,w169,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 415 [4123496662134141881,13596432366254111547,12759468201140489740,10610410599685030658,15795209435001916985,3471765349227411587,11952325034801580830,4268170435408626490,12939858390594332127,3730491165500109027,1942141155780148027,1953237443189372843,6175556925849957855,17544884631770207669,14186177974848146177,5417899233861756479,3052866295262032859,16090231562258757171,16089966591876579237,12919520335252828597,17526659218251914805,12948380909210649949,4466078199830026931,1034474230247455935,16396467026188260789,16072854214528860096,6773100609127985364,16369280569768141626,5421039118273602992,8192530497176419147,7260279482879797609,5590816264093584507,6921580388254377158,1037169000107198048,10504198087599615411,7595685113473276699,14542469762981960475,12805452394992716820,10503891618040083649,7365242905509622998,7905611776504749981,14449478189828496886,7161680310744540369,14311707939616259171,499598214573668]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w30,w169,w5,w0,w3,w27,w70],[w30,w132,w5,w0,w3,w14,w27,w70],[w30,w5,w167,w0,w3,w14,w27,w70],[w30,w85,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w232,w14,w27,w70],[w30,w5,w0,w3,w14,w17,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 479 [3725337129595580854,5491961623642651438,12906557813719626719,3703566058050930101,3919088471636323894,7420891623999813174,12808736201601011187,6769862294117948981,3703561714385773467,833360221282327350,6770241420866845369,1927471625679883237,16092957184965587383,7393023461356706437,17632927008483357872,9848206745083292509,5452562526947224395,12343042401790288739,6769952274311236427,1025476260544771003,5617078657873099571,14035612089496678586,4173532781627701634,6769809538130245689,5433082790730391547,1046156604184692955,6598028662630823091,7340686709070583225,12392854722333358217,1021207204495821732,9843379745643690155,6585870534927103408,4074271689373440782,11601203268779465563,792887009762928811,16198041244451364336,17295794775595093170,16210810145171628097,5430784823501653606,13135745973838915039,2234062612839752884,14275318328877703273,3196977143683020385,8984695209615625062,12805588147354263990,14141408569355606929,7162049832479528449,4494752913878811830,2046472738207882012]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w30,w18,w5,w0,w3,w14,w27,w70],[w30,w18,w5,w0,w14,w27,w70],[w30,w5,w0,w3,w14,w42,w70],[w30,w553,w5,w0,w3,w14,w27,w70],[w30,w5,w0,w3,w215,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 439 [821474828640913273,17297407733108794847,14684847450552817501,17600185023452814087,12941375884859345245,15851540231483701946,6919286089509488095,11316241775335202288,343926464181199072,13572826662831726432,11344793488180878780,6187676511524999425,814020332402138618,5617333764928681584,4630194672630308669,15913979565659293151,1010140159918460169,707559703213032646,14295780253690954911,17301711092421840372,7256625334555712093,14275318359726496843,7808663162115454561,2369129102958399195,14636142942323870896,914278007668125899,137360663920904624,560098936916973023,1971996826369450120,12365580507730327007,13295125139428211627,16717623177468915210,9855528881308257281,16139643894785361096,17991955914874198725,17297399313806690141,9268718970691680093,4231892231084229320,13670838255816662920,36270330376383373,14258115931787003912,3314198385667868677,10520195396194473228,8493669914752326775,9184492266769354366,6769159558096834039,2058393286222936168,14089596431498956281,14258116869899397937,10209916044818104771,585758174648]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w30,w253,w5,w0,w3,w14,w27,w70],[w30,w123,w5,w0,w3,w14,w70],[w275,w5,w0,w458,w3,w14,w27,w70],[w5,w0,w458,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 340 [12805588180334129593,8164072939298969729,14035614243777208758,11341812409097836930,13298488134697993695,9565898820618586221,15339122652093378182,17752620962988088198,17497886797714350075,18105262171339073373,13972599004593373642,6771311976928543426,6771136120931674329,13455266608229574828,2080930063408296661,6605473465270329116,16765594214109764523,16126576748012630737,12746758782782965445,13378946314429042835,5964222015535703445,16503820227495659790,4615729772545990130,16091297555434299140,3269036918383288533,16090620366146625340,5764818984721810901,4274695789337988688,10862841097252197061,6177157002113436684,6771414297642096990,6769031567762216317,17783261236336249757,12744445861029723485,14771065672265756876,8124970576082095131,6771920590567365467,6137371380642700078,6771918555493220544,13889634850533912638,2120007884]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w5,w0,w3,w459,w14,w27,w70],[w275,w5,w0,w3,w14,w766,w27,w70],[w646,w275,w5,w0,w3,w14,w27,w70],[w646,w5,w0,w3,w14,w27,w70],[w275,w5,w0,w3,w14,w27,w643,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 394 [3174555319117320201,41881784183112388,6799861372152285961,265902996988821732,18142948851148118192,17502276662488559197,16564114488616582749,12713691442135989833,13899475203331055373,16477698709828938818,2202700094271917719,4365837183313648411,14496122697392623817,6036297725009046162,13854132641940622028,14107965895099702771,14034280887416505281,12190167295781299138,9913724900659768489,10430593622252096077,16077457558112635259,2202419413584223461,720762900518115994,14347186069457529421,8986716514765192050,6771121488762300203,8270627681439115230,2194019565363100570,13446219932044753273,2207300067618877922,8208441625751498983,13369021968317046263,16564118247118035866,13369457824309513868,3207347443832164501,14217122907059622376,11565314521335979790,588894092226972220]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w5,w0,w3,w14,w27,w643,w70],[w230,w275,w5,w0,w3,w14,w27],[w275,w5,w0,w3,w34,w14,w27,w70],[w275,w5,w0,w3,w14,w238,w27,w70],[w132,w275,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 429 [16109878382729861817,14473305625290772404,13092064906795604866,4277045852221063621,6773066074752933883,14772301514504529935,65371867430712799,16135494812628417483,9201330983232505077,3207344586857388828,4997974543626546312,14183453986349080048,14437572139206794741,10961361929084948962,16808728228026471817,6144322255624883698,6554390616336192845,9511756301131317320,5781289918871326080,17585628229397829087,11171471121562492509,12759456547228800479,4631108776444865330,16095296891445119246,2184496869777752256,17716947906991285387,4323576536209153966,495150140728870623,6141596036587766915,14515578473978446139,13889578134369156243,10020039499517290419,14105495294939081355,14127411191568207440,5893735009352956995,3183015914941506988,13233559001045233893,5019713326641974928,14034776424710490828,15411138454808628818,1977515140839617879,6169753328544343835,17358467855079593343,4642636559219924829,24078586193027301]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w275,w5,w0,w3,w14,w27,w39,w70],[w275,w5,w0,w232,w14,w27,w70],[w275,w5,w0,w3,w14,w17,w27,w70],[w18,w275,w5,w0,w3,w14,w27,w70],[w18,w275,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 422 [6401268039221721992,3480709554178864053,11364989479752349618,13339202456200273811,17029670354587704213,6483313815844276165,2187330907411637689,17348080067804399327,17895970141570093165,6574309625606856813,64320067661748315,3336239383547265035,17320978425962986187,877643394235506525,2179810672303317988,16437025986154906090,918938713401713827,63529540450044683,1986564296380551863,13853178128822943771,10649109427024168000,4347043190588093376,13962254689816693957,16441565027845833795,761549767070284144,9287730441473338028,867803033097243308,569106397322231984,16262635404354670068,16432513564399794080,4615708035888594944,17430233359155727372,1027318003649179757,11665638776761159242,3359936554547519911,864903062275115588,6951899356232026892,1755823515975542239,54255040325461532,10182058945555336204,16915342053989827008,4893799406605746625,2856586916]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w275,w5,w0,w3,w14,w27,w42,w70],[w275,w5,w0,w3,w14,w42,w70],[w61,w275,w5,w0,w3,w14,w70],[w553,w275,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 345 [10258623861600465800,13670724021632355140,15842397402513143821,13875760764024457481,1026897339415031293,18140658249748220080,16105124828749017197,5459805779899045126,13459085449859892959,14034034785792543368,2368961977190981250,14636217090642562228,12745234228770418891,15195215838025027081,3317097801476738625,15124217909016856287,13585985328352430913,495182965219552107,12990775715992702600,5224426841771129544,12575385575292984196,5527096382636027952,588565280153717550,16756537432813022728,13092458646643794947,4908505979162992264,16429945952209253579,16341344543007892163,914481433597509712,64269754612844574,5900982185945334500,6198887715373237588,9547882487202393672,560044]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w275,w5,w0,w3,w14,w27,w266,w70],[w286,w275,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w217,w3,w14,w27,w70],[w5,w0,w217,w3,w14,w27,w70],[w332,w230,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 405 [1930567646706404232,13755646329686700999,10498369883264104589,9574097413695413019,14529679257229790220,16785036704956890259,14604264554550314192,7922899113648309386,13900540469534443521,10843108917217034946,5340219819261828110,867803307975412360,16262998638403324684,10157270668590938016,1047681382128225292,10054439730846430687,4984910139100489896,1648055152630018277,5867614268604640754,12739782574253465452,6653328881669028533,14395688886021047269,6248114348449722560,16537620188090166773,7924806395749952320,13938064475369192609,3195551798133186442,16081886662036079916,6031776020509381473,16119014146418328876,14757382013187442196,16095396378753478848,7922928994569507922,13170466027608532226,12909251037431201468,5939675348255952062,13957136998277585868,18065951173396618096,3193827179219354221,6560632830908173397,11704281172013408171,4295973077696692709,12857203771756101861,14010122046647065692,16315970607705119804,6637842277195958364,17777332536385809909,13850503356228629101,14246515877960535232,16527097979772538453,6155131015218294261]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w230,w5,w0,w3,w134,w14,w27,w70],[w230,w5,w0,w134,w14,w27,w70],[w5,w0,w3,w134,w14,w27,w70],[w5,w0,w134,w14,w27,w70],[w596,w230,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 418 [16473159328337408228,10073195855564719552,15470488003180997804,5095190640730047501,4650964062405143614,3705887909722417966,12990268548021787804,14108122071753311926,3182998491088992419,1648055152680485860,12746485043261470147,7923580927210288588,16110341204874321011,3954076282846038582,17307295837812815308,3311774969350811485,213295020421962813,10727394157006836959,10799452536995444169,3390725591279007182,16388025883731963712,7924586911151135900,5318146159135398916,3777946941769251268,3416899981372414571,5106893333848306752,17600313837373029846,5316130386382696194,14636206410885750574,10016784215769885764,4631583240551444652,4295383582606024574,9542551164351340443,13387735810317043423,17574415310749825480,17358197248078654269,5107034071136257133,10042551384904900174,15842951768897075911,6259745568996122523,12989159968787511730,7052527607719967432,1009634131149925876,18056302921854702815,17968792780962344013,6259893543569993693,6259894202061945283,6259893966518995397,9614615400953010631,13073380544351661559,18292872780538838487,16133422177011581954,4674788382365048662,17658135526020940532,4368543615259772525,4629847482637978172,6648392513103027214,13459791098417987060,291906439305098696,4404028453696068669,507950141]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w230,w687,w5,w0,w14,w27,w70],[w641,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w417,w27,w70],[w689,w230,w5,w0,w3,w14,w27,w70],[w230,w223,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 389 [16079470130130846452,17309267805709661462,13308607604792537744,7922789279519864258,16103761715214113862,10443986395893614528,10019040981710913628,17920918049612218507,16109649340819877008,10024528714283415142,14563300511826348972,6172876453827990467,9990191960555490212,12266483749040514783,16108069834038447227,16115500914474267958,6680647982451960422,14603124861037075484,12820212721233178277,18070190886557109440,7924747725292991341,13962971845488229542,14594911901285371233,14496148860828624323,14754859166008001474,7412710359951555667,4883263663821831340,2066279688972190780,9350537412383346236,16895997013322902588,7412832886534753360,4331481818458211279,14703032361125397448,12430900320299715532,16115499810584924588,13890163130406559862,14108155465458825392,1990841456768230348,3953926805337701290,3110733399488067769,16076732938739033978,12102824885641671030,6488659209396341402,8565717453507179594,13308348873436862627,14045178429358890152,5147043421280177056,746]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w223,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w418,w70],[w5,w0,w3,w14,w27,w418,w70],[w205,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w34,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 394 [8338163414881563063,3133586936849033083,6299963974242579175,13435019630435217639,16710410667544457703,11655498215738700224,2196480849243679518,11809197878848418282,9577571420450289438,12929257105025316280,17466894235259254495,13145431610032469613,17896194968471411740,13298951568824468829,16084128851840660917,17716928399320401604,17713059709991984776,7752786197455271789,6666394235282156360,6605561687993139432,16081634424183316269,16107190372756734052,14473305626666503124,6583043690537361026,12949451916439133212,8565753287707618815,15114585535842950794,1048624990691749372,15906626296067377965,1953564731736813042,9247542869432059899,5830150641720765550,7923720449262843615,6675394346190920712,14606783890042357192,6688810777954338229,17420422285270936412,1044929532060510061,5065975389662591068,16094557879990077532,7726844414864568710,7767367108361547253,2476077969034210804,13400942011698092907,3943661421269295723,7750946108074943808,9718604566282536671,2184496868233363651,18044549595510400139,11927466113727481965,16441565029124142776,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w230,w5,w0,w3,w14,w238,w27,w70],[w132,w230,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w39,w70],[w230,w5,w0,w232,w14,w27,w70],[w230,w5,w0,w3,w14,w17,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 417 [5775549137288117077,7924874328889602997,896693200657099861,1953220950513974076,16522970092778765324,14500478354658474160,4677650455454598080,2066039781099553852,9718578639821111525,827097611166831303,14596373928208698316,6101467489438969036,12818700483357886478,1420832155178587059,10055242116032906975,16098885110743545617,13308389056912382453,11914468413988010664,10055317571626262357,2801054348505483349,7922191143712044369,7412843888934051748,10211824953128464166,16094687963500625336,3700678160048047910,8959298890378180063,6599398213265656956,7922365138864561934,9718499767348463752,11801038210594157705,9422305474559826748,14645902666584080612,12818573221798899188,7045777962744392892,17403843788936869599,54254577815147101,15946666007417064460,2062861842220335552,2208985534806363148,5097143203212081636,1962580687547221727,12953113152844172046,7112248902064259505,13403909587628071964,4362743154257535944,14723328471717527691,4916835809608638692,4014053961876424]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w18,w230,w5,w0,w3,w14,w27,w70],[w18,w230,w5,w0,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w42,w70],[w230,w5,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 397 [12185264473441572775,5357608290780621996,12746361414074681358,17612394841586581696,13597572605869278317,7767978706204339324,16459366972115698694,11820836514732969632,14143192554964837388,16076296090374774337,1029048439322320006,16195138602540483306,11651301960520802482,16111467095748225563,16115600006437059702,13352596657612303349,16114373859870448810,13889597037307907061,4904037655853179328,17612394203683457194,3103309772523623533,9709047074091023800,15595392345355171947,4467489193070689131,13094231889016482682,9253640186185935685,17777336505257031353,16105124829245475181,4726210422477281670,4370897010799446123,2985315266973696970,17776388457971763244,5094920563033084525,3137825638640928479,11172985560314331564,7718329753411492715,10016819669677553328,13164139818255954092,10035905514179559494,9520164907550288925,10034556810233069128,16088744942384221100,239633302]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w61,w230,w5,w0,w3,w14,w70],[w230,w5,w0,w3,w14,w27,w266,w70],[w286,w230,w5,w0,w3,w14,w27,w70],[w50,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w34,w279,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 386 [13468098149131128248,3870481840403868469,12818639192492559540,13308449236463434940,16454845747904413826,4503749954180516611,9850975205746651620,850278779405329438,14613713359532748273,8392140207330980122,17565672114163709663,1953220950513961325,14433308301754472159,11802270297618952384,17565667183200957385,4347043198540810605,14140251441457704133,9961551745084421066,3183062843270333384,10816634373634685560,9820693022827190812,868080985126914186,13787453099019727115,13220895165703592120,12736400539164457101,2201404658718255288,2203360453260386762,11082113734269516091,1988230081368636219,16841613201427108281,10871569418220903856,17194219868097423772,3317994049209796319,18358328005955116546,16134548081093892461,2309829503907663766,2585101545615188482,17992411485838142962,7922439775174386278,12869917925769798170,1304833036398009129,14534321902666330801,2744]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w554,w5,w0,w3,w34,w14,w27,w70],[w685,w5,w0,w3,w14,w27,w70],[w5,w80,w3,w34,w14,w27,w70],[w5,w80,w3,w34,w27,w70],[w132,w5,w3,w34,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 395 [2316871042222465248,12950992436209038863,2440988246344467210,148063199359404297,2318986724335624718,5363208953121480860,3004634473257890018,12853539601818170011,12698744446393299491,2428129365372058412,1019685843120583195,8821973516464218843,2306408158760804864,6692170858213261344,17357438251248252352,2450556477826566765,16126279719711801888,16116815146399234470,2584803656266398630,1346873348908518943,3649569352081156910,13596899149616493029,4270507222019806131,12817628136211538238,2534138670203646226,16225083957642569439,4490393453692064432,7922413519640796731,9974895082462039818,12818708701884861939,1233724552093832163,16130325907189600755,12878576670987988646,16216086429824102578,13596843439563676848,5958458778993157052,2369178443545883732,12370063394007574002,6620588576114838347,2643924216525795809,10026510462971066079,2454888830514657]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_85 : List (List Nat) := [[w5,w0,w3,w34,w14,w27,w39,w70],[w18,w5,w0,w34,w14,w27,w70],[w5,w0,w3,w164,w34,w27,w70],[w5,w0,w3,w164,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_85 : LevelN true stop_T 8 stop_d_8_85 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 397 [3368325426993687355,16407241404909293235,1025504853845324977,16414262417601756027,13020101921719657808,15790504145673761968,14644774904576859083,3103880323446717875,2167713623973278001,1418937016602268027,1219544984448983323,13317952301374837854,1310110844449656352,5425252015296078203,4474239431910114316,1707396471710251787,7255599926874304891,2180347273738415602,4667050027556475074,13390009894014337220,12836017678929752599,2641043567125925410,14913071394637693938,12760870042079768768,12889648581496189874,12763900131518085927,2455061230388974263,12838384909997378593,2573489557612931874,13177297394823610126,18064150060792234996,16073641170035239789,10915439003298566963,17502359567011508599,1228108385682676317,3321154797198684443,1876770380534231223,1673963234024796619,1665797903593903886,16706963154287951287,16244731734177641152,4303849841008]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_86 : List (List Nat) := [[w5,w0,w3,w164,w27,w70],[w276,w5,w0,w3,w34,w27,w70],[w276,w5,w0,w3,w27,w70],[w587,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w34,w14,w27,w52,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_86 : LevelN true stop_T 8 stop_d_8_86 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 328 [1292950276885167995,7923821796467684319,4489512957037174683,18063926969673098719,4283340489483176045,17848247869204705659,1689179099784444739,12254610222971220255,12052749412149463969,13177438825409167271,4264367564771782141,16288215904945561915,1527809962912067056,6516130499922027022,13836992421233904418,12732486534395509964,1234562081763930292,16079622043557290251,4333519345045090230,13601371011974721010,1962353494382738100,827868472798022590,17760611386882220513,2167787088995160173,2071853468859714315,7922331181535590014,1257033783482312524,9056993009013432087,13238243944514923534,13165346490836447504,16244783687074227386,1876770380534231217,2493845358171265726,16299150133550029723,12653740717364867632,2715920293844692658,13177333655715372814,2716474379270763055,2455045301438458779,666870000524]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_87 : List (List Nat) := [[w5,w0,w3,w14,w27,w52,w70],[w53,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w440,w14,w27,w70],[w588,w5,w0,w3,w34,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_87 : LevelN true stop_T 8 stop_d_8_87 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 383 [12843090621554750963,5456976206688894457,18426877271906433867,495216111394618230,17524125326386771378,17632494959533738605,17559512072979680109,6607048594714487917,12910533644200383218,2717273724355291583,7924007904426040155,5439136364732276604,13525641952900865819,7923436324796960292,14245665981612395692,15883618173114515378,15797698178623705314,5436648715286425010,1018146815752227611,17357504937707356716,12817951791528529197,12900243647541486772,3684844116495955381,2536172223853129202,5412803092740715059,16310646019176211019,4554461158962842416,4908465951635879351,967696204073350111,16297803515124608498,5023947763378681267,3192125020990358878,4994001489239591748,4878597706925454380,8222202595007939118,2655731952356634034,1026991599036669476,13524557220137944389,11235166207318113202,2184496869820570404,7922431958243937858,12869917796920779339,65283109]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_88 : List (List Nat) := [[w588,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w34,w14,w77,w70],[w123,w5,w0,w3,w34,w14,w27,w70],[w123,w5,w0,w3,w34,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_88 : LevelN true stop_T 8 stop_d_8_88 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 347 [13519695363249191323,6732303631108924566,17829027427615120155,13319078877207428461,2185412243738095097,13484545904349536068,6797152176887786331,3150800156899796363,5034230475430707899,15667459951347056116,16140328416385552268,17816012272304179622,6392267233017348979,16452851609809286133,16473443920673390786,5461579895160041671,881700530864125110,12930960255060073274,4560796509006466637,12702190741954491575,6128570015369856693,13597569815874845499,7924564822748964284,6067547926265604300,13456358622429962155,4925719369925422586,5828817184014798405,13176246058184753348,17706673507455868010,13096404904034675821,13892690899318361533,13453864730749039676,5022710836935652693,16117122728990845742,17585655821730429910,16088088028653704307,12392056757832011059,7923836189373283199,16453307557294640314,4666543221466947154,14895338724700130366,14330238700837716940,280397742019485892]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_89 : List (List Nat) := [[w5,w156,w0,w3,w14,w27,w70],[w156,w0,w3,w14,w27,w70],[w20,w5,w0,w3,w14,w27,w70],[w20,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_89 : LevelN true stop_T 8 stop_d_8_89 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 277 [4268283445667458619,5616095320865923312,8897741297250865025,13906091125598002699,4308760923769557823,14750994176727560206,9178605291534246133,15483231306237332233,1953415919840637117,18431233123000465275,5964221721735331181,8889607647636743093,17777593922018282363,7725378715938397805,16408835604819424229,7812726047085768177,12732774419024699871,16519140501107928560,8889607991234126769,6989520081815014267,17537283573805410015,13251010101704385888,705830058752520675,10921714099509047529,1035178006528522715,10380398996367787308,1051503552973672462,12686609045699750396,3521876170686642103,4286952645177056848,11513869783859267870,827390200748121683,11470925535618235147,35554596939308638]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_90 : List (List Nat) := [[w5,w0,w3,w391,w14,w27,w70],[w5,w0,w3,w14,w27,w340,w70],[w60,w132,w5,w3,w14,w27,w70],[w60,w5,w0,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_90 : LevelN true stop_T 8 stop_d_8_90 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 326 [1040790345041911355,6001973606009509643,14644328556953221918,16270129628532382523,17631840437565201584,9058724823502528109,5964221721735128843,1021738650760994325,795865141614932539,3716470582960907131,13597743540290695653,6031372905641917875,8897717632744754747,12903644004799819571,3707319222047494973,2184724222988983051,4275372155293994555,16636031413885579579,1962192003858162613,12875990750978575931,4308555821386633696,17429304754082548510,2185173030553104717,16237413645816215265,16636049006071594581,3797397821792656950,3332017053547478451,16347835991643642843,16084237609463794481,11212765076768635557,2176844206414885855,16126948248572867345,1491554654254022118,1446976523391710385,4903957314093125323,23387]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_91 : List (List Nat) := [[w60,w5,w0,w14,w42,w70],[w5,w0,w556,w3,w14,w27,w70],[w707,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w592,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_91 : LevelN true stop_T 8 stop_d_8_91 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 332 [4028152307235542707,12759211279808031517,15824305202621476340,16077124017982031939,11212674148469519074,1233173979649547627,2105909823495074995,13482569685106878175,2133373740322659249,3110698011234889275,14505514616611032567,4268941694138172279,3099319023394765595,377728203457816287,17788971610191355755,1359936466712310450,8582674851472453814,17579484341370998195,5964221721735286637,13165907061603612533,9101976106699156274,12804547075267829307,13373294717765798801,16113238541505862545,3193827179214312950,3111584799807912789,4268939560000481655,5637221876702097467,3098524305557818231,16102610430516651267,16073661785933134070,377724820874207043,7724202411030657323,12805109993715967455,2225830120817671347,2067453431447950814,11488105121052695729,6137371380642680363,4282440880817]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_92 : List (List Nat) := [[w132,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w372,w70],[w5,w80,w3,w14,w27,w39,w70],[w5,w80,w0,w232,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_92 : LevelN true stop_T 8 stop_d_8_92 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 303 [14632443374254207207,15813178101967139553,3193827179214303415,2166481793723349845,12948382624358211099,4264375837837376275,9084853042422696763,4463825772211428891,13142875296482254613,3908250223993204912,12818708624562844563,12948328031011847907,17539111178111935421,7922899555927699309,808239887366695839,13221918364805565303,3201585324012944816,4282762656327488197,16103516659282951666,5618157731206707044,16505197575769634428,12746239949917119409,12746233934927606717,13020113191713871095,16084179250033702064,1025878292079984118,12746043697761837541,6796410241409757616,13797634108901625403,5617309760294533054,1016439833840967678,12731991093817712241,12253022979599855095,16893408433551813131,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_93 : List (List Nat) := [[w5,w80,w0,w3,w17,w27,w70],[w18,w5,w80,w0,w3,w27,w70],[w5,w80,w0,w3,w14,w27,w42,w70],[w5,w80,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_93 : LevelN true stop_T 8 stop_d_8_93 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 425 [584888168403230903,12889780084774342155,16266098797565397858,8192243146166487824,812689414109465355,12745386926445540321,13249901341696188596,12876039492240257713,13963028796754579681,2067498635642148636,8205904952001917387,8133906707408173841,13187075245474935009,16247592703982696368,16073151308445666801,2067449213580783797,8392336903085166103,7923996351715283316,12253074177484590031,7935332510105202913,3639435349781034218,5616880512998265823,4463075885917265695,12745486553702457173,12876120961332223164,12818013058919218621,7926250354062376381,567414156306365343,12889637695398642354,3725360065807322674,6571661374658109260,2170443508581736209,12817573478443802934,12761813447484510898,3522143742871018354,12745949685843604315,2558571405464240822,16225095155187650851,9075887804231054002,1780529032627478352,12762377469949627182,17357640083207957276,10028252722293862525,16078742846388122337,1015757644379600903,1238806517672448287,12745515759878398299,6583008709736861202,35723]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_94 : List (List Nat) := [[w61,w5,w80,w0,w3,w14,w70],[w5,w80,w0,w3,w27,w266,w70],[w286,w5,w80,w0,w3,w27,w70],[w5,w80,w3,w27,w39,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_94 : LevelN true stop_T 8 stop_d_8_94 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 315 [12879650838396941878,3319910570810291042,13164270980830541355,16216962664128785154,6565153534691381938,3103738579421802977,3655763304229550094,1237097996250864430,17343563922937012407,17417165104382610427,12450772774951817341,8123850642606374090,9764005318917610251,1949507992448917771,12961865769399753531,16220579243453520657,13960247805883412913,8408474607909134780,1044192841786936078,12948384629017492443,16649274634263032083,13226911516351485776,3110600906509508400,1689146844881761121,12788103598092221879,7136854157149909682,13119745140615522827,17429980207840369170,4129539509393285012,16407146766594596670,3331265004587334455,5828697940092167903,158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_95 : List (List Nat) := [[w5,w80,w0,w3,w27,w42,w70],[w5,w80,w0,w3,w42,w70],[w61,w5,w80,w0,w3,w70],[w767,w5,w0,w3,w14,w27,w70],[w768,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_95 : LevelN true stop_T 8 stop_d_8_95 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 381 [1023321928165438251,1292834326288732657,3687144019790262499,6043738136909711327,9078702556393110203,1381245203949444080,4263557732737690411,3545092854818482995,12717587979835740659,1720149911413051619,13034326839788203504,12779908512860942613,6561240740965258677,2097880672798881054,1284402518602928939,17374624714764185887,16082774223052804477,12906773191664456727,12876304470814831282,15119482383815258805,3589882724949807889,13092261198944230173,2115384630588431125,2116184620141765405,2158124391671902947,16551029832869274457,1381253447234035217,1563130799626326515,13364849243593775963,15822801066407349011,3174648170498063865,4472331147036889801,8870716948441808411,12952552688742768155,14293892495633921968,4254509782311658432,12889806893940674171,13193259356460016060,4335907042307565495,16216088397092780844,13889319286375440819,1980206277103502275,12732732459615718206,13890893572843233719,793699]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_96 : List (List Nat) := [[w652,w5,w0,w14,w27,w70],[w769,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w220,w27,w70],[w5,w0,w3,w14,w238,w77,w70],[w123,w5,w0,w3,w14,w238,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_96 : LevelN true stop_T 8 stop_d_8_96 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 320 [6781489622493017569,5617710686696864523,881645650967912319,12952552688742776347,13962913718655367088,16634902389560600928,2002745160074201968,7473176144472054747,1204633394946950700,14106331496388107038,8890303446383271441,4475305942904956427,1289467853948434401,4364238492358548254,8677859124014335611,1032104135158247905,12745691706687087916,1957955447866244636,2007312068357502622,2186523867005314318,3341885218950524043,6220989883516839436,6973332430795368046,5901564331911046668,15793681572195198558,16268515766353182949,11991428483392478801,16529762884205812796,14108201657565890738,6538752510721932384,4342537281817666981,16504632757654535268,3194508267558491082,21804]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_97 : List (List Nat) := [[w5,w300,w0,w3,w14,w27,w70],[w300,w0,w3,w14,w27,w70],[w644,w5,w0,w3,w14,w27,w70],[w644,w0,w3,w14,w27,w70],[w5,w0,w630,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_97 : LevelN true stop_T 8 stop_d_8_97 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 232 [5616470189860916763,14295799303558339462,6225582030593150453,2002745160066022238,16094980403235415263,1035184294084271092,12948325995224679724,1432626146043868081,2166763257528720254,1720201204784750363,1954064289815952891,1972078756046248763,1016474679482245438,7934158567453580859,12747950559241933241,1577303661609750109,16828911608169110366,16408273021793422832,16264155982453780913,16248408982377536275,1954018957998763547,6241733857666981678,4259872238211054366,6781152278389594974,7268558139562374117,7736615664519078330,4475235642380066390,2067681904481230395,280660607453305694]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_98 : List (List Nat) := [[w5,w0,w3,w14,w27,w631,w70],[w169,w5,w0,w232,w27,w70],[w286,w169,w5,w0,w3,w27,w70],[w169,w5,w0,w3,w27,w42,w70],[w169,w5,w0,w3,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_98 : LevelN true stop_T 8 stop_d_8_98 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 313 [1996869185252171323,16098511023055693342,1954064289810181108,15811640410955782971,16230439923757026875,1973055894120701108,6188435930382523214,1969529146080304667,8866283761762940766,6772838654892116859,8866213348876797579,893930969648641547,7384621040955825258,4254555185205372855,7374458003017283041,1977557141394771483,13266227754998422350,13971887951038165217,819855291046808225,3882415339406962874,2176330551266491617,5616892594510618385,17305045518822274031,4464404665811604093,2043282372457652175,3702771850240154396,1397489441663148859,3916780805000270177,1564355578816423347,17371260199094000990,2873088195965347133,13092482157994212853,12906526889742307797,2093634727047158581,125046577949]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_99 : List (List Nat) := [[w169,w61,w5,w0,w3,w70],[w5,w770,w0,w3,w14,w27,w70],[w771,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w616,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_99 : LevelN true stop_T 8 stop_d_8_99 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 321 [1397069587977157089,12817559230464865811,2166762614094414277,8586990248907550951,12307436449622854411,1948680998817090764,12732254540343753483,12949848988039461756,13888451115988598192,825250215080673468,13218259208335570718,8262464068748256434,11868305218245539595,12806429438426006714,16071549064631098257,1987133946514544679,12747803361038528953,12747945151061298845,11058476146656034448,1011903300356139339,5623671070510932151,12103610679364471,13189759865157888555,1288237046558930096,10439547393444994846,14604260879636704011,14632672150244339996,8148666155386212785,2073592697745356513,13668622445267693883,13885354929896468704,5425533601874886834,13388714]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_100 : List (List Nat) := [[w5,w0,w3,w14,w27,w676,w70],[w772,w5,w0,w3,w14,w27,w70],[w773,w5,w0,w3,w14,w27,w70],[w5,w0,w774,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_100 : LevelN true stop_T 8 stop_d_8_100 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 306 [8120191524033732107,833366778195272886,14747824928047806734,15802580726218956299,2164853783615183627,13126625905001302903,3107691210756370612,809364491215532714,8121973087449364443,13601078415106291214,5408384106734072512,1041096548369797351,8268862952282580939,2173843870109640492,3101606467951354343,13117631903021083403,3125747413755235232,13900266149936787946,16657544773646225020,12747382110610676912,12808772931977893725,16335654282035579578,11581300828805733971,824917543825225995,3183571891884508939,793476111256015285,14684864045417958347,15783774545731408821,826225116556868107,6102873041084839691,2222615702845214]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_101 : List (List Nat) := [[w132,w5,w3,w14,w27,w39,w70],[w48,w132,w5,w3,w14,w27,w70],[w132,w5,w167,w3,w14,w27,w70],[w132,w85,w5,w3,w14,w27,w70],[w132,w5,w0,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_101 : LevelN true stop_T 8 stop_d_8_101 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 420 [13237399507738603387,795970972639344560,12803942333670951803,13283463573372252343,13236697565155811104,14937092286119915696,7923331507921040565,13149238824405793672,16090012051269910004,821842414258139318,3580563677561172150,14219190095751894395,9076078524456140273,2873080212063206354,1962191948024570814,17473391845618421307,15783742559379749643,12817904625870638603,4470700411074601440,2164857395066119350,16191479371156994021,3193832041211880369,4026001478076576693,13020783980757246897,12841978194822292788,13020156875091588067,12919460308301075171,14033702307565870676,837874089811323986,1031528873791303866,16536357897837397292,16086384757299894450,13414174565005483303,11665761933408903344,2029074705878659258,5417356161762583947,194977165303053813,13599939677181954833,3108806170793653010,813756745009322782,5442647477180920503,12370063348155239339,6016240357031272267,17358193344933204753,14173871130125513341,5425495370397085172,12961672406751240587,10055213654666713873,35669]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_102 : List (List Nat) := [[w132,w5,w0,w3,w14,w42,w70],[w61,w132,w5,w0,w3,w14,w70],[w132,w5,w0,w3,w14,w77,w70],[w123,w132,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_102 : LevelN true stop_T 8 stop_d_8_102 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 335 [2067681097859337771,2070725511067070763,12830239808667373867,2157869783954718946,5626231644209066554,10048513709421508575,12761766339907084574,2471213397502012946,1246193182061568587,5416664198995829131,12926657265354849718,2038831976082092900,63812016547606982,12903571368580002273,16090012035909910754,13963610623896237217,2038779198990850225,1055162734432793779,16519461043800728907,13899757076025629537,16767153784742030418,10033551901215844001,4026093086322287589,16090107249739328163,13142037299618691383,830767160470366820,12329918478301573576,15167548622065874204,6156897565543612731,6099198078095768150,12820283712809581070,12329829614010260925,16076758125957029035,2056890610056322087,61550715370]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_103 : List (List Nat) := [[w123,w132,w5,w0,w3,w14,w70],[w775,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w39,w125,w70],[w47,w5,w0,w3,w14,w27,w39,w70],[w341,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_103 : LevelN true stop_T 8 stop_d_8_103 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 341 [14605677961060974826,10024040090220568145,14703871576326675470,1057442433217642730,6399366936360930900,16540382577989421838,4260007109370242467,17337112075878243769,1988230094760031101,13347424347104973241,10635632681010597533,1144859192040788014,3593888102823439872,16423279508567509790,5908640124449472432,4593587231137248091,9079176322354446258,18121093145187902403,3797854688770865119,11507641775948823310,18100911968538539443,813879602530386163,4593170102961769291,13296235850514019039,16378270505460427573,3529471887367943603,12923982602398550814,4448909041548194613,4555354999906579419,12930708855388883726,3657173428029569853,12912914004782199596,14205724776734782918,13394618278336390325,12746149238221266484,410640235292930533]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_104 : List (List Nat) := [[w5,w0,w232,w14,w27,w39,w70],[w18,w5,w0,w3,w14,w27,w39,w70],[w18,w5,w0,w14,w27,w39,w70],[w5,w0,w3,w14,w39,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_104 : LevelN true stop_T 8 stop_d_8_104 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 429 [16695042705160305419,339541609147314354,885884235400011595,827267579646843932,13236273626189101947,12891003126889363376,1043536485907810224,16698416027733047222,12733782225409411939,827284965942851505,872679925299940219,8866544512220810059,795795160695515058,1673047109191564155,12864667657512382795,2656954721417178615,8866262783508577062,13238257398169107211,12732212372184632160,5425435115120648372,12877725698478095542,872603355405137084,13020389326305315707,4949672253638292657,12733848440940245188,12788947192488091879,17359037566865734519,5407428402561642029,2512742834070926971,2021073122491233468,827270399024368668,2052246349015987723,13221173641082534667,8866315647495680432,5407728458802798091,17650464881960557643,16074176341882137708,5425635866143029091,16099015149372507067,495154607614308679,3684844117301262469,5418757998056961759,5178923177832294367,16732077540507336627,5178898454984730033,12955494656542755632,13972454049237688121,13020270892686715703,10066877451997360434,12942214806885840056,6565834049510486563,9964178529442088927,3028156344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_105 : List (List Nat) := [[w5,w0,w3,w14,w27,w39,w52,w70],[w342,w5,w0,w3,w14,w27,w70],[w553,w5,w0,w3,w14,w27,w39,w70],[w5,w0,w3,w170,w14,w27,w70],[w5,w0,w3,w170,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_105 : LevelN true stop_T 8 stop_d_8_105 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 405 [4593587423631244979,16416885079059220447,5419435295027115187,3870196143390718795,9079177344157698830,3617317711395884004,13092908857942192930,1026618264126863493,17527081604033530681,15795094878753616658,13899193890091807707,4099083931703520306,5415337619743249138,16378393591379256094,17553680315246851509,13092627513688151165,5617592798750121525,6324100385940143152,12733849347208600335,5179007393251166128,17706381714046434747,7196607447567748205,6368210775096100809,8938532754371935294,2370508284801432760,6347174556429164776,3101628892906176744,12891438508214904606,12732215333389552500,13194277758704988338,13117631904120770173,16702569776751971232,13118470459772072628,8338198646141427362,3523969042786346971,7685006730851725543,2657060274538931114,6605191988825518776,16389077553675711275,9075645445706300066,3978749582232464228,6269212796839]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_106 : List (List Nat) := [[w776,w5,w0,w3,w27,w70],[w5,w0,w3,w215,w14,w27,w39,w70],[w123,w5,w0,w3,w14,w39,w70],[w5,w0,w3,w14,w27,w375,w70],[w171,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_106 : LevelN true stop_T 8 stop_d_8_106 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 363 [807001669358030363,1563808749560488417,1372256531029101342,11398036004045338238,17596372209370930299,6030820957223586861,14389819226333570363,5412114590742327745,13962222312498977672,8896873417065069427,9273166835889172919,3351720357448650373,9490466176681240635,5831513646102013996,18258682700181462814,12901717939298603597,3585673836670875061,17130610923997882459,868099734962454144,9634120696378383171,14097590378403439390,14417568287055960883,16103779733069809794,2025576931080928867,4121453225246320715,14448988534891421315,16779154561636555650,9821025996517362516,6331846340846766047,9456631002909105971,14044505361825887070,16740926741194222722,1034585157859114485,13597969162905793247,14343062508400406757,8480491067541665201,4464969272082847835,13961652279869497334,5902198750174338688,9277628270289929448,16777016988001402360,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_107 : List (List Nat) := [[w5,w343,w0,w3,w14,w27,w70],[w56,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w57,w14,w27,w70],[w5,w0,w3,w29,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_107 : LevelN true stop_T 8 stop_d_8_107 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 325 [13989222491384405563,13236273607949297333,12948945351834819639,4309432406076407219,7716704612433189691,8527530142231517151,9619109025097930719,16721686038048348955,4275372155193383728,13238249619431350174,7724354419134279856,16408835604819423717,16792176563799178673,15823276040007425200,14207746720009900537,8876190445317895506,1144956526655774617,16156584157721900976,9101976816463007792,4463669479139647035,2491079098719396359,16515498849872841595,13669476774167503793,16408124425526033587,2465641290515593139,12962805733899761471,15796229574105959287,1035192062407946018,16504420547498788140,10883808806768337847,3331289705349866471,4259063685384453083,805718508959479742,4259933239414317799,1035177995741804302,16505253617609131308,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_108 : List (List Nat) := [[w5,w0,w3,w14,w27,w84],[w48,w5,w0,w3,w14,w42,w70],[w5,w0,w378,w3,w14,w27,w70],[w0,w378,w3,w14,w27,w70],[w660,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_108 : LevelN true stop_T 8 stop_d_8_108 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 375 [3325027784542264891,10178086747050281851,6790287486068437477,13236273607949214648,6719232816355032967,6365138670205319198,12902490784693690421,4373243974092000812,2507153369210112811,5199445127991272347,17357500062919107208,12817868228644826669,9079186185156240564,3684844115239378373,2525995081533796818,13020155143416806898,2644213212088480292,16120777604389700171,7730215411138487217,12817446539091850463,13105388457784719287,12881339355232951805,4252380993978286307,16099074808780468830,12732151923655519831,16132278650517288881,3174577810832228183,13236273607949505221,806678056846191415,1404557813294107515,795865169963146811,8871619672034296699,2773640657200941947,3595357384289249247,12880826788217584395,11290780494097203939,9077527967973317527,5964221721735129430,1049354725060109237,11247140898195171595,8897706580718277390,16502048867734981387,8680321518385]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_109 : List (List Nat) := [[w660,w0,w3,w14,w27,w70],[w5,w0,w3,w379,w14,w27,w70],[w5,w0,w379,w14,w27,w70],[w777,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w380,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_109 : LevelN true stop_T 8 stop_d_8_109 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 327 [17977121461974408763,12686609028520437373,7484762367795967927,2186893302354574839,16437641103655022771,10539587845672615408,795865147576368626,4259917044431369083,14644347248649645166,16446648051972595259,11997010946004238512,13221264773440301023,16081707171073536432,3189323575294307431,2178473661188584260,17544628917290715330,4275118022061969757,1025487985383563150,5992254223049340795,1032526130185975108,14103319585254495556,13218843024277222322,8134552828527738044,5963018635641403355,3595875998018262316,16645583752626654027,13218598436484313264,8349429496128278128,9777509094036557303,16731879636764693278,12948628360912298929,4288468897531872189,9834589498661108494,7484767845454014431,3580563145916402492,14332721461184278711,8924290]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_110 : List (List Nat) := [[w5,w167,w0,w3,w14,w27,w42,w70],[w5,w167,w0,w3,w14,w42,w70],[w61,w5,w167,w0,w3,w14,w70],[w85,w5,w0,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_110 : LevelN true stop_T 8 stop_d_8_110 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 366 [8538247660222494387,6768951881869245939,4466009385973184540,9075945912435990495,13270719606777660582,15817349798538263997,13576065871728819163,3783876349631085363,16731914108797471534,9562467918068102192,9422307673309421754,16077889598745129475,10898135242480171111,16075455874521047268,9819104888166937207,5433556951293496964,5409690335155309342,5005714848935453483,12913141547939343938,3333298040594440996,4950101558936473218,16779055982385882248,3940899806475357616,4483729112308148191,12992467874005430756,3112322911324286540,4845456165831591992,13598760273422182430,16238621035703065413,15590296270960506288,6619125455718942129,18425832854353600427,5508992524375936109,18066954580629568184,13297781379253438333,4677047258988132389,11581722989942835389,12359019277230557195,36805911969758712]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_111 : List (List Nat) := [[w85,w5,w0,w3,w14,w42,w70],[w61,w85,w5,w0,w3,w14,w70],[w85,w5,w0,w3,w14,w77],[w18,w5,w0,w14,w27,w70],[w5,w0,w232,w14,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_111 : LevelN true stop_T 8 stop_d_8_111 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 331 [16718970087816933484,13596899564382899008,6609896743849081788,14534728396420422955,2794134208658127286,13484545904404062020,9567754449200052191,2458274195182399048,1045475864355582555,12978956374138610820,5582175748585863979,1048696659733542879,1034426826845972699,14640723774849178475,13524622016838904763,16444249397023584949,3595031987880053681,9478024097528395187,4675512554041238574,16540946337244271701,12737379648371154753,6145394776192631988,6184556657236729428,18248445780543867976,17635321309503419603,12733330975117678803,10517627082990729143,8866213395478243615,4946744713525900811,7395443074094877610,7397828993807044458,16456369317115292172,8637698411738710210,17502231030929972815,1092]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_112 : List (List Nat) := [[w123,w5,w0,w232,w14,w27,w70],[w123,w5,w0,w232,w14,w70],[w778,w5,w0,w3,w14,w27,w70],[w779,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_112 : LevelN true stop_T 8 stop_d_8_112 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 278 [13843029918056824860,14645901429636710577,5161606876763042532,11665531449914377758,17420809423778769510,2046510402493623389,4739488972455812202,16476039521473808958,2020002915040949346,4737999841622329311,16437589177475918398,4488413304399863457,16842217654497017418,12745675896913597360,9077527942740619708,10577033641143101736,4475238897084504459,2169375040978073321,13524507321262885643,7190197320401425377,13486938427758447388,14640670986153437995,3106299688245730843,3110642081224046107,12881353505250655670,16216260542345558194,12709259732497641907,3106109459528926152,12952552687937461787,13140970991027076016,2333893576]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_113 : List (List Nat) := [[w306,w5,w0,w3,w14,w27,w70],[w780,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w781,w27,w70],[w5,w0,w3,w14,w17,w77,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_113 : LevelN true stop_T 8 stop_d_8_113 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 300 [1016565238048274699,14684864114693381297,15783774306386561819,804749993828879883,13786326729463958316,7256625140020941024,12732155403928616140,13602525316205556705,7189071420494582753,12734317933289196572,3323006967217852003,2002917776588217307,14279613566175026123,16216137668963478626,4331370347370820017,12817722490736417852,16262991607676406624,7039891347584286227,12817538915397999662,7112249299531186657,12876268390062627868,14100968086680154593,16263030833361760947,3178342949794688019,12804908138404498203,16414976444373328316,16479766210726814384,12891144014836145729,16596580788320083560,4486907822136931920,16449536134725919814,5598791116723076712,77027063639054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_114 : List (List Nat) := [[w123,w5,w0,w3,w14,w17,w70],[w599,w5,w0,w3,w14,w27,w70],[w600,w5,w0,w3,w14,w27,w70],[w18,w5,w0,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_114 : LevelN true stop_T 8 stop_d_8_114 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 322 [13964083299419971100,5424102224763052483,4352319617336331468,5238746047746454474,4351951289029806686,16477057674577198166,6376517523498353357,1418888400030109927,8270627681240969495,8206111841455302586,12817559717014102497,2208588437125165335,1692815927991692001,8723044497202244262,1446061453822375739,8867057361977376183,7718129694245064990,1707393253818746335,5467684691013394801,14428954730879338721,15842274869440811793,12745498234774729697,16099043859922533809,17734643602196578274,7738527622579834001,11175750618038394731,495246966439998431,2746666868396176455,5445404061904396107,9074951928816835339,17373713379147374472,16220584495340315025,10517610245150085552,18196758802893750756,65440705981765757]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_115 : List (List Nat) := [[w18,w5,w0,w14,w42,w70],[w18,w553,w5,w0,w14,w27,w70],[w18,w5,w0,w3,w14,w77,w70],[w123,w18,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_115 : LevelN true stop_T 8 stop_d_8_115 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 362 [12817557975627330017,1737859151752270060,2118062993428051634,5190081273856224030,3004497024044177076,683968513625262047,4798549228566693345,14033692395241863604,1518172537594495250,3175814838094842654,5205581607432221713,12817600833042559204,16077364746797521681,13983337386914741895,6770794536070357184,1878533828561345628,16258309397561482270,12398034569737945413,13123003626616310362,14135689057349053613,16072859646070928450,14297420584187807107,4667106254015035050,2255012639923651659,5057050637383025849,16456685517685727054,11858528555718329957,12808386328660088951,14752864438899706630,13597748802602409025,11845671509439487100,13406730493296822956,5601829132986789309,7155646429208521772,12737337316345650340,1027314124134140484,14275930915746889286,17610282638984748609,58513]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_116 : List (List Nat) := [[w123,w18,w5,w0,w3,w14,w70],[w18,w5,w0,w14,w77,w70],[w123,w18,w5,w0,w14,w27,w70],[w123,w18,w5,w0,w14,w70],[w38,w5,w0,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_116 : LevelN true stop_T 8 stop_d_8_116 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 381 [14758802684820226282,4907813369496584385,14601870211406993375,16909906800855486122,16475382302992870080,17358031901824926404,13973056055890180157,13973055613287326890,6981809427584574624,13890431954734191098,2263860691576988848,5434268781858165241,6974468656248174879,12186641930471772662,13944797134623218298,2020724374757044449,1973058747053640718,11965578131535881338,5407710771583559214,2728930807574718122,12269109158457766346,14270812157567068774,4947884145904338081,17431822334861222118,13889602180884490621,16460279639477174465,10727326518029730976,739903448881056430,14627952933278346032,14631559328731048907,17775949463089361099,16072791501981112333,18425035779905292419,16098968646101600637,17386111022514699271,12744179156562785661,15854560407037091334,15471762261426036637,14320819946406133764,1725]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_117 : List (List Nat) := [[w38,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w42,w594,w70],[w397,w5,w0,w3,w14,w27,w42,w70],[w63,w5,w0,w3,w14,w27,w42,w70],[w63,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_117 : LevelN true stop_T 8 stop_d_8_117 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 485 [4255508674993435113,14670998731675507897,13375050398164957561,10574709054453292220,10476181534552226092,16099973397169999934,567185164285644678,17377103210343333360,9803765196251743101,8610308361510445036,17081579305860723424,16090666637188841696,9803772085209980055,484626894904224861,6631717439548076283,13383220034070110203,13815560139630621898,18089188161006287551,18426970154769299888,5498046301845953363,14042244190286183419,13617685225210105787,219184348682304763,4755713430544671216,10943466615972429744,18086615068328951294,18134672624461064159,698247040989899771,18107858920656337694,13546912324267035899,1079664325078793467,17540230935251433139,15810972585151900285,17489360685152062427,14684949601994881661,9707791416046697648,10970198830556296664,16139501110085839771,118184285915494341,17779585413621997563,2629536767788703869,14827739749481732063,14826666608467642045,13167907130014925309,13674579685479026118,14276158197206531526,9076626676749562805,16088597252484358010,13596432402481019303,9365055977318370742,9075234567643441119,13100592944395050954,914454798840757709,6641786734603783600,7124514357834112300,7497912862177943298,13836676931542060528,415880235873471989,42466832833775327,18376902066433977195,14211072557145661313,9078629581142363645,9286150267602820598,7740288664716641974,9366861261012645552,6727546054117785823,6763383373176883231,112607]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_118 : List (List Nat) := [[w5,w603,w0,w3,w14,w27,w42,w70],[w5,w0,w3,w14,w27,w42,w52,w70],[w737,w5,w0,w3,w14,w27,w42,w70],[w58,w5,w0,w3,w14,w27,w42,w70],[w58,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_118 : LevelN true stop_T 8 stop_d_8_118 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 488 [15869197117642966707,4448637999858363307,13669316646748806107,15842322895373847357,6787546654992693939,13249584825799755743,16366983421500273586,8866315757709108658,6581266877772931851,7781089219998083947,16387208919518018411,14049863882474648768,16139752292678105910,3005244394673190598,13500484562067888931,18098642795319995314,17501585947707553759,13249373723195931507,18124837297071699380,13249312162295278387,3687059598259392055,12902394229744677167,13813430346748493301,3797628963732024127,11204392593099275038,2716483265605448539,2525247305313203379,13164122132967011763,12902491513371228934,16081134971522301116,3223656757384891063,9994529075822250955,14319958891495671256,7924562498673097405,12845530574403810254,7926263547029716479,9790786675318698860,6582911608620262184,2471274754479993531,12347563806700645340,7124672326028478955,12831589622352681924,12915677063225734860,12804222713502333884,16968991493085442484,4373782261590048179,6569726456480316850,2588421069754829868,13525065233563115452,13095275483589489844,12624481400177389045,3797436855060688370,12923979883934363442,4145527330761256741,2717273916444946347,13496086543390178395,900145651222508363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_119 : List (List Nat) := [[w286,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w602,w14,w27,w42,w70],[w5,w0,w3,w602,w14,w27,w70],[w599,w5,w0,w3,w14,w27,w42,w70],[w5,w0,w3,w215,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_119 : LevelN true stop_T 8 stop_d_8_119 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 440 [12875899854361340715,1593343145673472866,12758376459816519647,12879376505752328988,1493994086270901890,16077308274966806001,9839039715943102871,5412784353911628171,12961847396609510331,1232599478217806061,13310539025527005467,14181204864107486152,3119619897836816052,8915767931127903163,13600233921542060987,7053103750321396589,13668726895941129295,15842287710968204061,12876602274006899473,12262891728010948114,1017395559920466827,7053049982609125607,13193209213845130316,13122951753697295219,15788689879391168439,1607247809912446129,14684850642559820193,8270627681439128753,3146444551910534682,13120730346128681835,12797976183058415122,18157224434207517458,8915767931128033643,14294877545541893051,3111449867052036369,2270904428073487121,6773174006489029675,4464373312184514700,12906238233540026367,13525923043242152626,9821819387284040476,12430706544031045761,4355745944529188907,16229878203084651548,14044490934483882420,33474]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_120 : List (List Nat) := [[w123,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w14,w27,w86,w42,w70],[w5,w0,w3,w14,w27,w86,w70],[w376,w5,w0,w3,w14,w27,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_120 : LevelN true stop_T 8 stop_d_8_120 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 409 [16072927119032772616,14666045754138593351,14468691769430292683,17127977401079565954,665956900243420592,9076398882007068900,21954728810249177,5022045879171276637,13068191967175531355,900151157378018815,9290287798574531048,4331522431627463486,14433049410935845608,10071940252286765186,13320729317192959664,4043551309202086726,14402472256898849963,13320622177649015478,13596622673324531530,9529209703256284045,18285372995842640812,10210162496127466621,13027747748902128603,4358904894676550796,14402388131929861256,16088084633332086200,16756517747479691667,15891123212584705520,7925712731158477769,5022045926084241624,17359277987129482075,9075797478138750077,14402454974821293996,16130833852245718461,16081872098580924023,13270998164268027271,9533713284797619085,1953569072335072270,17354585398566701023,3207340186784243069,16738956786883316920,10123520544813017154,1045956251159849736,10354558964756844843,13816963087413773467,18112228379990055750,13458418459712203611,2198961805493832584,2098301106427]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_121 : List (List Nat) := [[w376,w5,w0,w3,w14,w27,w70],[w38,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w14,w42,w594,w70],[w397,w5,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_121 : LevelN true stop_T 8 stop_d_8_121 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 350 [11808432920794151419,12959072379310151351,8696706222093266431,17907587049856965404,17601680012543036541,9849866927741348157,2180842471586032398,9850975205746652251,3333763362772737806,12434021323931289567,148063207389300920,13596382328285495499,481888115335637772,17645220989577463822,16171139875022584125,11317965821321348785,11199154291005185949,9076395719671114651,481892513225040055,15336972709298662158,7753893979040110041,43629081063877531,11169097501976608875,4751415283352824590,13985892635906150043,18157277482799985860,16112524566679690139,773017882568029911,1019466488090309663,18157277413802810267,1851753167946750875,12745271216823588831,11212832344627838457,702483045163849695,16072786379466596158,12682893083665958517,18147218416757906953,11195396376011787645,17637436547987963376,16112749149915144829,698867919705781111,18157276807268665776,11190480754231992219,2744079297206239]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_122 : List (List Nat) := [[w63,w5,w0,w3,w14,w42,w70],[w5,w603,w0,w3,w14,w42,w70],[w5,w0,w3,w14,w42,w52,w70],[w737,w5,w0,w3,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_122 : LevelN true stop_T 8 stop_d_8_122 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 449 [18266026928222441115,137323650355357663,15810902284328225643,12760587472887132379,1009624212176595734,281439154648649323,7710280549875608427,7712045591761772443,16071570301064840880,7497913298789514502,1720199676699581339,4026062477251805684,6721479467505137335,699888487577935709,484612410332375963,17778445198472544479,9076644543861706365,2788294879999662942,16310135635679785520,13577116593458295985,3223648461214407515,5416489715733574619,9377386068568224049,3611081174466810499,3522441295839835315,2453953980195201586,5414648687814107739,16623381727667756508,13484546303088767521,13384610799951805339,3004501088015194895,15142535570804044242,16839567801847373601,12750448068912687856,9076136094974800492,12879058108952457812,12765145141395307307,2174027761796063931,13384620850643722139,11239728722620612089,63677012785177091,12940387586450057183,2565681982056109234,4316664084083984398,13020437153626632418,6582973598023785252,3797047077925696363,2530217715053044915,2716269685162855198,15687359437846235934,41871062449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_123 : List (List Nat) := [[w58,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w602,w14,w42,w70],[w599,w5,w0,w3,w14,w42,w70],[w5,w0,w3,w215,w14,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_123 : LevelN true stop_T 8 stop_d_8_123 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 366 [12830362863225188460,15824483452805052860,16708111332288541138,16081209119317500189,9784764941890105319,2794116398437615724,13486858783413893554,7763198173751524130,17992393550051044220,12745781927766847085,12620988775564192185,12626679106300218914,13487077682476587811,11177791329004104626,1349878272189504476,13164270960130997745,13382928642811308802,12745945312633415862,12834716540195250875,14635768306497403691,6781773141691276721,16252102668096411615,3135270661595730609,3116081090904842635,13524558926773447438,3103481379140215010,2932608804357059041,16225095178226154427,2166768780225526193,3148784843671409083,16252103039293043387,13484877556912886449,16334803965477720763,9075282299649702592,16708316675666599757,12745945312633587780,12834716540195250875,17487790375807793963,1263226482976702333,1021098917382069784,19290124349661612]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_124 : List (List Nat) := [[w5,w0,w3,w14,w86,w42,w70],[w5,w0,w3,w14,w86,w70],[w376,w5,w0,w3,w14,w42,w70],[w376,w5,w0,w3,w14,w70],[w5,w0,w3,w307,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_124 : LevelN true stop_T 8 stop_d_8_124 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 408 [5445941859379342268,13164264203259513614,17993525239248260038,9076651933390572925,12978562990176765022,16081730510615396824,9076714637763671287,14553346528257383807,16708243695126150653,9548791735921007031,12977542283419680244,10140078370456591180,4938226645078173915,13308611329316891531,10023549285649317362,9560205824344501387,5225447172731889736,17753998000444535963,1030361001890766637,9078966438318615691,9548775311735840767,2128867618595630580,17440434874973269164,5804563813690585229,9075567882006725764,15784709538279277609,639419386252133508,17602465019735177398,11239695608760819581,13814801613433319579,12401438622432635321,2191926681332267185,13311174611956964164,5096308686452668089,12442352354591958152,11239748797869034269,9922525677917560731,13459791131971585038,17625756918805612728,13382087543792131965,12747471299254548918,2111616338676599496,15653936464363970411,16467492004583485668,10024358200826610130,4749120126626711684,9164252820794984580,10023918254457742427,13962765995440226792,9524694179553785265,8188255006]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_125 : List (List Nat) := [[w61,w5,w0,w3,w215,w14,w70],[w138,w5,w0,w3,w14,w27,w70],[w139,w5,w0,w3,w14,w27,w70],[w323,w5,w0,w3,w14,w27,w70],[w327,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_125 : LevelN true stop_T 8 stop_d_8_125 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 349 [9861491810899596776,16234275694882750945,16225109373104480945,3652912852653645441,14632731880163715883,12761053003710771425,12747896751881162977,13668673069640698643,8724591624584281521,639391064835136953,1963025082744699291,1699791506635725118,12732205806370364190,4475395003346804916,2045691133792729057,17641638439088294111,1418841015461925005,13672279626858291659,15975986515049299377,10871510122897384180,16180858222276690884,11470093040486407179,4475196278257737995,16090633795063182790,16251641632661950214,5407448881593971121,1432633692316022283,17421678879145073534,14280334841429618829,13597178487262787851,12732166192643289569,15783833429607494577,2164872472376888331,2169360703347647199,16270445785607615670,13020100809360191923,6781152287793137120,12805389382263751862,7124425634359599548,12859148143302749693,103009473309663713,12732205808769514556,6781238012560498868,437544529203702]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_126 : List (List Nat) := [[w123,w5,w0,w3,w14,w266,w70],[w5,w0,w3,w14,w27,w225,w70],[w5,w633,w0,w3,w14,w27,w70],[w782,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_126 : LevelN true stop_T 8 stop_d_8_126 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 377 [9423911861587986920,14755112814125788174,8421635348425651388,4353864694648522339,14173365622183019462,6037704662661776572,7397758927838208966,14106509636022844586,9290277216351810506,14448330532279827534,2166439008357876418,14487583656608538139,16260648819644526067,4254527816168423857,14044699997015587900,2067400492267594172,15788453828431321950,1982394990843145243,12142479648755992603,12747172779716900328,8265994013995480247,2035177816218432735,7185012780690709674,13149585267246556875,15811495195072753085,7117407518637908406,7257317133072950828,7383401632632825614,8199544952245151351,13334720632889702006,17337112075728145299,13392435066796847501,1986573263542098833,16797462102910344633,195037323605940085,8871641627483384699,1035940577301437610,14116100333204711979,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_127 : List (List Nat) := [[w5,w0,w783,w3,w14,w27,w70],[w5,w0,w3,w738,w14,w27,w70],[w784,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w744,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_127 : LevelN true stop_T 8 stop_d_8_127 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 356 [13155268043661343499,7425040998054212279,13236273811506732062,6969168738187965104,14656537327195021494,15809828663231375051,15812615162103008219,13176232569568221963,8120191847240182887,13194608110190966375,12809053227005184880,10441197842095977655,12257705691534004918,3126537069210493212,1282021426452107953,15811594891888615793,1950581034211548337,7117424011439575473,14043933068971042348,8895655521967410801,14631758373091258599,2173864761040073192,8624928878153859559,16750831137718171112,13310585200774002620,7392279002062743154,1038768797398512104,16746137592549219975,1047289805310227634,9686317883347070134,10212055954243880510,9423830936065329371,1792255106796931099,34692]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_128 : List (List Nat) := [[w286,w123,w5,w0,w3,w14,w70],[w5,w0,w3,w14,w785,w27,w70],[w786,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w580,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_128 : LevelN true stop_T 8 stop_d_8_128 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 398 [9347269966732308712,11657103763589678762,1070527032865367402,4723704710488572392,13295110001590319592,11666773505944629485,12253251202340260454,16765325443682933862,12820273383483426743,4340938076668020594,3133303760134908476,1025759945911684295,4331472303889857595,14644711188898200746,12401835492625813052,14035253465574022187,4356044184384991667,4331352596162586535,1962492615313800411,4292184690785926204,16071549064622021833,1986870063723877656,12747751683991040441,14524593874338913181,11058476146656030364,14351699889082460444,4331472303883871180,12234524594748586,4356044327965425707,16518144235140851623,8267407917196455409,12954901456448064267,6158643607819641287,8577962522837108055,4380610716818524988,2029921786723515515,3193532812754085148,13971585997723095477,1971929882105728435,68520652853957]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_129 : List (List Nat) := [[w5,w0,w3,w14,w619,w27,w70],[w5,w0,w3,w14,w27,w787,w70],[w5,w788,w0,w3,w14,w27,w70],[w789,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_129 : LevelN true stop_T 8 stop_d_8_129 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 314 [10614405847527963515,14029778327172268769,1347105957122818529,3115429974559636510,1683802982111190139,3176284669245070350,4329188619134442673,1275041220989435099,14755960496390848812,9756611789336000444,1792217769711320094,7838281486882774662,12746246547208434630,9833440973186450371,14749539247966972076,14473305625261411011,3207043320168110978,801091025607819976,4514380735693566945,14633233887454182155,12880772950747034337,13146444853143101873,1954025276269399725,13405915044973240762,12278468138969734048,1049559970848291494,3174505346808721723,1792324595066022939,12190279685415571096,16806900812778900633,5407448881614152102,9084853062511670795,731933728283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_130 : List (List Nat) := [[w5,w0,w324,w3,w14,w27,w70],[w5,w0,w670,w14,w27,w70],[w5,w0,w3,w14,w27,w790,w70],[w5,w0,w3,w14,w101,w70],[w5,w0,w14,w101,w70],[w425,w123,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_130 : LevelN true stop_T 8 stop_d_8_130 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 372 [11581300073100926805,13122956180147190027,1963025049118401716,2067555014038249909,12880773985085410094,13668620245835891121,3193827179214277536,4491744383246146389,7053114071550004235,1892821071362541023,4662926881125702430,13105979652081130404,13021226738301691361,7667767490140380688,2169505430867183209,9683777938359628264,14631663802571954974,12804509711095411681,16725836310751920573,17500824451567878854,3809840448622446268,13382086455183586378,15320522393072977593,15614501947440673857,2182139780148083121,17128482267069712351,12433220910429668416,7124445315701033092,5617524611842256383,1792340627717152600,15100002309405511162,1720125593522569647,1792183696027144665,16077155906970579422,10228282642265927720,17906786123775061810,12345969564613212186,13068301724588255455,12920264063830666575,5493296689990054957,2201580580131889034,6811739376763283679,16212429988252330843,16774868412782219053,13962766033249547697,13873302562017031601,1662914666484161]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_131 : List (List Nat) := [[w205,w123,w5,w0,w3,w14,w70],[w171,w123,w5,w0,w3,w14,w70],[w5,w0,w3,w582,w14,w70],[w376,w123,w5,w0,w3,w14,w70],[w784,w123,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_131 : LevelN true stop_T 8 stop_d_8_131 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 326 [16117069914069700088,5743597054895044904,2945269004180709165,5559939127496802236,9965406167429328820,2945215917938583775,13455266629615857284,17500483336189899477,2201632255382419277,2025594381684943707,2024506514360281947,6594798758001626396,6563765494585684703,15483109829097089115,14245947413692695995,16106482346121806785,10315740612265935191,17848855133075357534,16720770423308809037,868137591539474001,17777315112354061340,9512814014226956349,2180279378793761566,9850975205746651624,12747680150383264814,17715811695794073229,10229323694245348237,16139532782315854611,4331522419389217750,16105779225160268828,16747495617271399623,9515700468384170448,12347513976843176814,10020026158328077227,12996014418130836508,16437726003901613493,2021738726142082546,5355037365702344938,1792303040385950154,16195762996361535108,11664536237580085425,35610888623496222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_132 : List (List Nat) := [[w791,w123,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_132 : LevelN true stop_T 8 stop_d_8_132 := levelStep_fast (nl := 1875) (nx := stop_x_7) (decHints stop_P 77 [4351665671386196136,4354070192334626620,7173665500181062972,10229992655337612230,14174491212799141905,7397367768069487820,7839302727313858186,9118283372478112710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15)))) ++ ((((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19)) ++ ((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ stop_d_8_23))) ++ (((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)) ++ ((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)))))) ++ (((((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ stop_d_8_36)) ++ ((stop_d_8_37 ++ stop_d_8_38) ++ (stop_d_8_39 ++ stop_d_8_40))) ++ (((stop_d_8_41 ++ stop_d_8_42) ++ (stop_d_8_43 ++ stop_d_8_44)) ++ ((stop_d_8_45 ++ stop_d_8_46) ++ (stop_d_8_47 ++ stop_d_8_48)))) ++ ((((stop_d_8_49 ++ stop_d_8_50) ++ (stop_d_8_51 ++ stop_d_8_52)) ++ ((stop_d_8_53 ++ stop_d_8_54) ++ (stop_d_8_55 ++ stop_d_8_56))) ++ (((stop_d_8_57 ++ stop_d_8_58) ++ (stop_d_8_59 ++ stop_d_8_60)) ++ ((stop_d_8_61 ++ stop_d_8_62) ++ (stop_d_8_63 ++ (stop_d_8_64 ++ stop_d_8_65))))))) ++ ((((((stop_d_8_66 ++ stop_d_8_67) ++ (stop_d_8_68 ++ stop_d_8_69)) ++ ((stop_d_8_70 ++ stop_d_8_71) ++ (stop_d_8_72 ++ stop_d_8_73))) ++ (((stop_d_8_74 ++ stop_d_8_75) ++ (stop_d_8_76 ++ stop_d_8_77)) ++ ((stop_d_8_78 ++ stop_d_8_79) ++ (stop_d_8_80 ++ stop_d_8_81)))) ++ ((((stop_d_8_82 ++ stop_d_8_83) ++ (stop_d_8_84 ++ stop_d_8_85)) ++ ((stop_d_8_86 ++ stop_d_8_87) ++ (stop_d_8_88 ++ stop_d_8_89))) ++ (((stop_d_8_90 ++ stop_d_8_91) ++ (stop_d_8_92 ++ stop_d_8_93)) ++ ((stop_d_8_94 ++ stop_d_8_95) ++ (stop_d_8_96 ++ (stop_d_8_97 ++ stop_d_8_98)))))) ++ (((((stop_d_8_99 ++ stop_d_8_100) ++ (stop_d_8_101 ++ stop_d_8_102)) ++ ((stop_d_8_103 ++ stop_d_8_104) ++ (stop_d_8_105 ++ stop_d_8_106))) ++ (((stop_d_8_107 ++ stop_d_8_108) ++ (stop_d_8_109 ++ stop_d_8_110)) ++ ((stop_d_8_111 ++ stop_d_8_112) ++ (stop_d_8_113 ++ (stop_d_8_114 ++ stop_d_8_115))))) ++ ((((stop_d_8_116 ++ stop_d_8_117) ++ (stop_d_8_118 ++ stop_d_8_119)) ++ ((stop_d_8_120 ++ stop_d_8_121) ++ (stop_d_8_122 ++ stop_d_8_123))) ++ (((stop_d_8_124 ++ stop_d_8_125) ++ (stop_d_8_126 ++ stop_d_8_127)) ++ ((stop_d_8_128 ++ stop_d_8_129) ++ (stop_d_8_130 ++ (stop_d_8_131 ++ stop_d_8_132))))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 stop_l_8_36)) (LevelN_append (LevelN_append stop_l_8_37 stop_l_8_38) (LevelN_append stop_l_8_39 stop_l_8_40))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_41 stop_l_8_42) (LevelN_append stop_l_8_43 stop_l_8_44)) (LevelN_append (LevelN_append stop_l_8_45 stop_l_8_46) (LevelN_append stop_l_8_47 stop_l_8_48)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_49 stop_l_8_50) (LevelN_append stop_l_8_51 stop_l_8_52)) (LevelN_append (LevelN_append stop_l_8_53 stop_l_8_54) (LevelN_append stop_l_8_55 stop_l_8_56))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_57 stop_l_8_58) (LevelN_append stop_l_8_59 stop_l_8_60)) (LevelN_append (LevelN_append stop_l_8_61 stop_l_8_62) (LevelN_append stop_l_8_63 (LevelN_append stop_l_8_64 stop_l_8_65))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_66 stop_l_8_67) (LevelN_append stop_l_8_68 stop_l_8_69)) (LevelN_append (LevelN_append stop_l_8_70 stop_l_8_71) (LevelN_append stop_l_8_72 stop_l_8_73))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_74 stop_l_8_75) (LevelN_append stop_l_8_76 stop_l_8_77)) (LevelN_append (LevelN_append stop_l_8_78 stop_l_8_79) (LevelN_append stop_l_8_80 stop_l_8_81)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_82 stop_l_8_83) (LevelN_append stop_l_8_84 stop_l_8_85)) (LevelN_append (LevelN_append stop_l_8_86 stop_l_8_87) (LevelN_append stop_l_8_88 stop_l_8_89))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_90 stop_l_8_91) (LevelN_append stop_l_8_92 stop_l_8_93)) (LevelN_append (LevelN_append stop_l_8_94 stop_l_8_95) (LevelN_append stop_l_8_96 (LevelN_append stop_l_8_97 stop_l_8_98)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_99 stop_l_8_100) (LevelN_append stop_l_8_101 stop_l_8_102)) (LevelN_append (LevelN_append stop_l_8_103 stop_l_8_104) (LevelN_append stop_l_8_105 stop_l_8_106))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_107 stop_l_8_108) (LevelN_append stop_l_8_109 stop_l_8_110)) (LevelN_append (LevelN_append stop_l_8_111 stop_l_8_112) (LevelN_append stop_l_8_113 (LevelN_append stop_l_8_114 stop_l_8_115))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_116 stop_l_8_117) (LevelN_append stop_l_8_118 stop_l_8_119)) (LevelN_append (LevelN_append stop_l_8_120 stop_l_8_121) (LevelN_append stop_l_8_122 stop_l_8_123))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_124 stop_l_8_125) (LevelN_append stop_l_8_126 stop_l_8_127)) (LevelN_append (LevelN_append stop_l_8_128 stop_l_8_129) (LevelN_append stop_l_8_130 (LevelN_append stop_l_8_131 stop_l_8_132))))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 618 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w28,w5,w0,w3,w14,w27,w70],[w5,w0,w2,w3,w14,w27,w70],[w19,w5,w0,w3,w14,w27,w70],[w8,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 401 [12951422219901156155,13599940566315911923,4321190312034808035,16410467109276957659,12794510297050362560,833210983759516387,4268073600611751865,8885104836318837599,10364457829133912955,827267265486844675,14192336915968276453,15344713225431100987,17694441675371378191,10305916069725822902,6120514069787017462,6986123500356694351,12948252543903808315,1097531354575218419,13600430386927326136,17793809508837840380,16111900963394090095,2157710820117442577,16091675867516886833,13330012848548345361,9294041908187626159,3193832552772263899,16069439363074420863,3611308703516520737,6986527639705876495,14624689989026183183,2440811350123411471,16093044786804225370,17676362712811961633,2160013617205919684,13777388609195520019,13800420936435757490,17401868936196082675,6178830615012964856,13777038901656077612,4254199313138512819,1449589438241892857,4908346633153036767,16077385928369511929,5184683992438519361,4746577657833173936,17563266551138612155,4746518284637380459,558188097142332927,5899524129272232127,5899524155256034565,17689951637468042999,16124326980506214225,14636200761520012625,16410185634428346171,4320392350027461040,13668675215765224411,3331348376623169763,16079572460347043999,12731878122884821857,4268940919289536311,12733848463250726814,3645133911190124464,5816311727127159263,126]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w5,w0,w3,w13,w14,w27,w70],[w4,w5,w0,w3,w14,w27,w70],[w15,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w23,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 397 [2746621411071075824,1999319975272062667,468108699799789041,14684838835165333023,18212340293266665951,17614104824611201011,8583281543540070173,2159882700536181215,13672722546992488359,17057277137018879164,584895023300970992,9358228313498721776,1134794945982897650,8655338883908010463,10961190304768344772,1448894500189443615,18267127050099619359,17878714071873480733,4259544544092131807,12761814651981164491,16130649844593794545,13060289357491860881,16097539367475859357,3899547545370598033,1066058921752682975,2160762308492074489,14924446840166087129,17784656697821883573,4560490504896057724,5161652199692929013,13376217760343399924,14921902273130067436,14564066421255012121,1016663555432374084,8870956544652981175,3240070680170770747,18282128620095765681,1439603170075425565,18026909622163339227,4746675875347004189,12806299973841852337,17991026251401993713,14959476890232527645,15789047549936118268,13813067253499763483,16076567594042856439,9159705346998120641,1567779422047313403,8943576881743498010,10096491192980191003,10307521416911773610,2157701276599852533,6872970983368432523,4340586162131049975,16266933543062347167,5407430199868502962,13033906332422419979,1950547581515641276,2007371899840090591,2157714267394137870,17733797833949846333,26210097084255517]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w16,w5,w0,w3,w14,w27,w70],[w24,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w65,w70],[w30,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 393 [2157753871808535323,2158264229467119485,12474391641618848669,2007231163655724571,13898598492441137631,13184794912596607410,13677958932417351865,2159824113908178833,2169343167280833021,13601068514928184075,1981040547898004449,16275836299848572702,8133981284211647427,13191570480938580795,16102305866338472887,8561870300592673665,2159350805711413211,3218633233712951198,5761783684610892487,16075515589932883455,2160762312055455073,15933155908999147993,18294149237714857755,16116973621282463650,17804906021238206705,8895719629521628957,912677814366695903,16095616516067367793,12799651382691829489,11741367032031419256,8861661161129160399,4752812593576276063,6889132989327668863,17432797410931580407,17909955759011774237,17428911994875928349,16073397578948887039,3311274783633437186,3311190274496977744,206949529595588464,3312550370389011961,18303437920804282304,15842257411269386049,16126055393765954271,3543766332371366418,13047736846760809183,3312136801571697133,16113349472378887041,1359955907050584594,16082032933275024828,3210805812103347474,17127509199076324040,17956465182269979536,3310369561360129831,3313100786836699474,2512852658750561122,10533349825689025976,12839193140383220424,2159767431197321465,17428665420434241996,16072259513642708411,16137010927431974178,3310764609751609394,5993712682332774195,3312171984417382280,13671295554664919171,3312538327234850301,3312552775562222531,16711167171555]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w275,w5,w0,w3,w14,w27,w70],[w230,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w34,w14,w27,w70],[w60,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 398 [4818574721718488620,4818584094538842001,16098994251660251026,3311345152031830850,10899519669551347796,14430341539803243231,10685076286818678098,16135867473892080591,17573829272351510497,16092845346206811181,14136228258134710850,4818803420143955077,3312403221045239630,3185502855722360597,3311644220952076078,17821552121479350373,4879011351325803821,5971690839994458059,10961196699985718780,17321653183213546996,2751120691563572765,18282439850481344283,16102108053953795629,5965091232749945122,2158426358191949557,15707042353028386567,9363510356300779999,3310929412391563743,6144464798546275460,3312580242251014879,16124626042348144054,17939576736280694114,2823185501414950701,9543935988438933036,17410675346490752556,17055538469839518505,18392532850293530400,13290930783987398445,3314352317817139483,7124488538740441042,17560576101744503992,17454609765586933549,8355228935259928365,14644522687477269563,1066040212082319150,589407995103227378,17441018251652829617,2702968227477959367,8659844682860626655,10965693908690682564,16101478357393977787,13583665408240798338,16410697990100873699,12820816384086257137,17560013997852572851,12867592533525076269,12881335900734075107,17432505845452520275,2158203961462163997,1066038393175203839,12939650275199601467,14662364461486785507,7983572818356002574,6144129336381780277]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w5,w80,w0,w3,w14,w27,w70],[w5,w80,w0,w3,w27,w70],[w5,w0,w3,w14,w238,w27,w70],[w169,w5,w0,w3,w14,w27,w70],[w169,w5,w0,w3,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 349 [8731903218014948923,8205295616414129723,2157714268142791925,3670960847202491388,1954091587943269087,16409026729802939150,15797388540573367472,16410467109342207803,16085515724751352512,12804212791349328242,6790224470190830003,3310634540094005013,17401507496968788953,1886431071715719469,16101110696920961361,5886456618529436578,1292783444001962830,206938119192605151,16135899516342840817,6790102424400149106,3539664577763663669,4175240630862586591,1984449107001991483,3310711834643980078,13358485003654002195,3311238312944024339,4274960837086223257,12745675891996418485,1981050172919714236,16072814749390945038,2002463500612516770,15721492470500694828,3310675409986591829,1958487364610482170,13596846325780099807,13596896911924597169,1966716178570273212,1957969814028540686,16264590741531124661,3665701595665866226,12804773543131866466,1276176421792833971,16220579243530313499,16264383775379239351,1963096311268776784,4268034957237762875,1962192003323869979,16102371914386447163,3689256511511663521,3312312722236092901,352711345937789323]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w132,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w39,w70],[w48,w5,w0,w3,w14,w27,w70],[w5,w167,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 389 [1287882927116065783,13596664262275494071,16410186614645140976,12889158865757395825,14207836146305446078,8426920152161710258,9736203406807876063,16090079101805961695,6576063920256972034,4302958487381880309,4255368639119856351,3311185601575467803,17670809659352238892,3310551562332490797,1712176321951620956,1968555840637471509,16112804098604195659,14131718867146488514,17974392860304032223,16090037635622449031,3313456214732289265,16083057802934398924,13502600411310063298,17560574188472184307,12948892041539991853,3376357349355433460,18171445257155872827,15788826380984077131,16126036688195739611,16085926785961554898,17128828615276033234,13022108703704407857,15194918316585907377,4313282185598414328,10075360760120159963,1025638937436276780,15847373176422912735,16411067423384091406,17560013997852572848,3179044199758237229,2174663829834447660,18046450526333115963,5903576656059544204,1070497912408225160,12746233934922046267,18283972061765351351,2223468169540611629,3310396093432027269,6786348171743148862,8205351691397291835,9777509094074752507,13034200531142902495,16347923908205460659,12803984140373451704,4313106618699198899,14101559542869058271,3179043516625576882,17905040261431704382,16009725259479498285,35514808362606124]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w85,w5,w0,w3,w14,w27,w70],[w5,w0,w232,w14,w27,w70],[w5,w0,w3,w14,w17,w27,w70],[w18,w5,w0,w3,w14,w27,w70],[w18,w5,w0,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 402 [1021285476900101109,17711330786001444020,9359917452904233773,12884157300355425755,2161093693733581507,207025724979201162,4274956058887400956,3311618225830343604,3327099287094246220,17162646485608480964,2174129410227036895,17495709594951929032,17303356963482771245,8192530540054443037,4969496650678400079,2219085142084633311,8481086355815345655,4934613647579340667,8641478541223643916,16088249524731098907,13110786996395328498,17055325654533414384,17500757370687320497,16153838464540008886,3311357675147113183,16266318916062464982,5407573205099590578,12804838461035034123,1994755088466427068,15788242905631281375,17419274345940717083,1953203358610992941,2085974889931419126,4255360146425647823,17055620743796617441,2139736686385552145,17848067419124200159,17360452635817091613,11465246256849210233,18375495247532765627,16088252247164556077,8920460079252946530,1232609611328113611,4934698309724069755,17500793311226415884,17057699280757734911,13339399329619561376,10516384590448368401,278994744569365471,8174293570534076788,13240356533783589233,17806702900575850359,17951246057418710929,1953294926031226157,12085725688656426935,17417420259095965898,16095933214941765521,1795]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w5,w0,w3,w14,w27,w42,w70],[w5,w0,w3,w14,w42,w70],[w61,w5,w0,w3,w14,w70],[w553,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w27,w266,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 380 [14676097311048596831,16073830790453567435,16130505379370874353,279082705658690354,9200922207358828025,1526154041829113335,5273136737595613064,16073727698669854667,15194880003078485938,279183436339346866,4464618503927624638,16078200250319190785,16082015543220538338,13597754569633153010,4466921082784238476,5854103456848796465,1953984854571741617,15837994248626967519,1432005309562205198,1431912146750488057,16091957350474268155,13744928663015388241,17794248868102009068,16136747101309620541,12786527775832797219,17339667579797369324,7795159977178524205,17520092313562457055,18315563870646649405,13596628615266512587,16074793885901724412,2584806800752580131,4465921422326382072,2584906601424935858,16092801786445801212,16073729828744641121,12858585662196938737,17372533166705603052,9862370776137571117,9354607502449242847,1029496784847884097,16340102438729081915,9530093016534146880,4466466779451735476,18207862857608837298,14629976360848024861,16091693489079814926,12818023349660453938,16107323153349038572,4463890429435729362,1742379356971256592,5899672565267480971,12817733406013919415,16081821977902428653,1401428210703269667,17127719015219665694,793546072725369265,17127712592553036936,13596615475583562160,2223403900271008529,13668908783490751259,16076482043804758461,122075209913185075]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w286,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w215,w14,w27,w70],[w253,w5,w0,w3,w14,w27,w70],[w5,w0,w3,w14,w77,w70],[w123,w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 417 [11393534500491667447,8517396939658182134,3737825724202922719,1954240953752674167,17738696830012487643,17400597232846869309,1953291331536801548,9679043872796369375,3312142145854844408,2223501351656823610,15812449571349235835,10022779583810756571,1045317862960074459,2440768701892320027,8185287382981233146,16085929047724831199,9735405234080939059,1288813252716466911,13101883858120676795,9750770060786589555,4380614728269550303,8209831188007629791,2584909221991619355,14823684127902791703,14823742475666144755,12962135669710438834,1946749043719004865,2611508211077078798,17373510546660986395,1021415288750158909,12745666624034167579,1537977826731471565,3665861024883284766,2169417469936938126,4473167009039275192,10244593128658640428,14419950254963030773,5556871026803778015,2174146650035184095,6747200749088288244,16081839967869611509,17635865191581172210,4466934990573084733,16339602290155445076,16105661385622678961,4255480684682840354,16774646066811105512,9814433808458530288,5966620668920444955,9358275263613182431,2025665584885800445,16130716485603409871,9430328587107286834,15824573722335204443,3232418353181286158,3476202889824564254,15816991471291466719,4463328578994290100,16342927230229273379,3173136911794]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w123,w5,w0,w3,w14,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 618) (nx := stop_x_8) (decHints stop_P 55 [16106429467454817247,12987812069826136387,4890781943488783327,16132489754051292301,5666055994236755281,17645630406042239455,5028319510460673821,3218998365541031765,16090502609876415518,103544954680323]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4))) ++ ((stop_d_9_5 ++ stop_d_9_6) ++ (stop_d_9_7 ++ (stop_d_9_8 ++ stop_d_9_9))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4))) (LevelN_append (LevelN_append stop_l_9_5 stop_l_9_6) (LevelN_append stop_l_9_7 (LevelN_append stop_l_9_8 stop_l_9_9))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 41 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w5,w0,w3,w14,w27,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 41) (nx := stop_x_9) (decHints stop_P 68 [12667491011489624399,17847528904106645750,14091723471174228917,14683130408202597058,17694441675378979679,13862040023372651446,14629657996643857090,14634149433199489615,15813531110076477403,17492760918162338671,7999785756502514675,15]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12297831954643979264
def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [5, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 34) (p2 := 42) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128891__k13

theorem PEqualNP.Outside.V_meta_128891__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297831954643979264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297831954643979264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128891__k13.upper, PEqualNP.Outside.V_meta_128891__k13.lower⟩
