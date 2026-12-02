import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130311__k13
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
def w9 : Nat := 47851476196393130
def w10 : Nat := 363108260549100810
def w11 : Nat := 940140767623253260
def w12 : Nat := 1083695196212432650
def w13 : Nat := 18374966859414961920
def w14 : Nat := 18085043209519168250
def w15 : Nat := 18442521884633399280
def w16 : Nat := 360293467831665920
def w17 : Nat := 18082228416801733360
def w18 : Nat := 18370463191067066096
def w19 : Nat := 1084821113299406606
def w20 : Nat := 17506321826814554866
def w21 : Nat := 18422818335611355050
def w22 : Nat := 17505758868271067888
def w23 : Nat := 17362204439681888498
def w24 : Nat := 15924971278159633664
def w25 : Nat := 723401728380766730
def w26 : Nat := 2459565876494606882
def w27 : Nat := 18229723555195321596
def w28 : Nat := 3684563667122271010
def w29 : Nat := 1080880403494997760
def w30 : Nat := 6124988953138320640
def w31 : Nat := 17207390840222969548
def w32 : Nat := 4957412933946328268
def w33 : Nat := 18432388630850633676
def w34 : Nat := 5832250510525092080
def w35 : Nat := 6172840429334713770
def w36 : Nat := 12249977906276641280
def w37 : Nat := 1084258154755919628
def w38 : Nat := 14738254668489084040
def w39 : Nat := 17339123139398922400
def w40 : Nat := 15982393049595305420
def w41 : Nat := 6144129543616877892
def w42 : Nat := 18398611118241414996
def w43 : Nat := 12322036599842974464
def w44 : Nat := 18350759642045021866
def w45 : Nat := 191968863329059498
def w46 : Nat := 795460421947099914
def w47 : Nat := 18374403900871474942
def w48 : Nat := 1012762419733073422
def w49 : Nat := 17149969068787297792
def w50 : Nat := 18441958926089912302
def w51 : Nat := 66992066674950382
def w52 : Nat := 14902075604643794638
def w53 : Nat := 144680345676153346
def w54 : Nat := 14178673876263027908
def w55 : Nat := 720586935663331840
def w56 : Nat := 18377781652132396810
def w57 : Nat := 2814792717434890
def w58 : Nat := 14766965554206919918
def w59 : Nat := 12153149036796881064
def w60 : Nat := 6076574518398440532
def w61 : Nat := 18158790778715962368
def w62 : Nat := 18445899635894321148
def w63 : Nat := 70932776479359228
def w64 : Nat := 216176080698999552
def w65 : Nat := 12288259087233755784
def w66 : Nat := 14754017507706719424
def w67 : Nat := 12658122850304700330
def w68 : Nat := 9847833801217706154
def w69 : Nat := 14973571339666640844
def w70 : Nat := 3674993371882992384
def w71 : Nat := 16204198715729174752
def w72 : Nat := 15914838024376868060
def w73 : Nat := 11574427654092267680
def w74 : Nat := 5787213827046133840
def w75 : Nat := 5497853135693827148
def w76 : Nat := 9838263505978427528
def w77 : Nat := 3617008641903833650
def w78 : Nat := 18182435037542415444
def w79 : Nat := 913681716079365294
def w80 : Nat := 18420003542893920160
def w81 : Nat := 868082074056920076
def w82 : Nat := 14719114078010526788
def w83 : Nat := 17364456273855836410
def w84 : Nat := 12295014589755599520
def w85 : Nat := 12252792698994076170
def w86 : Nat := 67555025218437360
def w87 : Nat := 18384537154654240546
def w88 : Nat := 176609055252640
def w89 : Nat := 1085099281151364108
def w90 : Nat := 71776995251257548
def w91 : Nat := 12297652773417781770
def w92 : Nat := 264913582878960
def w93 : Nat := 4340410370284600380
def w94 : Nat := 18446462603027742720
def w95 : Nat := 18446475848706886668
def w96 : Nat := 18446727516610621680
def w97 : Nat := 18446687779573189836
def w98 : Nat := 14757183328101338124
def w99 : Nat := 18446674533894045888
def w100 : Nat := 18388477864458649392
def w101 : Nat := 17361588498421825728
def w102 : Nat := 14757382013288497344
def w103 : Nat := 13245679143948
def w104 : Nat := 225176545447116
def w105 : Nat := 17072280789786094828
def w106 : Nat := 3038287259199220266
def w107 : Nat := 6147507294877799760
def w108 : Nat := 12297266423929547432
def w109 : Nat := 11577242446809702570
def w110 : Nat := 6845575888801652480
def w111 : Nat := 18014673391583296000
def w112 : Nat := 70369817935872250
def w113 : Nat := 17721934948970067440
def w114 : Nat := 11596945995831746800
def w115 : Nat := 18062524867779689130
def w116 : Nat := 768438411859724970
def w117 : Nat := 17294086455919964160
def w118 : Nat := 47850746051952640
def w119 : Nat := 18446639212082995360
def w120 : Nat := 281406257299440
def w121 : Nat := 48115702584504570
def w122 : Nat := 18429010879589711808
def w123 : Nat := 18446742978492890880
def w124 : Nat := 18422817605466914560
def w125 : Nat := 12297641735351828480
def w126 : Nat := 71776119077928960
def w127 : Nat := 12297828652328593920
def w128 : Nat := 18398611856975790080
def w129 : Nat := 11822129413226538
def w130 : Nat := 17316604797659443280
def w131 : Nat := 18398612587120230570
def w132 : Nat := 17361640793943634000
def w133 : Nat := 17361641524088074490
def w134 : Nat := 18374967589559402410
def w135 : Nat := 187647121205930
def w136 : Nat := 17361475910149102170
def w137 : Nat := 12249978636421081770
def w138 : Nat := 18446743665687658400
def w139 : Nat := 281062659915680
def w140 : Nat := 12297818344407081120
def w141 : Nat := 71776806272696480
def w142 : Nat := 18401706982208700160
def w143 : Nat := 6872211557990727680
def w144 : Nat := 18085032171453214960
def w145 : Nat := 6872316011595390720
def w146 : Nat := 11601167776886005920
def w147 : Nat := 18374967890207113200
def w148 : Nat := 18446463333172183210
def w149 : Nat := 730144440490
def w150 : Nat := 45300909867069680
def w151 : Nat := 17364192047467724970
def w152 : Nat := 2815479912202410
def w153 : Nat := 723578337436019370
def w154 : Nat := 18442520853841248000
def w155 : Nat := 47850789001625610
def w156 : Nat := 18397485888349208560
def w157 : Nat := 6147694899049332720
def w158 : Nat := 18374967546609729440
def w159 : Nat := 17361652519204354810
def w160 : Nat := 11038065953290
def w161 : Nat := 17361464872083148880
def w162 : Nat := 187604171532960
def w163 : Nat := 18442334280461866320
def w164 : Nat := 18442240478376099840
def w165 : Nat := 18446650207199275680
def w166 : Nat := 17294087486712115440
def w167 : Nat := 3002396888967850
def w168 : Nat := 12297641778301501450
def w169 : Nat := 18377782339327164330
def w170 : Nat := 12295013902560832000
def w171 : Nat := 1085350949055099120
def w172 : Nat := 18422817648416587530
def w173 : Nat := 12249978593471408800
def w174 : Nat := 11574438692158220970
def w175 : Nat := 18446473641093696010
def w176 : Nat := 17723071912712929280
def w177 : Nat := 45036683478958240
def w178 : Nat := 17361376567555522560
def w179 : Nat := 5787390436101386480
def w180 : Nat := 1085086035472220160
def w181 : Nat := 17361640450346250240
def w182 : Nat := 1030792151280
def w183 : Nat := 12320347724212513530
def w184 : Nat := 11024980115648977152
def w185 : Nat := 13474975696904305408
def w186 : Nat := 7378697629483820646
def w187 : Nat := 13527405908887011328
def w188 : Nat := 13474770088229863424
def w189 : Nat := 15986934255957377024
def w190 : Nat := 38281180957114504
def w191 : Nat := 6148914326164296960
def w192 : Nat := 14757170082422194176
def w193 : Nat := 17361641479251984512
def w194 : Nat := 1268138228865127680
def w195 : Nat := 18446744069414584320
def w196 : Nat := 1268139177766551688
def w197 : Nat := 17216886076613765802
def w198 : Nat := 17363893311278416008
def w199 : Nat := 18374399485375589034
def w200 : Nat := 1085102532188962560
def w201 : Nat := 361700844062987520
def w202 : Nat := 17361641479790960800
def w203 : Nat := 17361641477104468096
def w204 : Nat := 6187195505689755784
def w205 : Nat := 38281182388770184
def w206 : Nat := 17361641479790960880
def w207 : Nat := 17361641480329887744
def w208 : Nat := 14766740961777025194
def w209 : Nat := 17361641477106565280
def w210 : Nat := 17940362861956597896
def w211 : Nat := 18230273301612986538
def w212 : Nat := 17361641480331985056
def w213 : Nat := 1085102528955154176
def w214 : Nat := 3684788551609941930
def w215 : Nat := 17361641477108662464
def w216 : Nat := 1287279476182876296
def w217 : Nat := 6144129251559101696
def w218 : Nat := 17362204473235210410
def w219 : Nat := 13527686284352159488
def w220 : Nat := 18413248040372076424
def w221 : Nat := 1083132241703927688
def w222 : Nat := 18085043208171727530
def w223 : Nat := 18229710308707663872
def w224 : Nat := 14757394382794312704
def w225 : Nat := 8608480565726806016
def w226 : Nat := 17178604895656651298
def w227 : Nat := 6187195507121411464
def w228 : Nat := 18446744071705233544
def w229 : Nat := 8608480056630015744
def w230 : Nat := 17216698429492559872
def w231 : Nat := 6187194923005859072
def w232 : Nat := 3727853492912258816
def w233 : Nat := 18408462888466382848
def w234 : Nat := 6148914689804861440
def w235 : Nat := 3689573990428311552
def w236 : Nat := 1229857632023565568
def w237 : Nat := 1229857996809437184
def w238 : Nat := 17361641477096079360
def w239 : Nat := 15987027714445759744
def w240 : Nat := 18446744072277895850
def w241 : Nat := 18446744069423497352
def w242 : Nat := 6148914324732641280
def w243 : Nat := 1431655680
def w244 : Nat := 18446744072850505728
def w245 : Nat := 4042322160
def w246 : Nat := 1268064046189973896
def w247 : Nat := 17216885346469325312
def w248 : Nat := 18408462381651328768
def w249 : Nat := 18398892593229332480
def w250 : Nat := 18446744069425725610
def w251 : Nat := 8603695128053708578
def w252 : Nat := 3680003111075708928
def w253 : Nat := 18446744072852734122
def w254 : Nat := 17364456269824000170
def w255 : Nat := 17361641479251984624
def w256 : Nat := 506381181688182528
def w257 : Nat := 3680003330975858568
def w258 : Nat := 18398892232440938240
def w259 : Nat := 15987177830711068808
def w260 : Nat := 13527612611919120520
def w261 : Nat := 17216960843404471978
def w262 : Nat := 11068046735997175944
def w263 : Nat := 12316969972951591662
def w264 : Nat := 18394107449893519172
def w265 : Nat := 18446744069427953868
def w266 : Nat := 12753262841198018764
def w267 : Nat := 18427322304606961664
def w268 : Nat := 18427603482372000904
def w269 : Nat := 18446462895085518916
def w270 : Nat := 17361641480329937088
def w271 : Nat := 1082006324612759364
def w272 : Nat := 17361641477107613872
def w273 : Nat := 17365019228369584332
def w274 : Nat := 57421771435671756
def w275 : Nat := 12259548201515919906
def w276 : Nat := 13527611517561453312
def w277 : Nat := 18422818334753475720
def w278 : Nat := 18422537230001766400
def w279 : Nat := 4289396650
def w280 : Nat := 3149642496
def w281 : Nat := 795741853974203136
def w282 : Nat := 795741856938572544
def w283 : Nat := 6187195797751988428
def w284 : Nat := 13527612611919120588
def w285 : Nat := 6187195870766432460
def w286 : Nat := 1287279476187332812
def w287 : Nat := 1083695200249511850
def w288 : Nat := 4291624704
def w289 : Nat := 1084258103216312064
def w290 : Nat := 18432387754677305088
def w291 : Nat := 1084258107255488256
def w292 : Nat := 17361641480330936400
def w293 : Nat := 1085102528151944960
def w294 : Nat := 14766740231632584704
def w295 : Nat := 1277709473005830314
def w296 : Nat := 6191980726324953258
def w297 : Nat := 47851477626934698
def w298 : Nat := 17361641479792009456
def w299 : Nat := 361419369085162752
def w300 : Nat := 12278688791994477158
def w301 : Nat := 17361641479795155168
def w302 : Nat := 18403677745132797798
def w303 : Nat := 18446649958091172454
def w304 : Nat := 1080880407521591040
def w305 : Nat := 17361641477111808240
def w306 : Nat := 17361641481138339840
def w307 : Nat := 18047887944305781350
def w308 : Nat := 18389322297992282112
def w309 : Nat := 17362767394195636420
def w310 : Nat := 17216885492498213410
def w311 : Nat := 18082791375345220338
def w312 : Nat := 18082791373989390882
def w313 : Nat := 17159464597235870242
def w314 : Nat := 18427603481803795114
def w315 : Nat := 9570879354831018
def w316 : Nat := 4919132337104766156
def w317 : Nat := 17362204474041626874
def w318 : Nat := 18446744069416812714
def w319 : Nat := 6153700129483391146
def w320 : Nat := 9570880785372586
def w321 : Nat := 17362204470001402026
def w322 : Nat := 17723266182673707184
def w323 : Nat := 4919056694140731392
def w324 : Nat := 280375465148160
def w325 : Nat := 9838394347862163336
def w326 : Nat := 12297922840961417130
def w327 : Nat := 4919131460931437568
def w328 : Nat := 13479760771509500672
def w329 : Nat := 13527612317570695168
def w330 : Nat := 18398892228157112320
def w331 : Nat := 6148820867675914240
def w332 : Nat := 14719113785952750592
def w333 : Nat := 66991774617174186
def w334 : Nat := 17330115802703130752
def w335 : Nat := 1083132237668945672
def w336 : Nat := 18413248036084908032
def w337 : Nat := 14757170958595522764
def w338 : Nat := 4287168392
def w339 : Nat := 3689349690056245248
def w340 : Nat := 6187102048633028744
def w341 : Nat := 14718889485580632064
def w342 : Nat := 3727573117447110656
def w343 : Nat := 18441958634032136106
def w344 : Nat := 2459715994191571626
def w345 : Nat := 1229782865232859392
def w346 : Nat := 4919206811837696136
def w347 : Nat := 8608536861867485866
def w348 : Nat := 6148970985372878984
def w349 : Nat := 18446612720724707464
def w350 : Nat := 14757320200119158920
def w351 : Nat := 18229719139160459400
def w352 : Nat := 12259548055487031808
def w353 : Nat := 18446743560604125320
def w354 : Nat := 8608480054625697792
def w355 : Nat := 2004317952
def w356 : Nat := 18437173413398052744
def w357 : Nat := 12249977907708296960
def w358 : Nat := 18437173411395963016
def w359 : Nat := 18446743707205675690
def w360 : Nat := 8598909907419625216
def w361 : Nat := 9799982327023402752
def w362 : Nat := 3508357917888753904
def w363 : Nat := 3727630286888894464
def w364 : Nat := 7378697337426044450
def w365 : Nat := 1229783230018748416
def w366 : Nat := 17651002172490708212
def w367 : Nat := 18446744070559908932
def w368 : Nat := 17651001124518687744
def w369 : Nat := 18446744072850558156
def w370 : Nat := 18446744069419040836
def w371 : Nat := 17631861582012150960
def w372 : Nat := 19140590478557252
def w373 : Nat := 21392424652505164
def w374 : Nat := 12731870416537124864
def w375 : Nat := 18394107445610807296
def w376 : Nat := 5714873314905640704
def w377 : Nat := 13527480967735493700
def w378 : Nat := 5695451541508083456
def w379 : Nat := 17362767398225375476
def w380 : Nat := 17343626807746818224
def w381 : Nat := 18427603478940483584
def w382 : Nat := 3689348813882916864
def w383 : Nat := 4282711876
def w384 : Nat := 17362767394187247684
def w385 : Nat := 12731941063123595504
def w386 : Nat := 17651002169526338628
def w387 : Nat := 4919131464081080064
def w388 : Nat := 18394107157835742976
def w389 : Nat := 18427602680072109824
def w390 : Nat := 18228597637295688840
def w391 : Nat := 18086169125262895854
def w392 : Nat := 3708489404357017600
def w393 : Nat := 19421769098067968
def w394 : Nat := 9838338564826909900
def w395 : Nat := 18441958632601594538
def w396 : Nat := 4919263104828702720
def w397 : Nat := 4966908170337124522
def w398 : Nat := 17651001416576463940
def w399 : Nat := 18446743267401024580
def w400 : Nat := 12731869663587250176
def w401 : Nat := 13527611514411810816
def w402 : Nat := 18422818331321958400
def w403 : Nat := 38505773387009228
def w404 : Nat := 17646497816948044868
def w405 : Nat := 18441958192796943428
def w406 : Nat := 4899991165659184896
def w407 : Nat := 9838263798036203724
def w408 : Nat := 38281473014890700
def w409 : Nat := 18398892521360213060
def w410 : Nat := 6187102340690804940
def w411 : Nat := 4919131464069938944
def w412 : Nat := 6187101464517476352
def w413 : Nat := 17178679954505133670
def w414 : Nat := 18446649666033396258
def w415 : Nat := 6187195799179187660
def w416 : Nat := 17651002155310839024
def w417 : Nat := 18446744070559908864
def w418 : Nat := 17651002152346469376
def w419 : Nat := 18085043165222054400
def w420 : Nat := 18227471721021373684
def w421 : Nat := 18398892596656393284
def w422 : Nat := 17363048876688588996
def w423 : Nat := 6148914690950186052
def w424 : Nat := 17361641479790919680
def w425 : Nat := 4289396480
def w426 : Nat := 1083695153262759680
def w427 : Nat := 1083695157299838720
def w428 : Nat := 1082287782410714880
def w429 : Nat := 17361641477106565360
def w430 : Nat := 38561702451150762
def w431 : Nat := 18446744072268982818
def w432 : Nat := 5823243173829300432
def w433 : Nat := 6163270134095435144
def w434 : Nat := 23925373025976320
def w435 : Nat := 18441958633174204416
def w436 : Nat := 19365474966228172
def w437 : Nat := 17348129651460993024
def w438 : Nat := 18432387750385680384
def w439 : Nat := 17358263729877479652
def w440 : Nat := 1102835786690989902
def w441 : Nat := 14738179901698377864
def w442 : Nat := 17506330657267317498
def w443 : Nat := 18446744069987281578
def w444 : Nat := 17506330653764004522
def w445 : Nat := 1092703082664038314
def w446 : Nat := 17339686132302147754
def w447 : Nat := 4293853098
def w448 : Nat := 1084821096119537418
def w449 : Nat := 1084821100160810922
def w450 : Nat := 3689572896070696704
def w451 : Nat := 3684788550752010240
def w452 : Nat := 216752268549226410
def w453 : Nat := 857931690
def w454 : Nat := 17361641481133096960
def w455 : Nat := 18227471719606560928
def w456 : Nat := 18446744072841645124
def w457 : Nat := 3508357643010846896
def w458 : Nat := 15987178124200500684
def w459 : Nat := 3727629994831118336
def w460 : Nat := 18227471720204520516
def w461 : Nat := 9570295239278626
def w462 : Nat := 17169034600417372672
def w463 : Nat := 6191980727755494826
def w464 : Nat := 6144129250128560128
def w465 : Nat := 1430541568
def w466 : Nat := 3727629994842259626
def w467 : Nat := 13527612320434006698
def w468 : Nat := 18436892453817352192
def w469 : Nat := 6148914325877965824
def w470 : Nat := 4919131461217768704
def w471 : Nat := 17363048919099023530
def w472 : Nat := 6149008514797120170
def w473 : Nat := 17723347864361761530
def w474 : Nat := 18446744070846261930
def w475 : Nat := 17723347861666900650
def w476 : Nat := 15948897015971499008
def w477 : Nat := 6187195870761976012
def w478 : Nat := 12259641730164326400
def w479 : Nat := 18446744072282352366
def w480 : Nat := 6129774099330760704
def w481 : Nat := 4938272343467771016
def w482 : Nat := 18083917292432194294
def w483 : Nat := 5805228500437717136
def w484 : Nat := 6167961166096695296
def w485 : Nat := 18446744072273439334
def w486 : Nat := 6168055280278962176
def w487 : Nat := 18374966855136706560
def w488 : Nat := 4278255360
def w489 : Nat := 18446744073709486080
def w490 : Nat := 281470681743360
def w491 : Nat := 6168055280287875208
def w492 : Nat := 18408462888470839364
def w493 : Nat := 6187195870753062912
def w494 : Nat := 18427509951728167594
def w495 : Nat := 4957337290982293504
def w496 : Nat := 18437172829282500352
def w497 : Nat := 17365582169735299242
def w498 : Nat := 18384537738769792938
def w499 : Nat := 1081443400426913706
def w500 : Nat := 6153700130913932714
def w501 : Nat := 6158485569157464064
def w502 : Nat := 17651002206850446588
def w503 : Nat := 12731869869745680432
def w504 : Nat := 13527611733455142912
def w505 : Nat := 12288258503118203392
def w506 : Nat := 18084480215266404864
def w507 : Nat := 12288258504548744960
def w508 : Nat := 14757394966909865096
def w509 : Nat := 1093828982571143082
def w510 : Nat := 17357700530815824042
def w511 : Nat := 17352633594686795856
def w512 : Nat := 18437173190061981696
def w513 : Nat := 17637490617691206724
def w514 : Nat := 18446744070559909068
def w515 : Nat := 17651002203886077132
def w516 : Nat := 17940362879136467148
def w517 : Nat := 7378697921541596842
def w518 : Nat := 9838262921862875136
def w519 : Nat := 13527612612491782826
def w520 : Nat := 18374403883422117546
def w521 : Nat := 18446537661876225092
def w522 : Nat := 18446650250148948650
def w523 : Nat := 4919281870686178508
def w524 : Nat := 18413247456256524032
def w525 : Nat := 8608349214746279936
def w526 : Nat := 33495522236366848
def w527 : Nat := 18412967080791375872
def w528 : Nat := 18408182006186180608
def w529 : Nat := 8608499332443244680
def w530 : Nat := 8584704947329892266
def w531 : Nat := 3689423872731381760
def w532 : Nat := 14757245141270676548
def w533 : Nat := 18408462377365274624
def w534 : Nat := 38281326986002602
def w535 : Nat := 8584554829632927522
def w536 : Nat := 8584554683604039424
def w537 : Nat := 17339122452204154880
def w538 : Nat := 18422817601177518080
def w539 : Nat := 18422818189582466952
def w540 : Nat := 3675217672255110912
def w541 : Nat := 2459566460610159274
def w542 : Nat := 17650927113642225840
def w543 : Nat := 75058848482372
def w544 : Nat := 4966983229185606894
def w545 : Nat := 4629771061636907072
def w546 : Nat := 18393826782370594816
def w547 : Nat := 12316782325830385732
def w548 : Nat := 19140298420781056
def w549 : Nat := 12316969680893815466
def w550 : Nat := 14738254960546860236
def w551 : Nat := 18394107153553031168
def w552 : Nat := 6129774027743515904
def w553 : Nat := 17343626051832573952
def w554 : Nat := 18427602675781599232
def w555 : Nat := 18427603410216550314
def w556 : Nat := 18441958195945471812
def w557 : Nat := 13522826442956258048
def w558 : Nat := 18398892524498714436
def w559 : Nat := 12259548785631472298
def w560 : Nat := 18389041707765399552
def w561 : Nat := 12731870694379401456
def w562 : Nat := 13527612609628471296
def w563 : Nat := 6148915419949301760
def w564 : Nat := 19141174594109644
def w565 : Nat := 18446744072277852160
def w566 : Nat := 6149102336926023680
def w567 : Nat := 14738254084373531648
def w568 : Nat := 12316782909945938124
def w569 : Nat := 17723336826295808240
def w570 : Nat := 18446744070846218240
def w571 : Nat := 11574515958619894000
def w572 : Nat := 12297923203170304000
def w573 : Nat := 4283825920
def w574 : Nat := 57420895262343168
def w575 : Nat := 38468243962768042
def w576 : Nat := 14738029784001413120
def w577 : Nat := 3708432819026329600
def w578 : Nat := 15046614663075745872
def w579 : Nat := 15963102341419783424
def w580 : Nat := 15987028075795709952
def w581 : Nat := 17357137537912598688
def w582 : Nat := 18441958629738283008
def w583 : Nat := 3684564251237823402
def w584 : Nat := 24205748491124480
def w585 : Nat := 18446744073703915520
def w586 : Nat := 24206843702149120
def w587 : Nat := 18445320141721436160
def w588 : Nat := 17363048856022282480
def w589 : Nat := 18446744069420154880
def w590 : Nat := 17339123482996306160
def w591 : Nat := 18422818696394178560
def w592 : Nat := 18443912766842859760
def w593 : Nat := 18446744073698344960
def w594 : Nat := 18443912766832312320
def w595 : Nat := 48132216722554880
def w596 : Nat := 48131121517100800
def w597 : Nat := 12297922110816976640
def w598 : Nat := 17343626257991004208
def w599 : Nat := 18427602894824931328
def w600 : Nat := 3708489988472569856
def w601 : Nat := 18446463479201071308
def w602 : Nat := 9838188447129945156
def w603 : Nat := 11574339349564641360
def w604 : Nat := 12297735556049141760
def w605 : Nat := 6129961162336370688
def w606 : Nat := 3689498931579846656
def w607 : Nat := 18398892962585378730
def w608 : Nat := 18408462596408606720
def w609 : Nat := 6187195286650880000
def w610 : Nat := 18408275829742305280
def w611 : Nat := 18379752294813007872
def w612 : Nat := 18384537734489309184
def w613 : Nat := 18422817751495802658
def w614 : Nat := 17339122589643108384
def w615 : Nat := 18422817747206406144
def w616 : Nat := 8608480273669029888
def w617 : Nat := 9838113388281462784
def w618 : Nat := 150117696964744
def w619 : Nat := 52635820657147904
def w620 : Nat := 14719114662126079180
def w621 : Nat := 12250071364765024000
def w622 : Nat := 12316782033772609536
def w623 : Nat := 6129680569255133184
def w624 : Nat := 6125175870115086080
def w625 : Nat := 12297904441321516782
def w626 : Nat := 12297679264776069666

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

def s1_T : Nat := 83880822979559722
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(3,1,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,3,0)]),(0,[(0,1,2)]),(1,[(3,1,2)])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,8],[0,2,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,256]
def s1_QM : List Nat := [1,4,16,64,128,512,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 10 10 4095 4 12 4096 68736258049 281474976710655 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,4,26,12,10,2,13,56,36,49,11,3,58,15,25],[27,37,42,48,54,14,16,29,33,34,35,43,44,45,19,55],[17,18,21,22,60,61,24,28,74,32,72,39,46,47,62,63],[23,64,68,30,77,31,38,40,66,41,86,50,51,9,83,88],[20,94,102,57,59,138,67,69,145,5,7,80,6,8,95,97],[103,111,113,100,112,114,120,119,105,124,125,126,123,92,52,53],[128,106,87,134,133,135,107,65,70,71,73,148,76,78,79,153],[81,82]]
def s1_d_2 : List (List Nat) := [[w9,w10,w8],[w9,w11,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3_0 : List (List Nat) := [[w12,w8,w4,w13],[w9,w8,w14,w15],[w9,w16,w8,w3],[w0,w8,w17,w13],[w0,w8,w18,w13],[w12,w0,w8,w13],[w19,w0,w8,w13],[w8,w20,w13,w21],[w9,w8,w20,w13],[w0,w8,w22,w13],[w0,w8,w23,w13],[w9,w8,w24,w3],[w25,w26,w27,w13],[w25,w28,w3,w13],[w9,w25,w29,w8],[w9,w8,w17,w13],[w9,w30,w8,w3],[w0,w31,w17,w13],[w32,w0,w17,w13],[w8,w17,w13,w21],[w0,w8,w17,w33],[w29,w0,w31,w3],[w32,w34,w0,w13],[w35,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3_0 : LevelN true s1_T 3 s1_d_3_0 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 1 [0]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_d_3_1 : List (List Nat) := [[w12,w36,w0,w8],[w35,w8,w3,w13],[w37,w36,w0,w8],[w9,w12,w0,w8],[w0,w38,w39,w13],[w12,w0,w38,w13],[w12,w28,w0,w13],[w9,w35,w8,w3],[w30,w35,w8,w3],[w9,w8,w40,w3],[w9,w41,w8,w3],[w9,w37,w0,w8],[w11,w0,w8,w13],[w0,w8,w3,w42],[w0,w43,w8,w3],[w0,w27,w33,w15],[w8,w3,w44,w13],[w45,w8,w3,w13],[w46,w0,w8,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3_1 : LevelN true s1_T 3 s1_d_3_1 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 7 [4238677707000660]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_d_3 : List (List Nat) := (s1_d_3_0 ++ s1_d_3_1)
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := (LevelN_append s1_l_3_0 s1_l_3_1)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 43 = s1_d_3.length := by decide +kernel
def s1_d_4_0 : List (List Nat) := [[w25,w0,w8,w14,w13],[w8,w4,w3,w14,w13],[w25,w8,w4,w3,w13],[w8,w4,w3,w13,w21],[w9,w8,w4,w3,w13],[w0,w8,w14,w13,w15],[w0,w8,w3,w47,w13],[w48,w0,w8,w3,w13],[w0,w8,w49,w3,w13],[w0,w8,w3,w13,w50],[w51,w0,w8,w3,w13],[w16,w0,w8,w3,w13],[w25,w0,w52,w3,w13],[w0,w8,w52,w3,w13],[w0,w8,w20,w13],[w53,w0,w8,w3,w13],[w25,w0,w54,w3,w13],[w55,w0,w8,w3,w13],[w0,w8,w3,w13,w56],[w57,w0,w8,w3,w13],[w0,w8,w24,w3,w13],[w25,w26,w8,w3,w13],[w25,w8,w3,w13,w21],[w9,w25,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4_0 : LevelN true s1_T 4 s1_d_4_0 := levelStep_fast (nl := 43) (nx := s1_x_3) (decHints s1_P 47 [6968416302703576582,340886751092415335,4282990735505714268,13913266080077054029,771802]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_d_4_1 : List (List Nat) := [[w25,w0,w8,w27,w13],[w25,w29,w0,w8,w13],[w9,w36,w8,w3,w13],[w9,w0,w8,w3,w13],[w36,w0,w8,w17,w13],[w0,w8,w31,w3,w13],[w0,w8,w17,w13],[w32,w36,w0,w3,w13],[w30,w36,w0,w8,w3],[w30,w0,w8,w3,w13],[w36,w0,w8,w3,w21],[w36,w8,w3,w13,w21],[w36,w0,w8,w3,w33],[w29,w36,w0,w8,w3],[w9,w0,w8,w3,w21],[w30,w8,w3,w13,w21],[w0,w38,w3,w13,w21],[w12,w0,w8,w3,w13],[w12,w0,w8,w13,w21],[w12,w0,w8,w13],[w36,w0,w8,w3,w13],[w0,w8,w58,w3,w13],[w0,w8,w3,w13,w21],[w9,w30,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4_1 : LevelN true s1_T 4 s1_d_4_1 := levelStep_fast (nl := 43) (nx := s1_x_3) (decHints s1_P 62 [3696185408644418560,10216649661591870283,13821188668291869900,12690915794969497532,7767879298342630150,12766299151520415189,3507]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_d_4_2 : List (List Nat) := [[w9,w30,w8,w3,w13],[w9,w30,w8,w3],[w9,w0,w8,w3,w33],[w9,w29,w0,w8,w3],[w0,w8,w40,w3,w13],[w59,w0,w8,w3,w13],[w60,w0,w8,w3,w13],[w0,w8,w27,w13,w15],[w0,w8,w3,w61,w13],[w0,w8,w3,w13,w62],[w63,w0,w8,w3,w13],[w64,w0,w8,w3,w13],[w65,w0,w8,w3,w13],[w41,w0,w8,w3,w13],[w29,w0,w8,w13,w15],[w0,w8,w3,w33,w15],[w29,w0,w8,w3,w33],[w0,w66,w3,w13,w15],[w37,w0,w8,w3,w13],[w37,w0,w8,w13,w33],[w37,w0,w8,w13],[w0,w67,w8,w3,w13],[w68,w0,w8,w3,w13],[w0,w8,w69,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4_2 : LevelN true s1_T 4 s1_d_4_2 := levelStep_fast (nl := 43) (nx := s1_x_3) (decHints s1_P 51 [11170331478854462971,3242905164658781212,2238552962028871563,729613960891920402,4265454396300726034,33]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_d_4_3 : List (List Nat) := [[w29,w70,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4_3 : LevelN true s1_T 4 s1_d_4_3 := levelStep_fast (nl := 43) (nx := s1_x_3) (decHints s1_P 2 [32]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_d_4 : List (List Nat) := ((s1_d_4_0 ++ s1_d_4_1) ++ (s1_d_4_2 ++ s1_d_4_3))
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := (LevelN_append (LevelN_append s1_l_4_0 s1_l_4_1) (LevelN_append s1_l_4_2 s1_l_4_3))
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 73 = s1_d_4.length := by decide +kernel
def s1_d_5 : List (List Nat) := [[w0,w8,w4,w3,w13],[w25,w0,w8,w3,w13],[w36,w0,w8,w3,w13],[w0,w8,w3,w13,w21],[w9,w0,w8,w3,w13],[w30,w0,w8,w3,w13],[w0,w8,w3,w27,w13],[w0,w8,w3,w13,w33],[w29,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 73) (nx := s1_x_4) (decHints s1_P 219 [17342082380948770560,13933217025660923952,6740763936524661702,14685212630704239647,16995437177941607711,8210297549441596177,13607942645955352607,13343070635921875445,15933580296410231255,1083692579029110479,17366723625493740544,4824251375655514386,17367867307232693099,8283860978373872466,17998934065284692443,436634796312571778,1128074430287487729,13033049753755120312,16186202047870588091,18162874021334598384,17802514728849887296,18234807774826074082,1437124305307688178,4574588451814522781,18094935265552711428,1295935256307805229]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
theorem s1_n_5 : 9 = s1_d_5.length := rfl
def s1_d_6 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 9) (nx := s1_x_5) (decHints s1_P 24 [12354518042007637840,1375199170432577595,108]) s1_cfg s1_l_5 s1_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w8,w71],[w72,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w4,w3],[w26,w8,w3],[w73,w8,w3],[w74,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,3]]
def s3_d_1 : List (List Nat) := [[w75,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w76,w8,w3],[w5,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12801]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10995706271387654296
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [1,2,4,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,2,1]]
def s4_d_1 : List (List Nat) := [[w77,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w8,w14],[w7,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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

def s6_T : Nat := 550573455530264484
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,4,[3,0,2],true) := mkSlice (w := 2) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (1085102592571150095,3,[3,1,0],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[3,0,2],true),(71777214294589695,4,[0,2,1],false),(1085102592571150095,3,[3,1,0],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(0,0,2)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(0,[(1,0,1)]),(3,[(1,1,2)]),(0,[(3,0,1)]),(3,[(3,1,2)]),(2,[(3,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32,128,256,512,1024]
def s6_QM : List Nat := [1,2,8,16,64,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,2,0,4,3,15,13,14,16,17,18,8,10,19,22,23],[24,9,25,11,26,5,20,21,6,7,27,28,12]]
def s6_d_3 : List (List Nat) := [[w0,w3,w78,w13],[w79,w0,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w8,w3,w13,w80],[w0,w8,w3,w13,w56],[w57,w0,w8,w3,w13],[w9,w25,w8,w3,w13],[w25,w0,w3,w27,w13],[w25,w81,w0,w3,w13],[w9,w0,w58,w3,w13],[w9,w0,w82,w3,w13],[w0,w8,w3,w83,w13],[w9,w0,w3,w27,w13],[w9,w81,w0,w3,w13],[w9,w0,w8,w3,w15],[w0,w3,w27,w13,w15],[w81,w0,w3,w13,w15],[w84,w0,w8,w3,w13],[w85,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 12 [35691447780353]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 16 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w73,w0,w8,w3,w13],[w25,w0,w8,w3,w13],[w9,w0,w8,w3,w13],[w0,w3,w27,w13],[w81,w0,w3,w13],[w0,w8,w3,w13,w15],[w86,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 16) (nx := s6_x_4) (decHints s6_P 143 [4856043682427645987,2310630343812637355,12692456025147856706,12836205286817205778,13036596263366459949,4254612187341960005,16149370273918935051,5412072458896531475,2679560090343289627,3683455504842005371,4846999308893948962,18308406323]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 7 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 7) (nx := s6_x_5) (decHints s6_P 26 [581005189136654624,4585482620953]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 13744632839234567870
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,128]
def s7_QM : List Nat := [1,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3]]
def s7_d_1 : List (List Nat) := [[w5,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w8,w14],[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 619254397835675800
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128,2048]
def s8_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,4,6,3,7]]
def s8_d_3 : List (List Nat) := [[w76,w4,w3,w13],[w0,w1,w8,w13],[w0,w8,w3,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 3 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w76,w0,w8,w3,w13],[w0,w8,w4,w3,w13],[w26,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 6 [1261602]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 14 [2166759315495478098,992]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 17292397580289503226
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,13,14,15],[0,2,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def s9_QM : List Nat := [1,4,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 13 3 8 78536544841 549755813887 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 254457261656114056
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,256,512]
def s10_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1504]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12948046500200494
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32]
def s11_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 2006213584167076
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (281470681808895,6,[0,2,1,3],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,5,[3,4,0,2],true) := mkSlice (w := 2) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (57421771435671756,4,[4,0,2],true) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (225176545447116,4,[3,0,2],true) := mkSlice (w := 2) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (1085102592571150095,4,[4,1,0,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (4222189076152335,3,[4,1,0],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,7,[2,1,3,4],false),(71777214294589695,7,[0,1,2,4],false),(281470681808895,6,[0,2,1,3],false),(14757395258967641292,5,[3,4,0,2],true),(3689348814741910323,5,[0,2,3,4],false),(2459565876494606882,4,[2,3,4],false),(14355442858917939,4,[0,4,2],false),(57421771435671756,4,[4,0,2],true),(225176545447116,4,[3,0,2],true),(1095216660735,4,[0,2,1],false),(1085102592571150095,4,[4,1,0,3],false),(4222189076152335,3,[4,1,0],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(1,0,1)]),(0,[(1,0,3)]),(1,[(1,2,3)]),(0,[(2,0,3)]),(1,[(2,2,3)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,4,2)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,0,3)]),(1,[(1,1,3),(2,2,3)]),(0,[(1,1,3),(2,4,0)]),(0,[(1,0,3),(2,4,3)]),(7,[(3,0,2)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3),(0,4,0)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5,7,13,16,17,18],[0,1,3,4,6,8,9,10,11,12,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,32,128,8192,65536,131072,262144]
def s12_QM : List Nat := [1,2,8,16,64,256,512,1024,2048,4096,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 27 27 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,4,2,8,5,6,7,0,1,10,13,9,15,28,29,14],[27,31,12,21,22,25,16,30,32,33,34,11,19,24,35,44],[20,18,26,36,17,38,23,37,39,40,41,42,43,45]]
def s12_d_3 : List (List Nat) := [[w88,w89,w76,w13],[w88,w90,w76,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w88,w89,w0,w8,w13],[w89,w91,w0,w8,w13],[w92,w89,w76,w0,w13],[w88,w90,w0,w8,w3],[w90,w91,w0,w8,w3],[w92,w90,w76,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [724261723]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 6 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w93,w0,w3,w13,w94],[w0,w8,w3,w13,w95,w96],[w92,w0,w8,w3,w13,w95],[w89,w0,w8,w3,w13,w95],[w92,w81,w0,w3,w13,w97],[w92,w0,w98,w3,w13,w97],[w92,w89,w0,w8,w3,w13],[w92,w89,w0,w8,w13],[w92,w90,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 6) (nx := s12_x_4) (decHints s12_P 18 [3725253983316730739,1085407696743371]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 9 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w8,w3,w13,w94,w99],[w0,w6,w3,w27,w13,w94],[w0,w6,w8,w3,w13,w94,w96],[w59,w8,w3,w13,w94],[w0,w8,w3,w13,w94,w95],[w0,w8,w3,w13,w95],[w81,w7,w0,w3,w13,w94],[w81,w0,w3,w13,w94,w97],[w81,w0,w8,w3,w13,w94,w96],[w92,w81,w0,w8,w3,w13,w94],[w0,w8,w3,w100,w94],[w92,w0,w8,w3,w13,w97],[w0,w8,w101,w3,w13,w94],[w89,w0,w8,w3,w13,w94],[w90,w0,w8,w3,w94],[w0,w102,w8,w3,w13,w94,w96],[w103,w0,w8,w3,w13,w94,w96],[w92,w0,w8,w3,w13,w96],[w92,w0,w98,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 9) (nx := s12_x_5) (decHints s12_P 337 [3607979327346733284,292194689037238793,238691962731561246,16149400178858359582,4485900109610901561,2538670309006776135,4702850205456683040,16558393545696338334,73184461654962193,1302947947792782606,16503840163617575457,81348616275363072,14324013089859809299,3843375743307474582,2458317877707662878,7724619014947834763,18104104608274196659,561111327645600563,7494095371718164994,11202593461354173062,1016883906219999776,3675107968165124899,6142454556991140843,4229411245937003184,194520113521505760,2490705235432687921,240946374511628]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 19 = s12_d_6.length := rfl
def s12_d_7_0 : List (List Nat) := [[w0,w6,w8,w3,w13,w94],[w0,w8,w3,w27,w13,w94],[w81,w0,w8,w3,w13,w94],[w7,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w94,w97],[w104,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelN true s12_T 7 s12_d_7_0 := levelStep_fast (nl := 19) (nx := s12_x_6) (decHints s12_P 363 [1865633744019353825,1303807575884619790,72076470421348699,4123944743421935893,322930627588063717,7230255483595829371,6775206055061500980,576992168175996931,6220037394050582030,1215987378839555606,2141093364132353304,79345243007296030,1295630761177770782,1009339823472975440,14267544438075819783,16150154761059442188,16159833857024705681,3827607981657034419,14131202723653444894,126137906175034689,2333674926076530183,3080992480790716446,9227354617961909696,16213574111786492032,1014169806766698864,4820431011125267,72359964536333332,16293549433480675605,5]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := [[w0,w8,w3,w13,w94,w96],[w92,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelN true s12_T 7 s12_d_7_1 := levelStep_fast (nl := 19) (nx := s12_x_6) (decHints s12_P 127 [11664898809802957626,12915254692709600930,1283579826210556720,2648646593251314435,5425571689712323438,1953288392615218210,14414630567981286169,3581008388592212912,12804209524661260723,2574705159682203168,13527048616183474882,3988696974757408]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := (s12_d_7_0 ++ s12_d_7_1)
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := (LevelN_append s12_l_7_0 s12_l_7_1)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 8 = s12_d_7.length := rfl
def s12_d_8 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 8) (nx := s12_x_7) (decHints s12_P 20 [12834850691477781991,2198596555414973878]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 1736164148113840152
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,16]
def s13_QM : List Nat := [1,2,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s13_d_2 : List (List Nat) := [[w76,w4,w3],[w0,w8,w20],[w0,w1,w8],[w0,w105,w3],[w106,w8,w3],[w59,w8,w3],[w77,w0,w3],[w25,w74,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 8 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w76,w0,w8,w3],[w0,w8,w4,w3],[w26,w0,w8,w3],[w73,w0,w8,w3],[w0,w8,w3,w14],[w25,w0,w8,w3],[w7,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 8) (nx := s13_x_2) (decHints s13_P 10 [581519483136]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 7 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 7) (nx := s13_x_3) (decHints s13_P 12 [451118976617130256]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 434041037028460038
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4]
def s14_QM : List Nat := [1,8,16,32,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w14,w27],[w25,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w3,w27],[w25,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12306]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 170013480133067356
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[1,2,0],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(0,[(1,1,2),(0,3,0)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(1,0,2)]),(2,[(2,0,1)]),(1,[(1,0,2),(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,64,512]
def s15_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,0,1,3,19,5,6,14,18,20,9,21,7,22,23,24],[26,16,10,25,27,28,29,31,4,30,15,8,11,12,13,32],[33,34,35,36,37,38,17]]
def s15_d_2 : List (List Nat) := [[w84,w61,w27],[w63,w84,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [7]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w27,w13,w56],[w57,w0,w27,w13],[w9,w25,w27,w13],[w25,w59,w27,w13],[w0,w17,w27,w13],[w84,w0,w27,w13],[w84,w27,w13,w15],[w84,w27,w13],[w107,w27,w13,w15],[w0,w61,w27,w15],[w63,w0,w27,w15],[w45,w3,w27,w13],[w108,w3,w27,w13],[w63,w64,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 12 [79668564357205]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 14 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w8,w3,w13,w56],[w57,w0,w8,w3,w13],[w9,w25,w8,w3,w13],[w25,w0,w27,w13],[w25,w0,w8,w13,w15],[w0,w8,w3,w17,w13],[w36,w0,w3,w27,w13],[w0,w8,w3,w83,w13],[w9,w0,w3,w27,w13],[w59,w0,w3,w27,w13],[w53,w0,w3,w27,w13],[w0,w27,w13,w15],[w0,w3,w61,w27,w13],[w0,w3,w27,w13,w62],[w63,w0,w3,w27,w13],[w64,w0,w3,w27,w13],[w84,w0,w8,w3,w13],[w84,w8,w3,w13,w15],[w84,w8,w3,w13],[w107,w8,w3,w13,w15],[w109,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 14) (nx := s15_x_3) (decHints s15_P 72 [10835859169866220632,666564219095437746,5239009867041259697,12689936486459218779,14658033347792170681,6393512481572237744,23310]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 21 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w25,w0,w8,w3,w13],[w36,w0,w8,w3,w13],[w9,w0,w8,w3,w13],[w0,w3,w27,w13],[w0,w8,w3,w13,w15],[w29,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 21) (nx := s15_x_4) (decHints s15_P 131 [2320623890553745696,1310594770750257438,3522556117746979596,10016422814765073586,13092212851872948740,7257176319967567367,13740729556871812699,8965570761687680204,1156211703659250316,2463472307826766187,16157720157253251500,48]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 6 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 6) (nx := s15_x_5) (decHints s15_P 19 [1202762994874974689,990031950]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 7378697629483820646
def s16_R : List Nat := [0,1]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4]
def s16_QM : List Nat := [1,8]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 3 2 2 4 5 15 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_1 : List (List Nat) := [[w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 2 := lowSearch s16_B s16_l_1 (by decide +kernel)

def s17_T : Nat := 169450521589580378
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71777214294589695,2,[0,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,2,[0,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,64,512]
def s17_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,13,9,10,11,12,14,15,16,17,3,4,5,6],[7,8,18,19,20]]
def s17_d_3 : List (List Nat) := [[w0,w8,w3,w80],[w110,w0,w8,w3],[w0,w8,w3,w111],[w112,w0,w8,w3],[w25,w74,w8,w13],[w0,w8,w113,w13],[w114,w0,w8,w13],[w8,w3,w115,w13],[w116,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [34]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 9 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w73,w0,w8,w3,w13],[w0,w8,w3,w14,w13],[w25,w0,w8,w3,w13],[w74,w0,w8,w3,w13],[w36,w0,w8,w3,w13],[w0,w8,w3,w13,w21],[w9,w0,w8,w3,w13],[w30,w0,w8,w3,w13],[w0,w8,w117,w3,w13],[w0,w8,w3,w13,w15],[w86,w0,w8,w3,w13],[w29,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 9) (nx := s17_x_3) (decHints s17_P 42 [1166453264910144513,11716115783536880411,483486122151903499,1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 12 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 12) (nx := s17_x_4) (decHints s17_P 22 [1155903618063274464,171023367083488]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 1772193494897006744
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s18_B s13_B s13_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,128,2048,4096]
def s18_QM : List Nat := [1,2,4,32,64,256,512,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [53216]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 17214709301288300262
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,5,6,7,9,10,11,13,14,15],[0,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,32,64,128,512,1024,2048,8192,16384,32768]
def s19_QM : List Nat := [1,8,16,256,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2784]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 11926746226646864
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,7,[0,2,4,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (14757395258967641292,7,[0,3,2,4],false) := mkSlice (w := 2) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (12297829382473034410,6,[4,1,3,2],false) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (71777214294589695,6,[0,4,2,1],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (57421771435671756,5,[0,4,2],false) := mkSlice (w := 2) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,4,1,3],true) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (67555025218437360,4,[1,0,4],true) := mkSlice (w := 4) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (3472328296227680304,4,[3,0,4],true) := mkSlice (w := 4) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (281470681808895,3,[3,2,0],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (56294136361779,3,[3,2,0],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (225176545447116,3,[3,2,0],false) := mkSlice (w := 2) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,7,[0,2,4,3],false),(14757395258967641292,7,[0,3,2,4],false),(12297829382473034410,6,[4,1,3,2],false),(71777214294589695,6,[0,4,2,1],false),(57421771435671756,5,[0,4,2],false),(17361641481138401520,5,[0,4,1,3],true),(67555025218437360,4,[1,0,4],true),(14355442858917939,4,[0,4,2],false),(3472328296227680304,4,[3,0,4],true),(868082074056920076,4,[0,3,4],false),(217020518514230019,4,[0,3,4],false),(9838263505978427528,4,[3,4,2],false),(2459565876494606882,4,[4,2,3],false),(281470681808895,3,[3,2,0],false),(56294136361779,3,[3,2,0],false),(225176545447116,3,[3,2,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_15
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(2,[(1,2,3)]),(2,[(1,0,3)]),(4,[(0,0,2),(1,3,1)]),(2,[(3,0,3)]),(10,[(0,0,2)]),(9,[(0,0,2)]),(9,[(3,0,2)]),(2,[(2,0,3)]),(0,[(0,0,1),(2,0,3)]),(1,[(0,0,2),(2,0,1)]),(9,[(2,0,1)]),(3,[(0,0,1)]),(4,[(0,0,1)]),(2,[(2,0,2)]),(0,[(2,0,3)]),(0,[(0,0,1),(1,1,3),(2,0,3)]),(0,[(2,0,3),(1,1,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(0,0,2)]),(1,[(0,0,3)]),(0,[(0,0,2),(1,4,3)]),(1,[(0,0,3),(1,1,2)]),(1,[(1,1,2)]),(0,[(2,2,3),(1,1,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,4,0)]),(0,[(2,2,3)]),(1,[(2,0,2),(1,4,3)]),(2,[(0,0,3)]),(1,[(2,0,2)]),(0,[(1,2,3),(3,4,0)]),(3,[(2,0,1)]),(2,[(1,0,2)]),(0,[(2,0,3),(1,4,2)]),(1,[(2,0,1),(1,4,3)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,0,1)]),(2,[(3,0,2)]),(2,[(3,0,2),(2,0,2)]),(1,[(1,1,3),(3,4,0)]),(4,[(2,0,1),(1,3,2)]),(0,[(2,0,2),(1,4,3)]),(1,[(2,0,3),(1,4,1)]),(2,[(0,0,2)]),(3,[(3,0,1)]),(1,[(2,0,1),(2,0,3)]),(0,[(2,0,3),(2,0,2)]),(1,[(1,1,2),(2,4,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)]),(1,[(2,0,3)]),(1,[(0,0,3),(1,4,2)]),(1,[(2,0,3),(1,4,2)]),(1,[(1,2,3),(3,4,0)]),(1,[(2,0,3),(1,1,2)]),(0,[(2,0,2),(1,1,2)]),(0,[(2,0,2),(2,1,2)]),(1,[(1,1,2),(0,4,0)]),(0,[(2,1,2)]),(0,[(2,2,3),(3,4,0)]),(1,[(3,1,3),(3,4,0)]),(8,[(3,0,2)]),(4,[(3,1,2)]),(2,[(3,2,3)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,4,0)]),(2,[(3,0,3),(1,4,2)]),(0,[(2,1,2),(1,2,3)]),(1,[(3,2,3),(3,4,0)]),(1,[(3,2,3)]),(2,[(1,0,2),(0,4,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,6,8,9,10,11,12,14,17,19,21],[0,1,2,3,5,7,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,256,512,1024,2048,4096,16384,131072,524288,2097152]
def s20_QM : List Nat := [1,2,4,8,32,128,8192,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 88 88 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,9,6,2,3,0,4,8,1,14,10,12,11,20,47,7],[26,27,48,17,13,29,15,46,88,21,89,19,16,95,103,28],[105,92,93,96,49,90,91,94,97,99,104,107,110,98,101,106],[109,111,115,50,120,55,100,102,108,44,119,125,128,134,135,136],[139,33,36,155,163,173,82,83,41,77,78,23,113,121,122,53],[51,124,132,61,62,133,137,141,143,146,152,154,156,58,57,158],[159,162,75,76,34,35,66,65,40,42,24,25,112,114,117,118],[123,129,131,138,140,142,144,145,147,148,149,150,151,157,164,165],[166,170,39,63,185,190,30,18,31,52,54,56,43,116,126,127],[130,59,60,32,153,160,161,73,168,169,171,172,174,175,178,180],[182,188,85,79,81,86,22,87,64,67,37,68,69,70,71,72],[167,176,177,179,181,183,184,186,187,84,189,45,38,80,74]]
def s20_d_3 : List (List Nat) := [[w118,w8,w15,w119],[w120,w118,w73,w8],[w121,w0,w122,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w118,w8,w3,w13,w119],[w9,w8,w15,w94,w119],[w9,w8,w3,w119,w123],[w8,w3,w13,w124,w119],[w125,w8,w13,w15,w119],[w126,w0,w8,w15,w119],[w127,w8,w3,w13,w119],[w118,w73,w8,w15,w94],[w73,w8,w128,w15,w94],[w120,w9,w73,w8,w94],[w120,w73,w125,w8,w13],[w120,w126,w73,w0,w8],[w129,w0,w130,w13,w94],[w9,w0,w130,w122,w94],[w0,w8,w3,w13,w131],[w120,w118,w0,w8,w3],[w127,w8,w132,w13,w94],[w0,w8,w133,w134,w94],[w135,w120,w9,w8,w3],[w121,w0,w8,w15,w94],[w121,w0,w6,w13,w94],[w0,w8,w136,w13,w94],[w120,w0,w8,w3,w134],[w120,w137,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 15 [15788985590748273627,11841143512827]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 24 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w126,w0,w8,w3,w80,w94],[w0,w8,w3,w13,w94,w138],[w139,w0,w8,w3,w13,w94],[w9,w8,w3,w13,w94,w119],[w125,w8,w3,w13,w94,w119],[w125,w8,w3,w13,w119],[w140,w8,w3,w13,w94,w119],[w0,w8,w13,w15,w94,w119],[w0,w8,w3,w13,w119,w123],[w126,w0,w8,w3,w13,w119],[w141,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w142,w94],[w143,w0,w8,w3,w13,w123],[w118,w73,w8,w3,w13,w94],[w73,w8,w3,w13,w128,w94],[w9,w73,w8,w15,w94],[w9,w73,w8,w3,w94,w123],[w125,w140,w8,w3,w13,w94],[w73,w125,w8,w144,w13,w94],[w73,w8,w3,w13,w124,w94],[w73,w125,w8,w13,w15,w94],[w73,w125,w8,w13,w94,w96],[w126,w73,w0,w8,w15,w94],[w120,w73,w0,w8,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 24) (nx := s20_x_4) (decHints s20_P 98 [14968927063850373137,14824669865519001802,16945686311953217264,490820581546732396,6323576427458100241,17600921401461577096,12830293046020234196,12411289847773406655,16047106953373805426,3304550069869658306,236]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w145,w0,w8,w3,w13,w94],[w73,w127,w8,w3,w13,w94],[w146,w0,w8,w3,w13,w94],[w25,w0,w8,w147,w94],[w9,w0,w6,w130,w13,w94],[w9,w0,w8,w130,w15,w94],[w118,w0,w8,w3,w13,w148],[w118,w0,w8,w3,w15,w94],[w149,w0,w8,w3,w13,w148],[w135,w9,w8,w3,w13,w148],[w9,w0,w8,w3,w148,w123],[w9,w0,w8,w132,w13,w94],[w149,w0,w8,w3,w13,w128],[w149,w127,w8,w3,w13,w94],[w149,w0,w8,w133,w13,w94],[w149,w0,w8,w132,w13,w94],[w149,w0,w8,w3,w134,w94],[w135,w9,w8,w3,w13,w128],[w150,w9,w0,w8,w13,w94],[w9,w0,w8,w3,w128,w123],[w0,w8,w3,w128,w15,w94],[w135,w9,w8,w3,w134,w94],[w135,w9,w8,w3,w15,w94],[w135,w9,w8,w3,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 24) (nx := s20_x_4) (decHints s20_P 61 [1270614501909857112,13937748306885939626,14253077392362107842,729519099262002431,4712045845375415644,3427675]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_2 : List (List Nat) := [[w92,w9,w0,w8,w15,w94],[w120,w9,w0,w8,w3,w94],[w0,w8,w3,w151,w13,w94],[w152,w0,w8,w3,w13,w94],[w9,w153,w8,w3,w13,w94],[w9,w0,w8,w3,w154,w94],[w121,w0,w8,w3,w13,w94],[w155,w0,w8,w3,w13,w94],[w9,w0,w8,w3,w147,w94],[w9,w127,w8,w3,w94,w123],[w135,w8,w3,w13,w124,w94],[w125,w0,w8,w3,w156,w94],[w157,w0,w8,w3,w13,w94],[w84,w125,w8,w3,w13,w94],[w120,w125,w0,w8,w3,w13],[w125,w0,w8,w3,w147,w94],[w135,w91,w8,w3,w13,w94],[w135,w0,w8,w3,w158,w94],[w88,w0,w8,w159,w13,w94],[w135,w140,w8,w3,w13,w94],[w160,w0,w8,w161,w13,w94],[w0,w8,w3,w134,w15,w94],[w0,w8,w3,w134,w94,w123],[w135,w127,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 24) (nx := s20_x_4) (decHints s20_P 56 [1551583383077870349,12128437699519721748,3259481708501293873,3134141564873681690,365560225067]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_3 : List (List Nat) := [[w135,w0,w8,w133,w13,w94],[w135,w0,w8,w132,w13,w94],[w162,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w163,w94],[w135,w0,w8,w3,w13,w164],[w135,w120,w0,w8,w3,w13],[w135,w0,w8,w3,w147,w94],[w0,w8,w3,w13,w94,w165],[w92,w84,w0,w8,w13,w94],[w91,w0,w8,w13,w15,w94],[w92,w126,w0,w8,w15,w94],[w137,w0,w8,w3,w15,w94],[w126,w0,w8,w166,w15,w94],[w126,w0,w8,w3,w147,w94],[w120,w126,w0,w8,w3,w94],[w120,w126,w0,w8,w3],[w167,w0,w8,w3,w13,w94],[w168,w0,w8,w3,w13,w94],[w120,w0,w8,w3,w147,w94],[w0,w8,w3,w13,w169,w94],[w153,w0,w8,w13,w94,w96],[w170,w0,w8,w3,w13,w94],[w171,w0,w8,w13,w94],[w0,w8,w3,w13,w172,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 24) (nx := s20_x_4) (decHints s20_P 71 [3784454744632488031,15425414180678749469,1090699033743333910,1148697247190147327,1755196044958560510,1666920588412147754,133]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_4 : List (List Nat) := [[w173,w0,w8,w3,w13,w94],[w0,w8,w3,w147,w94,w123],[w173,w0,w8,w3,w147,w94],[w155,w0,w8,w3,w147,w94],[w92,w174,w0,w8,w13,w94],[w0,w8,w132,w13,w94,w123],[w137,w0,w8,w3,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 24) (nx := s20_x_4) (decHints s20_P 17 [18191641613890068824,109679]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := ((s20_d_5_0 ++ s20_d_5_1) ++ (s20_d_5_2 ++ (s20_d_5_3 ++ s20_d_5_4)))
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append s20_l_5_0 s20_l_5_1) (LevelN_append s20_l_5_2 (LevelN_append s20_l_5_3 s20_l_5_4)))
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 103 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w0,w8,w3,w13,w80,w94],[w0,w8,w3,w13,w94,w119],[w143,w0,w8,w3,w13,w94],[w9,w73,w8,w3,w13,w94],[w73,w125,w8,w3,w13,w94],[w73,w0,w8,w13,w15,w94],[w73,w0,w8,w13,w94,w96],[w73,w0,w8,w3,w13,w94,w123],[w126,w73,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w94,w175],[w0,w8,w3,w176,w13,w94],[w92,w25,w0,w8,w13,w94],[w177,w9,w0,w8,w3,w13,w94],[w9,w0,w8,w130,w3,w13,w94],[w118,w9,w0,w8,w3,w13,w94],[w118,w0,w8,w3,w13,w94],[w9,w0,w8,w3,w13,w94,w148],[w0,w8,w3,w13,w94,w148],[w149,w9,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 103) (nx := s20_x_5) (decHints s20_P 524 [2455044688453943834,4846755121218291109,12801953612459807250,14702204083004554184,11897976543840514096,13848622597836735877,5778963927240756680,14137661286981963393,12253749363894981790,3404792003740930785,18218137145183437823,6610231312809738226,1018871384483492322,3110582924110658651,5614596940381301555,16945685521979222784,12205866986711851,13988586351403024919,2388909863662205985,8072368205619884034,6710951690232819982,1300978932081963147,13924883421102630064,15101201842798006783,15698507846445438771,17807796087852764273,16150050511012590869,1156218940584898608,11206509985354584851,10377296503040078376,15138589769577275968,10377040170004120103,2423436100465271319,2735011376553591201,13365387042279866179,9923775905998128123,4448165097471213912,18274371006157089195,2277084456036374891,17931579115201410098,14472556835225476929,1769217037526686153,15903128673332621328,15905224316815829913,6420954]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w149,w0,w8,w3,w13,w94],[w9,w0,w8,w3,w13,w128,w94],[w0,w8,w3,w13,w128,w94],[w135,w9,w8,w3,w13,w94],[w9,w0,w8,w3,w15,w94],[w9,w0,w8,w178,w3,w13,w94],[w92,w9,w0,w8,w3,w13,w94],[w9,w0,w8,w3,w94,w123],[w135,w125,w8,w3,w13,w94],[w125,w0,w8,w3,w144,w13,w94],[w179,w125,w0,w8,w3,w13,w94],[w125,w0,w8,w3,w13,w124,w94],[w0,w8,w3,w13,w124,w94],[w125,w0,w8,w3,w13,w15,w94],[w86,w125,w0,w8,w3,w13,w94],[w125,w0,w8,w3,w13,w94,w96],[w92,w125,w0,w8,w3,w13,w94],[w125,w0,w8,w3,w13,w94,w123],[w88,w135,w0,w8,w3,w13,w94],[w135,w0,w8,w3,w159,w13,w94],[w160,w135,w0,w8,w3,w13,w94],[w135,w0,w8,w161,w3,w13,w94],[w135,w0,w8,w3,w13,w134,w94],[w0,w8,w3,w13,w134,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 103) (nx := s20_x_5) (decHints s20_P 457 [1539299686040907791,12326617249909441375,14644489702792207517,17597287339405192651,13363293029405079139,17983798315781061851,6438063178495269221,1193479599954704824,3357256746779492377,6583015775199618107,4044111464141398516,13267483527566466963,1097507184248484787,3743091514271876019,2045134646008754978,7070917231354192834,12822382498351177570,10660882425556758807,13627639855679927883,17703669328126457397,17518886418653646806,13818839105493244275,6987250418228197303,5995489736539922678,16283250107035597243,8032655617761710905,12689749102583156894,13335623303357471538,12732970600075501458,7744902160441962737,7731678897040473267,8140340462825305451,7256218405777244492,17581452882499064848,2387194745430210291,13839969234526608139,13308612683374310864,12687052129186814770,17301434771456805778,1349025697142348785,797140394057990906,8178268690173718811,12732009370023039728,11669971173293105905,3671439949884496787,3411515167684669999,88705240256411731,4842560658028350209]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w149,w135,w0,w8,w3,w13,w94],[w135,w0,w8,w3,w13,w15,w94],[w135,w86,w0,w8,w3,w13,w94],[w135,w0,w8,w178,w3,w13,w94],[w135,w0,w8,w3,w13,w94,w96],[w135,w92,w0,w8,w3,w13,w94],[w135,w180,w0,w8,w3,w13,w94],[w135,w0,w8,w3,w13,w94,w123],[w135,w126,w0,w8,w3,w13,w94],[w84,w0,w8,w3,w13,w94],[w92,w0,w8,w13,w15,w94],[w126,w0,w8,w3,w15,w94],[w0,w8,w3,w13,w164,w94],[w120,w0,w8,w3,w13,w94],[w153,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w154,w94],[w0,w8,w178,w13,w94,w96],[w0,w8,w178,w3,w13,w94,w123],[w140,w0,w8,w3,w13,w94],[w140,w8,w3,w13,w94],[w91,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 103) (nx := s20_x_5) (decHints s20_P 494 [2285007672075571956,17299652433441241812,9160595484897899556,6999179101310398642,12731710717221863755,4031707872643581713,17434296660807195403,8209296807810763547,4373914717470984987,13137547329241543439,14265245759249101716,17690019636432876936,130392329480337762,2188500237992030752,4679828311709589831,1657501074915265887,8430562567849832962,1342337542526214630,8427965680634515268,2806146149391475782,2306774928666631095,290965453073307474,3980386862385412,8135898916659082799,297820552591327317,17316254745317887856,17357436484921196612,1538558171274178326,11543575015693697331,1918781490989028321,1097048455208637551,1754251363650445877,657843459680248232,2386468016898535492,96528393580839282,10020374304633484875,16659117671416071000,6637780148811692209,796981140978667403,6637780148811669106,17503026800610716620,6490001673155633328,2281060099555885445,2242524394162225997,8152787470]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_3 : List (List Nat) := [[w0,w8,w3,w13,w147,w94],[w0,w8,w3,w147,w94],[w92,w180,w0,w8,w13,w94],[w92,w0,w8,w3,w13,w94,w123],[w92,w126,w0,w8,w3,w13,w94],[w174,w0,w8,w3,w13,w94],[w127,w0,w8,w3,w13,w94,w123],[w127,w0,w8,w3,w13,w94],[w149,w0,w8,w3,w13,w94,w123],[w0,w8,w181,w3,w13,w94,w123],[w182,w0,w8,w3,w13,w94,w123],[w126,w0,w8,w3,w94,w123],[w126,w137,w0,w8,w3,w13,w94],[w137,w0,w8,w3,w13,w94],[w126,w0,w8,w166,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 103) (nx := s20_x_5) (decHints s20_P 318 [4287192923100029210,9595518317542653215,1315687580020614529,16258346518408500466,18266530804334580259,1279292017061482432,1302153931763474722,6264535734320947730,3058190879717073265,5282523769827586304,17633316650524557828,6269052804461065376,4765987096593133445,43103054865044273,4127069014024714018,68905358641839167,6060836747284427,17639772032620653361,15056993136312810257,17459159212321631052,14662314056886792183,10733404000384076717,2181602202364221954,10611644458132215445,6454984985583514361,3530845572054288431,10642263979151575979,3419063020342440697,2378362098816906744,477983904950]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := ((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ s20_d_6_3))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 s20_l_6_3))
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 79 = s20_d_6.length := by decide +kernel
def s20_d_7_0 : List (List Nat) := [[w73,w0,w8,w3,w13,w94],[w25,w0,w8,w3,w13,w94],[w9,w0,w8,w3,w13,w94],[w125,w0,w8,w3,w13,w94],[w135,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w15,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 79) (nx := s20_x_6) (decHints s20_P 404 [3852971421652316931,18090418885658493454,3727922969553060065,12038440043882341228,72382775157004914,5778180728531456460,288480330371860480,3661673732784786946,17503026800613011534,3594451682741837832,6235346411244025396,14758545653128765885,5635654397717761987,13039664570103423932,15294759474426692070,4558805140391267910,13067527519019929154,6852597061543467905,11516899730181261570,4024497797145586492,13415971549481201843,17343847251690320304,18002781271940078482,7059837989533870881,10029264928600045931,17366149939415712184,4558681934137782325,16060755122937878006,12807163165401404209,17346510182954496432,17415615180842933186,17442225448651013042,17561856272552431408,2180270517836478032,14542983027912279149,17610272899126292977,7522533535683568664,2162541467864557416,2236669632822119455,188681741]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := [[w86,w0,w8,w3,w13,w94],[w0,w8,w178,w3,w13,w94],[w0,w8,w3,w13,w94,w96],[w92,w0,w8,w3,w13,w94],[w180,w0,w8,w3,w13,w94],[w0,w8,w3,w13,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 79) (nx := s20_x_6) (decHints s20_P 427 [7387685861018710546,2381877691459851912,17430093841529989730,2189427197523554081,2370020283666555876,16244731963808682528,18361756228058870064,9318325388850336275,8147599965028450647,2170475685459633962,2107418552419877921,8750246106819928065,1120043847282199744,1009651081019328691,8350287247622734595,577876944839339822,16306985865224265224,3522097491750028289,1693784542924828977,1828445991462822229,1256752403647316257,14213115366235827200,8142570734410809584,17303136645694296353,1089922915737014977,166355022890741544,296680466743328773,551393979107905026,4470299750021849630,2319210916399182818,5166229938743997982,8900229650194775838,8866925706527044655,7867616905453711203,5217531667368047918,151819638105063198,1100163586162038319,3657]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := [[w126,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 79) (nx := s20_x_6) (decHints s20_P 70 [17745575953334711241,151247206329243106,3414261303745007362,12362913875778870894,17743692041792427279,17478721546653656802,15706947994130]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := (s20_d_7_0 ++ (s20_d_7_1 ++ s20_d_7_2))
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append s20_l_7_0 (LevelN_append s20_l_7_1 s20_l_7_2))
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 13 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 13) (nx := s20_x_7) (decHints s20_P 37 [4234302821009555941,6798277658195444668,4818227915207244872,775404]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 915111502102602
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,7,[1,0,4,2],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,7,[1,0,4,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,14,16,17],[0,2,4,5,7,8,9,10,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,64,16384,65536,131072]
def s21_QM : List Nat := [1,4,16,32,128,256,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [110560]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 2024132187730160
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,7,[2,1,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,12,13,16,17,18],[0,1,2,3,8,9,10,11,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,4096,8192,65536,131072,262144]
def s22_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [126944]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 12680078233500692472
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,2,[2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[2]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,8,2,6,12,9,15,3,4,5,7,13,14,16,10],[11,19]]
def s23_d_3 : List (List Nat) := [[w0,w8,w3,w80],[w34,w0,w8,w13],[w0,w8,w117,w15],[w183,w8,w3,w13],[w109,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [3]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 5 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w73,w0,w8,w3,w13],[w0,w8,w3,w14,w13],[w9,w0,w8,w3,w13],[w74,w0,w8,w3,w13],[w0,w8,w117,w3,w13],[w0,w8,w3,w13,w15],[w86,w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 5) (nx := s23_x_3) (decHints s23_P 24 [119628033610175489,24518674]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 7 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 7) (nx := s23_x_4) (decHints s23_P 24 [12838385292134060512,6175755465467629571,107]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 110339874523447688
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,128,256]
def s24_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 3 13 8192 67117057 549755813887 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [53216]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 110507000290908552
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,6,[4,2,0,1],true) := mkSlice (w := 8) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[4,2,0,1],true),(18446462603027742720,6,[0,1,2,3],false),(16557098929935,4,[0,1,3],false),(264913582878960,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(1,[(0,0,1)]),(3,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(2,[(0,2,3)]),(1,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(1,2,3)]),(2,[(0,2,3),(1,2,3)]),(1,[(2,0,1)]),(2,[(2,2,3)]),(1,[(2,0,1),(3,4,2)]),(0,[(2,0,1),(3,4,2)]),(3,[(2,0,1),(3,4,3)]),(1,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(3,4,2)]),(3,[(3,0,1),(3,4,3)]),(3,[(2,0,1)]),(2,[(2,2,3),(3,4,0)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[],[0]],[3,7,8,11,12,15,19,23,24],[0,1,2,4,5,6,9,10,13,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,256,2048,4096,32768,524288,8388608,16777216]
def s25_QM : List Nat := [1,2,4,16,32,64,512,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 28 28 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,3,1,4,28,7,10,12,19,6,14,29,13,31,8],[15,18,30,17,39,23,24,16,35,33,34,36,11,37,20,21],[22,25,5,27,9,32,41,26,43]]
def s25_d_3 : List (List Nat) := [[w76,w184,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w76,w0,w185,w3,w94],[w186,w0,w3,w13,w94],[w186,w76,w3,w13,w94],[w186,w4,w3,w13,w94],[w0,w185,w187,w8,w3],[w26,w0,w185,w3,w94],[w0,w188,w185,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 1 [5]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 7 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w26,w76,w8,w3,w13,w94],[w76,w0,w4,w3,w13,w94],[w76,w4,w3,w13,w94],[w26,w0,w4,w3,w13,w94],[w26,w0,w8,w24,w3,w94],[w0,w185,w8,w3,w94],[w26,w0,w8,w189,w3,w13],[w26,w5,w0,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 7) (nx := s25_x_4) (decHints s25_P 47 [7112230229583321952,13308900146390021675,13086154624750956648,13454169337736444606,12806470169440992187,14]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 8 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w76,w0,w8,w3,w13,w94],[w0,w8,w4,w3,w13,w94],[w26,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 8) (nx := s25_x_5) (decHints s25_P 113 [9226202406077598837,889375996449540113,5450686545067018827,12810968216591514056,3868604566378427833,4766157582945487630,4298065493661276939,1016001550926393355,6075268910482704812,13229735910538271547,10054518]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 3 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 3) (nx := s25_x_6) (decHints s25_P 30 [2166477917775180213,135703996604088802,266609754926]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 17221764566757670816
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,6,24,28])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,64,16777216,268435456]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [143328]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 571965880182769648
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,256,512,1024]
def s27_QM : List Nat := [1,2,4,8,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2784]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 17919840513665536
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[9,11,13,15,16,17,18,19,20,21],[0,1,2,3,4,5,6,7,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [512,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s28_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [3808]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 7318461065330714
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s14_B s14_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16]
def s29_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 3 13 8192 67117057 549755813887 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w8,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2016]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 11891398645792554
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,3,4,2],false) := mkSlice (w := 2) s30_B s11_B s11_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,4,[0,3,4,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,8,9,10,11,12,13,17,19,21],[0,2,4,6,7,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,131072,524288,2097152]
def s30_QM : List Nat := [1,4,16,64,128,16384,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def stop_T : Nat := 74596950788887944
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,0,8),(4,0,16),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,4,0,2,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,9,[1,2,4,3,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,1,0,5,4],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,2,0,4,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,5,4,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,7,[1,4,0,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592318504960,7,[1,4,0,3],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4042322160,7,[1,3,4,0],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (252645135,7,[1,4,0,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757395255531667456,7,[0,2,4,3],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,3,5,0,1],true) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71776119077928960,6,[2,5,0,1],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214277877760,6,[0,1,4,2],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,5,4],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (15728880,5,[0,1,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681808895,6,[1,2,5,0,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545447116,5,[2,5,0,3],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (264913582878960,5,[1,0,5,3],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,5,3,4],false) := mkSlice (w := 6) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,3,0,1],true) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (281470681743360,5,[1,0,2,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4294901760,5,[0,1,2,3],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (868082073854803968,4,[0,4,3],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (225176545394688,4,[0,2,3],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3855,4,[1,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (61680,4,[1,3,0],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (252641280,4,[3,0,1],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (16557098926080,4,[1,3,0],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1085086035219578880,4,[3,0,1],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (16711680,4,[2,0,1],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (71776119061217280,4,[2,0,1],true) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (211930866303168,4,[0,5,3],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (6148914691236517205,5,[3,2,5,4,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,4,1,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,4,1,2],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (361700864106168320,3,[3,4,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1347440720,3,[3,4,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (84215045,3,[3,4,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,9,[1,4,0,2,3],false),(4294967295,9,[1,2,4,3,0],false),(17361641481138401520,8,[3,1,0,5,4],false),(14757395258967641292,8,[5,2,0,4,3],false),(71777214294589695,8,[0,1,5,4,2],false),(1085102592571150095,7,[1,4,0,3],false),(1085102592318504960,7,[1,4,0,3],false),(4042322160,7,[1,3,4,0],false),(252645135,7,[1,4,0,3],false),(14757395255531667456,7,[0,2,4,3],false),(18446462603027742720,7,[2,3,5,0,1],true),(71776119077928960,6,[2,5,0,1],true),(71777214277877760,6,[0,1,4,2],false),(16711935,6,[0,1,4,2],false),(67555025218437360,6,[0,1,5,4],false),(3435973836,6,[0,2,3,4],false),(15728880,5,[0,1,4],false),(281470681808895,6,[1,2,5,0,3],false),(225176545447116,5,[2,5,0,3],false),(264913582878960,5,[1,0,5,3],false),(13889313184910721216,5,[0,5,3,4],false),(18446462598732840960,5,[2,3,0,1],true),(281470681743360,5,[1,0,2,3],false),(4294901760,5,[0,1,2,3],true),(868082073854803968,4,[0,4,3],false),(4222189076152335,4,[0,1,4],false),(225176545394688,4,[0,2,3],false),(983055,4,[0,1,4],false),(4222189075169280,4,[0,1,4],false),(3855,4,[1,3,0],false),(61680,4,[1,3,0],false),(252641280,4,[3,0,1],true),(16557098926080,4,[1,3,0],false),(1085086035219578880,4,[3,0,1],true),(16711680,4,[2,0,1],true),(71776119061217280,4,[2,0,1],true),(3233857728,4,[0,3,4],false),(202116108,4,[0,4,3],false),(211930866303168,4,[0,5,3],false),(6148914691236517205,5,[3,2,5,4,1],false),(5787213827046133840,4,[3,4,1,5],false),(6148914689804861440,4,[3,4,1,2],false),(361700864106168320,3,[3,4,1],false),(1347440720,3,[3,4,1],false),(84215045,3,[3,4,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(9,[(2,0,1)]),(2,[(2,1,2)]),(7,[(2,0,3)]),(2,[(2,1,2),(1,0,4)]),(6,[(2,0,2),(1,1,3)]),(2,[(2,0,4),(2,1,2)]),(6,[(3,1,3),(2,0,2)]),(6,[(0,0,2)]),(6,[(2,0,2),(1,4,3)]),(8,[(2,0,2),(1,4,3)]),(3,[(0,1,2)]),(3,[(0,1,2),(3,2,4)]),(9,[(0,0,1)]),(29,[(0,0,2)]),(6,[(1,2,3),(3,4,0)]),(6,[(2,0,2)]),(8,[(2,0,2)]),(6,[(0,0,2),(1,4,3)]),(8,[(0,0,2),(1,4,3)]),(6,[(0,0,2),(1,2,3)]),(8,[(0,0,2),(1,2,3)]),(1,[(2,0,4),(0,0,4)]),(4,[(3,0,1),(0,0,1)]),(4,[(3,0,1),(0,0,1),(2,0,4)]),(3,[(2,2,4)]),(3,[(3,2,4)]),(3,[(1,2,4),(2,5,3)]),(9,[(1,0,3),(2,4,2)]),(4,[(3,0,1)]),(9,[(1,0,3)]),(1,[(2,0,4)]),(3,[(1,2,3)]),(1,[(0,0,4)]),(0,[(2,1,2),(0,5,0)]),(1,[(2,0,4),(0,5,2)]),(1,[(0,0,4),(1,5,3)]),(2,[(0,1,2),(1,5,0)]),(3,[(1,2,4)]),(3,[(1,2,4),(1,2,3)]),(0,[(0,0,2),(2,5,4)]),(0,[(2,0,4),(0,5,2)]),(1,[(0,0,4),(2,5,3)]),(1,[(2,0,3),(0,5,4)]),(3,[(2,2,4),(1,2,3)]),(3,[(2,2,4),(1,3,4)]),(3,[(2,2,4),(1,3,4),(1,2,3)]),(3,[(1,2,4),(2,5,4)]),(3,[(0,2,4),(3,5,2)]),(4,[(0,0,1)]),(4,[(2,0,1),(3,5,0)]),(6,[(2,0,3),(0,4,2)]),(9,[(2,0,3)]),(9,[(1,0,3),(2,4,3)]),(9,[(0,0,3),(3,4,0)]),(12,[(0,0,1)]),(13,[(0,0,1)]),(14,[(0,0,1)]),(15,[(2,0,2)]),(16,[(0,0,1)]),(2,[(0,1,2)]),(2,[(2,1,2),(3,5,1)]),(10,[(0,3,4)]),(11,[(0,2,3)]),(11,[(0,2,3),(1,2,3)]),(1,[(3,3,4),(0,0,4)]),(4,[(3,0,1),(3,5,3)]),(10,[(3,3,4)]),(9,[(2,0,2)]),(10,[(3,3,4),(0,3,4)]),(9,[(1,0,2)]),(1,[(2,0,4),(3,5,2)]),(3,[(1,2,4),(0,1,2)]),(4,[(1,0,1),(2,5,0)]),(11,[(3,2,3)]),(14,[(3,0,1)]),(11,[(3,2,3),(0,2,3)]),(1,[(0,0,4),(1,3,4)]),(1,[(0,0,4),(1,3,4),(2,0,4)]),(1,[(2,0,4),(1,3,4)]),(4,[(3,0,1),(2,0,1)]),(9,[(1,0,3),(2,4,1)]),(3,[(0,2,4)]),(1,[(0,0,4),(1,2,4)]),(1,[(2,2,4),(0,0,4),(2,0,4)]),(1,[(2,2,4),(0,0,4)]),(6,[(2,1,2),(0,0,2)]),(0,[(0,0,2),(1,1,4)]),(1,[(0,0,4),(1,2,3)]),(9,[(1,2,3),(2,4,0)]),(9,[(1,2,3),(0,4,0)]),(0,[(2,0,2),(1,1,4)]),(1,[(2,0,4),(1,2,3)]),(0,[(0,0,2),(1,1,4),(2,0,2)]),(1,[(0,0,4),(1,2,3),(2,0,4)]),(0,[(3,1,4),(0,0,2)]),(1,[(3,2,3),(0,0,4)]),(0,[(3,1,4),(0,0,2),(2,0,2)]),(1,[(3,2,3),(0,0,4),(2,0,4)]),(3,[(1,2,4),(2,2,3)]),(3,[(1,2,4),(1,5,3)]),(9,[(1,0,2),(1,0,3)]),(9,[(1,0,3),(1,2,3)]),(3,[(1,3,4)]),(6,[(0,0,2),(1,1,3)]),(3,[(3,2,4),(1,5,2)]),(11,[(2,2,3),(3,4,2)]),(14,[(3,0,1),(3,4,1)]),(1,[(0,0,2),(1,5,4)]),(3,[(2,2,3),(1,5,3)]),(4,[(0,1,3),(1,5,0)]),(10,[(1,3,4)]),(10,[(2,3,4),(1,5,4)]),(11,[(1,2,3)]),(11,[(3,2,3),(1,4,2)]),(14,[(0,1,3),(1,4,0)]),(1,[(0,0,2)]),(14,[(0,1,3)]),(3,[(1,2,4),(1,3,4)]),(3,[(1,2,4),(3,3,4)]),(6,[(1,2,3),(0,4,0)]),(2,[(1,0,4)]),(11,[(3,0,2),(0,4,3)]),(0,[(1,1,4),(0,5,0)]),(1,[(1,2,3),(0,5,0)]),(9,[(1,2,3)]),(0,[(1,1,4)]),(1,[(1,2,3)]),(1,[(3,3,4),(3,5,0)]),(9,[(2,0,3),(1,2,3)]),(1,[(0,0,4),(0,0,2)]),(9,[(1,0,2),(0,0,3)]),(3,[(1,2,3),(1,3,4)]),(9,[(1,0,2),(1,2,3)]),(9,[(1,0,2),(1,2,3),(0,0,3)]),(9,[(2,0,3),(1,0,2)]),(10,[(2,3,4),(3,5,3)]),(15,[(1,2,3)]),(31,[(0,1,2)]),(3,[(1,3,4),(0,2,4)]),(30,[(0,0,2)]),(10,[(3,1,4),(3,5,3)]),(11,[(2,2,3)]),(21,[(3,1,3),(3,4,2)]),(12,[(3,0,1),(3,4,1)]),(16,[(3,0,1),(3,3,1)]),(20,[(2,0,2)]),(21,[(1,2,3)]),(9,[(1,0,2),(1,2,3),(2,0,3)]),(3,[(2,2,4),(2,2,3)]),(3,[(2,2,4),(2,2,3),(3,3,4)]),(9,[(0,0,3)]),(1,[(0,0,2),(1,2,3)]),(9,[(1,2,3),(0,0,3)]),(18,[(2,2,3)]),(38,[(2,0,2)]),(3,[(1,3,4),(2,5,2)]),(14,[(3,0,3),(0,1,3)]),(18,[(3,2,3)]),(38,[(3,0,2)]),(12,[(0,0,1),(3,0,2)]),(3,[(2,2,4),(3,3,4)]),(0,[(1,1,4),(2,5,2)]),(1,[(1,2,3),(2,5,4)]),(2,[(1,0,4),(2,5,2)]),(12,[(3,0,2)]),(14,[(3,0,3)]),(16,[(3,0,2)]),(18,[(2,2,3),(3,2,3)]),(1,[(0,2,4),(3,5,0)]),(0,[(1,2,4)]),(0,[(2,2,4),(1,5,4)]),(1,[(1,3,4)]),(1,[(3,3,4),(1,5,3)]),(6,[(1,2,3)]),(8,[(1,2,3)]),(0,[(1,1,2),(0,5,0)]),(1,[(1,2,4),(0,5,0)]),(2,[(1,2,4),(0,5,1)]),(9,[(1,0,1),(1,0,2)]),(38,[(1,0,1)]),(9,[(3,0,2),(1,4,3)]),(0,[(2,2,4)]),(1,[(3,3,4)]),(6,[(2,2,3)]),(4,[(2,0,1)]),(1,[(0,0,2),(1,3,4)]),(4,[(0,0,4)]),(4,[(0,0,4),(2,0,1)]),(0,[(1,2,4),(2,5,3)]),(4,[(2,0,4),(2,0,1)]),(9,[(3,0,3),(1,0,3)]),(13,[(2,0,1)]),(9,[(3,0,3)]),(15,[(3,0,2)]),(1,[(0,0,2),(1,3,4),(0,0,4)]),(9,[(1,2,3),(1,4,0)]),(11,[(0,0,2)]),(11,[(3,0,2),(0,2,3)]),(4,[(0,0,4),(3,0,1)]),(4,[(0,0,1),(0,0,4)]),(3,[(1,3,4),(3,2,4)]),(1,[(1,3,4),(1,2,3),(0,0,4)]),(9,[(2,0,3),(1,4,2)]),(12,[(0,1,2),(1,4,0)]),(1,[(3,3,4),(0,0,2)]),(0,[(2,2,4),(1,1,4)]),(1,[(3,3,4),(1,2,3)]),(22,[(2,1,3)]),(3,[(2,2,3),(2,5,4)]),(3,[(1,3,4),(3,5,2)]),(1,[(0,0,4),(0,0,2),(3,3,4)]),(9,[(1,2,3),(2,4,1)]),(1,[(0,0,4),(1,2,3),(3,3,4)]),(12,[(0,0,1),(3,4,2)]),(0,[(0,1,2)]),(1,[(0,2,4)]),(0,[(0,1,2),(1,5,4)]),(1,[(0,2,4),(1,5,3)]),(1,[(0,0,4),(0,2,4)]),(0,[(1,1,2)]),(1,[(1,2,4)]),(1,[(0,0,2),(1,2,4),(0,0,4)]),(0,[(3,1,2)]),(1,[(3,2,4)]),(0,[(2,1,2),(1,5,4)]),(1,[(2,2,4),(1,5,3)]),(0,[(2,1,2)]),(1,[(2,2,4)]),(0,[(2,1,2),(1,1,4)]),(1,[(2,2,4),(1,2,3)]),(1,[(2,2,4),(1,2,3),(0,0,4)]),(9,[(1,1,2),(2,4,0)]),(10,[(0,3,4),(1,3,4)]),(9,[(1,0,2),(2,4,3)]),(3,[(1,2,3),(3,5,4)]),(29,[(3,0,2)]),(3,[(2,2,3)]),(3,[(2,2,3),(3,3,4)]),(3,[(3,2,4),(1,5,3)]),(10,[(2,3,4)]),(1,[(0,0,2),(1,2,3),(0,0,4)]),(3,[(3,3,4)]),(1,[(2,2,3),(0,0,4)]),(0,[(1,1,4),(0,5,2)]),(1,[(1,2,3),(0,5,4)]),(3,[(1,3,4),(1,5,2)]),(3,[(3,1,2),(2,2,4)]),(3,[(3,1,2),(2,2,4),(3,2,4)]),(1,[(2,0,4),(1,5,3)]),(7,[(2,0,3),(1,4,1)]),(9,[(2,0,1),(2,0,3)]),(3,[(2,2,4),(0,1,2)]),(9,[(2,0,1),(1,2,3)]),(10,[(3,3,4),(1,5,0)]),(3,[(3,1,2)]),(3,[(3,1,2),(3,2,4)]),(9,[(1,0,3),(2,0,1)]),(11,[(3,2,3),(1,4,0)]),(16,[(3,0,1),(1,3,2)]),(7,[(1,1,3),(3,4,0)]),(3,[(1,2,4),(3,1,2)]),(2,[(3,0,1),(1,5,2)]),(14,[(1,0,1)]),(14,[(1,0,1),(0,0,1)]),(9,[(3,0,3),(2,0,1)]),(16,[(1,0,1)]),(1,[(1,3,4),(3,5,0)]),(1,[(2,0,3),(2,5,4)]),(1,[(2,0,4),(2,5,3)]),(4,[(3,0,1),(3,5,4)]),(11,[(3,2,3),(3,4,0)]),(20,[(1,0,2),(2,4,3)]),(3,[(1,2,4),(0,5,3)]),(9,[(1,0,3),(0,4,2)]),(26,[(2,0,1)]),(9,[(2,0,1),(2,0,2)]),(7,[(2,0,3),(1,4,2)]),(9,[(1,0,2),(2,0,1)]),(7,[(1,2,3),(3,4,0)]),(7,[(2,0,3),(1,1,3)]),(7,[(3,1,3),(2,0,3)]),(3,[(3,1,2),(0,2,4)]),(7,[(2,0,3),(2,0,1)]),(38,[(0,0,2)]),(7,[(1,1,2),(2,0,3)]),(9,[(3,2,3),(2,0,1)]),(7,[(2,1,2),(2,0,3)]),(3,[(0,1,2),(2,2,4),(3,2,4)]),(9,[(0,0,1),(2,0,3)]),(33,[(3,1,2),(1,3,0)]),(4,[(3,0,1),(1,1,2)]),(12,[(3,0,1)]),(14,[(3,0,1),(1,1,2)]),(33,[(3,1,2)]),(8,[(1,2,3),(3,4,0)]),(6,[(2,0,3),(1,4,2)]),(3,[(3,2,4),(0,1,2),(1,2,4)]),(8,[(1,2,3),(0,4,0)]),(14,[(3,0,1),(3,4,3)]),(3,[(0,1,2),(1,2,3)]),(9,[(1,0,2),(2,4,2)]),(10,[(3,3,4),(3,0,3)]),(6,[(2,0,2),(1,2,3)]),(8,[(2,0,2),(1,2,3)]),(9,[(0,0,1),(1,0,3)]),(3,[(0,1,2),(0,2,4)]),(8,[(2,2,3),(2,0,2)]),(3,[(0,1,2),(2,2,3)]),(26,[(0,0,1)]),(29,[(2,0,2)]),(26,[(0,0,1),(3,3,2)]),(9,[(3,0,3),(0,0,1)]),(6,[(2,0,2),(2,0,3)]),(8,[(2,0,2),(2,0,3)]),(6,[(2,0,3)]),(29,[(2,0,1)]),(3,[(0,1,2),(1,3,4)]),(8,[(1,1,3),(2,0,2)]),(8,[(3,1,3),(2,0,2)]),(3,[(3,3,4),(0,1,2)]),(3,[(2,2,4),(3,2,4)]),(3,[(0,0,2),(2,2,4),(3,2,4)]),(9,[(3,0,3),(2,0,3)]),(15,[(3,0,2),(2,0,2)]),(1,[(2,0,3),(2,0,4)]),(12,[(3,0,2),(3,0,1)]),(4,[(1,0,1),(0,0,1)]),(13,[(1,0,1),(0,0,1)]),(1,[(1,3,4),(0,5,0)]),(3,[(1,2,4),(2,5,1)]),(32,[(2,0,2)]),(3,[(1,2,4),(0,5,1)]),(12,[(3,0,1),(3,4,2)]),(1,[(2,0,4),(0,2,4)]),(1,[(2,0,4),(2,2,4)]),(1,[(2,0,3),(1,5,4)]),(4,[(1,0,1)]),(1,[(2,2,4),(3,5,0)]),(1,[(3,3,4),(2,0,4)]),(1,[(2,0,3),(3,5,4)]),(6,[(2,0,3),(3,4,2)]),(12,[(2,0,1)]),(14,[(2,0,1)]),(15,[(0,0,2)]),(1,[(2,0,4),(1,5,2)]),(30,[(2,0,2)]),(1,[(2,0,4),(2,5,2)]),(3,[(1,2,4),(0,2,4)]),(1,[(2,0,4),(1,3,4),(3,3,4)]),(1,[(2,0,4),(1,3,4),(2,0,3)]),(1,[(2,0,3),(1,3,4)]),(6,[(2,0,3),(1,2,3)]),(0,[(1,2,4),(1,1,4)]),(1,[(1,3,4),(1,2,3)]),(6,[(1,2,3),(1,1,3)]),(3,[(1,3,4),(0,5,2)]),(15,[(1,0,2)]),(11,[(3,0,2),(3,2,3)]),(19,[(1,1,3)]),(38,[(1,0,2)]),(11,[(3,2,3),(3,1,2)]),(22,[(1,1,3)]),(18,[(0,2,3),(1,2,3)]),(1,[(1,3,4),(1,2,3),(2,0,4)]),(6,[(2,2,3),(1,1,3)]),(31,[(3,0,1)]),(1,[(2,0,4),(1,2,3),(3,3,4)]),(2,[(1,2,4)]),(1,[(1,2,4),(2,0,4)]),(2,[(2,1,2),(1,2,4)]),(6,[(2,0,2),(1,1,2)]),(2,[(2,2,4)]),(1,[(3,2,4),(2,0,4)]),(6,[(2,0,2),(2,1,2)]),(1,[(3,2,4),(2,2,4),(2,0,4)]),(6,[(2,1,2)]),(1,[(2,0,4),(2,2,4),(1,2,3)]),(14,[(3,0,1),(1,0,1)]),(9,[(3,0,3),(1,2,3)]),(9,[(0,0,3),(1,4,1)]),(11,[(3,2,3),(2,2,3)]),(1,[(2,0,3)]),(1,[(2,0,4),(1,2,3),(2,0,3)]),(1,[(2,0,3),(1,2,3)]),(14,[(0,1,3),(2,4,0)]),(13,[(3,0,1),(3,4,2)]),(0,[(3,1,4)]),(1,[(3,2,3)]),(0,[(3,1,4),(2,0,2)]),(1,[(3,2,3),(2,0,4)]),(1,[(2,2,3),(2,0,4)]),(11,[(3,0,2)]),(11,[(3,1,2),(3,0,2)]),(0,[(1,2,4),(0,1,2)]),(1,[(1,3,4),(0,2,4)]),(0,[(1,2,4),(2,1,2)]),(1,[(1,3,4),(2,2,4)]),(7,[(1,2,3),(1,4,1)]),(6,[(2,1,2),(1,2,3)]),(9,[(0,0,3),(1,0,3)]),(8,[(2,0,3),(1,2,3)]),(3,[(0,2,4),(3,5,3)]),(11,[(0,0,3)]),(3,[(2,2,3),(1,5,4)]),(1,[(0,0,2),(1,3,4),(2,0,3)]),(9,[(2,0,2),(1,0,3)]),(1,[(2,0,3),(0,0,2)]),(4,[(0,0,1),(0,0,4),(1,0,1)]),(11,[(3,0,2),(1,2,3)]),(35,[(3,0,1)]),(4,[(0,0,4),(1,0,1)]),(24,[(1,1,2)]),(6,[(1,2,3),(1,1,2)]),(1,[(0,0,2),(3,5,4)]),(1,[(0,0,2),(1,5,3)]),(11,[(1,2,3),(2,4,0)]),(11,[(3,0,2),(2,2,3)]),(1,[(1,3,4),(1,2,3),(0,0,2)]),(0,[(1,2,4),(3,5,1)]),(1,[(1,3,4),(3,5,2)]),(8,[(1,2,3),(1,1,3)]),(33,[(1,0,1)]),(0,[(1,2,4),(0,5,1)]),(6,[(2,2,3),(3,4,0)]),(8,[(2,2,3),(3,4,0)]),(7,[(3,1,3),(3,4,0)]),(12,[(3,0,1),(1,4,3)]),(9,[(1,1,3),(3,4,0)]),(33,[(3,0,1),(3,3,2)]),(0,[(2,1,2),(2,2,4)]),(1,[(2,2,4),(3,3,4)]),(0,[(2,1,2),(1,1,4),(2,2,4)]),(1,[(2,2,4),(1,2,3),(3,3,4)]),(12,[(3,0,2),(0,4,1)]),(11,[(3,0,3)]),(11,[(3,1,3),(3,0,3)]),(1,[(0,0,2),(1,2,3),(3,3,4)]),(11,[(1,1,3),(1,2,3)]),(26,[(3,1,2)]),(0,[(1,1,2),(0,1,2)]),(1,[(1,2,4),(0,2,4)]),(1,[(0,2,4),(2,0,3)]),(1,[(0,0,2),(1,2,4)]),(6,[(1,1,2)]),(1,[(3,2,4),(3,5,0)]),(2,[(2,2,4),(3,5,1)]),(0,[(2,1,2),(1,5,3)]),(0,[(3,1,2),(2,1,2)]),(1,[(3,2,4),(2,2,4)]),(1,[(2,2,4),(2,0,3)]),(1,[(2,2,4),(1,2,3),(2,0,3)]),(1,[(2,0,2)]),(1,[(2,0,2),(2,2,4)]),(13,[(3,0,1)]),(9,[(1,0,3),(0,4,1)]),(3,[(0,2,4),(3,5,1)]),(4,[(2,0,1),(3,5,4)]),(3,[(0,2,4),(1,5,3)]),(4,[(2,0,1),(3,5,3)]),(6,[(2,0,3),(1,1,3)]),(11,[(2,2,3),(1,4,0)]),(3,[(0,2,4),(3,3,4)]),(16,[(0,1,2),(1,3,0)]),(9,[(2,0,2),(1,4,3)]),(1,[(0,0,2),(1,2,3),(2,0,3)]),(11,[(1,2,3),(1,1,2)]),(9,[(2,0,2),(1,4,1)]),(9,[(1,2,3),(3,4,0)]),(31,[(1,0,2)]),(22,[(2,1,3),(3,1,3)]),(0,[(2,1,4)]),(1,[(2,2,3)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,0,2),(3,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,8,10,12,14,16,19,20,28,35,39,40,42,48,51],[0,1,2,4,6,11,15,17,18,23,26,30,32,34,43,44])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,256,1024,4096,16384,65536,524288,1048576,268435456,34359738368,549755813888,1099511627776,4398046511104,281474976710656,2251799813685248]
def stop_QM : List Nat := [1,2,4,16,64,2048,32768,131072,262144,8388608,67108864,1073741824,4294967296,17179869184,8796093022208,17592186044416]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 519 519 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[18,11,17,19,29,26,10,22,38,39,3,4,9,107,118,14],[21,67,12,41,23,58,0,13,34,74,1,6,40,20,24,31],[69,35,30,42,2,71,27,106,111,43,119,108,73,16,15,186],[133,59,110,76,96,93,157,146,125,32,7,354,154,72,241,89],[8,53,114,28,101,64,147,112,360,62,49,144,134,45,166,436],[173,117,240,410,56,298,314,235,212,70,36,91,302,303,169,46],[185,92,97,88,155,126,315,198,210,523,25,51,68,537,94,90],[237,524,536,184,83,376,37,211,145,317,5,301,124,535,539,338],[183,150,164,65,304,538,99,254,318,63,54,229,347,468,540,103],[113,195,353,365,404,60,218,572,116,81,526,531,542,247,367,519],[541,544,149,143,520,521,522,527,534,543,550,396,104,528,545,564],[570,603,616,372,637,715,286,340,392,525,192,547,548,555,575,630],[633,636,437,292,179,177,1071,306,52,529,559,569,574,584,608,617],[638,33,55,381,530,560,561,563,565,571,573,582,586,296,624,120],[631,390,660,399,483,100,339,351,102,131,532,533,224,557,562,567],[583,589,591,602,611,625,189,652,659,444,357,135,261,269,197,551],[552,577,597,599,604,607,609,610,618,619,635]]
def stop_d_3_0 : List (List Nat) := [[w190,w191,w192,w193],[w190,w194,w3,w195],[w196,w197,w3,w123],[w197,w3,w198,w123],[w190,w3,w199,w123],[w190,w200,w197,w3],[w191,w192,w3,w198],[w190,w201,w192,w3],[w190,w191,w192,w202],[w190,w191,w192,w203],[w191,w204,w192,w3],[w205,w191,w192,w3],[w190,w191,w192,w206],[w190,w191,w192,w207],[w76,w208,w202,w123],[w76,w208,w209,w123],[w76,w208,w207,w123],[w208,w3,w210,w123],[w76,w3,w211,w123],[w200,w76,w208,w3],[w76,w208,w193,w123],[w76,w208,w212,w123],[w213,w214,w0,w8],[w190,w191,w192,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w190,w191,w192,w215],[w216,w197,w3,w123],[w217,w8,w218,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ stop_d_3_1)
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 stop_l_3_1)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 27 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w190,w0,w219,w3,w195],[w9,w76,w219,w3,w195],[w3,w199,w13,w220,w94],[w221,w197,w3,w13,w94],[w192,w3,w222,w220,w123],[w0,w3,w223,w220,w123],[w200,w0,w192,w3,w220],[w221,w0,w224,w3,w94],[w190,w225,w197,w3,w123],[w190,w191,w225,w192,w3],[w76,w226,w3,w123,w195],[w227,w76,w192,w3,w195],[w190,w191,w192,w3,w228],[w190,w229,w230,w3,w195],[w190,w191,w8,w193,w94],[w190,w231,w192,w3,w195],[w190,w232,w0,w3,w195],[w190,w197,w3,w233,w123],[w190,w191,w192,w3,w233],[w0,w226,w3,w123,w195],[w190,w234,w197,w3,w123],[w190,w235,w197,w3,w123],[w190,w236,w192,w3,w195],[w190,w226,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 5 [3102404477096997087,2415]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w226,w197,w3,w123,w195],[w196,w197,w3,w13,w94],[w190,w237,w197,w3,w123],[w197,w3,w198,w13,w94],[w190,w3,w199,w13,w94],[w190,w197,w238,w3,w123],[w190,w192,w239,w3,w195],[w190,w191,w234,w192,w3],[w190,w235,w191,w192,w3],[w0,w192,w3,w198,w123],[w190,w192,w3,w222,w123],[w190,w0,w3,w223,w123],[w190,w191,w192,w238,w3],[w190,w200,w0,w192,w3],[w190,w191,w192,w3,w240],[w190,w227,w192,w3,w195],[w190,w191,w192,w3,w241],[w190,w242,w191,w192,w3],[w243,w190,w191,w192,w3],[w190,w191,w192,w3,w244],[w245,w190,w191,w192,w3],[w190,w191,w230,w3,w195],[w190,w191,w8,w202,w94],[w190,w191,w8,w203,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 29 [18117949395472677487,17994623241875242978,17725745796206256098,2878042532866907995,18190033330544180879,39]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w246,w191,w3,w94,w195],[w191,w204,w8,w3,w94],[w205,w191,w8,w3,w94],[w190,w191,w8,w206,w94],[w191,w8,w3,w198,w94],[w190,w201,w8,w3,w94],[w76,w247,w3,w248,w195],[w234,w76,w208,w3,w123],[w76,w208,w3,w123,w240],[w9,w229,w8,w202,w94],[w9,w232,w76,w3,w195],[w76,w208,w3,w249,w123],[w76,w208,w3,w123,w250],[w235,w76,w208,w3,w123],[w76,w208,w3,w123,w244],[w225,w76,w208,w3,w123],[w251,w208,w3,w94,w195],[w252,w76,w208,w3,w123],[w208,w3,w210,w13,w94],[w76,w3,w211,w13,w94],[w76,w208,w238,w3,w123],[w76,w208,w3,w123,w228],[w76,w208,w3,w123,w253],[w245,w76,w208,w3,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 15 [18401681622309666447,4549751899149922059,949106072560631]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w9,w229,w192,w3,w228],[w76,w192,w3,w254,w123],[w9,w192,w3,w210,w123],[w9,w76,w3,w223,w123],[w9,w200,w76,w192,w3],[w9,w229,w8,w193,w94],[w9,w229,w8,w209,w94],[w9,w229,w8,w255,w94],[w229,w8,w3,w254,w94],[w9,w256,w8,w3,w94],[w257,w76,w3,w258,w195],[w197,w3,w210,w13,w123],[w76,w3,w199,w13,w123],[w200,w76,w197,w3,w13],[w191,w192,w259,w3,w13],[w201,w76,w192,w3,w13],[w191,w192,w3,w210,w13],[w260,w261,w3,w13,w94],[w262,w261,w3,w13,w94],[w261,w3,w210,w13,w94],[w263,w1,w264,w94,w265],[w0,w1,w266,w264,w94],[w0,w1,w13,w267,w268],[w0,w8,w202,w264,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 21 [13454573654129131483,13276511623342866317,9508857499377173501,704351]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w0,w8,w270,w264,w269],[w8,w3,w222,w264,w269],[w271,w0,w8,w3,w269],[w0,w8,w272,w264,w269],[w0,w1,w273,w264,w94],[w274,w1,w222,w264,w94],[w274,w271,w0,w1,w94],[w191,w8,w202,w264,w94],[w191,w8,w206,w264,w94],[w201,w8,w3,w264,w94],[w271,w191,w8,w3,w94],[w191,w8,w272,w264,w94],[w38,w3,w222,w13,w267],[w275,w0,w219,w3,w195],[w0,w276,w3,w277,w94],[w12,w276,w38,w94,w195],[w276,w38,w3,w278,w195],[w279,w276,w38,w3,w94],[w280,w281,w8,w21,w94],[w282,w8,w3,w21,w94],[w5,w191,w283,w3,w94],[w5,w191,w3,w273,w94],[w274,w201,w5,w3,w94],[w284,w261,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w285,w197,w3,w21,w94],[w286,w197,w3,w21,w94],[w279,w274,w12,w197,w94],[w197,w3,w273,w21,w94],[w274,w3,w199,w21,w94],[w274,w287,w197,w3,w94],[w38,w3,w199,w13,w94],[w288,w289,w0,w38,w94],[w38,w3,w222,w290,w94],[w291,w0,w38,w3,w94],[w38,w192,w3,w222,w123],[w0,w38,w3,w223,w123],[w200,w0,w38,w192,w3],[w214,w0,w8,w207,w123],[w214,w8,w3,w222,w123],[w200,w214,w0,w8,w3],[w214,w0,w8,w292,w123],[w214,w0,w8,w202,w123],[w293,w0,w8,w278,w21],[w190,w197,w3,w249,w123],[w190,w191,w192,w3,w249],[w9,w226,w3,w123,w195],[w190,w191,w192,w3,w250],[w190,w191,w294,w3,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 2 [1504623]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w190,w191,w8,w209,w94],[w191,w82,w8,w209,w94],[w191,w82,w8,w202,w94],[w191,w82,w8,w206,w94],[w201,w82,w8,w3,w94],[w0,w8,w208,w209,w123],[w0,w8,w208,w207,w123],[w8,w208,w3,w222,w123],[w0,w8,w3,w211,w123],[w200,w0,w8,w208,w3],[w0,w8,w208,w202,w123],[w0,w8,w208,w212,w123],[w295,w8,w197,w3,w123],[w8,w197,w3,w254,w123],[w9,w8,w3,w199,w123],[w9,w200,w8,w197,w3],[w9,w217,w8,w207,w94],[w9,w217,w8,w202,w94],[w9,w217,w8,w209,w94],[w217,w296,w8,w3,w94],[w297,w217,w8,w3,w94],[w9,w217,w8,w298,w94],[w217,w8,w3,w254,w94],[w9,w299,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 19 [17993483940141658479,12925149562502008611,988476619211603381]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w9,w191,w192,w8,w202],[w9,w191,w192,w8,w209],[w9,w191,w192,w8,w206],[w9,w191,w192,w8,w207],[w191,w192,w8,w3,w254],[w9,w201,w192,w8,w3],[w300,w8,w215,w13,w94],[w300,w8,w202,w13,w94],[w300,w8,w203,w13,w94],[w300,w8,w301,w13,w94],[w8,w3,w302,w303,w195],[w300,w8,w270,w13,w94],[w304,w300,w8,w3,w94],[w300,w8,w305,w13,w94],[w300,w8,w306,w13,w94],[w8,w3,w307,w13,w94],[w190,w197,w3,w308,w123],[w190,w191,w192,w3,w308],[w190,w191,w192,w3,w265],[w190,w191,w8,w215,w94],[w0,w8,w309,w264,w94],[w0,w8,w309,w13,w269],[w0,w8,w215,w264,w269],[w0,w310,w311,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 7 [18401702513022008431,946150]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w231,w0,w310,w3,w195],[w0,w192,w3,w312,w123],[w275,w192,w3,w222,w123],[w275,w0,w3,w223,w123],[w200,w275,w0,w192,w3],[w216,w197,w3,w13,w94],[w313,w197,w3,w123,w240],[w274,w197,w3,w314,w123],[w285,w0,w197,w3,w123],[w286,w0,w197,w3,w123],[w0,w197,w3,w273,w123],[w274,w197,w3,w222,w123],[w274,w0,w3,w199,w123],[w274,w200,w0,w197,w3],[w274,w191,w192,w3,w314],[w191,w283,w0,w192,w3],[w191,w285,w0,w192,w3],[w191,w0,w192,w3,w273],[w274,w201,w0,w192,w3],[w274,w191,w192,w3,w222],[w315,w217,w8,w207,w94],[w288,w289,w316,w0,w94],[w316,w3,w222,w290,w94],[w291,w316,w0,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 11 [18154537206221311643,17725026700203507682,895]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w217,w8,w317,w94,w318],[w315,w217,w8,w202,w94],[w217,w319,w8,w3,w94],[w320,w217,w8,w3,w94],[w315,w217,w8,w298,w94],[w217,w8,w3,w321,w94],[w315,w299,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 27) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4))) ++ ((stop_d_4_5 ++ stop_d_4_6) ++ (stop_d_4_7 ++ (stop_d_4_8 ++ stop_d_4_9))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4))) (LevelN_append (LevelN_append stop_l_4_5 stop_l_4_6) (LevelN_append stop_l_4_7 (LevelN_append stop_l_4_8 stop_l_4_9))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 223 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w1,w264,w220,w94,w195],[w76,w1,w264,w21,w94,w195],[w5,w76,w322,w13,w94,w195],[w5,w76,w1,w258,w94,w195],[w190,w323,w0,w3,w123,w195],[w9,w323,w76,w3,w123,w195],[w76,w0,w219,w3,w13,w195],[w324,w0,w187,w3,w220,w195],[w324,w190,w0,w187,w3,w195],[w324,w76,w187,w3,w21,w195],[w324,w9,w76,w187,w3,w195],[w325,w0,w187,w3,w13,w195],[w76,w326,w187,w3,w13,w195],[w5,w3,w222,w13,w220,w94],[w221,w5,w0,w3,w13,w94],[w0,w276,w3,w220,w94,w195],[w190,w5,w191,w3,w94,w195],[w5,w234,w76,w3,w258,w94],[w327,w76,w3,w258,w94,w195],[w76,w328,w3,w258,w94,w195],[w5,w76,w329,w3,w258,w94],[w5,w225,w76,w3,w258,w94],[w5,w76,w3,w330,w258,w94],[w331,w76,w276,w3,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 16 [17973603142444773676,679859325867849542]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w190,w197,w3,w220,w94,w195],[w0,w332,w3,w220,w94,w195],[w0,w192,w3,w248,w220,w195],[w76,w208,w3,w220,w94,w195],[w76,w192,w3,w258,w220,w195],[w225,w197,w3,w13,w220,w94],[w225,w0,w192,w3,w220,w123],[w225,w0,w224,w3,w220,w94],[w0,w208,w3,w220,w94,w195],[w9,w197,w3,w220,w94,w195],[w0,w192,w3,w258,w220,w195],[w234,w197,w3,w13,w220,w94],[w235,w197,w3,w13,w220,w94],[w333,w197,w3,w220,w94,w195],[w237,w197,w3,w13,w220,w94],[w197,w334,w13,w220,w94,w195],[w335,w197,w13,w220,w94,w195],[w197,w238,w3,w13,w220,w94],[w197,w3,w13,w336,w220,w94],[w234,w0,w192,w3,w220,w123],[w235,w0,w192,w3,w220,w123],[w0,w192,w334,w220,w123,w195],[w335,w0,w192,w220,w123,w195],[w192,w3,w222,w13,w220,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 14 [8021145188242926507,249565243961562]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w0,w3,w223,w13,w220,w94],[w221,w0,w192,w3,w13,w94],[w0,w192,w238,w3,w220,w123],[w0,w192,w3,w336,w220,w123],[w0,w224,w334,w220,w94,w195],[w0,w337,w334,w220,w94,w195],[w335,w0,w224,w220,w94,w195],[w338,w335,w0,w8,w94,w123],[w234,w0,w224,w3,w220,w94],[w339,w0,w224,w3,w220,w94],[w0,w224,w238,w3,w220,w94],[w0,w224,w3,w336,w220,w94],[w8,w3,w222,w220,w94,w123],[w221,w0,w8,w3,w94,w123],[w200,w0,w8,w3,w220,w94],[w76,w82,w3,w258,w94,w195],[w191,w76,w82,w3,w94,w195],[w190,w0,w192,w3,w248,w195],[w340,w76,w192,w3,w13,w195],[w190,w76,w192,w3,w258,w195],[w190,w225,w197,w3,w13,w94],[w190,w225,w0,w192,w3,w123],[w76,w226,w3,w13,w94,w195],[w190,w76,w197,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 35 [17744150626396535407,13313448845225451495,12889073331851359305,8068777018553346933,10369804772633589452,208664574]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w190,w229,w0,w192,w3,w195],[w190,w191,w76,w192,w3,w195],[w190,w229,w4,w3,w94,w195],[w190,w191,w225,w8,w3,w94],[w227,w76,w8,w3,w94,w195],[w190,w191,w8,w3,w94,w228],[w190,w275,w192,w3,w123,w195],[w190,w231,w8,w3,w94,w195],[w190,w0,w341,w3,w123,w195],[w324,w190,w342,w0,w3,w195],[w190,w191,w82,w3,w94,w195],[w190,w197,w3,w21,w94,w195],[w190,w0,w192,w3,w258,w195],[w190,w197,w3,w13,w233,w94],[w190,w0,w192,w3,w233,w123],[w0,w226,w3,w13,w94,w195],[w190,w234,w197,w3,w13,w94],[w190,w0,w197,w3,w123,w195],[w190,w197,w3,w290,w94,w195],[w190,w235,w197,w3,w13,w94],[w190,w192,w197,w3,w123,w195],[w190,w226,w3,w13,w94,w195],[w226,w197,w3,w13,w94,w195],[w190,w197,w3,w343,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 45 [9221949814386302763,8051044124632747506,4897338028790189040,11201568464255119951,18018332901991989083,4897441391751525199,8022867379714733559,945921]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w190,w237,w197,w3,w13,w94],[w190,w197,w238,w3,w13,w94],[w190,w197,w3,w123,w195],[w190,w344,w192,w3,w123,w195],[w190,w234,w0,w192,w3,w123],[w190,w235,w0,w192,w3,w123],[w0,w192,w3,w198,w13,w94],[w190,w192,w3,w222,w13,w94],[w190,w0,w3,w223,w13,w94],[w190,w0,w192,w238,w3,w123],[w190,w191,w0,w192,w3,w195],[w190,w191,w192,w3,w195],[w190,w191,w8,w3,w233,w94],[w190,w191,w4,w3,w94,w195],[w190,w191,w8,w3,w94,w240],[w190,w191,w234,w8,w3,w94],[w190,w227,w8,w3,w94,w195],[w190,w191,w8,w3,w94,w241],[w190,w327,w191,w3,w94,w195],[w190,w345,w191,w3,w94,w195],[w190,w242,w191,w8,w3,w94],[w243,w190,w191,w8,w3,w94],[w190,w191,w192,w8,w3,w195],[w190,w191,w8,w238,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 93 [939266753894545007,4609420193114288527,17352601910832582871,3311341379797352216,17532332191705522002,2462893742042232822,13340470275867004827,10330401825078839545,16114492936499113457,2512998639548431394,2512766697625506558,1005357947328354037,14551850906808278988,11469537613107950143,16132507374222046973,17635839073567964080,6336740228072660807,6911333415882830047,10492]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w245,w190,w191,w8,w3,w94],[w0,w8,w3,w198,w94,w123],[w190,w8,w3,w222,w94,w123],[w190,w200,w0,w8,w3,w94],[w346,w347,w0,w3,w13,w195],[w346,w348,w76,w3,w13,w195],[w0,w192,w3,w210,w13,w349],[w76,w192,w3,w222,w13,w349],[w0,w350,w3,w210,w13,w94],[w76,w350,w3,w222,w13,w94],[w76,w0,w3,w351,w13,w94],[w9,w76,w192,w3,w248,w195],[w76,w352,w192,w3,w248,w195],[w191,w76,w332,w3,w94,w195],[w191,w76,w192,w3,w248,w195],[w76,w261,w3,w248,w94,w195],[w0,w8,w3,w248,w94,w353],[w76,w208,w3,w21,w94,w195],[w76,w192,w3,w258,w21,w195],[w214,w76,w3,w290,w94,w195],[w279,w12,w76,w8,w94,w123],[w9,w76,w192,w3,w258,w195],[w234,w76,w208,w3,w13,w94],[w76,w0,w208,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 49 [3406891547717581983,17637777443836768991,4594285131826146802,5502162461999676088,772437172074231871,5812928081323358704,11473193764145199797,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w9,w76,w197,w3,w123,w195],[w9,w191,w76,w192,w3,w195],[w9,w234,w76,w192,w3,w123],[w9,w229,w8,w3,w94,w240],[w9,w234,w229,w8,w3,w94],[w9,w76,w341,w3,w123,w195],[w324,w9,w342,w76,w3,w195],[w76,w208,w3,w13,w249,w94],[w9,w76,w208,w3,w123,w195],[w76,w208,w3,w290,w94,w195],[w235,w76,w208,w3,w13,w94],[w76,w192,w208,w3,w123,w195],[w225,w76,w208,w3,w13,w94],[w76,w208,w3,w343,w94,w195],[w252,w76,w208,w3,w13,w94],[w76,w208,w238,w3,w13,w94],[w76,w208,w3,w123,w195],[w9,w76,w192,w3,w249,w123],[w9,w229,w76,w192,w3,w195],[w9,w225,w76,w192,w3,w123],[w9,w235,w76,w192,w3,w123],[w9,w76,w192,w238,w3,w123],[w9,w229,w8,w3,w94,w228],[w9,w229,w225,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 59 [15803587854362735679,16099514137143427807,17353005840632508994,17313013398931194925,1943658240436190986,49473822692400909,12983298080456535024,12332032191966888671,4912861722545995739,13078544438638017968,3831985295706107389,1160640447]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w9,w229,w8,w3,w94,w250],[w9,w229,w8,w3,w249,w94],[w9,w354,w229,w8,w3,w94],[w355,w9,w229,w8,w3,w94],[w9,w229,w192,w8,w3,w195],[w9,w229,w8,w238,w3,w94],[w245,w9,w229,w8,w3,w94],[w0,w332,w3,w356,w94,w195],[w0,w192,w3,w258,w356,w195],[w191,w76,w192,w3,w258,w195],[w76,w357,w8,w3,w258,w94],[w234,w76,w332,w3,w258,w94],[w76,w261,w3,w258,w94,w195],[w0,w8,w3,w258,w358,w94],[w76,w8,w3,w258,w94,w359],[w331,w234,w76,w224,w3,w13],[w76,w332,w3,w356,w94,w195],[w76,w192,w3,w258,w356,w195],[w360,w76,w332,w3,w94,w195],[w360,w76,w192,w3,w258,w195],[w361,w76,w8,w3,w258,w94],[w225,w76,w332,w3,w258,w94],[w362,w76,w332,w258,w94,w195],[w363,w76,w332,w3,w258,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 25 [9596599950635825103,12342871980119906992,6536319046501195691,11250475]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w76,w332,w3,w330,w258,w94],[w76,w8,w3,w258,w358,w94],[w331,w225,w76,w224,w3,w13],[w339,w331,w76,w224,w3,w13],[w344,w76,w197,w3,w123,w195],[w234,w76,w197,w3,w13,w123],[w0,w197,w3,w210,w13,w94],[w76,w197,w3,w222,w13,w94],[w76,w0,w3,w199,w13,w94],[w235,w76,w197,w3,w13,w123],[w333,w76,w192,w3,w123,w195],[w225,w76,w197,w3,w13,w123],[w251,w197,w3,w13,w94,w195],[w333,w76,w197,w3,w123,w195],[w237,w76,w197,w3,w13,w123],[w76,w197,w3,w210,w13,w94],[w197,w3,w210,w13,w94],[w76,w197,w3,w199,w13,w94],[w76,w3,w199,w13,w94],[w76,w197,w238,w3,w13,w123],[w191,w234,w76,w192,w3,w13],[w242,w191,w76,w192,w3,w13],[w191,w225,w76,w192,w3,w13],[w235,w191,w76,w192,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 80 [17888204488883874731,8664832504247986971,17599909868647535455,9510108997981933325,15263191355509880235,10083817642743036595,4587902611016847019,4692178826220579672,9510107694174310879,13767129573830080575,18406027633260173560,14916624943007126829,4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w191,w76,w192,w238,w3,w13],[w256,w0,w8,w3,w13,w94],[w229,w8,w3,w222,w13,w94],[w191,w8,w259,w3,w13,w94],[w201,w76,w8,w3,w13,w94],[w191,w8,w3,w210,w13,w94],[w225,w76,w261,w3,w13,w94],[w234,w76,w261,w3,w13,w94],[w339,w76,w261,w3,w13,w94],[w364,w261,w3,w13,w94,w195],[w365,w76,w261,w3,w13,w94],[w76,w261,w238,w3,w13,w94],[w0,w260,w224,w3,w13,w94],[w0,w224,w3,w210,w13,w94],[w76,w224,w3,w222,w13,w94],[w0,w8,w366,w264,w269,w195],[w8,w366,w264,w21,w94,w367],[w191,w8,w366,w264,w94,w195],[w0,w8,w368,w264,w94,w195],[w0,w8,w366,w13,w269,w367],[w5,w0,w366,w13,w269,w369],[w263,w8,w366,w13,w269,w195],[w0,w38,w366,w13,w267,w195],[w0,w8,w366,w13,w269,w370]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 26 [16121524348788822751,6905476133731424338,12464485059604590076,14932230870692328351,38455824292860]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w0,w8,w366,w13,w269,w240],[w0,w8,w371,w13,w267,w195],[w9,w8,w366,w21,w94,w367],[w276,w8,w366,w21,w94,w195],[w8,w366,w21,w94,w123,w367],[w9,w8,w366,w94,w123,w367],[w274,w5,w191,w366,w94,w195],[w0,w8,w368,w13,w94,w367],[w0,w1,w8,w264,w269,w195],[w372,w0,w1,w264,w94,w369],[w274,w0,w1,w329,w264,w94],[w0,w1,w264,w21,w94,w369],[w274,w263,w1,w264,w94,w195],[w274,w275,w1,w264,w94,w195],[w373,w0,w1,w264,w94,w195],[w274,w0,w1,w308,w264,w94],[w274,w234,w0,w1,w264,w94],[w274,w0,w374,w1,w264,w94],[w274,w0,w1,w375,w264,w94],[w191,w1,w8,w264,w94,w195],[w376,w0,w8,w264,w94,w195],[w263,w1,w38,w13,w94,w195],[w0,w1,w38,w13,w267,w195],[w372,w0,w1,w13,w269,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 17 [18177055741891915596,13768944413619197213,16437575426601528825,22027474804070415]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w372,w0,w1,w13,w267,w369],[w0,w1,w377,w8,w13,w195],[w1,w276,w8,w21,w94,w195],[w5,w378,w8,w124,w94,w195],[w190,w263,w1,w13,w94,w195],[w274,w5,w191,w1,w94,w195],[w0,w8,w3,w264,w269,w367],[w0,w329,w8,w3,w264,w269],[w5,w0,w3,w264,w269,w369],[w263,w38,w3,w264,w94,w195],[w263,w8,w379,w264,w94,w195],[w263,w8,w380,w264,w94,w195],[w263,w8,w3,w264,w269,w195],[w263,w8,w3,w264,w267,w195],[w0,w8,w379,w264,w269,w195],[w0,w8,w379,w264,w94,w370],[w0,w8,w380,w264,w269,w195],[w0,w8,w3,w264,w269,w370],[w0,w8,w3,w264,w381,w269],[w0,w8,w3,w264,w269,w240],[w234,w0,w8,w3,w264,w269],[w0,w8,w3,w264,w269,w369],[w382,w0,w8,w3,w264,w269],[w0,w8,w238,w3,w264,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 8 [17537543985189077215,9184579026312750109,18935]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w245,w0,w8,w3,w264,w269],[w0,w8,w3,w375,w264,w269],[w383,w0,w8,w3,w264,w269],[w0,w8,w3,w384,w264,w94],[w372,w8,w3,w222,w264,w94],[w372,w271,w0,w8,w3,w94],[w274,w0,w385,w264,w94,w195],[w12,w5,w38,w264,w94,w195],[w279,w12,w5,w8,w264,w94],[w8,w3,w386,w264,w21,w94],[w271,w5,w8,w3,w21,w94],[w287,w5,w8,w3,w264,w94],[w274,w0,w1,w238,w264,w94],[w5,w0,w3,w273,w264,w94],[w274,w5,w3,w222,w264,w94],[w274,w271,w5,w0,w3,w94],[w191,w329,w8,w3,w264,w94],[w387,w0,w8,w3,w264,w94],[w191,w8,w3,w264,w94,w367],[w279,w12,w0,w8,w264,w94],[w8,w3,w222,w264,w21,w94],[w271,w0,w8,w3,w21,w94],[w287,w0,w8,w3,w264,w94],[w191,w8,w3,w264,w94,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 18 [12714189492292812239,14936734011030730751,16135550166064573950,7124429610316332130,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w191,w234,w8,w3,w264,w94],[w242,w191,w8,w3,w264,w94],[w243,w191,w8,w3,w264,w94],[w191,w192,w8,w3,w264,w195],[w191,w8,w238,w3,w264,w94],[w245,w191,w8,w3,w264,w94],[w191,w8,w3,w375,w264,w94],[w383,w191,w8,w3,w264,w94],[w8,w3,w222,w264,w94,w123],[w271,w0,w8,w3,w94,w123],[w200,w0,w8,w3,w264,w94],[w5,w263,w380,w13,w94,w369],[w5,w263,w3,w13,w269,w369],[w0,w185,w38,w3,w267,w195],[w0,w329,w38,w3,w13,w267],[w0,w38,w3,w388,w94,w195],[w0,w38,w3,w389,w94,w195],[w324,w0,w187,w38,w3,w195],[w5,w38,w3,w124,w94,w195],[w5,w38,w3,w258,w94,w195],[w0,w38,w3,w386,w13,w94],[w5,w38,w3,w222,w13,w94],[w5,w0,w3,w390,w13,w94],[w0,w276,w38,w3,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 23 [13779592906667122540,11185533202614136314,17506288051322570676,807449378651]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w0,w8,w379,w13,w269,w367],[w5,w0,w379,w13,w269,w369],[w0,w8,w3,w386,w13,w269],[w5,w8,w3,w222,w13,w269],[w263,w38,w380,w13,w94,w195],[w263,w38,w3,w13,w267,w195],[w263,w8,w379,w13,w269,w195],[w372,w8,w3,w391,w13,w94],[w0,w38,w379,w13,w267,w195],[w0,w38,w380,w13,w267,w195],[w0,w38,w3,w13,w267,w381],[w324,w0,w38,w3,w267,w195],[w234,w0,w38,w3,w13,w267],[w392,w0,w38,w3,w13,w267],[w0,w38,w238,w3,w13,w267],[w0,w38,w3,w267,w389,w195],[w393,w0,w38,w3,w13,w267],[w0,w38,w3,w384,w13,w94],[w372,w38,w3,w222,w13,w94],[w0,w8,w379,w13,w269,w370],[w0,w8,w379,w13,w269,w240],[w0,w8,w379,w13,w267,w370],[w0,w8,w379,w94,w123,w370],[w0,w8,w3,w384,w13,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 18 [15814383171282080303,17542328720222566527,14083564759944822602,20]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w372,w8,w3,w222,w13,w269],[w0,w8,w3,w384,w13,w267],[w372,w8,w3,w222,w13,w267],[w0,w8,w3,w384,w94,w123],[w372,w8,w3,w222,w94,w123],[w372,w200,w0,w8,w3,w94],[w9,w5,w394,w3,w123,w195],[w394,w0,w276,w3,w13,w195],[w5,w8,w3,w388,w395,w94],[w0,w377,w329,w8,w3,w13],[w234,w0,w377,w8,w3,w13],[w396,w0,w377,w8,w3,w13],[w5,w397,w8,w3,w123,w195],[w323,w275,w0,w3,w123,w195],[w5,w350,w3,w222,w13,w94],[w5,w0,w3,w351,w13,w94],[w0,w8,w398,w389,w94,w195],[w0,w8,w3,w389,w94,w399],[w324,w275,w0,w187,w3,w195],[w279,w9,w12,w5,w8,w94],[w274,w263,w1,w21,w94,w195],[w274,w275,w1,w21,w94,w195],[w276,w8,w3,w21,w94,w240],[w234,w276,w8,w3,w21,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 38 [8277409922211430959,13600641271238772675,14988295514644206665,5513531519318074608,16069335687878671024,1138]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w0,w276,w3,w21,w94,w369],[w12,w5,w38,w94,w123,w195],[w38,w3,w386,w13,w21,w94],[w5,w3,w390,w13,w21,w94],[w287,w5,w38,w3,w13,w94],[w276,w38,w3,w21,w94,w195],[w5,w38,w3,w278,w123,w195],[w276,w8,w39,w21,w94,w195],[w12,w276,w8,w21,w94,w195],[w279,w12,w5,w8,w94,w123],[w276,w8,w3,w21,w94,w367],[w276,w329,w8,w3,w21,w94],[w400,w276,w8,w21,w94,w195],[w281,w276,w8,w21,w94,w195],[w401,w276,w8,w3,w21,w94],[w280,w276,w8,w3,w21,w94],[w28,w276,w3,w21,w94,w195],[w276,w8,w238,w3,w21,w94],[w245,w276,w8,w3,w21,w94],[w276,w8,w3,w278,w21,w195],[w276,w8,w3,w402,w21,w94],[w279,w276,w8,w3,w21,w94],[w9,w5,w191,w3,w94,w369],[w403,w9,w5,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 20 [13543607584006488543,12648128611724360639,10315809349135452405,16115900324263828981,16437567387229419409]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w0,w8,w404,w124,w94,w195],[w0,w8,w3,w124,w405,w94],[w406,w5,w8,w3,w124,w94],[w5,w8,w404,w124,w94,w195],[w5,w8,w3,w124,w405,w94],[w5,w407,w3,w258,w94,w195],[w408,w5,w191,w3,w94,w195],[w5,w357,w8,w3,w258,w94],[w0,w8,w3,w258,w409,w94],[w5,w8,w3,w258,w94,w359],[w5,w410,w0,w3,w123,w195],[w411,w5,w8,w3,w258,w94],[w5,w8,w3,w258,w409,w94],[w5,w285,w263,w3,w13,w94],[w5,w263,w3,w273,w13,w94],[w274,w5,w3,w391,w13,w94],[w274,w5,w30,w412,w3,w195],[w274,w413,w3,w13,w414,w195],[w5,w275,w3,w273,w13,w94],[w274,w5,w3,w312,w13,w94],[w274,w5,w231,w3,w94,w195],[w274,w5,w191,w234,w3,w94],[w5,w191,w415,w3,w94,w195],[w274,w5,w191,w3,w308,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 11 [4339735650593520,1336365921796336]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w274,w5,w191,w329,w3,w94],[w274,w5,w242,w191,w3,w94],[w274,w5,w191,w238,w3,w94],[w327,w261,w3,w13,w94,w369],[w0,w8,w416,w13,w94,w417],[w0,w8,w3,w418,w13,w94],[w327,w8,w3,w222,w13,w94],[w280,w281,w0,w8,w13,w94],[w276,w8,w3,w222,w13,w94],[w282,w0,w8,w3,w13,w94],[w5,w8,w3,w419,w13,w94],[w201,w5,w8,w3,w13,w94],[w0,w82,w420,w21,w94,w369],[w12,w0,w82,w21,w94,w369],[w279,w12,w0,w82,w8,w94],[w82,w8,w3,w222,w21,w94],[w287,w0,w82,w8,w3,w94],[w12,w0,w8,w421,w21,w94],[w9,w0,w8,w422,w21,w94],[w9,w12,w423,w8,w21,w94],[w0,w8,w424,w124,w21,w94],[w0,w8,w202,w124,w21,w94],[w425,w426,w0,w8,w21,w94],[w279,w12,w0,w8,w124,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 31 [4610940521616572367,16086652215452454847,5739606761947515727,14042179724649934756,3432804992178]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w8,w3,w222,w124,w21,w94],[w427,w0,w8,w3,w21,w94],[w287,w0,w8,w3,w124,w94],[w0,w8,w202,w258,w21,w94],[w0,w38,w192,w3,w258,w195],[w214,w0,w8,w3,w258,w195],[w279,w12,w0,w8,w258,w94],[w8,w3,w222,w258,w21,w94],[w428,w0,w8,w3,w21,w94],[w287,w0,w8,w3,w258,w94],[w0,w8,w429,w258,w21,w94],[w285,w263,w8,w3,w21,w94],[w263,w8,w3,w273,w21,w94],[w274,w8,w3,w391,w21,w94],[w430,w275,w8,w3,w94,w195],[w274,w8,w311,w21,w94,w431],[w274,w432,w8,w21,w414,w195],[w274,w433,w412,w8,w3,w195],[w12,w275,w8,w21,w94,w265],[w275,w8,w3,w273,w21,w94],[w274,w8,w3,w312,w21,w94],[w0,w38,w3,w273,w21,w94],[w274,w38,w3,w222,w21,w94],[w274,w287,w0,w38,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 28 [7834910901986924484,15815603667801832512,15800308331684807931]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w274,w234,w197,w3,w21,w94],[w274,w235,w197,w3,w21,w94],[w313,w197,w3,w21,w94,w195],[w274,w197,w3,w308,w21,w94],[w274,w237,w197,w3,w21,w94],[w274,w197,w39,w21,w94,w195],[w274,w12,w197,w21,w94,w195],[w274,w197,w238,w3,w21,w94],[w274,w197,w3,w402,w21,w94],[w434,w274,w214,w0,w3,w195],[w0,w38,w39,w13,w267,w195],[w12,w0,w38,w13,w267,w195],[w0,w38,w3,w13,w402,w267],[w38,w197,w39,w13,w94,w195],[w12,w38,w197,w13,w94,w195],[w38,w197,w3,w13,w402,w94],[w0,w38,w39,w290,w94,w195],[w0,w38,w3,w402,w290,w94],[w0,w38,w192,w39,w123,w195],[w0,w38,w192,w3,w402,w123],[w0,w38,w3,w13,w435,w94],[w436,w0,w38,w3,w123,w195],[w0,w38,w192,w3,w248,w195],[w234,w38,w197,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 9 [3312406519338726111,9430317914730454808,692]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w235,w38,w197,w3,w13,w94],[w392,w38,w197,w3,w13,w94],[w237,w38,w197,w3,w13,w94],[w38,w197,w238,w3,w13,w94],[w234,w0,w38,w3,w290,w94],[w234,w0,w38,w192,w3,w123],[w392,w0,w38,w3,w290,w94],[w392,w0,w38,w192,w3,w123],[w235,w0,w38,w3,w290,w94],[w0,w38,w437,w290,w94,w195],[w289,w0,w38,w290,w94,w195],[w0,w38,w238,w3,w290,w94],[w0,w38,w3,w438,w290,w94],[w235,w0,w38,w192,w3,w123],[w38,w192,w3,w222,w13,w94],[w0,w38,w3,w223,w13,w94],[w0,w38,w192,w238,w3,w123],[w38,w8,w3,w222,w94,w123],[w0,w8,w3,w390,w94,w123],[w200,w0,w38,w8,w3,w94],[w263,w8,w39,w264,w94,w195],[w12,w263,w8,w264,w94,w195],[w279,w0,w8,w379,w264,w94],[w279,w0,w8,w379,w13,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 27 [9430370691260449503,6354003340758101495,17690948130963948255,16116181816211122221,3311376746119625602,17608893320949824408,47149]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w279,w0,w8,w379,w13,w267],[w28,w0,w380,w13,w267,w195],[w28,w0,w3,w264,w269,w195],[w0,w8,w39,w264,w269,w195],[w12,w0,w8,w264,w269,w195],[w0,w8,w3,w264,w402,w269],[w279,w0,w8,w3,w264,w269],[w12,w0,w8,w264,w94,w370],[w0,w8,w439,w13,w269,w195],[w440,w0,w8,w13,w269,w195],[w440,w0,w8,w13,w267,w195],[w12,w0,w8,w13,w267,w370],[w441,w3,w13,w21,w267,w195],[w28,w0,w39,w13,w267,w195],[w279,w12,w0,w8,w13,w267],[w8,w3,w222,w13,w21,w267],[w287,w0,w8,w3,w13,w267],[w279,w12,w8,w197,w13,w94],[w8,w3,w199,w13,w21,w94],[w287,w8,w197,w3,w13,w94],[w8,w442,w13,w21,w94,w443],[w279,w12,w344,w8,w13,w94],[w8,w3,w444,w13,w21,w94],[w287,w344,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 17 [17602253292928425816,9430317914713677688,34982259479066565]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w315,w217,w8,w3,w94,w195],[w279,w12,w0,w8,w290,w94],[w445,w0,w8,w290,w94,w195],[w0,w8,w446,w290,w94,w195],[w288,w289,w0,w8,w21,w94],[w8,w3,w222,w21,w290,w94],[w287,w0,w8,w3,w290,w94],[w291,w0,w8,w3,w21,w94],[w333,w217,w8,w3,w94,w195],[w447,w448,w0,w8,w13,w94],[w8,w3,w222,w13,w343,w94],[w449,w0,w8,w3,w13,w94],[w214,w235,w0,w8,w3,w123],[w214,w450,w0,w8,w3,w195],[w214,w0,w8,w3,w123,w244],[w214,w0,w8,w39,w123,w195],[w12,w214,w0,w8,w123,w195],[w214,w0,w8,w3,w402,w123],[w279,w214,w0,w8,w3,w123],[w451,w214,w0,w8,w3,w123],[w214,w234,w0,w8,w3,w123],[w452,w0,w8,w3,w13,w94],[w214,w8,w3,w222,w13,w94],[w214,w0,w8,w238,w3,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 30 [9430256273426931524,3310396516846996983,16086747352038170504,4610854494706581439,18267409158145039551,59437]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w453,w214,w0,w8,w3,w123],[w214,w0,w8,w3,w123,w240],[w245,w214,w0,w8,w3,w123],[w279,w12,w0,w224,w8,w94],[w224,w8,w3,w222,w21,w94],[w287,w0,w224,w8,w3,w94],[w0,w8,w202,w278,w21,w123],[w8,w3,w222,w278,w21,w123],[w200,w0,w8,w3,w278,w21],[w0,w8,w454,w278,w21,w123],[w0,w8,w454,w124,w21,w94],[w190,w0,w208,w3,w123,w195],[w190,w197,w3,w13,w249,w94],[w190,w0,w192,w3,w249,w123],[w9,w226,w3,w13,w94,w195],[w190,w9,w197,w3,w123,w195],[w190,w9,w191,w192,w3,w195],[w190,w191,w8,w3,w249,w94],[w190,w191,w58,w3,w94,w195],[w190,w191,w8,w3,w94,w250],[w403,w0,w82,w3,w123,w195],[w191,w82,w8,w3,w249,w94],[w191,w82,w8,w3,w94,w250],[w9,w191,w82,w3,w94,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 39 [6561172950458794719,5429961460912076208,3311627837472977396,8862449825320639273,5560025790352455599,3314015852253339500,10583275703375028073,2413289970356727]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w394,w0,w82,w3,w123,w195],[w0,w82,w8,w455,w13,w94],[w191,w82,w8,w420,w94,w195],[w0,w8,w420,w94,w123,w456],[w457,w191,w82,w8,w94,w195],[w191,w82,w8,w3,w94,w240],[w191,w234,w82,w8,w3,w94],[w191,w0,w82,w3,w94,w369],[w191,w82,w458,w3,w94,w195],[w191,w407,w82,w3,w94,w195],[w242,w191,w82,w8,w3,w94],[w243,w191,w82,w8,w3,w94],[w191,w82,w8,w3,w94,w456],[w459,w191,w82,w8,w3,w94],[w191,w82,w192,w8,w3,w195],[w191,w82,w8,w238,w3,w94],[w245,w191,w82,w8,w3,w94],[w82,w8,w3,w222,w94,w123],[w0,w8,w3,w460,w94,w123],[w200,w0,w82,w8,w3,w94],[w9,w0,w8,w209,w258,w94],[w9,w0,w8,w209,w128,w123],[w9,w0,w8,w202,w258,w94],[w9,w0,w8,w202,w128,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 31 [3313999720328906015,2295659292868439193,15130848860289183229,3312038183092301613,14323055150354083257,443830]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w0,w8,w3,w254,w258,w94],[w0,w8,w3,w254,w128,w123],[w9,w8,w3,w222,w258,w94],[w9,w8,w3,w222,w128,w123],[w9,w428,w0,w8,w3,w94],[w9,w200,w0,w8,w3,w128],[w9,w0,w8,w429,w258,w94],[w0,w8,w208,w3,w249,w123],[w461,w0,w208,w3,w123,w195],[w0,w8,w208,w3,w123,w250],[w217,w8,w208,w3,w94,w195],[w235,w0,w8,w208,w3,w123],[w191,w192,w8,w208,w3,w195],[w0,w8,w208,w3,w123,w244],[w234,w0,w8,w208,w3,w123],[w252,w0,w8,w208,w3,w123],[w8,w208,w3,w222,w13,w94],[w0,w8,w3,w211,w13,w94],[w0,w8,w208,w238,w3,w123],[w76,w8,w208,w3,w123,w195],[w26,w0,w208,w3,w123,w195],[w5,w8,w208,w3,w123,w195],[w0,w8,w208,w3,w123,w240],[w0,w8,w208,w3,w123,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 61 [11204071299917053364,3312060756334065604,3412378514669542180,16097470642421050876,17704107365297927490,3313734391403617065,16138981251623268329,18416027412118502210,12938574964120816173,3412439828227146485,2764284]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w245,w0,w8,w208,w3,w123],[w9,w234,w8,w197,w3,w123],[w9,w235,w8,w197,w3,w123],[w9,w236,w192,w8,w3,w195],[w8,w462,w197,w3,w123,w195],[w9,w8,w197,w3,w249,w123],[w295,w8,w197,w3,w13,w94],[w9,w237,w8,w197,w3,w123],[w8,w197,w3,w254,w13,w94],[w9,w8,w3,w199,w13,w94],[w9,w8,w197,w238,w3,w123],[w9,w192,w8,w239,w3,w195],[w9,w217,w8,w3,w94,w244],[w9,w235,w217,w8,w3,w94],[w9,w217,w8,w3,w249,w94],[w9,w217,w8,w3,w94,w240],[w9,w217,w234,w8,w3,w94],[w9,w217,w8,w437,w94,w195],[w9,w289,w217,w8,w94,w195],[w9,w217,w8,w3,w438,w94],[w288,w9,w217,w8,w3,w94],[w217,w463,w8,w3,w94,w195],[w9,w217,w8,w3,w94,w250],[w9,w464,w217,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 35 [17487722938842872879,17513750173549845300,4192274709017733421,10325115659238617983,3310584818574604224,17772012657969050442,16107737558856716845,2855139746]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w465,w9,w217,w8,w3,w94],[w9,w217,w8,w238,w3,w94],[w245,w9,w217,w8,w3,w94],[w288,w9,w289,w0,w8,w94],[w0,w8,w3,w254,w290,w94],[w9,w8,w3,w222,w290,w94],[w9,w291,w0,w8,w3,w94],[w9,w26,w191,w192,w3,w195],[w9,w191,w192,w8,w3,w240],[w9,w191,w234,w192,w8,w3],[w315,w191,w192,w8,w3,w195],[w461,w9,w191,w192,w3,w195],[w9,w191,w192,w8,w3,w250],[w9,w191,w192,w8,w3,w249],[w9,w191,w192,w458,w3,w195],[w9,w191,w407,w192,w3,w195],[w9,w242,w191,w192,w8,w3],[w243,w9,w191,w192,w8,w3],[w9,w191,w192,w8,w3,w244],[w9,w235,w191,w192,w8,w3],[w9,w191,w192,w8,w238,w3],[w245,w9,w191,w192,w8,w3],[w9,w191,w0,w8,w209,w94],[w9,w191,w0,w8,w206,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 55 [18276416297270747871,4675263139912411693,18281373421012886239,13736787947209157165,18027343193757102781,15129160010420678511,7812666920954540767,13398687040774453919,16080371640146195391,7839074937262175154,108]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w9,w191,w8,w230,w3,w195],[w9,w191,w8,w189,w3,w195],[w9,w191,w0,w8,w202,w94],[w9,w191,w8,w202,w94],[w191,w0,w8,w3,w421,w94],[w9,w191,w423,w8,w3,w94],[w9,w191,w0,w8,w270,w94],[w466,w191,w0,w8,w3,w94],[w9,w191,w467,w8,w3,w94],[w191,w0,w8,w3,w254,w94],[w9,w201,w0,w8,w3,w94],[w9,w191,w8,w3,w222,w94],[w9,w191,w8,w294,w3,w195],[w9,w191,w8,w3,w468,w195],[w9,w191,w8,w209,w94],[w9,w327,w191,w3,w94,w369],[w9,w191,w8,w206,w94],[w9,w191,w8,w3,w421,w94],[w191,w8,w3,w421,w94],[w9,w469,w191,w8,w3,w94],[w9,w191,w8,w270,w94],[w9,w466,w191,w8,w3,w94],[w466,w191,w8,w3,w94],[w9,w470,w191,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 80 [13371996370758976639,9365155951570711989,17879128260993742879,13671872396330286977,10583296862220842701,6583070750780501495,9365270040330500127,7812670159809721055,18176347070329124223,12889163561237707649,2237845252017878721,14780668271797195261,13627723989313880566,8519101]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w9,w191,w8,w3,w254,w94],[w191,w8,w3,w254,w94],[w9,w201,w191,w8,w3,w94],[w9,w201,w8,w3,w94],[w0,w8,w471,w13,w124,w94],[w0,w8,w471,w124,w94],[w472,w0,w8,w424,w13],[w472,w0,w8,w473,w13,w474],[w472,w0,w8,w202,w13],[w472,w0,w8,w3,w475,w13],[w472,w8,w3,w222,w13],[w350,w197,w3,w222,w13,w94],[w0,w197,w3,w351,w13,w94],[w0,w350,w3,w199,w13,w94],[w350,w3,w388,w343,w94,w195],[w275,w0,w192,w3,w258,w195],[w285,w0,w8,w3,w258,w94],[w407,w0,w192,w3,w258,w195],[w191,w0,w8,w206,w258,w94],[w191,w0,w8,w202,w258,w94],[w408,w191,w0,w192,w3,w195],[w201,w0,w8,w3,w258,w94],[w191,w8,w3,w222,w258,w94],[w428,w191,w0,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 97 [18176366312232067035,14121071591779195777,13671872396329726687,13267538492037903981,4576215304623226301,17343564611575200188,4543810190003945345,13899289268961166527,14321697718184203974,5172318735062287446,18066259503060893516,14323431499030354819,78909233918646]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w191,w0,w8,w429,w258,w94],[w0,w8,w476,w3,w258,w94],[w477,w0,w8,w3,w258,w94],[w410,w0,w8,w3,w308,w123],[w410,w478,w0,w8,w3,w123],[w234,w410,w0,w8,w3,w123],[w263,w82,w3,w220,w94,w195],[w274,w457,w0,w220,w94,w195],[w190,w457,w263,w13,w94,w195],[w300,w8,w3,w13,w94,w265],[w300,w8,w3,w13,w308,w94],[w300,w4,w3,w13,w94,w195],[w30,w300,w8,w3,w94,w195],[w300,w8,w3,w13,w94,w240],[w234,w300,w8,w3,w13,w94],[w300,w8,w3,w13,w94,w241],[w300,w8,w3,w13,w233,w94],[w300,w8,w3,w13,w94,w479],[w480,w300,w8,w3,w13,w94],[w481,w300,w3,w13,w94,w195],[w300,w8,w482,w13,w94,w195],[w483,w300,w8,w13,w94,w195],[w300,w8,w3,w302,w94,w195],[w300,w8,w3,w13,w303,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 12 [12889156772443518060,10028944292848545269,666491269855]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w484,w300,w8,w3,w13,w195],[w300,w8,w3,w13,w94,w485],[w486,w300,w8,w3,w13,w94],[w300,w8,w3,w13,w94,w369],[w382,w300,w8,w3,w13,w94],[w300,w8,w238,w3,w13,w94],[w245,w300,w8,w3,w13,w94],[w300,w8,w3,w487,w13,w94],[w488,w300,w8,w3,w13,w94],[w300,w8,w3,w13,w94,w489],[w490,w300,w8,w3,w13,w94],[w491,w263,w8,w3,w13,w94],[w190,w263,w192,w3,w123,w195],[w263,w8,w3,w198,w13,w94],[w190,w8,w3,w391,w13,w94],[w190,w197,w3,w13,w308,w94],[w190,w0,w192,w3,w308,w123],[w190,w274,w197,w3,w123,w195],[w190,w274,w191,w192,w3,w195],[w190,w191,w8,w3,w308,w94],[w190,w191,w8,w3,w94,w265],[w263,w8,w3,w314,w94,w123],[w263,w8,w3,w222,w94,w123],[w0,w8,w3,w391,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 26 [18208862238435619551,4605825589491653421,18425035099704339965,18425035281516530733,14041955554633637768,3310975594851479024,123]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w200,w0,w263,w8,w3,w94],[w275,w38,w3,w13,w267,w195],[w0,w38,w3,w13,w308,w267],[w300,w38,w3,w13,w94,w195],[w0,w8,w379,w264,w94,w265],[w275,w8,w379,w13,w269,w195],[w0,w8,w379,w13,w269,w265],[w300,w8,w379,w13,w94,w195],[w300,w8,w380,w13,w94,w195],[w275,w8,w3,w264,w269,w195],[w0,w8,w3,w264,w269,w265],[w0,w8,w3,w308,w264,w269],[w300,w8,w3,w264,w94,w195],[w300,w8,w3,w13,w269,w195],[w0,w8,w3,w13,w492,w269],[w300,w8,w3,w13,w267,w195],[w0,w8,w3,w13,w492,w267],[w285,w0,w8,w3,w13,w267],[w300,w8,w3,w13,w94,w370],[w300,w8,w3,w13,w381,w94],[w32,w300,w3,w13,w94,w195],[w300,w8,w311,w13,w94,w195],[w432,w300,w8,w13,w94,w195],[w300,w8,w3,w87,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 6 [17636904540298207023,285741]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w300,w8,w3,w13,w414,w195],[w412,w300,w8,w3,w13,w195],[w300,w8,w3,w13,w94,w431],[w493,w300,w8,w3,w13,w94],[w372,w8,w311,w13,w94,w431],[w372,w8,w3,w87,w414,w195],[w372,w8,w3,w312,w13,w94],[w372,w274,w197,w3,w123,w195],[w372,w274,w191,w192,w3,w195],[w275,w192,w3,w13,w494,w195],[w275,w0,w192,w3,w308,w123],[w274,w231,w0,w192,w3,w195],[w275,w8,w3,w314,w94,w123],[w0,w310,w311,w13,w94,w195],[w275,w0,w192,w311,w123,w195],[w0,w8,w311,w94,w123,w431],[w432,w275,w0,w192,w123,w195],[w412,w0,w310,w3,w13,w195],[w495,w275,w0,w3,w496,w195],[w275,w0,w310,w3,w123,w195],[w493,w275,w0,w192,w3,w123],[w275,w0,w197,w3,w123,w195],[w234,w275,w0,w192,w3,w123],[w235,w275,w0,w192,w3,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 25 [18261985825589867583,14441968642924948818,11203880510845553940,25704325672014911]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w0,w192,w3,w312,w13,w94],[w275,w192,w3,w222,w13,w94],[w275,w0,w3,w223,w13,w94],[w275,w0,w192,w238,w3,w123],[w231,w275,w0,w192,w3,w195],[w191,w275,w0,w192,w3,w195],[w0,w8,w3,w312,w94,w123],[w275,w8,w3,w222,w94,w123],[w200,w275,w0,w8,w3,w94],[w274,w217,w197,w3,w94,w195],[w274,w235,w0,w197,w3,w123],[w274,w191,w192,w197,w3,w195],[w313,w197,w3,w13,w94,w240],[w0,w313,w3,w343,w94,w195],[w0,w313,w197,w3,w123,w195],[w274,w197,w3,w13,w314,w94],[w274,w0,w197,w3,w308,w123],[w285,w0,w197,w3,w13,w94],[w274,w234,w0,w197,w3,w123],[w274,w197,w3,w343,w94,w240],[w286,w0,w197,w3,w13,w94],[w274,w237,w0,w197,w3,w123],[w0,w197,w3,w273,w13,w94],[w274,w197,w3,w222,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 57 [4439473883167900383,16094611822447091611,18261932110592735682,14667148649791781933,13382942033347292973,5860132715112887004,3311341840921051871,14042218338130780124,18171461283956076030,17353177540435727183,3313507892341968173,49675353906984]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w274,w0,w3,w199,w13,w94],[w274,w0,w197,w238,w3,w123],[w274,w344,w191,w192,w3,w195],[w191,w415,w0,w192,w3,w195],[w274,w191,w0,w192,w3,w308],[w274,w242,w191,w0,w192,w3],[w274,w191,w234,w0,w192,w3],[w274,w235,w191,w0,w192,w3],[w274,w191,w0,w192,w238,w3],[w274,w191,w8,w3,w314,w94],[w191,w283,w0,w8,w3,w94],[w191,w285,w0,w8,w3,w94],[w191,w0,w8,w3,w273,w94],[w274,w201,w0,w8,w3,w94],[w274,w191,w8,w3,w222,w94],[w316,w197,w3,w290,w94,w195],[w407,w197,w3,w290,w94,w195],[w333,w191,w192,w8,w3,w195],[w333,w8,w197,w3,w123,w240],[w0,w8,w3,w497,w13,w94],[w333,w8,w3,w222,w13,w94],[w8,w197,w3,w222,w13,w123],[w0,w8,w3,w199,w13,w123],[w200,w0,w8,w197,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 56 [4408447353680031887,16105667073139405199,877624367199941586,17783201369897161439,3310866236936518957,15195054080747822989,10339470857635626229,15195030777961983478,2161430811661643257,3312889966479784943,16094226760572304429,13160326787432432594,2085432821]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w450,w0,w8,w3,w498,w195],[w8,w442,w13,w498,w94,w240],[w8,w3,w222,w13,w498,w94],[w499,w0,w8,w3,w13,w94],[w235,w316,w0,w3,w290,w94],[w315,w217,w8,w3,w94,w244],[w315,w235,w217,w8,w3,w94],[w500,w8,w3,w13,w94,w195],[w217,w8,w3,w13,w395,w94],[w299,w0,w8,w3,w13,w94],[w217,w8,w3,w222,w13,w94],[w316,w501,w0,w3,w290,w94],[w316,w0,w502,w290,w94,w195],[w316,w0,w503,w290,w94,w195],[w316,w0,w504,w3,w290,w94],[w316,w234,w0,w3,w290,w94],[w316,w0,w437,w290,w94,w195],[w289,w316,w0,w290,w94,w195],[w316,w0,w238,w3,w290,w94],[w316,w0,w3,w438,w290,w94],[w500,w0,w8,w3,w94,w195],[w500,w8,w3,w290,w94,w195],[w288,w289,w505,w0,w8,w94],[w0,w8,w3,w506,w290,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 20 [13528019432080621565,2161399015619338975,15195106857356287884,32876694482313038]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w505,w8,w3,w222,w290,w94],[w291,w505,w0,w8,w3,w94],[w505,w8,w3,w290,w395,w94],[w507,w0,w8,w3,w343,w94],[w448,w0,w508,w290,w94,w195],[w509,w0,w8,w290,w94,w195],[w0,w8,w510,w290,w94,w195],[w288,w289,w0,w8,w343,w94],[w447,w448,w0,w8,w290,w94],[w8,w3,w222,w290,w343,w94],[w291,w0,w8,w3,w343,w94],[w449,w0,w8,w3,w290,w94],[w0,w8,w317,w290,w148,w195],[w0,w8,w317,w290,w94,w318],[w315,w217,w8,w317,w94,w195],[w315,w217,w8,w511,w94,w195],[w315,w217,w8,w3,w148,w195],[w315,w217,w8,w3,w512,w94],[w315,w217,w8,w3,w94,w240],[w315,w217,w234,w8,w3,w94],[w315,w217,w8,w437,w94,w195],[w315,w289,w217,w8,w94,w195],[w315,w217,w8,w3,w438,w94],[w288,w315,w217,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 25 [3314003346789162971,134842035718309101,16130565399024369072,15195142041588483504,929279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w315,w500,w8,w3,w94,w195],[w217,w500,w8,w3,w94,w195],[w315,w217,w8,w3,w468,w195],[w315,w217,w8,w3,w94,w318],[w315,w464,w217,w8,w3,w94],[w465,w315,w217,w8,w3,w94],[w315,w217,w8,w238,w3,w94],[w245,w315,w217,w8,w3,w94],[w288,w315,w289,w0,w8,w94],[w0,w8,w3,w321,w290,w94],[w315,w8,w3,w222,w290,w94],[w315,w291,w0,w8,w3,w94],[w217,w8,w3,w290,w395,w94],[w217,w507,w0,w8,w3,w94],[w288,w289,w217,w0,w8,w94],[w299,w0,w8,w3,w290,w94],[w217,w8,w3,w222,w290,w94],[w291,w217,w0,w8,w3,w94],[w0,w8,w513,w290,w94,w195],[w201,w0,w192,w8,w3,w13],[w191,w192,w8,w3,w222,w13],[w0,w8,w502,w13,w94,w514],[w0,w8,w3,w515,w13,w94],[w316,w8,w3,w222,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 35 [17501796422628922079,16095352648070282797,15800813657710149857,16347870609954188788,3311408273728659317,3311444446728609765,7772044717]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w0,w8,w3,w516,w13,w94],[w407,w8,w3,w222,w13,w94],[w517,w8,w3,w13,w94,w195],[w518,w261,w3,w13,w94,w369],[w519,w8,w261,w3,w13,w94],[w8,w261,w3,w222,w13,w94],[w0,w8,w3,w520,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 223) (nx := stop_x_4) (decHints stop_P 7 [13546251508191805371]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)))) ++ (((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14))) ++ ((stop_d_5_15 ++ stop_d_5_16) ++ (stop_d_5_17 ++ (stop_d_5_18 ++ stop_d_5_19))))) ++ ((((stop_d_5_20 ++ stop_d_5_21) ++ (stop_d_5_22 ++ (stop_d_5_23 ++ stop_d_5_24))) ++ ((stop_d_5_25 ++ stop_d_5_26) ++ (stop_d_5_27 ++ (stop_d_5_28 ++ stop_d_5_29)))) ++ (((stop_d_5_30 ++ stop_d_5_31) ++ (stop_d_5_32 ++ (stop_d_5_33 ++ stop_d_5_34))) ++ ((stop_d_5_35 ++ (stop_d_5_36 ++ stop_d_5_37)) ++ (stop_d_5_38 ++ (stop_d_5_39 ++ stop_d_5_40))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14))) (LevelN_append (LevelN_append stop_l_5_15 stop_l_5_16) (LevelN_append stop_l_5_17 (LevelN_append stop_l_5_18 stop_l_5_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_20 stop_l_5_21) (LevelN_append stop_l_5_22 (LevelN_append stop_l_5_23 stop_l_5_24))) (LevelN_append (LevelN_append stop_l_5_25 stop_l_5_26) (LevelN_append stop_l_5_27 (LevelN_append stop_l_5_28 stop_l_5_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_30 stop_l_5_31) (LevelN_append stop_l_5_32 (LevelN_append stop_l_5_33 stop_l_5_34))) (LevelN_append (LevelN_append stop_l_5_35 (LevelN_append stop_l_5_36 stop_l_5_37)) (LevelN_append stop_l_5_38 (LevelN_append stop_l_5_39 stop_l_5_40))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 967 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w5,w0,w366,w13,w220,w94,w195],[w5,w76,w366,w13,w21,w94,w195],[w5,w76,w0,w366,w94,w123,w195],[w324,w5,w76,w0,w366,w94,w195],[w76,w0,w1,w13,w264,w94,w195],[w372,w76,w0,w1,w13,w94,w195],[w5,w0,w1,w13,w220,w94,w195],[w5,w76,w1,w13,w21,w94,w195],[w5,w331,w76,w1,w13,w94,w195],[w5,w76,w0,w1,w94,w123,w195],[w324,w5,w76,w0,w1,w94,w195],[w5,w0,w3,w264,w220,w94,w195],[w5,w76,w3,w264,w21,w94,w195],[w5,w76,w0,w3,w13,w269,w195],[w5,w76,w0,w3,w13,w267,w195],[w5,w76,w0,w3,w388,w94,w195],[w323,w0,w3,w13,w220,w94,w195],[w190,w323,w0,w3,w13,w94,w195],[w323,w76,w3,w13,w21,w94,w195],[w9,w323,w76,w3,w13,w94,w195],[w323,w76,w0,w3,w13,w123,w195],[w5,w331,w76,w3,w13,w521,w195],[w5,w76,w0,w3,w389,w94,w195],[w324,w5,w76,w0,w187,w3,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 75 [4576993194686947116,4336006524811626224,8010855863230734268,8045390653214159561,4587914366842291147,12691723933061170928,17883637525607285338,9155086038565487074,12322499630485463806,1451]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w187,w3,w13,w220,w94,w195],[w190,w0,w187,w3,w13,w94,w195],[w76,w0,w187,w3,w13,w349,w195],[w76,w187,w3,w13,w21,w94,w195],[w9,w76,w187,w3,w13,w94,w195],[w76,w0,w187,w3,w13,w522,w195],[w324,w76,w0,w187,w3,w13,w195],[w324,w76,w0,w187,w3,w195],[w5,w225,w0,w3,w13,w220,w94],[w5,w0,w329,w3,w13,w220,w94],[w5,w234,w0,w3,w13,w220,w94],[w5,w0,w334,w13,w220,w94,w195],[w335,w5,w0,w13,w220,w94,w195],[w5,w0,w238,w3,w13,w220,w94],[w5,w0,w3,w220,w94,w123,w195],[w5,w0,w3,w13,w336,w220,w94],[w190,w5,w0,w3,w94,w123,w195],[w5,w76,w0,w3,w248,w94,w195],[w5,w76,w39,w13,w21,w94,w195],[w12,w5,w76,w13,w21,w94,w195],[w5,w76,w3,w21,w94,w123,w195],[w9,w5,w76,w3,w94,w123,w195],[w5,w76,w3,w13,w124,w94,w195],[w5,w76,w3,w124,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 103 [9849474019210780555,17325603921296949887,17854238560135180185,12322663728146190119,6377108827268132869,1984710346077678350,853133884374318431,6862408654890459893,14285137458019299837,1031333969756118722,104202492483052]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w5,w76,w0,w3,w258,w94,w195],[w5,w76,w3,w13,w258,w94,w195],[w5,w76,w3,w258,w94,w195],[w5,w331,w76,w3,w13,w123,w195],[w327,w76,w0,w3,w13,w94,w195],[w76,w0,w276,w3,w13,w94,w195],[w5,w191,w76,w3,w13,w94,w195],[w0,w82,w3,w220,w94,w195],[w190,w0,w192,w3,w220,w94,w195],[w523,w0,w3,w13,w220,w94,w195],[w0,w8,w3,w524,w220,w94,w195],[w0,w8,w3,w248,w220,w94,w195],[w525,w0,w192,w3,w13,w220,w195],[w9,w76,w192,w3,w220,w94,w195],[w76,w8,w3,w220,w124,w94,w195],[w76,w8,w3,w258,w220,w94,w195],[w331,w76,w192,w3,w13,w220,w195],[w225,w0,w192,w3,w13,w220,w94],[w76,w197,w3,w13,w220,w94,w195],[w76,w0,w192,w3,w220,w123,w195],[w225,w0,w8,w3,w220,w94,w123],[w76,w0,w224,w3,w220,w94,w195],[w9,w0,w192,w3,w220,w94,w195],[w0,w8,w3,w220,w124,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 131 [23836737633473793,17358281047208343288,22611934846514484,2294291337489989999,14524758654033424289,13745234315313723585,4840216154595051704,4808634129629771587,14466321431226431479,645610325096304478,10311883440440147999,12794678156125679089,13452342444424539018,14947256045679628474,3120149497512571611,498808194511]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w8,w3,w258,w220,w94,w195],[w331,w0,w192,w3,w13,w220,w195],[w0,w197,w3,w13,w220,w94,w195],[w192,w197,w3,w13,w220,w94,w195],[w197,w3,w13,w220,w94,w195],[w344,w192,w3,w13,w220,w94,w195],[w234,w0,w192,w3,w13,w220,w94],[w0,w192,w3,w220,w290,w94,w195],[w235,w0,w192,w3,w13,w220,w94],[w0,w192,w334,w13,w220,w94,w195],[w335,w0,w192,w13,w220,w94,w195],[w0,w192,w238,w3,w13,w220,w94],[w0,w192,w3,w220,w123,w195],[w526,w0,w192,w3,w13,w220,w195],[w0,w192,w3,w13,w336,w220,w94],[w0,w8,w334,w220,w94,w123,w195],[w324,w0,w8,w334,w220,w94,w195],[w335,w0,w8,w220,w94,w123,w195],[w127,w8,w3,w220,w94,w195],[w234,w0,w8,w3,w220,w94,w123],[w0,w224,w3,w220,w94,w195],[w0,w8,w238,w3,w220,w94,w123],[w0,w8,w3,w527,w220,w123,w195],[w0,w8,w3,w336,w220,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 175 [8366477859469879024,15271808522308362975,3310377241295856351,4477386359585046722,16643105010437060851,940545608800738829,1423034325484615999,18312445093292747725,7146643748170993479,12682311936435729599,12943590594176668338,3159824020384906450,14797517716555079467,9163622322277133147,13566184300541900997,14684003886441035791,1869789007007701489,1016842563461124505,11003714375131065446,18219131069540135871,11523005291617390904,13606010951509568767,7849949093990101682,13776322341497921483,13997996160850474420,1236775643]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w331,w76,w82,w3,w13,w94,w195],[w76,w0,w82,w3,w94,w123,w195],[w190,w0,w8,w3,w248,w94,w195],[w190,w525,w0,w192,w3,w13,w195],[w190,w525,w0,w8,w3,w123,w195],[w340,w76,w8,w3,w13,w94,w195],[w190,w76,w8,w3,w258,w94,w195],[w190,w331,w76,w192,w3,w13,w195],[w190,w225,w0,w192,w3,w13,w94],[w190,w76,w197,w3,w13,w94,w195],[w190,w76,w0,w192,w3,w123,w195],[w190,w229,w0,w8,w3,w94,w195],[w190,w225,w0,w8,w3,w94,w123],[w190,w191,w76,w8,w3,w94,w195],[w190,w275,w192,w3,w13,w94,w195],[w190,w275,w8,w3,w94,w123,w195],[w190,w0,w341,w3,w13,w94,w195],[w190,w342,w0,w3,w13,w94,w195],[w190,w0,w82,w3,w94,w123,w195],[w190,w0,w192,w3,w13,w528,w195],[w190,w0,w8,w3,w528,w123,w195],[w190,w0,w192,w3,w21,w94,w195],[w190,w0,w8,w3,w258,w94,w195],[w190,w331,w0,w192,w3,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 103 [17316886683253928394,3391948784008906587,12344559629583364270,1944065837194391339,14136231070023773227,16111892505064855231,13046019167506791234,16091915344018600634,3103071264817675330,3311724055663563487,17707930731466120997,5971532510219394852,9004475622897807568,9596599848224173942,11491162688863936267,3118509147173736290,47725503895167]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w190,w331,w0,w8,w3,w123,w195],[w190,w0,w192,w3,w13,w233,w94],[w190,w0,w197,w3,w13,w94,w195],[w190,w192,w197,w3,w13,w94,w195],[w190,w197,w3,w13,w94,w195],[w190,w344,w192,w3,w13,w94,w195],[w190,w234,w0,w192,w3,w13,w94],[w190,w0,w192,w3,w290,w94,w195],[w190,w235,w0,w192,w3,w13,w94],[w190,w0,w192,w238,w3,w13,w94],[w190,w0,w192,w3,w123,w195],[w190,w0,w8,w3,w233,w94,w123],[w190,w191,w0,w8,w3,w94,w195],[w190,w191,w8,w3,w94,w195],[w190,w234,w0,w8,w3,w94,w123],[w190,w0,w8,w238,w3,w94,w123],[w523,w76,w3,w13,w21,w94,w195],[w76,w8,w3,w524,w21,w94,w195],[w529,w0,w8,w3,w13,w195],[w530,w76,w8,w3,w13,w94,w195],[w0,w8,w3,w524,w21,w94,w195],[w347,w0,w8,w3,w13,w195],[w225,w76,w0,w192,w3,w13,w349],[w225,w76,w0,w350,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 207 [3312906718394119471,11020546605145317333,17982606942366464719,3846882524239871948,11308793308530075379,17826056123054449375,4471311303693668215,18072764323269149431,6589908999541322220,18258401424573332687,12622453058037800823,4093506403414539507,17358479484222071475,15921526074817631533,8277382657641463343,2246130791842009586,3110797868421592309,17625816991985169327,8277425888100824877,18068240449065133300,16097619429989625690,12046554573740832882,2823179419951628239,13898051335541959467,3110851744395940348,5257771407306965215,13024181196440862415,3311182951886282549,3137017006526060584,3754698916697737561,3112910120590434164,6581367929675187321,171]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w348,w76,w8,w3,w13,w195],[w234,w76,w0,w192,w3,w13,w349],[w234,w76,w0,w350,w3,w13,w94],[w344,w76,w192,w3,w13,w349,w195],[w76,w0,w192,w3,w290,w349,w195],[w235,w76,w0,w192,w3,w13,w349],[w76,w0,w192,w238,w3,w13,w349],[w531,w76,w0,w350,w3,w13,w94],[w76,w0,w350,w238,w3,w13,w94],[w0,w8,w3,w210,w13,w94,w349],[w76,w8,w3,w222,w13,w94,w349],[w331,w76,w532,w3,w13,w195],[w76,w8,w3,w248,w21,w94,w195],[w9,w76,w8,w3,w248,w94,w195],[w76,w0,w332,w3,w13,w94,w195],[w76,w0,w192,w3,w13,w248,w195],[w229,w0,w8,w3,w248,w94,w195],[w225,w76,w0,w8,w3,w248,w94],[w76,w352,w8,w3,w248,w94,w195],[w191,w76,w8,w3,w248,w94,w195],[w234,w76,w0,w8,w3,w248,w94],[w76,w0,w332,w3,w248,w94,w195],[w76,w0,w192,w3,w248,w195],[w76,w0,w8,w3,w533,w248,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 154 [9802625930005611231,2188403623837915435,3311696995374422699,11202754627888699496,13367492421393287244,12957359368189054450,14245967003395829242,13960962012519461832,4433844369927129521,16543197014844718220,3102423414007500480,17545757338146341599,6301850674081429289,18212322746549862571,16730297758658189357,16668560178741644479,9430458652319287984,12346618725802905181,735864958453]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w525,w76,w192,w3,w13,w21,w195],[w9,w525,w76,w192,w3,w13,w195],[w9,w525,w76,w8,w3,w123,w195],[w525,w76,w0,w224,w3,w13,w195],[w0,w8,w3,w248,w21,w94,w195],[w9,w0,w8,w3,w248,w94,w195],[w352,w0,w8,w3,w248,w94,w195],[w534,w0,w8,w3,w248,w94,w195],[w191,w0,w8,w3,w248,w94,w195],[w9,w525,w0,w8,w3,w123,w195],[w9,w76,w192,w3,w21,w94,w195],[w76,w8,w3,w124,w21,w94,w195],[w76,w8,w3,w258,w21,w94,w195],[w331,w76,w192,w3,w13,w21,w195],[w76,w197,w3,w13,w21,w94,w195],[w76,w0,w192,w3,w21,w123,w195],[w76,w0,w224,w3,w21,w94,w195],[w535,w76,w8,w39,w13,w94,w195],[w12,w535,w76,w8,w13,w94,w195],[w76,w192,w3,w21,w290,w94,w195],[w76,w192,w3,w13,w343,w94,w195],[w214,w76,w192,w3,w13,w94,w195],[w76,w192,w39,w13,w21,w94,w195],[w12,w76,w192,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 94 [4973732221574645120,12984634277511834531,16073676323004303138,6829862952511910034,3311741304499704543,13636772083962392601,14184855270505950090,14783397803852952518,1991077210327405832,4371636452170306271,62472018096681759]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w434,w76,w192,w3,w13,w21,w195],[w76,w8,w39,w21,w94,w123,w195],[w12,w76,w8,w21,w94,w123,w195],[w76,w8,w3,w278,w21,w123,w195],[w9,w76,w8,w3,w258,w94,w195],[w9,w331,w76,w192,w3,w13,w195],[w9,w331,w76,w8,w3,w123,w195],[w76,w0,w208,w3,w13,w94,w195],[w9,w76,w197,w3,w13,w94,w195],[w9,w76,w0,w192,w3,w123,w195],[w9,w229,w0,w8,w3,w94,w195],[w9,w191,w76,w8,w3,w94,w195],[w76,w82,w3,w13,w128,w94,w195],[w9,w76,w341,w3,w13,w94,w195],[w9,w342,w76,w3,w13,w94,w195],[w9,w76,w82,w3,w94,w123,w195],[w9,w76,w192,w3,w13,w128,w195],[w9,w76,w8,w3,w128,w123,w195],[w9,w76,w208,w3,w13,w94,w195],[w76,w192,w208,w3,w13,w94,w195],[w76,w208,w3,w13,w94,w195],[w315,w76,w192,w3,w13,w94,w195],[w9,w76,w192,w3,w290,w94,w195],[w9,w76,w192,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 159 [10125687949385457485,13782695115618554079,12346529432700907549,2807096093496833967,6426058802101562864,10330407302774297311,473686119359786489,3126614776510945973,17373078525409006303,7808101266413824301,10019086130803302363,10583330527785120013,8861595092468674317,2805904057702413375,15033824767427646175,189960019618244336,4192273386927435248,1953197721277211359,15047211806826537695,16124287779033722352,3310150189963083938,18180884558480859129,2233920597938194733,7201503381283534165,18060242998882656043,18108891591563009037,5907775890588940845,11051]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w9,w229,w76,w8,w3,w94,w195],[w9,w229,w8,w3,w94,w195],[w234,w76,w8,w3,w13,w124,w94],[w536,w0,w8,w3,w124,w94,w195],[w234,w76,w8,w3,w124,w94],[w225,w76,w8,w3,w13,w124,w94],[w76,w8,w537,w13,w124,w94,w195],[w76,w8,w3,w13,w538,w124,w94],[w76,w8,w3,w124,w539,w94,w195],[w536,w76,w8,w3,w124,w94,w195],[w225,w76,w8,w3,w124,w94],[w76,w8,w537,w124,w94,w195],[w76,w8,w3,w538,w124,w94],[w344,w76,w192,w3,w13,w522,w195],[w76,w0,w192,w3,w290,w522,w195],[w234,w76,w8,w3,w13,w258,w94],[w76,w0,w192,w3,w13,w258,w195],[w0,w8,w3,w258,w356,w94,w195],[w225,w76,w0,w8,w3,w258,w94],[w191,w76,w8,w3,w258,w94,w195],[w234,w76,w0,w8,w3,w258,w94],[w234,w76,w8,w3,w258,w94],[w76,w0,w332,w3,w258,w94,w195],[w76,w0,w192,w3,w258,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 220 [1847284994062263007,17343556447312162289,3115134087663131437,15128156156119088415,16080994565069517535,4679794960172757505,10082464574692396631,10055390200387754325,2250828678863965983,16567721344634041695,10761561048990920705,16756922832533373157,14709002177730218177,5831124596046088328,11665990727975356613,3313155857078841456,1814373092726046610,3310334478601336751,6301681795212374379,3124002960111263502,12354483071480626367,12365527718923600101,16549371768368001253,12889115984804534960,1155932926777435131,12747252375822922545,16103450266919509514,364240395240888498,5944704]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w76,w0,w8,w3,w330,w258,w94],[w331,w76,w0,w224,w3,w13,w195],[w225,w76,w8,w3,w13,w258,w94],[w76,w332,w3,w13,w258,w94,w195],[w76,w192,w3,w13,w258,w195],[w76,w8,w3,w13,w330,w258,w94],[w76,w8,w3,w258,w356,w94,w195],[w360,w76,w8,w3,w258,w94,w195],[w225,w76,w8,w3,w258,w94],[w76,w332,w3,w258,w94,w195],[w76,w192,w3,w258,w195],[w76,w8,w3,w330,w258,w94],[w331,w76,w224,w3,w13,w195],[w344,w76,w350,w3,w13,w94,w195],[w76,w0,w350,w3,w290,w94,w195],[w235,w76,w0,w350,w3,w13,w94],[w344,w76,w197,w3,w13,w94,w195],[w76,w0,w197,w3,w290,w94,w195],[w540,w76,w0,w197,w3,w94,w195],[w235,w76,w0,w197,w3,w13,w94],[w76,w0,w192,w197,w3,w123,w195],[w225,w76,w0,w197,w3,w13,w94],[w234,w76,w0,w197,w3,w13,w94],[w234,w76,w197,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 234 [13669233383598502623,16946470744241339066,12760187559697132459,13054530086738266354,6534728756589055498,16092957123481298347,12721174448473030578,3310908422152477362,2209860103673405212,1032273254853886687,4551826041556222687,14042032060587781618,3310397643225751428,1288117831289755756,1941265703153598480,16166480838221021919,8006936911912705665,771528798368882517,12370074994671600351,4467765302190779221,6389532483999510005,15804451465530991915,9185853447617230160,12346525293705123594,13076964215585965824,15054040119899803226,11686269045477915312,1057163035249064655]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w237,w76,w0,w197,w3,w13,w94],[w76,w0,w197,w238,w3,w13,w94],[w76,w0,w197,w3,w13,w123,w195],[w126,w76,w0,w197,w3,w13,w195],[w76,w197,w3,w13,w290,w94,w195],[w76,w197,w3,w290,w94,w195],[w540,w76,w197,w3,w94,w195],[w235,w76,w197,w3,w13,w94],[w333,w76,w192,w3,w13,w94,w195],[w76,w192,w197,w3,w13,w123,w195],[w76,w192,w197,w3,w123,w195],[w225,w76,w197,w3,w13,w94],[w76,w197,w3,w13,w343,w94,w195],[w333,w76,w197,w3,w13,w94,w195],[w237,w76,w197,w3,w13,w94],[w76,w197,w238,w3,w13,w94],[w76,w197,w3,w13,w123,w195],[w126,w76,w197,w3,w13,w195],[w344,w76,w0,w192,w3,w123,w195],[w76,w192,w3,w13,w498,w94,w195],[w344,w76,w192,w3,w13,w123,w195],[w344,w76,w192,w3,w123,w195],[w76,w192,w3,w290,w343,w94,w195],[w315,w76,w192,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 350 [13456407003357114853,969293170917695370,6272602646888551135,12742278774439792555,16501377113269665882,14989574952746400432,16668719446731129568,6269108173002508976,6536273073100520119,17415908831949697504,17731198402531691821,16116396044731751725,772105511082258642,12101360277328691213,1287897553393545224,6380117091048037877,16911503362765153707,1799126226602471632,12334565470529864415,17356658756525678350,13044728387370447352,6998023109433503226,12325523883562423007,8515729374668674475,17676886604077022525,3524831774694403373,18066421762429198136,13065419398056746285,6173061295262191850,940463972527297247,1043303811426173663,940492756899517151,940557830974691983,14996438105676501727,12325917929076104704,6536981845790863589,18065357022933606315,1287964557040460061,9151503151297715451,12744987993894348810,8445098883963096660,725606528432777998,3310380658018922501,16069022550470369065,12906498]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w229,w76,w0,w192,w3,w13,w195],[w191,w76,w0,w192,w3,w13,w195],[w191,w76,w192,w3,w13,w195],[w229,w225,w0,w8,w3,w13,w94],[w354,w229,w0,w8,w3,w13,w94],[w234,w229,w0,w8,w3,w13,w94],[w229,w0,w8,w238,w3,w13,w94],[w191,w234,w76,w8,w3,w13,w94],[w327,w191,w76,w3,w13,w94,w195],[w242,w191,w76,w8,w3,w13,w94],[w191,w225,w76,w8,w3,w13,w94],[w191,w76,w8,w238,w3,w13,w94],[w225,w76,w0,w224,w3,w13,w94],[w76,w0,w261,w3,w13,w94,w195],[w76,w224,w261,w3,w13,w94,w195],[w76,w261,w3,w13,w94,w195],[w541,w76,w224,w3,w13,w94,w195],[w234,w76,w0,w224,w3,w13,w94],[w339,w76,w0,w224,w3,w13,w94],[w76,w0,w224,w238,w3,w13,w94],[w372,w0,w8,w366,w264,w94,w195],[w5,w8,w366,w264,w21,w94,w195],[w274,w5,w0,w366,w264,w94,w195],[w0,w8,w366,w264,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 145 [142323943468691660,17715070621464636400,16118697458490260781,3310903154524944145,12705462875270307277,13104862347500400114,16128199425338172882,11736146827008979637,12808151247072967614,11244975895977582450,3119637683800850239,17774532210791200027,12339066031404584739,3310907807081824207,3188036102519971621,3169740245701635573,14042045714816539483,7939273434852095449,3311790470412236575,13195452754693660558,8213126320522916273,7939269515161914893,4818670998683300575,3311758447136878064,10223980043272900558,17162648405781574328,14119030207581183819,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w0,w8,w366,w264,w94,w123,w195],[w5,w0,w38,w366,w13,w94,w195],[w5,w0,w8,w366,w13,w269,w195],[w372,w263,w8,w366,w13,w94,w195],[w372,w0,w38,w366,w13,w94,w195],[w372,w0,w8,w366,w13,w269,w195],[w0,w8,w366,w13,w269,w195],[w372,w0,w8,w366,w13,w267,w195],[w372,w0,w8,w366,w94,w123,w195],[w5,w0,w350,w366,w13,w94,w195],[w5,w0,w8,w542,w13,w94,w195],[w9,w5,w8,w366,w21,w94,w195],[w274,w5,w0,w366,w21,w94,w195],[w5,w38,w366,w13,w21,w94,w195],[w5,w8,w366,w21,w94,w123,w195],[w9,w5,w8,w366,w94,w123,w195],[w274,w5,w263,w366,w13,w94,w195],[w274,w5,w275,w366,w13,w94,w195],[w274,w5,w0,w366,w94,w123,w195],[w327,w0,w8,w366,w13,w94,w195],[w0,w276,w8,w366,w13,w94,w195],[w5,w127,w8,w366,w13,w94,w195],[w5,w191,w8,w366,w13,w94,w195],[w5,w0,w8,w368,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 111 [3258951499131187935,3311485064507412239,3310760555751485422,17500857259375172671,357458787659095540,16086544369421972191,1018649088236910322,11671675529861018079,17500884772620267823,9003573040152260085,5520431137794170812,17098513074285049919,3191819780624605060,3311465479707578300,1367107437197451183,18378991424679768799,13550768138807467821,4394751522803217119,1093797228045681119,12822556332731084280,584886201844]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w372,w0,w1,w8,w264,w94,w195],[w5,w1,w8,w264,w21,w94,w195],[w274,w5,w0,w1,w264,w94,w195],[w0,w1,w8,w264,w21,w94,w195],[w274,w0,w1,w264,w94,w195],[w190,w0,w1,w13,w264,w94,w195],[w0,w1,w8,w264,w94,w123,w195],[w5,w0,w1,w38,w13,w94,w195],[w5,w0,w1,w8,w13,w269,w195],[w5,w0,w1,w8,w13,w267,w195],[w372,w263,w1,w8,w13,w94,w195],[w372,w0,w1,w38,w13,w94,w195],[w372,w0,w1,w8,w13,w269,w195],[w372,w0,w1,w8,w13,w267,w195],[w372,w0,w1,w8,w94,w123,w195],[w5,w394,w0,w1,w13,w94,w195],[w5,w0,w1,w8,w388,w94,w195],[w323,w0,w1,w8,w13,w521,w195],[w5,w331,w1,w8,w13,w521,w195],[w5,w0,w1,w350,w13,w94,w195],[w543,w0,w1,w187,w8,w13,w195],[w5,w0,w1,w8,w389,w94,w195],[w324,w5,w0,w1,w187,w8,w195],[w9,w5,w1,w8,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 112 [16140670101820817887,4466798835692662787,16072256620834942736,14196436724904489731,14034909548618052546,9240813606446308851,18249112975690252767,17926032049638682546,16437571064334098493,18023190258161271884,3769315431201898285,2160606177753623979,16072432542519779268,11479661015100480771,4465127577542849734,5497751919028686032,5682050950374392052,2159477387042988536,16083415051631529125,13025400701782241299,544474]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w274,w5,w0,w1,w21,w94,w195],[w5,w1,w38,w13,w21,w94,w195],[w5,w1,w8,w21,w94,w123,w195],[w9,w544,w1,w8,w13,w94,w195],[w9,w5,w1,w8,w94,w123,w195],[w5,w0,w1,w8,w124,w94,w195],[w5,w1,w8,w13,w124,w94,w195],[w5,w1,w8,w124,w94,w195],[w135,w5,w331,w1,w8,w13,w195],[w5,w0,w8,w322,w13,w94,w195],[w5,w0,w1,w8,w258,w94,w195],[w5,w8,w322,w13,w94,w195],[w5,w1,w8,w13,w258,w94,w195],[w5,w1,w8,w258,w94,w195],[w5,w331,w1,w8,w13,w123,w195],[w274,w5,w263,w1,w13,w94,w195],[w274,w5,w275,w1,w13,w94,w195],[w274,w5,w0,w1,w94,w123,w195],[w327,w0,w1,w8,w13,w94,w195],[w0,w1,w276,w8,w13,w94,w195],[w5,w127,w1,w8,w13,w94,w195],[w5,w191,w1,w8,w13,w94,w195],[w5,w376,w0,w8,w13,w94,w195],[w5,w0,w38,w3,w264,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 145 [16074468331682020540,17363905514311503185,69629375470088952,9856272693202190280,1090220686053537631,17332232839848556016,12030501384194999157,6896969179048507231,14178671693919682807,1114069489431158258,17824966925271109248,16106947049960285469,13184440946109483601,9754516348959322344,16107253777281584926,16082703876976867921,14124378254654817377,5341059417579188475,13889404575442865932,9533914737055611977,14034364189607452460,17364692758172810745,3855]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w5,w0,w8,w3,w264,w269,w195],[w372,w0,w329,w8,w3,w264,w94],[w372,w263,w8,w3,w264,w94,w195],[w372,w0,w38,w3,w264,w94,w195],[w372,w0,w8,w379,w264,w94,w195],[w372,w0,w8,w380,w264,w94,w195],[w372,w0,w8,w3,w264,w269,w195],[w0,w8,w3,w264,w269,w195],[w372,w0,w8,w3,w264,w267,w195],[w372,w0,w8,w3,w264,w381,w94],[w372,w234,w0,w8,w3,w264,w94],[w372,w0,w8,w238,w3,w264,w94],[w372,w0,w8,w3,w375,w264,w94],[w0,w8,w3,w388,w264,w94,w195],[w274,w323,w0,w3,w264,w94,w195],[w323,w0,w8,w3,w264,w123,w195],[w0,w8,w3,w264,w389,w94,w195],[w274,w0,w187,w3,w264,w94,w195],[w0,w329,w8,w3,w264,w21,w94],[w5,w234,w8,w3,w264,w21,w94],[w5,w329,w8,w3,w264,w21,w94],[w5,w38,w3,w264,w21,w94,w195],[w5,w8,w39,w264,w21,w94,w195],[w12,w5,w8,w264,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 94 [5854101168942146271,18330177635838464991,9312870169694635293,18092050011699876831,1431871031746740541,4466748256546799096,16136747044236943329,16100109044881947411,4463669621668311075,4746763349572968242,8232006327834131966,4268165866717437798,18424351279157089247,8012534838302020157,4464795524417076723,2585060924710969266,13392900309751609160,13526719685790352371,5899437282696804163,4464949946264780720,17495961043400601570,62013]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w5,w8,w238,w3,w264,w21,w94],[w5,w8,w3,w375,w264,w21,w94],[w5,w8,w3,w264,w402,w21,w94],[w5,w8,w3,w264,w124,w94,w195],[w5,w8,w3,w264,w258,w94,w195],[w5,w331,w8,w3,w264,w123,w195],[w274,w5,w263,w3,w264,w94,w195],[w274,w5,w275,w3,w264,w94,w195],[w274,w5,w0,w3,w308,w264,w94],[w274,w545,w0,w3,w264,w94,w195],[w274,w0,w1,w3,w264,w94,w195],[w274,w5,w0,w329,w3,w264,w94],[w274,w5,w234,w0,w3,w264,w94],[w274,w5,w0,w238,w3,w264,w94],[w274,w5,w0,w3,w375,w264,w94],[w327,w0,w8,w3,w264,w94,w195],[w0,w329,w8,w3,w264,w94,w123],[w5,w191,w8,w3,w264,w94,w195],[w234,w0,w8,w3,w264,w21,w94],[w0,w38,w3,w264,w21,w94,w195],[w0,w8,w39,w264,w21,w94,w195],[w12,w0,w8,w264,w21,w94,w195],[w0,w8,w238,w3,w264,w21,w94],[w0,w8,w3,w375,w264,w21,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 47 [4463405738620892127,3960387351033679651,17727258025270641631,4746745757371195178,4845300370119867903,17740768905757144031,4464487195196100669,18015488190700690307,13509432151373747005,3737885702319324940,1133707761708908027]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w0,w8,w3,w264,w402,w21,w94],[w0,w8,w3,w264,w124,w94,w195],[w0,w8,w3,w264,w258,w94,w195],[w331,w0,w8,w3,w264,w123,w195],[w191,w0,w8,w3,w264,w94,w195],[w191,w8,w3,w264,w94,w195],[w234,w0,w8,w3,w264,w94,w123],[w0,w8,w238,w3,w264,w94,w123],[w0,w8,w3,w546,w264,w123,w195],[w0,w8,w3,w375,w264,w94,w123],[w5,w263,w38,w3,w13,w94,w195],[w5,w263,w8,w379,w13,w94,w195],[w5,w263,w8,w380,w13,w94,w195],[w5,w263,w8,w3,w13,w269,w195],[w5,w263,w8,w3,w13,w267,w195],[w372,w263,w329,w8,w3,w13,w94],[w5,w0,w38,w379,w13,w94,w195],[w5,w0,w38,w380,w13,w94,w195],[w5,w0,w38,w3,w13,w269,w195],[w5,w0,w38,w3,w13,w267,w195],[w5,w0,w38,w3,w13,w381,w94],[w372,w0,w329,w38,w3,w13,w94],[w323,w0,w38,w3,w13,w94,w195],[w0,w187,w38,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 103 [17372426908897882363,305665466047652669,4261599260005450719,4917353841001889055,4268115289134325606,17527437714636567007,18208972345396033371,6625627078360269885,11203641123141993459,9312876698032872948,4465824941312057101,16114229046128205713,16118732663591758403,18134885175830457155,927140764253550719,279046352860673596,13102165374101896701,10663754121959963343,16078131336696839670,83]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w5,w0,w329,w38,w3,w13,w94],[w5,w125,w38,w3,w13,w94,w195],[w5,w331,w38,w3,w13,w94,w195],[w5,w234,w0,w38,w3,w13,w94],[w392,w5,w0,w38,w3,w13,w94],[w5,w0,w38,w238,w3,w13,w94],[w5,w0,w38,w3,w94,w123,w195],[w5,w0,w8,w379,w13,w269,w195],[w5,w0,w8,w380,w13,w269,w195],[w5,w0,w8,w380,w13,w267,w195],[w5,w0,w8,w3,w13,w381,w269],[w372,w0,w329,w8,w3,w13,w269],[w5,w0,w329,w8,w3,w13,w269],[w5,w234,w0,w8,w3,w13,w269],[w5,w0,w8,w238,w3,w13,w269],[w5,w0,w8,w3,w13,w267,w381],[w372,w0,w329,w8,w3,w13,w267],[w5,w0,w329,w8,w3,w13,w267],[w5,w234,w0,w8,w3,w13,w267],[w372,w0,w8,w3,w388,w94,w195],[w372,w0,w8,w3,w389,w94,w195],[w5,w547,w8,w3,w13,w94,w195],[w372,w5,w8,w3,w124,w94,w195],[w372,w5,w8,w3,w258,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 121 [8722893395813313787,18094086418416686047,10439138593645780923,6220560750467169783,4463401281434995231,17638945547680362357,3769315431201894717,16090274014850666196,2519424009246716195,17636711160068955980,13992573385307808061,13354263253588524532,4466926670607819513,17318389798054014885,14383168781870405405,4892103197436469319,2572750847876742075,17655148544863231815,4296451096938756864,245]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w372,w0,w276,w8,w3,w94,w195],[w372,w0,w329,w8,w3,w94,w123],[w0,w263,w8,w3,w13,w267,w195],[w372,w234,w263,w8,w3,w13,w94],[w372,w263,w38,w3,w13,w94,w195],[w372,w263,w8,w379,w13,w94,w195],[w372,w263,w8,w380,w13,w94,w195],[w372,w263,w8,w3,w13,w269,w195],[w372,w263,w8,w3,w13,w267,w195],[w372,w263,w8,w3,w13,w381,w94],[w372,w480,w263,w8,w3,w13,w94],[w372,w263,w8,w238,w3,w13,w94],[w372,w263,w8,w3,w94,w123,w195],[w372,w0,w38,w379,w13,w94,w195],[w372,w0,w38,w380,w13,w94,w195],[w548,w0,w38,w3,w13,w94,w195],[w372,w0,w38,w3,w13,w269,w195],[w372,w0,w38,w3,w13,w267,w195],[w0,w38,w3,w13,w267,w94,w195],[w0,w38,w3,w13,w267,w195],[w372,w0,w38,w3,w13,w381,w94],[w372,w234,w0,w38,w3,w13,w94],[w372,w392,w0,w38,w3,w13,w94],[w372,w0,w38,w238,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 103 [11221894381502283249,16084316346694890613,17354643015611577393,3593763135529403709,4463292990840978932,18254178963370008501,13552421741928821053,9222177900418009087,16084311614244468472,14137325952411237971,17351054210341617145,16014769754724959805,17671547441834245984,4463458518702253023,5401134409164513268,4465175334727056719,17754280261767651142,4466813588772693565,13294369080560090998,5061482724107632123,7196618330335359455,1805008373]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w372,w0,w38,w3,w94,w123,w195],[w372,w0,w8,w379,w13,w269,w195],[w0,w8,w379,w13,w269,w195],[w372,w0,w8,w379,w13,w267,w195],[w372,w0,w8,w379,w94,w123,w195],[w372,w0,w8,w380,w13,w269,w195],[w372,w0,w8,w380,w13,w267,w195],[w372,w0,w8,w380,w94,w123,w195],[w372,w549,w8,w3,w13,w94,w195],[w372,w0,w550,w3,w13,w94,w195],[w372,w0,w8,w3,w13,w381,w269],[w372,w234,w0,w8,w3,w13,w269],[w372,w0,w8,w238,w3,w13,w269],[w372,w0,w8,w3,w267,w123,w195],[w372,w0,w8,w3,w13,w267,w381],[w372,w234,w0,w8,w3,w13,w267],[w372,w0,w8,w238,w3,w13,w267],[w372,w0,w8,w3,w267,w389,w195],[w372,w393,w0,w8,w3,w13,w267],[w372,w0,w8,w3,w124,w94,w195],[w372,w0,w8,w3,w258,w94,w195],[w372,w0,w8,w3,w381,w94,w123],[w372,w234,w0,w8,w3,w94,w123],[w372,w0,w8,w238,w3,w94,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 129 [5536399483486538509,16078688926520120287,3324496766080056163,16074179354182279471,15437762360555064419,5506201336400654125,4955284421292876767,2518280960172869647,3430435896055553868,11233734452431418562,17743605710181417519,8618561207833404987,6214393216368000500,15092652359311979487,16088906513663802871,11832207552202159971,14662394065312732273,5461502120213330989,5133526829263863599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w5,w394,w0,w3,w13,w521,w195],[w5,w394,w0,w329,w3,w13,w94],[w408,w5,w0,w3,w13,w94,w195],[w5,w394,w3,w13,w21,w94,w195],[w9,w5,w394,w3,w13,w94,w195],[w5,w234,w394,w0,w3,w13,w94],[w5,w394,w0,w3,w13,w123,w195],[w5,w8,w3,w388,w21,w94,w195],[w9,w5,w8,w3,w388,w94,w195],[w274,w5,w0,w3,w388,w94,w195],[w327,w0,w8,w3,w388,w94,w195],[w5,w0,w329,w8,w3,w388,w94],[w5,w8,w3,w388,w343,w94,w195],[w5,w234,w0,w8,w3,w388,w94],[w408,w5,w0,w3,w388,w94,w195],[w5,w0,w8,w3,w551,w388,w94],[w5,w0,w377,w8,w3,w13,w195],[w323,w0,w329,w8,w3,w13,w521],[w0,w377,w8,w3,w13,w195],[w323,w234,w0,w8,w3,w13,w521],[w5,w397,w8,w3,w13,w94,w195],[w9,w323,w5,w8,w3,w123,w195],[w274,w323,w5,w0,w3,w123,w195],[w323,w0,w276,w8,w3,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 88 [13075039712690507696,9247928462562161083,12397834129298641845,4252660289062848455,537018262471102709,13092112816939286008,4464539732487388669,13059128304319985047,4466290857310895613,13165780368231362999,4310217319086285555,4746650414646082831,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w0,w8,w3,w388,w21,w94,w195],[w9,w0,w8,w3,w388,w94,w195],[w0,w8,w3,w388,w343,w94,w195],[w217,w0,w8,w3,w388,w94,w195],[w274,w323,w0,w3,w21,w94,w195],[w9,w323,w0,w8,w3,w123,w195],[w323,w275,w0,w3,w13,w94,w195],[w274,w323,w0,w3,w123,w195],[w5,w331,w234,w8,w3,w13,w521],[w5,w331,w329,w8,w3,w13,w521],[w5,w0,w187,w350,w3,w13,w195],[w0,w187,w350,w3,w13,w195],[w5,w0,w329,w350,w3,w13,w94],[w5,w234,w0,w350,w3,w13,w94],[w531,w5,w0,w350,w3,w13,w94],[w5,w0,w350,w238,w3,w13,w94],[w543,w0,w187,w329,w8,w3,w13],[w543,w234,w0,w187,w8,w3,w13],[w5,w8,w3,w21,w389,w94,w195],[w9,w5,w8,w3,w389,w94,w195],[w274,w5,w0,w3,w389,w94,w195],[w0,w276,w8,w3,w389,w94,w195],[w5,w0,w329,w8,w3,w389,w94],[w5,w127,w8,w3,w389,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 139 [4271511118965261279,4539826024145436731,9026337556282194889,848715159629067839,3731018978219983024,565149939033755893,4276312694217276283,12370056627792293637,16157519842998172552,9511520685561444177,12689924721089751884,17891826859020439473,8349458098531391293,9786510656343681912,4848440582277408000,78922129874423]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w5,w552,w8,w3,w389,w94,w195],[w5,w234,w0,w8,w3,w389,w94],[w5,w0,w8,w553,w389,w94,w195],[w5,w0,w8,w3,w554,w389,w94],[w324,w5,w0,w187,w329,w8,w3],[w324,w5,w234,w0,w187,w8,w3],[w0,w8,w3,w21,w389,w94,w195],[w274,w0,w187,w3,w21,w94,w195],[w9,w0,w8,w3,w389,w94,w195],[w127,w0,w8,w3,w389,w94,w195],[w0,w8,w3,w389,w555,w94,w195],[w552,w0,w8,w3,w389,w94,w195],[w275,w0,w187,w3,w13,w94,w195],[w9,w5,w38,w3,w21,w94,w195],[w9,w5,w8,w39,w21,w94,w195],[w9,w12,w5,w8,w21,w94,w195],[w5,w8,w3,w124,w21,w94,w195],[w5,w8,w3,w258,w21,w94,w195],[w274,w5,w263,w3,w21,w94,w195],[w274,w5,w275,w3,w21,w94,w195],[w274,w5,w0,w39,w21,w94,w195],[w274,w12,w5,w0,w21,w94,w195],[w5,w234,w38,w3,w13,w21,w94],[w5,w0,w38,w39,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 95 [5680436875417338080,12356100843804510152,16070106445773669500,4299819731563794243,5132904313959724977,524462314268607455,1236306210551226251,16074755510136558559,7058549037737243219,14174098921986324767,13677783731434468531,4124494838774]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w12,w5,w0,w38,w13,w94,w195],[w5,w0,w38,w3,w13,w402,w94],[w0,w276,w8,w3,w21,w94,w195],[w5,w329,w38,w3,w13,w21,w94],[w392,w5,w38,w3,w13,w21,w94],[w5,w38,w39,w13,w21,w94,w195],[w12,w5,w38,w13,w21,w94,w195],[w12,w5,w38,w13,w94,w195],[w5,w38,w238,w3,w13,w21,w94],[w5,w38,w3,w21,w94,w123,w195],[w5,w38,w3,w13,w278,w94,w195],[w434,w5,w38,w3,w13,w94,w195],[w5,w38,w3,w13,w402,w21,w94],[w5,w8,w39,w21,w94,w123,w195],[w12,w5,w8,w21,w94,w123,w195],[w5,w276,w8,w3,w21,w94,w195],[w276,w8,w3,w21,w94,w195],[w5,w8,w3,w278,w21,w123,w195],[w5,w550,w3,w13,w21,w94,w195],[w9,w5,w8,w3,w124,w94,w195],[w9,w5,w8,w3,w258,w94,w195],[w9,w5,w331,w8,w3,w123,w195],[w9,w5,w191,w8,w3,w94,w195],[w403,w9,w5,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 111 [18148868772210527583,9502410761998610959,1008181260803456502,2157575773086269387,18289469750047915839,1440628372230928653,17907402541866139613,16111695818382970387,17839004106421090947,16129710203001096253,9502337094553227603,13772274102544436733,17298201390791467259,16107192234928983024,16071444886009643665,4463511291977136882,16073709075490397993,4466589926011303315,9502446908389580665,11042255175383793150,10655438919115117535,10197239899278783420,17686725421683445589,10655476502465687332,15285757]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w9,w5,w8,w3,w128,w123,w195],[w5,w234,w8,w3,w13,w124,w94],[w274,w5,w0,w3,w124,w94,w195],[w0,w8,w3,w124,w556,w94,w195],[w5,w0,w329,w8,w3,w124,w94],[w5,w127,w8,w3,w124,w94,w195],[w5,w234,w0,w8,w3,w124,w94],[w5,w234,w8,w3,w124,w94],[w5,w0,w8,w537,w124,w94,w195],[w5,w0,w8,w3,w538,w124,w94],[w5,w472,w0,w8,w3,w13,w195],[w5,w329,w8,w3,w13,w124,w94],[w5,w8,w537,w13,w124,w94,w195],[w5,w8,w3,w13,w538,w124,w94],[w5,w8,w3,w124,w556,w94,w195],[w5,w557,w8,w3,w124,w94,w195],[w5,w329,w8,w3,w124,w94],[w5,w8,w537,w124,w94,w195],[w5,w8,w3,w538,w124,w94],[w5,w234,w8,w3,w13,w258,w94],[w274,w5,w0,w3,w258,w94,w195],[w327,w0,w8,w3,w258,w94,w195],[w0,w328,w8,w3,w258,w94,w195],[w5,w0,w329,w8,w3,w258,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 160 [5904765447175749105,17005671114924625167,506942238777937744,17919828419004029191,12610348696483139328,8205431316300774902,17023786770837799159,4268015747880467259,2157240907223314655,17870549082693385335,13899516890116764928,17356889456576474974,17909807397427550781,9227725131970718269,17044003760262614814,4286162345618165,12947882286343127280,13897866507917178131,8665452847902117642,888145020]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w5,w191,w8,w3,w258,w94,w195],[w5,w234,w0,w8,w3,w258,w94],[w5,w234,w8,w3,w258,w94],[w408,w5,w0,w3,w258,w94,w195],[w5,w0,w8,w3,w330,w258,w94],[w5,w410,w0,w3,w13,w94,w195],[w274,w5,w331,w0,w3,w123,w195],[w331,w0,w276,w8,w3,w13,w195],[w5,w331,w127,w8,w3,w13,w195],[w5,w329,w8,w3,w13,w258,w94],[w5,w8,w3,w13,w330,w258,w94],[w327,w5,w8,w3,w258,w94,w195],[w5,w8,w3,w258,w558,w94,w195],[w5,w328,w8,w3,w258,w94,w195],[w5,w329,w8,w3,w258,w94],[w5,w8,w3,w330,w258,w94],[w5,w331,w276,w8,w3,w13,w195],[w190,w5,w263,w3,w13,w94,w195],[w5,w275,w263,w3,w13,w94,w195],[w274,w5,w234,w263,w3,w13,w94],[w274,w5,w263,w3,w13,w308,w94],[w274,w5,w263,w329,w3,w13,w94],[w274,w5,w480,w263,w3,w13,w94],[w274,w5,w263,w238,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 124 [6502622821446049553,17325471409749916672,1080879647587759475,5849700993138029024,8018557840933626847,17415520914372181493,4463261407234857533,13277138759497776487,17654383537043100595,11886407838206148352,7707124546553311291,11808172145178398735,1110970011891335418,17676634378848583152,1653072855523397376,17897077586486317071,4464544708007550865,441328840474877898]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w274,w5,w263,w3,w94,w123,w195],[w274,w5,w412,w0,w3,w13,w195],[w274,w5,w234,w275,w3,w13,w94],[w274,w5,w275,w3,w13,w308,w94],[w274,w275,w413,w3,w13,w94,w195],[w274,w5,w275,w329,w3,w13,w94],[w274,w5,w275,w311,w13,w94,w195],[w274,w5,w432,w275,w13,w94,w195],[w274,w5,w275,w3,w13,w414,w195],[w274,w5,w412,w275,w3,w13,w195],[w274,w5,w493,w275,w3,w13,w94],[w274,w5,w275,w238,w3,w13,w94],[w274,w5,w275,w3,w94,w123,w195],[w5,w275,w0,w3,w94,w123,w195],[w274,w5,w549,w3,w13,w94,w195],[w274,w5,w559,w3,w13,w94,w195],[w274,w5,w0,w3,w560,w123,w195],[w274,w5,w0,w276,w3,w94,w195],[w274,w5,w191,w0,w3,w94,w195],[w274,w5,w191,w3,w94,w195],[w5,w407,w0,w3,w13,w94,w195],[w327,w0,w329,w8,w3,w13,w94],[w327,w8,w261,w3,w13,w94,w195],[w327,w407,w0,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 63 [4466743282796831199,2157421994117193722,12961353396533845898,1097539040819494385,1637686334372396532,17460239474686808655,15645322852670103394,4466993447872183797,6740549401374055745,12949489072377279455,12742325264580981179,102313564519931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w327,w0,w8,w416,w13,w94,w195],[w327,w0,w561,w8,w13,w94,w195],[w327,w0,w562,w8,w3,w13,w94],[w327,w234,w0,w8,w3,w13,w94],[w327,w0,w8,w238,w3,w13,w94],[w0,w276,w329,w8,w3,w13,w94],[w234,w0,w276,w8,w3,w13,w94],[w0,w400,w276,w8,w13,w94,w195],[w281,w0,w276,w8,w13,w94,w195],[w0,w401,w276,w8,w3,w13,w94],[w0,w276,w8,w238,w3,w13,w94],[w5,w234,w127,w8,w3,w13,w94],[w5,w127,w329,w8,w3,w13,w94],[w5,w563,w127,w8,w3,w13,w94],[w5,w127,w8,w238,w3,w13,w94],[w5,w191,w234,w8,w3,w13,w94],[w5,w191,w329,w8,w3,w13,w94],[w5,w191,w407,w3,w13,w94,w195],[w5,w242,w191,w8,w3,w13,w94],[w5,w191,w8,w238,w3,w13,w94],[w0,w82,w8,w3,w249,w21,w94],[w234,w0,w82,w8,w3,w21,w94],[w0,w82,w8,w420,w21,w94,w195],[w457,w0,w82,w8,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 126 [14681981066088936204,1152282984520289353,17714641944274754885,12961147795044813629,1133775885765424605,16869912256753393621,18234063606563953659,5315254575142139831,17349078822053810108,16135058258979408189,1295828964515903553,18348192421194829693,882142270254480189,4969670646968209215,17666526490613732699,4278195205424495377,4464601315493065695,4421226681338158971,12961079299322954719,5963544220013556152,13238533087198175069,2352758264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w459,w0,w82,w8,w3,w21,w94],[w0,w82,w38,w3,w21,w94,w195],[w0,w82,w8,w39,w21,w94,w195],[w12,w0,w82,w8,w21,w94,w195],[w0,w82,w8,w238,w3,w21,w94],[w0,w82,w8,w3,w402,w21,w94],[w9,w0,w8,w3,w21,w267,w195],[w0,w8,w208,w3,w21,w94,w195],[w9,w8,w197,w3,w21,w94,w195],[w9,w0,w8,w3,w343,w94,w195],[w9,w214,w0,w8,w3,w94,w195],[w9,w12,w0,w8,w21,w94,w369],[w279,w9,w12,w0,w8,w21,w94],[w279,w9,w12,w0,w8,w94],[w564,w0,w8,w3,w21,w94,w195],[w274,w523,w0,w3,w21,w94,w195],[w523,w0,w38,w3,w13,w94,w195],[w0,w8,w3,w124,w21,w94,w565],[w566,w0,w8,w3,w124,w21,w94],[w0,w8,w3,w124,w21,w94,w240],[w234,w0,w8,w3,w124,w21,w94],[w0,w567,w8,w3,w21,w94,w195],[w0,w38,w8,w3,w124,w94,w195],[w0,w8,w537,w124,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 78 [16090303675050527627,8952575720752543171,13766114908988842031,17640798548871219992,11258428163656338493,15327072050531786541,3255412251845505746,16108404418344640396,12951156335037706883,14137958234821964923,4463203861717073399,63688165141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w426,w0,w8,w124,w21,w94,w195],[w0,w8,w39,w124,w21,w94,w195],[w12,w0,w8,w124,w21,w94,w195],[w0,w8,w238,w3,w124,w21,w94],[w245,w0,w8,w3,w124,w21,w94],[w0,w8,w3,w538,w124,w21,w94],[w425,w0,w8,w3,w124,w21,w94],[w0,w8,w3,w124,w402,w21,w94],[w279,w0,w8,w3,w124,w21,w94],[w0,w568,w8,w3,w21,w94,w195],[w279,w12,w125,w0,w8,w13,w94],[w408,w0,w8,w3,w21,w94,w195],[w0,w8,w569,w258,w21,w94,w195],[w0,w8,w569,w13,w21,w94,w570],[w571,w0,w8,w258,w21,w94,w195],[w0,w8,w3,w258,w21,w94,w570],[w0,w572,w8,w3,w258,w21,w94],[w0,w8,w3,w258,w21,w94,w240],[w234,w0,w8,w3,w258,w21,w94],[w0,w332,w8,w3,w21,w94,w195],[w0,w38,w8,w3,w258,w94,w195],[w0,w192,w8,w3,w258,w21,w195],[w0,w8,w39,w258,w21,w94,w195],[w12,w0,w8,w258,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 109 [14190072687405293452,954199912812920311,8954079405041073652,8630159459389266796,10340531727868231380,4754045605031722487,3759711196982808436,5136016395917790988,12885888683810468679,13509744552215760059,17613900565582311643,16090585151425166653,5680218840647336915,102520731213724]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w0,w8,w238,w3,w258,w21,w94],[w245,w0,w8,w3,w258,w21,w94],[w0,w8,w3,w330,w258,w21,w94],[w573,w0,w8,w3,w258,w21,w94],[w0,w8,w3,w258,w278,w21,w195],[w0,w8,w3,w258,w402,w21,w94],[w279,w0,w8,w3,w258,w21,w94],[w410,w0,w8,w3,w21,w94,w195],[w331,w275,w8,w3,w21,w94,w195],[w274,w331,w0,w192,w3,w21,w195],[w331,w0,w38,w192,w3,w13,w195],[w344,w331,w8,w3,w13,w21,w195],[w214,w331,w0,w8,w3,w13,w195],[w279,w12,w331,w0,w8,w13,w94],[w190,w263,w8,w3,w21,w94,w195],[w275,w263,w8,w3,w21,w94,w195],[w274,w234,w263,w8,w3,w21,w94],[w274,w263,w8,w3,w308,w21,w94],[w274,w480,w263,w8,w3,w21,w94],[w274,w263,w6,w3,w21,w94,w195],[w274,w263,w38,w3,w21,w94,w195],[w274,w263,w192,w3,w21,w94,w195],[w274,w263,w8,w39,w21,w94,w195],[w274,w12,w263,w8,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 70 [10177559551674864607,5101368123804334900,4691013445304914300,5600221172750662524,3386907905827790829,17302566071121855157,2158583076998888765,15267054246187445675,10031519637918249685,7059233730786415583,12711455]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w274,w263,w8,w238,w3,w21,w94],[w274,w263,w8,w3,w402,w21,w94],[w274,w412,w0,w8,w3,w21,w195],[w274,w234,w275,w8,w3,w21,w94],[w574,w275,w8,w3,w21,w94,w195],[w275,w8,w3,w560,w21,w94,w195],[w274,w275,w8,w3,w308,w21,w94],[w274,w275,w8,w311,w21,w94,w195],[w274,w432,w275,w8,w21,w94,w195],[w274,w433,w275,w8,w3,w94,w195],[w274,w275,w8,w3,w21,w414,w195],[w274,w412,w275,w8,w3,w21,w195],[w274,w493,w275,w8,w3,w21,w94],[w274,w275,w6,w3,w21,w94,w195],[w274,w275,w38,w3,w21,w94,w195],[w274,w275,w192,w3,w21,w94,w195],[w274,w275,w8,w39,w21,w94,w195],[w274,w12,w275,w8,w21,w94,w195],[w274,w275,w8,w238,w3,w21,w94],[w274,w275,w8,w3,w402,w21,w94],[w275,w0,w192,w3,w21,w94,w195],[w274,w549,w8,w3,w21,w94,w195],[w274,w559,w8,w3,w21,w94,w195],[w274,w8,w3,w21,w494,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 52 [15976714073651532767,15819981374187706555,16140124778128465803,12746276798207669105,17405246446055062488,13813066847157423677,4463928750297185234,17420736856646553374,3391982096323657277,261]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w575,w274,w8,w3,w21,w94,w195],[w274,w0,w192,w3,w560,w21,w195],[w430,w274,w0,w8,w3,w94,w195],[w274,w0,w38,w3,w308,w21,w94],[w274,w234,w0,w38,w3,w21,w94],[w274,w0,w576,w3,w21,w94,w195],[w274,w577,w0,w3,w21,w94,w195],[w274,w392,w0,w38,w3,w21,w94],[w274,w0,w38,w39,w21,w94,w195],[w274,w12,w0,w38,w21,w94,w195],[w274,w0,w38,w238,w3,w21,w94],[w274,w0,w38,w3,w402,w21,w94],[w274,w0,w197,w3,w21,w94,w195],[w274,w192,w197,w3,w21,w94,w195],[w274,w197,w3,w21,w94,w195],[w274,w344,w192,w3,w21,w94,w195],[w274,w0,w192,w3,w343,w94,w195],[w274,w214,w0,w192,w3,w94,w195],[w274,w214,w0,w3,w21,w94,w195],[w274,w0,w192,w39,w21,w94,w195],[w274,w12,w0,w192,w21,w94,w195],[w434,w274,w0,w192,w3,w21,w195],[w274,w0,w550,w3,w21,w94,w195],[w0,w38,w3,w13,w21,w267,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 81 [12731884864264383488,18289469017719313079,13794030834981752381,18248439997264641800,16419899898603605565,13466853412280699897,14861311301523861680,4466796697896215519,13970047231632162814,13457121830162272498,14173407535426943680,3191698602897325555,16069314189710975967,16082140903751221491,13956083]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w372,w0,w38,w39,w13,w94,w195],[w372,w12,w0,w38,w13,w94,w195],[w372,w0,w38,w3,w13,w402,w94],[w0,w576,w8,w3,w21,w123,w195],[w38,w197,w3,w13,w21,w94,w195],[w0,w38,w3,w21,w290,w94,w195],[w0,w38,w3,w13,w343,w94,w195],[w0,w38,w192,w39,w13,w94,w195],[w12,w0,w38,w192,w13,w94,w195],[w0,w38,w192,w3,w21,w123,w195],[w434,w0,w38,w192,w3,w13,w195],[w0,w38,w192,w3,w13,w402,w94],[w0,w38,w8,w39,w94,w123,w195],[w12,w0,w38,w8,w94,w123,w195],[w0,w38,w224,w3,w21,w94,w195],[w0,w38,w8,w3,w278,w123,w195],[w0,w38,w8,w3,w402,w94,w123],[w436,w0,w38,w3,w13,w94,w195],[w0,w38,w8,w3,w524,w94,w195],[w0,w576,w38,w8,w3,w123,w195],[w0,w38,w8,w3,w248,w94,w195],[w577,w0,w38,w192,w3,w13,w195],[w0,w38,w197,w3,w13,w94,w195],[w38,w192,w197,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 82 [4548422309006066143,9796160281209150970,17924129975975415803,4570940273372122941,17351682435644120845,17572848174248365968,1005978231639064055,12627523756030631727,11200238900322627615,14624278427473605599,9502465419289395444,8563662821440457464,4466684335004382175,7240930442126277551,18299215207701738463,15275915128746336061,1045471]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w38,w197,w3,w13,w94,w195],[w344,w38,w192,w3,w13,w94,w195],[w234,w0,w38,w192,w3,w13,w94],[w392,w0,w38,w192,w3,w13,w94],[w0,w38,w192,w3,w290,w94,w195],[w0,w38,w3,w290,w94,w195],[w235,w0,w38,w192,w3,w13,w94],[w0,w38,w192,w238,w3,w13,w94],[w0,w38,w192,w3,w123,w195],[w234,w0,w38,w8,w3,w94,w123],[w392,w0,w38,w8,w3,w94,w123],[w0,w38,w8,w238,w3,w94,w123],[w263,w8,w380,w13,w21,w94,w195],[w263,w8,w3,w264,w21,w94,w195],[w263,w8,w3,w13,w21,w267,w195],[w372,w263,w8,w39,w13,w94,w195],[w372,w12,w263,w8,w13,w94,w195],[w372,w263,w8,w3,w13,w402,w94],[w0,w8,w379,w264,w21,w94,w195],[w0,w8,w379,w13,w21,w269,w195],[w0,w8,w379,w13,w21,w267,w195],[w0,w8,w380,w264,w21,w94,w195],[w0,w8,w380,w13,w21,w269,w195],[w0,w8,w380,w13,w21,w267,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 141 [17833479931216999168,351017223105478733,17239208998663476210,351069999492030299,14778004584434366896,14785403324919645407,351140368269762423,13608476058304138745,17799597213492310706,6615873554466455629,17490297461103527135,351224881246957645,5617595932869867108,13857009610375880544,5959032923010050859,5618723993925147515,3443865366492929888,18376058193388614847,9312875942115025229,2158373070254766223,2157448882108460807,16087735252454530892,2159616738883138580,3400768320937368583,8949935949884771826,11478604477536605407,17096587864906808822]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w0,w8,w3,w264,w21,w269,w195],[w0,w8,w3,w264,w21,w267,w195],[w0,w8,w3,w264,w21,w381,w94],[w372,w0,w8,w39,w264,w94,w195],[w372,w12,w0,w8,w264,w94,w195],[w372,w0,w8,w3,w264,w402,w94],[w372,w0,w8,w39,w13,w269,w195],[w372,w12,w0,w8,w13,w269,w195],[w372,w0,w8,w3,w13,w402,w269],[w0,w8,w3,w13,w21,w267,w381],[w372,w0,w8,w39,w13,w267,w195],[w372,w12,w0,w8,w13,w267,w195],[w372,w0,w8,w3,w13,w402,w267],[w0,w8,w3,w21,w267,w123,w195],[w8,w3,w13,w21,w267,w494,w195],[w234,w0,w8,w3,w13,w21,w267],[w0,w8,w39,w13,w21,w267,w195],[w12,w0,w8,w13,w21,w267,w195],[w0,w8,w238,w3,w13,w21,w267],[w0,w8,w3,w21,w267,w389,w195],[w0,w8,w3,w13,w402,w21,w267],[w393,w0,w8,w3,w13,w21,w267],[w372,w0,w8,w39,w94,w123,w195],[w372,w12,w0,w8,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 115 [7716037945483400415,5620407472007943391,11259366279890275377,12714189381812557023,11623226678431534591,6637725466969795060,3396548381525087455,7196543364996396226,14420312664133915889,2247082844996194004,5171244938337340915,5176644995648743861,17434524307311443447,14424816253652910669,6214393699067121143,7367312052334839765,15344876496433164852,14426163631906650052,3683817080468541252,186543]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w372,w0,w8,w3,w278,w123,w195],[w372,w0,w8,w3,w402,w94,w123],[w234,w8,w197,w3,w13,w21,w94],[w333,w0,w8,w3,w21,w94,w195],[w235,w8,w197,w3,w13,w21,w94],[w333,w8,w197,w3,w21,w94,w195],[w237,w8,w197,w3,w13,w21,w94],[w8,w197,w39,w13,w21,w94,w195],[w12,w8,w197,w13,w21,w94,w195],[w8,w197,w238,w3,w13,w21,w94],[w8,w197,w3,w13,w402,w21,w94],[w344,w234,w8,w3,w13,w21,w94],[w344,w235,w8,w3,w13,w21,w94],[w344,w8,w442,w13,w21,w94,w195],[w344,w8,w578,w13,w21,w94,w195],[w344,w8,w579,w3,w13,w94,w195],[w344,w8,w580,w3,w13,w21,w94],[w344,w8,w39,w13,w21,w94,w195],[w12,w344,w8,w13,w21,w94,w195],[w344,w8,w238,w3,w13,w21,w94],[w344,w8,w3,w13,w402,w21,w94],[w214,w0,w8,w3,w290,w94,w195],[w235,w0,w8,w3,w21,w290,w94],[w505,w8,w3,w21,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 89 [15812372055422325437,13509809249671701471,4377485504317095351,16122391875940105661,18222653918679970052,18294711516937277245,15817290567831281469,13341033326018749407,18320077807177035991,3998203299923162079,14461966333253461215,5751745419451268151,17816815203810168310,3748970572584659245,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w217,w8,w3,w21,w290,w94,w195],[w234,w0,w8,w3,w21,w290,w94],[w0,w8,w39,w21,w290,w94,w195],[w12,w0,w8,w21,w290,w94,w195],[w0,w8,w437,w21,w290,w94,w195],[w289,w0,w8,w21,w290,w94,w195],[w0,w8,w238,w3,w21,w290,w94],[w0,w8,w3,w402,w21,w290,w94],[w0,w8,w3,w21,w438,w290,w94],[w235,w0,w8,w3,w13,w343,w94],[w0,w8,w39,w13,w343,w94,w195],[w12,w0,w8,w13,w343,w94,w195],[w0,w8,w3,w13,w402,w343,w94],[w217,w8,w3,w13,w343,w94,w195],[w234,w0,w8,w3,w13,w343,w94],[w0,w8,w581,w13,w343,w94,w195],[w448,w0,w8,w13,w343,w94,w195],[w0,w8,w238,w3,w13,w343,w94],[w333,w0,w8,w3,w343,w94,w195],[w0,w8,w3,w13,w582,w343,w94],[w214,w235,w0,w8,w3,w13,w94],[w214,w0,w192,w8,w3,w123,w195],[w214,w0,w8,w39,w13,w94,w195],[w12,w214,w0,w8,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 128 [14146656212658272497,15295222819822231415,9245309719939921998,3809832890858266424,3696891056576548338,3809840364583662815,14812125814210121205,17833205248004749252,18253359433507078189,1152132003925128012,8308573655215962552,11262654997667248909,18243180619536319759,18090215966443582687,3809970092561282271,14680604195171662263,14073178946710855451,1097835642651227359,1152135026894041285,16719768460792]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w214,w0,w8,w3,w21,w123,w195],[w434,w214,w0,w8,w3,w13,w195],[w214,w0,w8,w3,w13,w402,w94],[w315,w214,w0,w8,w3,w94,w195],[w451,w214,w0,w8,w3,w13,w94],[w214,w234,w0,w8,w3,w13,w94],[w214,w0,w8,w238,w3,w13,w94],[w214,w0,w8,w3,w123,w195],[w0,w192,w8,w39,w21,w123,w195],[w12,w0,w192,w8,w21,w123,w195],[w0,w224,w8,w39,w21,w94,w195],[w0,w8,w39,w278,w21,w123,w195],[w12,w0,w8,w21,w94,w123,w240],[w12,w0,w224,w8,w21,w94,w195],[w12,w0,w8,w278,w21,w123,w195],[w279,w12,w0,w8,w21,w94,w123],[w279,w12,w0,w8,w94,w123],[w279,w12,w0,w8,w13,w278,w94],[w279,w434,w12,w0,w8,w13,w94],[w316,w0,w8,w3,w21,w94,w195],[w127,w8,w4,w3,w21,w94,w195],[w234,w0,w224,w8,w3,w21,w94],[w583,w0,w8,w3,w21,w94,w195],[w339,w0,w224,w8,w3,w21,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 120 [17313209103597581535,1098303074967688269,15037594881394211707,13257229845317598132,5620407968368751031,6074777243882593348,4962723137550415439,17889669142927396338,10511235632764761165,5617753311056598518,11474606928648031636,14480002941274603999,9292266137826631159,5425566979898593759,3256659179281447148,15193120683597559823,14394383133489542322,14465724592791933655,9291175446721089016,17500640566582629151,1572846405509163805,24424334597241739]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w0,w224,w8,w238,w3,w21,w94],[w0,w224,w8,w3,w402,w21,w94],[w0,w8,w3,w278,w21,w123,w240],[w234,w0,w8,w3,w278,w21,w123],[w436,w0,w8,w3,w21,w123,w195],[w0,w8,w238,w3,w278,w21,w123],[w245,w0,w8,w3,w278,w21,w123],[w584,w0,w8,w3,w278,w21,w195],[w0,w8,w3,w278,w21,w123,w585],[w586,w0,w8,w3,w278,w21,w123],[w0,w8,w3,w278,w402,w21,w123],[w279,w0,w8,w3,w278,w21,w123],[w8,w3,w222,w13,w278,w21,w94],[w0,w8,w3,w13,w21,w587,w94],[w287,w0,w8,w3,w13,w278,w94],[w0,w8,w3,w124,w21,w94,w585],[w586,w0,w8,w3,w124,w21,w94],[w0,w8,w588,w258,w21,w94,w195],[w0,w8,w588,w13,w21,w94,w589],[w0,w8,w590,w258,w21,w94,w195],[w0,w8,w3,w258,w21,w94,w589],[w0,w8,w3,w258,w21,w591,w94],[w9,w0,w8,w3,w528,w123,w195],[w190,w0,w192,w3,w13,w128,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 96 [15914670909346759903,14933362811673529852,6592245059402220767,17507103333740991711,18175948781159695405,3804219770400989131,15842479409847143291,16083703495700700975,4908813866883748180,879378393923203271,12918371896835654415,468140666999650127]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w190,w0,w8,w3,w128,w123,w195],[w190,w0,w208,w3,w13,w94,w195],[w190,w0,w192,w3,w13,w249,w94],[w190,w9,w197,w3,w13,w94,w195],[w190,w9,w0,w192,w3,w123,w195],[w190,w0,w8,w3,w249,w94,w123],[w190,w9,w191,w8,w3,w94,w195],[w0,w82,w8,w3,w124,w94,w195],[w403,w0,w82,w3,w13,w94,w195],[w0,w82,w8,w3,w258,w94,w195],[w0,w82,w8,w3,w128,w123,w195],[w0,w82,w8,w420,w13,w94,w250],[w9,w0,w8,w420,w13,w94,w456],[w9,w0,w82,w420,w13,w94,w369],[w9,w0,w341,w8,w3,w123,w195],[w0,w82,w8,w3,w249,w94,w123],[w9,w191,w82,w8,w3,w94,w195],[w394,w0,w82,w3,w13,w94,w195],[w331,w0,w82,w8,w3,w123,w195],[w0,w82,w8,w420,w13,w94,w240],[w0,w82,w8,w420,w13,w94,w456],[w0,w82,w420,w13,w94,w369],[w0,w82,w8,w420,w94,w123,w195],[w457,w0,w82,w8,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 143 [15577712468985171789,17533884558920207856,17982694045874341197,456234882305724299,17489956912022077773,17750057520127614823,5618333853135762765,3312772321343458629,6115753388951265173,5618446937120585991,4336763320260030645,14038494971673529846,2161359343752912382,16085800082119647101,4579299968210042544,14041191057099140596,17965667333695125435,14420476513061164365,6115760458114661814,15186362446791368479,12745183698569002690,13930160572264006350,13897963374438963400,18352414682179882695,13553105855106219021,8939067820849697523,16121902554818076491,2513]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w0,w82,w8,w3,w388,w94,w195],[w0,w341,w82,w8,w3,w123,w195],[w0,w82,w8,w3,w389,w94,w195],[w191,w0,w82,w8,w3,w94,w195],[w191,w82,w8,w3,w94,w195],[w234,w0,w82,w8,w3,w94,w123],[w459,w0,w82,w8,w3,w94,w123],[w0,w82,w8,w238,w3,w94,w123],[w9,w0,w8,w209,w13,w128,w94],[w9,w0,w8,w3,w258,w94,w250],[w9,w0,w8,w3,w128,w123,w250],[w9,w0,w8,w3,w258,w249,w94],[w9,w0,w8,w3,w128,w249,w123],[w9,w0,w8,w202,w13,w128,w94],[w9,w0,w8,w3,w258,w94,w240],[w9,w0,w8,w3,w128,w123,w240],[w9,w234,w0,w8,w3,w258,w94],[w9,w234,w0,w8,w3,w128,w123],[w403,w9,w0,w8,w3,w123,w195],[w9,w0,w8,w3,w128,w290,w195],[w9,w0,w192,w8,w3,w258,w195],[w9,w0,w8,w258,w592,w94,w195],[w9,w0,w8,w128,w592,w123,w195],[w9,w0,w8,w13,w592,w94,w593]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 135 [13064368865925875523,4270407488382750589,16088632436696297287,17826618490863088996,16115654050126464589,7162094594315958610,15442276207503494646,5620040297468469051,13237119931918269430,13095274563286024444,17995190987929895159,14634251269173086029,12859148306143457099,17497363528045980789,16099318036698969933,13670473594201027444,2264320014539931065,13147378933040018131,16130727675710797517,12785074713914689140,7489801275756072439,17518953022812255344,205473585]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w150,w9,w0,w8,w258,w94,w195],[w150,w9,w0,w8,w128,w123,w195],[w0,w8,w3,w254,w13,w128,w94],[w9,w8,w3,w222,w13,w128,w94],[w9,w0,w8,w3,w13,w594,w94],[w9,w0,w8,w238,w3,w258,w94],[w9,w0,w8,w238,w3,w128,w123],[w245,w9,w0,w8,w3,w258,w94],[w245,w9,w0,w8,w3,w128,w123],[w9,w0,w8,w3,w258,w94,w593],[w9,w595,w0,w8,w3,w258,w94],[w9,w0,w8,w3,w330,w258,w94],[w573,w9,w0,w8,w3,w258,w94],[w9,w596,w0,w8,w3,w128,w195],[w9,w0,w8,w3,w128,w123,w593],[w9,w595,w0,w8,w3,w128,w123],[w9,w394,w0,w8,w3,w123,w195],[w9,w0,w8,w569,w258,w94,w195],[w9,w0,w8,w569,w13,w94,w570],[w9,w331,w0,w8,w569,w123,w195],[w9,w571,w0,w8,w258,w94,w195],[w9,w331,w571,w0,w8,w123,w195],[w9,w0,w8,w3,w258,w94,w570],[w9,w0,w572,w8,w3,w258,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 104 [13672282166124547911,17372099890757074364,11203909639799011149,5616518205795392948,2139600469417249687,8421507309714213772,6573132160349109689,3998289706981422303,1255398029955417796,1643097943875218651,2257674631982724529,4559845095120297851,1228973574780301820,14356844]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w9,w331,w0,w8,w3,w290,w195],[w9,w331,w0,w597,w8,w3,w195],[w0,w8,w208,w3,w13,w249,w94],[w9,w0,w8,w208,w3,w123,w195],[w0,w8,w208,w3,w290,w94,w195],[w235,w0,w8,w208,w3,w13,w94],[w0,w192,w8,w208,w3,w123,w195],[w234,w0,w8,w208,w3,w13,w94],[w0,w8,w208,w3,w343,w94,w195],[w252,w0,w8,w208,w3,w13,w94],[w0,w8,w208,w238,w3,w13,w94],[w0,w8,w208,w3,w123,w195],[w9,w234,w8,w197,w3,w13,w94],[w9,w0,w8,w197,w3,w123,w195],[w9,w8,w197,w3,w290,w94,w195],[w9,w235,w8,w197,w3,w13,w94],[w9,w192,w8,w197,w3,w123,w195],[w8,w462,w197,w3,w13,w94,w195],[w9,w8,w197,w3,w13,w249,w94],[w9,w8,w197,w3,w343,w94,w195],[w9,w237,w8,w197,w3,w13,w94],[w9,w8,w197,w238,w3,w13,w94],[w9,w8,w197,w3,w123,w195],[w9,w344,w8,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 190 [18139227833727054305,18407582928285365471,4609766264496130125,1202769298513387284,6564609983234772807,9574417709643653067,6566356579527446003,17849372340580481947,13625726385709340749,5619570624824326923,16094589969584283496,16072638559193905284,3313106570961615236,13672304281024520058,17756521630592238815,3456809580281984845,2504838056197950972,16122250496739017951,11592192589487274372,4175000542149061887,5620350789874802491,8376432186252652809,11237071842986278095,2976300019746832242,13201543591276520205,13629690033430460349,14689464549364784907,15796257905536570591,16111994838701348063,12988174568282912340,5620350644846677491,1005498177850954057,13638025018674003961,16122250501034049469,78568617321953684]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w9,w344,w192,w8,w3,w123,w195],[w9,w217,w192,w8,w3,w94,w195],[w9,w235,w0,w8,w3,w290,w94],[w9,w0,w8,w3,w249,w290,w94],[w9,w505,w8,w3,w290,w94,w195],[w9,w217,w0,w8,w3,w94,w195],[w9,w217,w8,w3,w290,w94,w195],[w9,w217,w8,w3,w94,w195],[w9,w234,w0,w8,w3,w290,w94],[w9,w0,w8,w437,w290,w94,w195],[w9,w289,w0,w8,w290,w94,w195],[w9,w0,w8,w238,w3,w290,w94],[w9,w0,w8,w3,w438,w290,w94],[w9,w191,w0,w192,w8,w3,w195],[w9,w191,w192,w8,w3,w195],[w9,w191,w0,w8,w3,w94,w250],[w9,w191,w0,w8,w3,w249,w94],[w9,w242,w191,w0,w8,w3,w94],[w243,w9,w191,w0,w8,w3,w94],[w9,w191,w8,w4,w3,w94,w195],[w9,w26,w191,w8,w3,w94,w195],[w9,w191,w0,w8,w3,w94,w240],[w9,w191,w8,w3,w94,w240],[w9,w191,w234,w0,w8,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 184 [18056302084091993329,1202945922940480525,18280752767372596447,13660789702617975117,5620093070787820317,17412287294672179193,11880232980655843917,17343570612103826932,15123036935286647373,16107772766801698302,10727534140555770276,11880301064695528895,17649040819824041456,16116779977631799885,16125787167782095780,13220070253641185444,10583366704596405757,814588191220321784,6115636840604426001,16081032598161168375,5617313506103524708,13033236236973957033,5616297375430299126,11244919499363478683,18239416230508871903,18282025947729214285,7843982865675836237,5129034546165046235,2141111957950635835,886630242262657835,5616250138396711788,5065975029592480540,7843998947895630683,14420475389691274463,7843882333364833782,108]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w9,w191,w234,w8,w3,w94],[w9,w191,w0,w8,w3,w94,w369],[w9,w382,w191,w0,w8,w3,w94],[w9,w191,w0,w8,w238,w3,w94],[w245,w9,w191,w0,w8,w3,w94],[w9,w191,w8,w58,w3,w94,w195],[w461,w9,w191,w8,w3,w94,w195],[w9,w191,w8,w3,w94,w250],[w9,w191,w8,w3,w249,w94],[w9,w327,w191,w8,w3,w94,w195],[w9,w191,w8,w458,w3,w94,w195],[w9,w345,w191,w8,w3,w94,w195],[w9,w191,w407,w8,w3,w94,w195],[w9,w242,w191,w8,w3,w94],[w243,w9,w191,w8,w3,w94],[w9,w191,w8,w3,w94,w369],[w9,w382,w191,w8,w3,w94],[w9,w191,w8,w238,w3,w94],[w245,w9,w191,w8,w3,w94],[w564,w0,w567,w3,w13,w94,w195],[w564,w0,w8,w598,w13,w94,w195],[w564,w0,w8,w3,w13,w599,w94],[w564,w234,w0,w8,w3,w13,w94],[w523,w234,w0,w8,w3,w13,w522]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 322 [6218895559167368155,2295564205112908635,16130506125940420029,14186169836395933876,5498322082898891251,5619848866700838111,11262931767576484732,14122496241857905887,13354544544451910508,3160238430053454323,7839726751008501547,11911455580653674459,13093578473706706143,4273342984855469501,14186176656793627756,9605612571412842189,14824083872933500127,13033152183916804022,13680547928651709876,5619848880671880591,17705021306579509228,13172379151534731137,7844139488181169651,18282020072921939231,14977806246334982989,15811253577216052735,15785639803517517087,15128696946536991691,15785675580715769452,4565343417100832731,13170975982187430908,2298328934398426557,7785965053085595069,13239773579319563487,13670339253772307959,1217876068299211261,6723308771841349313,15806328274639855323,15835779676341982431,17360740081496480529,16130624264291540825,13095675526817626324,15339220324512021941,15839713732878914298,13671719967223455502,7837372680224224973,1286863378735447916,3456035523592707035,8922466625334772221,13172101882203418491,15352503144312192445,8128961823958061311,80]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w274,w523,w0,w3,w13,w308,w94],[w274,w523,w234,w0,w3,w13,w94],[w472,w0,w8,w3,w124,w195],[w0,w263,w8,w3,w124,w94,w195],[w274,w0,w8,w3,w308,w124,w94],[w274,w234,w0,w8,w3,w124,w94],[w274,w0,w567,w3,w124,w94,w195],[w274,w0,w8,w537,w124,w94,w195],[w274,w0,w8,w3,w538,w124,w94],[w0,w567,w8,w537,w13,w94,w195],[w0,w567,w8,w3,w13,w538,w94],[w234,w0,w567,w8,w3,w13,w94],[w600,w0,w567,w8,w3,w13,w94],[w564,w0,w8,w537,w13,w94,w195],[w564,w0,w8,w3,w13,w538,w94],[w426,w0,w8,w13,w124,w94,w240],[w425,w426,w0,w8,w13,w124,w94],[w425,w426,w0,w8,w13,w94],[w316,w0,w8,w3,w124,w94,w195],[w234,w0,w567,w8,w3,w124,w94],[w564,w0,w567,w3,w124,w94,w195],[w600,w0,w567,w8,w3,w124,w94],[w0,w567,w8,w537,w124,w94,w195],[w0,w567,w8,w3,w538,w124,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 123 [1041585187151632251,1978337256896753668,17091427894732032987,12715085668199683924,14072671708066319119,16072346192649736432,18250772338735762388,8947575261575496716,8956335835104214525,14114154354444289148,8714720123253487821,323269920057653679,355064502782871363,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w564,w0,w8,w598,w124,w94,w195],[w564,w0,w8,w3,w124,w601,w195],[w564,w0,w8,w3,w124,w599,w94],[w564,w234,w0,w8,w3,w124,w94],[w564,w0,w8,w537,w124,w94,w195],[w564,w0,w8,w3,w538,w124,w94],[w426,w0,w8,w124,w94,w240],[w425,w426,w0,w8,w124,w94],[w425,w426,w0,w8,w94],[w472,w0,w8,w3,w13,w565],[w472,w566,w0,w8,w3,w13],[w346,w472,w0,w8,w3,w13,w195],[w472,w602,w0,w8,w3,w13,w195],[w472,w0,w8,w473,w13,w195],[w472,w603,w0,w8,w13,w195],[w472,w0,w8,w3,w13,w474],[w472,w604,w0,w8,w3,w13],[w472,w0,w8,w3,w13,w240],[w234,w472,w0,w8,w3,w13],[w472,w0,w8,w238,w3,w13],[w245,w472,w0,w8,w3,w13],[w0,w568,w8,w3,w13,w308,w94],[w234,w0,w568,w8,w3,w13,w94],[w605,w0,w568,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 317 [3251027523482230259,8955607813183036242,6087827465264725428,14793760524177000411,3282794583158800156,17096214003537800237,12653694692182216408,11166551636241676489,15052171781522048030,16700556315411105262,14533004915786939461,8954418832373422840,13093871508359754876,6995002630726168585,3706709306670167094,6600970025851106065,4751552482396550299,17853167119885933596,3527132374153573169,6583115994759490956,14395692135474975967,6582874363945969350,1245730937672983676,8970157726392638276,5617594023844473964,11194641792695491581,15784632638580169472,12809417020401835995,15784611586907196921,11174375379495923931,8970145006300107163,2176418479127681883,13815838262477375172,54688989109]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w564,w0,w8,w3,w13,w308,w94],[w344,w0,w8,w3,w290,w522,w195],[w234,w0,w350,w197,w3,w13,w94],[w531,w0,w350,w197,w3,w13,w94],[w237,w0,w350,w197,w3,w13,w94],[w0,w350,w197,w238,w3,w13,w94],[w0,w350,w3,w388,w94,w195],[w331,w234,w0,w532,w8,w3,w13],[w606,w331,w0,w532,w8,w3,w13],[w472,w0,w8,w569,w13,w195],[w472,w571,w0,w8,w13,w195],[w472,w0,w8,w3,w258,w195],[w472,w0,w8,w3,w13,w570],[w472,w0,w572,w8,w3,w13],[w331,w0,w8,w3,w258,w607,w195],[w408,w0,w332,w3,w13,w94,w195],[w408,w0,w8,w3,w13,w608,w94],[w408,w234,w0,w8,w3,w13,w94],[w234,w394,w0,w8,w3,w13,w123],[w191,w0,w8,w569,w258,w94,w195],[w191,w571,w0,w8,w258,w94,w195],[w0,w597,w8,w3,w258,w195],[w331,w127,w0,w8,w3,w258,w195],[w191,w0,w8,w3,w258,w94,w570]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 196 [11194635247770996733,12347556998900577707,16491968865051233784,16492049894262229428,12325918607699608501,41060551734213464,14132014434468770796,3779706748985672817,504481825707582211,3675008657940025716,6576227643400668945,3675049911792107675,12913619180583607057,13095111001572773309,17819951477902260411,4068416365723696,7429780943623]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w191,w0,w572,w8,w3,w258,w94],[w0,w263,w8,w3,w258,w94,w195],[w275,w0,w8,w3,w258,w94,w195],[w274,w0,w8,w3,w308,w258,w94],[w274,w234,w0,w8,w3,w258,w94],[w274,w0,w332,w3,w258,w94,w195],[w274,w0,w192,w3,w258,w195],[w274,w0,w8,w3,w330,w258,w94],[w0,w332,w8,w3,w13,w330,w94],[w234,w0,w332,w8,w3,w13,w94],[w362,w0,w332,w8,w13,w94,w195],[w363,w0,w332,w8,w3,w13,w94],[w408,w0,w192,w3,w13,w258,w195],[w408,w0,w8,w3,w13,w330,w94],[w407,w0,w8,w3,w258,w94,w195],[w242,w191,w0,w8,w3,w258,w94],[w243,w191,w0,w8,w3,w258,w94],[w191,w0,w8,w3,w258,w94,w240],[w191,w234,w0,w8,w3,w258,w94],[w191,w0,w332,w8,w3,w94,w195],[w408,w191,w0,w8,w3,w94,w195],[w191,w0,w192,w8,w3,w258,w195],[w191,w0,w8,w238,w3,w258,w94],[w245,w191,w0,w8,w3,w258,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 131 [16088864495694764817,13005918523168093924,1256027067176308977,1156597234081466931,15057081688382050129,12715086705757247317,14167322565667420943,8094393484766105840,16491981990408493867,11407052384416590968,5601040734837042395,13457001753599653575,16491913438081727986,17635618890646943560,5619856700724203085,29046065134]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w191,w0,w8,w3,w330,w258,w94],[w573,w191,w0,w8,w3,w258,w94],[w0,w8,w261,w3,w258,w94,w195],[w234,w0,w332,w8,w3,w258,w94],[w408,w0,w332,w3,w258,w94,w195],[w362,w0,w332,w8,w258,w94,w195],[w363,w0,w332,w8,w3,w258,w94],[w0,w332,w8,w3,w330,w258,w94],[w408,w0,w8,w3,w258,w608,w94],[w408,w234,w0,w8,w3,w258,w94],[w408,w0,w192,w3,w258,w195],[w408,w0,w8,w3,w330,w258,w94],[w104,w234,w0,w8,w3,w258],[w104,w0,w8,w3,w330,w258],[w410,w0,w8,w3,w13,w308,w94],[w274,w410,w0,w192,w3,w13,w195],[w274,w410,w0,w8,w3,w123,w195],[w410,w478,w0,w8,w3,w13,w94],[w234,w410,w0,w8,w3,w13,w94],[w410,w0,w8,w3,w123,w195],[w408,w0,w8,w3,w13,w308,w94],[w331,w275,w0,w192,w3,w13,w195],[w331,w275,w0,w8,w3,w123,w195],[w331,w0,w8,w3,w13,w498,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 171 [14980344393437506676,16088848629019389430,3824819058196365556,7795150929557570271,17802171309747991676,16098113635032031184,15055787885136516836,1012482378584500992,363964006139265029,2179748229740451076,6126026913630774636,13238251339601216620,16094287213015031739,17748506622162940660,8626564065890352973,2453055180981466335,5617565701028924917,6378556145996738383,17487598634143274287,3262269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w316,w331,w0,w8,w3,w13,w195],[w331,w234,w0,w224,w8,w3,w13],[w339,w331,w0,w224,w8,w3,w13],[w190,w0,w8,w3,w13,w267,w195],[w274,w0,w82,w3,w220,w94,w195],[w190,w263,w82,w3,w13,w94,w195],[w190,w263,w8,w3,w220,w94,w195],[w274,w300,w8,w3,w13,w94,w195],[w190,w263,w8,w3,w13,w308,w94],[w300,w0,w8,w3,w13,w94,w195],[w190,w234,w263,w8,w3,w13,w94],[w190,w300,w8,w3,w13,w94,w195],[w300,w263,w8,w3,w13,w94,w195],[w300,w8,w3,w13,w94,w195],[w190,w263,w8,w3,w13,w233,w94],[w190,w480,w263,w8,w3,w13,w94],[w190,w263,w6,w3,w13,w94,w195],[w190,w263,w192,w3,w13,w94,w195],[w190,w263,w8,w238,w3,w13,w94],[w190,w263,w8,w3,w94,w123,w195],[w190,w549,w8,w3,w13,w94,w195],[w190,w0,w192,w3,w13,w560,w195],[w190,w0,w192,w3,w13,w308,w94],[w190,w274,w197,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 85 [17360019699786290612,18359123944298490925,17644882295064063821,11479104755840536055,13485480001616344287,17645032206704631803,17243717776441298428,18083324183049139423,16073450355557384013,6769761120746863348,423267231540305728,10402743418402921974,18160167021025297887,16136500810470117469,6773401603494768661,1576038802529836833,5863110664691670515,11194953827649883917,6430983441282883563,582617336095805197]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w190,w274,w0,w192,w3,w123,w195],[w190,w0,w8,w3,w308,w94,w123],[w190,w274,w191,w8,w3,w94,w195],[w372,w263,w8,w3,w13,w308,w94],[w412,w0,w263,w8,w3,w13,w195],[w263,w8,w3,w13,w494,w94,w195],[w575,w263,w8,w3,w13,w94,w195],[w274,w0,w263,w192,w3,w123,w195],[w0,w263,w8,w3,w308,w94,w123],[w234,w0,w263,w8,w3,w94,w123],[w480,w0,w263,w8,w3,w94,w123],[w0,w263,w8,w238,w3,w94,w123],[w274,w0,w38,w380,w13,w94,w195],[w274,w0,w38,w3,w264,w94,w195],[w274,w0,w38,w3,w13,w267,w195],[w372,w275,w38,w3,w13,w94,w195],[w372,w0,w38,w3,w13,w308,w94],[w274,w0,w8,w379,w264,w94,w195],[w274,w0,w8,w379,w13,w269,w195],[w372,w275,w8,w379,w13,w94,w195],[w274,w0,w8,w380,w264,w94,w195],[w274,w0,w8,w380,w13,w269,w195],[w274,w0,w8,w380,w13,w267,w195],[w372,w275,w8,w380,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 84 [13244859308878135553,9321878477039859142,18020555060506334687,16118767863472025949,3961056590724725269,5706445491914699631,18017602450426388981,8920359557373212049,16127775059184312267,18380842971474738709,14212788763281372477,16074013362574337503,6773335220228583973,16083020546695225106,2518961207405051219,14561227496356193759,32191453879626224]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w274,w0,w8,w3,w264,w269,w195],[w274,w0,w8,w3,w264,w267,w195],[w372,w275,w8,w3,w264,w94,w195],[w372,w0,w8,w3,w308,w264,w94],[w372,w275,w8,w3,w13,w269,w195],[w372,w0,w8,w3,w13,w308,w269],[w274,w0,w8,w3,w13,w267,w381],[w372,w275,w8,w3,w13,w267,w195],[w372,w0,w8,w3,w13,w308,w267],[w275,w0,w8,w3,w13,w267,w195],[w274,w0,w8,w3,w13,w308,w267],[w274,w234,w0,w8,w3,w13,w267],[w372,w275,w8,w3,w13,w308,w94],[w372,w412,w0,w8,w3,w13,w195],[w372,w234,w275,w8,w3,w13,w94],[w372,w300,w8,w3,w13,w94,w195],[w275,w300,w8,w3,w13,w94,w195],[w372,w275,w8,w3,w13,w381,w94],[w372,w275,w8,w311,w13,w94,w195],[w372,w432,w275,w8,w13,w94,w195],[w372,w275,w8,w3,w13,w414,w195],[w372,w412,w275,w8,w3,w13,w195],[w372,w493,w275,w8,w3,w13,w94],[w372,w275,w8,w238,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 79 [10546856942154486751,12852695823367677407,18025059353672295903,3423401969943822941,6295229496565822658,13917775424718251487,4252585356498952007,13399580258208806002,18299496975202198744,16101034929581662813,6772892532580678437,3882014153127616275,7160148594316762611,17885447181762819295,16078798423869854557,6770376849724666933,3881965843503243123,5907907363233274]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w372,w559,w8,w3,w13,w94,w195],[w372,w274,w197,w3,w13,w94,w195],[w372,w274,w0,w192,w3,w123,w195],[w372,w0,w8,w3,w308,w94,w123],[w372,w274,w191,w8,w3,w94,w195],[w275,w8,w3,w13,w494,w94,w195],[w275,w0,w192,w3,w13,w560,w195],[w274,w0,w8,w311,w13,w414,w195],[w274,w432,w0,w8,w13,w414,w195],[w274,w432,w412,w0,w8,w13,w195],[w274,w412,w493,w0,w8,w3,w13],[w274,w412,w0,w8,w3,w13,w308],[w274,w234,w412,w0,w8,w3,w13],[w275,w0,w192,w3,w13,w308,w94],[w274,w275,w0,w192,w3,w123,w195],[w275,w0,w8,w3,w308,w94,w123],[w274,w231,w0,w8,w3,w94,w195],[w0,w8,w311,w13,w414,w195],[w275,w0,w192,w311,w13,w94,w195],[w275,w0,w8,w311,w94,w123,w195],[w432,w275,w0,w192,w13,w94,w195],[w432,w275,w0,w8,w94,w123,w195],[w412,w275,w0,w192,w3,w13,w195],[w412,w275,w0,w8,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 130 [16128507573450583843,13042935759433170485,16084007811851015869,16081125795335109570,5034760519365562165,4464411520801661680,1953234815431273981,7130112440914010011,2094035000841073615,8916051372270568927,17385547352541607371,5034808045716071725,17428682729483865746,2025753479626038777,10055390761181639135,16113630920267128812,16105891643533866309,16090301901739054661,18142767919225157445,5550763366239597661,74466125]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w495,w412,w275,w0,w3,w13,w195],[w412,w275,w0,w8,w3,w496,w195],[w275,w0,w310,w3,w13,w94,w195],[w493,w275,w0,w192,w3,w13,w94],[w275,w0,w197,w3,w13,w94,w195],[w234,w275,w0,w192,w3,w13,w94],[w275,w0,w192,w3,w290,w94,w195],[w235,w275,w0,w192,w3,w13,w94],[w275,w0,w192,w238,w3,w13,w94],[w275,w0,w192,w3,w123,w195],[w231,w275,w0,w8,w3,w94,w195],[w493,w275,w0,w8,w3,w94,w123],[w191,w275,w0,w8,w3,w94,w195],[w234,w275,w0,w8,w3,w94,w123],[w275,w0,w8,w238,w3,w94,w123],[w274,w609,w0,w8,w3,w13,w94],[w574,w285,w0,w8,w3,w13,w94],[w274,w0,w8,w3,w560,w308,w123],[w274,w0,w192,w3,w13,w494,w195],[w274,w0,w8,w3,w494,w123,w195],[w285,w0,w8,w3,w13,w560,w94],[w274,w0,w8,w3,w13,w610,w94],[w274,w234,w0,w8,w3,w560,w123],[w0,w441,w3,w13,w494,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 148 [5034753104123807199,6769143818571685369,5034888447533375300,17300630420261024730,17704135965886380557,1969467007732405341,6565109566357757787,6770686042987058655,10590854298885148453,16083291456786960607,14930943428854609733,18178181436714366387,17568336941243418429,17568351909148873821,3450986511403526925,17667406874718196469,6770369624277907026,6771642235043412789,8886152189430640820,16103698392612846637,6770515470890874197,18143724570150297445,13381420508406597595,1605164571881135607,1642474367538492369,345644709306]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w274,w0,w197,w3,w290,w94,w195],[w274,w235,w0,w197,w3,w13,w94],[w274,w0,w192,w197,w3,w123,w195],[w0,w313,w197,w3,w13,w94,w195],[w274,w0,w197,w3,w13,w308,w94],[w274,w234,w0,w197,w3,w13,w94],[w274,w0,w197,w3,w343,w94,w195],[w274,w237,w0,w197,w3,w13,w94],[w274,w0,w197,w238,w3,w13,w94],[w274,w0,w197,w3,w123,w195],[w274,w0,w192,w3,w498,w94,w195],[w274,w344,w0,w192,w3,w123,w195],[w274,w217,w0,w192,w3,w94,w195],[w274,w191,w0,w192,w3,w195],[w191,w415,w0,w8,w3,w94,w195],[w274,w191,w0,w8,w3,w308,w94],[w274,w327,w191,w0,w3,w94,w195],[w274,w242,w191,w0,w8,w3,w94],[w274,w191,w234,w0,w8,w3,w94],[w274,w191,w0,w8,w238,w3,w94],[w344,w0,w8,w197,w3,w123,w195],[w505,w8,w197,w3,w13,w94,w195],[w217,w8,w197,w3,w13,w94,w195],[w333,w0,w8,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 200 [1104798448503544783,6771412587127820145,16068971911739719573,2157669927355374165,6771694063843128689,6772663834212430005,17784246397722031969,17417017282426565981,16097604432901930557,2244584785464724565,16076539376992411127,6223402386109365219,8529253523970745823,17554892113112850189,2287200093750026057,16116398711304565750,17701675257028415317,13443172032545945000,7340794538264229815,14924359951978440952,8975920197572550497,15806246967149822223,17382664336812957168,16115671628529894749,16117249563815967716,15448567042136732274,2160340096026828277,16115390152161222513,7812722628861745509,17378086899859482079,16114264271740689213,10311947780370593459,4464984568941640661,17622347151544016779,8493606367114775357,6295462405074279923,10439197148056610271,5618334953335623036,126778650770291]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w505,w8,w197,w3,w290,w94,w195],[w217,w8,w197,w3,w290,w94,w195],[w0,w350,w197,w3,w290,w94,w195],[w235,w0,w350,w197,w3,w13,w94],[w333,w235,w0,w8,w3,w13,w94],[w333,w0,w192,w8,w3,w123,w195],[w191,w192,w8,w197,w3,w13,w195],[w235,w0,w8,w197,w3,w13,w123],[w8,w197,w3,w13,w343,w94,w240],[w237,w0,w8,w3,w13,w343,w94],[w333,w237,w0,w8,w3,w13,w94],[w333,w0,w8,w197,w3,w123,w195],[w333,w0,w8,w3,w13,w611,w94],[w333,w234,w0,w8,w3,w13,w94],[w333,w0,w8,w238,w3,w13,w94],[w234,w0,w8,w197,w3,w13,w123],[w237,w0,w8,w197,w3,w13,w123],[w0,w8,w197,w238,w3,w13,w123],[w0,w8,w3,w498,w290,w94,w195],[w235,w0,w8,w3,w13,w498,w94],[w0,w192,w8,w3,w498,w123,w195],[w344,w217,w8,w3,w13,w94,w195],[w344,w505,w8,w3,w290,w94,w195],[w344,w217,w8,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 103 [10336349889796404703,8865817140611347723,15195034485601144827,6771819407624068593,17704095295889864583,16079642869133972829,11204868836589592496,15195071767388345615,16139629735882218996,15813791531782879861,16094467923896360816,11198567666633634149,4356634149444150751,8493655160356705503,13814593601602543101,3138897898047927511,129562391]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w344,w191,w192,w8,w3,w13,w195],[w0,w8,w442,w13,w498,w94,w195],[w0,w8,w578,w13,w498,w94,w195],[w344,w5,w8,w578,w13,w94,w195],[w0,w8,w580,w3,w13,w498,w94],[w234,w0,w8,w3,w13,w498,w94],[w0,w8,w238,w3,w13,w498,w94],[w0,w8,w3,w13,w612,w498,w94],[w235,w217,w0,w8,w3,w13,w94],[w316,w0,w192,w3,w290,w94,w195],[w235,w505,w0,w8,w3,w290,w94],[w235,w0,w8,w3,w290,w343,w94],[w315,w217,w192,w8,w3,w94,w195],[w315,w235,w0,w8,w3,w290,w94],[w407,w0,w192,w3,w290,w94,w195],[w235,w217,w0,w8,w3,w290,w94],[w505,w8,w3,w13,w343,w94,w195],[w0,w8,w437,w13,w343,w94,w195],[w289,w0,w8,w13,w343,w94,w195],[w0,w8,w3,w13,w438,w343,w94],[w315,w217,w8,w3,w13,w94,w195],[w217,w0,w8,w437,w13,w94,w195],[w289,w217,w0,w8,w13,w94,w195],[w217,w0,w8,w3,w13,w438,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 94 [9646594257088892406,10052100391887101904,7273742068147075067,18139360178200764411,1294351544033271591,4865540182826517983,5214589496547610039,9646479178848372191,16100874844632905493,14199599264616543621,16109621251422419136,9646582846952423135,14199631517526400502,1895451255464676848,17484345651830301151,30813]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w464,w217,w0,w8,w3,w13,w94],[w217,w234,w0,w8,w3,w13,w94],[w217,w0,w8,w238,w3,w13,w94],[w274,w0,w8,w437,w290,w94,w195],[w315,w505,w8,w3,w290,w94,w195],[w316,w505,w0,w3,w290,w94,w195],[w316,w0,w3,w290,w94,w195],[w217,w505,w0,w8,w3,w94,w195],[w501,w505,w0,w8,w3,w290,w94],[w505,w0,w8,w3,w343,w94,w195],[w505,w8,w3,w290,w343,w94,w195],[w234,w505,w0,w8,w3,w290,w94],[w505,w0,w8,w437,w290,w94,w195],[w289,w505,w0,w8,w290,w94,w195],[w505,w0,w8,w238,w3,w290,w94],[w505,w0,w8,w3,w438,w290,w94],[w315,w0,w8,w3,w343,w94,w195],[w217,w8,w3,w290,w343,w94,w195],[w234,w0,w8,w3,w290,w343,w94],[w0,w508,w3,w290,w343,w94,w195],[w0,w8,w437,w290,w343,w94,w195],[w289,w0,w8,w290,w343,w94,w195],[w0,w8,w581,w290,w343,w94,w195],[w448,w0,w8,w290,w343,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 112 [13160889493018238907,6773343010709797823,5618669204006739080,17388081166368390026,13285049928692920760,18268253165994149343,10799623514043571985,2245429179411160560,9646670250578785201,12935298484362746,9578585064978537973,16092933629810873823,8745413526574461333,6770162127867516383,5374447715758961049,6769194871845838263,10799508425578175417,17941529465492335948,13969902358861506909,16103899843382924344,3989]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_62 : List (List Nat) := [[w0,w8,w238,w3,w290,w343,w94],[w0,w8,w3,w438,w290,w343,w94],[w0,w8,w3,w290,w582,w343,w94],[w315,w0,w8,w317,w290,w94,w195],[w315,w0,w8,w511,w290,w94,w195],[w315,w0,w8,w3,w290,w148,w195],[w315,w0,w8,w3,w290,w512,w94],[w315,w217,w0,w8,w3,w94,w195],[w315,w217,w8,w3,w290,w94,w195],[w315,w217,w8,w3,w94,w195],[w315,w234,w0,w8,w3,w290,w94],[w315,w0,w8,w437,w290,w94,w195],[w315,w289,w0,w8,w290,w94,w195],[w315,w0,w8,w238,w3,w290,w94],[w315,w0,w8,w3,w438,w290,w94],[w464,w217,w0,w8,w3,w290,w94],[w217,w234,w0,w8,w3,w290,w94],[w217,w0,w8,w437,w290,w94,w195],[w289,w217,w0,w8,w290,w94,w195],[w217,w0,w8,w238,w3,w290,w94],[w217,w0,w8,w3,w438,w290,w94],[w76,w0,w8,w437,w290,w94,w195],[w5,w0,w8,w437,w290,w94,w195],[w0,w224,w8,w437,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 139 [16087321722712270303,12938796709659301,11952350535135322075,17535431417857957683,6770781468316930093,11952513193521372986,6771344418251687879,10799537752054816569,15735010462455717364,17345015806299121119,16103286731542846045,6771344417675407797,17438746799978700603,13105293899908194349,8940201208943615478,16130026871510236596,10799555344161652657,18205202598372122108,17571712350684150621,8983377191620287325,6771120661899997684,16101559842614140859,13429169853233495221,16090717016442142420,17705303780783046325,15735009431658957917,17115065350663144685,132]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_63 : List (List Nat) := [[w191,w407,w0,w192,w3,w13,w195],[w242,w191,w0,w192,w8,w3,w13],[w191,w234,w0,w192,w8,w3,w13],[w235,w191,w0,w192,w8,w3,w13],[w191,w0,w192,w8,w238,w3,w13],[w234,w0,w8,w3,w613,w94],[w0,w8,w614,w613,w94,w195],[w0,w8,w3,w615,w613,w94],[w316,w563,w0,w8,w3,w13,w94],[w316,w0,w8,w502,w13,w94,w195],[w316,w0,w503,w8,w13,w94,w195],[w316,w0,w504,w8,w3,w13,w94],[w316,w234,w0,w8,w3,w13,w94],[w316,w0,w8,w238,w3,w13,w94],[w191,w0,w8,w3,w388,w94,w195],[w327,w242,w0,w8,w3,w13,w94],[w242,w407,w0,w8,w3,w13,w94],[w616,w407,w0,w8,w3,w13,w94],[w234,w407,w0,w8,w3,w13,w94],[w407,w0,w8,w238,w3,w13,w94],[w518,w8,w261,w3,w13,w94,w195],[w339,w0,w8,w261,w3,w13,w94],[w234,w0,w8,w261,w3,w13,w94],[w365,w0,w8,w261,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 140 [16094666935501382879,8885035622491076276,814583990735103455,12343802335333279199,18243505037428811231,6874146401810630111,14218393012649263118,10096657810503086536,13983101544074625256,14822842651431241868,11212574758011014648,6769130919920794459,5832383379380632908,16119993529039436684,4583814894888464591,8364224375971143167,12805374559853196721,14933931400955408827,6771661077027249657,16139699306805714860,16348061952988526562,3313435601211880886,39838]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_64 : List (List Nat) := [[w0,w8,w261,w238,w3,w13,w94],[w0,w224,w8,w3,w498,w94,w195],[w541,w327,w8,w3,w13,w94,w195],[w339,w327,w0,w8,w3,w13,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 967) (nx := stop_x_5) (decHints stop_P 17 [17302649226688914143,6845710917758082141,6129396196090600953]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ stop_d_6_15)))) ++ ((((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19)) ++ ((stop_d_6_20 ++ stop_d_6_21) ++ (stop_d_6_22 ++ stop_d_6_23))) ++ (((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ stop_d_6_27)) ++ ((stop_d_6_28 ++ stop_d_6_29) ++ (stop_d_6_30 ++ stop_d_6_31))))) ++ (((((stop_d_6_32 ++ stop_d_6_33) ++ (stop_d_6_34 ++ stop_d_6_35)) ++ ((stop_d_6_36 ++ stop_d_6_37) ++ (stop_d_6_38 ++ stop_d_6_39))) ++ (((stop_d_6_40 ++ stop_d_6_41) ++ (stop_d_6_42 ++ stop_d_6_43)) ++ ((stop_d_6_44 ++ stop_d_6_45) ++ (stop_d_6_46 ++ stop_d_6_47)))) ++ ((((stop_d_6_48 ++ stop_d_6_49) ++ (stop_d_6_50 ++ stop_d_6_51)) ++ ((stop_d_6_52 ++ stop_d_6_53) ++ (stop_d_6_54 ++ stop_d_6_55))) ++ (((stop_d_6_56 ++ stop_d_6_57) ++ (stop_d_6_58 ++ stop_d_6_59)) ++ ((stop_d_6_60 ++ stop_d_6_61) ++ (stop_d_6_62 ++ (stop_d_6_63 ++ stop_d_6_64)))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 stop_l_6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19)) (LevelN_append (LevelN_append stop_l_6_20 stop_l_6_21) (LevelN_append stop_l_6_22 stop_l_6_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 stop_l_6_27)) (LevelN_append (LevelN_append stop_l_6_28 stop_l_6_29) (LevelN_append stop_l_6_30 stop_l_6_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_32 stop_l_6_33) (LevelN_append stop_l_6_34 stop_l_6_35)) (LevelN_append (LevelN_append stop_l_6_36 stop_l_6_37) (LevelN_append stop_l_6_38 stop_l_6_39))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_40 stop_l_6_41) (LevelN_append stop_l_6_42 stop_l_6_43)) (LevelN_append (LevelN_append stop_l_6_44 stop_l_6_45) (LevelN_append stop_l_6_46 stop_l_6_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_48 stop_l_6_49) (LevelN_append stop_l_6_50 stop_l_6_51)) (LevelN_append (LevelN_append stop_l_6_52 stop_l_6_53) (LevelN_append stop_l_6_54 stop_l_6_55))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_56 stop_l_6_57) (LevelN_append stop_l_6_58 stop_l_6_59)) (LevelN_append (LevelN_append stop_l_6_60 stop_l_6_61) (LevelN_append stop_l_6_62 (LevelN_append stop_l_6_63 stop_l_6_64)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1540 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w5,w76,w0,w366,w13,w94,w195],[w5,w76,w0,w1,w13,w94,w195],[w5,w76,w0,w3,w13,w264,w94,w195],[w372,w5,w76,w0,w3,w13,w94,w195],[w323,w5,w76,w0,w3,w13,w94,w195],[w323,w76,w0,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w94,w521,w195],[w543,w5,w76,w0,w3,w13,w94,w195],[w5,w76,w0,w187,w3,w13,w94,w195],[w76,w0,w187,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w220,w94,w195],[w5,w0,w3,w13,w220,w94,w195],[w190,w5,w0,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w94,w349,w195],[w5,w525,w76,w0,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w21,w94,w195],[w5,w76,w3,w13,w21,w94,w195],[w9,w5,w76,w3,w13,w94,w195],[w5,w76,w125,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w94,w522,w195],[w5,w331,w76,w0,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 489 [2241820707029527596,17013504583330352834,2060100797856858655,13184973034205486216,881646611937239020,12349994081468550716,14108687875805318315,1097906945986709699,8037954422886155215,10315478354022877388,18167766691562524158,17730560244166122592,13965134039401470470,18070363452437691128,13650283049845123939,10161716196624552374,1009283181927304454,9847980907794943795,17693148583683224127,13902618648284028980,13898175637681210207,12322535708208249025,4403231081833192112,17757665788080161135,9845055748326248503,5827685337038725855,24770767319247630,22617776384713439,12013718137906843151,17613486522860641420,13722227248578797543,16135177665651456190,17478237249059289378,17358758349737017901,10714040543678816813,1987979884908579691,7419468782123731214,17938331829390806667,251927717179288683,11826148168790266,6039809487937477642,16135164629396144304,11598653276216150640,2592567812227987823,12037550851388220127,13401147748218371615,8133384438722538540,16068859326570798778,5403951979857820272,7751472084352475897,17924829455754311936,2026231433738096548,1065304441390137116,1031333972991328496,18275326004371761900,24771660672426797,8138180555630970348,10096099497575961008,1005868781462271167,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w5,w331,w76,w3,w13,w94,w195],[w5,w76,w0,w3,w13,w94,w123,w195],[w5,w76,w0,w3,w94,w123,w195],[w324,w5,w76,w0,w3,w94,w195],[w126,w5,w76,w0,w3,w13,w94,w195],[w190,w0,w8,w3,w220,w94,w195],[w617,w0,w8,w3,w13,w220,w94,w195],[w525,w0,w8,w3,w13,w220,w94,w195],[w9,w76,w8,w3,w220,w94,w195],[w76,w125,w8,w3,w13,w220,w94,w195],[w331,w76,w8,w3,w13,w220,w94,w195],[w76,w0,w192,w3,w13,w220,w94,w195],[w76,w0,w8,w334,w13,w220,w94,w195],[w335,w76,w0,w8,w13,w220,w94,w195],[w76,w0,w8,w3,w220,w94,w123,w195],[w9,w0,w8,w3,w220,w94,w195],[w125,w0,w8,w3,w13,w220,w94,w195],[w331,w0,w8,w3,w13,w220,w94,w195],[w0,w192,w3,w13,w220,w94,w195],[w0,w8,w334,w13,w220,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 495 [242926577930341024,3173014670494721294,718380074160185567,580389925839549152,5788443895834564736,13818730991397636864,6337831081161521394,1962740865806694905,17294525874038639360,9286235068218826581,17721934567121125386,16093038631857989645,6193962037911312768,6875707556924915935,30235839433191909,17680866672492208139,1005812899881873430,5782443254654435560,6185709412780245215,18266846276374921439,809833563909611349,1121852617172518144,10016836318586387390,17017742956558085134,14917098410810837899,5725259184414332598,7720346230431546050,4818821906141226507,13331489329517437763,212868608182890678,3110595483415613067,18069208807317933036,10661687765129516077,13695165125185396652,13090781079489213106,3759928116939269362,12989190102808961003,4399103895724736430,16211772048360529691,17493047545770016335,15326244048289414323,17434218174250567165,12983311312144744413,16124063081949081037,3356668321986282640,13538085121686106159,13164216019468937515,1047934597084385968,10055390151030115564,7774389366685674732,11183574653787380242,8934596191178608475,16500643037238463339,11196568820446834731,5971532510169063259,12280175656603823603,5971629064238325547,17922284426595734198,13804990755419381644,13150276901584359096,5971664212949119202,16114990792501539261,18141567765726153250,4356381890815348704,14848266783401393261,1125026886286899400,12465491938697339134,18324941020701195855,1084255770541100880,240115957]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w335,w0,w8,w13,w220,w94,w195],[w0,w8,w3,w220,w94,w123,w195],[w0,w8,w3,w13,w527,w220,w94,w195],[w526,w0,w8,w3,w13,w220,w94,w195],[w76,w0,w82,w3,w13,w94,w195],[w190,w525,w0,w8,w3,w13,w94,w195],[w190,w331,w76,w8,w3,w13,w94,w195],[w190,w76,w0,w192,w3,w13,w94,w195],[w190,w76,w0,w8,w3,w94,w123,w195],[w190,w275,w8,w3,w13,w94,w195],[w190,w0,w82,w3,w13,w94,w195],[w190,w0,w8,w3,w13,w528,w94,w195],[w190,w0,w8,w3,w21,w94,w195],[w190,w331,w0,w8,w3,w13,w94,w195],[w190,w0,w192,w3,w13,w94,w195],[w190,w0,w8,w3,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 477 [6849096515116727903,12880789450637829630,18291668154827715268,15985899471334296464,11465069838319214845,6859860956807074035,15987233172848893908,12685235798225059295,15911161595704585104,3127735359001186490,18217819953513090347,13034875255990734772,16080994496551369668,7362086138145461346,13142312019441118450,13167601410299641020,17532020248296940214,16500643012856998764,2607019103553536555,4805961601243930870,7753259748814465431,11946529863475564959,8515727355750718633,12806179092085446841,10082551828676988609,2043635824760843403,14978126598739632012,12346907974655421950,3137837058211825711,12739571508450831865,17488237731740038097,7124478004073307612,5822160313760066558,17491645790520901855,17586335740430591789,10822039651062073133,10043859992716415807,17020216312252394510,10505691426726906763,2044240436970256057,17009686255332863884,14463519963959204892,12046554807684010606,17044995351236283420,7723269954737393897,13900553967549606187,13312291621281319118,6661942832651361992,10574109662234250268,11742417909688694175,13741484338769356331,16072814484060501602,3310852570765717634,12877637912698740536,7506926096342669810,9430409576493898795,9430303611063643639,5713083007356691129,12879251823023446261,5329555726485360226,12118607050290744098,8277382988376820683,18212323488154432191,9430303702868221777,5696561989817417977,5908303656170242299,1021108731987585899]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w523,w76,w0,w3,w13,w94,w195],[w76,w0,w8,w3,w13,w524,w94,w195],[w76,w0,w8,w3,w524,w94,w195],[w617,w0,w8,w3,w13,w349,w195],[w617,w76,w8,w3,w13,w21,w94,w195],[w0,w8,w3,w13,w524,w94,w195],[w0,w8,w3,w524,w94,w195],[w617,w0,w8,w3,w13,w21,w94,w195],[w617,w0,w8,w3,w13,w522,w195],[w225,w76,w0,w8,w3,w13,w94,w349],[w76,w125,w8,w3,w13,w349,w195],[w234,w76,w0,w8,w3,w13,w94,w349],[w76,w0,w192,w3,w13,w349,w195],[w76,w0,w350,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 463 [12804824518965771170,2347096972700356097,651324497458695797,10377960402575222030,2499698870559938255,4326165908527378503,3693110031430315052,16669264789475086228,10417634665717319056,6379560330062783744,12703544080958090240,25615953212214786,921283336105175944,3310687054875591950,1092454922161676280,10572723464201536762,11575060588424902923,908614697092318976,3347428233270903708,13509602337309634738,15850733563069791163,2172388973226107577,16365555355876356832,16293588535034819107,13598536408498145011,16297158297606636354,10570847887858269376,4841493710225073954,17697901689638859895,7578983759095118192,6579769138158855707,3313735494865389838,14231463748916236409,8482878561640695134,10583328479822714639,17294582024654291385,3312632352715201392,17357028601340070057,3150599959961621872,10583331080356285455,13898878963169177084,12876156957905259724,17358481616422723602,9799848790522030381,11037748016017582891,16134477656123445162,14703737175970742162,204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w76,w0,w8,w238,w3,w13,w94,w349],[w76,w0,w532,w3,w13,w94,w195],[w618,w525,w0,w8,w3,w13,w195],[w618,w331,w76,w8,w3,w13,w195],[w76,w0,w8,w3,w13,w248,w94,w195],[w76,w0,w8,w3,w248,w94,w195],[w525,w225,w76,w0,w8,w3,w13,w94],[w525,w76,w8,w3,w13,w21,w94,w195],[w9,w525,w76,w8,w3,w13,w94,w195],[w234,w525,w76,w0,w8,w3,w13,w94],[w525,w76,w0,w192,w3,w13,w195],[w525,w76,w0,w8,w3,w13,w123,w195],[w0,w8,w3,w13,w248,w94,w195],[w0,w8,w3,w248,w94,w195],[w525,w0,w8,w3,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 461 [17885404375630783199,16129974071156283949,14107741185664728978,7607345625234317314,13297610219936135574,12201819993654530194,14754286947999529146,1814370789663227596,1041900191831296256,5767238841328862825,10378425352931165568,12862526317558115824,13294790891728397714,17489144590748390802,8991824451672679469,18215171729098202884,12958311237866379821,17488238435254267905,1041829049424600905,17909301819462951647,16072872126744336941,15721486722475621282,426203623647629792,1993777118069239813,13234663833403129631,10446875861926107480,18018621094670236175,2164631148748024708,13016211665918403825,3310342399426742454,12344847858518530843,12320620287283371803,11592420509851800983,16202313146736512522,12747260414810518325,5814956334494810122,7326045977228389134,322463460957566192,3123460415092273887,7595649848430539487,16359059575894368327,8376171087910256833,13816960234292391540,3593910379886656379,16099011813419704094,2172388973226108850,16365555354759782432,16293588535034819107,12889227691753071216,3759322046536229043,478402]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w9,w525,w0,w8,w3,w13,w94,w195],[w135,w525,w0,w8,w3,w13,w195],[w525,w0,w8,w3,w13,w123,w195],[w9,w76,w8,w3,w21,w94,w195],[w76,w125,w8,w3,w13,w21,w94,w195],[w331,w76,w8,w3,w13,w21,w94,w195],[w76,w0,w192,w3,w13,w21,w94,w195],[w76,w0,w8,w39,w13,w21,w94,w195],[w12,w76,w0,w8,w13,w21,w94,w195],[w76,w0,w8,w3,w21,w94,w123,w195],[w535,w76,w8,w3,w13,w21,w94,w195],[w76,w192,w3,w13,w21,w94,w195],[w76,w8,w39,w13,w21,w94,w195],[w12,w76,w8,w13,w21,w94,w195],[w76,w8,w3,w21,w94,w123,w195],[w76,w8,w3,w13,w278,w21,w94,w195],[w434,w76,w8,w3,w13,w21,w94,w195],[w9,w331,w76,w8,w3,w13,w94,w195],[w9,w76,w0,w192,w3,w13,w94,w195],[w9,w76,w0,w8,w3,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 492 [16121843853422631194,12889181997790966962,12985059701287482008,10570849797839906706,2450633796501307463,8897754700721103371,8349752433935512242,16665361659422051888,2203027741569233073,3312838500407441693,16269480981808820123,1017471261632279216,1111169947125604268,2592172736852559098,485178058420588460,12379038516099288939,7845823120260451336,17490207299321311967,16107897989794351917,16108332547557871282,10140411185254693088,12953420425437968911,13825256861228462532,15992832444337484227,14815892580373043533,18425035226707587295,5716335522520516877,18221810116411236600,18365925097549532205,13032888610882399169,18437983079062434066,5489311539127856173,18437982664895737004,16106775381111757869,3326923371443044320,16203670517649158379,13398981511781200319,16072271699205419231,14433932296538093792,10133374311620015043,11597553059394768780,17356745617984506383,4360886019093923060,10446186888388921871,17946722443773147407,1004798456177097787,10445078839409450926,18293013393905081644,14041973070923173792,3390638859015393529,18383678235826385119,6907943476043701664,12877152465071229428,14780298307939728594,17908778184723462991,14803065836221799469,48182730555048671,7740374724981612297,3312586521418210859,598874274335255467,13487711403807921579,12721182145062959631,12346907974642522802,13438613866538137647,14042166660855417014,15109801113599059405,18036912306986073875,18004479674078173997,12685304178493357837,17386161707596349184,1138138696096254765,3310917320736196596,59355005424312109]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w9,w76,w82,w3,w13,w94,w195],[w9,w76,w8,w3,w13,w128,w94,w195],[w9,w76,w192,w3,w13,w94,w195],[w9,w76,w8,w3,w94,w123,w195],[w76,w0,w8,w3,w13,w124,w94,w195],[w76,w0,w8,w3,w124,w94,w195],[w76,w8,w3,w13,w124,w94,w195],[w76,w8,w3,w124,w94,w195],[w76,w0,w192,w3,w13,w522,w195],[w135,w331,w76,w8,w3,w13,w195],[w76,w0,w8,w3,w13,w258,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 431 [3312797306262503657,15195017721245382973,2025753479621717492,2218225945997136607,10966012984781778416,13963361026453614065,12594519573772609528,13631827430722055674,16081277079428846303,14990181740667910578,17357202813313200569,3310447759831785380,3160733090765053195,18442486264517975132,13750297988823908109,12685233543041372386,12720537191590150384,17296777141539384818,3106718418399614289,15194911131910926561,1161353792662139583,4680383424097334287,12876934504369098539,17489367091966385650,11403922470071914420,11357801673345950097,16091538460633641695,7667301575016930,1310035055145595913,17334883030114194721,3142020363339719469,2162821694969762272,11457261630850108421,10518933980914252045,12258240608204755243,14034873261687329248,16513383391200554114,122077794332962818,16347945598100627214,3310960593231601559,12550960416779395230,17662556873886138856,3112944321387937325,134842299744051243,16153052355069081818,16009727136320811248,16108121809614540587,16338152418118072833,17334601402392825024,10570652972965440045,10570846170644517349,17852011552753123477,3310223898849620375,14495864525101673347,3313059629480730460,7312059390]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w76,w0,w8,w3,w258,w94,w195],[w331,w76,w0,w192,w3,w13,w195],[w331,w76,w0,w8,w3,w13,w123,w195],[w76,w8,w3,w13,w258,w94,w195],[w76,w8,w3,w258,w94,w195],[w331,w76,w192,w3,w13,w195],[w331,w76,w8,w3,w13,w123,w195],[w76,w0,w192,w350,w3,w13,w94,w195],[w76,w0,w192,w197,w3,w13,w94,w195],[w76,w0,w197,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 380 [1093795555458727680,3310400078930385279,16720159300560897311,2162557813500588721,16091130524968284901,368739859685049842,15051118293339275352,18315560107310385368,5971548145136890591,9358668434981083632,3155948002235853598,6341157201215402725,16075233072014816683,3311692780680945522,14479881153998592476,3310338325473320792,17500795817691130838,17296649048205237769,3182952573122428717,17294637493290000472,11461103606596095789,7124658523961681920,17502396630667570685,17645103606105440045,2162264384286494781,16510264356919960965,723391296777293313,7629115627171667838,16586183204086382688,16725812311162545451,12744907556412872785,11026358902018821632,16154480019143466485,1045539762192941137,434036500574941189,16071662634907048795,12165915701595518211,8087884872033254683,279082705607788752,4403298715006103801,17389206522139706335,865780806605281325,16130537002842491568,8141012848672300994,279130612801302773,18375776212119255726,1287766976286884157,135338971613961717]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w76,w192,w197,w3,w13,w94,w195],[w76,w197,w3,w13,w94,w195],[w344,w76,w0,w192,w3,w13,w94,w195],[w344,w76,w192,w3,w13,w94,w195],[w76,w0,w192,w3,w13,w290,w94,w195],[w76,w0,w192,w3,w290,w94,w195],[w540,w76,w0,w192,w3,w94,w195],[w76,w0,w192,w3,w13,w123,w195],[w76,w0,w192,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 491 [17461264115640096976,16071852727760398381,16082703845452941059,5899804838330369043,17492761691313669903,6530375208419671085,16071117120257858331,9478585042418534675,17533322126825675443,12685950760060641082,11618718279039127386,4466185304195958955,17702418740380962241,12380744997550758768,6779007789797771960,2161468194878419189,12692233387727850833,15348501771971809498,15263185729766349408,13046051668108762996,10162095343350726138,15194901317365711560,12804214957556293548,16088315766360784378,770369869902115970,4463122472417363246,17749494341328109634,14041996305377617965,14784741170032225778,12324961893615610624,1514299091276639429,5769596204607549454,4701178019630985447,17321475239898482688,12718353425669086765,17692579153468263938,3326753139243925680,1346582520594694832,12325917877628776462,612495132226814943,22765023421063211,12912751479974125656,16081135969640323826,3418863195723577730,17371474276941620659,5706691843591209277,15194911956859533443,16126488854741775024,17677525267511035939,14751525945172087069,12380709815829459759,3674112523915528888,14747972342830017280,4083364962209226956,12379389076829940536,2160238761803985653,4465622356970041553,14605710887745740562,16116991441914999788,5822230714598821137,13316207112866825007,3671943402538912906,11805881322168]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w126,w76,w0,w192,w3,w13,w195],[w518,w0,w8,w3,w13,w94,w195],[w229,w76,w0,w8,w3,w13,w94,w195],[w229,w0,w8,w3,w13,w94,w195],[w76,w127,w8,w3,w13,w94,w195],[w191,w76,w0,w8,w3,w13,w94,w195],[w191,w76,w8,w3,w13,w94,w195],[w76,w0,w224,w3,w13,w94,w195],[w5,w0,w8,w366,w13,w264,w94,w195],[w0,w8,w366,w13,w264,w94,w195],[w372,w5,w0,w8,w366,w13,w94,w195],[w372,w0,w8,w366,w13,w94,w195],[w5,w0,w8,w366,w13,w94,w521,w195],[w0,w8,w366,w13,w94,w521,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 506 [14702740818159010481,12876688597925880012,17303179390333967186,12746641786307347005,13900741460439141898,10440065975172317389,16985883623352406539,1048000138200218512,10055390957376642284,12804807613968328428,17715511526462795250,12522934581904538925,3310340106837085386,17441046216987173498,13527508967705260605,3310904195316132859,14255531901008698638,14757273236550051292,7668166018791648043,10835917701188803738,652469081346206238,16770504276536168601,13312302728349863616,1275592567886577352,3168834128237527775,2585033466879070943,12276160727882003672,12118829825993772,15923023720754459615,7407280868976175915,18214199368862654301,3737739603957551677,15910305656520623570,17910427652401925317,7837022812424094765,4463319788477427190,3737797741295951667,18099395768916065782,4463224658400906795,796999961199980336,16110288400312119210,14711900766335072819,16090151172576776140,14036651173123847969,17519529337552059903,3191922813849182193,17730496872522394699,14177264702244807197,14974100286821233841,16073061868093875711,11669687539022560051,17568506782179867167,8223009772580663837,4890841154263065055,17434031747554587120,17964582935276543853,16123482542297781021,4466391926782882627,4465916358448905395,5763819603733651284,18437694333812601792,14970052044160699908,1364677612876873215,2157296648519124168,17434031888018475028,1047684503018074600,17312363824854281347,16723024298224120605,13972422370559277104,13411590081593590729,9952815406161568244,13987965634115832351,4261257715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w543,w5,w0,w8,w366,w13,w94,w195],[w543,w0,w8,w366,w13,w94,w195],[w5,w0,w8,w366,w13,w21,w94,w195],[w5,w8,w366,w13,w21,w94,w195],[w9,w5,w0,w8,w366,w13,w94,w195],[w9,w5,w8,w366,w13,w94,w195],[w5,w0,w8,w366,w13,w94,w522,w195],[w135,w5,w0,w8,w366,w13,w94,w195],[w274,w5,w0,w366,w13,w94,w195],[w5,w0,w8,w366,w13,w94,w123,w195],[w5,w0,w8,w366,w94,w123,w195],[w324,w5,w0,w8,w366,w94,w195],[w5,w0,w1,w8,w13,w264,w94,w195],[w0,w1,w8,w13,w264,w94,w195],[w372,w5,w0,w1,w8,w13,w94,w195],[w372,w0,w1,w8,w13,w94,w195],[w323,w5,w0,w1,w8,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 487 [17446826475335704451,16079009523325782257,13009245151700091713,18435663147107816180,18301962529009515681,2602509393414255080,9458086927728062943,1047684010492419854,13705544091848339759,8011064761397724340,16088016686839774713,17379917817142180675,17973622017482309389,18213469439415639952,17379192273281748555,4890702615750397714,14119030083112059596,11834880308355777218,4908352401566417887,1364677694335242044,14924685016645710303,14574738131215588859,3611312139491483135,16077336528270078431,4340469613928106563,5475298464802095583,17430938124740013899,18224675704625124381,8222993407396798460,16084654669425836335,2270597355986731585,5256248455084962290,14177266448816161247,13858666718453417137,14358002407545365185,3737789490802586306,4465109982164336589,2304844781271907508,2446052719037070834,4890895167772148015,18023165181879596215,16081670501743976353,16088333383041416515,14291011789127648595,12031509478234976194,15125936626058457336,1121992238483774962,5659458121573342719,1148691828860647967,11671343368995347967,13340189458001019368,14482728132425334724,4307697410336395215,2158019411252840991,2157294195619938212,4746598893044444596,17503437992453145594,4466198515282012163,14435127473845812341,6987550091328301810,12673962847285529407,14682521808450960882,3173945239338442995,1020898811464396556,3094749953872755487,2189016378296470588,18254179409306509135,5711906575132610481,868175415390195967,18199604436989441295,13863170322376578015,2266786115295687667,2240046023105509083,18257353461923766217,16484128871710422333,16196867371431247344,4570429391327181552,15416356830681355766,17682222671966165791,2158573525977136305,7196583145922355077,7196659000513704439,8711496]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w5,w0,w1,w8,w13,w94,w521,w195],[w543,w5,w0,w1,w8,w13,w94,w195],[w5,w0,w1,w187,w8,w13,w94,w195],[w5,w0,w1,w8,w13,w21,w94,w195],[w5,w1,w8,w13,w21,w94,w195],[w9,w5,w0,w1,w8,w13,w94,w195],[w9,w5,w1,w8,w13,w94,w195],[w5,w125,w0,w1,w8,w13,w94,w195],[w5,w125,w1,w8,w13,w94,w195],[w5,w0,w1,w8,w13,w94,w522,w195],[w135,w5,w0,w1,w8,w13,w94,w195],[w5,w331,w0,w1,w8,w13,w94,w195],[w5,w331,w1,w8,w13,w94,w195],[w274,w5,w0,w1,w13,w94,w195],[w5,w0,w1,w8,w13,w94,w123,w195],[w5,w0,w1,w8,w94,w123,w195],[w324,w5,w0,w1,w8,w94,w195],[w126,w5,w0,w1,w8,w13,w94,w195],[w372,w5,w0,w8,w3,w264,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 495 [16090352066664742392,4556592739084175715,14462170879001331787,14070640269732494836,9423868924453145268,16108038022137406431,3223658851185507683,7196741191303380077,4467504637689140734,14645659756347514870,4466385625368481731,14682793390711185285,18181558456172917491,17392644410487693269,3094233937022289725,14973095570808136671,14105660222510856335,4363114055946187507,16108457229245169468,10145199569973149283,16340238009103447007,15284645996448333296,14468042294326934588,12669784616374303691,17487243145323203324,3437090733568243517,17614668097216978427,69629360377642161,5497919607220346360,16105121599706953567,9494646742847452531,10029431647234289679,9578378280344767544,10033804761650324447,8349478905332350984,17097004680430241991,17754279605831155188,10119504747391063869,5493406449377178591,7196625140215204924,69806856683701449,16107172635024716767,9287481161599023987,4463604298937204984,9754668354889640151,17658046563818975736,17815675474572786828,10596393520602283148,4340456419708833596,18095345921248182815,18235000888854820157,14497333202558594994,18143813647451586803,7052517229742519869,2236105355465587702,12896392744755134411,13571102685370760267,9502397628482974916,3980603125642592498,14160407086034154463,593904924637019635,14645689474591358735,14143851439902629507,13566237103491073220,11969996131913498383,10817074730577753276,16073049052224483560,4968014711721163361,17889697818586709775,3454537024822316784,2286898405866161403,5412904814460859371,1030274231319789199,16721588321315021791,10340334824295112176,17356942295603208078,17874228309817013789,5417631542052130307,4952621746197400367,16106550914840006476,16119295624567826051,214065978029815635]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w372,w0,w8,w3,w264,w94,w195],[w323,w0,w8,w3,w13,w264,w94,w195],[w0,w187,w8,w3,w13,w264,w94,w195],[w5,w0,w8,w3,w264,w21,w94,w195],[w5,w8,w3,w264,w21,w94,w195],[w5,w125,w8,w3,w13,w264,w94,w195],[w5,w331,w8,w3,w13,w264,w94,w195],[w274,w5,w0,w3,w264,w94,w195],[w190,w5,w0,w3,w13,w264,w94,w195],[w5,w0,w8,w3,w264,w94,w123,w195],[w0,w8,w3,w264,w21,w94,w195],[w125,w0,w8,w3,w13,w264,w94,w195],[w331,w0,w8,w3,w13,w264,w94,w195],[w0,w8,w3,w264,w94,w123,w195],[w0,w8,w3,w13,w546,w264,w94,w195],[w619,w0,w8,w3,w13,w264,w94,w195],[w372,w5,w263,w8,w3,w13,w94,w195],[w372,w5,w0,w38,w3,w13,w94,w195],[w5,w0,w38,w3,w13,w94,w195],[w372,w5,w0,w8,w379,w13,w94,w195],[w372,w5,w0,w8,w380,w13,w94,w195],[w372,w5,w0,w8,w3,w13,w269,w195],[w5,w0,w8,w3,w13,w269,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 525 [12123118861104546783,17788237625098629167,16734799785665477472,17335445075685269307,8282171404423782258,17560580785230966831,14424813496450365757,17730415222811746559,7583489197610360820,2741402966659908316,8000807328120442731,4467064915229419478,11042253643111402405,16112353204786810991,4463118937734968963,12948360093020446659,3443351540828435187,4467170470029816032,4464109232047206393,8284141829326581514,16080733536348331835,18175185988849962480,5349702479452021727,4464951609105707228,8808471163700502362,16128302828654386268,13167210155378342227,17359644368295247350,4466343636286220861,15698884055250214346,6043655854395667385,13642493932045123276,17563655775961300464,17628178682367696721,16072718218035202877,15039402283398813824,12961204643613292209,3394917239129870801,16085518595881365728,819926914947740851,8284006335239626171,13199895441046453051,17776197060954635763,1151896326040932192,17730418924398001654,11179811407563602932,13453341956393405275,18209143166026511283,810912579646119761,14176139822157259791,17663094914884547771,5277640859245017917,14684844470170793506,13165918057911361403,14319246753395766195,18103897332534698239,10655362940264210678,12052673281824001895,17565128352785875935,18167340843005108101,1602703415739018765,7799667341393495007,16103814511994992495,4465815869808572611,3764436287296105388,16135108460322907103,7762916763994340547,6043708624327687674,18285704165078875646,14114035981223717949,10439195562217204655,12813830612766340791,3182968780721430782,16086081548826098027,16937593296803247315,14394594215117239471,7925475516825288179,8205440864194626527,17494448116076510150,18209165762262695229,18135834835657416557,4465815869338808739,2373529211170447213,17538106858101396447,12442669455341508669,3392404540900749070,5545406626562063858,14880983040275640652,2376138938357191610,18084689995047571035,15869466978062110380,3435346281694891996,16117293385555098306,17442225701601213907,56352]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w372,w5,w0,w8,w3,w13,w267,w195],[w5,w0,w8,w3,w13,w267,w195],[w372,w323,w0,w8,w3,w13,w94,w195],[w372,w0,w187,w8,w3,w13,w94,w195],[w372,w5,w125,w8,w3,w13,w94,w195],[w372,w5,w331,w8,w3,w13,w94,w195],[w372,w5,w0,w8,w3,w94,w123,w195],[w372,w0,w263,w8,w3,w13,w94,w195],[w372,w263,w8,w3,w13,w94,w195],[w372,w0,w38,w3,w13,w94,w195],[w372,w0,w8,w379,w13,w94,w195],[w372,w0,w8,w380,w13,w94,w195],[w548,w372,w0,w8,w3,w13,w94,w195],[w372,w0,w8,w3,w13,w269,w195],[w372,w0,w8,w3,w13,w267,w94,w195],[w372,w0,w8,w3,w13,w267,w195],[w0,w8,w3,w13,w267,w195],[w372,w125,w0,w8,w3,w13,w94,w195],[w372,w331,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 458 [4465508412654083965,17745273166809640077,16128788704882804285,16394229363889143763,2306439482528120304,53837648022792021,4463319020992301070,24775355769323550,15870105328195470717,16099801955310951491,17023027788629062371,7884464008457280579,9283008784080820559,17561908796833251343,69837946095427133,14101820194185760988,6849395255854120447,1005725274756994015,16085545318225272712,17483219555470596067,18147360011029788445,18167501165667786301,13515855369916493373,4464036860242158559,17735061249628299214,18167518964058677125,17829503800866443069,13975500734783561590,18343406535145944031,16084357561874114829,1103168585040581489,7757518484713476345,17938927478340252639,1090151188732550973,16049971315100040690,18356377274057357014,4464386554725138237,15481422027079585742,21941839955095750,2327781766859714863,15658855227188968755,15955529853298401247,18289381707631033596,17722755008684089106,6988605718197566580,4973345141025689076,5835450217061503220,15829887079681545487,15483317379543201494,14412890380929774326,17964697823018350303,17167146126063923005,21942724981940157,4633625875585036847,16734799785665449036,16072884317318167421,14557005228289931524,2376498587080129226,17572829283709029947,4485009581704111161,4293327751760633707,17572938260146282299,3604251114815349752,9077073168304496398,351015227321891756,4603802540991378509,18253072032524653822,1246931187838812493,3346704618689016288,2175246514201452036,16293588542938821090,2399848735235652563,12854454650783362411,7884449783566289333,244047]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w372,w0,w8,w3,w94,w123,w195],[w5,w394,w0,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w388,w94,w195],[w5,w0,w8,w3,w388,w94,w195],[w323,w5,w0,w8,w3,w13,w521,w195],[w323,w0,w8,w3,w13,w521,w195],[w323,w5,w8,w3,w13,w21,w94,w195],[w9,w323,w5,w8,w3,w13,w94,w195],[w274,w323,w5,w0,w3,w13,w94,w195],[w323,w5,w0,w8,w3,w13,w123,w195],[w0,w8,w3,w13,w388,w94,w195],[w0,w8,w3,w388,w94,w195],[w323,w0,w8,w3,w13,w21,w94,w195],[w9,w323,w0,w8,w3,w13,w94,w195],[w274,w323,w0,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 450 [13595803491784455135,13573934973919102175,4261179638432545572,16698464176047382374,14788479547875610096,12948390797817222367,2178452955515145715,17466716340174895914,756971937592275277,1016416126147674272,5767726698494556288,16199815051640889102,5277642293573405424,8121785621035541471,7710724502155513332,6030479665142058480,17357862582047742781,5277639479015011901,5616243088126262075,2656991899108197666,4777739646063955443,396405691592339584,17983118915590573552,7196619321995129165,689295936266827048,658897581506560286,5617396364616400987,6031372981933158562,16075035688367496645,1004882619125906964,2656939315660210087,1504144000537648923,5617038012400129727,15380905128645061570,15111459272111423432,18234797494651310323,13624760011274506829,14102621870271821782,5619406976453856765,12947907064175505618,11575060588833473008,4161547885414123264,2355578517706784291,2520814830353366964,5616328343681905120,16159732529567686403,2171266086436085285,2194504310555026403,12734930410204820450,16078972960516473328,1222519769706394420,5619301255421036351,5617038012140161795,5618028376656710467,10163796488811983699,1008999833727647968,15057006020720070171,376895420324920152,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w323,w0,w8,w3,w13,w123,w195],[w5,w331,w0,w8,w3,w13,w521,w195],[w5,w331,w8,w3,w13,w521,w195],[w5,w0,w350,w3,w13,w94,w195],[w543,w5,w0,w187,w8,w3,w13,w195],[w543,w0,w187,w8,w3,w13,w195],[w543,w81,w5,w0,w3,w13,w94,w195],[w5,w187,w8,w3,w13,w21,w94,w195],[w9,w5,w187,w8,w3,w13,w94,w195],[w5,w0,w187,w8,w3,w13,w522,w195],[w5,w0,w8,w3,w13,w389,w94,w195],[w5,w0,w8,w3,w389,w94,w195],[w274,w5,w0,w187,w3,w13,w94,w195],[w324,w5,w0,w187,w8,w3,w195],[w0,w187,w8,w3,w13,w21,w94,w195],[w9,w0,w187,w8,w3,w13,w94,w195],[w0,w187,w8,w3,w13,w522,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 476 [795767190371569906,12697039861625378770,17559781445076209139,2453956240728941389,16112572305386796148,8308566268822402836,13358766241804056160,15874634759705461683,6031372980028956752,14472998784635821086,14180256188448652788,3809876904878226196,6582979498205306633,9802803299030349023,14073174164865301307,17357355714908728364,1070855048518423373,5616039097162218299,6585352848261046130,10542347130663548127,6329771655095513308,16072876151492428007,6031868373665251396,5493577065712069692,9016819918837171983,17442336263591818160,644311636459955981,9068835500173090619,10614404084553423094,15268292873539802160,5617241845683544247,16069003989529976596,4397058587763671876,4463317386890510363,5617083708176417990,6074776348748939844,17745554207190380357,9260612430810084429,14989537105316696800,6228334250144620295,4962915045898845455,15550936006559643315,5723795229289218135,1041831580170915384,9286447651759015135,1011073562202541656,16085488074807334917,16126118245216337220,15863880488230714948,5128967099031339380,13782386206254362972,12911847578254751664,4261285011655893939,265765302131605730,9021562304154886108,69104765]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w0,w8,w3,w13,w389,w94,w195],[w0,w8,w3,w389,w94,w195],[w274,w0,w187,w3,w13,w94,w195],[w324,w0,w187,w8,w3,w195],[w9,w5,w0,w8,w3,w21,w94,w195],[w9,w5,w8,w3,w21,w94,w195],[w5,w125,w8,w3,w13,w21,w94,w195],[w5,w331,w8,w3,w13,w21,w94,w195],[w274,w5,w0,w3,w21,w94,w195],[w5,w0,w38,w3,w13,w21,w94,w195],[w5,w0,w8,w39,w13,w21,w94,w195],[w12,w5,w0,w8,w13,w21,w94,w195],[w5,w0,w8,w3,w21,w94,w123,w195],[w5,w38,w3,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 431 [14302856607397371773,11575060588442230634,11244433571119042050,15167329848881552396,13245280989585110055,18139298064337187872,17317711787925185138,16653786219980461389,32334575894388802,796613642461242179,8015881663980550098,5781214765992201718,13249102881204793575,12731676918610457859,562956000971918848,9016742809595903357,16293588534369791490,2607146454569938689,17573890668612411582,17778464735516928393,13654784296567824242,11061367844606555830,1202670436671045113,3406214427196748529,2159006389556343008,3429524048772018072,8452677162891965175,17353459697775153003,1504110114485893120,7712054086578077642,68068426921144847,800808749129260040,11071340992226365625,12442504717299018666,9204502484507418556,4962741724229836976,7740465231229861566,13064373529786137403,4268264179153786079,4463264862549213663,18353387699998272555,5620022705713173837,16089959585638834165,9292252951826707379,2157610516472373037,6862612055297679301,17565372663389745857,15946116172807359293,18289469266060361517,3239581253113955357,13307938840522420703,14662337535847111936,15267072023698062495,16072723582343503621,4466519557303654528,18354062694125133575,17538389052194825805,16102917299578553933,13742563698601227620,17358764557128257014,1132178094159795789,1319327703826098]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w5,w8,w39,w13,w21,w94,w195],[w12,w5,w8,w13,w21,w94,w195],[w5,w8,w3,w21,w94,w123,w195],[w5,w8,w3,w13,w278,w21,w94,w195],[w434,w5,w8,w3,w13,w21,w94,w195],[w9,w5,w125,w8,w3,w13,w94,w195],[w9,w5,w331,w8,w3,w13,w94,w195],[w9,w5,w0,w8,w3,w94,w123,w195],[w9,w5,w544,w8,w3,w13,w94,w195],[w118,w9,w5,w8,w3,w13,w94,w195],[w9,w5,w8,w3,w13,w128,w94,w195],[w9,w5,w8,w3,w94,w123,w195],[w5,w0,w8,w3,w13,w124,w94,w195],[w5,w0,w8,w3,w124,w94,w195],[w5,w125,w0,w8,w3,w13,w522,w195],[w274,w5,w125,w0,w3,w13,w94,w195],[w5,w8,w3,w13,w124,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 448 [16090189321816046495,4340426927430827411,2157610360328112971,6891619876946108357,17392669751012302321,7268622116892761877,67571573648723452,6862425997188026847,1008753322536279537,16090113470283709503,18170981145615781523,16131104360582826796,14295796678949459009,7299771775126261698,16105223097582183647,2252958665271014033,2161128720962548223,8349625596835045188,5617030731721081009,9880331193920994278,14289342092609610975,10511185182267334536,6115610873564101848,6182695246984622087,17372275400016358251,17777771372971267661,67737672748042061,17392897462950871317,5616453888645236045,7711570983580077990,11343203302353407824,13898398781094497711,3985119078081711605,10357513118316207467,2158552985059253263,13006337978349707161,5905754988487331315,2742126471131402719,2827683536588538335,15974159452336185567,68976417201147387,8421551043674854320,5617874899743473606,9799926229890997623,8421514701393753008,5186899784242425859,5616960565705307151,16091910896667046338,10511185180402711441,13051215371534291451,2399847627883819235,17563369249489801393,485759506058278221,14105440393928068597,16394238439597102002,16115935490196585968,5616243088144077332,16721309282033288631,266758378104507889,16667248101042611486,398840481138663552,4870939796505644528,13904037023286532955,4268598170731019535,11808221993876589983,1422557898883350002,16717548862667284305,397099809208028657,9574371531785845566,454775220]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w5,w8,w3,w124,w94,w195],[w135,w5,w331,w0,w8,w3,w13,w195],[w135,w5,w331,w8,w3,w13,w195],[w5,w0,w8,w3,w13,w258,w94,w195],[w5,w0,w8,w3,w258,w94,w195],[w274,w5,w331,w0,w3,w13,w94,w195],[w5,w331,w0,w8,w3,w13,w123,w195],[w5,w8,w3,w13,w258,w94,w195],[w5,w8,w3,w258,w94,w195],[w5,w331,w8,w3,w13,w123,w195],[w190,w274,w5,w0,w3,w13,w94,w195],[w274,w5,w0,w263,w3,w13,w94,w195],[w274,w5,w263,w3,w13,w94,w195],[w274,w5,w275,w0,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 408 [13147097128040082928,7515933712204713459,71502911345938912,16538658200133062136,5621026252240788993,6576190736075687135,16202840968135661979,6756440274295965824,8349407868006882334,607426993513018295,12961100471457022011,5143944332066246137,8421596398054027999,16071804315110912947,12958328413019417476,8349407868927864833,3279991696100553801,17608657686620361233,4268038610727071819,3337696155922560223,16071097009185002719,10727293215463834260,1504001399669674067,5620421949253460057,10727357963034127288,10727400225526527525,17689976408035145142,11664144671690409805,3311599409075670517,4196778414207631491,17659004421586478047,13972450874931317069,3338211014859915970,16163449100452552448,5619493837446580720,56662179538329513,3449996243376603393,5899748876534947456,7052725939974608095,5349710606498813942,405851043052641339,16130783924901174350,16563205545026028193,5618589200238833841,17735163298066249994,839146800343353933,16092485305127271551,5617711932504777380,17771730908650491658,13976146914796595741,4466061909015262527,17734993079916814324,6052309660967690067,5617465836021589215,10439318707353558906,16094999250501237150,5617034074469155201,6851376175566887818,10112502]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w274,w5,w275,w3,w13,w94,w195],[w5,w275,w0,w3,w13,w94,w195],[w574,w274,w5,w0,w3,w13,w94,w195],[w274,w5,w0,w3,w13,w560,w94,w195],[w274,w5,w0,w3,w94,w123,w195],[w327,w5,w0,w8,w3,w13,w94,w195],[w327,w0,w8,w3,w13,w94,w195],[w5,w0,w276,w8,w3,w13,w94,w195],[w0,w276,w8,w3,w13,w94,w195],[w5,w127,w0,w8,w3,w13,w94,w195],[w5,w127,w8,w3,w13,w94,w195],[w5,w191,w0,w8,w3,w13,w94,w195],[w5,w191,w8,w3,w13,w94,w195],[w9,w0,w82,w8,w3,w21,w94,w195],[w0,w82,w8,w3,w21,w94,w195],[w9,w0,w8,w3,w128,w21,w94,w195],[w9,w331,w0,w8,w3,w21,w94,w195],[w9,w0,w38,w8,w3,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 523 [17739426379513958735,11880316228548845410,7655555814727695867,15730506858527846735,18036337407028012255,5616469081888699615,17357241554992258859,10821970227997302629,10031009460587039772,1056536952752958478,13972722381017428457,13312290094863741377,17777079212380856008,15056972880807795632,13033254249217917195,862703975142773175,5617032032183779215,3673432841355233355,6043550024321069301,3809778261790572017,17561985617795679158,5617039464174680882,5617037346751593305,16085516164636290987,6718028601699269537,14036511533533892155,16079326208398793475,13033238358547886467,16069403898721078780,1052992725068861108,1318974907828192479,16118958158733619426,11528083770170207157,6713826862716663262,1005945197017539039,14827490190701714828,4466549855652918205,16104377452121546549,12521349326355418660,12694588491103626463,15029039220913189846,1607205760808938087,5619867640008073085,18287615450801053545,14394876170292980813,15051668006166907337,3325027676321554615,13479831960670487775,9042512398289730491,1292849598086762783,11262923358870737375,18288487962935546143,699664061523024913,2267929596537936747,10591886741556973041,4268066910606974873,3183106762382319462,5619859269899547871,13602242082077012089,2295795608055837619,12006858031359708609,13092451466516418783,13807784931544588201,5620145848627711475,14960859721874071451,810072355221356028,17714455807924625211,14033450495987547213,5615992793554505202,4277640346120035101,5617631258698495199,15914660311515028781,4417458592561093725,13598540754887187723,17560580267961266360,16095106377631194994,15339105235539900116,211721466430996935,18002258814361939851,4268131497797463373,1014355755509011679,2069316830409462027,16270233366396449121,16072105415791283088,54621811796]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w372,w9,w0,w8,w3,w21,w94,w195],[w9,w0,w192,w8,w3,w21,w94,w195],[w9,w0,w8,w39,w21,w94,w195],[w9,w12,w0,w8,w21,w94,w195],[w9,w0,w8,w3,w278,w21,w94,w195],[w434,w9,w0,w8,w3,w21,w94,w195],[w523,w0,w8,w3,w13,w21,w94,w195],[w125,w0,w8,w3,w124,w21,w94,w195],[w0,w8,w3,w124,w21,w94,w195],[w331,w125,w0,w8,w3,w13,w21,w195],[w274,w125,w0,w8,w3,w21,w94,w195],[w125,w0,w38,w8,w3,w13,w94,w195],[w125,w0,w8,w39,w13,w21,w94,w195],[w12,w125,w0,w8,w13,w21,w94,w195],[w394,w0,w8,w3,w13,w21,w94,w195],[w331,w0,w8,w569,w13,w21,w94,w195],[w331,w571,w0,w8,w13,w21,w94,w195],[w331,w0,w8,w3,w258,w21,w94,w195],[w0,w8,w3,w258,w21,w94,w195],[w274,w331,w0,w8,w3,w21,w94,w195],[w331,w0,w38,w8,w3,w13,w94,w195],[w331,w0,w192,w8,w3,w13,w21,w195],[w331,w0,w8,w39,w13,w21,w94,w195],[w12,w331,w0,w8,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 440 [13678803265703681964,7564337968252902583,17373113711087378202,5412402826869411405,17349190374771362891,17358198239917935664,2368753731914075184,17514271320945505468,13023320366956462605,2277778299944825284,14174157082194985412,13962318891010313713,17590794256745624273,5616784665234713921,16216070348160114510,14662340244898887601,6795352102021804257,4321254405898857889,3789199086766712031,1865861947924220788,16245976969947083828,14865814905443732979,2399839014039708895,17171655142469834224,17528925595118855391,1438019575302266701,1582134900816916657,8643779275330477854,5618033006100549959,5619015762076557199,16117285831545696622,12317924886777296868,5616850320183082480,3679209452441914127,2254930458080923348,18011266534536830419,12709558024087318944,14060084331067342007,17632239377385999867,4908680894344974157,5488707022481323191,5486245490242681794,1206389517029601652,7152278393696083742,830155449752843282,1179362585450778801,217826101017314783,14510338539859940575,3761719953226856134,9249820814280623583,423072330640240817,16086324631054605817,1245101286168480773,12632031831014887647,5452789658688619999,1159078544153448575,18072316244049010443,17442277737308311440,11194649236073214122,17394034119034344927,17516151708799934813,1113572187133903197,14174152964067508723,5495289789887236932,423111815299399380,17500377593133970614,1149949513429825]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w331,w0,w8,w3,w13,w278,w21,w195],[w190,w274,w0,w8,w3,w21,w94,w195],[w274,w0,w263,w8,w3,w21,w94,w195],[w274,w263,w8,w3,w21,w94,w195],[w274,w275,w0,w8,w3,w21,w94,w195],[w274,w275,w8,w3,w21,w94,w195],[w275,w0,w8,w3,w21,w94,w195],[w574,w274,w0,w8,w3,w21,w94,w195],[w274,w0,w8,w3,w560,w21,w94,w195],[w274,w0,w38,w3,w21,w94,w195],[w274,w0,w192,w3,w21,w94,w195],[w274,w0,w8,w39,w21,w94,w195],[w274,w12,w0,w8,w21,w94,w195],[w274,w0,w8,w3,w278,w21,w94,w195],[w434,w274,w0,w8,w3,w21,w94,w195],[w372,w0,w38,w3,w13,w21,w94,w195],[w190,w0,w38,w8,w3,w21,w94,w195],[w0,w576,w8,w3,w13,w21,w94,w195],[w577,w0,w8,w3,w13,w21,w94,w195],[w0,w38,w192,w3,w13,w21,w94,w195],[w0,w38,w8,w39,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 487 [8386618266401922545,10742738551207743583,10814795620762437817,16123442283884771615,6902746143746869013,1576086104319286768,9321884016984291061,18167258160969152367,1576109211083837789,2237856889920517883,16132278681792902908,13673473989132025621,13460917034785044925,8868253908817409200,6773061606310772683,3743405402695888674,6769796304676133916,2729053744816635714,2729008054814103541,1015884833567694327,6772048108348646879,6769015597062520770,2157929969865293794,17308986974920343336,16050586483584602973,1049533024220845268,10506193412424314285,17003544835157210105,17009686602239565721,10082524878785617036,1528373128994090123,2729123628554514463,7160142951914344707,5441296064648263135,17423155456280019071,13456950013013766493,7740292529179721406,14685054442222070571,13744200872976317130,6773191600297080759,6769669721978953476,13933563916931820324,1202754890732807647,6769158380509892363,16083583462168062851,5617754410686739525,13970142960230261043,17817893530949635009,8929260137955165277,5034923631818432270,14149731556882390523,15086487835088372191,14107742113211819487,17329623711635776499,5425629522613492509,13608503617793356559,16114991913982353340,17874647258354678341,17514226205376334755,3527179460156710704,5412204554422181660,17590827997972929611,13249835356207832385,2254979349218186420,14033293263735964148,1021716634766540242,15937637842436617247,1179465861189021149,12818364719410647307,16117286805479103671,16072423141149031749,14029802503451573317,6773209191569186298,10182059034364206853,15848932825751129004,17531446684754357259,13568127518278100317,14662502225020170975,16135117818609612255,17606224224732754773,16097375758340543837,17966511666478577493,5065974235829871965,17536439533833063499,7286253619074955839,1871]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w38,w8,w39,w13,w94,w195],[w12,w0,w38,w8,w13,w21,w94,w195],[w12,w0,w38,w8,w13,w94,w195],[w0,w38,w8,w3,w21,w94,w123,w195],[w0,w38,w8,w3,w13,w278,w94,w195],[w434,w0,w38,w8,w3,w13,w94,w195],[w0,w576,w38,w8,w3,w13,w94,w195],[w577,w0,w38,w8,w3,w13,w94,w195],[w0,w38,w192,w3,w13,w94,w195],[w0,w38,w8,w3,w94,w123,w195],[w372,w263,w8,w3,w13,w21,w94,w195],[w372,w0,w8,w379,w13,w21,w94,w195],[w372,w0,w8,w380,w13,w21,w94,w195],[w372,w0,w8,w3,w264,w21,w94,w195],[w548,w0,w8,w3,w13,w21,w94,w195],[w372,w0,w8,w3,w13,w21,w269,w195],[w372,w0,w8,w3,w13,w21,w267,w195],[w0,w8,w3,w13,w21,w267,w94,w195],[w0,w8,w3,w13,w21,w267,w195],[w372,w0,w8,w39,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 497 [16523137757644344124,14330249365092693839,5443973391126410416,1012312612123493572,5725470472426377695,7304263486040641015,8428013771132566079,10445238279390230351,1113785839369124111,13962479630344385721,6187907423856156114,18143253642732193264,12881617410799181456,15993775404339893236,3390631347699999967,13859228920006766815,2247845192967517375,6881779335043087667,8457189520524173268,1136417770185940445,841405661827765241,16491920520477435103,6773400507144436508,6187863828317200261,6772821061800386044,11966745453173722613,16133002610506221345,12317925408610106852,8428785410875715615,7268540070887622111,7525351791629988138,17442277625638708703,7090319358516407210,6770968048876057567,17614337539874712374,7376321582595720797,13674018661822064095,7113829098804305394,7112818455617986318,7340615724362522102,16081147409183248634,2377543033310854245,13744535124829925903,16999696800419803826,13102061812696789035,16137487112533234354,7072443600750296001,16698464168566744619,10446398178622660080,18217591279366122445,2836690189799870388,8205289270297717709,5142534037108366835,15434363422115225533,16097938710372171254,3683377282604201845,16115953088912023484,7916570847473425269,16090014970541592572,18335807573996063861,18189374746773142656,17488567275621899183,17824667592424396637,4463495900453438943,15241833878373019560,13567956956219989494,17572988002261662607,6771854593521628166,18282019479954513879,7520436908110675773,6770447216012658143,9646683317687672804,10321679174872658176,6771872185085460031,17572829395943247800,14437960676114641929,13205182182704464253,16072922538131569847,5709394850607521236,16133017838820023805,1026547832938430021,6770286816951270975,10799403851710739704,2980817619113596145,4133726372037267069,10799584577905293124,17565080745750044148,5034792940489531184,7540620174335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w372,w0,w8,w39,w13,w94,w195],[w372,w12,w0,w8,w13,w21,w94,w195],[w372,w12,w0,w8,w13,w94,w195],[w372,w0,w8,w3,w21,w94,w123,w195],[w372,w0,w8,w3,w13,w278,w94,w195],[w372,w434,w0,w8,w3,w13,w94,w195],[w0,w8,w197,w3,w13,w21,w94,w195],[w192,w8,w197,w3,w13,w21,w94,w195],[w8,w197,w3,w13,w21,w94,w195],[w344,w0,w8,w3,w13,w21,w94,w195],[w344,w192,w8,w3,w13,w21,w94,w195],[w344,w8,w3,w13,w21,w94,w195],[w0,w192,w8,w3,w21,w290,w94,w195],[w0,w8,w3,w21,w290,w94,w195],[w0,w192,w8,w3,w13,w343,w94,w195],[w0,w8,w3,w13,w21,w343,w94,w195],[w0,w8,w3,w13,w343,w94,w195],[w214,w0,w192,w8,w3,w13,w94,w195],[w214,w0,w8,w3,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 487 [8430533854895699423,17609341199807442397,17602747811618379869,1103658637979315536,15482160620521584341,15483309483229797878,12961134456441125622,15194530059932267204,15966665650170958838,18198895864633608767,17580989021609198941,6769789032980244573,9294822768623039400,18432634933536086351,15173153987276914451,10799593893522150653,13660822644869824454,5616490516109111115,6439584465106467796,1503986193018557919,5125567258135453170,7888439536447184747,18069693036121631055,17785582303271747661,18434605001443827604,6769831489377263571,2314581555545157718,17449319301139626763,6770112964387528659,4581270347741073766,16073611954676633081,8529240819458372933,797411186578680127,1203036192883119583,3740624309230490609,3446362735074317791,940426524731723256,940545608633409314,11292699936145783883,11952320443191779149,13969922028018811714,9682165553874755058,818069587657429283,9723575965709623051,12891676504700928479,6769816949938911416,17983649428423963546,2159399459004764004,17450373192071051052,11952497386588074609,1675922026163232253,6771701204059803085,4998429134785859066,14776605943312180703,3761661679114218604,5430764688137958879,10889460752240195039,15511641067805027407,2078329722622396284,2282217764737002993,3731908791030734327,6151340610610161439,13595063227227508767,6769659410829860683,17302550456915402683,2291028136674254608,7770400337912618487,865244316182903402,6771655487483983327,17370227566717148411,7395140184473148509,13195472124144016890,7036313601621081019,15899359577782727642,9538047617018165956,12405458792705476063,6655749902817917899,15548078609816536543,9281827509132788]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w214,w0,w8,w3,w13,w94,w195],[w0,w192,w8,w39,w13,w21,w94,w195],[w12,w0,w192,w8,w13,w21,w94,w195],[w0,w192,w8,w3,w21,w123,w195],[w434,w0,w192,w8,w3,w13,w21,w195],[w0,w8,w39,w21,w94,w123,w195],[w0,w8,w39,w13,w278,w21,w94,w195],[w434,w0,w8,w39,w13,w21,w94,w195],[w12,w0,w8,w21,w94,w123,w195],[w12,w0,w8,w13,w278,w21,w94,w195],[w434,w12,w0,w8,w13,w21,w94,w195],[w127,w0,w8,w3,w21,w94,w195],[w0,w224,w8,w3,w21,w94,w195],[w0,w8,w3,w278,w21,w123,w195],[w234,w0,w8,w3,w13,w278,w21,w94],[w436,w0,w8,w3,w13,w21,w94,w195],[w0,w8,w238,w3,w13,w278,w21,w94],[w0,w8,w3,w278,w124,w21,w94,w195],[w434,w0,w8,w3,w13,w278,w21,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 525 [11284908418476847282,11152565574243667212,13573280463344425483,14968764159938526203,1576063187155213002,4115721391886508275,18069021279378017964,17032038560679582813,7273892982402534733,17708962470149658079,5311396821685624624,18034065669405132255,4921585973252089181,16112293969183849532,16083676663451350722,6769717104403757749,2237547887180767156,2169853980327115828,17462108463541903309,6771098127624434289,16051356618815758316,6771256459458645500,14325054384848556278,6769828674769210582,17394622353826058509,11194767092095904797,8948078790970097889,10763036061518814706,13575220969961112384,10012363491366192308,17924853961969488351,1151898927685917021,17874658222592056819,1094639574477561728,17637271922317167347,5495534272784387120,9292101534252027020,1102057194452482223,17644878005399761379,17498753172001125552,423129402196182064,17096525391629186245,13021066830823874379,14174162168187727348,3259865008361456113,15411184428143891935,15663310548833878512,17590833590845698274,3599275454985674545,15480524614856285980,15212960852538646002,17590833596598448850,15938790855163977549,3528805463882997549,4818239308070515487,16109685748449165811,15411204722594290389,10058445384874269851,17034318156361657452,15068164412623360395,8213691467144453628,16126557986270084175,960919398510288597,14024454898021633232,6770271294091820246,17373991148202675709,16563991010521099309,4494014453816122865,14324085064701203935,6727800818023503350,17731056965568028433,1794085760411987549,1015471959604878833,17853636558512552812,9058342925892304461,11988104954444560049,458790728923337069,8368730332458181616,16563990655160542687,4953729920588008636,13093342764680039923,16564220041735386173,4687033754738499871,29715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w586,w0,w8,w3,w13,w278,w21,w94],[w0,w8,w3,w13,w278,w402,w21,w94],[w0,w550,w8,w3,w13,w21,w94,w195],[w434,w0,w8,w588,w13,w21,w94,w195],[w434,w0,w8,w590,w13,w21,w94,w195],[w434,w0,w8,w3,w258,w21,w94,w195],[w9,w0,w8,w3,w13,w528,w94,w195],[w190,w0,w8,w3,w13,w128,w94,w195],[w190,w9,w0,w192,w3,w13,w94,w195],[w190,w9,w0,w8,w3,w94,w123,w195],[w118,w0,w82,w8,w3,w13,w94,w195],[w0,w82,w8,w3,w13,w128,w94,w195],[w9,w0,w82,w8,w420,w13,w94,w195],[w9,w457,w0,w82,w8,w13,w94,w195],[w9,w0,w341,w8,w3,w13,w94,w195],[w9,w342,w0,w8,w3,w13,w94,w195],[w9,w0,w82,w8,w3,w94,w123,w195],[w125,w0,w82,w8,w3,w13,w94,w195],[w331,w0,w82,w8,w3,w13,w94,w195],[w0,w82,w8,w420,w13,w94,w195],[w457,w0,w82,w8,w13,w94,w195],[w0,w341,w82,w8,w3,w13,w94,w195],[w342,w0,w82,w8,w3,w13,w94,w195],[w0,w82,w8,w3,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 505 [16564016073381974395,13236883715950247103,6771081727612571069,17411185381245391262,11967958620660504397,5189517918737517435,3598646443552929603,17817400262089897439,13583125594335300400,16073168886726455860,4566081599859372789,1831403819461047775,3313458252144658322,2656199872383748939,17716981004902773873,13255746731439079878,17716998669964521160,11344389283395885816,17716927491294754271,5417251318696856843,17716927120150612859,3156845171188429495,17717088088712148447,10036064217730841054,1315960847863721456,14051219702093914534,495232133622816764,15339009763184409041,14971292073794235893,495164170060943297,17464798061619889092,12824223276100967709,5117689039004878863,13568003505053022255,5795566161369248991,5126134895516214721,16126118182003798364,4680804651501082066,2233906308590264123,13173837175850036725,7924525407564492275,1814681548599308624,10437929787106647915,6636637391700050747,12684070754833663711,4268135011550165462,10407251595323188803,15339009763174984779,13963078453108277189,5475528646246314481,18088391231925064435,15479398748430393125,16937475041384320991,16937460266674549343,1364854350955937020,6916574715908059439,17926793596678947042,14254419649824255309,14178523967344855240,15122821519072628548,2736816047738802421,495216867342966668,3437085649163563518,16079539313244595896,12985478455622024966,7923522166298986275,4865908489993415441,49552230670693298,12950389759322158975,5905088684438416883,7925143539484464863,16090180622618610640,14629486157557538838,14684920542606636319,4680681671240958991,7740370501953862459,977996299067]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w9,w0,w620,w8,w3,w13,w94,w195],[w9,w0,w8,w3,w124,w94,w195],[w9,w0,w8,w3,w13,w128,w94,w250],[w9,w0,w8,w3,w13,w128,w249,w94],[w9,w0,w8,w3,w13,w128,w94,w240],[w9,w234,w0,w8,w3,w13,w128,w94],[w403,w9,w0,w8,w3,w13,w94,w195],[w9,w0,w192,w8,w3,w13,w128,w195],[w9,w0,w8,w13,w128,w592,w94,w195],[w150,w9,w0,w8,w13,w128,w94,w195],[w9,w0,w8,w238,w3,w13,w128,w94],[w245,w9,w0,w8,w3,w13,w128,w94],[w9,w0,w8,w3,w128,w258,w94,w195],[w9,w0,w8,w3,w258,w94,w195],[w9,w0,w8,w3,w128,w123,w195],[w9,w0,w8,w3,w13,w128,w94,w593],[w9,w595,w0,w8,w3,w13,w128,w94],[w9,w523,w0,w8,w3,w13,w94,w195],[w9,w394,w0,w8,w3,w13,w94,w195],[w9,w331,w0,w8,w569,w13,w94,w195],[w9,w331,w571,w0,w8,w13,w94,w195],[w9,w331,w0,w8,w3,w258,w94,w195],[w9,w331,w0,w192,w8,w3,w13,w195],[w9,w331,w0,w8,w3,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 480 [10858538395179069862,1264327852708019003,1202816470117904393,1042936887821144241,12757302543355188297,14899814982465691152,12761159278961680840,17498393019823713397,16103607201890230144,8867265816929638678,7924006676787375579,15811253650668446129,16123289053137038459,13168773668760173846,15976446825534184309,10387235314001116098,9220521057825430113,17951672329623260660,1260214019401215837,13993232865502045919,7922329493133522033,7092601812357696322,1094643508944063277,2801164692905053123,6571958187551654136,15815476252811066803,17928600644171754993,3276312820777206381,14392860948943291259,17851748713990649014,2800990566393967213,7921892076142358004,4613620061929791763,17358985597971993651,16228525520525238637,3633840948067266036,14010131296432210673,16078815975167633119,6769157754842059574,16073735280116817791,5618472393341008150,17304764777523110263,7812833794576044141,17372678303184190511,17384859929216537197,12760446927678165869,16099378950283815973,7923995819106170406,13670603768709892947,14633160542330404029,8276500570641413855,12950605935781047060,10698308469693454515,3953927038372198321,16121815692029866487,14785086212908824630,5424387989660986865,18142768402000638735,17385884798876093488,15235097801334424429,5117672001495774943,16076939035308122001,10407255182758780726,16275197600076861747,11776340415689739760,14780234553427244767,16130818533505334139,18289645633791923316,15933156160063696066,18665951]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w9,w0,w8,w208,w3,w13,w94,w195],[w0,w192,w8,w208,w3,w13,w94,w195],[w0,w8,w208,w3,w13,w94,w195],[w315,w0,w192,w8,w3,w13,w94,w195],[w315,w0,w8,w3,w13,w94,w195],[w9,w0,w8,w197,w3,w13,w94,w195],[w9,w192,w8,w197,w3,w13,w94,w195],[w9,w8,w197,w3,w13,w94,w195],[w9,w344,w192,w8,w3,w13,w94,w195],[w9,w344,w8,w3,w13,w94,w195],[w9,w0,w192,w8,w3,w290,w94,w195],[w9,w0,w8,w3,w290,w94,w195],[w9,w0,w192,w8,w3,w123,w195],[w9,w191,w0,w8,w3,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 471 [8065188210121700831,829499965470698994,18210217892096446735,17529944455642031213,13430198376628121360,2809897481975755729,801836924137099999,5106843319257615858,17946266651492531558,8053264130703855839,12738934850890704626,12758434892869823984,1061485016961687728,8040172179963791071,1085642692504654066,13430793631765225681,14462426538696373201,16846009533357212926,12292128389691346064,1007113049580747259,15114589152365242847,1742328768908674260,5618293295293952944,16076521220986703869,2505248224905834724,1224212599841915615,17612998570706598287,9436029540758123999,15339034954259740719,6259737922323518463,10439206463721291025,11022612327425868543,12731974274985801775,5002922315522568464,1221978392850659727,2630910469759619343,10037790667345855223,10426408322458902508,10563518860650201311,795898034252779751,2025753479616565529,7922654778590252365,8219639429064314676,15937665509316914676,10767531797791659743,2608503440397103329,238123773464732895,8439535842844926242,17586346487868481294,16124414922269373805,17540942076197076310,17782115751540159775,7412668173115645760,5905176644561883634,16092608255840166369,17716920170553080390,17294965002534338811,1380035965304910912,12817771267227777458,7926131796082555321,15194937669912551253,1445445468612935920,17662931293769723377,13051182959356354077,1877424965450332087,16073699973702881041,16120685395948204513,1686280741521351190,17971297131531645105,16120192838454422829,1738339966053905780,15451277254337747742,16138207251317317484,7923739124335318118,16073689490420850455,4560]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w9,w191,w8,w3,w94,w195],[w564,w0,w8,w3,w13,w94,w195],[w523,w0,w8,w3,w13,w522,w195],[w274,w523,w0,w3,w13,w94,w195],[w331,w0,w8,w3,w13,w124,w195],[w125,w0,w8,w3,w124,w522,w195],[w274,w0,w8,w3,w124,w94,w195],[w0,w567,w8,w3,w13,w124,w94,w195],[w0,w567,w8,w3,w13,w94,w195],[w564,w0,w8,w3,w13,w124,w94,w195],[w0,w8,w537,w13,w124,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 478 [5147047850170773729,17516433474678257375,7016916219382804353,16130605681839885745,7924495721757013878,15203360152388820903,7925685580324739103,9366851118252715207,1542165217127103791,12747102805268683550,607420465207012861,16081823967695826028,9718599603609211344,880574608632712194,13113112150857089036,16492177417124573419,6043927929216545717,297912676949951872,3677476832264600366,3488158820987976507,6141599304442037168,14523496884472796,12283688865093518258,1949496444623904828,16091426595034492955,16289801686611232902,92155090342929936,1234300982688679726,2383020071516337588,16650389683663564273,1257645812561744192,3751940582925692409,6129449782759957059,8421450127653073127,14442468964171451145,360306707748282120,9718498664247101151,9718491443225485663,5960524474649861901,16491913076666373855,9718532073127588540,63624394019965954,16072990139815234346,1009562815154860950,1874676143647381509,13279265854516491378,5617645559056097107,5490161513251441720,17648778195924438204,4326109832884910128,13971061385128613599,15342952779774571593,14199657160027915086,75114427240144]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w426,w0,w8,w13,w124,w94,w195],[w127,w0,w8,w3,w124,w94,w195],[w0,w567,w8,w3,w124,w94,w195],[w564,w0,w8,w3,w124,w94,w195],[w0,w8,w537,w124,w94,w195],[w426,w0,w8,w124,w94,w195],[w472,w125,w0,w8,w3,w13,w195],[w472,w0,w8,w3,w13,w195],[w274,w0,w568,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 405 [16491931731751617251,2254927147351273935,3183631273601994292,8955341764017554120,5425487634032172924,8969321043996956611,16069002982319494879,10441477255429573014,14463754276197759300,13746781435447920326,3156546082047103256,4842508241955548661,14514522050441318912,364241362477940805,6815880278650492639,16073932970874761472,4970124545156713366,6134466608974656000,16491900657250201831,16193094824136496053,7921837827198677076,16107315579760674122,5618453722428211060,5680238990214532334,4864915501573660494,4847032302895449140,3813737735719371582,14116671795913573188,14131789988970253809,16365667373880602103,5418811394865265729,8965098893977334963,5135016598868305631,7922149718992487014,2488922646098600344,5023122243909742071,12024362932385110784,4370425905968705546,7923443293077794292,16069019009522818026,17706381190038241668,3477261458807130989,16212974442548764176,4282348970575788465,11581652327370735123,13310731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w0,w568,w8,w3,w13,w94,w195],[w564,w274,w0,w8,w3,w13,w94,w195],[w125,w0,w263,w8,w3,w13,w94,w195],[w344,w0,w192,w8,w3,w13,w522,w195],[w344,w0,w8,w3,w13,w522,w195],[w0,w192,w8,w3,w290,w522,w195],[w0,w350,w197,w3,w13,w94,w195],[w323,w0,w350,w3,w13,w94,w195],[w331,w0,w532,w8,w3,w13,w195],[w331,w472,w0,w8,w3,w13,w195],[w135,w331,w0,w8,w569,w13,w195],[w135,w331,w571,w0,w8,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 467 [13659221888140218870,11244375194600173045,7064752580723412124,18116694807542102822,22746720183247099,4254971117493858994,2281194104789851984,7617190534055969270,3234392822133793840,7070911498017271287,6600626226485041478,2491848738039896334,11028740277380702073,17044871060913915760,1311407184559173106,3468354527840780519,17369878017718944225,15600996937289004228,7923363318892334043,1042319146357031067,13672106895220586207,16072884660915430913,17802671525220432822,10162601386659614354,93533259128764416,5615989903792201531,16184700111721005219,3723085253774129281,16202923051077417787,144138142092384944,5843561265324034306,6582944427854968543,9249001657596884703,7922713561495658773,7922149625508864524,2466967597915169068,4846770408697654775,8147908946115802897,7922425554694156292,2036177011579298316,2814225457979998695,504481344956608514,3761381372326605875,3621429889807155748,1080879510747751618,7973338642627]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w135,w331,w0,w8,w3,w258,w195],[w408,w0,w8,w3,w13,w94,w195],[w394,w0,w8,w3,w13,w123,w195],[w0,w8,w569,w13,w258,w94,w195],[w0,w8,w569,w258,w94,w195],[w331,w0,w8,w569,w13,w123,w195],[w571,w0,w8,w13,w258,w94,w195],[w571,w0,w8,w258,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 352 [4831817120025599777,2450571825459349215,20003634089718289,488323446723588871,18097259904986029068,17364749300096101301,14330263502241894733,6918983683001368072,12685726112727892518,3953927175810318567,508357826876727127,417799790525991987,3423701070644237040,5125673679492269245,14095191719349855712,12839327630287233833,8285812423996482740,16087417722756128802,301305642473093174,16293513309267812958,5126418311621259825,5418395828401086951,9695776771623714,16160916697168870703,5134703785138860147,63908223280939495,1131368868902547696,6774665241835129795,2515057273790205442,868192819843494942,3328969494875284751,17514271299864506850,4820890283864470381,16285142559508799968,530449434571891]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w571,w621,w0,w8,w94,w195],[w331,w571,w0,w8,w13,w123,w195],[w331,w0,w8,w3,w258,w123,w195],[w331,w191,w0,w8,w3,w258,w94,w195],[w274,w0,w8,w3,w258,w94,w195],[w0,w332,w8,w3,w13,w258,w94,w195],[w0,w332,w8,w3,w13,w94,w195],[w408,w0,w8,w3,w13,w258,w94,w195],[w0,w192,w8,w3,w13,w258,w195],[w191,w0,w8,w3,w258,w94,w195],[w0,w332,w8,w3,w258,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 437 [16988671937950385635,3419044364792114689,3153336805716139647,2648737676122054686,155133130976267808,7922692662655992291,4764935812864052419,797456001242621767,17370386130046213906,3490290870927875181,8133910023522828558,16076661958802010391,10948659858432196294,1285460146514876127,5900175795080672065,5615993489169780341,15483161586396172472,5764913010620500644,78088887505827200,322590257389186545,17670725014133200607,16130780068295572845,15483186067990840738,16072956196929957368,12871303268323609046,12496909436184109232,9246418053984484347,14330251295600128005,6689779842937184006,1156284769208819490,1474472797231384031,1158271895928381966,13649830621477728512,1013893968142823434,17297346362428649751,17108598708271111533,3399642089924720452,7922085591307486431,16636084190477475614,12397836682886438676,16636128173007169247,17370894894235545079,428650965947752045,13068742325961695,16394241629758582261,6134203959819005424,16068984508030775527,16636015926574975974,20574]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w408,w0,w8,w3,w258,w94,w195],[w0,w192,w8,w3,w258,w195],[w104,w0,w8,w3,w258,w195],[w274,w410,w0,w8,w3,w13,w94,w195],[w410,w0,w8,w3,w13,w94,w195],[w408,w274,w0,w8,w3,w13,w94,w195],[w331,w0,w263,w8,w3,w13,w94,w195],[w331,w275,w0,w8,w3,w13,w94,w195],[w274,w331,w0,w192,w3,w13,w195],[w274,w331,w0,w8,w3,w123,w195],[w344,w331,w0,w8,w3,w13,w195],[w331,w0,w8,w3,w13,w290,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 423 [857618096552221055,17358936889247154996,3099203179087527533,7922103183525275359,9246417935561580734,4476583549434982405,3665947954892451312,16667380162041418014,3593905658415604034,16357201253046809312,1155983807180862583,8463704146820980766,3761632116509470197,6158478349136393093,13447948559241760770,9182266755455326976,13887423443500897897,12731863066519128512,1061547356976456192,5282141888407205599,17789030306773229040,7921916787044998665,266275673013682351,17736912521753840411,13976392636131213256,5616755875381174495,4547912113884376915,17993484012741380275,16131733323505463389,7408260813750666998,11609452299922247731,17428949650897964554,360578297350914397,12641024159194879360,3679968034068553472,3809763887056549137,10727293367764463110,9300021196280160085,3761462412062134549,10540032106446155252,322325535729386466,2171032030656278640,7350234793384997120,1234300982688679680,123434420]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w331,w0,w597,w8,w3,w13,w195],[w331,w127,w0,w8,w3,w13,w195],[w331,w0,w224,w8,w3,w13,w195],[w372,w190,w0,w8,w3,w13,w94,w195],[w190,w274,w275,w8,w3,w13,w94,w195],[w190,w274,w0,w82,w3,w13,w94,w195],[w190,w274,w0,w8,w3,w220,w94,w195],[w190,w274,w263,w8,w3,w13,w94,w195],[w190,w0,w263,w8,w3,w13,w94,w195],[w190,w263,w8,w3,w13,w94,w195],[w190,w574,w0,w8,w3,w13,w94,w195],[w190,w0,w8,w3,w13,w560,w94,w195],[w190,w274,w0,w192,w3,w13,w94,w195],[w190,w274,w0,w8,w3,w94,w123,w195],[w372,w274,w263,w8,w3,w13,w94,w195],[w275,w0,w263,w8,w3,w13,w94,w195],[w574,w0,w263,w8,w3,w13,w94,w195],[w0,w263,w8,w3,w13,w560,w94,w195],[w274,w0,w263,w192,w3,w13,w94,w195],[w274,w0,w263,w8,w3,w94,w123,w195],[w0,w622,w263,w8,w3,w13,w94,w195],[w623,w0,w263,w8,w3,w13,w94,w195],[w0,w263,w8,w3,w94,w123,w195],[w372,w274,w0,w38,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 433 [2386000563979551206,4612935368026621538,1683068302010692419,821362893101838560,17044749954705005670,13094516379597273446,6596534379542870421,1504314499213880411,217262436571388160,6580062823056400208,6561182909733527387,17489942219235333504,10733996903085318269,14463415584371482959,17428821914544641278,5827636527156461042,2157804364350085119,7061301965158342425,10308061626761611231,2269952712137193208,16071743949381701116,11065482768950883605,16118521579186416779,5800062509209484295,974463104647100271,16132032349742692495,975302612616609543,8036102405423634399,1720153991794362611,2388616572646661618,13747435841533763399,10096016473907818787,1946094907496819548,16099057147779211069,17732887598893487127,1157937300959614221,14029996113176344496,16109795846586847733,17897084046090303255,2281178358471204628,1720302017382959350,11880237426953667067,16090777127982554609,17614175043774969328,8152102658423898493,13976393205457864948,7060007049312002271,1270215342422881599,9078720146779132336,17951274812289834785,12716562255846537757,16248420896637689872,16203883247134772726,18198883469013494750,17153643767441989575,17356661024191970258,179571834774031861,7114644299988008971,13232103246340209958,17356815561958224103,2158896439848991701,2485419491064864634,15046761785320776159,2873174491626601435,18353619695875292659,16964323664610975658,468959]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w372,w274,w0,w8,w379,w13,w94,w195],[w372,w274,w0,w8,w380,w13,w94,w195],[w372,w274,w0,w8,w3,w264,w94,w195],[w372,w274,w0,w8,w3,w13,w269,w195],[w372,w274,w0,w8,w3,w13,w267,w195],[w274,w0,w8,w3,w13,w267,w195],[w372,w274,w275,w8,w3,w13,w94,w195],[w372,w275,w0,w8,w3,w13,w94,w195],[w372,w275,w8,w3,w13,w94,w195],[w372,w574,w0,w8,w3,w13,w94,w195],[w372,w0,w8,w3,w13,w560,w94,w195],[w372,w274,w0,w6,w3,w13,w94,w195],[w372,w274,w0,w192,w3,w13,w94,w195],[w372,w274,w0,w8,w3,w94,w123,w195],[w574,w275,w0,w8,w3,w13,w94,w195],[w275,w0,w8,w3,w13,w560,w94,w195],[w274,w275,w0,w8,w311,w13,w94,w195],[w274,w432,w275,w0,w8,w13,w94,w195],[w274,w275,w0,w8,w3,w13,w414,w195],[w274,w412,w275,w0,w8,w3,w13,w195],[w274,w412,w0,w8,w3,w13,w195],[w274,w275,w0,w192,w3,w13,w94,w195],[w274,w275,w0,w8,w3,w94,w123,w195],[w275,w0,w8,w311,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 469 [2873158564758228764,11708792661865258377,16090009610337472477,14108977049615858471,13472199598166392315,9077048888811976799,18000949145585449650,3417409124022083546,17953563816036105719,16130605302706848381,4863309319732330211,15167552153237719007,16419934566863615967,16101351619691773439,15580167166530286087,16669264788748186631,9071366548346863088,9247262762518937077,4566788530559766533,18102183431778558707,13274323950853980285,9075803037402316488,17001457857319628227,18390413771555026911,2873072219609612413,16096693240457231866,323694846201951031,2629523048441904511,4935368256678854015,16129639313770938047,11664064586573411911,2396806869212077561,7912108204723855175,16124137990551419215,5421291154615745222,7727362839616117820,98183055488609788,18354499308401409307,10312667805007189117,14101883000744247553,9077928499758365914,1171814175430655380,2743259732366980210,17997648498440226593,4567486483363520354,10021773582578665651,5178940749861563628,16130290720792764302,17044757338193917477,18394917202583895115,6773032170454517117,13685466425240173938,8006836396698664433,10546866985966988289,2218221037267130335,2157230260108598768,6769109110169138559,4026131746501165730,1041826867776081308,622868243376396255,3854506782411007455,16092722115624586504,16097550928234935666,1945865998818858071,15373001482201063229,9075825698008942843,17366318996939386981,9075796547366253949,5425591541396379989,3799083345299685833,15220363918856625657,11520165621411056543,2203247440052739854,17009686267949570015,17021387752700058652,15502219]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w432,w275,w0,w8,w13,w94,w195],[w275,w0,w8,w3,w13,w414,w195],[w412,w275,w0,w8,w3,w13,w94,w195],[w412,w275,w0,w8,w3,w13,w195],[w412,w0,w8,w3,w13,w195],[w275,w0,w192,w3,w13,w94,w195],[w275,w0,w8,w3,w94,w123,w195],[w274,w0,w549,w8,w3,w13,w94,w195],[w274,w559,w0,w8,w3,w13,w94,w195],[w574,w274,w0,w8,w3,w13,w308,w94],[w574,w274,w234,w0,w8,w3,w13,w94],[w0,w549,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 419 [4367305891524495644,5460911676455635260,1012347909058913481,10732604640723947769,2160417062056751583,2160698540480695119,3427690032638192735,10977487930586634649,11056088547669099721,13382743554291551633,15125706134198881945,5976771274241258708,3408502301361358127,303112028522763510,16941975927087666386,5615016213504481247,7484959619783581545,10376832218600250864,10440351634859930079,10441477321945815364,9159752005356415300,13745480631455363561,2159790704451583528,3460926171640027519,16094835023158921086,4132016706242670951,5570124438234824179,17415901756738367718,16092291601339983485,17753136327234474805,3414560664908154493,9076556308828349942,17899520791395327862,12974669255265963346,16121772909243946224,2647207825690114647,17676385431508641071,18209512991747008084,18211635948466109244,5977771265253265236,4394220070297794271,9691171556809271263,16072877532169696591,7484792318727617456,1006078651306818813,5977736191019114283,10849718441958643679,17412397605131181895,17983315276222630657,17565359766502208637,7732113975357934621,8557736337184470495,3448574130498418139,3674975219236634099,1918887377201328399,1220509631334095884,18104729677454533131,9697839441969403]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w559,w0,w8,w3,w13,w94,w195],[w274,w0,w8,w3,w13,w560,w308,w94],[w274,w0,w8,w3,w13,w494,w94,w195],[w575,w274,w0,w8,w3,w13,w94,w195],[w274,w234,w0,w8,w3,w13,w560,w94],[w274,w0,w192,w3,w13,w560,w195],[w274,w0,w8,w3,w560,w123,w195],[w0,w8,w3,w13,w494,w94,w195],[w575,w0,w8,w3,w13,w94,w195],[w274,w0,w192,w197,w3,w13,w94,w195],[w274,w0,w197,w3,w13,w94,w195],[w274,w344,w0,w192,w3,w13,w94,w195],[w274,w0,w192,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 449 [882962550895583522,1019617954914700044,3675214352478877691,3490294240022964557,13239938013823713827,8637757969371353329,11261215415397847472,13129645498882463446,2845695224468463526,13458649515395166640,16070103311033610672,16130615907243128629,14041395823915086967,17588772436587295163,1041754351545209981,5771219923743145231,6349518067848449295,6994988591044237834,16103550585906525457,12731970091956372087,1177710054468488720,4268061147242411952,7457380719541858786,14537831188181682698,13096673053157566912,18097217439937072675,135797365352229815,11151107058089115818,18104729677454533131,292296546969649403,2895236385896345712,5783851106946584847,9763231211290327007,8637689799195968991,4048157184471694841,17735101899347609567,16677093316809449267,17529662899830095344,17294120609588305680,4340563484680975728,1128726824209604363,18408428187243569591,17370111624980008816,5568751468831182096,13407524495054309591,16123156073277227985,3320674509478818439,1084933206888749619,9790672061741891069,17654393217079005203,1081393155985571890,4445]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w274,w0,w192,w3,w123,w195],[w274,w191,w0,w8,w3,w94,w195],[w344,w0,w8,w197,w3,w13,w94,w195],[w0,w8,w197,w3,w13,w290,w94,w195],[w0,w8,w197,w3,w290,w94,w195],[w540,w0,w8,w197,w3,w94,w195],[w0,w192,w350,w197,w3,w13,w94,w195],[w333,w0,w192,w8,w3,w13,w94,w195],[w0,w192,w8,w197,w3,w13,w123,w195],[w0,w192,w8,w197,w3,w123,w195],[w0,w8,w197,w3,w13,w343,w94,w195],[w333,w0,w8,w197,w3,w13,w94,w195],[w333,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 478 [18309348654797232095,1262835238218732669,9479249330974012939,17715930998955430131,16077285201656109874,2917752599968447984,16271778738421845488,18281574293907734002,17654594262139985693,4475999546227325746,16274657707857928155,2251357765045805811,16126259430245367289,16095132869554207559,839317116618348167,11190865519056510731,10988208944298909533,7812721782393008477,150256054377635677,5580565785849832506,7922698021068731513,104383777002217428,2199972623461873631,17816860555658985969,293823626226922512,2348591989054976544,16145424008103599730,17374377670072848432,5134920654379569009,1220773614645808692,1085632153448550640,1431873118765583905,13624548248268185605,5425483433743614209,13597509098474180899,1836893419205698364,6559064225937297341,2783518762343149467,1146304605309582619,5295656570470866417,10943734372684259106,462038951877735029,1483900282719403504,16072824369804549622,654111609301445511,2602650879902560800,7073236513836228384,41359443608234287,13220650298721297159,4465108900499636453,10943703654981885873,17370112388874763223,3785695462112828509,4464317035021086580,16122149022475870145,11060266816509112773,13954984752600225759,2314599923289016768,16072990145921397350,1287854799923952535,16096179464385945078,10308168835550870679,18146711401660283951,1969424]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w0,w8,w197,w3,w13,w123,w195],[w126,w0,w8,w197,w3,w13,w195],[w0,w192,w8,w3,w13,w498,w94,w195],[w344,w0,w8,w3,w13,w290,w94,w195],[w344,w0,w8,w3,w290,w94,w195],[w344,w540,w0,w8,w3,w94,w195],[w344,w0,w192,w8,w3,w13,w123,w195],[w344,w0,w192,w8,w3,w123,w195],[w344,w0,w8,w442,w13,w94,w195],[w344,w0,w8,w578,w13,w94,w195],[w344,w0,w8,w3,w13,w498,w94,w195],[w0,w8,w3,w13,w498,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 504 [18380279742800663519,1221375039935286029,6155841315707678991,16103341174174185775,3678048872655974039,16073611712532640015,10943477786915307655,8897891276999028922,9077338832134707167,3428067046052237066,2395336800632640041,17370158508913343984,17307340428210726672,5167800355488464912,5555891569252332595,9078396891838816011,2754652635079892778,2039878284443065149,7308766541050289931,2482737063192591865,5724621872551890945,3346423088117838364,12096486621137863796,8071609907812949798,15334952612879459136,4676059336153374900,8898181448776625091,5570113626410103822,16654959185494491362,6993846348885794881,16096363093971375152,7922715610859289361,725606538796326773,16081096286878730207,17596740454010219664,16552835371627888925,4463678043242215232,1287804094655623186,2157789653548211708,16069690262620856257,9455097287470484624,9979401389350595628,2159416635586852025,16083349318731070719,18383121697522029733,10050941663780043900,14538522037489811939,4921389013943352827,5833302866035536835,6511629169009333519,16495916796148402489,11072063994825297621,18226594410080293049,8416979156062550653,2356113832389165535,16127141771537763595,6890965978267835559,11244533947506931897,5570277428967614431,13738194544269522511,18139298422400466879,6616655]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w505,w0,w192,w8,w3,w13,w94,w195],[w217,w0,w192,w8,w3,w13,w94,w195],[w505,w0,w192,w8,w3,w290,w94,w195],[w0,w192,w8,w3,w290,w343,w94,w195],[w315,w0,w192,w8,w3,w290,w94,w195],[w217,w0,w192,w8,w3,w290,w94,w195],[w505,w0,w8,w3,w13,w290,w94,w195],[w505,w0,w8,w3,w13,w94,w195],[w0,w8,w3,w13,w290,w343,w94,w195],[w315,w0,w8,w3,w13,w290,w94,w195],[w217,w0,w8,w3,w13,w290,w94,w195],[w217,w0,w8,w3,w13,w94,w195],[w0,w8,w437,w13,w290,w94,w195],[w289,w0,w8,w13,w290,w94,w195],[w505,w0,w8,w3,w290,w94,w195],[w0,w8,w3,w290,w343,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 459 [17569019759027161874,2300366526780917885,1962766986414960929,15588892671223891935,15242397730806813621,17614159474506993957,16073895407081486461,16073616604500455863,4619517529968213157,3464190463918043635,15255907875780063764,1352474858675514868,10943593306151317793,17713699361686978032,12763785946415721341,18110909149208670739,13745745489335778173,11284908907747221144,16193009914365938444,11511122645510763152,12808746143151548715,8898548576800391858,13249462001762874847,17947109565698798409,1908950335328594813,14468860398753943583,8399532269697815761,18209706776108967391,4313179592507505533,2291028146032992059,12738934850900897216,801838305961528816,6754269125846888971,13571279972629986235,15253911700070821363,16086360190110003941,2157337330470223793,14663149502750231803,17940966478351151583,5680099900143447165,4847014716696027950,17598884008581983518,5832373511943163728,17411161569756504900,2024946312920648541,15123047407707338719,13279759086808850239,8970123464468757636,5418984898928021727,8435246510359371,4358907469762781052,14402245600052640847,9075935523857437172,17358863028947410284,11276442579333577853,9075069274958317535,14402437382469132204,9075512672918470140,17807076738840207340,16139913676342660221,9076757716796821719,1158225407432400669,17570757793062875632,16083537745396649341,18180875530010572503,2273611861196668029,8212107888746959143,198956151]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w315,w0,w8,w3,w290,w94,w195],[w217,w0,w8,w3,w290,w94,w195],[w0,w8,w437,w290,w94,w195],[w289,w0,w8,w290,w94,w195],[w191,w0,w192,w8,w3,w13,w195],[w0,w8,w3,w613,w94,w195],[w316,w127,w0,w8,w3,w13,w94,w195],[w316,w0,w8,w3,w13,w94,w195],[w327,w191,w0,w8,w3,w13,w94,w195],[w191,w407,w0,w8,w3,w13,w94,w195],[w407,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 436 [9075896745840592863,14402305714006582189,14191090698542019071,15960177529402029090,9075817437978185540,16708351860156129276,16123715594120867312,3350110980100979952,14988788038056011743,15334759889582814420,5030826272432684532,17442759250630538291,14402308704802467453,18266035866798226934,4277714300531959775,16113455024773733981,6754974976747887335,16032243532578110267,9075835030021730788,5680238990312595246,4868305295944179534,4847032302895449140,3813737735719371582,17431321122195129156,16086433409561250941,8935174610687506919,16701735840528631748,16700531262862097472,16375090304488840689,11950039788697810531,17370969694554455546,8826480877352324989,6727694213176632287,17714177817637740305,17705257420896739197,1572066061100855165,9076395600451504095,6188260906142620991,3315741544601345838,5900030547570163717,8033846785507139160,6578664888682287589,7925706121109543323,12279268341250596863,16072956260239067542,7359075308135303671,13472482064663183282,15856676953810116543,13964527607044110047,16107988273997263793,1296183330227138705,10591020312159837404,13092491323812925663,9078277046132405721,16106963534899797487,6767588603541190535,1642791315995219679,16072588380045829855,13033318825099918198,12682330931395087822,10227933920133015072,12879086430843566848,2188130170795062738,14029483376890743007,3276]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w518,w0,w224,w8,w3,w13,w94,w195],[w0,w224,w8,w261,w3,w13,w94,w195],[w0,w8,w261,w3,w13,w94,w195],[w541,w0,w224,w8,w3,w13,w94,w195],[w541,w0,w8,w3,w13,w94,w195],[w327,w0,w224,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1540) (nx := stop_x_6) (decHints stop_P 157 [639400487355997404,16071409725374275475,2275782223255696136,2458385284050416119,140794523832489759,5619859149437678559,12002926782735392731,143993000583765926,144028185158349071,11605496938222099468,10227933925506524778,3418785209640549216,5512511630665912569,10230378843795359967,5759131701577244560,14487689196919744924,10838210099753361600,18013267734447127466,13965311600205881101,13312302471155617265,17993482520335523528,10229317256775457613,146857888]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20))))) ++ ((((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25))) ++ ((stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28)) ++ (stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31)))) ++ (((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36))) ++ ((stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)) ++ (stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25))) (LevelN_append (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36))) (LevelN_append (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)) (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 682 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w5,w76,w0,w3,w13,w94,w195],[w76,w0,w8,w3,w13,w220,w94,w195],[w0,w8,w3,w13,w220,w94,w195],[w190,w76,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 399 [14154563541984325866,7761666364272998593,18190027893380480559,14487695450805508903,11522733546405446385,12736073847723290521,10812564126582044129,10542881618112417273,3817263519529088831,2057058772163081055,16076474682929061004,12785533484674429504,1955703469984704246,16999112542259306350,11389574863336307103,796692072267099499,13713189228839576287,5693972688719831294,10352908771327806974,1799990607085561342,5921660366682648250,364226489039634287,13460895140339650283,14037033242973620408,364212675102503619,483779456039623147,1962792104521419980,12704900750247664619,18307020329619208910,12532301066936410085,13451139293925257871,17491746944671674550,1008331194342707172,16963899806081486597,13451385583409294252,13460734681383612894,16211496376335252174,16212501128465501966,14870618757932126059,11288828605734117625,18307103889635540495,16001267352638260493,15473136511938459082,7773492299029609178,14552866948791402063,16212887947549074674,18150909181987524539,16133299109483314767,17710866202369822800,14703893501501520967,16806657076888157449,12509060852466775488,11357958111427793791,5827529933245511865,16838282929919253654,6650683709083299312,15578759372865277579,63497092810]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w190,w0,w8,w3,w13,w94,w195],[w617,w76,w0,w8,w3,w13,w94,w195],[w617,w0,w8,w3,w13,w94,w195],[w76,w0,w8,w3,w13,w94,w349,w195],[w618,w76,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 457 [14509568812651579897,9200022930813731264,13343778020921614003,13527049368775817407,10792254166154939896,6894326897527779164,10060935545098169244,14467339774023979231,17710042445728235969,1048033094325394457,2057050517901434092,17920322442934099084,15470867119936914701,14899799520681315034,5827636525743863998,301160684695087366,2607011128239981248,63525645810756352,3312752891676081469,2450015569203869986,16107284459716405077,2164276836455978050,13903210209452513285,2360620857858727970,12817819537955037707,12879093318312403120,13804064051120026155,4820837467984898965,2441795916351284704,4477113797754217246,3104326515796455168,1010610839221211435,13349477498236238258,3137033051528812985,12167193064073267499,14473235354463826144,12015546693727825404,10127479251380263565,8142018702619716668,1021028266245033676,2003043882996845721,17946283765168720910,10574873229477265344,4435366930074668860,14828383511119978937,677387231737202820,13382743554291421919,11027393028137480345,12739782387741044208,10082658842792691896,60555]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w525,w76,w0,w8,w3,w13,w94,w195],[w525,w0,w8,w3,w13,w94,w195],[w76,w0,w8,w3,w13,w21,w94,w195],[w76,w8,w3,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 415 [17296652750060284112,6740834681227875,5971532510147743548,1016410332972101635,12984792570654872528,17334392360915634418,4991446274706572589,7290755842495476192,3310155411508728032,10749517850072965253,7089406885665878240,13988393759186936482,2355958801327991241,16288124701438348274,18096232049235079089,3312906785004839163,3346989458584120277,3460785424813940228,3084721920297525790,12402393365476755246,11224294889818517420,2237099321108138763,13388939303998916094,14684997096103722684,2665776316790058219,10860888967949122063,3110787710478163885,11600914267691613391,17201904357029277919,10055320720968969120,4336079085393362092,13362425388402401068,13865294270278007198,12804811096399482060,2665764561580306878,7755472403584126749,17826055515230038795,1346905335388987361,5737866000347756495,11600915067160694264,14896408844609236075,18355210532908166058,14433771415310831492,11502464727291633914,14928466268497154292,10446679400984287229,16978845540052498959,14964735033503046159,18018738853021144766,12876009235394030496,17974111874904894962,9579633315117210528,3135906186841356367]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w9,w76,w0,w8,w3,w13,w94,w195],[w9,w76,w8,w3,w13,w94,w195],[w76,w125,w0,w8,w3,w13,w94,w195],[w76,w125,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 391 [833371168928652441,3187501757237207529,13347835642621017132,13530432763491881185,13371908219236762804,8907202326659436720,6672465875762460942,4177890824507135807,11089601680648099513,3313911414050626955,12617992056167161078,11581462501690100435,14599163410975005338,12473894076737498101,176449156542280607,6980450897972811961,13338696490390123981,10426038568753887952,11085814326986117419,13313135041667194763,6644830308832495046,6695742737709001758,2057050517901417612,12811008873198575500,17054478040189237974,11352427785878211435,11991298698105318539,13992104888248107170,8481856043568501273,17294079857244354907,8277334897874437165,12699307269079189749,2589730178024145121,16514146966516503016,396406791604139410,17338964834173083328,196278416173858851,134877435077729008,4468346950817287687,1946038688969258415,9592106352295034848,279256517473862117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w76,w0,w8,w3,w13,w94,w522,w195],[w135,w76,w0,w8,w3,w13,w94,w195],[w331,w76,w0,w8,w3,w13,w94,w195],[w331,w76,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 372 [3110602178127613696,11172870365182030481,11212827336517203727,10570714179562950797,16100614225909637264,12015546693720800456,10127479251380263565,8142350755131305020,1021028266245033676,2003043882996845721,12009576928353569806,13905161445925986346,4364763740828321727,13347980549087272335,3696831872005673185,3310867996038736660,692318014363245541,16071535705083939855,10055144666725456498,14463519990118203840,748705883722976526,10321124548883308714,781005127627370509,17294899884576146384,142411765730459700,17705720900833678882,6846402848878172173,3163266352105070211,1005118173050081760,2164400734308529432,372406811499200517,16188752501498781189,16138418319460397761,1009281421979549826,3665920143930164063,5792001713607934646,108895142013886254,6363729073058874750,5959720270215184414,8058363934]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w76,w0,w192,w3,w13,w94,w195],[w76,w0,w8,w3,w13,w94,w123,w195],[w76,w0,w8,w3,w94,w123,w195],[w324,w76,w0,w8,w3,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 491 [14728578324978663658,17490489480396029702,194111407688703820,5971499105975984076,5201078032730022328,17835063112881242847,9995245733078337581,7124545050061286174,14235821248238530047,17645579990660120332,16116181777516653069,5628108294433999746,12720426680368144607,3313734661387718129,16072446357509491928,17297418941491167106,841535736967339350,3665853108755554059,7836838446356822744,16126434580249108238,13948456627623215250,17359052950959894012,796867821539379213,14964729484490081647,14702797523348437758,14825793427959907743,6822770014538936220,12749885092831694325,14749566736189808588,13038110908254425823,14107606157093571407,17401851975543085308,12514776616245610509,18074470717484085472,14750690999695797226,4403143624129068492,5264142546710360288,13980379467553983364,14324931084742478956,6592120820995914956,701634107568486325,17397318430579690255,14699829507979233549,6822776067255435468,17296083474481852174,14703338052015606960,17720239591531528206,10144583337340100842,10281530242270932940,6129060790295072429,822942315657809100,12514777333215505837,12504362759070863467,16189714250085420046,13576960834108635120,13982487931064648888,1005934026852584556,9286328937539664824,17297058481199430844,1004839738374254519,16094368636332671083,632771117975493504,13037927295204769800,1007309917727536373,5822116978376005064,204]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w126,w76,w0,w8,w3,w13,w94,w195],[w5,w0,w8,w366,w13,w94,w195],[w5,w0,w1,w8,w13,w94,w195],[w5,w0,w8,w3,w13,w264,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 438 [1009247358689153538,4324229744105152555,14991949912752310992,14174160362276914131,64786664217301179,14695559979603446562,12731022523000545483,16069108581355818498,12712254751226335106,5112182672747155542,18161965028574687775,10583328479864086347,10583239548356603385,16802364592050744827,18383480519697309496,3190503605257761293,2242278330529357582,3310324808959262658,4192280124481265434,17501586226032190175,3180089730412896241,2446051822024180783,17434217201002717919,18383608045635578924,3189378410550668321,2246243977658139336,11736215899620516351,2368877978792624071,17446929559496565247,17357945128919103521,10878338918423600962,3312858082734898575,14636639612821495722,16090493051790306811,1131516260252962722,881592875204080581,4346243088726752063,11474119567169157023,12822812050006513399,17560343273618387679,12889120911602436909,11181866896968068598,14497332652316209887,17565108581470302435,4370167063939660866,17566958010598935135,8787588509670849701,17567331444382474044,1115187243848252537,2268111957997156863,16118943486036356603,15208087768915639986,14645622396080307260,15208087765717814771,10583284258123504732,17988186137397428167,3310663260459687776,17343615816156781836,17650665628622335021,17663644821125205917,18162556219378753524,6655244866026659836,3312976266965707549,17730496884163927916,16077022037316227613,11253921293355305154,6656590480263651439,15696489318673296444,13164543716281298417,4412773498441489414,16779909399289115]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w8,w3,w13,w264,w94,w195],[w372,w5,w0,w8,w3,w13,w94,w195],[w372,w0,w8,w3,w13,w94,w195],[w323,w5,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 424 [7737465427668704860,13886482036774567709,4308869496796044453,18002594105363980091,14251094916225519456,1034819792532103413,18396956386114520522,1107028923915394144,14970182930907853270,17561240963895812345,17730480546616704096,2030544890555768160,17424944548074691947,18397041067021003764,949685831381220397,6989515931380610290,18155412781532581819,4320348489480470351,2297383172923157355,17565114830840212990,6714289543898221869,3310246933498060604,10173066167978024045,16072814817296854512,16985038793450182961,18206133545243697005,16099183591729898207,2119820056475062466,16986783894227047135,18354756592016780779,14973007212818952989,13678241090609730015,18224822073909256446,14894055840329506077,12816913448714837498,16348063546182907574,14330086652317000176,11312088558651441088,3310656727432748909,16347850201989340188,9092194677001795173,13541037633375710706,13814565219784682939,16127327395258224319,4295921632126555830,13177170627467075387,7741102460322913790,1129536734479719852,15481909598895130322,17789155665744672465,2119908907528581917,15471749084686836447,13177170627315283670,16068999107297739710,6862360219746307298,12686326651482402826,15262714646349480406,17357862953594056707,3310922940098599469,68362203687762861,17608864394806383136,17500740959288221922,16071112041566195714,356592889650611186,1598086926]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w323,w0,w8,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w94,w521,w195],[w543,w5,w0,w8,w3,w13,w94,w195],[w5,w0,w187,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 376 [11284932201757707554,16078425854966901186,2355578191200777714,12838551682117991198,17560066140187594687,16653787749318360877,2350648051677388866,16365555354759782430,2194505236363473443,10583262092292260834,14181451357656113035,3310425199391488788,13551220369287207951,1044724730073837797,3314016261448928271,14617735377946800319,18162832707902246829,1143000558509954077,1121710750613298348,17690666192369105932,4281758223383149504,15906978787940372283,17237988918156349,14109200249593269762,13429519530175165133,13674016769499317174,10229346027872043233,16108974406001418060,15853017288258408354,17996369675838218086,17994615554556451696,1080929037440307445,14989069783517754711,9358206314079912888,14343748463036756215,2878018921984691661,16104102657352852356,16069442144828257218,16072913175088926450,8043620017813869424,2323277981730475532,8133235192575835632,4463071354631006723,14988497086352449344,16071099478535183107,17329007319235560963,21566943293]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w187,w8,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w21,w94,w195],[w5,w8,w3,w13,w21,w94,w195],[w9,w5,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 443 [3593916417111663202,9047799786813488414,16303847649055072034,3009139165544751776,279135482021982732,12839676647062576684,3594149558679710651,16149941390032106208,3324750668486606962,16293588538610283133,13613210671289328240,13554478016154800863,15744335035336014687,12439136469492216273,1260776972647195098,1004557523299599327,12404319363263089591,2095862469378419947,7710512146072985451,2395338529926536974,8133255730335575019,2098111090743180987,4701193631130656235,16982140409291723487,5854103143028248799,3414078105399249503,18375776494786383348,994662660309872957,12807869776199905503,6911658729486070737,3310532737201209281,12814362578273397547,2098020746099995094,17382508841771442362,16942821838892503101,14319985266905542879,15757111299528896986,1129536734488144577,2119977904895609538,3241625527028509469,17595459556598595935,18118227505553554197,4464687768033955616,15120478492965038849,16077124352641250993,16937215623102663699,13741062022252687583,12830732390347223473,7740459579989423038,3187524524069811657,15914597240574786604,4465070475977544656,12800039092060183613,13033663321149927652,16073785972536497600,17806653379739171075,17710788662725823435,17311263832948931786,4463584764889390877,17503766703194717153,13961668407815173917,2158852279476011477,15471749077391089143,953]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w9,w5,w8,w3,w13,w94,w195],[w5,w125,w0,w8,w3,w13,w94,w195],[w5,w125,w8,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w94,w522,w195],[w135,w5,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 429 [11945175892196664287,3241515296048400988,2584816602305387695,1053001340478503682,17712501064698928411,18170386223253642355,2115578480408001711,17382508846066371435,16559579558238298173,15472087686470551217,11384039086080045521,4463584765322162655,7718443444177038146,1084258357148982635,5022321786637815820,7359337186451447572,11215966338169919922,16891522437929988,2119788471554221023,665755393916419328,1242417017652118079,5971898716301169631,579400706179587886,4251494826971243487,3350717636665085445,15194982612389507807,8205327968841499580,16086297946439589898,1946038689423292707,2186587642114617312,15730895385662280672,16085892356890615624,7908905558110652338,2452777203956702990,8140742918993926762,11887736915268406875,514500227945203920,15965787712065233116,15856766624941547000,15623172763981574879,3187665598778732792,1070855045783694396,14343748464597035835,1016648299151684077,13905617856252165596,17567911869303020604,4435443563844299685,11024879223697185756,3311001274799500788,12854998724653663371,13380653947285127417,16130772035763736729,16092981032644447011,17919888617182970273,14704000024280011037,242840688115149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w5,w331,w0,w8,w3,w13,w94,w195],[w5,w331,w8,w3,w13,w94,w195],[w274,w5,w0,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 436 [17296683938821349920,1461896225144455220,17500743708964668127,17705720900829056619,65865750217996061,13836235821227585008,16302464556658107891,63525645801319168,16721306173085531453,269956351721862065,3340584464473644830,16071107853978137055,3737803522606763811,750445294822034944,12334782032740551174,16850213125939003,2158038961244402399,4824132420890583223,9079876831925892320,137365277631322907,3692371160450009118,2163150597325017824,17596653407891561757,16070800823940770566,17812826268492494131,3457915661649412925,3737722363731705796,16095332574921208762,3314591943892050289,16121966572318227546,2129127240451405665,11470092050432204139,2004169961016081211,13834210314393083726,2119820146937812671,2013740100289569759,17776219924238294830,12786246128370400251,2120002720425751009,7998458282302446365,16072867039541971669,3310340003943140530,2156430368794680748,5705480944637174495,3737748468667461106,7411912185636322765,14973066050421076959,8055756143692146608,15497976060641480453,4463577558196239857,4463070795509275970,15862871947584200499,14935130424379432924,1004356453522077008,17427540435685874947,15900820349897458493,10308474629391322890,14106059495943474959,7713813494164028866,2097950709328762544,18286504207489783477,13957732619745431536,64074173]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w5,w0,w8,w3,w94,w123,w195],[w324,w5,w0,w8,w3,w94,w195],[w126,w5,w0,w8,w3,w13,w94,w195],[w9,w0,w8,w3,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 450 [9579434315149799648,17633943356955927263,14329363626479247344,15914715880640749677,8887211409706627279,18090849526633853135,17431447274288898070,14933615310670659824,9803756735944511312,17293876305589231368,22759949765181616,612736874830429967,18379151111321669391,5768580611779692557,7772329314814283996,7718357271261814027,130722161985527069,2097837367262911773,17356905310717701084,3312604251210805175,12889025008156494730,7910130526013672398,9286387513326321136,8887774363460263102,9208677249136361695,16718470914540365563,9286141905245045745,18338902935245807454,3521676580038912797,4565382302158630402,5958788990001221120,3298057442014469621,1009152740037996832,13847443684463796283,63525645813816579,16481129572180442429,12813251889529040368,16696474559288058368,1010618087469948400,17358295747771833736,6342526235549121309,1011902886326594304,4464549233083532793,11218713725893917028,15050884593454281185,3403025446394967991,13022441163301576592,9529038337703195076,1007882416735353803,17961445532535327901,1964659066345348866,12747350988282331889,13313973398113354492,16126065429479439860,16126120389674252752,1007890714851155523,2070732036414077853,71601]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w125,w0,w8,w3,w13,w21,w94,w195],[w331,w0,w8,w3,w13,w21,w94,w195],[w274,w0,w8,w3,w21,w94,w195],[w0,w38,w8,w3,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 385 [13858666411068223713,17371859241803232443,4463314668270724413,16072919820126695733,1230573125989349297,17776234623973777809,383895881741597469,10806042924107293407,3986775510463364596,7125135974727135711,12817063436692348694,12429704017756255670,5446327475981508524,16072139788237659918,1202655835732253523,17343562336620120843,1043580699576186173,1432088592397218271,3836487308966490386,16076075918545514977,17342849727711804755,5287063701184181565,17516255915718763487,1779449185103362845,7066820575768363999,16094538755240564321,1283771160516212913,4464302943380923359,16102125646156655446,9172507563548260451,16999869013187509744,7196503823959961274,13267037943412276410,17515589579085425899,4463314279378668295,16968380137776210245,5406569958972836731,12307040220106959947,1280779308364377323,14631768220114873260,12717967256251826092,18209373877789146612,7196694941810800669,13267037912091794975,1259620087777426299,16936748521532100331,12502342204709396459,12876548789602869099,13529325051196153342,4467202153558820020,16116917145641659687,8929454193034466163,10447995704230141710,17202285356509892331,4466095160640880112,17820652379799612247,17820621643003684669,8205443338509475728,15741170950378020533,16080994960475076282,17686163413532540019,757489189514016]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w38,w8,w3,w13,w94,w195],[w372,w0,w8,w3,w13,w21,w94,w195],[w0,w192,w8,w3,w13,w21,w94,w195],[w0,w8,w39,w13,w21,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 435 [16936749204779219691,8427311186913848236,13465400834314533135,13714550666776886774,6277453496349040894,1084370192246693867,12011319350940203465,15509828030757202923,13741299666369864370,13524889929933070591,16982207762393406974,16050471484695056363,12460242971947611834,16942821876386893803,17820580644211371180,1105385213406423952,9502504417806196978,7719441025992414896,16942821838892559211,4465494445349134123,17358195143256894231,2110004575275333693,4464619602274077311,17907402250883490152,3593606953064699965,4464951595527617719,3593849667291343780,16347810727412543959,14327879846023842497,16126127887353771738,2161028393368158150,16734806959791663987,17560589945157675805,8295066151455492413,17707937195109509997,16084955656202688829,3311997163461801107,1291384618779000703,18356482824738653151,845633618688699917,12731984644935226335,4465763092096343840,16079403039128281001,1931643879820229779,13598303373517122507,4463607164384968380,13472304934722464710,7812809308551965614,16083413440820886700,4890661491153252515,16072893938590937371,1962792555493069475,17609882758104685547,4464496456857435977,9083180888662981777,3335975719428742987,15016090903346828255,15050798511691890930,1005635098968980427,7439371253747486334,18051517182973015007,1151019297049393213,18113338006839439603,14683067190906523264,6898588822251103419,17499686041302725339,5459556770233941517,16203752697822175455,5425479977510243831,3527658878481456941,18145248284210618188,13112246861466767184,6881767227518684172,12991725404411]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w12,w0,w8,w13,w21,w94,w195],[w0,w8,w3,w21,w94,w123,w195],[w0,w8,w3,w13,w278,w21,w94,w195],[w0,w8,w3,w13,w278,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 353 [3312367498931715659,16096214703757184854,3335993311514376723,15088148497670034399,2182854033479168722,8349540934337061855,15961847555456945625,15984436011664798413,5425480949558014674,5434224021589541855,4463599528429477742,17357682066247046026,16128192775407377933,7124428724611445458,4465059407512595702,1012055324883464113,17851340804526568161,10015585419510143005,593906101465729867,926583599656726733,16260877517942570481,14631767659926502577,5492770816044212447,11808239534702807883,16725802457813880310,11808188348242033531,2683565803853406491,2160796629569969393,13655440798460398568,16113335074203415991,2180831911926955106,16086313270889877681,16076904949004235363,14817933129733242723,4544404968932064762,14176151023876105214,4463985617740448955,1203536285075895162,1202754830066492383,4475350833195924977,8880287011383754230,16077319316520034062,2159269498860998835,3319684255794362173,5625190642913184534,3030396850021871218,2166239314951674400,3594325642136264898,12757309950767706430,3151308282196586000,4269130064571]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w434,w0,w8,w3,w13,w21,w94,w195],[w434,w0,w8,w3,w13,w94,w195],[w190,w9,w0,w8,w3,w13,w94,w195],[w9,w0,w82,w8,w3,w13,w94,w195],[w0,w82,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 428 [12961268108810383585,12961093969143266243,6043574186762697669,13970107841724244252,16126206147927533503,2252889506233318754,4463363128196980526,16069006056653840135,17624264050426712739,16084786248202607165,16281706662377418961,945177446041992689,1004606697443817284,873744687823970589,1207178184749784098,13524925072800927506,2176330417804852011,16222776326777370593,17155305398719688193,13572882117262151954,17372962095418329931,14684990334900599613,14508334970747338985,16110143077025914001,10059147169018517683,15470121301608648927,16768530561962513082,17054475646459301568,11122866796140202891,14006014918865026908,4463583193184206799,14645129516552544100,14559567896345783965,14487618255156112139,2113382254964747253,11286266532587052395,12961093971559185353,800897512365751246,11370195144404874207,13964744062907911803,17710605408281941441,13164533824981158413,818711479392123350,14005946747838646876,14286507760394043343,16085515555287717557,9177432301933024195,14178422325521020357,14250479000128309705,7718357618911523008,4464821379965664762,15833453260363649660,6700225715880188857,7718341126483934238,2097951045859507804,1007082023320444779,13313730240881532362,15471749105624142294,62056913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w118,w9,w0,w8,w3,w13,w94,w195],[w118,w0,w8,w3,w13,w94,w195],[w9,w0,w8,w3,w13,w128,w94,w195],[w0,w8,w3,w13,w128,w94,w195],[w9,w125,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 384 [14538709856498357777,1849921654852203707,653527496115337675,1814415476315078128,1307134144841414978,14899814982465703449,13979915005188772289,2085484438573194272,3148785501905559841,8254554834713165746,1154942432230376494,627089977080275806,1676428966053494256,8918217161166657038,16079871521832820494,16216070376363332387,15870106613026853040,14114101991349076959,7812833794146039247,13567970454319909935,17405369458493674463,15266939630644051261,16072802472718843381,13318234586457446355,10021014721252946151,1252294463882214913,4820890173523931403,2423502439490392544,2360482208884326881,2421846717418291868,1355338368438645217,12839676857029800203,2513567123087502267,797337661963547361,1820356039010158865,6590377705660802574,12483407918103873977,14114027295396809660,1043600025117045018,5627562280080948409,1279531122283819241,62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w9,w331,w0,w8,w3,w13,w94,w195],[w9,w0,w192,w8,w3,w13,w94,w195],[w9,w0,w8,w3,w94,w123,w195],[w523,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 405 [3694011481935442657,12782928925768826356,13627318215358881273,17709782055154226331,17358206481970543933,4463266108643532093,1804548245167141357,13627312925555417035,17433783795317722059,12474392493986776125,7837092371547017695,2160551202378231660,16252151922560012717,16081859428506083984,16095370240273126371,11646128983232360371,4890693911101352540,4404816470230830619,10652097172218977181,11016894846776828895,17938646205227197407,1568874943349585453,18005342791292109791,845633618688712461,12731989386579403743,17356607413000279488,14042533760378649785,11357812134504744389,16072796481549229841,16069985880474450611,5425027615461077443,1591567138551881502,15266945546327675871,12614010521326374678,13542570144546118523,1099147083287034300,11033243097030082036,16419946230330641227,13827140604722626064,17356815220987525052,16074489786057432571,16695986742936608227,13766937502629821616,1216179410481150843,2741014344193112878,43920858481213454,68643670574763020,12686552338096202251,3310422781584935867,377725899048607748,2314636835092616159,224623426073483088,16150471359782444846,8324094680102076531,168171657760735797,32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w125,w0,w8,w3,w13,w124,w94,w195],[w125,w0,w8,w3,w124,w94,w195],[w0,w8,w3,w13,w124,w94,w195],[w0,w8,w3,w124,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 353 [1300998383940411617,8224685483914636818,16073353675198833103,92079569269526867,16376268240415088656,4712479409377776148,63664023030684487,12745522168476074210,134951729806921248,1013683610825473542,16159732546409919455,2176417327321583909,8390876125586465042,6554271135098278430,4842656294133554944,16261440460449247457,4464440568362086752,315284909634581567,16073733264703021315,17938927621169346291,65021071297875773,17572777744672165392,17572936004293898441,14948397269938739658,1014486495304749361,13814230965386522891,2284657323302959999,2584785291725541182,18155100002599452150,8200901131850818877,933334751847128564,1040337153517548511,18392123926353146880,3589214284694167826,8601908222635346706,73569288655]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w624,w125,w0,w8,w3,w94,w195],[w331,w125,w0,w8,w3,w13,w195],[w125,w0,w8,w3,w13,w522,w195],[w274,w125,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 305 [2873685153205252625,2644258455259324430,8874263566638780947,2585380869250992930,32334567098565351,16625898271511818721,2370668157735108128,2590659548111839278,1288942096173097490,80506440859735007,1433010207615803408,17302875887957905777,16073712323579223869,5617677920033969395,8480941439360283152,16377098010650599903,16275828301269033281,217402164856808884,4040707836633569,6572407581713523169,280980273354826207,5616838516119232290,351159962350514240,16214140913136315893,17705720900828008032,4116576175091229,1156084023429362655,914512958218171359,9384921136005910043,7934767506919865840,4473622885979717896]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w192,w8,w3,w13,w522,w195],[w0,w350,w8,w3,w13,w94,w195],[w0,w350,w3,w13,w94,w195],[w0,w532,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 339 [8092394606245521906,2176520156662528210,6589036432816750100,3801616874788068110,17739142391460351026,17823881418415744704,1036919733150318109,4040707843466858,6572970531666944481,12165320241456756495,10162020222066789773,13972502365349664976,6589036432779001364,886099091503684366,3319347591755106760,1106754779321116171,15928662041682492343,15050898907910175739,43799451128646670,2189278892185882203,11200722434192891803,351117991243289830,17208499696382638297,1005914274100286657,17639984974277794765,16581713756524899597,13500590797350091185,17992415003345477531,7619194327333068045,17009990377947849038,13906006244167782304,5617086314571753548,11172968609867216560,9928198899337126367,11964707484264582300,13527704268451848934,18157280174255355323,4472265873729581132,6598087870132106214,16275898133133721691,4473172411540682169,998]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w135,w331,w0,w8,w3,w13,w195],[w394,w0,w8,w3,w13,w94,w195],[w331,w0,w8,w569,w13,w94,w195],[w331,w571,w0,w8,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 362 [7090372590468128614,5340693350771384110,2659063378642624870,351055166200553504,16094493848109969694,12046559310666738913,2176578091389017856,13095590165917416980,698586820301954553,16275898131760080304,721668016913210173,13878968976520381958,5874750768286729,12686552338096202251,17501265207429368763,17893891121377234477,17687171891903315261,3315247469295626013,6284863440540614663,3121030688502837283,10511157439238395255,2450206690722258428,5616574633870041283,2521204509396558385,4472039047547461111,14789250889987322339,4820871425070869807,16357200153546728928,4705683421620543009,3738674757146800866,16285264745996231324,13555313799519620593,13889704947624645855,136041427202346016,4468664995250627374,3530210640431805199,2162904791969034978,5616586900493173218,16316790070393889409,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w331,w0,w8,w3,w13,w258,w94,w195],[w331,w0,w8,w3,w258,w94,w195],[w0,w8,w3,w13,w258,w94,w195],[w0,w8,w3,w258,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 385 [2455833103204098273,3319735727018008370,2159232122867552779,2221365010745065696,16145406068813619553,1305535037372891425,2369334642913386803,2387160765089018081,3319735079658697844,1503975647312216290,2355630413150625315,1009333471726597966,1504181650858304318,4820856031905976874,3460785424800294368,5616309668760592926,8147608161346786961,16069115247395279138,17357228329802792227,1202708959814862141,5128745946584255254,16073362532777984479,942624243356605204,16076161909507837434,16212974532818771732,3514105342517657904,3240126634677887388,12745541956631863571,18157352741927717648,16283692147219069879,589398220583276018,4842534248493866752,2166796904595447569,3480721620487436098,16077888387848228336,16645394667490317092,134899155217891328,4758915784232466238,16073668320611402207,1176298791392]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w331,w621,w0,w8,w3,w94,w195],[w274,w331,w0,w8,w3,w13,w94,w195],[w331,w0,w192,w8,w3,w13,w195],[w104,w331,w0,w8,w3,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 351 [1017829050165293345,16082957567479455264,2861951993253074708,16240383647340503675,4820872581267799557,2378026910154363360,17446963797938811361,514781870734463565,9389441857072665823,4842514819401310943,8481855993647599632,16068862478890688347,13839081228636039666,1951429798563028467,12686106941672435889,15365702426869894332,1157582204999622913,1154328955227861249,16577818514654433624,16330794293074202144,2464117704087249429,684268057004056097,6043568892381594335,16289067052889357823,2171054782015480114,5616235095491878439,4481419248143303074,2765296347147998993,5647518219475354854,1157706716684102146,5035059576866874591,17993487291277775923,410636935797677853,279563317781667344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w331,w0,w8,w3,w13,w123,w195],[w126,w331,w0,w8,w3,w13,w195],[w190,w274,w0,w8,w3,w13,w94,w195],[w274,w0,w263,w8,w3,w13,w94,w195],[w0,w263,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 468 [1503923046612672742,1735257163381469985,6967263106394091787,8867902082366973151,9430355040953923506,3693853152299053058,16625308576841145876,16112572220923296177,1955933458399248913,16550739290259410422,11664151927170600960,16094512745685921380,16101466247112569105,797718436578946624,1036356929194352929,4476628748439986913,2860034300488847537,3346703517948584571,2166239314946629124,17424938458287051747,2115622334960182093,13741666496408144700,1016499659464511758,16092291641418141919,5616328344624559668,2025648325395085603,17488242840258239628,1006753875676140365,7281756304536734533,16117598281146818396,13100778761715840336,1034881569635288518,5827505145659085023,5827494553060593141,7155644990397681141,18434042254700524767,3809943018176187949,14482591110190310141,3809924308944813199,6049811988660083678,4595674913449442335,16283948485546810869,7151151193828228639,9940961564233589727,16280719850208493087,5425496194231169258,12735650944077728572,16072814167667511552,7061116209562696817,2234997068929300767,2159791941907091966,7059567325459333063,16077284618723382815,17951227160364708066,9207887132624822241,351247725064315388,13976146847500852181,2289831874715055423,856240909058175166,17999919714241924223,16283487865745116359,15473561573910110714,13979091051160592235,17672049904651580735,2274878700123834141,10519880491478258174,18311515130549108255,2257427251131391889,17524033679291027961,17672064446876122977,6049811776833308445,9941167605693535775,2261365699634405309,13673486865267643382,189]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w372,w274,w0,w8,w3,w13,w94,w195],[w274,w275,w0,w8,w3,w13,w94,w195],[w275,w0,w8,w3,w13,w94,w195],[w574,w274,w0,w8,w3,w13,w94,w195],[w574,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 458 [2288758753614443743,4962752032060755454,7052422011706991798,10686461770299887095,14678442781451350241,18211633517514595307,16140107200807768909,5619723637890085090,12424865108082781156,382229496730017708,13272635240031841259,16941955886974443006,12424282473766597087,13743524478197918636,15228042442656578254,3810012246771676849,5616164185632137725,4962918745795518419,17924821059924603902,16090602003720712034,17921616819483755860,2543953805132433437,12731780663165782876,6115622535977366464,1056708788844622791,1015655032738066527,7348953565643756767,11744469394554555931,9456989874251758127,429922098966062047,1737809471824326751,17527837084242672175,7348237844159116621,14217290486697031215,11499049752347275359,18057924834130367936,16076738585385000866,6115638277913038164,12295665012639318222,16090562170985856937,7268535255518572372,13141376150299533089,13812682854267329467,18027797361702088607,6886506429909275453,3742596364027444720,17922517055690346591,2025647898900347237,3414566548930772876,17739576635473415674,18356927950341532834,10096098518895463522,7347818232425712668,17527805575383170844,3744946170169675013,1246912754897120492,1015109675049606918,14632389738523571376,17885166086572270000,1244486630805332813,1041829118251909940,4465939013434827999,1157575071058891158,16072823570883215390,13983142913573267812,12750008356186528800,3148785501905559841,8245547634921553842,1154942432230376494,4262716254]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w274,w0,w8,w3,w13,w560,w94,w195],[w0,w8,w3,w13,w560,w94,w195],[w274,w0,w192,w3,w13,w94,w195],[w274,w0,w8,w3,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 383 [17317712703224624351,436304094723921229,6585633808313344289,16069307730572336900,7268617387636554852,11581581558054654094,22519232484806817,339847907358584907,1270209758416123265,16262721524519171295,2175766454619327232,8421486614048285153,1288103053837341218,2166823029720550190,3008980840685269728,2166822691936453276,797332446089253859,13527444367726141857,17370997426616413106,6115611551805186893,6967371422489726450,1096688979307225355,17748107107076476589,17542891655745461787,18010703074336655181,16268758809706465488,270742841744051701,7443870789126326460,13969988039429107937,1288508613657845267,16262809545468075806,17385265897382666006,16122374239157175373,17428664524534053972,7052998695106530120,7019456025239426582,13236975938518622625,11226288726293854133,14068676853003913999,16253242517044654559,14665776417119292914,13315488219525230459,16246539881213396148,12747351316030427557,8897927718943318284,16247630730694013743,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w192,w8,w197,w3,w13,w94,w195],[w0,w8,w197,w3,w13,w94,w195],[w344,w0,w192,w8,w3,w13,w94,w195],[w344,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 472 [5201078000674533602,10655291464510615024,4748779900578446834,2531915860986950146,1221086229939310066,17807920083241825503,11576123335858620685,504418689795092528,11666379094049624547,4675219363662456461,9574423511820352829,10184941103999304224,3750971723940856543,4124718451146159134,15141400525795681247,8579206723420721912,7567418915292241735,14991973299016600992,2306410859180428552,14095194552135479301,16075684566057028681,1221466017936309139,18107327664440058379,10439145713768820983,16087477045467004856,5618573839387015312,9574416614937931592,17808483034711777093,10902636528977015408,4819813264435501266,18020278557683347779,16264536380177539149,16327604671038176576,3675104619010731504,6939469362306061279,17447828002315333858,5617345706707613773,13970010102689817240,8070699045311415050,2501835297605415728,5098349699150307956,5315264182416700172,9574384049150854367,814410727903743486,13903290890830433698,13509597923616208042,54318056182914548,10655398100836875279,2471823351696932340,4810493056296214349,12402337744023961847,2306419217933468420,2536146938106900485,17641228727426489844,8418402058734780701,21799746312388855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w192,w8,w3,w13,w290,w94,w195],[w0,w192,w8,w3,w290,w94,w195],[w0,w8,w3,w13,w290,w94,w195],[w0,w8,w3,w290,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 390 [9430299596378557938,16076693843780432138,5617365184726036628,2369230069593219353,2535370601840959777,17365897837128310642,1016231774262486861,1505121678572679170,1661285164339105298,4412765269779392270,16072820489138059035,9430258517788273524,10727338252167224843,5616311531639229939,3522393338398515584,3672489923457396962,2162605281914089954,3460785425333944801,12750011478481968692,1301859044501381478,1014492213532471537,5616301975333802975,10655386211341098857,12199677324674289147,17819939841544787167,1013363018091677490,1879718576502017808,4697501801705899294,5315106043962901521,4747247939355263756,16222268442382418399,11604387219950985594,3421530634806107636,49807747810311091,10727549358438566671,4760623273107672575,17307416664031572727,65021072094859440,2568423102788984640,2536361376190775825,17833060314133500081,4598080562]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w540,w0,w192,w8,w3,w94,w195],[w0,w192,w8,w3,w13,w123,w195],[w0,w192,w8,w3,w123,w195],[w126,w0,w192,w8,w3,w13,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 324 [16240374629239038945,2991761434513182245,8227533236411875074,3624030667275113518,2860484482128617761,16151000092186033330,16078942751883853938,16080811514005421940,12749705400835701490,1271104771410053903,13016774213298414559,7260048457664230841,2427705228988133902,3412363714212072209,16358283369386813363,17415685501301612800,700906134337320781,6995237072332187056,3688266901972032318,4497321284361655830,18090726077848112626,4842690091665123373,16112572366277161446,2789969189627913408,16358283369381048155,6917781571880871424,3688266901972032318,11649135541208617958,1289786625115426993,3310161280423109182,7218832464409649400,12731923678612283918,224619400936492576,1433022160622715873,62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w0,w625,w8,w3,w13,w94,w195],[w626,w0,w8,w3,w13,w94,w195],[w127,w0,w8,w3,w13,w94,w195],[w191,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 381 [7053002639717302502,5777548455813290814,13878968976830144736,11593966583188360201,13478072674688198310,136829900819266304,13302259330104449838,497170660546270645,11243729102714833410,16238377103937704128,434217663672135857,13812552910837055739,5648043126519774735,433154372526258608,1154525555679420702,7617094793477350942,2236369239288308030,5510802815764638113,797353504994499596,6967597612950044145,11199202543920679710,13095266706666773499,15850977419266488763,5486578352479244575,7125145676305189148,6557836948625133390,1495689602061688731,6557836948624500254,12818966448288275214,12691670808369700345,17916690882801778281,17988748715050787645,17996613767375137357,16073541736468319501,12746888019111252004,13816974248413367136,13527665450438866367,6727631472325295003,15050832335676326879,17167144404063686128,16094628385572929009,6723025480711519936,1762278674498900191,1005914265511153142,2168695287190543244,16094558831462953446,6714413913521897152,102]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w224,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 682) (nx := stop_x_7) (decHints stop_P 109 [18204920824257553631,16139297970718759501,7578989793589981364,1246521059842920192,238113425213531103,1007035791976651675,14540043473836369546,2169344254400925892,13815278256469535338,11221663758386073077,10020232986243932383,12963099223972225247,16213059107902828553,17705260511162736225,280980281951484429]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15)))) ++ ((((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19)) ++ ((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ stop_d_8_23))) ++ (((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)) ++ ((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 135 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w76,w0,w8,w3,w13,w94,w195],[w5,w0,w8,w3,w13,w94,w195],[w0,w8,w3,w13,w21,w94,w195],[w9,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 135) (nx := stop_x_8) (decHints stop_P 410 [13942877097413767658,17346406496067131385,17346421211285581718,2879707775741362019,13527601282720841359,16932404112215096241,15965012292438804212,18073156389134375418,5738978179518975958,3888553524769120691,15632416351474267882,1952307754513043373,8022875565549502687,15280134876601711313,11848722874101624347,17999132337114237535,868106409045105730,17663925986708622109,2512829323611414006,13992106315084914537,13482576321751808795,11848882382650269467,17427346291640917806,17427417599827959595,16130192370090360761,17431943279726933554,18059919297168468546,3433418776424755109,1996235866593273332,9159488178751479070,4674576000965405173,16081226989413833211,16193641662138154530,11465636469864646129,16126118599046184113,2165082754506946768,12589477425218368399,3759937155291562719,16695495689400740625,14654464745702030512,14654603558629158384,1972467047174096048,16103600738348610737,795947396709005008,1590508835747967151,10164057774130212342,13173274632578137083,12760862806211607483,6675968726928322784,886661530068987386,12737552897115135051,7024487606977807856,18143618810841849697,13526486420664934267,864603150265224700,13033663242840267868,13573583243634930868,3831984807255863776,1007882395528952779,16192064315688279870,6664143669911956977,16203703018452618875,8897773718595744020,827801073400078559,75079207790]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w125,w0,w8,w3,w13,w94,w195],[w0,w8,w3,w13,w94,w522,w195],[w135,w0,w8,w3,w13,w94,w195],[w331,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 135) (nx := stop_x_8) (decHints stop_P 440 [5971502806664683750,797352209527540774,10086183960438503631,11309113757897161714,13488313834882925023,18428646120360751803,3694006924690477014,5971598443229978388,8287150481280732781,5971492743384407540,3530837982143996446,16101283590174040596,2598982572149125889,14744659343709725286,16096957210202545652,6600991732672654674,10384730853949833695,17734635251484822860,16620179240577590956,11172968388238223008,877754296708489613,10384730892073200070,7011657908888755035,1107433477532345867,7761597421380636263,11594007195958624182,7622841963255756454,1036215724274378396,13505094299832935947,18162947968896596838,4473413500418346055,12690569502981354214,13903962258018078299,13380728984766030303,134996999814520309,6611317211248598556,7197102303344713563,5056962537872749166,11252746993566429378,3310340391423061491,1274287587891576694,3467201956147150543,13487079938135654322,3817451577816456695,17384796587158249216,17358734377266372377,1287827115071719067,16078350045292802112,16645395371328433506,17754493610709159936,2159247399665682973,12614836501272204272,3332909354038948115,107888863]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w274,w0,w8,w3,w13,w94,w195],[w0,w192,w8,w3,w13,w94,w195],[w104,w0,w8,w3,w13,w94,w195],[w0,w8,w3,w13,w94,w123,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 135) (nx := stop_x_8) (decHints stop_P 388 [3976100621234404031,5257234446271410911,13386018362838982842,6552994797066254788,8277432454086161119,12807036337223872954,17504079960038306235,8511227927808040779,16514120256513313547,12258220812114517777,14933550104705375738,7052388576932884143,2169514691094950167,1360569638694357771,18407020204547631090,4749668106433071149,2397372899466875955,17501477859286756598,11252739600980511245,2895235679859183811,9740707960894751455,12803991073770188273,17418711403651510719,17503857787048495629,4835354948334185212,2169338700514879009,1614402887444782945,17430740470324560607,7668126230820329517,13890906402422810124,1949672370332896096,1998221352780897275,16234500617277521846,2158035379282718305,2169223981816015375,16581720629765583334,12751220407633255189,5497570562126248719,795867132359282187,16625088563153597158,13239070936324099058,814108419429109244,17729276903417384718,16620209166717708333,18208308084063587232,13024609824897108912,14311420119600750768,8915453791433038944,821309608254562171,13381004513865938443,8052350262228967648,17277508085435]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w0,w8,w3,w94,w123,w195],[w324,w0,w8,w3,w94,w195],[w126,w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 135) (nx := stop_x_8) (decHints stop_P 192 [16090246542592635247,13381855083404064160,14672973444323872245,9430366944707457268,12746799994977869415,6609610769302991097,11412368544061513563,18122457360683687435,2190091599214903223,2160803954913409995,13596901965363366923,2191986153743955959,18022833652122116043,1274252714721928907,868660477510737678,13117684651925445057,1995582522036785376,5426449425104879537,12947591737758495819,207107837832067004,9430275801465178948,14631767512534029928,4624630231231226032,6980786899457637243,1802860142620171]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w13,w94,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 57 [908772802708546671,7205248181200383755,11244638547777814143,10349975272234728092,11244533944912100270,2214640424978258956,864602115374948107,1079894604731]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18372147122920663671
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 17) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130311__k13

theorem PEqualNP.Outside.V_meta_130311__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18372147122920663671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18372147122920663671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130311__k13.upper, PEqualNP.Outside.V_meta_130311__k13.lower⟩
