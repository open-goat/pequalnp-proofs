import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129120__k13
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
def w6 : Nat := 16204198715729174752
def w7 : Nat := 15914838024376868060
def w8 : Nat := 2459565876494606882
def w9 : Nat := 11574427654092267680
def w10 : Nat := 5787213827046133840
def w11 : Nat := 5497853135693827148
def w12 : Nat := 9838263505978427528
def w13 : Nat := 4919131752989213764
def w14 : Nat := 14954993707731570570
def w15 : Nat := 8444378152304670000
def w16 : Nat := 18422818335611355050
def w17 : Nat := 6124988953138320640
def w18 : Nat := 3472328296227680304
def w19 : Nat := 18374966859414961920
def w20 : Nat := 1157442765409226768
def w21 : Nat := 15046755950319947984
def w22 : Nat := 17072280789786094828
def w23 : Nat := 13455272147882261178
def w24 : Nat := 18388477864458649392
def w25 : Nat := 14916149568230969088
def w26 : Nat := 18085043209519168250
def w27 : Nat := 18229723555195321596
def w28 : Nat := 868082074056920076
def w29 : Nat := 18429010879589711808
def w30 : Nat := 13889313184910721216
def w31 : Nat := 3684563667122271010
def w32 : Nat := 18446612720724707464
def w33 : Nat := 2170205185142300190
def w34 : Nat := 18446462603027742720
def w35 : Nat := 18446687487515413640
def w36 : Nat := 15929474946507529488
def w37 : Nat := 18446639212082995360
def w38 : Nat := 88304527626320
def w39 : Nat := 18446723101384240364
def w40 : Nat := 18446743665687658400
def w41 : Nat := 6147507294877799760
def w42 : Nat := 104797202046800
def w43 : Nat := 12320347724212513530
def w44 : Nat := 18446639555680379120
def w45 : Nat := 8589058497980823346
def w46 : Nat := 18446652457762139308
def w47 : Nat := 228191612489610
def w48 : Nat := 3490342969619263600
def w49 : Nat := 18446591452046652720
def w50 : Nat := 128849018910000
def w51 : Nat := 18446727516610621680
def w52 : Nat := 264913582878960
def w53 : Nat := 6129492621486216464
def w54 : Nat := 9982943851654580874
def w55 : Nat := 280581623578416
def w56 : Nat := 18446515585744318512
def w57 : Nat := 11592442327483850976
def w58 : Nat := 8102099357864587376
def w59 : Nat := 7378697629483820646
def w60 : Nat := 8246779703540740722
def w61 : Nat := 15625477333024561368
def w62 : Nat := 8584554829632927522
def w63 : Nat := 18384537154654240546
def w64 : Nat := 5642533481369980494
def w65 : Nat := 18420003542893920160
def w66 : Nat := 3617008641903833650
def w67 : Nat := 16493559407081481444
def w68 : Nat := 18377781652132396810
def w69 : Nat := 14738254668489084040
def w70 : Nat := 12153149036796881064
def w71 : Nat := 6076574518398440532
def w72 : Nat := 18374403900871474942
def w73 : Nat := 18378907569219370766
def w74 : Nat := 1012762419733073422
def w75 : Nat := 18379470527762857744
def w76 : Nat := 17213020425657839328
def w77 : Nat := 1229501458975559952
def w78 : Nat := 18446497924838793248
def w79 : Nat := 15924971278159633664
def w80 : Nat := 15983518966682279376
def w81 : Nat := 3688504376926679856
def w82 : Nat := 14770906264011328764
def w83 : Nat := 12731870419501494448
def w84 : Nat := 6845575888801652480
def w85 : Nat := 18442521884633399280
def w86 : Nat := 67555025218437360
def w87 : Nat := 83889301245004
def w88 : Nat := 104453604663040
def w89 : Nat := 6510615555426900570
def w90 : Nat := 6848390681519087370
def w91 : Nat := 14612714913291487946
def w92 : Nat := 14772032181098302720
def w93 : Nat := 14902075604643794638
def w94 : Nat := 18446617135951088780
def w95 : Nat := 12442509728149187756
def w96 : Nat := 16927600444109941482
def w97 : Nat := 17197820544983690922
def w98 : Nat := 13522827173100698538
def w99 : Nat := 18446648042535757992
def w100 : Nat := 18427322003959250874
def w101 : Nat := 4972049856076989696
def w102 : Nat := 17216398176918761196
def w103 : Nat := 15986896717943201244
def w104 : Nat := 13527330841448594362
def w105 : Nat := 2464069544842502706
def w106 : Nat := 17207953798766456526
def w107 : Nat := 4923635421337109588
def w108 : Nat := 17940362863843014904
def w109 : Nat := 18413248040372076424
def w110 : Nat := 47851476196393130
def w111 : Nat := 18441958926089912302
def w112 : Nat := 66992066674950382
def w113 : Nat := 2314885530818453536
def w114 : Nat := 10127624197330734220
def w115 : Nat := 14766965554206919918
def w116 : Nat := 3038287259199220266
def w117 : Nat := 12587190073825341102
def w118 : Nat := 11719107999768421026
def w119 : Nat := 18378344610675883788
def w120 : Nat := 18446475848706886668
def w121 : Nat := 12316969972951591662
def w122 : Nat := 12259548201515919906
def w123 : Nat := 12295014589755599520
def w124 : Nat := 12252792698994076170
def w125 : Nat := 18432388630850633676
def w126 : Nat := 57421771435671756
def w127 : Nat := 14468034567615334600
def w128 : Nat := 70369817935872250
def w129 : Nat := 3684000708578784032
def w130 : Nat := 6148820867675914240
def w131 : Nat := 3467824627879784480
def w132 : Nat := 6193857894752256240
def w133 : Nat := 16932104112457837306
def w134 : Nat := 18433514547937607632
def w135 : Nat := 4552857749354905600
def w136 : Nat := 17316604797659443280
def w137 : Nat := 18446650250148948650
def w138 : Nat := 12321754755499010730
def w139 : Nat := 68962400102318320
def w140 : Nat := 1238771578950451248
def w141 : Nat := 49258851080274090
def w142 : Nat := 3684826450401370658
def w143 : Nat := 6872211557990727680
def w144 : Nat := 45036683478958240
def w145 : Nat := 3539883321446117664
def w146 : Nat := 18424121213940900000
def w147 : Nat := 3683979817857851424
def w148 : Nat := 1166450102105018416
def w149 : Nat := 1167013060648505394
def w150 : Nat := 5832250510525092080
def w151 : Nat := 5835065303242526970
def w152 : Nat := 6196671613727866880
def w153 : Nat := 17339123139398922400
def w154 : Nat := 18037191733322775120
def w155 : Nat := 18398611856975790080
def w156 : Nat := 18062524867779689130
def w157 : Nat := 12632789715847786320
def w158 : Nat := 18397485201154441040
def w159 : Nat := 14761898927315537116
def w160 : Nat := 18423944604885647360
def w161 : Nat := 18378908608601456640
def w162 : Nat := 12610271374108307200
def w163 : Nat := 18446462946625126480
def w164 : Nat := 5836383643454341120
def w165 : Nat := 12249977906276641280
def w166 : Nat := 18379095568527895050
def w167 : Nat := 3544667365259161648
def w168 : Nat := 16131612394020339712
def w169 : Nat := 13450768479534365354
def w170 : Nat := 9991951188350372522
def w171 : Nat := 12302333050820930234
def w172 : Nat := 12288822045777242762
def w173 : Nat := 18432951804142485504
def w174 : Nat := 13455254486976735914
def w175 : Nat := 9982979173465631402
def w176 : Nat := 5836471947981967440
def w177 : Nat := 5764695828904038480
def w178 : Nat := 12249978636421081770
def w179 : Nat := 14761916519501585628
def w180 : Nat := 1234568085866942754
def w181 : Nat := 6172840429334713770
def w182 : Nat := 1239334468774461474
def w183 : Nat := 6196672343872307370
def w184 : Nat := 13893816853258617040
def w185 : Nat := 1083695196212432650
def w186 : Nat := 1128731879691390890
def w187 : Nat := 18375529817958448898
def w188 : Nat := 18446674602613522640
def w189 : Nat := 18446463633819894000
def w190 : Nat := 1106213537951911770
def w191 : Nat := 17364456273855836410
def w192 : Nat := 3472891254771167282
def w193 : Nat := 18446463333172183210
def w194 : Nat := 18374686483949813760
def w195 : Nat := 71776119077928960
def w196 : Nat := 6849704597914585610
def w197 : Nat := 18433139313824737930
def w198 : Nat := 3612504973555937826
def w199 : Nat := 6157828273091182640
def w200 : Nat := 4955086315801804992
def w201 : Nat := 18442146650520529578
def w202 : Nat := 18424132252006853290
def w203 : Nat := 3467807035693735968
def w204 : Nat := 17316428875798958160
def w205 : Nat := 5832249823330324560
def w206 : Nat := 18062525211377072890
def w207 : Nat := 12275311040733555290
def w208 : Nat := 18401426950340935760
def w209 : Nat := 18423945292080414880
def w210 : Nat := 6148821211273298000
def w211 : Nat := 18422724877122972330
def w212 : Nat := 13893834445444665552
def w213 : Nat := 3612505042275414578
def w214 : Nat := 17294086455919964160
def w215 : Nat := 17699416607230588320
def w216 : Nat := 6872222596056680970
def w217 : Nat := 18419899089289257120
def w218 : Nat := 11601167776886005920
def w219 : Nat := 17294087486712115440
def w220 : Nat := 17207390840222969548
def w221 : Nat := 11596945995831746800
def w222 : Nat := 11574515958619894000
def w223 : Nat := 18017488184300730890
def w224 : Nat := 18376093858833694720
def w225 : Nat := 5764695485306654720
def w226 : Nat := 22518341739479120
def w227 : Nat := 17279449533789302732
def w228 : Nat := 5787125522518507520
def w229 : Nat := 12659337080509235200
def w230 : Nat := 12297641735351828480
def w231 : Nat := 17723336826295808240
def w232 : Nat := 3458817291183992832
def w233 : Nat := 13511005043687472
def w234 : Nat := 3472275313511104512
def w235 : Nat := 768438411859724970
def w236 : Nat := 12655308057587265440
def w237 : Nat := 18397292786619535440
def w238 : Nat := 22606302669721680
def w239 : Nat := 67818908009165040
def w240 : Nat := 4503668347895824
def w241 : Nat := 9570295239278626
def w242 : Nat := 18445336677350834170
def w243 : Nat := 17578380520380888050
def w244 : Nat := 216739039242486530
def w245 : Nat := 3689067335470166834
def w246 : Nat := 14974134298210127822
def w247 : Nat := 9007336695791648
def w248 : Nat := 3463320959531888656
def w249 : Nat := 18422537960146206890
def w250 : Nat := 2319389199166349360
def w251 : Nat := 6192543978356758000
def w252 : Nat := 5787390436101386480
def w253 : Nat := 1157478087220277296
def w254 : Nat := 2314903191723978800
def w255 : Nat := 18383974196110753568
def w256 : Nat := 18446462809186172976
def w257 : Nat := 13563781601833008
def w258 : Nat := 48038393173158570
def w259 : Nat := 3458817497342423088
def w260 : Nat := 18446650593746332410
def w261 : Nat := 6126302869533818880
def w262 : Nat := 3684544975424594466
def w263 : Nat := 17339035178468679840
def w264 : Nat := 12320435685142756090
def w265 : Nat := 11596945652234363040
def w266 : Nat := 17654379923751630080
def w267 : Nat := 17723071912712929280
def w268 : Nat := 18082228416801733360
def w269 : Nat := 12658122850304700330
def w270 : Nat := 11577242446809702570
def w271 : Nat := 14973571339666640844
def w272 : Nat := 17365598692207165440
def w273 : Nat := 12659524727630441130
def w274 : Nat := 11574438692158220970
def w275 : Nat := 14974412466062085324
def w276 : Nat := 1080880403494997760
def w277 : Nat := 17361376567555522560
def w278 : Nat := 1085086035472220160
def w279 : Nat := 17361640450346250240
def w280 : Nat := 6072070850050544708
def w281 : Nat := 18446649520004508160
def w282 : Nat := 262705969688302
def w283 : Nat := 17361394228461047824
def w284 : Nat := 280375465148160
def w285 : Nat := 12297828652328593920
def w286 : Nat := 6148914326164296960
def w287 : Nat := 262559940800204
def w288 : Nat := 18446687779573189836
def w289 : Nat := 18446725162968542924
def w290 : Nat := 225322574335214
def w291 : Nat := 18446742978492890880
def w292 : Nat := 18216212550151634124
def w293 : Nat := 17361464872083148880
def w294 : Nat := 18446649562954181130
def w295 : Nat := 187647121205930
def w296 : Nat := 17149969068787297792
def w297 : Nat := 18446725308997431022
def w298 : Nat := 18446743708637331370
def w299 : Nat := 281105609588650
def w300 : Nat := 730144440490
def w301 : Nat := 18446556061516125440
def w302 : Nat := 71776849222369450
def w303 : Nat := 14757432788391882478
def w304 : Nat := 18374967589559402410
def w305 : Nat := 12297922840961417130
def w306 : Nat := 12297642465496268970
def w307 : Nat := 280577328611072
def w308 : Nat := 144694695161892610
def w309 : Nat := 18446744069414584320
def w310 : Nat := 17072280789280804558
def w311 : Nat := 18446677845313843440
def w312 : Nat := 17216961134923271886
def w313 : Nat := 3689348813882916864
def w314 : Nat := 16204198715426000590
def w315 : Nat := 18446674533894058224
def w316 : Nat := 280573033643776
def w317 : Nat := 3327647950551526958
def w318 : Nat := 56294136348672
def w319 : Nat := 18446518897164091392
def w320 : Nat := 281470681743360
def w321 : Nat := 281470681808640
def w322 : Nat := 281200098869184
def w323 : Nat := 4340410370284600380
def w324 : Nat := 18432388630837264128
def w325 : Nat := 278159262022908
def w326 : Nat := 281251638476544
def w327 : Nat := 18446687779573137408
def w328 : Nat := 3327647950012550670
def w329 : Nat := 18446743854666219264
def w330 : Nat := 52982716575792
def w331 : Nat := 18446740762289713200
def w332 : Nat := 37529424293614
def w333 : Nat := 18446677845313831104
def w334 : Nat := 18446730828030406896
def w335 : Nat := 268225002664176
def w336 : Nat := 14757448241684217084
def w337 : Nat := 17361658025352429552
def w338 : Nat := 17361376773713953008
def w339 : Nat := 280439889657600
def w340 : Nat := 17216699391565234414
def w341 : Nat := 18446744069987246626
def w342 : Nat := 18446744072850558156
def w343 : Nat := 3399988123170644514
def w344 : Nat := 2459808924398976802
def w345 : Nat := 71777214277877760
def w346 : Nat := 281389077430016
def w347 : Nat := 281062659915680
def w348 : Nat := 18229723554993205488
def w349 : Nat := 3689348817318890700
def w350 : Nat := 14757451468063702944
def w351 : Nat := 1953184666341739018
def w352 : Nat := 18446550907555369040
def w353 : Nat := 16059518370053021406
def w354 : Nat := 18446705440478679120
def w355 : Nat := 69539815505664
def w356 : Nat := 4557430887939836940
def w357 : Nat := 280594508480256
def w358 : Nat := 14355442855575552
def w359 : Nat := 281264523378432
def w360 : Nat := 17216961134316923562
def w361 : Nat := 14974415778239806716
def w362 : Nat := 11574427654260697770
def w363 : Nat := 12297642422546596010
def w364 : Nat := 280521494036224
def w365 : Nat := 795741901202000394
def w366 : Nat := 18446692194799579376
def w367 : Nat := 14106333704182886640
def w368 : Nat := 2893606913017776650
def w369 : Nat := 13889313185719185648
def w370 : Nat := 18446465914447527936
def w371 : Nat := 3038287258660243978
def w372 : Nat := 217020518463700992
def w373 : Nat := 1085102592318504960
def w374 : Nat := 4539697693873671936
def w375 : Nat := 18446479160126668800
def w376 : Nat := 14757451334667010032
def w377 : Nat := 18432388630849847232
def w378 : Nat := 12659530247926643450
def w379 : Nat := 18379189048505860080
def w380 : Nat := 18446479160126730480
def w381 : Nat := 11574427651565816330
def w382 : Nat := 18446475848706932928
def w383 : Nat := 18446743042917400560
def w384 : Nat := 2531906049315840546
def w385 : Nat := 13889313185112837324
def w386 : Nat := 18374966859430690800
def w387 : Nat := 12659530246579202730
def w388 : Nat := 18379189048490131200
def w389 : Nat := 18446620447370838016
def w390 : Nat := 17578661999602102512
def w391 : Nat := 18446616032144492680
def w392 : Nat := 18446620447370872968
def w393 : Nat := 18446744071705233544
def w394 : Nat := 18446743042917400320
def w395 : Nat := 50775103385134
def w396 : Nat := 774778414
def w397 : Nat := 18387914905912147712
def w398 : Nat := 18446744073709486080
def w399 : Nat := 18446744073692839680
def w400 : Nat := 3689348814691381296
def w401 : Nat := 3689348814738567936
def w402 : Nat := 3689348814741897216
def w403 : Nat := 18446744073456906480
def w404 : Nat := 18446674533894045888
def w405 : Nat := 16204198715964976878
def w406 : Nat := 18446691090992971968
def w407 : Nat := 18446743803126611904
def w408 : Nat := 18446744073709535424
def w409 : Nat := 69269232566016
def w410 : Nat := 69539815489536
def w411 : Nat := 4557430887737720832
def w412 : Nat := 14106333703374422208
def w413 : Nat := 18375811297229995776
def w414 : Nat := 4557430888546185264
def w415 : Nat := 14974415777229226176
def w416 : Nat := 18433233068652297984
def w417 : Nat := 18446691090992922624
def w418 : Nat := 17216698429492559872
def w419 : Nat := 18446740762289765628
def w420 : Nat := 52982716628220
def w421 : Nat := 56075093081856
def w422 : Nat := 4340410369476135948
def w423 : Nat := 17216961131487298050
def w424 : Nat := 18229723550950883328
def w425 : Nat := 217020522708139260
def w426 : Nat := 17578661995559780352
def w427 : Nat := 2314885534288113390
def w428 : Nat := 2459565879930580718
def w429 : Nat := 18446740762289762544
def w430 : Nat := 278159262019824
def w431 : Nat := 3689345503322124336
def w432 : Nat := 52982716625136
def w433 : Nat := 247252677357294
def w434 : Nat := 17361429550272098352
def w435 : Nat := 50775103376910
def w436 : Nat := 2459565876157746702
def w437 : Nat := 18446687779573199088
def w438 : Nat := 278159262010572
def w439 : Nat := 18229723554386857164
def w440 : Nat := 1085102596360827120
def w441 : Nat := 16204198712192142862
def w442 : Nat := 17072280789819780846
def w443 : Nat := 228487965232332
def w444 : Nat := 14974415777431342284
def w445 : Nat := 225176545447116
def w446 : Nat := 18446691090992975052
def w447 : Nat := 3327647950349410850
def w448 : Nat := 2314885530852139554
def w449 : Nat := 263882790731520
def w450 : Nat := 17216749204595941922
def w451 : Nat := 18446706544285253632
def w452 : Nat := 18446476952513478656
def w453 : Nat := 18446743034327465728
def w454 : Nat := 1085102592352190978
def w455 : Nat := 18446692194799571152
def w456 : Nat := 18388196385183825664
def w457 : Nat := 3399988122597982208
def w458 : Nat := 16348879061674816242
def w459 : Nat := 2459565880200068862
def w460 : Nat := 3689348818127355132
def w461 : Nat := 4244438268
def w462 : Nat := 18446740762289700864
def w463 : Nat := 278159261958144
def w464 : Nat := 18229445395983826944
def w465 : Nat := 280388350050048
def w466 : Nat := 18158790778766294784
def w467 : Nat := 18446742991377792768
def w468 : Nat := 277076930264832
def w469 : Nat := 217297595393965824
def w470 : Nat := 18446744069616700428
def w471 : Nat := 18446730828030345216
def w472 : Nat := 268225002602496
def w473 : Nat := 17289301304847508002
def w474 : Nat := 18446743867551121152
def w475 : Nat := 14757395259776105724
def w476 : Nat := 18446462603027804400
def w477 : Nat := 17361641477096079360
def w478 : Nat := 1085102592520621068
def w479 : Nat := 3675837813120630528
def w480 : Nat := 3689295835461255168
def w481 : Nat := 17361641480532053196
def w482 : Nat := 17294086456171626240
def w483 : Nat := 17361376567808163840
def w484 : Nat := 18446744073706209228
def w485 : Nat := 71777214291247308
def w486 : Nat := 14703351238792104960
def w487 : Nat := 3675837809698026240
def w488 : Nat := 18446479160126671884
def w489 : Nat := 17361641481340517628
def w490 : Nat := 264913582882044
def w491 : Nat := 18432388630852993008
def w492 : Nat := 18389322302270537472
def w493 : Nat := 3399988126673990386
def w494 : Nat := 18446518897164103728
def w495 : Nat := 56294136361008
def w496 : Nat := 4042322160
def w497 : Nat := 3182967604706943522
def w498 : Nat := 18446462667452252160
def w499 : Nat := 18446726485818474240
def w500 : Nat := 18374966923839471360
def w501 : Nat := 17361640450598895360
def w502 : Nat := 1085366475109236480
def w503 : Nat := 51878909977122
def w504 : Nat := 18446462603011031040
def w505 : Nat := 14771750701823216844
def w506 : Nat := 18378626089946775296
def w507 : Nat := 18446475848706883584
def w508 : Nat := 18378344610675097344
def w509 : Nat := 14106333703576538316
def w510 : Nat := 17511106974635327232
def w511 : Nat := 17578397086271864832
def w512 : Nat := 18446463479201071308
def w513 : Nat := 2459580225980342818
def w514 : Nat := 3743392834045083648
def w515 : Nat := 18446744069414636748
def w516 : Nat := 18446518892869189632
def w517 : Nat := 2463225107026420258
def w518 : Nat := 18437172885117075200
def w519 : Nat := 17365019232399323388
def w520 : Nat := 18446479984760389836
def w521 : Nat := 18389058213324718080
def w522 : Nat := 18446744069427953868
def w523 : Nat := 18389322297992282112
def w524 : Nat := 18229723555195318512
def w525 : Nat := 18432387806216912640
def w526 : Nat := 3689560744749170688
def w527 : Nat := 211930866306252
def w528 : Nat := 3689295832025333760
def w529 : Nat := 18389322096115449600
def w530 : Nat := 18446744073709547760
def w531 : Nat := 1085102592571146240
def w532 : Nat := 18446744072277895850
def w533 : Nat := 3674993375305596672
def w534 : Nat := 13527612320434006698
def w535 : Nat := 18441395967530958592
def w536 : Nat := 1374463287578389740
def w537 : Nat := 56212532035488
def w538 : Nat := 14757395255531667456
def w539 : Nat := 3435973836
def w540 : Nat := 18446687779573186752
def w541 : Nat := 18446687779573178528
def w542 : Nat := 281389077430176
def w543 : Nat := 17072280788506026144
def w544 : Nat := 18446723101384220832
def w545 : Nat := 11574448544813219744
def w546 : Nat := 17578661998793638080
def w547 : Nat := 18446689987186327552
def w548 : Nat := 6148914689804861440
def w549 : Nat := 18446744072884244174
def w550 : Nat := 3544668468240449536
def w551 : Nat := 18446725308997413546
def w552 : Nat := 3689348817352576718
def w553 : Nat := 3544668471676423372
def w554 : Nat := 1229782937960972288
def w555 : Nat := 5859553999867367504
def w556 : Nat := 18432951589380620032
def w557 : Nat := 13889313185146523342
def w558 : Nat := 1085102592570167040
def w559 : Nat := 3544668471710109390
def w560 : Nat := 18446689987186376896
def w561 : Nat := 14178673876263027908
def w562 : Nat := 18446744069583014410
def w563 : Nat := 3689348814051346954
def w564 : Nat := 3689348813916602882
def w565 : Nat := 17723342341202247680
def w566 : Nat := 18302063727208090828
def w567 : Nat := 4268070196621216266
def w568 : Nat := 17723342344503477444
def w569 : Nat := 18446689987186330122
def w570 : Nat := 3399988123305388586
def w571 : Nat := 281470681795788
def w572 : Nat := 69526930603836
def w573 : Nat := 66228395719740
def w574 : Nat := 69539815492620
def w575 : Nat := 69539815505676
def w576 : Nat := 18446730828030394560
def w577 : Nat := 18446743867551121344
def w578 : Nat := 18446744072648442048
def w579 : Nat := 18446532142843232256
def w580 : Nat := 281457796907004
def w581 : Nat := 280633163185980
def w582 : Nat := 18429855317392162560
def w583 : Nat := 18446677845313781760
def w584 : Nat := 12297829383887847166
def w585 : Nat := 12370169555294268074
def w586 : Nat := 12297829382809894590
def w587 : Nat := 16999940615853222570
def w588 : Nat := 4557430888748301372
def w589 : Nat := 268225002651840
def w590 : Nat := 17289301308216109802
def w591 : Nat := 18433233068664881088
def w592 : Nat := 18446744069448270338
def w593 : Nat := 18302063723772116992
def w594 : Nat := 17289301307138157226
def w595 : Nat := 3472328299663654140
def w596 : Nat := 14757451330624749312
def w597 : Nat := 2459565878785256106
def w598 : Nat := 71495735022846206
def w599 : Nat := 55190329818878
def w600 : Nat := 6076609840209526012
def w601 : Nat := 18422818189582466816
def w602 : Nat := 18446706539990351872
def w603 : Nat := 18398892524498714368
def w604 : Nat := 17723342345244569840
def w605 : Nat := 11574427655439708400
def w606 : Nat := 18085025548613626538
def w607 : Nat := 723437050191850154
def w608 : Nat := 868135056773545212
def w609 : Nat := 18442521678474968832
def w610 : Nat := 18379189035606212352
def w611 : Nat := 868082078099242236
def w612 : Nat := 12297829383820475130
def w613 : Nat := 12297829379778152970
def w614 : Nat := 18229723551152999436
def w615 : Nat := 56281251512316
def w616 : Nat := 18446744073659022588
def w617 : Nat := 12297829379643408898
def w618 : Nat := 12153149036830567082
def w619 : Nat := 18158790984874392828
def w620 : Nat := 17361644792558186736
def w621 : Nat := 17361588498421838064
def w622 : Nat := 12297829380182385186
def w623 : Nat := 18229723551759347760
def w624 : Nat := 278159261970480
def w625 : Nat := 18446481367739858944
def w626 : Nat := 281457796906752
def w627 : Nat := 18446462603027742972
def w628 : Nat := 18446462603027807484
def w629 : Nat := 18446465914447589616
def w630 : Nat := 14757395255733783564
def w631 : Nat := 18229723555178806272
def w632 : Nat := 18446674533894048972
def w633 : Nat := 1085102596562943228
def w634 : Nat := 18375811297196178684
def w635 : Nat := 12370169556709080830
def w636 : Nat := 12153149034000941570
def w637 : Nat := 4294966524
def w638 : Nat := 12297642456906334378
def w639 : Nat := 192062347587246
def w640 : Nat := 280427004755712
def w641 : Nat := 18446743030032498432
def w642 : Nat := 18446475848706945264
def w643 : Nat := 4340410369274019840
def w644 : Nat := 281470681805040
def w645 : Nat := 868138368193268748
def w646 : Nat := 11791448172589654690
def w647 : Nat := 17289301308283481838
def w648 : Nat := 16421219234226561762
def w649 : Nat := 3182967604909059630
def w650 : Nat := 18446687779573149744
def w651 : Nat := 18446744073709498416
def w652 : Nat := 3472328298855189708
def w653 : Nat := 2314885533142788778
def w654 : Nat := 3472275316997554176
def w655 : Nat := 3458817294656929536
def w656 : Nat := 14974468550553566976
def w657 : Nat := 17361641480329937088
def w658 : Nat := 11574427654125953698
def w659 : Nat := 12297829383618359022
def w660 : Nat := 18446532142843244592
def w661 : Nat := 18446515585744367856
def w662 : Nat := 3472328299461538032
def w663 : Nat := 52986152549628
def w664 : Nat := 217020518665817100
def w665 : Nat := 281406257299440
def w666 : Nat := 14974415774197484556
def w667 : Nat := 17578661999804218620
def w668 : Nat := 2459565875955630594
def w669 : Nat := 3689345506758095088
def w670 : Nat := 18446706543426325708
def w671 : Nat := 18446691090133945356
def w672 : Nat := 1085152263867986160
def w673 : Nat := 18446744072850508812
def w674 : Nat := 18446743854666219504
def w675 : Nat := 12153149036695823010
def w676 : Nat := 3038287260816149130
def w677 : Nat := 18429010879580274480
def w678 : Nat := 18446674533894008880
def w679 : Nat := 280594508480460
def w680 : Nat := 56294136401100
def w681 : Nat := 17072280788539712162
def w682 : Nat := 2459565876090374666
def w683 : Nat := 14757395259573989616
def w684 : Nat := 17072280786383807010
def w685 : Nat := 18377781652131741440
def w686 : Nat := 18446473641093693440
def w687 : Nat := 17723342344638221516
def w688 : Nat := 17578661998995754188
def w689 : Nat := 11719107999903165098
def w690 : Nat := 3038287259064476194
def w691 : Nat := 12297818344407083690
def w692 : Nat := 2495595223278297770
def w693 : Nat := 12297679264776069666
def w694 : Nat := 12295014589756254890
def w695 : Nat := 18422817648416587520
def w696 : Nat := 17307597460963651632
def w697 : Nat := 2459707163738811050
def w698 : Nat := 3689560744749223116
def w699 : Nat := 12297688095228830242
def w700 : Nat := 18384537154652012288
def w701 : Nat := 18429010879592857584
def w702 : Nat := 4323521613225004800
def w703 : Nat := 18446691090992984304
def w704 : Nat := 14974415778037690608
def w705 : Nat := 17433981653959635184
def w706 : Nat := 18446693298606174448
def w707 : Nat := 18446743803126611952
def w708 : Nat := 69269232553728
def w709 : Nat := 69539815493376
def w710 : Nat := 17216961135664364282
def w711 : Nat := 3689292519999209472
def w712 : Nat := 281251638476784
def w713 : Nat := 3674993371279003392
def w714 : Nat := 14757451346945572812
def w715 : Nat := 14757170907055915212
def w716 : Nat := 14757395259826630896
def w717 : Nat := 18446465914447540272
def w718 : Nat := 14757395258765525184
def w719 : Nat := 2531906049585328690
def w720 : Nat := 18378344610687680448
def w721 : Nat := 18375811297233141552
def w722 : Nat := 217020519272165424
def w723 : Nat := 868082077088661696
def w724 : Nat := 13889313181878979596
def w725 : Nat := 281251638476736
def w726 : Nat := 18446743854666219456
def w727 : Nat := 13889313185921301756
def w728 : Nat := 868082077897126128
def w729 : Nat := 217020522506023152
def w730 : Nat := 12659375713655857698
def w731 : Nat := 2567935396099531434
def w732 : Nat := 12659388959334998562
def w733 : Nat := 14758239696782675148
def w734 : Nat := 14757398570387426508
def w735 : Nat := 260498356498158
def w736 : Nat := 868082074090606094
def w737 : Nat := 2893606913422008866
def w738 : Nat := 14770906264008182988
def w739 : Nat := 17289076131738034722
def w740 : Nat := 2372307302287811310
def w741 : Nat := 18446686954939468800
def w742 : Nat := 18446518691005674240
def w743 : Nat := 12297864704284085452
def w744 : Nat := 18446708751039515852
def w745 : Nat := 3689507762891640012
def w746 : Nat := 17723342345328783600
def w747 : Nat := 12297900026095136494
def w748 : Nat := 2459566426250420906
def w749 : Nat := 18446470329673908224
def w750 : Nat := 10344644713436413952
def w751 : Nat := 1085102592453249032
def w752 : Nat := 18446479160126670856
def w753 : Nat := 17868022690887037168
def w754 : Nat := 8608480565726806016
def w755 : Nat := 10344644715727063176
def w756 : Nat := 8608356941392445440
def w757 : Nat := 12948046500200494
def w758 : Nat := 3327597175448141824
def w759 : Nat := 3327647949776748544
def w760 : Nat := 14974415773995368448
def w761 : Nat := 17216961131689414158
def w762 : Nat := 18446744070223048752
def w763 : Nat := 3689292524041469952
def w764 : Nat := 17348130476082130944
def w765 : Nat := 1084258154755133184
def w766 : Nat := 16204198715762860770
def w767 : Nat := 18446740762289753292
def w768 : Nat := 16203951463287619584
def w769 : Nat := 3182967604875373612
def w770 : Nat := 3399988122800098316
def w771 : Nat := 17578661999063126224
def w772 : Nat := 18229723551489859616
def w773 : Nat := 14757395256104329762
def w774 : Nat := 15987178193492639744
def w775 : Nat := 18302063727814439152
def w776 : Nat := 18446514481937719842
def w777 : Nat := 18446744072917930192
def w778 : Nat := 71777214280106018
def w779 : Nat := 18437173778455789312
def w780 : Nat := 17216961132026274338
def w781 : Nat := 3311419785216
def w782 : Nat := 1012762419530957314
def w783 : Nat := 3689348817925239024
def w784 : Nat := 1085102595754478796
def w785 : Nat := 3399988123372760622
def w786 : Nat := 16557098929164
def w787 : Nat := 18446727516610624764
def w788 : Nat := 3472328295419215872
def w789 : Nat := 2459565879997952754
def w790 : Nat := 4222189075169280
def w791 : Nat := 16557098926080
def w792 : Nat := 13229525771092002
def w793 : Nat := 940422246676037632
def w794 : Nat := 868082073854803968
def w795 : Nat := 15986948605443112960
def w796 : Nat := 14757183328101335040
def w797 : Nat := 71776183502438400
def w798 : Nat := 17072280785811144704
def w799 : Nat := 3974950124
def w800 : Nat := 18446744073389534444
def w801 : Nat := 1374463283603439616
def w802 : Nat := 18446483575353049088
def w803 : Nat := 12948890935000825856
def w804 : Nat := 3689348814421893152
def w805 : Nat := 18446744072109465760
def w806 : Nat := 14757395258226548896
def w807 : Nat := 16131858542571080908
def w808 : Nat := 18446567464654274560
def w809 : Nat := 18441395967541444512
def w810 : Nat := 1369115179035418368
def w811 : Nat := 6866968313449176832
def w812 : Nat := 11574427655372336364
def w813 : Nat := 12948890937695707296
def w814 : Nat := 14902075601174134784
def w815 : Nat := 3469659854
def w816 : Nat := 71777214291378382
def w817 : Nat := 281470681796302
def w818 : Nat := 14902075604407992512
def w819 : Nat := 4268070196452786176
def w820 : Nat := 4268070197261250608
def w821 : Nat := 14974415777296598212
def w822 : Nat := 18229723551085627400
def w823 : Nat := 17578661995593466370
def w824 : Nat := 14902075601342564874
def w825 : Nat := 18446479160126671370
def w826 : Nat := 1012762419699387404
def w827 : Nat := 18422818335600213760
def w828 : Nat := 12297829379609722880
def w829 : Nat := 14757395259540303598
def w830 : Nat := 278159262023422
def w831 : Nat := 70932776479490302
def w832 : Nat := 2863311530
def w833 : Nat := 18446744073709538508
def w834 : Nat := 18445899635894321148
def w835 : Nat := 70932776479359228
def w836 : Nat := 18229723554184741056
def w837 : Nat := 18446528831423462460
def w838 : Nat := 18391855615719571260
def w839 : Nat := 16888756304609340
def w840 : Nat := 18446744070425164860
def w841 : Nat := 1010580540
def w842 : Nat := 14106333700140564480
def w843 : Nat := 18446532142843235340
def w844 : Nat := 18446744072244209832
def w845 : Nat := 18446558634201513984
def w846 : Nat := 14902075601207820802
def w847 : Nat := 144680345676153346
def w848 : Nat := 18446515585744370940
def w849 : Nat := 12297791853048758272
def w850 : Nat := 37529424276138
def w851 : Nat := 6148895926524379136
def w852 : Nat := 17361588498421776384
def w853 : Nat := 1085099281151361024
def w854 : Nat := 71776995251257344
def w855 : Nat := 868082074865384508
def w856 : Nat := 12659530246646574766
def w857 : Nat := 217020521899674828
def w858 : Nat := 17506321826780868848
def w859 : Nat := 15046755950858924272
def w860 : Nat := 16927600444379429626
def w861 : Nat := 17216961135731736318
def w862 : Nat := 18445899635877805824
def w863 : Nat := 70932776462843904
def w864 : Nat := 18374966859431477244
def w865 : Nat := 16515324
def w866 : Nat := 64764
def w867 : Nat := 12587190075172781822
def w868 : Nat := 3472328296429796412
def w869 : Nat := 4340410370082484272
def w870 : Nat := 18446744073709550844
def w871 : Nat := 12587190071130459662
def w872 : Nat := 11574427654328069806
def w873 : Nat := 267181325614848
def w874 : Nat := 17361641477298195468
def w875 : Nat := 17578661996368244784
def w876 : Nat := 3327647949978864652
def w877 : Nat := 12442509728182873774
def w878 : Nat := 13245679143948
def w879 : Nat := 14757395256340131888
def w880 : Nat := 228487965179904
def w881 : Nat := 52428
def w882 : Nat := 52776558198528
def w883 : Nat := 3399988125461293738
def w884 : Nat := 18422255377067343776
def w885 : Nat := 732409065084947114
def w886 : Nat := 18446727310452191232
def w887 : Nat := 1098613597359046656
def w888 : Nat := 18085041001905975536
def w889 : Nat := 5787249148857217264
def w890 : Nat := 14757395258967591948
def w891 : Nat := 56294136410352
def w892 : Nat := 2459565878212593800
def w893 : Nat := 9838263504260440610
def w894 : Nat := 3472328298653073600
def w895 : Nat := 13889313182485327920
def w896 : Nat := 18389322302283907020
def w897 : Nat := 14355442868945100
def w898 : Nat := 18446518897164143820
def w899 : Nat := 17072280788674456234
def w900 : Nat := 11574427651970048546
def w901 : Nat := 264913582817280
def w902 : Nat := 264913582869708
def w903 : Nat := 723401728212336640
def w904 : Nat := 12252792698993420800
def w905 : Nat := 12297652773417779200
def w906 : Nat := 176609055255210
def w907 : Nat := 18446473641093695496
def w908 : Nat := 17361641477904543792
def w909 : Nat := 2459565875921944576
def w910 : Nat := 9838263506551089834
def w911 : Nat := 2459565879357918412
def w912 : Nat := 18446479160126721228
def w913 : Nat := 15987178197534961904
def w914 : Nat := 18420566501437276064
def w915 : Nat := 14757395259001327310
def w916 : Nat := 4557361348174872576
def w917 : Nat := 281200098869232
def w918 : Nat := 225176545456368
def w919 : Nat := 2459565876629350954
def w920 : Nat := 868082077290777804
def w921 : Nat := 37529424243242
def w922 : Nat := 56075093032704
def w923 : Nat := 18384537154654109472
def w924 : Nat := 225176545397772
def w925 : Nat := 18446687779573202172
def w926 : Nat := 280375465086720
def w927 : Nat := 14902075604610108620
def w928 : Nat := 14178673876397771980
def w929 : Nat := 11791448172724398762
def w930 : Nat := 12442509728115501738
def w931 : Nat := 67555025202708480
def w932 : Nat := 18446614928337897608
def w933 : Nat := 16927600444177313518
def w934 : Nat := 17198946462070402730
def w935 : Nat := 18229723555194535152
def w936 : Nat := 224351911726080
def w937 : Nat := 17578661999652434928
def w938 : Nat := 56087977931520
def w939 : Nat := 17216925813651197132
def w940 : Nat := 4919273040233417932
def w941 : Nat := 18446567460359372800
def w942 : Nat := 18446655769181924010
def w943 : Nat := 6148826386708889600
def w944 : Nat := 1085102592571149324
def w945 : Nat := 17361641481138404604
def w946 : Nat := 18446532138548330496
def w947 : Nat := 17578661999652630768
def w948 : Nat := 14757395258967638208
def w949 : Nat := 3689348814741909552
def w950 : Nat := 14757394434333920256
def w951 : Nat := 3689348608583480064
def w952 : Nat := 1085102592571150080
def w953 : Nat := 14757448241684204748
def w954 : Nat := 14757183328101387468
def w955 : Nat := 506381209748635648
def w956 : Nat := 8391460049216894068
def w957 : Nat := 8608480567613223024
def w958 : Nat := 16348879061405328098
def w959 : Nat := 15987178196995985616
def w960 : Nat := 18446744073490592498
def w961 : Nat := 3689348814455579170
def w962 : Nat := 6872316418017198080
def w963 : Nat := 6655295901103053916
def w964 : Nat := 6872316419297266764
def w965 : Nat := 723401731681996494
def w966 : Nat := 17216961134889585868
def w967 : Nat := 17651002172625452284
def w968 : Nat := 15914838024915844348
def w969 : Nat := 18446550907555410160
def w970 : Nat := 281105609588480
def w971 : Nat := 18374403900837788924
def w972 : Nat := 6076574521228066044
def w973 : Nat := 12587190071096773644
def w974 : Nat := 18229723555229007614
def w975 : Nat := 18229723555060577524
def w976 : Nat := 14757395256676992068
def w977 : Nat := 18229723554656345308
def w978 : Nat := 18229723552365696084
def w979 : Nat := 868082076785487534
def w980 : Nat := 18429010879577128704
def w981 : Nat := 18446674533893996544
def w982 : Nat := 18374966859427545024
def w983 : Nat := 18446462603027792064
def w984 : Nat := 6293595035447328768
def w985 : Nat := 18374966859418107696
def w986 : Nat := 18446462603027755056
def w987 : Nat := 12153149036662136992
def w988 : Nat := 144680345810897418
def w989 : Nat := 12288259087224842752
def w990 : Nat := 723401728347080712
def w991 : Nat := 11574427654227011752
def w992 : Nat := 723401728246022658
def w993 : Nat := 11719107999734735008
def w994 : Nat := 578721382738299402
def w995 : Nat := 12587190074903293678
def w996 : Nat := 2459565876460920864
def w997 : Nat := 9838263506012113546
def w998 : Nat := 17216961134384295598
def w999 : Nat := 2459565878650512034
def w1000 : Nat := 18446742978492891120
def w1001 : Nat := 9982943851620894856
def w1002 : Nat := 4919131755279862988
def w1003 : Nat := 18085043209350738160
def w1004 : Nat := 5787213829741015280
def w1005 : Nat := 17361641481306831610
def w1006 : Nat := 17361641478443520080
def w1007 : Nat := 13889313181676863488
def w1008 : Nat := 3233857728
def w1009 : Nat := 202116108
def w1010 : Nat := 808464432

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
def s1_d_1 : List (List Nat) := [[w0,w6],[w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w2,w3],[w8,w0,w3],[w9,w0,w3],[w10,w0,w3]]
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

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,2,3]]
def s2_d_1 : List (List Nat) := [[w11,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w12,w0,w3],[w13,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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

def s4_T : Nat := 11230459984021724122
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[1,0,2],false),(18374966859414961920,4,[2,1,0],true),(6148914691236517205,3,[2,3,1],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,0,1)]),(3,[(0,0,2)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(2,[(3,0,2)]),(3,[(2,0,1)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,6,7,8,9,11,12,15],[0,2,5,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,64,128,256,512,2048,4096,32768]
def s4_QM : List Nat := [1,4,32,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,3,1,4,13,14,17,15,7,9,16,18,19,21,22],[23,8,24,10,25,5,6,20,26,27,28,11,12]]
def s4_d_3 : List (List Nat) := [[w5,w0,w14,w3],[w15,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w5,w0,w2,w3,w16],[w17,w5,w0,w2,w3],[w18,w5,w2,w3,w19],[w5,w0,w6,w3,w19],[w20,w5,w0,w3,w19],[w5,w0,w21,w3,w19],[w5,w0,w22,w3,w19],[w5,w0,w7,w3,w19],[w10,w5,w0,w3,w16],[w10,w17,w5,w0,w3],[w18,w10,w5,w0,w19],[w18,w5,w0,w3,w16],[w18,w17,w5,w0,w3],[w5,w23,w0,w3,w19],[w18,w5,w0,w3,w24],[w18,w5,w0,w25,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 12 [35193068064803]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 16 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w5,w0,w2,w3,w19],[w8,w5,w0,w3,w19],[w9,w5,w0,w3,w19],[w10,w5,w0,w3,w19],[w5,w0,w3,w16],[w17,w5,w0,w3],[w18,w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 16) (nx := s4_x_4) (decHints s4_P 142 [3678175638546420753,4619342198156042759,4229236365973274850,18263163889003283,1714485230272659683,12919484888230535220,13334599620119577925,5064262734177270678,15801365876532611914,70665812839371591,868652779306332952,451]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 7) (nx := s4_x_5) (decHints s4_P 26 [1946243336309839441,882908140319025]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w26,w27],[w4,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w3,w27],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12306]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9852900428109088956
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,0,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128,2048,32768]
def s6_QM : List Nat := [1,2,64,256,512,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s6_d_3 : List (List Nat) := [[w5,w0,w3,w29],[w23,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w13,w0,w3,w19],[w5,w30,w0,w3,w19],[w18,w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [68362752]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 11 [35490402565894880]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17451714848096318
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2016]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 1079191527864536826
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s8_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1504]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9852337469565601978
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,128,2048,32768]
def s9_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12948046500200494
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9838284748886678490
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,5,[4,3,0,1],true) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (280375465148160,4,[2,1,0],true) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (264913582878960,4,[3,0,1],true) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SliceProp true s11_R s11_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false),(71777214294589695,6,[1,0,2,4],false),(3689348814741910323,5,[3,0,2,4],false),(17361641481138401520,5,[4,3,0,1],true),(18374966859414961920,5,[4,2,1,0],true),(280375465148160,4,[2,1,0],true),(1095216660735,4,[1,0,2],false),(264913582878960,4,[3,0,1],true),(17294086455919964160,4,[4,0,1],true),(56294136361779,4,[3,0,2],false),(14355442858917939,4,[0,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(6148914691236517205,4,[2,3,1,4],false),(67555025218437360,3,[4,0,1],true),(1080880403494997760,3,[4,1,0],true),(93823560602965,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(0,[(1,0,3)]),(1,[(3,0,1)]),(0,[(1,0,3),(1,0,1)]),(0,[(1,0,1),(3,0,3)]),(0,[(3,0,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,0,1),(0,4,2)]),(0,[(3,1,2),(1,4,0)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,2),(2,4,0)]),(0,[(2,0,1),(3,4,2)]),(0,[(1,0,3),(3,0,1)]),(0,[(0,0,2)]),(1,[(0,1,2),(1,4,3)]),(1,[(0,1,2)]),(0,[(0,0,2),(2,2,3)]),(0,[(1,0,2),(3,0,3)]),(0,[(3,1,2)]),(1,[(3,1,2),(1,4,0)]),(0,[(1,0,3),(3,0,2)]),(0,[(3,0,3),(3,0,2)]),(0,[(3,0,2),(3,1,2)]),(0,[(1,0,3),(0,1,2)]),(0,[(1,0,3),(3,1,2)]),(5,[(2,0,1)]),(8,[(1,0,2)]),(9,[(1,0,1)]),(0,[(1,1,2),(3,0,3)]),(0,[(3,0,3),(3,1,2)]),(8,[(1,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,7,8,9,11,12,15,19,23,27,31],[0,2,5,10,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,64,128,256,512,2048,4096,32768,524288,8388608,134217728,2147483648]
def s11_QM : List Nat := [1,4,32,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 50 50 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,8,3,4,1,10,5,11,7,12,9,0,15,14,21,13],[19,6,17,33,18,27,28,32,16,25,20,37,22,34,59,67],[76,60,62,68,24,44,50,52,54,55,56,57,58,63,64,31],[51,61,65,66,69,73,108,45,46,53,70,71,72,74,75,23],[80,81,94,95,40,159,48,77,78,79,88,90,91,92,96,97],[98,100,101,102,103,104,105,106,110,112,114,115,116,117,118,119],[120,123,124,125,131,132,136,137,138,140,143,151,152,82,83,26],[85,29,89,30,93,107,109,111,113,121,122,126,127,128,129,130],[139,36,141,144,145,146,148,149,41,154,155,160,161,47,164,167],[169,84,86,87,99,133,134,135,35,142,147,38,150,39,153,42],[156,43,157,158,162,163,165,166,168,170,173,174,175,176,183,184],[49,171,172,177,178,179,180,181,182,185,186,187,188,189,190]]
def s11_d_4_0 : List (List Nat) := [[w31,w5,w3,w16,w32],[w33,w5,w0,w19,w34],[w8,w5,w3,w16,w35],[w5,w0,w36,w3,w34],[w13,w0,w26,w19,w37],[w13,w0,w3,w16,w37],[w38,w5,w0,w19,w39],[w5,w0,w3,w39,w40],[w41,w5,w0,w19,w37],[w42,w5,w0,w19,w37],[w5,w43,w0,w19,w37],[w5,w0,w19,w37,w44],[w15,w5,w0,w26,w34],[w45,w5,w0,w3,w34],[w10,w15,w5,w0,w34],[w10,w5,w0,w19,w46],[w47,w5,w0,w3,w34],[w48,w31,w5,w34],[w31,w5,w3,w35],[w5,w0,w3,w34,w49],[w50,w5,w0,w3,w34],[w15,w5,w0,w34,w51],[w52,w15,w5,w0,w34],[w53,w23,w0,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 9 [998904916914397877]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w53,w54,w0,w3,w34],[w41,w54,w0,w19,w34],[w55,w5,w0,w3,w56],[w53,w57,w5,w0,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ s11_d_4_1)
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 s11_l_4_1)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 28 = s11_d_4.length := rfl
def s11_d_5_0 : List (List Nat) := [[w58,w5,w0,w26,w19,w34],[w58,w5,w0,w16,w34],[w5,w0,w3,w26,w19,w32],[w10,w5,w0,w3,w19,w32],[w5,w0,w3,w16,w32],[w59,w5,w2,w3,w19,w34],[w59,w5,w3,w19,w34],[w60,w5,w0,w3,w19,w34],[w5,w0,w61,w3,w19,w34],[w10,w12,w0,w3,w16,w34],[w62,w5,w0,w3,w16,w34],[w62,w5,w0,w3,w34],[w31,w12,w5,w3,w16,w34],[w5,w0,w2,w3,w63,w34],[w64,w5,w0,w3,w19,w34],[w5,w0,w2,w3,w65,w34],[w5,w0,w2,w3,w19,w37],[w66,w5,w2,w3,w19,w34],[w5,w0,w6,w26,w19,w34],[w5,w0,w67,w3,w19,w34],[w5,w0,w2,w3,w68,w34],[w5,w7,w2,w3,w19,w34],[w31,w5,w2,w3,w19,w34],[w5,w69,w2,w3,w16,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 45 [1031802270186285851,3751500595628743612,1970636115724747701,817047344725995957,21774]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w31,w5,w2,w3,w16,w34],[w17,w5,w0,w6,w3,w34],[w20,w17,w5,w0,w3,w34],[w70,w0,w2,w3,w19,w34],[w71,w0,w2,w3,w19,w34],[w5,w0,w6,w27,w19,w34],[w23,w0,w2,w3,w19,w34],[w54,w0,w2,w3,w19,w34],[w5,w0,w2,w3,w24,w34],[w5,w0,w6,w72,w19,w34],[w5,w0,w2,w3,w73,w34],[w74,w20,w5,w0,w19,w34],[w5,w0,w2,w3,w75,w34],[w5,w0,w76,w3,w19,w34],[w77,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w78],[w5,w0,w21,w79,w3,w34],[w17,w5,w0,w21,w3,w34],[w5,w0,w21,w27,w19,w34],[w8,w31,w5,w3,w63,w34],[w8,w5,w69,w3,w16,w34],[w8,w31,w5,w3,w16,w34],[w8,w71,w0,w3,w19,w34],[w8,w23,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 31 [6727559191129764788,13194265674749526385,93617803698]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w8,w5,w0,w3,w24,w34],[w5,w0,w80,w3,w19,w34],[w8,w81,w5,w3,w19,w34],[w8,w5,w82,w3,w19,w34],[w5,w83,w0,w26,w19,w34],[w13,w5,w0,w3,w65,w34],[w13,w5,w0,w3,w19,w37],[w13,w9,w0,w26,w19,w34],[w13,w9,w0,w3,w16,w34],[w66,w13,w5,w3,w19,w34],[w13,w5,w0,w3,w68,w34],[w13,w5,w7,w3,w19,w34],[w13,w10,w0,w3,w16,w34],[w31,w13,w5,w3,w16,w34],[w10,w5,w0,w22,w19,w34],[w5,w0,w22,w3,w65,w34],[w84,w5,w0,w22,w3,w34],[w5,w0,w22,w3,w19,w37],[w5,w0,w22,w26,w19,w34],[w5,w0,w22,w3,w16,w34],[w17,w5,w0,w22,w3,w34],[w5,w0,w22,w19,w85,w34],[w86,w5,w0,w22,w19,w34],[w11,w5,w0,w3,w65,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 15 [2219657574501076691,6437]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w11,w5,w0,w3,w19,w37],[w10,w5,w0,w19,w37],[w5,w0,w3,w65,w37],[w84,w5,w0,w3,w37],[w5,w0,w26,w19,w37],[w5,w0,w3,w16,w37],[w17,w5,w0,w3,w37],[w5,w0,w3,w19,w37,w39],[w87,w5,w0,w3,w19,w37],[w5,w0,w19,w85,w37],[w86,w5,w0,w19,w37],[w38,w5,w0,w19,w37],[w5,w0,w3,w37,w40],[w88,w5,w0,w3,w37],[w89,w5,w0,w19,w34],[w90,w5,w0,w3,w34],[w41,w9,w5,w0,w19,w34],[w9,w5,w43,w0,w19,w34],[w18,w17,w5,w0,w26,w34],[w66,w17,w5,w0,w3,w34],[w18,w5,w91,w0,w19,w34],[w18,w5,w0,w25,w26,w34],[w66,w5,w0,w92,w3,w34],[w10,w5,w0,w93,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 147 [10921707081531075464,8266798787777491641,11063053551218006827,3102591779667149496,13310717569358568238,12745118439548498360,10028257616357853362,13308901529902040008,3136883277356513458,3110609771130780699,1020939612750286107,3110733397200939803,13020263351052672539,1639611342293374130,51654012]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4 : List (List Nat) := [[w17,w5,w0,w93,w3,w34],[w10,w89,w5,w0,w19,w34],[w5,w0,w7,w3,w16,w34],[w17,w5,w0,w7,w3,w34],[w10,w5,w0,w3,w19,w94],[w10,w17,w5,w0,w27,w34],[w18,w10,w17,w5,w0,w34],[w10,w5,w95,w0,w19,w34],[w5,w0,w96,w3,w16,w34],[w5,w23,w0,w3,w16,w34],[w5,w0,w14,w3,w34],[w48,w5,w0,w16,w34],[w5,w0,w3,w16,w35],[w31,w5,w69,w3,w34],[w5,w69,w97,w3,w16,w34],[w48,w5,w69,w16,w34],[w5,w69,w3,w16,w35],[w31,w5,w98,w3,w16,w34],[w71,w17,w5,w0,w3,w34],[w18,w15,w5,w0,w3,w34],[w15,w5,w0,w3,w34],[w17,w5,w23,w0,w3,w34],[w5,w0,w3,w19,w99],[w5,w23,w0,w3,w24,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4 : LevelN true s11_T 5 s11_d_5_4 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 128 [1346873446585941329,3102437747091778350,6539591787232963500,15911470974165214668,4280127408043814364,13050983971201044757,13930006084517421395,14271439225637049684,1035219737493966440,6041525959634662721,9187599993803833589,290666191749]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5 : List (List Nat) := [[w5,w23,w0,w25,w3,w34],[w5,w23,w0,w3,w100,w34],[w101,w5,w23,w0,w3,w34],[w54,w5,w0,w3,w24,w34],[w54,w5,w0,w25,w3,w34],[w54,w5,w0,w19,w85,w34],[w86,w54,w5,w0,w19,w34],[w5,w0,w3,w24,w34,w56],[w18,w53,w5,w0,w3,w34],[w55,w18,w5,w0,w3,w34],[w53,w5,w0,w3,w34],[w5,w0,w25,w3,w34,w56],[w18,w5,w0,w25,w34,w51],[w18,w41,w5,w0,w19,w34],[w18,w5,w43,w0,w19,w34],[w5,w0,w102,w3,w19,w34],[w5,w0,w103,w3,w19,w34],[w5,w104,w0,w3,w19,w34],[w105,w5,w0,w3,w19,w34],[w5,w0,w106,w3,w19,w34],[w107,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5 : LevelN true s11_T 5 s11_d_5_5 := levelStep_fast (nl := 28) (nx := s11_x_4) (decHints s11_P 55 [2374862870403695403,3874912283024078145,1384395391733781588,3127388490369494031,57394253082869]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ (s11_d_5_1 ++ s11_d_5_2)) ++ (s11_d_5_3 ++ (s11_d_5_4 ++ s11_d_5_5)))
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 (LevelN_append s11_l_5_1 s11_l_5_2)) (LevelN_append s11_l_5_3 (LevelN_append s11_l_5_4 s11_l_5_5)))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 141 = s11_d_5.length := by decide +kernel
def s11_d_6_0 : List (List Nat) := [[w5,w0,w108,w19,w34],[w58,w5,w0,w3,w19,w34],[w58,w5,w0,w19,w34],[w5,w0,w3,w109,w34],[w5,w0,w3,w19,w32],[w12,w5,w2,w3,w19,w34],[w12,w5,w0,w3,w26,w19,w34],[w10,w12,w5,w0,w3,w19,w34],[w12,w5,w0,w3,w16,w34],[w8,w5,w0,w2,w3,w19,w34],[w8,w5,w2,w3,w19,w34],[w9,w5,w0,w2,w3,w19,w34],[w5,w0,w2,w3,w26,w19,w34],[w4,w5,w0,w2,w3,w19,w34],[w10,w5,w0,w2,w3,w19,w34],[w5,w0,w2,w3,w19,w16,w34],[w5,w0,w2,w3,w16,w34],[w110,w5,w0,w2,w3,w19,w34],[w17,w5,w0,w2,w3,w34],[w5,w0,w2,w3,w27,w19,w34],[w18,w5,w0,w2,w3,w19,w34],[w5,w0,w6,w2,w3,w19,w34],[w5,w0,w6,w3,w19,w34],[w5,w0,w2,w3,w72,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 333 [11385636775631135200,4891069892574479842,3132742208166343731,683358840294809093,6184939686828565790,16221407212969519630,16156347134372954929,10511461033630375473,137938534494296524,1139059483140547998,989705507481213278,17103289444020831409,6713548597332890568,10837171164890453701,1980555910065197285,11027993896683692469,15383519239123343616,18274886146364588200,1220566141919822069,11037857976595792692,7220187955895340973,5892146825489947676,16541973498414056261,4680382842450153361,16212131555006431478,2821330297213300402,13844108358596383295,9083603128100531064,3101700582495433742,17639772099989423095,29235]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := [[w74,w5,w0,w2,w3,w19,w34],[w20,w5,w0,w2,w3,w19,w34],[w20,w5,w0,w3,w19,w34],[w5,w0,w2,w3,w19,w111,w34],[w112,w5,w0,w2,w3,w19,w34],[w5,w0,w2,w3,w19,w85,w34],[w86,w5,w0,w2,w3,w19,w34],[w113,w5,w0,w3,w19,w34],[w8,w5,w0,w3,w1,w19,w34],[w8,w5,w0,w21,w3,w19,w34],[w5,w0,w21,w3,w19,w34],[w8,w5,w0,w3,w19,w63,w34],[w8,w5,w0,w3,w63,w34],[w5,w0,w3,w63,w34],[w8,w5,w0,w79,w3,w34],[w8,w13,w5,w3,w19,w34],[w8,w5,w0,w3,w26,w19,w34],[w8,w10,w5,w0,w3,w19,w34],[w8,w5,w0,w3,w19,w16,w34],[w8,w5,w0,w3,w16,w34],[w8,w17,w5,w0,w3,w34],[w8,w5,w0,w3,w27,w19,w34],[w8,w18,w5,w0,w3,w19,w34],[w8,w5,w0,w3,w19,w85,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 339 [2310154148120978935,8627624438964639583,825916899294503796,1105140214466042923,2909101207978263377,10899598727126970610,8121194154438393527,13373316707166666523,2644020426337360754,17490135980787575703,3693205827508482065,17489592747810877620,10760137703162197379,6237967367741184301,15365749300897617305,1289792234763195794,16374632923261035294,2275647351522939745,1033951689701439152,18161076776496850203,10514314180886026496,3694553850612224466,10505021317771933012,6455181207216139025,7879397310910107406,6237967147060517205,1968553907422174809,2275755638680318491,5906824907184349811,17310594460035523253,97]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := [[w86,w8,w5,w0,w3,w19,w34],[w5,w83,w0,w3,w19,w34],[w13,w9,w5,w0,w3,w19,w34],[w13,w5,w0,w3,w26,w19,w34],[w4,w13,w5,w0,w3,w19,w34],[w13,w10,w5,w0,w3,w19,w34],[w13,w5,w0,w3,w16,w34],[w9,w5,w0,w22,w3,w19,w34],[w5,w0,w22,w3,w19,w34],[w11,w9,w5,w0,w3,w19,w34],[w10,w9,w5,w0,w19,w34],[w9,w5,w0,w3,w65,w34],[w5,w0,w3,w65,w34],[w84,w9,w5,w0,w3,w34],[w9,w5,w0,w3,w19,w37],[w5,w0,w3,w19,w37],[w9,w5,w0,w26,w19,w34],[w9,w5,w0,w3,w16,w34],[w17,w9,w5,w0,w3,w34],[w9,w5,w0,w19,w85,w34],[w86,w9,w5,w0,w19,w34],[w17,w5,w0,w3,w26,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 498 [2572736745665279155,8376138041212760747,6124908318185246947,12824740964979036650,801547283909782559,4571839856016349759,4805640853590449931,18167337645142533171,2183616852675876305,12695631944581509239,2521487007572568478,12732858426521973551,211305447124156094,1306239789488792567,3394340271190864305,9025056499100653430,8588113209136873023,1952044464412169831,4842551703693662169,7053514847163388390,13198802772903977790,8554435206060249522,13191490495051214619,3420470684243429489,9813109905093212022,13194265674748825784,9245757689761206706,2664082679212368631,12876557383013794233,10590339542998643128,1984503575085622007,3396325198272356139,9801232025534802321,1229062764575044089,13361105979347378933,10439838688133846257,3182969690165820953,7329987943916968731,13335605682618298809,4912041994616971697,17450349633640509995,4703807674629827794,3396309363421435121,1691717206054212725,4847193580111053100,17371985620560662347,1613679417625744866,26191]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := [[w18,w5,w0,w26,w19,w34],[w66,w5,w0,w3,w19,w34],[w5,w0,w93,w3,w19,w34],[w5,w0,w3,w68,w34],[w4,w10,w5,w0,w19,w34],[w4,w17,w5,w0,w3,w34],[w10,w5,w0,w7,w3,w19,w34],[w5,w0,w7,w3,w19,w34],[w10,w114,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w16,w34],[w10,w17,w5,w0,w3,w34],[w10,w5,w0,w27,w19,w34],[w18,w10,w5,w0,w19,w34],[w5,w69,w3,w19,w34],[w31,w5,w0,w3,w19,w34],[w31,w5,w3,w19,w34],[w5,w30,w0,w3,w16,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 421 [2848793881990865561,8840582020338868977,5210398898583110176,8426696649387573428,504659406794264866,2452352807533122802,16726686467836097344,4842551704007867792,7341463748338393574,17810381884743884338,9878787692156740244,1520614793456601880,1491171623424826209,17298170521113530769,17431117466404135091,3694922550710660870,2811068261729022132,13497095769650322199,14279549882639587666,16225081165308613107,17658969673132085938,1626073310071971012,4546693179871966641,7998430944259150832,9378469083341132067,17830359016705912846,13246477457021872084,3594187020129997810,7002587315350431022,2455359290519708478,1103582435164152641,2176280209204138929,1536769493041353190,3328689120241443614,2176336062298842683,3536748567234671926,12745557349432227347,290578]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := [[w18,w5,w0,w3,w16,w34],[w5,w69,w0,w3,w16,w34],[w5,w69,w3,w16,w34],[w31,w5,w0,w3,w16,w34],[w31,w5,w3,w16,w34],[w5,w0,w115,w3,w19,w34],[w17,w5,w0,w3,w27,w34],[w18,w17,w5,w0,w3,w34],[w5,w0,w96,w3,w19,w34],[w116,w5,w0,w3,w19,w34],[w70,w5,w0,w3,w19,w34],[w71,w5,w0,w3,w19,w34],[w5,w117,w0,w3,w19,w34],[w118,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 414 [1022564853844014329,3104716714338087211,5279739324162512149,1526175892302265045,16221517735486773103,7355256057296653873,3833092521899455843,7366216845242536422,2176336013743253871,2189683871502846262,2167177273511382908,3918995780521299765,17518465729931739382,2189658929248494496,5283674416467796755,4842515432780148800,1463917695925446155,3886915458121752404,2734074609456713237,6887205993463902022,7714579258744608196,1518836978698638609,16498780969750957845,12252961103724101125,16398857656032422411,6446621441701659728,10439381353647710698,15490290022335000898,16254021690051988360,8912661108273350801,17345755476259897376,2919281566224162768,2171263134438654184,3245806715986708,5828524462431014530,9390324081633004356,14]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := [[w5,w0,w3,w119,w34],[w5,w0,w3,w19,w120],[w18,w5,w23,w0,w3,w19,w34],[w5,w23,w0,w3,w19,w34],[w18,w54,w5,w0,w3,w19,w34],[w54,w5,w0,w3,w19,w34],[w18,w5,w0,w3,w24,w34],[w5,w0,w3,w24,w34],[w18,w5,w0,w25,w3,w34],[w18,w5,w0,w19,w85,w34],[w86,w18,w5,w0,w19,w34],[w5,w121,w0,w3,w19,w34],[w122,w5,w0,w3,w19,w34],[w123,w5,w0,w3,w19,w34],[w41,w5,w0,w3,w19,w34],[w81,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 421 [13691477585855128032,2171263018408764898,9405172702536815329,5837367083674466110,5043837481304526711,7490614416721882027,840953820316430563,5837236860693720747,10664684622406877415,6985286547855937763,2878221900727163257,1518266091560181275,6448898576696173589,6133660755493483489,3594187424662434273,3899611390791509534,7734142777649784567,5861420574855363711,2413695743300908369,4031374261632651586,17583183803837382677,2879799907790684487,366222136119202850,3752097998387143454,7003098203867596046,16375407189394720310,5828502391704208465,4758589499848746544,2357177782412129316,18410436164854550066,4925580297585697008,1021524416486129891,6981201417426285027,306282841208584547,7058560523876769332,7160972335471993427]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := [[w5,w43,w0,w3,w19,w34],[w124,w5,w0,w3,w19,w34],[w5,w0,w82,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 141) (nx := s11_x_5) (decHints s11_P 100 [5405641041503407923,2464667542301114767,12918559087394505803,4652938608984351028,13141701938529911842,10889517215695909136,302604512101202251,7162424790282806336]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 : List (List Nat) := ((s11_d_6_0 ++ (s11_d_6_1 ++ s11_d_6_2)) ++ ((s11_d_6_3 ++ s11_d_6_4) ++ (s11_d_6_5 ++ s11_d_6_6)))
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append s11_l_6_0 (LevelN_append s11_l_6_1 s11_l_6_2)) (LevelN_append (LevelN_append s11_l_6_3 s11_l_6_4) (LevelN_append s11_l_6_5 s11_l_6_6)))
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 120 = s11_d_6.length := by decide +kernel
def s11_d_7_0 : List (List Nat) := [[w12,w5,w0,w3,w19,w34],[w5,w0,w2,w3,w19,w34],[w8,w5,w0,w3,w19,w34],[w13,w5,w0,w3,w19,w34],[w9,w5,w0,w3,w19,w34],[w5,w0,w3,w26,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 120) (nx := s11_x_6) (decHints s11_P 393 [14254421394281519872,793831868631876620,1062861654436203008,11593705066873211182,11665745845891293246,14326760120087658654,12161210539360637655,15032178611787037563,15064260352487523599,13903832245860437802,13411292030287728883,12258371185707716432,13169581806480358267,6860093366897872791,6023669193035215958,12518277548458921743,2274445288267317259,1106077851612946320,12696193261118233511,17703000167595855955,13671417661242023745,1009437469223607133,11532315729038936415,17734901825544433888,1034173516816588657,8134238295163798506,8116601499819160048,3589918332163693501,13699698327762517803,15639607099841303548,11229459791420465046,8687927547696055025,1786745439627953954,14667294358709019378,17302685717317333378,17501315479521849969,1017854400353396802,2922310489031458592,2886280361177834050,256011]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := [[w4,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w16,w34],[w5,w0,w3,w16,w34],[w110,w5,w0,w3,w19,w34],[w17,w5,w0,w3,w34],[w5,w30,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 120) (nx := s11_x_6) (decHints s11_P 387 [16285265789936913186,802839074157306433,16321600498663744130,16293610238090834674,2895288023747403281,14345354935293322216,3544693322099467509,831397485175604267,1021146762345135373,4969072604818908975,11742899835895396792,2387340708238004571,6345179453093092136,5639384426699956093,235370465120358886,14263944500109092339,3616729439247679974,1027680822041141774,17929341060381870899,1027752074453589907,3441578164326743990,13814357542067983613,12927036251983524207,16421798810726169455,4590351176995758848,16238093840909820683,16437595369728314945,3333583183905300065,8140472991630353659,14318156539178717941,14319282285459192265,17356990743103368025,17390406367199948948,4615114332903395762,796585182164475952,3065306619142078976,8448536]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := [[w5,w0,w3,w27,w19,w34],[w28,w5,w0,w3,w19,w34],[w18,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w125,w34],[w126,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w85,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 120) (nx := s11_x_6) (decHints s11_P 368 [6857063782808615376,2202030617880636975,72341319814480384,2486798510696826888,12862529073248931364,1653068199704411776,4746798349464642272,12732203997922855684,16149491746712198656,1113488792966520867,6268816464997725942,9724246799040774370,8124705625434289457,3397687879797880844,9580594770852640549,72620690028675272,9373663207280347653,579927244064719042,16380451951745044565,3332696988792776274,1022934165611634784,806395246366965346,1011461697253368035,292980407581690479,16221403667513740036,1027348611096392769,4494843341210390080,17461616706266743620,2548792078616355362,16430805868518010670,2192249302089212977,4774983415795818980,50209069820077108]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_3 : List (List Nat) := [[w86,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_3 : LevelN true s11_T 7 s11_d_7_3 := levelStep_fast (nl := 120) (nx := s11_x_6) (decHints s11_P 69 [17511076106240127203,7136855354662511445,3392708007259320547,2386451385798431267,4748498539176653089,4847035271810531854,14]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := ((s11_d_7_0 ++ s11_d_7_1) ++ (s11_d_7_2 ++ s11_d_7_3))
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append (LevelN_append s11_l_7_0 s11_l_7_1) (LevelN_append s11_l_7_2 s11_l_7_3))
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 20 = s11_d_7.length := rfl
def s11_d_8 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 20) (nx := s11_x_7) (decHints s11_P 32 [1007940850250702268,8943598473970958804,2164899675230780717,678794221764]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 164946853241684554
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,512]
def s12_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s12_d_3 : List (List Nat) := [[w11,w5,w3,w19],[w5,w0,w3,w65],[w5,w127,w3,w19],[w128,w5,w0,w3],[w4,w10,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 5 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w9,w5,w0,w3,w19],[w5,w0,w3,w26,w19],[w4,w5,w0,w3,w19],[w10,w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 5) (nx := s12_x_3) (decHints s12_P 10 [439445885728]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 12 [2168448165412544992]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12385087956713516
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32]
def s13_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12681204150587666428
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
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
def s14_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17214709301288300262
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,5,6,7,9,10,11,13,14,15],[0,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,32,64,128,512,1024,2048,8192,16384,32768]
def s15_QM : List Nat := [1,8,16,256,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2784]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 10014469530089851642
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s16_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 16924521742831975130
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18446462603027742720,6,[3,2,0,1],true) := mkSlice (w := 16) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,5,[4,0,3,1],true) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,5,[1,4,0,2],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (3472328296227680304,4,[4,0,3],true) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (17361376567555522560,4,[0,3,1],true) := mkSlice (w := 20) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (6148914691236517205,4,[2,1,4,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(18446462603027742720,6,[3,2,0,1],true),(17361641481138401520,5,[4,0,3,1],true),(71777214294589695,5,[1,4,0,2],false),(281470681808895,5,[0,2,1,3],false),(3472328296227680304,4,[4,0,3],true),(14355442858917939,4,[4,0,2],false),(56294136361779,4,[3,0,2],false),(3689292520605548544,4,[2,3,0],true),(17361376567555522560,4,[0,3,1],true),(1095216660735,4,[1,0,2],false),(6148914691236517205,4,[2,1,4,3],false),(1229782938247303441,3,[2,4,3],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(3,0,3),(1,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,0,1),(0,4,2)]),(0,[(3,1,2),(2,4,0)]),(0,[(2,0,1),(3,4,2)]),(0,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,0,2),(2,4,3)]),(10,[(3,0,1)]),(1,[(2,0,2)]),(0,[(3,0,3),(3,0,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(3,0,2)]),(0,[(3,1,2),(1,4,0)]),(5,[(2,0,1)]),(1,[(0,0,2)]),(0,[(3,0,2),(1,4,1)]),(1,[(1,0,2),(0,4,1)]),(0,[(3,0,2),(1,0,3)]),(5,[(1,0,1)]),(0,[(3,0,1),(1,0,3)]),(0,[(3,1,2),(3,4,3)]),(0,[(2,0,1)]),(1,[(0,0,2),(1,4,3)]),(10,[(3,0,2)]),(1,[(0,0,2),(3,4,1)]),(0,[(1,0,1),(1,0,3)]),(0,[(3,0,3),(1,0,1)]),(0,[(1,0,1),(3,1,2)]),(1,[(3,0,2)]),(1,[(3,0,2),(2,0,2)]),(0,[(3,1,3),(2,0,1)]),(7,[(3,0,1)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,0,3),(0,1,2)]),(6,[(2,0,1),(1,3,2)]),(0,[(3,0,3),(0,1,2)]),(0,[(3,0,3),(3,1,2)]),(0,[(0,0,2),(2,2,3)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(5,[(0,0,2)]),(0,[(3,1,3),(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,6,7,9,11,12,13,14,15,16,17,18,19,20,22,23,25,27,29,30,31],[0,2,5,8,10,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s17_QM : List Nat := [1,4,32,256,1024,2097152,16777216,67108864,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 60 60 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,9,3,10,5,1,4,6,7,11,0,8,12,20,41,19],[24,25,23,22,14,31,46,61,21,60,27,36,18,64,110,133],[62,66,68,72,75,76,102,26,30,33,39,17,28,63,67,69],[73,74,78,80,82,86,116,155,45,158,171,174,185,13,79,81],[97,100,103,113,114,117,121,131,132,134,139,140,201,65,77,83],[84,87,88,89,91,95,96,98,105,108,111,112,115,118,123,135],[138,142,146,151,152,160,162,164,167,170,172,176,178,182,183,184],[47,200,209,29,85,90,93,94,104,106,107,109,34,119,120,122],[128,129,130,136,141,143,148,150,153,154,156,157,159,175,177,179],[180,181,186,190,191,193,202,203,204,205,208,210,43,16,70,71],[32,99,101,124,126,144,145,149,163,173,187,188,189,192,194,195],[196,197,198,199,206,207,211,213,214,250,44,37,92,125,127,137],[147,161,166,168,169,35,212,215,216,217,218,219,220,221,223,15],[376,40,165,49,50,226,231,243,246,248,249,251,252,255,256,258],[261,266,267,268,270,271,291,294,296,321,327,328,329,330,331,333],[334,339,48,345,346,349,370,54,38,52,42,51,222,224,227,228],[229,230,233,234,235,236,238,239,240,242,244]]
def s17_d_3 : List (List Nat) := [[w129,w130,w26,w19],[w131,w130,w26,w19],[w132,w0,w26,w16],[w131,w133,w19,w34],[w133,w3,w134,w34],[w135,w5,w3,w134],[w18,w17,w136,w137],[w18,w138,w136,w34],[w139,w140,w5,w3],[w141,w142,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [3775]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 10 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w18,w10,w143,w5,w19],[w129,w10,w5,w19,w34],[w129,w5,w3,w19,w37],[w129,w143,w5,w3,w19],[w130,w0,w26,w19,w65],[w129,w5,w26,w19,w34],[w129,w5,w3,w19,w137],[w129,w130,w5,w3,w19],[w144,w138,w0,w3,w34],[w145,w5,w3,w19,w34],[w5,w0,w3,w19,w146],[w147,w5,w3,w19,w34],[w148,w5,w26,w19,w34],[w149,w5,w3,w19,w34],[w66,w150,w5,w19,w34],[w18,w151,w5,w19,w34],[w18,w152,w5,w26,w19],[w66,w152,w5,w3,w19],[w18,w130,w26,w19,w16],[w31,w130,w3,w26,w19],[w86,w130,w0,w26,w16],[w130,w0,w153,w26,w19],[w131,w5,w26,w19,w34],[w18,w5,w154,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 7 [57363019688775403]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w18,w5,w26,w19,w155],[w66,w5,w3,w19,w155],[w110,w18,w17,w26,w34],[w110,w18,w130,w26,w19],[w132,w5,w0,w26,w19],[w31,w5,w3,w68,w34],[w4,w31,w130,w3,w19],[w18,w10,w156,w19,w34],[w5,w157,w0,w3,w34],[w43,w0,w3,w158,w34],[w5,w159,w3,w158,w34],[w5,w0,w3,w158,w160],[w31,w5,w3,w158,w34],[w17,w0,w3,w158,w137],[w5,w0,w3,w161,w158],[w138,w0,w3,w158,w34],[w18,w10,w43,w19,w34],[w5,w162,w159,w3,w34],[w131,w10,w5,w19,w34],[w18,w10,w5,w19,w160],[w43,w159,w3,w19,w34],[w43,w0,w153,w19,w34],[w5,w159,w3,w19,w163],[w5,w159,w3,w19,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 1 [92]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w5,w159,w3,w19,w137],[w130,w5,w159,w3,w19],[w148,w10,w5,w19,w34],[w18,w10,w164,w5,w19],[w86,w10,w164,w5,w0],[w18,w10,w152,w5,w19],[w18,w10,w165,w19,w137],[w18,w10,w5,w19,w155],[w18,w10,w17,w19,w137],[w86,w10,w17,w0,w137],[w10,w5,w0,w19,w166],[w167,w10,w130,w5,w19],[w139,w10,w130,w5,w0],[w81,w10,w130,w5,w19],[w10,w132,w5,w0,w19],[w18,w10,w5,w19,w161],[w18,w10,w5,w168,w19],[w18,w10,w169,w19,w34],[w18,w10,w170,w19,w34],[w18,w10,w171,w19,w34],[w18,w10,w172,w19,w34],[w18,w10,w5,w19,w173],[w18,w10,w174,w19,w34],[w18,w10,w175,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 3 [3089]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w18,w176,w5,w19,w34],[w18,w177,w5,w19,w34],[w18,w10,w138,w19,w34],[w18,w10,w178,w19,w34],[w86,w10,w138,w0,w34],[w5,w179,w3,w19,w34],[w148,w5,w3,w16,w34],[w180,w5,w3,w16,w34],[w148,w5,w3,w19,w137],[w18,w150,w5,w16,w34],[w18,w150,w5,w19,w137],[w148,w150,w5,w16,w34],[w148,w150,w5,w19,w137],[w31,w150,w5,w16,w34],[w31,w181,w5,w3,w34],[w180,w181,w5,w3,w34],[w18,w181,w5,w3,w34],[w182,w183,w5,w3,w19],[w18,w183,w5,w3,w19],[w18,w5,w136,w16,w34],[w131,w5,w3,w19,w137],[w5,w184,w3,w19,w137],[w5,w0,w3,w166,w16],[w131,w130,w5,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 3 [13338271]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w130,w5,w184,w3,w19],[w132,w5,w0,w3,w16],[w131,w5,w184,w19,w34],[w5,w184,w153,w19,w34],[w185,w5,w184,w19,w34],[w186,w31,w5,w3,w34],[w31,w43,w3,w19,w34],[w31,w5,w3,w187,w34],[w31,w133,w3,w19,w34],[w31,w5,w3,w134,w34],[w184,w133,w3,w19,w34],[w5,w184,w3,w134,w34],[w5,w184,w3,w19,w188],[w135,w5,w184,w3,w19],[w31,w124,w3,w19,w34],[w124,w0,w3,w16,w189],[w190,w5,w0,w19,w34],[w18,w5,w191,w19,w155],[w192,w5,w3,w19,w155],[w18,w5,w136,w19,w193],[w18,w5,w136,w19,w155],[w17,w0,w136,w3,w137],[w18,w17,w5,w136,w34],[w18,w5,w136,w19,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 10 [2270411436726299996,59074]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w18,w130,w5,w136,w19],[w18,w5,w136,w194,w34],[w195,w18,w5,w136,w34],[w81,w5,w136,w19,w34],[w138,w0,w136,w3,w34],[w110,w18,w17,w3,w137],[w110,w18,w138,w3,w34],[w196,w5,w0,w3,w19],[w17,w5,w0,w3,w166],[w18,w5,w3,w19,w197],[w198,w5,w3,w19,w137],[w139,w132,w5,w0,w3],[w18,w199,w5,w3,w19],[w18,w132,w5,w3,w19],[w200,w132,w5,w3,w19],[w140,w132,w5,w3,w19],[w132,w5,w30,w3,w19],[w18,w5,w21,w19,w78],[w18,w5,w21,w168,w19],[w18,w5,w3,w19,w201],[w18,w5,w3,w19,w202],[w203,w5,w3,w19,w34],[w18,w5,w204,w19,w34],[w18,w205,w5,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 8 [13244734094470561085,3]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w18,w5,w206,w19,w34],[w207,w0,w3,w19,w34],[w5,w0,w3,w19,w208],[w5,w0,w3,w19,w209],[w210,w43,w0,w3,w19],[w43,w0,w3,w19,w202],[w124,w159,w3,w19,w34],[w5,w159,w3,w19,w189],[w5,w159,w3,w19,w161],[w5,w106,w3,w19,w189],[w210,w124,w0,w3,w19],[w5,w106,w3,w19,w161],[w124,w0,w3,w19,w202],[w5,w106,w3,w194,w34],[w195,w5,w106,w3,w34],[w124,w0,w3,w211,w34],[w142,w5,w3,w19,w202],[w141,w5,w0,w3,w202],[w5,w212,w3,w19,w34],[w213,w5,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 2 [19789]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := ((s17_d_4_0 ++ (s17_d_4_1 ++ s17_d_4_2)) ++ ((s17_d_4_3 ++ s17_d_4_4) ++ (s17_d_4_5 ++ s17_d_4_6)))
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append s17_l_4_0 (LevelN_append s17_l_4_1 s17_l_4_2)) (LevelN_append (LevelN_append s17_l_4_3 s17_l_4_4) (LevelN_append s17_l_4_5 s17_l_4_6)))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 164 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w10,w143,w5,w0,w3,w19],[w18,w10,w9,w5,w19,w34],[w10,w5,w0,w19,w65,w34],[w5,w0,w3,w19,w65,w37],[w143,w5,w0,w3,w19,w65],[w129,w9,w5,w3,w19,w34],[w5,w0,w26,w19,w65,w34],[w5,w0,w3,w19,w65,w137],[w130,w5,w0,w3,w19,w65],[w18,w5,w3,w19,w65,w34],[w129,w5,w3,w19,w65,w34],[w129,w5,w3,w19,w34],[w5,w0,w214,w3,w65,w34],[w86,w5,w0,w3,w65,w34],[w144,w18,w5,w3,w19,w34],[w144,w5,w0,w3,w194,w34],[w144,w195,w5,w0,w3,w34],[w84,w5,w0,w3,w19,w37],[w18,w143,w9,w5,w3,w19],[w18,w143,w5,w3,w19],[w89,w5,w0,w19,w34],[w17,w9,w0,w26,w19,w34],[w130,w9,w0,w26,w19],[w90,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 62 [3280239820494932715,14418593008493354187,2245972008183366342,14220128861396847794,10514524192833974455,309152174944537]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w31,w9,w5,w3,w19,w34],[w5,w0,w3,w215,w19,w34],[w17,w9,w0,w3,w19,w137],[w216,w5,w0,w3,w19],[w18,w130,w9,w5,w3,w19],[w9,w0,w3,w156,w19,w34],[w9,w43,w0,w3,w19,w34],[w9,w5,w0,w3,w19,w161],[w5,w0,w3,w19,w217,w34],[w218,w5,w0,w3,w19,w34],[w9,w138,w0,w3,w19,w34],[w9,w5,w0,w219,w19,w34],[w5,w220,w3,w26,w19,w34],[w150,w5,w0,w26,w19,w34],[w151,w5,w0,w3,w19,w34],[w152,w5,w0,w3,w26,w19],[w18,w165,w5,w26,w19,w34],[w66,w165,w5,w3,w19,w34],[w130,w0,w3,w26,w19,w16],[w18,w5,w26,w19,w16,w34],[w66,w5,w3,w19,w16,w34],[w31,w5,w3,w26,w19,w34],[w86,w5,w0,w26,w16,w34],[w5,w0,w153,w26,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 68 [1015866663026453339,13971651460210831867,15739369063849956967,11280464969139330085,17857651130299665089,15309939229917678896,708208139720141689]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w128,w5,w0,w3,w16,w34],[w5,w0,w3,w154,w19,w34],[w5,w0,w3,w26,w19,w155],[w110,w17,w0,w3,w26,w34],[w110,w130,w0,w3,w26,w19],[w110,w18,w5,w26,w19,w34],[w110,w66,w5,w3,w19,w34],[w221,w5,w0,w26,w19,w34],[w18,w17,w5,w26,w19,w34],[w66,w17,w5,w3,w19,w34],[w86,w17,w5,w0,w26,w34],[w128,w17,w5,w0,w3,w34],[w130,w222,w5,w0,w26,w19],[w18,w130,w5,w26,w19],[w66,w130,w5,w3,w19],[w86,w130,w5,w0,w26,w19],[w128,w130,w5,w0,w3,w19],[w86,w5,w0,w223,w19,w34],[w86,w5,w0,w26,w19,w161],[w128,w5,w0,w3,w19,w224],[w10,w5,w93,w19,w34],[w5,w93,w3,w19,w16,w34],[w17,w5,w93,w3,w19,w34],[w130,w5,w93,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 52 [11158112246522987002,1594183360564033055,16220747236007139647,8210370560006102960,5569000028256008409,8949985]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w10,w5,w0,w19,w68,w34],[w5,w0,w3,w68,w16,w34],[w17,w5,w0,w3,w68,w34],[w130,w5,w0,w3,w19,w68],[w10,w5,w0,w68,w34],[w130,w5,w0,w3,w68],[w10,w89,w5,w0,w19,w34],[w4,w130,w0,w3,w19,w16],[w4,w31,w5,w3,w19,w34],[w130,w216,w5,w0,w3,w19],[w10,w0,w3,w156,w19,w34],[w10,w221,w5,w0,w19,w34],[w225,w5,w0,w3,w158,w34],[w18,w225,w10,w5,w19,w34],[w226,w5,w0,w3,w158,w34],[w18,w10,w5,w19,w158,w34],[w86,w10,w5,w0,w158,w34],[w5,w0,w3,w158,w16,w34],[w17,w5,w0,w3,w158,w34],[w5,w0,w3,w19,w158,w137],[w130,w5,w0,w3,w19,w158],[w18,w5,w3,w19,w158,w34],[w5,w0,w214,w3,w158,w34],[w86,w5,w0,w3,w158,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 39 [17514939724295340532,11814830472217024419,18104349493736054693,5833586119972879043,833134788017]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w5,w0,w3,w194,w158,w34],[w195,w5,w0,w3,w158,w34],[w10,w43,w0,w3,w19,w34],[w10,w5,w159,w3,w19,w34],[w10,w5,w0,w153,w19,w34],[w10,w5,w0,w3,w19,w160],[w226,w5,w162,w0,w3,w34],[w226,w18,w10,w5,w19,w34],[w226,w43,w0,w3,w19,w34],[w226,w5,w159,w3,w19,w34],[w5,w159,w3,w19,w34],[w226,w5,w0,w153,w19,w34],[w226,w5,w0,w3,w19,w163],[w226,w5,w0,w3,w19,w160],[w226,w5,w0,w3,w19,w137],[w226,w130,w5,w0,w3,w19],[w226,w18,w5,w3,w19,w34],[w10,w5,w227,w3,w19,w34],[w10,w150,w5,w0,w19,w34],[w10,w164,w5,w0,w3,w19],[w18,w10,w5,w162,w19,w34],[w86,w10,w5,w162,w0,w34],[w10,w222,w5,w0,w19,w34],[w18,w228,w10,w5,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 69 [8053551105973048943,1798923318472780743,18046189105716672367,18176437110204866515,17632349348249419747,17732062332757277393,17750472708839307507,2239348703683651588,1874340903880229631]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w18,w10,w5,w229,w19,w34],[w10,w5,w220,w3,w19,w34],[w10,w152,w5,w0,w3,w19],[w10,w165,w0,w3,w19,w137],[w18,w10,w165,w5,w19,w34],[w18,w10,w5,w19,w16,w34],[w31,w10,w5,w3,w19,w34],[w86,w10,w5,w0,w16,w34],[w10,w5,w0,w3,w19,w155],[w110,w18,w10,w5,w19,w34],[w10,w17,w0,w3,w19,w137],[w18,w10,w17,w5,w19,w34],[w86,w10,w17,w5,w0,w34],[w18,w10,w230,w5,w19,w34],[w18,w10,w5,w19,w137],[w86,w10,w5,w0,w19,w137],[w18,w10,w130,w5,w19,w34],[w10,w130,w5,w0,w231,w19],[w10,w130,w222,w5,w0,w19],[w18,w10,w130,w5,w3,w19],[w18,w10,w130,w5,w19],[w10,w130,w5,w0,w19,w85],[w86,w10,w130,w5,w0,w19],[w18,w10,w5,w214,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 60 [1449943889520103228,2860344060752754703,13641668334970475248,14414891121671657999,1017738581744947392,1528112595138978547,4968509366839520136,597979]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w86,w18,w10,w5,w19,w34],[w113,w18,w10,w5,w19,w34],[w232,w18,w10,w5,w19,w34],[w233,w18,w10,w5,w19,w34],[w234,w18,w10,w5,w19,w34],[w18,w10,w5,w194,w19,w34],[w195,w18,w10,w5,w19,w34],[w235,w10,w0,w3,w19,w34],[w10,w5,w236,w0,w19,w34],[w81,w10,w5,w19,w34],[w10,w124,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w161],[w86,w10,w43,w0,w19,w34],[w86,w10,w124,w0,w19,w34],[w86,w10,w5,w0,w19,w189],[w86,w10,w5,w0,w19,w161],[w86,w10,w5,w0,w194,w34],[w86,w195,w10,w5,w0,w34],[w5,w0,w3,w19,w237,w34],[w238,w5,w0,w3,w19,w34],[w239,w10,w5,w0,w19,w34],[w176,w5,w0,w3,w19,w34],[w177,w5,w0,w3,w19,w34],[w10,w138,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 57 [4937899342442881271,4104877777034882011,17820474393580475727,16159757754625488064,2464369443614691088,14254159067165030479,146226714930948]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w10,w178,w0,w3,w19,w34],[w5,w220,w3,w16,w34],[w5,w220,w3,w19,w137],[w148,w5,w3,w19,w34],[w148,w150,w5,w3,w19,w34],[w150,w5,w0,w3,w16,w34],[w150,w5,w0,w3,w19,w137],[w18,w150,w5,w3,w19,w34],[w18,w150,w5,w19,w34],[w148,w150,w5,w19,w34],[w150,w5,w0,w16,w34],[w150,w5,w0,w19,w137],[w18,w152,w5,w3,w19],[w181,w5,w0,w3,w16,w34],[w181,w5,w0,w3,w34],[w18,w165,w5,w3,w16,w34],[w31,w165,w5,w3,w16,w34],[w183,w5,w0,w3,w19],[w18,w165,w5,w3,w19,w137],[w148,w18,w5,w3,w19,w34],[w110,w31,w5,w3,w19,w34],[w5,w0,w136,w3,w16,w34],[w110,w18,w5,w3,w16,w34],[w110,w31,w5,w3,w16,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 128 [4543979395702989871,3935894294508921747,141673120284505759,17912213553673385787,34524091569347329,10121624055702321487,17814959995565526844,8006049623505969828,8645772173085041562,8588222718983981067,17964668677927441807,17416922996370509748,17351330442696389574,6590895993018052865,526183313259]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w18,w5,w3,w19,w16,w137],[w31,w5,w3,w19,w16,w137],[w31,w5,w3,w19,w137],[w5,w0,w214,w3,w16,w137],[w86,w5,w0,w3,w16,w137],[w5,w0,w153,w3,w19,w137],[w18,w130,w5,w3,w19,w16],[w31,w130,w5,w3,w19,w16],[w31,w130,w5,w3,w19],[w86,w130,w5,w0,w3,w16],[w130,w5,w0,w153,w3,w19],[w232,w18,w5,w3,w16,w34],[w233,w18,w5,w3,w16,w34],[w131,w18,w5,w3,w19,w34],[w131,w5,w3,w19,w16,w34],[w131,w5,w3,w19,w34],[w240,w18,w5,w3,w19,w34],[w5,w14,w3,w19,w16,w34],[w18,w5,w214,w3,w16,w34],[w86,w18,w5,w3,w16,w34],[w18,w5,w153,w3,w19,w34],[w5,w184,w3,w19,w16,w34],[w241,w31,w5,w3,w16,w34],[w31,w5,w214,w3,w16,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 62 [6617187734576482607,17934725220727318200,6626198958520389010,17549701325891243867,13750663147517958208,813827503976860114,3392890205072540856,429946]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w86,w31,w5,w3,w16,w34],[w31,w5,w153,w3,w19,w34],[w31,w5,w3,w19,w242,w34],[w226,w31,w5,w3,w19,w34],[w185,w31,w5,w3,w19,w34],[w131,w31,w5,w3,w19,w34],[w31,w5,w3,w243,w19,w34],[w244,w31,w5,w3,w19,w34],[w31,w5,w184,w3,w19,w34],[w5,w184,w3,w19,w34],[w241,w31,w5,w3,w19,w34],[w31,w5,w3,w19,w85,w34],[w86,w31,w5,w3,w19,w34],[w186,w5,w0,w3,w16,w34],[w123,w0,w3,w19,w16,w34],[w41,w0,w3,w19,w16,w34],[w81,w5,w3,w19,w16,w34],[w5,w0,w153,w19,w85,w34],[w43,w0,w3,w19,w16,w34],[w124,w0,w3,w19,w16,w34],[w86,w5,w0,w153,w19,w34],[w86,w43,w0,w3,w16,w34],[w86,w124,w0,w3,w16,w34],[w86,w5,w0,w3,w16,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 64 [18099758757006587935,7735919672988228529,13094170788062222895,17777316838590578390,3408079179513539448,2047831033227309757,7562224766702792491,2297677072500933066,136899022765]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w86,w5,w0,w3,w161,w16],[w86,w5,w0,w153,w16,w34],[w86,w185,w5,w0,w16,w34],[w5,w0,w153,w19,w242,w34],[w131,w5,w153,w3,w19,w34],[w245,w5,w3,w19,w16,w34],[w5,w159,w3,w19,w16,w34],[w226,w185,w5,w0,w19,w34],[w5,w246,w3,w19,w16,w34],[w5,w0,w3,w191,w19,w155],[w110,w18,w5,w191,w19,w34],[w110,w192,w5,w3,w19,w34],[w5,w0,w136,w3,w19,w193],[w5,w0,w136,w3,w19,w155],[w110,w18,w5,w136,w19,w34],[w17,w5,w0,w136,w3,w34],[w5,w0,w136,w3,w19,w137],[w130,w5,w0,w136,w3,w19],[w18,w5,w136,w3,w19,w34],[w18,w5,w136,w19,w34],[w5,w0,w136,w19,w85,w34],[w86,w5,w0,w136,w19,w34],[w5,w0,w136,w3,w194,w34],[w195,w5,w0,w136,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 48 [2247149597128061681,16641322895333061812,6882327080317419761,6860654861159105522,17383757054155775796,18029020087401668421,603209573]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w110,w18,w5,w3,w19,w193],[w110,w18,w5,w3,w19,w155],[w18,w5,w3,w19,w155],[w110,w17,w0,w3,w137],[w110,w18,w17,w5,w3,w34],[w110,w18,w5,w3,w19,w137],[w110,w18,w130,w5,w3,w19],[w247,w18,w5,w3,w19,w34],[w248,w18,w5,w3,w19,w34],[w110,w18,w5,w3,w194,w34],[w110,w195,w18,w5,w3,w34],[w110,w41,w0,w3,w19,w34],[w110,w81,w5,w3,w19,w34],[w110,w43,w0,w3,w19,w34],[w110,w5,w0,w3,w249,w34],[w110,w5,w0,w3,w211,w34],[w110,w5,w138,w0,w3,w34],[w110,w138,w0,w3,w34],[w221,w5,w0,w3,w19,w44],[w221,w5,w0,w3,w19,w137],[w18,w221,w5,w3,w19,w34],[w18,w17,w5,w3,w19,w137],[w86,w17,w5,w0,w3,w137],[w250,w18,w5,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 85 [17906505906929542641,6888567038826065745,4547246879074618931,5039828127442777333,13123302336060526395,2589764083064209597,17524970361155753823,4897603707328324435,4572834359341430079,13655124555097961269,36230698876506383]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w233,w18,w17,w5,w3,w34],[w86,w18,w17,w5,w3,w34],[w86,w251,w5,w0,w3,w34],[w86,w17,w5,w0,w3,w189],[w18,w252,w5,w19,w34],[w253,w18,w5,w3,w19,w34],[w113,w18,w5,w3,w19,w137],[w20,w18,w5,w3,w19,w137],[w232,w18,w5,w3,w19,w137],[w233,w18,w5,w3,w19,w137],[w5,w0,w3,w156,w19,w137],[w5,w43,w0,w3,w19,w137],[w86,w5,w0,w3,w19,w166],[w5,w0,w3,w19,w166],[w254,w18,w5,w3,w19,w34],[w167,w130,w5,w3,w19],[w139,w130,w5,w0,w3],[w18,w130,w222,w5,w3,w19],[w254,w18,w130,w5,w3,w19],[w113,w18,w130,w5,w3,w19],[w20,w18,w130,w5,w3,w19],[w233,w18,w130,w5,w3,w19],[w86,w18,w130,w5,w3,w19],[w41,w130,w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 65 [913009134742317623,3566581580256185371,18324903828641908216,17460193377975887367,3814796526577980309,12806753822848378897,111005951145289722]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w81,w130,w5,w3,w19],[w86,w132,w5,w0,w3,w19],[w132,w5,w0,w3,w19],[w130,w5,w43,w0,w3,w19],[w20,w113,w5,w3,w19,w34],[w113,w18,w5,w21,w19,w34],[w18,w5,w3,w19,w255,w34],[w113,w18,w5,w3,w19,w78],[w113,w18,w5,w168,w3,w19],[w18,w5,w168,w3,w19],[w113,w232,w5,w3,w19,w34],[w113,w234,w5,w3,w19,w34],[w20,w18,w5,w6,w19,w34],[w18,w5,w3,w19,w75,w34],[w233,w20,w5,w3,w19,w34],[w18,w5,w169,w3,w19,w34],[w18,w170,w5,w3,w19,w34],[w18,w5,w171,w3,w19,w34],[w18,w172,w5,w3,w19,w34],[w233,w18,w5,w3,w19,w256],[w233,w18,w5,w3,w19,w173],[w18,w5,w3,w19,w173],[w233,w18,w5,w3,w194,w34],[w233,w195,w18,w5,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 95 [17545836366643913096,3485580464785584967,9197558137516062079,17343582513816434678,5442312868098255735,5424385934039576756,17873464965181190799,8104240106072946582,1006698612690747572,9179737028303522707,65177264371592]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w18,w5,w174,w3,w19,w34],[w18,w175,w5,w3,w19,w34],[w18,w5,w3,w156,w19,w34],[w235,w18,w5,w3,w19,w34],[w18,w5,w43,w3,w19,w34],[w18,w124,w5,w3,w19,w34],[w86,w18,w5,w3,w19,w161],[w18,w5,w3,w19,w161],[w257,w18,w5,w3,w19,w34],[w18,w5,w3,w19,w211,w34],[w258,w18,w5,w3,w19,w34],[w259,w18,w5,w3,w19,w34],[w18,w5,w138,w3,w19,w34],[w18,w178,w5,w3,w19,w34],[w18,w5,w219,w19,w34],[w198,w5,w3,w156,w19,w34],[w198,w5,w3,w19,w34],[w144,w43,w0,w3,w19,w34],[w144,w5,w0,w3,w19,w189],[w144,w5,w0,w3,w19,w161],[w5,w43,w0,w3,w19,w189],[w5,w43,w0,w3,w19,w161],[w5,w43,w0,w3,w19,w260],[w261,w5,w43,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 91 [795730518036926219,15780678592361119988,8394903635870843056,4553967739835822192,6845673211468154758,13024558968221499579,18060612566905716912,9651975648314477781,7347053793042653035,1534879409264447]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w86,w5,w159,w3,w19,w34],[w226,w124,w0,w3,w19,w34],[w226,w5,w0,w3,w19,w189],[w226,w5,w0,w3,w19,w161],[w124,w5,w0,w3,w19,w189],[w124,w5,w0,w3,w19,w161],[w86,w5,w106,w3,w19,w34],[w5,w106,w3,w19,w34],[w124,w5,w0,w3,w194,w34],[w195,w124,w5,w0,w3,w34],[w5,w0,w82,w3,w19,w189],[w233,w5,w0,w3,w19,w189],[w86,w210,w5,w0,w3,w19],[w86,w5,w0,w3,w19,w202],[w5,w0,w3,w19,w202],[w86,w5,w0,w3,w211,w34],[w86,w5,w138,w0,w3,w34],[w262,w5,w3,w19,w211,w34],[w262,w5,w3,w19,w34],[w5,w0,w263,w3,w19,w34],[w5,w0,w204,w3,w19,w34],[w5,w264,w0,w3,w19,w34],[w265,w5,w0,w3,w19,w34],[w205,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 93 [18329572398728674623,13329105775071297286,3824413462079980024,15633702092051152893,10369810219236129919,4058579926558894335,1574279920215913974,11471125124829569251,13225445169764043250,6594879930821058437,6874018463378024312,12]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w5,w0,w3,w206,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 164) (nx := s17_x_4) (decHints s17_P 4 [1671408991]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := ((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ s17_d_5_3)) ++ ((s17_d_5_4 ++ s17_d_5_5) ++ (s17_d_5_6 ++ s17_d_5_7))) ++ (((s17_d_5_8 ++ s17_d_5_9) ++ (s17_d_5_10 ++ s17_d_5_11)) ++ ((s17_d_5_12 ++ s17_d_5_13) ++ (s17_d_5_14 ++ (s17_d_5_15 ++ s17_d_5_16)))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 s17_l_5_3)) (LevelN_append (LevelN_append s17_l_5_4 s17_l_5_5) (LevelN_append s17_l_5_6 s17_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_8 s17_l_5_9) (LevelN_append s17_l_5_10 s17_l_5_11)) (LevelN_append (LevelN_append s17_l_5_12 s17_l_5_13) (LevelN_append s17_l_5_14 (LevelN_append s17_l_5_15 s17_l_5_16)))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 385 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w10,w9,w5,w0,w3,w19,w34],[w10,w9,w5,w0,w19,w34],[w9,w5,w0,w3,w19,w65,w34],[w5,w0,w3,w19,w65,w34],[w144,w5,w0,w3,w19,w34],[w84,w9,w5,w0,w3,w19,w34],[w9,w5,w0,w3,w19,w37],[w143,w9,w5,w0,w3,w19,w34],[w143,w9,w5,w0,w3,w19],[w143,w5,w0,w3,w19],[w9,w5,w0,w26,w19,w34],[w9,w5,w0,w3,w19,w16,w34],[w17,w9,w5,w0,w3,w19,w34],[w9,w5,w0,w3,w19,w137],[w130,w9,w5,w0,w3,w19,w34],[w130,w9,w5,w0,w3,w19],[w18,w9,w5,w3,w19,w34],[w9,w5,w0,w214,w3,w19,w34],[w86,w9,w5,w0,w3,w19,w34],[w9,w5,w0,w3,w194,w19,w34],[w195,w9,w5,w0,w3,w19,w34],[w165,w5,w0,w3,w26,w19,w34],[w5,w0,w3,w26,w19,w16,w34],[w110,w5,w0,w3,w26,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 351 [16185951018072060160,3254296870123246001,2315018830698640428,11658161493280324669,13103439097776687644,1993289603675597572,7390659421402937769,17951852557648376809,15643547501010686769,16253931827835903890,9879632152295773779,9014958616631590585,16938480102061466982,1374475859522388451,10685099544926569472,17951358910385622928,14741007211337841473,3573766524075065587,12509044928172079421,9879638510193237529,1986541642311286713,914477076336756511,15037812830467577755,12858324265803648903,12866951395133670036,2726999470429060898,4568437562461975089,7326277006621145451,10839913748931562271,15273800887935399439,3323411282337452532,18383478244692787888,38914232066]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w17,w5,w0,w3,w26,w19,w34],[w130,w5,w0,w3,w26,w19],[w18,w5,w26,w19,w34],[w66,w5,w3,w19,w34],[w86,w5,w0,w26,w19,w34],[w128,w5,w0,w3,w19,w34],[w5,w93,w3,w19,w34],[w5,w0,w3,w19,w68,w34],[w5,w0,w3,w68,w34],[w5,w0,w3,w266,w34],[w5,w0,w3,w267,w19],[w4,w10,w5,w0,w19,w34],[w4,w5,w0,w3,w19,w16,w34],[w4,w17,w5,w0,w3,w19,w34],[w4,w130,w5,w0,w3,w19],[w225,w10,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w158,w34],[w5,w0,w3,w19,w158,w34],[w226,w10,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 376 [16077640653328225008,17357195061250101115,11320160453366535732,1485925106566953745,1463411079223806735,4629209514811535118,1112659652408008256,4747178883817544664,8006843667021078558,4968281420432659447,1009526791273846240,2521522146027804401,13673510170511028977,10308266086510119458,2164101745391826531,10831039796156163089,5336213655391180623,10721330117647655006,2179746819868892687,16457655100544928330,16276283160685129217,2167885491119081714,4468465909624603108,136267036750660066,16590700153198175774,10183465720786984513,9582832135007322256,13348428259360576480,8597162713246797623,1594156558400105999,17429361642733416841,1265987666253745986,11886740128516738841,10315265865744853615,144894726511834357,12596230950957021231,12722910624678333164,15160618304370864882,17811570438303913470,880562]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w226,w5,w0,w3,w19,w34],[w10,w5,w162,w0,w3,w19,w34],[w228,w10,w5,w0,w3,w19,w34],[w10,w5,w229,w0,w3,w19,w34],[w10,w165,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w16,w34],[w110,w10,w5,w0,w3,w19,w34],[w10,w17,w5,w0,w3,w19,w34],[w10,w230,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w137],[w10,w130,w5,w0,w3,w19,w34],[w10,w130,w5,w0,w3,w19],[w18,w10,w5,w3,w19,w34],[w18,w10,w5,w19,w34],[w10,w5,w0,w214,w3,w19,w34],[w10,w5,w0,w19,w85,w34],[w86,w10,w5,w0,w3,w19,w34],[w86,w10,w5,w0,w19,w34],[w10,w5,w0,w3,w194,w19,w34],[w195,w10,w5,w0,w3,w19,w34],[w5,w220,w3,w19,w34],[w5,w0,w268,w19,w34],[w150,w5,w0,w3,w19,w34],[w150,w5,w0,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 450 [3132520411308084271,17792722623305591339,13825540023773095304,17315900431656612594,4545598704868258048,17316153587537409553,4554250000867984485,6863783811308766964,9155989699573053175,5693329414742480880,11961473920564954618,9435913727177717777,17527743775644204591,16228705490151013253,456376857078614000,18122790931546444095,9156169719453686011,17906047115069061110,64357322024099683,830899826046585614,891580721172101131,5647413443389623647,9172002048756213242,10355729239144095562,17680869654160987893,17412597721116774211,8003305514275959095,9179166055663917856,10428351156567655931,4595906102494830352,14479591766427314952,68117863356891853,4576776425420329618,18108727813736034312,18113275333161972277,17650233600343449369,16096321558560372306,429195725316776416,12824314891557336418,14930292745215043065,2193783781778198070,2162260203307676130,2180272450593231330,16103367654686729696,6205961260058507488,14927127093032581477,16365565167090788152,16077420764777648929,17447480548281974240,2170985489785479868,53354983]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w152,w5,w0,w3,w19],[w165,w5,w0,w3,w16,w34],[w165,w5,w0,w3,w19,w137],[w18,w165,w5,w3,w19,w34],[w110,w5,w0,w3,w19,w16,w34],[w110,w5,w0,w3,w16,w34],[w5,w0,w3,w19,w16,w137],[w130,w5,w0,w3,w19,w16],[w18,w5,w3,w19,w16,w34],[w31,w5,w3,w19,w16,w34],[w31,w5,w3,w19,w34],[w5,w0,w214,w3,w16,w34],[w5,w0,w3,w19,w16,w85,w34],[w86,w5,w0,w3,w19,w16,w34],[w86,w5,w0,w3,w16,w34],[w5,w0,w153,w3,w19,w16,w34],[w5,w0,w153,w3,w19,w34],[w5,w0,w3,w19,w16,w242,w34],[w226,w5,w0,w3,w19,w16,w34],[w185,w5,w0,w3,w19,w16,w34],[w110,w5,w0,w3,w191,w19,w34],[w110,w5,w0,w136,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 477 [17950910382074062182,3300908118546053478,14951091916999436654,8327686693284011819,17416414878264949919,10156477060235146092,1972310509592919247,2006900859594817433,9155242398537692527,8133632851489110519,17903797199916825039,11461235125186334684,11488931378263454653,2997746958997762606,10606169656847874450,8004851122004222867,16075308697356693377,17487331650324790768,8906182925599498042,13571129306238047502,17631583680161070863,18410591579744994295,2158824234298585117,17798752907007349088,5165464915328073757,1222462647272687791,5400289904980622495,1094093311241288111,16098952544311476220,18229013425855967505,135071764813646583,5845096248992931315,17875314072937173471,13310025540798820329,11609707747857004408,9012230349869748703,7735877302173687691,17921922916330632479,7736039628174964713,152558414628913631,2789799059592165047,16103094848733245993,3674957215772254993,17866094133701124575,8124313460752925,12694250360407895851,10437921306205700663,3305036991870607839,2440865364713406610,15397590462855373820,15140525879896943357,17633474300514262784,2440900549090103581,16114723063272100607,13424004234691342593,80489438114946548,16097367040230341935,5453600700428383521,17446365728007918047,17808110322660925936,15201638717412847814,5414671743085392351,17357468865128252283,16092238818124051229,18419609257149167153,45913377324630813]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w5,w0,w136,w3,w19,w34],[w110,w5,w0,w3,w19,w193],[w110,w5,w0,w3,w19,w155],[w5,w0,w3,w19,w155],[w110,w17,w5,w0,w3,w34],[w110,w5,w0,w3,w19,w137],[w110,w130,w5,w0,w3,w19],[w110,w18,w5,w3,w19,w34],[w110,w5,w0,w3,w19,w85,w34],[w110,w86,w5,w0,w3,w19,w34],[w110,w5,w0,w3,w194,w34],[w110,w195,w5,w0,w3,w34],[w221,w5,w0,w3,w19,w34],[w17,w5,w0,w3,w19,w137],[w18,w17,w5,w3,w19,w34],[w86,w17,w5,w0,w3,w34],[w252,w5,w0,w3,w19,w34],[w18,w230,w5,w3,w19,w34],[w18,w5,w3,w19,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 501 [16119260475020608002,2223561858954951729,13745155332194054623,16134972780719724034,13338267035933471297,3905601195462300048,13482444804863529881,10750619631882875662,4121800071141994975,10649076342777306907,17503334945280372863,6800966631937303581,11182965191286378281,3745573882626779427,16073796296690043895,4588949844063394865,16084903740906926515,2157533773149976048,3716472649913940435,8953683018345791259,11753815449033111255,9853453716890202591,9602201119148491231,9183261307069415903,13784377987119385598,10534460490560691973,3098635224947311071,13515673975771753200,5899473748041888291,8339301737607576354,2463721588336080063,6607697507209967551,2537023984472290101,13489331312577690546,2306092218148109760,17379221847239106038,2487427316814307236,5899452969909192627,12468480068774355767,17334130643693680735,14095127519710711691,5899449931296273532,12747303633923050364,13794736178974152816,8760316142112699320,144921284535251495,12391436392904929074,6206860127942365189,1180469841058928997,796719414617867875,9491061465382183048,2157479421472200839,17357067317093010470,12758914768485238301,17415377923901100208,1202658879676661531,285936398]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w5,w0,w214,w3,w19,w137],[w86,w5,w0,w3,w19,w137],[w222,w5,w0,w3,w19,w34],[w18,w130,w5,w3,w19,w34],[w130,w5,w0,w3,w231,w19],[w130,w222,w5,w0,w3,w19],[w18,w130,w5,w3,w19],[w130,w5,w0,w3,w19,w85],[w86,w130,w5,w0,w3,w19],[w113,w18,w5,w3,w19,w34],[w20,w18,w5,w3,w19,w34],[w232,w18,w5,w3,w19,w34],[w233,w18,w5,w3,w19,w34],[w234,w18,w5,w3,w19,w34],[w18,w5,w214,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 469 [17875687074127289843,1014807318688249868,17914808552081919507,2157476207569510297,17559332575072088454,9945443510938112923,1217754302818444968,1612677005168742719,9804633826647733382,9158218842039650315,7498924463427256709,6442383006577583745,7737710911390083153,7045351596870537526,2198132196779319649,16077436700178113382,16108920530433949025,12747626792328281953,9331706552855165619,17397954808107590111,13784097573596295600,3897318039868388274,12326694256828289521,3550839755006640515,8205335809287598561,17915274726785573686,3671332964539350987,1241797004952795999,8769800529248541171,13506822529380676063,5580487207587613456,2158604237198875124,2157894785727390967,1099021104095535094,795878789988081522,12818414548514265592,16101618202134846969,8377210378746033025,17602088583053674251,4878631908751302551,12634881687311301492,9358343992374730232,9358348642073383095,4877649584425393993,16124326991890458612,18050954265016268129,2159696052369274909,2158428752454568152,2260600872825382135,16101565255574361160,11167905663804112513,8072826263578295063,94464]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w86,w18,w5,w3,w19,w34],[w18,w5,w3,w194,w19,w34],[w195,w18,w5,w3,w19,w34],[w5,w0,w3,w156,w19,w34],[w235,w5,w0,w3,w19,w34],[w123,w5,w0,w3,w19,w34],[w41,w5,w0,w3,w19,w34],[w81,w5,w3,w19,w34],[w144,w86,w5,w0,w3,w19,w34],[w86,w5,w43,w0,w3,w19,w34],[w5,w43,w0,w3,w19,w34],[w226,w86,w5,w0,w3,w19,w34],[w86,w124,w5,w0,w3,w19,w34],[w124,w5,w0,w3,w19,w34],[w86,w5,w0,w3,w19,w189],[w86,w5,w0,w3,w19,w161],[w5,w0,w3,w19,w161]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 459 [16137224924131314340,16071958049759195537,6846667992464327313,1216107960107772669,9358326408083148401,2158791985358379034,1256522403966580585,10511195403938434680,615183213367779207,12819227554114115598,13779615117441768947,9365086408835930133,8134457630780171823,13339089970786107871,2450556516378120671,15780782932918424928,8530677896195400336,8134507040990789527,3317539529550692831,461916179491045897,2164294189223639326,6152528334122165322,16077322087546155014,16185970321067606897,2440806408732927136,320282437567716852,17516151169650988894,18415746543617956125,2157402203280627997,3539865119053680410,12676968836592578347,8583288464564624892,17735177669092167114,15881445036238645789,15974061865337655775,7646537817937605404,2158809578190905823,145428133701607306,13378393638361953042,2954522616976252401,7390659421611624718,16821540517089241371,2160779900802167217,11664052683854176218,2161342850527796726,18414961672437566458,1202987901095227933,1881941221290414878,13824916821955289567,16071651001758725005,2161093616366205985,1266058949324509993,1036586437297716367,1377646186040521448,386579]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w86,w5,w0,w3,w194,w34],[w86,w195,w5,w0,w3,w34],[w5,w269,w0,w3,w19,w34],[w270,w5,w0,w3,w19,w34],[w5,w271,w3,w19,w34],[w5,w0,w3,w272,w19],[w5,w273,w0,w3,w19,w34],[w274,w5,w0,w3,w19,w34],[w5,w275,w3,w19,w34],[w5,w0,w3,w19,w211,w34],[w258,w5,w0,w3,w19,w34],[w239,w5,w0,w3,w19,w34],[w5,w138,w0,w3,w19,w34],[w178,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 431 [16506275545070296988,1671156183590367536,2160250138983010560,5846432138910556122,17375503094085967669,1306571731353284905,1031713413439046819,4944954650043352675,460227329619271178,2171262915896873504,2180272875215270625,7018330062774478304,16303630873801122318,16579495282184715776,5864305878748513440,5332286149740226062,6982011137726697636,136234327187062798,1011622054516089630,17447479722843184714,10511244190520762987,16094490642845508213,17328476923736565425,2791991135464566841,11130543289787579234,1033968787649584896,10849698676979409126,5920676228837781983,7002236564785947904,9828581058636026343,16083570188326075455,2160189195925874001,2474108223852839083,1047247302514763212,9972718676349148982,10530914267290405288,10823078964115955941,2568878182]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w5,w0,w219,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 385) (nx := s17_x_5) (decHints s17_P 29 [6996939785974259193,5793503916723178122,438911193605]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ (s17_d_6_7 ++ s17_d_6_8))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 s17_l_6_8))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 155 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w9,w5,w0,w3,w19,w34],[w5,w0,w3,w26,w19,w34],[w4,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w34],[w165,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w16,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 155) (nx := s17_x_6) (decHints s17_P 406 [11826726541364707552,17494564101355719659,8952401061609902625,12745247351105078486,15086242418337488062,2374712294443534790,9008077906065498356,280504181778812944,2278048388660200303,15007085309368291828,5052761748164708874,17356912410777411678,135389808743735425,11664503303267426544,4549163496484326922,16484289542314335755,5834890475409976835,1576363515206300385,13743369684982489118,13580312271312068860,17660046604781221647,1012393699165554403,17564126378813491743,11189491795652440561,5311077749773044144,5702384652379231387,5697529548708525298,2171631612703261220,2950456063914271402,4104505847408634223,2688419452676968935,8427051900990337838,3666526246228881890,2283881176852117687,3666722827637444398,8698904857051614331,13436685719798296459,17892673276493925288,2301608992393705288,17340822634106098928,17544752221369339830,6320295353233964224,406907]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w110,w5,w0,w3,w19,w34],[w17,w5,w0,w3,w19,w34],[w230,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w137],[w130,w5,w0,w3,w19,w34],[w130,w5,w0,w3,w19],[w18,w5,w3,w19,w34],[w5,w0,w214,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 155) (nx := s17_x_6) (decHints s17_P 436 [14530860485814415586,13906112572334037234,6437267827768999183,2276448354289746675,5705233624318627732,14972161134755033901,4034225222437567615,6855529470475699698,2822112862178062897,4478424247606061582,5833603578995287333,16407443792110740028,2193501998545841776,1031854408973087202,17727857973732476582,9283437398869812857,9673259089096939806,5850512251060457262,1251168533382892382,15398649692470702127,15200333785673435984,9868483163908632331,11594102341159196913,16588489033697853670,4039466551135790368,5902245687908984094,6209995842908466774,17507328511773650518,11277243093976803062,4385959824857364799,4039025242960613592,4701550612108486131,1469849503413956842,17820670139573275332,2102925457560129346,1157482210722320381,1019070537001944048,1080918826816579423,3569367896948929066,4557650803655387683,2368925437816741410,72073124742767886,3334657]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w5,w0,w3,w19,w85,w34],[w86,w5,w0,w3,w19,w34],[w276,w5,w0,w3,w19,w34],[w5,w0,w277,w3,w19,w34],[w278,w5,w0,w3,w19,w34],[w5,w0,w3,w194,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 155) (nx := s17_x_6) (decHints s17_P 357 [432080728745705956,6858438520462147330,16186113266337070594,16149910344761884832,22606371687104985,1096620320887064927,3044963150664255479,3825058562354241550,564107864935720831,5693097713190504223,4553588860112547545,1451410547382689088,7201819858493776436,17357073010041942817,766140621156032709,16570432223981732398,4468465909624603108,2162358948933280802,1612676856019436002,11999461200856232192,7270362876265661542,16501471954147893602,17357040024698414339,6530748281629221031,2181155233289265166,2180833359932830176,2186003183826920165,4543616417776333287,7126138678331600679,8206300084254798567,195891194421465314,5917261717362176482,590]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w195,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 155) (nx := s17_x_6) (decHints s17_P 68 [9702662284693270758,16561976660323639526,3622285089310274849,17904209177432698638,3545004594569966096,814887993680159]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((s17_d_7_0 ++ s17_d_7_1) ++ (s17_d_7_2 ++ s17_d_7_3))
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append s17_l_7_0 s17_l_7_1) (LevelN_append s17_l_7_2 s17_l_7_3))
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 21 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 21) (nx := s17_x_7) (decHints s17_P 33 [2446231771134472682,5112552412145270124,12437936518677971690,39781640520946463]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 16918593107414149834
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,4,16,32,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12442509728149187756
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,128]
def s19_QM : List Nat := [1,2,16,64]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 202102117111825102
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,64,128,512]
def s20_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 787579002338282222
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s21_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 2908130946733294
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (868082074056920076,3,[3,4,0],true) := mkSlice (w := 2) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (16557098929935,3,[1,0,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,5,[1,0,3,4],false),(281470681808895,5,[1,2,0,3],false),(3472328296227680304,4,[0,3,4],false),(56294136361779,4,[2,0,3],false),(264913582878960,4,[1,0,3],false),(14757395258967641292,4,[4,3,0,2],true),(1085102592571150095,4,[1,0,4,3],false),(71777214294589695,4,[0,1,2,4],false),(868082074056920076,3,[3,4,0],true),(16557098929935,3,[1,0,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(2,0,2)]),(0,[(0,0,2)]),(5,[(1,0,1)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,0,2),(1,4,3)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,2),(3,0,2)]),(0,[(3,0,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(1,2,3),(0,4,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,10,12,14,17,19],[0,4,8,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,1024,4096,16384,131072,524288]
def s22_QM : List Nat := [1,16,256,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 23 23 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,1,5,8,4,3,7,6,9,23,24,11,35,26,27],[28,31,34,12,25,10,30,32,33,37,40,16,47,70,29,15],[36,38,39,41,43,54,59,13,21,42,44,45,46,48,49,50],[60,61,62,63,64,65,66,67,20,69,72,14,17,18,19,22],[51,52,53,55,56,57,58,68,71,73,74,75,76,77,78,79],[80,81,82,83,84,85,86,87,88,89]]
def s22_d_3 : List (List Nat) := [[w110,w0,w279,w137],[w110,w280,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w5,w2,w3,w19,w281],[w282,w5,w3,w19,w137],[w282,w5,w283,w19,w34],[w282,w284,w5,w3,w19],[w285,w2,w3,w19,w34],[w286,w2,w3,w19,w34],[w287,w5,w3,w19,w34],[w5,w3,w19,w281,w288],[w5,w3,w19,w281,w289],[w181,w5,w0,w3,w34],[w165,w5,w0,w153,w34],[w165,w5,w0,w279,w34],[w110,w5,w0,w153,w34],[w290,w5,w3,w19,w34],[w110,w0,w3,w137,w291],[w110,w5,w3,w292,w34],[w110,w5,w0,w279,w34],[w5,w0,w293,w19,w137],[w5,w0,w279,w19,w137],[w280,w5,w3,w19,w34],[w5,w0,w3,w19,w294]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 6 [195693475]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 21 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w165,w5,w2,w3,w19,w34],[w5,w2,w3,w19,w16,w34],[w110,w5,w2,w3,w19,w34],[w17,w5,w2,w3,w19,w34],[w5,w2,w3,w19,w34,w137],[w295,w5,w2,w3,w19,w34],[w5,w296,w2,w3,w19,w34],[w112,w5,w2,w3,w19,w34],[w5,w3,w19,w34,w297],[w282,w5,w2,w3,w19,w34],[w282,w5,w3,w19,w34],[w5,w2,w3,w19,w34,w291],[w284,w5,w2,w3,w19,w34],[w5,w22,w3,w19,w34],[w5,w0,w3,w19,w65,w34],[w5,w0,w3,w19,w158,w34],[w5,w220,w3,w19,w34],[w150,w5,w0,w19,w34],[w5,w0,w3,w19,w34,w281],[w5,w0,w3,w19,w281],[w165,w5,w0,w3,w16,w34],[w165,w5,w3,w19,w34,w288],[w86,w165,w5,w0,w3,w34],[w165,w5,w0,w3,w34,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 21) (nx := s22_x_4) (decHints s22_P 74 [7279237066110178843,11226348561284094313,7591744315137002328,1122460636529819707,12989729362239269776,3627679983070917830,1969]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w110,w5,w0,w3,w16,w34],[w0,w3,w19,w16,w34,w137],[w295,w0,w3,w19,w16,w34],[w5,w3,w19,w16,w34,w288],[w5,w0,w153,w19,w16,w34],[w5,w0,w153,w19,w34],[w185,w5,w0,w19,w16,w34],[w5,w0,w3,w19,w34,w298],[w299,w5,w0,w3,w19,w34],[w110,w5,w115,w3,w19,w34],[w5,w115,w3,w19,w34],[w5,w0,w3,w19,w34,w193],[w300,w5,w0,w3,w19,w34],[w110,w17,w5,w0,w3,w34],[w110,w0,w3,w19,w34,w137],[w295,w110,w0,w3,w19,w34],[w110,w5,w3,w19,w34,w288],[w110,w5,w0,w214,w3,w34],[w110,w86,w5,w0,w3,w34],[w110,w5,w0,w3,w34,w291],[w284,w110,w5,w0,w3,w34],[w5,w0,w3,w19,w34,w301],[w17,w5,w3,w19,w34,w288],[w295,w5,w0,w3,w19,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 21) (nx := s22_x_4) (decHints s22_P 46 [12758577564330570416,16150174859544457917,12902755148061236352,18097570976679876638,0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w5,w3,w19,w34,w137,w297],[w5,w0,w3,w19,w137,w291],[w302,w5,w0,w3,w19,w34],[w295,w5,w303,w3,w19,w34],[w5,w303,w3,w19,w34],[w295,w5,w0,w293,w19,w34],[w5,w0,w293,w19,w34],[w5,w0,w3,w19,w304,w34],[w5,w0,w3,w156,w19,w34],[w235,w5,w0,w3,w19,w34],[w5,w3,w292,w19,w34],[w5,w43,w0,w3,w19,w34],[w124,w5,w0,w3,w19,w34],[w285,w5,w0,w3,w19,w34],[w286,w5,w0,w3,w19,w34],[w5,w0,w279,w19,w34,w291],[w5,w0,w279,w19,w34],[w5,w305,w0,w3,w19,w34],[w306,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 21) (nx := s22_x_4) (decHints s22_P 75 [705939810890219701,18101053905790866768,5676900615012761827,11272653468338714220,12974749971364710545,581652523655940039]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 (LevelN_append s22_l_5_1 s22_l_5_2))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 67 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := [[w5,w2,w3,w19,w34],[w9,w5,w0,w3,w19,w34],[w10,w5,w0,w3,w19,w34],[w165,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w16,w34],[w110,w5,w0,w3,w19,w34],[w17,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w34,w137],[w295,w5,w0,w3,w19,w34],[w5,w3,w19,w34,w288],[w5,w0,w214,w3,w19,w34],[w86,w5,w0,w3,w19,w34],[w5,w0,w3,w19,w34,w291],[w284,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 67) (nx := s22_x_5) (decHints s22_P 447 [13059202018879901920,9622987598899795380,6239269538527693675,28812045111864187,1019662014219204391,8099163329797699111,1019899371774766194,5223194810694988387,14129005579454269184,12746484968882196168,867859718373899336,9259468097595753628,1091883281885367373,306668064107928359,8225543362695891215,4736011907137342492,13317620976252640540,612503073567988177,15941358124922073639,3257040129983012164,7768978749930606957,12412480375365914704,2260542035247358196,2247611834614941008,3699057472762486594,18173822327115054397,1033212527815527757,16509657843983541091,2843213107938528769,8518002368585271764,2265929028285436130,3679689867937718135,16318289857343858321,14492337154880273201,17357805693639457738,2167376163283673009,2463562515314712388,1382918258825445651,276]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 14 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 14) (nx := s22_x_6) (decHints s22_P 34 [5421097146987186688,916447437436042331,14029032939542731534,21]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 16918047818366122714
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,6,[3,0,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,6,7,9,11,12,13,14,15,19,22,23,25,27,29,30,31],[0,2,5,8,10,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,64,128,512,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,4,32,256,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [118752]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 12297272282264940540
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15,19,21,23,25,27,29,31],[0,1,12,14,16,17,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,4096,16384,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [992]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 16466904616698
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s25_QM : List Nat := [1,4,256,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [3552]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 9838897314302445818
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s26_B s21_B s21_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(17361641481138401520,4,[4,3,0,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,19,23,27,31],[0,2,8,9,10,12,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,2048,16384,32768,131072,524288,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,256,512,1024,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 2 2 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1]]
def s26_d_5 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 4 [4352]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 12306273760625339080
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s27_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 16918030148870662856
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s28_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 16918593098824215240
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (71777214294589695,4,[1,0,4,2],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s18_B s18_L (by decide +kernel)
def s29_Z : List SliceD := [(71777214294589695,4,[1,0,4,2],false),(281470681808895,4,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s29_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4]]
def s29_d_4 : List (List Nat) := [[w110,w5,w0,w3,w34],[w5,w0,w3,w125,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (decHints s29_P 12 [77611671856]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 12158778622231750844
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s30_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w5,w0,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 12297862711419259130
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,4,[0,4,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,19,21,23,25,27,29,31],[0,2,8,9,10,12,13,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s31_QM : List Nat := [1,4,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def stop_T : Nat := 18446674614673129678
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,9,25),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[1,2,5,0,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[1,4,5,2,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,3,5,1,4],true) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1095216660735,7,[1,2,5,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,4,5,2,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (47851476196393130,6,[2,5,1,4],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (93823560602965,6,[2,1,5,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592571150095,6,[4,0,1,5,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,0,1,2,4],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,4,0,3,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,1,2,5,0],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214277877760,5,[0,1,2,4],true) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681743360,5,[3,0,1,2],true) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16557098929935,5,[0,1,5,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4222189076152335,5,[4,0,1,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,1,2,4],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (187647121205930,5,[3,5,2,1],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,2,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,5,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (730144440490,4,[5,2,1],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (365072220245,4,[2,1,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (47851476185251840,4,[1,2,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5519032976645,4,[1,5,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1407396358717445,4,[4,1,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121162240,4,[3,1,2],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],true) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4294967295,5,[1,4,0,3,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (65535,4,[1,2,0,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4278255360,4,[1,4,0,2],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (56294136361779,4,[5,0,2,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14355442858917939,4,[5,4,0,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,1,2,4],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2863311530,4,[3,2,4,1],true) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,1,2,5],false) := mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,4,5,2],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,3,5,4],true) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (2852170240,3,[1,4,2],false) := mkSlice (w := 9) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (43690,3,[3,2,1],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (93823560581120,3,[3,1,2],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (219043332147,3,[5,0,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[1,2,5,0,3],false),(71777214294589695,9,[1,4,5,2,0],false),(12297829382473034410,8,[2,3,5,1,4],true),(1095216660735,7,[1,2,5,0],false),(6148914691236517205,7,[1,4,5,2,3],false),(47851476196393130,6,[2,5,1,4],true),(93823560602965,6,[2,1,5,3],false),(1085102592571150095,6,[4,0,1,5,3],false),(18446744069414584320,6,[3,0,1,2,4],true),(3689348814741910323,6,[5,4,0,3,2],false),(18374966859414961920,6,[4,1,2,5,0],false),(71777214277877760,5,[0,1,2,4],true),(281470681743360,5,[3,0,1,2],true),(16557098929935,5,[0,1,5,3],false),(4222189076152335,5,[4,0,1,5],false),(12297829379609722880,5,[3,1,2,4],true),(187647121205930,5,[3,5,2,1],true),(23925738098196565,5,[1,5,2,4],false),(361700864190383365,5,[4,1,5,3],false),(730144440490,4,[5,2,1],true),(365072220245,4,[2,1,5],false),(47851476185251840,4,[1,2,4],true),(5519032976645,4,[1,5,3],false),(1407396358717445,4,[4,1,5],false),(187647121162240,4,[3,1,2],true),(64424509455,4,[0,1,5],false),(1095216660480,4,[0,1,2],true),(4294967295,5,[1,4,0,3,2],false),(65535,4,[1,2,0,3],false),(4278255360,4,[1,4,0,2],false),(56294136361779,4,[5,0,2,3],false),(14355442858917939,4,[5,4,0,2],false),(6148914689804861440,4,[3,1,2,4],true),(2863311530,4,[3,2,4,1],true),(12249977906276641280,4,[4,1,2,5],false),(6124988953138320640,4,[1,4,5,2],false),(2459565876494606882,4,[2,3,5,4],true),(2852170240,3,[1,4,2],false),(43690,3,[3,2,1],true),(93823560581120,3,[3,1,2],true),(219043332147,3,[5,0,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(0,[(3,0,3)]),(2,[(1,0,3)]),(2,[(2,2,3),(1,0,3)]),(0,[(3,1,2),(1,5,0)]),(0,[(1,0,2)]),(0,[(3,0,2),(1,5,0)]),(1,[(1,0,2)]),(1,[(3,0,2),(1,5,0)]),(10,[(1,1,3)]),(2,[(2,0,3)]),(2,[(3,0,2),(1,5,3)]),(2,[(2,2,3),(2,0,3)]),(1,[(0,0,4)]),(1,[(0,0,4),(1,5,1)]),(2,[(1,3,4)]),(21,[(1,0,2)]),(0,[(0,0,3),(3,0,2)]),(4,[(3,0,2)]),(6,[(3,1,2)]),(2,[(1,3,4),(3,0,2)]),(0,[(3,1,2),(1,5,4)]),(1,[(2,2,3)]),(2,[(3,0,2),(1,5,1)]),(6,[(3,0,2),(1,4,3)]),(0,[(3,1,2)]),(2,[(3,0,2)]),(23,[(1,0,2)]),(2,[(0,0,2),(1,5,3)]),(2,[(2,2,3),(1,5,0)]),(2,[(2,2,3)]),(0,[(1,0,1)]),(0,[(2,0,1),(1,5,1)]),(1,[(1,0,3)]),(1,[(2,0,3),(1,5,3)]),(1,[(0,0,4),(3,5,2)]),(0,[(1,0,1),(3,0,3)]),(2,[(2,0,3),(1,0,3)]),(0,[(3,0,2),(1,0,1)]),(0,[(3,0,2),(1,0,1),(3,0,3)]),(0,[(1,0,1),(0,5,2)]),(1,[(1,0,3),(0,5,2)]),(1,[(3,0,4),(3,5,4)]),(0,[(3,0,2),(2,5,1)]),(0,[(1,0,1),(3,5,2)]),(1,[(1,0,3),(3,5,2)]),(1,[(2,2,3),(2,5,0)]),(0,[(1,0,3),(2,5,0)]),(1,[(3,0,4)]),(0,[(1,0,2),(3,0,3)]),(1,[(2,2,3),(1,0,2)]),(1,[(2,2,3),(1,0,2),(3,0,4)]),(0,[(3,1,2),(1,0,2)]),(0,[(3,1,2),(1,0,2),(3,0,3)]),(0,[(1,0,2),(2,5,1)]),(1,[(1,0,2),(2,5,3)]),(0,[(3,0,2),(1,5,1)]),(1,[(3,0,2),(1,5,3)]),(0,[(3,0,2)]),(0,[(3,0,2),(3,0,3)]),(1,[(3,0,2)]),(0,[(3,0,2),(1,1,2)]),(0,[(3,0,2),(1,1,2),(3,0,3)]),(1,[(3,0,2),(1,2,3)]),(1,[(3,0,2),(2,2,3)]),(1,[(3,0,2),(2,2,3),(3,0,4)]),(1,[(3,0,2),(0,0,4)]),(0,[(3,0,2),(3,1,2)]),(0,[(3,0,2),(3,1,2),(3,0,3)]),(0,[(1,1,2)]),(0,[(1,1,2),(3,0,3)]),(1,[(1,2,3)]),(0,[(1,1,2),(2,5,0)]),(1,[(1,2,3),(2,5,0)]),(1,[(2,2,3),(1,5,0)]),(1,[(2,2,3),(3,0,4)]),(1,[(2,2,3),(1,5,1)]),(2,[(3,0,2),(1,5,4)]),(0,[(3,1,2),(3,0,3)]),(0,[(1,0,3)]),(1,[(1,0,4)]),(2,[(0,0,3)]),(4,[(2,0,3)]),(2,[(0,0,3),(1,5,4)]),(5,[(0,0,2),(1,4,3)]),(2,[(1,3,4),(0,0,3)]),(2,[(2,1,4),(1,3,4),(0,0,3)]),(2,[(2,1,4),(0,0,3)]),(5,[(0,0,2)]),(4,[(3,0,2),(2,0,3)]),(2,[(2,2,3),(0,0,3)]),(2,[(0,0,3),(1,1,4)]),(1,[(1,0,4),(0,0,3)]),(2,[(0,0,3),(1,5,1)]),(0,[(1,0,3),(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,3),(1,5,1)]),(0,[(1,0,3),(0,0,1),(3,0,2)]),(2,[(0,0,3),(3,5,2)]),(0,[(1,0,1),(1,0,3)]),(1,[(1,0,3),(1,0,4)]),(2,[(1,0,3),(0,0,3)]),(15,[(1,1,2)]),(24,[(1,1,2)]),(0,[(1,0,3),(3,0,2)]),(1,[(1,0,4),(3,0,2)]),(1,[(0,0,3),(1,0,4),(3,0,2)]),(0,[(0,0,2),(3,5,2)]),(1,[(0,0,2),(3,5,2)]),(3,[(3,0,2)]),(0,[(3,0,2),(0,0,1)]),(1,[(3,0,2),(0,0,3)]),(14,[(3,2,3)]),(1,[(0,0,3)]),(3,[(3,1,2)]),(1,[(1,0,4),(2,2,3)]),(0,[(1,0,3),(3,1,2)]),(3,[(1,0,3),(3,1,2)]),(5,[(1,0,2)]),(0,[(3,0,1),(1,0,3)]),(1,[(3,0,3),(1,0,4)]),(2,[(1,0,3),(0,2,3)]),(1,[(1,0,4),(1,0,3),(0,0,2)]),(2,[(0,2,3),(1,5,1)]),(1,[(0,0,2),(1,0,4)]),(0,[(1,0,3),(1,0,1),(0,0,2)]),(2,[(0,2,3),(1,5,4)]),(0,[(0,0,2),(1,0,3)]),(4,[(0,0,2),(1,5,1)]),(1,[(3,0,2),(1,0,3)]),(3,[(3,0,2),(1,0,1)]),(1,[(1,0,4),(1,0,3),(3,0,2)]),(0,[(1,0,3),(1,0,1),(3,0,2)]),(2,[(1,0,3),(0,5,2)]),(2,[(3,0,3)]),(1,[(1,0,4),(2,0,3)]),(0,[(1,0,3),(2,0,1)]),(2,[(3,0,3),(2,0,3)]),(5,[(3,0,2)]),(2,[(2,2,3),(3,0,3)]),(0,[(3,0,2),(1,0,3),(2,0,1)]),(1,[(2,0,3),(1,0,4),(3,0,2)]),(0,[(2,0,1)]),(1,[(2,0,3)]),(0,[(3,0,1),(3,0,2)]),(1,[(3,0,3),(3,0,2)]),(0,[(3,0,1)]),(1,[(3,0,3)]),(2,[(0,2,3)]),(2,[(0,2,3),(2,0,3)]),(0,[(0,0,2),(1,0,3),(3,0,1)]),(1,[(3,0,3),(1,0,4),(0,0,2)]),(6,[(3,0,1),(0,1,2)]),(0,[(3,0,2),(1,0,3),(3,0,1)]),(4,[(3,0,2),(1,5,3)]),(15,[(3,1,2)]),(14,[(1,1,2),(3,2,3)]),(1,[(3,0,3),(1,0,4),(3,0,2)]),(23,[(2,1,2)]),(2,[(0,2,3),(1,5,0)]),(2,[(0,2,3),(3,5,0)]),(24,[(1,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,5,1)]),(24,[(3,0,2)]),(21,[(2,1,2)]),(2,[(2,2,3),(3,5,0)]),(0,[(1,0,3),(0,1,2)]),(2,[(0,0,2)]),(1,[(1,0,4),(0,2,3)]),(0,[(3,1,2),(3,5,0)]),(1,[(2,2,3),(3,5,0)]),(1,[(3,0,4),(1,5,2)]),(1,[(3,0,4),(3,5,2)]),(1,[(3,0,4),(1,0,3)]),(4,[(0,0,2)]),(4,[(0,0,2),(1,5,3)]),(6,[(0,1,2),(1,4,3)]),(0,[(3,0,3),(0,0,2)]),(1,[(3,0,4),(1,0,2)]),(1,[(3,0,4),(3,0,2)]),(18,[(1,2,3),(2,4,0)]),(32,[(3,0,2)]),(0,[(3,0,3),(1,0,1),(0,0,2)]),(3,[(3,0,3),(3,0,2)]),(1,[(3,0,4),(1,2,3)]),(0,[(1,0,1),(2,5,2)]),(1,[(1,0,3),(2,5,2)]),(1,[(3,0,4),(2,0,3)]),(0,[(3,0,3),(2,0,1)]),(0,[(2,0,1),(3,0,3),(3,0,2)]),(0,[(3,0,1),(3,5,2)]),(1,[(3,0,3),(3,5,2)]),(22,[(1,1,2)]),(23,[(0,1,2)]),(1,[(3,0,4),(0,0,2)]),(23,[(1,1,2)]),(1,[(3,0,4),(2,0,2)]),(0,[(3,0,3),(2,0,2)]),(23,[(3,1,2)]),(1,[(3,0,4),(1,2,3),(3,0,2)]),(0,[(0,0,2),(2,5,1)]),(1,[(2,0,3),(0,5,2)]),(1,[(2,2,3),(0,5,0)]),(3,[(3,0,3),(3,1,2)]),(1,[(0,3,4),(1,5,0)]),(6,[(3,0,1)]),(6,[(0,1,2)]),(1,[(0,3,4),(3,5,0)]),(1,[(0,3,4)]),(2,[(1,0,1)]),(2,[(1,0,3),(1,0,1)]),(2,[(1,0,1),(3,0,3)]),(0,[(0,0,2),(1,5,1)]),(1,[(0,0,2),(1,5,3)]),(6,[(0,1,2),(1,4,0)]),(0,[(0,0,2),(1,0,2)]),(1,[(0,0,2),(1,0,2)]),(2,[(1,0,1),(2,5,4)]),(0,[(2,0,2),(3,0,2)]),(1,[(2,0,2),(3,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(6,[(3,1,2),(1,4,0)]),(1,[(0,3,4),(3,5,2)]),(0,[(0,0,1),(1,0,2)]),(1,[(0,0,3),(1,0,2)]),(1,[(3,0,2),(0,3,4)]),(0,[(1,0,1),(1,1,2)]),(3,[(3,1,2),(2,4,0)]),(0,[(2,0,1),(3,5,2)]),(1,[(2,0,3),(3,5,2)]),(1,[(2,0,3),(0,3,4)]),(3,[(0,0,2)]),(0,[(2,0,1),(1,1,2)]),(0,[(2,0,1),(3,0,2)]),(1,[(2,0,3),(3,0,2)]),(0,[(2,0,1),(0,1,3),(3,0,2)]),(0,[(0,0,2),(1,5,4)]),(1,[(0,3,4),(0,0,2)]),(0,[(2,0,2),(1,5,1)]),(0,[(3,0,2),(3,5,1)]),(3,[(3,0,2),(3,1,2)]),(0,[(1,1,2),(0,5,0)]),(1,[(1,2,3),(0,5,0)]),(0,[(2,1,2)]),(1,[(3,3,4),(1,5,0)]),(32,[(1,0,1)]),(17,[(0,0,1),(1,4,3)]),(1,[(3,3,4),(3,5,0)]),(1,[(3,3,4)]),(1,[(3,3,4),(3,5,2)]),(1,[(3,3,4),(3,0,2)]),(0,[(0,0,2),(1,0,1)]),(1,[(0,0,2),(1,0,3)]),(1,[(1,0,3),(1,2,3)]),(0,[(2,0,1),(0,0,2)]),(1,[(2,0,3),(0,0,2)]),(1,[(3,3,4),(2,0,3)]),(1,[(2,0,3),(1,2,3)]),(0,[(2,0,1),(1,0,2)]),(1,[(2,0,3),(1,0,2)]),(0,[(3,1,3),(2,0,1),(3,0,2)]),(15,[(2,1,2)]),(3,[(0,0,2),(1,4,1)]),(1,[(3,3,4),(0,0,2)]),(1,[(2,0,2),(1,5,3)]),(1,[(0,2,4)]),(15,[(2,1,2),(1,1,3)]),(15,[(0,1,2)]),(1,[(3,2,4)]),(0,[(0,0,1),(1,5,3)]),(1,[(0,0,3),(3,5,4)]),(0,[(0,0,1),(1,5,4)]),(0,[(1,0,1),(0,0,1)]),(0,[(3,1,2),(1,5,3)]),(1,[(2,2,3),(1,5,4)]),(0,[(0,0,1),(3,5,2)]),(1,[(0,0,3),(1,5,2)]),(0,[(0,0,1),(1,5,2)]),(0,[(2,1,2),(3,5,0)]),(1,[(0,0,3),(3,5,2)]),(1,[(1,0,3),(1,0,2)]),(0,[(1,0,1),(1,0,2)]),(1,[(0,0,3),(1,0,3)]),(3,[(3,1,2),(1,4,0)]),(1,[(1,0,3),(2,2,3)]),(0,[(1,0,1),(3,1,2)]),(3,[(1,0,1),(3,1,2)]),(0,[(1,0,1),(1,5,2)]),(1,[(1,0,3),(1,5,2)]),(0,[(1,0,2),(3,0,1)]),(1,[(2,2,3),(2,0,3)]),(0,[(3,1,2),(2,0,1)]),(2,[(1,0,3),(2,5,2)]),(0,[(2,0,1),(3,5,3)]),(1,[(2,0,3),(3,5,4)]),(0,[(2,0,1),(1,5,2)]),(1,[(2,0,3),(1,5,2)]),(0,[(2,0,1),(3,0,1)]),(1,[(2,0,3),(3,0,3)]),(0,[(2,0,1),(1,0,1),(3,0,2)]),(1,[(3,0,3),(1,0,2)]),(3,[(1,0,1),(0,0,2)]),(1,[(3,0,2),(1,0,3),(0,0,2)]),(0,[(3,0,2),(1,0,1),(0,0,2)]),(20,[(1,0,1)]),(0,[(1,0,1),(0,0,2),(1,2,3)]),(0,[(0,1,2),(1,5,0)]),(1,[(2,0,2),(3,5,4)]),(1,[(1,0,3),(2,0,2)]),(0,[(1,0,1),(2,0,2)]),(0,[(2,1,2),(1,5,0)]),(1,[(3,2,3),(1,5,0)]),(10,[(1,2,3)]),(1,[(3,2,3),(3,5,4)]),(1,[(3,2,3),(3,5,0)]),(1,[(3,2,3),(1,5,1)]),(1,[(3,2,3)]),(0,[(3,1,2),(3,5,3)]),(1,[(2,2,3),(3,5,4)]),(10,[(1,0,2)]),(0,[(2,0,1),(1,5,3)]),(1,[(2,0,3),(1,5,4)]),(0,[(3,0,1),(1,0,2),(2,0,1)]),(0,[(2,0,1),(0,0,2),(1,2,3)]),(3,[(2,0,1),(3,0,2)]),(0,[(0,0,2),(3,0,1)]),(1,[(3,0,3),(0,0,2)]),(0,[(1,0,2),(0,0,2),(3,0,1)]),(1,[(3,0,3),(1,0,2),(0,0,2)]),(1,[(3,0,3),(2,0,2)]),(0,[(3,0,1),(2,0,2)]),(1,[(3,0,3),(2,2,3)]),(0,[(0,0,2),(1,5,3)]),(1,[(0,0,2),(1,5,4)]),(0,[(0,0,2),(3,5,3)]),(1,[(0,0,2),(3,5,4)]),(0,[(0,0,2),(3,5,1)]),(1,[(0,0,2),(3,5,3)]),(0,[(0,0,2),(1,2,3)]),(1,[(3,0,2),(3,5,3)]),(0,[(0,1,2)]),(1,[(0,2,3)]),(1,[(0,2,3),(1,5,0)]),(0,[(2,1,2),(1,5,4)]),(2,[(2,2,3),(1,5,1)]),(0,[(0,1,2),(3,5,0)]),(1,[(0,2,3),(3,5,0)]),(0,[(2,1,2),(1,5,3)]),(0,[(3,1,2),(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,14,15,17,25,26,32,33,36,39,46,47,53,56],[0,4,5,9,10,11,16,20,21,24,28,29,34,35,37,44])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,16384,32768,131072,33554432,67108864,4294967296,8589934592,68719476736,549755813888,70368744177664,140737488355328,9007199254740992,72057594037927936]
def stop_QM : List Nat := [1,16,32,512,1024,2048,65536,1048576,2097152,16777216,268435456,536870912,17179869184,34359738368,137438953472,17592186044416]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 392 392 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[9,7,15,18,8,27,4,12,11,33,13,6,22,21,24,14],[28,2,29,23,36,26,37,38,10,30,5,31,32,0,25,17],[35,1,34,42,58,39,44,59,216,168,16,69,70,67,122,43],[51,50,194,66,64,117,199,188,62,129,174,63,116,96,166,78],[254,179,49,192,61,205,248,163,161,294,19,114,20,344,97,71],[40,206,83,165,217,247,46,169,90,85,204,276,426,52,139,211],[72,201,235,105,68,92,73,353,80,56,104,121,255,115,240,84],[318,218,147,74,271,91,123,326,3,173,140,189,180,209,101,65],[456,667,327,207,99,144,48,330,430,152,270,118,181,148,76,281],[202,98,405,162,349,112,94,433,198,745,264,1560,1561,102,200,279],[282,89,332,182,403,424,453,130,494,1118,1452,1698,277,394,400,402],[412,413,437,449,460,544,1446,1780,167,274,232,212,221,184,275,269],[45,393,398,404,410,458,461,464,470,473,93,640,656,764,776,794],[256,1010,1087,1098,1901,1912,77,138,328,361,110,321,227,100,395,396],[399,401,411,418,429,434,435,438,439,441,442,451,454,462,471,472],[234,506,527,529,555,639,655,674,729,839,1076,1135,1203,1263,1290,1345],[1365,1390,1557,1567,1624,1641,1652,1657,1691,1702,1703]]
def stop_d_3 : List (List Nat) := [[w307,w308,w0,w309],[w310,w19,w311,w309],[w312,w19,w311,w309],[w313,w314,w19,w315]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w316,w317,w0,w3,w309],[w318,w284,w317,w3,w309],[w317,w3,w319,w291,w309],[w284,w320,w317,w313,w3],[w321,w317,w313,w3,w19],[w282,w74,w27,w29,w309],[w282,w74,w29,w288,w309],[w322,w74,w2,w288,w309],[w282,w322,w74,w0,w309],[w282,w74,w323,w19,w309],[w74,w22,w324,w34,w309],[w282,w74,w27,w324,w309],[w325,w326,w2,w3,w309],[w74,w22,w19,w327,w309],[w282,w328,w27,w19,w309],[w93,w6,w324,w34,w309],[w282,w93,w3,w324,w309],[w2,w3,w56,w329,w309],[w330,w326,w2,w3,w309],[w282,w74,w18,w324,w309],[w18,w2,w51,w329,w309],[w52,w326,w18,w2,w309],[w93,w6,w19,w327,w309],[w2,w3,w331,w329,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 3 [2829180]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w332,w74,w18,w19,w309],[w18,w2,w19,w333,w309],[w18,w2,w334,w291,w309],[w335,w284,w18,w2,w309],[w326,w336,w2,w3,w309],[w52,w2,w337,w324,w309],[w52,w326,w2,w337,w309],[w52,w326,w2,w338,w309],[w339,w340,w3,w288,w309],[w307,w0,w3,w309,w341],[w307,w8,w0,w3,w342],[w307,w8,w313,w0,w3],[w307,w343,w0,w3,w309],[w307,w344,w0,w3,w309],[w339,w8,w3,w288,w342],[w321,w345,w343,w0,w3],[w346,w313,w5,w22,w3],[w347,w5,w0,w348,w342],[w347,w349,w5,w0,w3],[w5,w0,w350,w3,w342],[w351,w0,w19,w315,w309],[w93,w3,w324,w352,w309],[w353,w3,w19,w327,w309],[w93,w3,w19,w354,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 2 [196641247]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w355,w5,w3,w125,w342],[w321,w356,w5,w3,w125],[w321,w356,w5,w3,w119],[w357,w345,w356,w5,w3],[w321,w358,w356,w5,w3],[w359,w5,w3,w288,w342],[w5,w3,w56,w329,w342],[w330,w326,w5,w3,w342],[w18,w5,w51,w329,w342],[w52,w326,w18,w5,w342],[w326,w336,w360,w3,w309],[w5,w3,w324,w315,w342],[w326,w313,w5,w336,w3],[w5,w361,w3,w324,w34],[w339,w362,w3,w288,w342],[w339,w363,w3,w288,w342],[w364,w349,w5,w0,w3],[w365,w0,w19,w366,w309],[w367,w310,w19,w34,w309],[w368,w0,w19,w311,w309],[w369,w312,w19,w370,w309],[w371,w0,w19,w311,w309],[w367,w312,w19,w34,w309],[w372,w312,w19,w315,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 6 [179916259476436623]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w373,w313,w312,w19,w315],[w313,w369,w314,w19,w34],[w371,w313,w374,w0,w375],[w52,w313,w5,w0,w376],[w5,w361,w3,w377,w34],[w378,w0,w3,w379,w380],[w381,w0,w19,w382,w309],[w381,w0,w379,w380,w309],[w0,w310,w19,w380,w309],[w381,w0,w380,w383,w309],[w384,w385,w3,w386,w34],[w384,w0,w3,w386,w375],[w387,w0,w3,w379,w380],[w381,w0,w388,w380,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 3 [988984239]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 86 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w5,w0,w3,w19,w389,w342],[w58,w2,w390,w19,w34,w309],[w5,w0,w3,w19,w391,w309],[w5,w0,w3,w388,w32,w342],[w313,w5,w0,w3,w388,w32],[w387,w0,w3,w388,w32,w309],[w5,w0,w3,w388,w392,w309],[w387,w0,w3,w19,w392,w309],[w5,w0,w3,w388,w375,w393],[w5,w0,w3,w375,w394,w393],[w8,w0,w3,w19,w370,w309],[w8,w0,w3,w388,w375,w309],[w5,w0,w3,w392,w394,w309],[w8,w0,w3,w375,w394,w309],[w395,w317,w0,w3,w291,w309],[w395,w284,w317,w0,w3,w309],[w396,w395,w0,w3,w19,w309],[w317,w0,w3,w397,w34,w309],[w284,w317,w3,w288,w309],[w317,w3,w19,w288,w309,w398],[w318,w317,w3,w19,w34,w309],[w317,w3,w19,w34,w319,w309],[w317,w313,w3,w34,w291,w309],[w284,w317,w313,w3,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 18 [12745407405586411743,10370636614026182849,12639618982160535302,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w317,w313,w3,w19,w34,w399],[w345,w317,w313,w3,w19,w34],[w317,w313,w3,w19,w34,w398],[w320,w317,w313,w3,w19,w34],[w317,w400,w3,w19,w34,w309],[w317,w0,w3,w388,w34,w309],[w317,w0,w3,w19,w375,w309],[w317,w0,w3,w291,w309,w398],[w284,w320,w317,w0,w3,w309],[w317,w401,w3,w19,w34,w309],[w321,w317,w0,w3,w19,w309],[w317,w402,w3,w19,w34,w309],[w74,w2,w27,w29,w34,w309],[w282,w2,w3,w27,w29,w309],[w2,w27,w29,w34,w309,w403],[w74,w2,w29,w34,w288,w309],[w282,w2,w3,w29,w288,w309],[w322,w2,w3,w288,w309],[w2,w3,w29,w288,w309,w398],[w400,w2,w3,w29,w34,w309],[w322,w74,w0,w2,w34,w309],[w282,w322,w0,w2,w3,w309],[w402,w2,w3,w29,w34,w309],[w400,w2,w3,w19,w404,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 29 [3796317841535988911,12644120764849422815,868327273740859637,12613384851781168923,15017392117]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w0,w405,w3,w19,w404,w309],[w0,w2,w3,w388,w404,w309],[w0,w2,w3,w19,w406,w309],[w74,w0,w2,w404,w407,w309],[w395,w0,w2,w3,w407,w309],[w0,w2,w3,w407,w309,w408],[w409,w410,w0,w2,w3,w309],[w401,w2,w3,w19,w404,w309],[w355,w0,w2,w3,w19,w309],[w400,w411,w2,w3,w19,w34],[w74,w323,w2,w19,w34,w309],[w282,w323,w2,w3,w19,w309],[w323,w2,w19,w34,w309,w403],[w412,w2,w3,w19,w34,w309],[w30,w2,w3,w413,w34,w309],[w30,w2,w3,w19,w370,w309],[w18,w2,w390,w19,w34,w309],[w313,w414,w2,w3,w19,w34],[w313,w415,w2,w3,w19,w34],[w313,w30,w405,w3,w19,w34],[w313,w30,w2,w3,w388,w34],[w2,w3,w27,w416,w34,w309],[w2,w3,w27,w19,w417,w309],[w18,w2,w3,w413,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 6 [8650392639043247]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w18,w2,w3,w19,w370,w309],[w6,w2,w27,w324,w34,w309],[w74,w2,w27,w324,w34,w309],[w22,w2,w3,w324,w34,w309],[w418,w2,w3,w27,w324,w309],[w282,w2,w3,w27,w324,w309],[w2,w3,w324,w34,w419,w309],[w325,w2,w3,w324,w34,w309],[w2,w3,w27,w34,w329,w309],[w326,w2,w3,w27,w34,w309],[w6,w2,w27,w19,w327,w309],[w74,w2,w27,w19,w327,w309],[w22,w2,w3,w19,w327,w309],[w332,w2,w3,w27,w19,w309],[w420,w2,w3,w19,w327,w309],[w2,w3,w27,w327,w329,w309],[w421,w2,w3,w27,w327,w309],[w328,w0,w27,w19,w34,w309],[w0,w2,w27,w19,w315,w309],[w328,w313,w27,w19,w34,w309],[w328,w2,w27,w19,w34,w309],[w422,w2,w27,w19,w34,w309],[w282,w369,w2,w27,w19,w309],[w313,w423,w3,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 19 [13361977727250286576,17561609762333493490,7574481254682848117]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w400,w2,w3,w424,w19,w34],[w425,w0,w2,w3,w19,w34],[w18,w2,w426,w19,w34,w403],[w28,w2,w3,w416,w34,w309],[w28,w2,w3,w19,w417,w309],[w427,w18,w313,w3,w19,w34],[w18,w313,w2,w3,w416,w34],[w0,w2,w3,w416,w34,w342],[w0,w2,w3,w19,w417,w342],[w93,w2,w3,w324,w34,w309],[w2,w3,w324,w34,w56,w309],[w330,w2,w3,w324,w34,w309],[w18,w6,w2,w324,w34,w309],[w74,w18,w2,w324,w34,w309],[w18,w418,w2,w3,w324,w309],[w282,w18,w2,w3,w324,w309],[w18,w2,w324,w34,w51,w309],[w52,w18,w2,w324,w34,w309],[w18,w2,w3,w34,w329,w309],[w326,w18,w2,w3,w34,w309],[w93,w2,w3,w19,w327,w309],[w2,w3,w19,w327,w331,w309],[w18,w6,w2,w19,w327,w309],[w74,w18,w2,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 32 [10511253224947395481,14380520317327580664,9185927695373662960,18353716152027741957,16076981084657975192,11664183390770237329,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w332,w18,w2,w3,w19,w309],[w18,w2,w3,w327,w329,w309],[w421,w18,w2,w3,w327,w309],[w93,w2,w390,w19,w34,w309],[w18,w412,w2,w19,w34,w309],[w412,w2,w390,w19,w34,w309],[w2,w390,w19,w34,w56,w309],[w330,w2,w390,w19,w34,w309],[w18,w418,w2,w390,w19,w309],[w282,w18,w2,w390,w19,w309],[w18,w2,w19,w34,w334,w309],[w335,w18,w2,w19,w34,w309],[w18,w2,w390,w34,w291,w309],[w284,w18,w2,w390,w34,w309],[w18,w2,w390,w19,w34,w399],[w345,w18,w2,w390,w19,w34],[w328,w18,w313,w19,w34,w309],[w18,w313,w2,w19,w315,w309],[w18,w313,w405,w3,w19,w34],[w18,w313,w2,w3,w388,w34],[w428,w0,w3,w51,w291,w309],[w284,w2,w3,w348,w288,w309],[w0,w2,w348,w51,w291,w309],[w52,w284,w0,w2,w348,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 16 [16083472601256681244,2159668553099112865,10638029312570732346,15339]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w0,w2,w3,w429,w291,w309],[w430,w284,w0,w2,w3,w309],[w326,w2,w3,w288,w309],[w431,w2,w3,w324,w34,w309],[w0,w2,w3,w51,w329,w309],[w336,w2,w3,w324,w34,w309],[w52,w326,w0,w2,w3,w309],[w2,w3,w19,w327,w429,w342],[w432,w2,w3,w19,w327,w342],[w0,w2,w3,w429,w329,w309],[w52,w2,w3,w324,w51,w309],[w52,w326,w2,w3,w324,w309],[w52,w326,w2,w3,w309],[w2,w3,w337,w324,w34,w309],[w2,w338,w3,w324,w34,w309],[w326,w2,w3,w337,w34,w309],[w326,w2,w338,w3,w34,w309],[w432,w2,w3,w19,w429,w309],[w0,w405,w3,w388,w34,w342],[w0,w405,w3,w19,w375,w342],[w433,w0,w405,w3,w19,w342],[w284,w2,w3,w390,w288,w309],[w2,w434,w390,w19,w34,w309],[w431,w2,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 54 [16990897271802105356,3411472039332014940,9194367615349956086,6493611115900789494,13744630631504528943,7131346515894598587,13244723260979687115,9001425630769574094,1043165398671839]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w52,w284,w0,w2,w390,w309],[w0,w2,w3,w334,w291,w309],[w335,w284,w0,w2,w3,w309],[w435,w328,w0,w3,w19,w309],[w74,w0,w2,w19,w315,w309],[w435,w0,w2,w3,w19,w309],[w436,w313,w0,w3,w19,w34],[w313,w0,w2,w3,w19,w437],[w438,w2,w3,w19,w288,w309],[w284,w2,w3,w439,w288,w309],[w438,w284,w0,w2,w3,w309],[w440,w0,w441,w3,w19,w34],[w440,w0,w2,w3,w379,w34],[w440,w0,w2,w3,w19,w380],[w400,w442,w3,w19,w34,w309],[w400,w2,w3,w413,w34,w309],[w400,w2,w3,w19,w370,w309],[w440,w0,w405,w3,w19,w34],[w440,w0,w2,w3,w388,w34],[w440,w0,w2,w3,w19,w375],[w443,w2,w3,w19,w288,w309],[w284,w444,w2,w3,w288,w309],[w445,w2,w3,w19,w446,w309],[w284,w0,w2,w3,w446,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 7 [11664107027893108959,46003]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w447,w0,w3,w388,w34,w309],[w447,w0,w3,w19,w375,w309],[w433,w448,w0,w3,w19,w309],[w445,w405,w3,w19,w288,w309],[w284,w0,w405,w3,w288,w309],[w0,w405,w3,w51,w291,w309],[w445,w2,w3,w388,w288,w309],[w339,w0,w2,w3,w288,w309],[w339,w2,w3,w388,w288,w309],[w339,w2,w3,w288,w309],[w0,w2,w3,w51,w394,w309],[w52,w339,w0,w2,w3,w309],[w0,w340,w3,w388,w34,w309],[w339,w0,w340,w3,w34,w309],[w449,w0,w2,w3,w446,w309],[w0,w450,w3,w19,w375,w309],[w2,w3,w27,w19,w451,w309],[w8,w0,w3,w452,w453,w309],[w454,w0,w19,w455,w309],[w0,w3,w456,w34,w309,w341],[w8,w0,w3,w456,w34,w342],[w8,w313,w0,w3,w456,w34],[w343,w0,w3,w456,w34,w309],[w307,w8,w457,w0,w3,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 29 [13434180105789180731,11215924359501428172,1953308295122596763,2160498425722413535,24907997130]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w307,w8,w0,w3,w309],[w8,w3,w27,w327,w329,w309],[w421,w8,w3,w27,w327,w309],[w313,w458,w27,w19,w34,w309],[w459,w313,w3,w27,w19,w34],[w8,w313,w460,w3,w19,w34],[w321,w8,w313,w3,w27,w19],[w343,w0,w3,w424,w19,w34],[w461,w343,w0,w3,w19,w34],[w8,w444,w3,w424,w19,w34],[w425,w8,w0,w3,w19,w34],[w8,w0,w3,w462,w291,w309],[w463,w284,w8,w0,w3,w309],[w384,w0,w3,w413,w34,w309],[w384,w0,w3,w19,w370,w309],[w448,w0,w3,w19,w370,w309],[w8,w444,w390,w19,w34,w309],[w8,w444,w3,w413,w34,w309],[w8,w444,w3,w19,w370,w309],[w8,w0,w390,w19,w370,w309],[w8,w0,w3,w413,w370,w309],[w8,w0,w3,w464,w413,w309],[w465,w8,w0,w3,w34,w309],[w8,w0,w3,w466,w370,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 10 [6696023578829506991,838196278193660383]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w8,w0,w3,w370,w291,w309],[w284,w8,w0,w3,w370,w309],[w8,w0,w3,w370,w467,w309],[w468,w8,w0,w3,w370,w309],[w469,w8,w0,w3,w34,w309],[w8,w0,w3,w388,w34,w470],[w8,w0,w3,w19,w375,w470],[w8,w0,w3,w426,w388,w34],[w8,w0,w3,w426,w19,w375],[w8,w0,w3,w471,w291,w309],[w472,w284,w8,w0,w3,w309],[w8,w0,w3,w426,w291,w398],[w284,w320,w8,w0,w3,w426],[w321,w8,w0,w3,w426,w19],[w321,w28,w8,w313,w3,w19],[w0,w473,w3,w416,w34,w309],[w0,w473,w3,w19,w417,w309],[w8,w0,w3,w416,w34,w342],[w8,w0,w3,w19,w417,w342],[w8,w313,w0,w3,w416,w34],[w8,w313,w0,w3,w19,w417],[w8,w0,w3,w416,w417,w309],[w8,w0,w3,w417,w474,w309],[w8,w0,w348,w51,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [38063]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w8,w0,w348,w19,w375,w309],[w8,w0,w3,w429,w291,w309],[w430,w284,w8,w0,w3,w309],[w8,w0,w3,w51,w329,w309],[w52,w326,w8,w0,w3,w309],[w8,w475,w3,w324,w34,w309],[w8,w0,w3,w324,w476,w309],[w8,w444,w3,w324,w34,w309],[w8,w0,w3,w324,w375,w309],[w8,w0,w3,w329,w309,w398],[w326,w320,w8,w0,w3,w309],[w8,w477,w3,w19,w327,w342],[w478,w8,w3,w19,w327,w309],[w318,w8,w3,w19,w327,w342],[w8,w82,w3,w19,w327,w309],[w8,w0,w3,w429,w329,w309],[w8,w3,w439,w19,w327,w309],[w8,w475,w3,w19,w327,w309],[w8,w0,w3,w386,w327,w309],[w8,w0,w3,w19,w437,w309],[w8,w444,w3,w19,w327,w309],[w8,w0,w3,w388,w327,w309],[w8,w349,w477,w3,w19,w34],[w8,w479,w0,w3,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 11 [4254137737968036811,2318]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w8,w480,w0,w3,w19,w309],[w343,w313,w3,w19,w34,w342],[w8,w313,w3,w388,w34,w342],[w8,w313,w3,w19,w375,w342],[w8,w313,w481,w3,w19,w34],[w343,w0,w3,w388,w34,w342],[w343,w0,w482,w3,w34,w342],[w343,w0,w3,w19,w375,w342],[w343,w0,w483,w3,w19,w342],[w343,w0,w481,w3,w19,w34],[w343,w3,w19,w34,w288,w342],[w343,w0,w3,w34,w291,w342],[w284,w343,w0,w3,w34,w342],[w343,w0,w3,w19,w34,w484],[w485,w343,w0,w3,w19,w34],[w448,w0,w3,w388,w34,w342],[w448,w0,w3,w19,w375,w342],[w8,w0,w483,w3,w388,w342],[w8,w486,w3,w388,w34,w342],[w8,w487,w3,w388,w34,w342],[w8,w3,w388,w34,w288,w342],[w445,w8,w3,w388,w34,w342],[w8,w0,w3,w34,w394,w342],[w339,w8,w0,w3,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [13958479]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w8,w0,w482,w3,w375,w342],[w284,w8,w0,w3,w488,w309],[w8,w0,w489,w51,w291,w309],[w490,w284,w8,w0,w3,w309],[w8,w367,w0,w19,w34,w309],[w8,w313,w0,w390,w19,w375],[w8,w82,w390,w19,w34,w309],[w8,w0,w390,w19,w375,w309],[w8,w0,w3,w334,w291,w309],[w335,w284,w8,w0,w3,w309],[w8,w369,w0,w19,w370,w309],[w8,w313,w369,w0,w19,w375],[w8,w313,w0,w19,w375,w403],[w8,w313,w0,w3,w491,w34],[w8,w313,w0,w3,w19,w437],[w8,w0,w3,w491,w34,w403],[w343,w313,w444,w3,w19,w34],[w343,w313,w0,w3,w388,w34],[w343,w313,w0,w482,w3,w34],[w343,w313,w0,w3,w19,w375],[w343,w313,w0,w483,w3,w19],[w343,w0,w3,w19,w492,w34],[w358,w343,w0,w3,w19,w34],[w343,w313,w0,w3,w34,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 3 [15257]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w284,w343,w313,w0,w3,w34],[w448,w313,w385,w3,w19,w34],[w448,w313,w0,w3,w388,w34],[w448,w313,w0,w3,w19,w375],[w8,w313,w444,w3,w388,w34],[w8,w313,w444,w3,w19,w375],[w8,w313,w385,w3,w388,w34],[w8,w313,w385,w3,w19,w375],[w8,w313,w0,w483,w3,w388],[w8,w313,w0,w3,w34,w394],[w339,w8,w313,w0,w3,w34],[w8,w313,w0,w482,w3,w375],[w440,w493,w0,w19,w34,w309],[w440,w8,w0,w379,w34,w309],[w440,w8,w0,w19,w380,w309],[w8,w0,w3,w494,w291,w309],[w495,w284,w8,w0,w3,w309],[w343,w0,w388,w34,w309,w403],[w343,w0,w19,w375,w309,w403],[w8,w0,w388,w375,w309,w403],[w8,w0,w375,w394,w309,w403],[w440,w343,w0,w19,w34,w309],[w440,w8,w0,w388,w34,w309],[w440,w8,w0,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 3 [3881755]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w496,w343,w0,w388,w34,w309],[w496,w343,w0,w19,w375,w309],[w496,w8,w0,w388,w375,w309],[w496,w8,w0,w375,w394,w309],[w497,w0,w3,w19,w34,w309],[w343,w0,w3,w413,w34,w309],[w343,w0,w3,w19,w370,w309],[w343,w0,w3,w388,w375,w309],[w343,w0,w483,w3,w388,w309],[w345,w343,w0,w3,w388,w34],[w343,w0,w3,w34,w394,w309],[w339,w343,w0,w3,w34,w309],[w343,w0,w3,w388,w34,w309],[w343,w0,w3,w19,w498,w309],[w343,w0,w482,w3,w375,w309],[w343,w0,w482,w483,w3,w309],[w343,w0,w3,w34,w499,w309],[w343,w0,w3,w375,w291,w309],[w284,w343,w0,w3,w375,w309],[w343,w0,w3,w375,w394,w309],[w449,w343,w0,w3,w375,w309],[w343,w0,w3,w19,w375,w399],[w345,w343,w0,w3,w19,w375],[w343,w0,w3,w500,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w343,w0,w3,w19,w375,w309],[w343,w0,w501,w3,w34,w309],[w502,w343,w0,w3,w34,w309],[w503,w284,w343,w0,w3,w309],[w343,w0,w3,w125,w34,w399],[w284,w343,w0,w3,w288,w309],[w345,w343,w0,w3,w34,w291],[w343,w0,w3,w291,w309,w398],[w284,w320,w343,w0,w3,w309],[w345,w343,w0,w3,w34,w399],[w321,w343,w0,w3,w19,w309],[w343,w401,w0,w3,w19,w34],[w343,w0,w3,w19,w504,w399],[w321,w343,w0,w3,w19,w399],[w343,w0,w505,w3,w19,w34],[w8,w0,w3,w506,w375,w309],[w8,w0,w3,w388,w452,w309],[w448,w0,w3,w19,w507,w309],[w448,w0,w3,w388,w375,w309],[w448,w0,w3,w375,w394,w309],[w8,w444,w3,w508,w34,w309],[w8,w0,w3,w508,w375,w309],[w8,w444,w3,w19,w507,w309],[w8,w0,w3,w388,w507,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 4 [1029212994331]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w8,w509,w3,w19,w34,w309],[w8,w0,w3,w510,w34,w309],[w8,w0,w3,w511,w19,w309],[w8,w444,w3,w125,w34,w399],[w8,w444,w3,w19,w512,w309],[w284,w8,w0,w3,w446,w309],[w8,w385,w3,w413,w34,w309],[w8,w0,w3,w413,w375,w309],[w8,w0,w483,w3,w413,w309],[w8,w385,w3,w19,w370,w309],[w8,w0,w3,w388,w370,w309],[w8,w0,w482,w3,w370,w309],[w339,w8,w0,w3,w375,w309],[w513,w0,w3,w388,w34,w309],[w8,w514,w0,w3,w388,w34],[w339,w8,w0,w3,w288,w309],[w8,w0,w3,w388,w34,w515],[w8,w0,w3,w388,w34,w516],[w8,w0,w3,w394,w309,w398],[w344,w0,w3,w388,w34,w309],[w339,w344,w0,w3,w34,w309],[w339,w320,w8,w0,w3,w309],[w517,w0,w3,w19,w375,w309],[w502,w8,w0,w3,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 4 [914773446651]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w8,w0,w3,w518,w375,w309],[w8,w0,w519,w19,w375,w309],[w8,w0,w3,w19,w520,w309],[w8,w0,w3,w19,w521,w309],[w8,w0,w3,w19,w375,w522],[w8,w0,w3,w19,w523,w375],[w8,w0,w524,w19,w375,w309],[w8,w0,w3,w525,w375,w309],[w8,w526,w0,w3,w19,w375],[w449,w8,w0,w3,w446,w309],[w527,w8,w528,w3,w19,w309],[w8,w0,w3,w529,w375,w309],[w449,w8,w528,w0,w3,w309],[w8,w0,w3,w394,w309,w530],[w531,w8,w0,w3,w394,w309],[w5,w22,w19,w404,w309,w342],[w356,w5,w22,w19,w34,w309],[w5,w22,w3,w324,w34,w342],[w313,w5,w22,w3,w324,w34],[w5,w22,w3,w19,w327,w342],[w22,w360,w3,w324,w34,w309],[w5,w22,w3,w324,w327,w309],[w22,w3,w26,w324,w34,w309],[w22,w3,w324,w34,w309,w532]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 9 [4054494232335]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w5,w6,w22,w324,w34,w309],[w533,w5,w22,w3,w327,w309],[w22,w360,w3,w19,w327,w309],[w22,w3,w26,w19,w327,w309],[w22,w3,w19,w327,w309,w532],[w5,w6,w22,w19,w327,w309],[w5,w22,w3,w327,w329,w309],[w421,w5,w22,w3,w327,w309],[w534,w369,w22,w19,w34,w309],[w313,w5,w22,w3,w535,w34],[w321,w313,w5,w22,w3,w19],[w346,w5,w0,w22,w3,w309],[w536,w5,w0,w3,w19,w34],[w321,w313,w11,w5,w3,w19],[w5,w0,w348,w65,w34,w342],[w347,w5,w0,w348,w309],[w5,w0,w3,w65,w327,w342],[w537,w5,w0,w3,w327,w309],[w349,w5,w0,w3,w65,w34],[w347,w5,w538,w0,w3,w342],[w5,w0,w350,w3,w309],[w5,w0,w3,w65,w375,w342],[w539,w347,w313,w5,w0,w3],[w347,w5,w0,w390,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 60 [801071100400959531,17472852877596149186,3439478474131094469,12086640483912317879,18139003714054105850,8897815421546117987,13459763381094824879,13489402075495261435,45763507007]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w347,w313,w5,w0,w403],[w5,w0,w3,w65,w540,w309],[w313,w5,w0,w3,w19,w541],[w5,w95,w3,w19,w327,w309],[w356,w5,w95,w19,w34,w309],[w28,w9,w5,w327,w329,w309],[w421,w28,w9,w5,w327,w309],[w321,w28,w313,w9,w5,w19],[w542,w5,w0,w543,w3,w309],[w5,w0,w3,w544,w329,w309],[w545,w5,w0,w3,w327,w309],[w9,w534,w0,w19,w315,w309],[w313,w9,w5,w0,w19,w437],[w313,w5,w93,w19,w404,w309],[w5,w93,w546,w19,w34,w309],[w5,w3,w27,w19,w547,w309],[w548,w93,w3,w424,w19,w34],[w5,w93,w3,w19,w370,w309],[w5,w93,w3,w19,w507,w309],[w5,w93,w426,w19,w34,w403],[w28,w5,w3,w19,w547,w309],[w5,w93,w3,w324,w34,w342],[w313,w5,w93,w3,w324,w34],[w5,w93,w3,w19,w327,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 29 [13457010476050792015,338028132785961671,5412751388745841595,45089595]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w93,w360,w3,w324,w34,w309],[w5,w93,w3,w324,w327,w309],[w10,w93,w3,w324,w34,w309],[w548,w93,w3,w324,w34,w309],[w74,w5,w93,w324,w34,w309],[w5,w93,w3,w324,w34,w549],[w550,w5,w93,w3,w324,w34],[w533,w5,w93,w3,w327,w309],[w93,w360,w3,w19,w327,w309],[w10,w93,w3,w19,w327,w309],[w93,w3,w19,w16,w327,w309],[w93,w3,w19,w327,w551,w309],[w548,w93,w3,w19,w327,w309],[w74,w5,w93,w19,w327,w309],[w5,w93,w3,w327,w329,w309],[w421,w5,w93,w3,w327,w309],[w552,w5,w93,w3,w19,w34],[w5,w0,w3,w19,w547,w342],[w553,w5,w0,w3,w19,w34],[w554,w93,w390,w19,w34,w309],[w555,w93,w390,w19,w34,w309],[w93,w390,w19,w16,w34,w309],[w548,w93,w390,w19,w34,w309],[w313,w5,w93,w19,w315,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 37 [10569985569112785584,13668366542080874795,841236601090743795,13028557199835609915,13744688187]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w313,w5,w93,w3,w556,w34],[w313,w5,w557,w3,w19,w34],[w313,w5,w93,w3,w388,w34],[w558,w313,w5,w93,w19,w34],[w321,w313,w5,w93,w3,w19],[w5,w0,w3,w19,w547,w549],[w559,w5,w0,w3,w19,w34],[w5,w93,w3,w19,w540,w309],[w5,w0,w3,w19,w560,w309],[w5,w561,w3,w19,w370,w309],[w313,w5,w561,w3,w388,w34],[w321,w313,w5,w561,w3,w19],[w5,w3,w27,w19,w327,w562],[w5,w0,w3,w19,w507,w562],[w28,w5,w3,w19,w327,w562],[w5,w0,w3,w324,w327,w562],[w563,w5,w0,w3,w324,w34],[w564,w5,w0,w3,w324,w34],[w563,w5,w0,w3,w19,w327],[w564,w5,w0,w3,w19,w327],[w5,w0,w3,w327,w329,w562],[w564,w5,w385,w3,w19,w34],[w564,w5,w0,w3,w19,w375],[w5,w0,w3,w388,w375,w562]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 11 [12403969863318560665,724271346]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w5,w0,w3,w375,w394,w562],[w5,w3,w565,w27,w19,w327],[w28,w5,w3,w565,w19,w327],[w5,w0,w3,w566,w324,w34],[w5,w0,w3,w566,w19,w327],[w5,w0,w3,w566,w19,w375],[w5,w0,w3,w565,w19,w540],[w4,w28,w5,w327,w329,w309],[w421,w4,w28,w5,w327,w309],[w321,w4,w28,w313,w5,w19],[w567,w5,w0,w348,w19,w34],[w5,w0,w568,w348,w19,w34],[w567,w5,w0,w3,w324,w34],[w5,w0,w3,w568,w324,w34],[w567,w5,w0,w3,w19,w327],[w421,w5,w0,w3,w569,w309],[w5,w0,w3,w568,w19,w327],[w5,w0,w3,w568,w19,w375],[w567,w5,w0,w3,w19,w375],[w321,w567,w5,w0,w3,w19],[w4,w554,w0,w19,w315,w309],[w4,w313,w5,w0,w19,w437],[w116,w0,w3,w19,w370,w309],[w116,w0,w3,w388,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 13 [2157940809887685036,65193811032323]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w116,w0,w3,w19,w375,w342],[w116,w313,w0,w3,w388,w34],[w116,w313,w0,w3,w19,w375],[w321,w116,w313,w0,w3,w19],[w570,w0,w3,w388,w34,w309],[w570,w0,w3,w19,w375,w309],[w116,w0,w3,w388,w375,w309],[w116,w0,w3,w375,w394,w309],[w313,w5,w27,w29,w34,w403],[w5,w3,w29,w288,w342,w398],[w5,w0,w3,w29,w375,w342],[w5,w0,w3,w407,w342,w398],[w322,w320,w5,w0,w3,w342],[w322,w571,w5,w0,w3,w309],[w5,w3,w424,w19,w404,w342],[w400,w5,w27,w19,w404,w309],[w5,w444,w27,w19,w404,w309],[w5,w0,w27,w388,w404,w309],[w5,w0,w3,w413,w404,w309],[w5,w0,w3,w19,w333,w309],[w572,w5,w0,w27,w19,w309],[w573,w409,w5,w0,w27,w309],[w5,w0,w27,w413,w404,w309],[w5,w0,w27,w19,w333,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 1 [2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w5,w0,w27,w407,w309,w408],[w409,w410,w5,w0,w27,w309],[w355,w5,w0,w27,w19,w309],[w5,w3,w125,w404,w342,w399],[w5,w0,w3,w388,w404,w342],[w5,w0,w3,w19,w406,w342],[w5,w0,w3,w407,w342,w408],[w409,w410,w5,w0,w3,w342],[w409,w574,w5,w0,w3,w309],[w355,w5,w0,w3,w19,w342],[w575,w5,w0,w3,w19,w309],[w5,w0,w3,w576,w407,w309],[w313,w5,w0,w3,w388,w404],[w313,w5,w0,w3,w19,w406],[w313,w5,w0,w3,w407,w408],[w409,w410,w313,w5,w0,w3],[w355,w313,w5,w0,w3,w19],[w387,w0,w3,w388,w404,w309],[w387,w0,w3,w19,w406,w309],[w5,w0,w3,w388,w406,w309],[w5,w0,w3,w406,w577,w309],[w5,w0,w27,w19,w375,w578],[w5,w0,w3,w413,w34,w578],[w5,w0,w3,w19,w370,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 3 [9560052669936]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w5,w0,w3,w388,w375,w578],[w5,w0,w3,w375,w394,w578],[w5,w3,w19,w579,w288,w342],[w5,w0,w3,w579,w291,w342],[w410,w284,w5,w0,w3,w342],[w284,w571,w411,w5,w0,w3],[w323,w5,w390,w19,w34,w309],[w313,w323,w5,w19,w34,w403],[w323,w5,w444,w19,w34,w309],[w323,w5,w0,w388,w34,w309],[w323,w5,w0,w19,w375,w309],[w356,w5,w3,w424,w19,w34],[w573,w284,w5,w0,w27,w309],[w580,w323,w5,w0,w19,w309],[w325,w284,w323,w5,w0,w309],[w323,w5,w0,w413,w34,w309],[w323,w5,w0,w19,w370,w309],[w581,w323,w5,w0,w19,w309],[w573,w284,w323,w5,w0,w309],[w323,w5,w0,w582,w34,w309],[w323,w5,w0,w19,w583,w309],[w323,w5,w0,w291,w309,w398],[w284,w320,w323,w5,w0,w309],[w321,w323,w5,w0,w19,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w5,w3,w27,w19,w583,w309],[w323,w584,w3,w19,w34,w309],[w323,w585,w3,w19,w34,w309],[w323,w5,w3,w413,w34,w309],[w323,w5,w3,w19,w370,w309],[w323,w586,w3,w19,w34,w309],[w323,w587,w3,w19,w34,w309],[w323,w5,w3,w582,w34,w309],[w323,w5,w3,w19,w583,w309],[w588,w5,w3,w424,w19,w34],[w574,w284,w5,w0,w3,w309],[w356,w5,w3,w125,w34,w399],[w356,w5,w0,w3,w388,w34],[w356,w5,w0,w3,w19,w375],[w356,w5,w0,w3,w291,w398],[w284,w320,w356,w5,w0,w3],[w321,w356,w5,w0,w3,w19],[w5,w0,w3,w546,w388,w34],[w5,w0,w3,w546,w19,w375],[w5,w0,w3,w576,w291,w309],[w589,w284,w5,w0,w3,w309],[w5,w0,w3,w546,w291,w398],[w284,w320,w5,w0,w3,w546],[w321,w5,w0,w3,w546,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 3 [246409968]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w0,w590,w3,w19,w406,w309],[w5,w0,w3,w591,w406,w309],[w5,w0,w3,w406,w394,w309],[w70,w3,w72,w19,w327,w309],[w5,w3,w27,w19,w327,w592],[w5,w0,w3,w19,w370,w592],[w5,w3,w27,w593,w19,w327],[w118,w0,w3,w19,w370,w309],[w28,w5,w27,w19,w417,w309],[w321,w28,w313,w5,w27,w19],[w313,w5,w3,w27,w416,w34],[w594,w3,w27,w416,w34,w309],[w594,w3,w27,w19,w417,w309],[w5,w3,w27,w416,w417,w309],[w5,w3,w27,w417,w474,w309],[w420,w284,w5,w0,w3,w309],[w595,w5,w390,w19,w34,w309],[w595,w5,w0,w51,w291,w309],[w282,w5,w3,w27,w324,w309],[w326,w5,w3,w27,w288,w309],[w5,w369,w27,w324,w34,w309],[w313,w5,w390,w27,w324,w34],[w313,w5,w369,w27,w324,w34],[w313,w5,w475,w3,w324,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 4 [11722209295]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w313,w5,w3,w27,w34,w329],[w326,w313,w5,w3,w27,w34],[w5,w0,w27,w51,w329,w309],[w52,w326,w5,w0,w27,w309],[w325,w326,w5,w0,w3,w309],[w74,w5,w27,w19,w327,w309],[w478,w5,w27,w19,w327,w309],[w5,w390,w27,w19,w327,w309],[w420,w421,w5,w0,w3,w309],[w369,w360,w27,w19,w34,w309],[w360,w3,w27,w34,w329,w309],[w326,w360,w3,w27,w34,w309],[w360,w3,w27,w327,w291,w309],[w284,w360,w3,w27,w327,w309],[w360,w3,w27,w327,w329,w309],[w421,w360,w3,w27,w327,w309],[w596,w360,w3,w27,w34,w309],[w597,w3,w27,w327,w291,w309],[w284,w597,w3,w27,w327,w309],[w597,w3,w27,w327,w329,w309],[w421,w597,w3,w27,w327,w309],[w595,w5,w3,w34,w329,w309],[w326,w595,w5,w3,w34,w309],[w595,w5,w3,w327,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [8452239]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w595,w5,w596,w3,w34,w309],[w420,w284,w5,w3,w27,w309],[w580,w595,w5,w3,w19,w309],[w325,w284,w595,w5,w3,w309],[w595,w5,w3,w413,w34,w309],[w595,w5,w3,w19,w370,w309],[w5,w3,w27,w327,w329,w309],[w326,w5,w3,w27,w327,w309],[w5,w596,w3,w27,w327,w309],[w598,w5,w3,w27,w327,w309],[w599,w5,w3,w27,w19,w309],[w600,w5,w3,w19,w327,w309],[w5,w3,w27,w601,w327,w309],[w5,w3,w27,w19,w327,w602],[w5,w3,w27,w603,w327,w309],[w5,w604,w27,w19,w327,w309],[w605,w5,w27,w19,w327,w309],[w3,w606,w27,w19,w327,w309],[w607,w3,w27,w19,w327,w309],[w608,w5,w3,w19,w327,w309],[w5,w3,w27,w609,w327,w309],[w5,w3,w27,w610,w327,w309],[w611,w5,w3,w19,w327,w309],[w5,w477,w27,w19,w327,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 6 [65194570779451]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w612,w3,w27,w19,w327,w309],[w613,w3,w27,w19,w327,w309],[w5,w3,w614,w19,w327,w309],[w387,w3,w27,w19,w327,w309],[w362,w3,w27,w19,w327,w309],[w5,w3,w27,w388,w327,w309],[w615,w5,w3,w27,w19,w309],[w420,w421,w5,w3,w27,w309],[w5,w3,w424,w19,w327,w616],[w584,w3,w27,w19,w327,w309],[w617,w3,w27,w19,w327,w309],[w585,w3,w27,w19,w327,w309],[w618,w3,w27,w19,w327,w309],[w5,w3,w27,w413,w327,w309],[w5,w3,w619,w19,w327,w309],[w5,w620,w27,w19,w327,w309],[w5,w621,w27,w19,w327,w309],[w460,w5,w3,w424,w19,w34],[w425,w5,w538,w3,w19,w34],[w284,w5,w0,w27,w488,w309],[w284,w478,w5,w27,w288,w309],[w425,w5,w0,w3,w19,w34],[w5,w3,w19,w288,w462,w342],[w284,w5,w3,w424,w288,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 1 [0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w5,w0,w3,w462,w291,w342],[w463,w284,w5,w0,w3,w342],[w622,w0,w3,w19,w370,w309],[w5,w0,w623,w51,w291,w309],[w5,w0,w3,w331,w291,w309],[w624,w284,w5,w0,w3,w309],[w284,w5,w390,w27,w288,w309],[w5,w0,w27,w334,w291,w309],[w335,w284,w5,w0,w27,w309],[w325,w284,w5,w0,w390,w309],[w422,w5,w390,w19,w34,w309],[w5,w475,w390,w424,w19,w34],[w5,w390,w27,w319,w291,w309],[w318,w284,w5,w390,w27,w309],[w284,w320,w313,w5,w390,w27],[w321,w313,w5,w390,w27,w19],[w5,w475,w3,w413,w34,w309],[w5,w475,w3,w19,w370,w309],[w5,w369,w27,w19,w625,w309],[w5,w369,w27,w319,w291,w309],[w371,w313,w422,w19,w34,w309],[w284,w320,w313,w5,w369,w27],[w321,w313,w5,w369,w27,w19],[w626,w313,w5,w3,w27,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w463,w284,w313,w5,w3,w27],[w313,w5,w3,w27,w19,w627],[w284,w313,w5,w3,w27,w628],[w461,w580,w313,w5,w3,w19],[w461,w325,w284,w313,w5,w3],[w5,w0,w27,w19,w380,w309],[w440,w5,w0,w348,w19,w34],[w284,w5,w3,w27,w540,w309],[w5,w3,w27,w494,w291,w309],[w495,w284,w5,w3,w27,w309],[w400,w5,w27,w51,w291,w309],[w5,w0,w3,w19,w629,w309],[w5,w361,w3,w424,w19,w34],[w613,w0,w3,w19,w370,w309],[w5,w630,w27,w19,w375,w309],[w5,w630,w3,w413,w34,w309],[w5,w630,w3,w19,w370,w309],[w5,w0,w3,w413,w476,w309],[w448,w444,w3,w424,w19,w34],[w284,w5,w3,w27,w446,w309],[w5,w444,w27,w51,w291,w309],[w325,w284,w5,w444,w3,w309],[w5,w444,w3,w631,w19,w34],[w284,w5,w3,w27,w632,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [11308]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w5,w385,w27,w51,w291,w309],[w325,w284,w5,w385,w3,w309],[w633,w5,w0,w3,w388,w34],[w339,w5,w3,w27,w288,w309],[w5,w0,w27,w51,w394,w309],[w52,w339,w5,w0,w27,w309],[w325,w339,w5,w0,w3,w309],[w633,w5,w0,w3,w19,w375],[w449,w5,w3,w27,w446,w309],[w425,w5,w3,w19,w34,w288],[w284,w5,w3,w424,w288,w616],[w445,w425,w5,w3,w19,w34],[w5,w0,w3,w19,w634,w34],[w425,w635,w0,w3,w19,w34],[w425,w636,w0,w3,w19,w34],[w425,w5,w361,w3,w19,w34],[w425,w5,w0,w3,w34,w291],[w284,w425,w5,w0,w3,w34],[w425,w584,w0,w3,w19,w34],[w425,w617,w0,w3,w19,w34],[w617,w0,w3,w19,w370,w309],[w425,w5,w475,w3,w19,w34],[w425,w585,w0,w3,w19,w34],[w425,w618,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [868156]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w425,w5,w444,w3,w19,w34],[w425,w5,w0,w3,w413,w34],[w425,w5,w0,w3,w466,w34],[w425,w5,w0,w3,w19,w370],[w425,w5,w0,w3,w464,w19],[w461,w585,w0,w3,w19,w370],[w461,w618,w0,w390,w19,w34],[w461,w5,w444,w390,w19,w34],[w461,w5,w444,w3,w413,w34],[w461,w5,w444,w3,w19,w370],[w461,w5,w0,w390,w19,w370],[w461,w372,w5,w0,w51,w291],[w461,w52,w284,w372,w5,w0],[w465,w5,w3,w27,w288,w309],[w5,w0,w27,w51,w467,w309],[w52,w465,w5,w0,w27,w309],[w325,w465,w5,w0,w3,w309],[w468,w5,w3,w27,w446,w309],[w5,w0,w27,w334,w467,w309],[w637,w5,w0,w3,w19,w370],[w448,w444,w390,w19,w34,w309],[w448,w444,w3,w413,w34,w309],[w448,w444,w3,w19,w370,w309],[w465,w5,w0,w3,w288,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 5 [14006951295803]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w52,w465,w5,w0,w3,w309],[w465,w638,w0,w3,w34,w309],[w5,w0,w3,w334,w467,w309],[w18,w117,w390,w19,w34,w309],[w18,w117,w426,w19,w34,w403],[w74,w323,w117,w19,w34,w309],[w639,w323,w117,w3,w19,w309],[w323,w117,w19,w34,w309,w403],[w28,w117,w3,w19,w417,w309],[w117,w3,w19,w120,w319,w309],[w284,w313,w117,w3,w120,w309],[w28,w117,w3,w319,w291,w309],[w318,w284,w28,w117,w3,w309],[w284,w320,w28,w313,w117,w3],[w321,w28,w313,w117,w3,w19],[w117,w412,w3,w19,w34,w309],[w118,w0,w3,w388,w34,w470],[w118,w0,w3,w19,w375,w470],[w118,w0,w3,w426,w388,w34],[w118,w0,w3,w426,w19,w375],[w118,w0,w3,w471,w291,w309],[w472,w284,w118,w0,w3,w309],[w118,w0,w3,w426,w291,w398],[w284,w320,w118,w0,w3,w426]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 3 [2865979]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w321,w118,w0,w3,w426,w19],[w28,w118,w3,w319,w291,w309],[w318,w284,w28,w118,w3,w309],[w284,w320,w28,w313,w118,w3],[w321,w28,w313,w118,w3,w19],[w118,w0,w3,w388,w34,w342],[w118,w0,w3,w19,w375,w342],[w313,w118,w0,w3,w388,w34],[w313,w118,w0,w3,w19,w375],[w321,w313,w118,w0,w3,w19],[w118,w0,w3,w388,w375,w309],[w118,w0,w3,w375,w394,w309],[w52,w640,w5,w0,w3,w309],[w5,w475,w3,w508,w34,w309],[w5,w0,w3,w508,w476,w309],[w5,w0,w3,w429,w641,w309],[w613,w0,w3,w19,w507,w309],[w5,w475,w3,w19,w507,w309],[w5,w0,w3,w19,w642,w309],[w643,w5,w3,w19,w34,w470],[w28,w5,w3,w19,w417,w470],[w5,w0,w3,w416,w34,w470],[w5,w0,w3,w19,w417,w470],[w5,w3,w19,w327,w429,w470]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 5 [573258555]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w432,w5,w3,w19,w327,w470],[w362,w0,w3,w388,w34,w470],[w362,w0,w3,w19,w375,w470],[w323,w5,w426,w19,w34,w403],[w28,w5,w3,w19,w583,w309],[w28,w5,w3,w426,w19,w417],[w5,w0,w3,w426,w19,w642],[w5,w0,w3,w426,w291,w530],[w284,w644,w5,w0,w3,w426],[w28,w313,w5,w3,w416,w34],[w28,w18,w5,w388,w34,w342],[w28,w18,w5,w19,w375,w342],[w323,w5,w0,w416,w34,w309],[w323,w5,w0,w19,w417,w309],[w28,w18,w5,w416,w34,w342],[w28,w18,w5,w19,w417,w342],[w321,w28,w18,w5,w19,w342],[w28,w594,w3,w416,w34,w309],[w28,w594,w3,w19,w417,w309],[w28,w5,w19,w417,w309,w403],[w28,w5,w3,w416,w417,w309],[w28,w5,w3,w417,w474,w309],[w28,w5,w3,w19,w327,w602],[w28,w613,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 8 [32572722990758809]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w28,w362,w3,w19,w327,w309],[w28,w5,w3,w388,w327,w309],[w645,w5,w3,w19,w327,w309],[w356,w5,w3,w119,w34,w399],[w356,w5,w3,w19,w120,w398],[w574,w284,w28,w5,w3,w309],[w284,w320,w28,w356,w5,w3],[w321,w28,w356,w5,w3,w19],[w356,w5,w3,w413,w34,w309],[w356,w5,w3,w19,w370,w309],[w345,w356,w5,w3,w492,w34],[w357,w356,w5,w3,w19,w309],[w358,w356,w5,w3,w34,w399],[w356,w5,w3,w319,w291,w309],[w320,w356,w5,w3,w19,w319],[w284,w320,w313,w356,w5,w3],[w321,w313,w356,w5,w3,w19],[w28,w5,w367,w19,w34,w309],[w28,w5,w369,w19,w370,w309],[w28,w5,w361,w19,w34,w309],[w28,w5,w3,w494,w291,w309],[w495,w284,w28,w5,w3,w309],[w28,w613,w444,w19,w34,w309],[w28,w613,w0,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 15 [13483213990711563193,14636132204905476575,932761]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w28,w5,w475,w19,w375,w309],[w646,w444,w3,w19,w34,w309],[w646,w0,w3,w388,w34,w309],[w646,w0,w3,w19,w375,w309],[w646,w0,w483,w3,w19,w309],[w412,w647,w3,w19,w34,w309],[w5,w444,w3,w19,w333,w309],[w444,w648,w3,w19,w34,w309],[w649,w444,w3,w19,w34,w309],[w284,w28,w5,w3,w446,w309],[w339,w5,w0,w3,w120,w309],[w339,w28,w5,w3,w288,w309],[w449,w28,w5,w3,w446,w309],[w5,w0,w3,w19,w417,w342],[w313,w5,w0,w3,w19,w650],[w5,w0,w3,w474,w309,w651],[w384,w0,w3,w416,w34,w309],[w384,w0,w3,w19,w417,w309],[w0,w594,w3,w416,w34,w342],[w0,w594,w3,w19,w417,w342],[w652,w0,w594,w3,w19,w34],[w653,w0,w3,w416,w34,w342],[w653,w0,w3,w19,w417,w342],[w5,w3,w416,w34,w288,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 7 [61675977779753852]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_41 : List (List Nat) := [[w5,w3,w19,w288,w417,w342],[w445,w5,w3,w416,w34,w342],[w445,w5,w3,w19,w417,w342],[w654,w5,w0,w3,w416,w342],[w359,w5,w0,w3,w34,w342],[w655,w5,w0,w3,w417,w342],[w5,w0,w3,w417,w291,w342],[w5,w0,w656,w3,w34,w342],[w359,w5,w0,w3,w288,w309],[w5,w0,w3,w416,w34,w515],[w5,w0,w3,w19,w417,w515],[w5,w0,w3,w474,w309,w530],[w5,w3,w324,w34,w56,w342],[w5,w0,w3,w56,w329,w309],[w330,w5,w3,w324,w34,w342],[w330,w326,w5,w0,w3,w309],[w74,w18,w5,w324,w34,w309],[w5,w444,w3,w324,w34,w342],[w18,w5,w324,w34,w51,w342],[w52,w18,w5,w324,w34,w342],[w18,w5,w657,w324,w34,w342],[w478,w18,w5,w324,w34,w342],[w18,w5,w3,w34,w329,w342],[w326,w18,w5,w3,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_41 : LevelN true stop_T 5 stop_d_5_41 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 16 [12817203986360545759,18094898917758541310,17348392619597494671,12816976387486375815,34815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_42 : List (List Nat) := [[w18,w5,w0,w51,w329,w309],[w52,w326,w18,w5,w0,w309],[w5,w3,w19,w327,w331,w342],[w5,w0,w3,w331,w329,w309],[w74,w18,w5,w19,w327,w309],[w5,w444,w3,w19,w327,w342],[w18,w5,w657,w19,w327,w342],[w478,w18,w5,w19,w327,w342],[w349,w5,w444,w3,w19,w34],[w588,w658,w0,w19,w34,w309],[w478,w384,w18,w19,w34,w309],[w284,w18,w5,w0,w488,w309],[w18,w659,w390,w19,w34,w309],[w18,w5,w0,w19,w333,w309],[w5,w0,w390,w19,w333,w309],[w18,w5,w0,w334,w291,w309],[w335,w284,w18,w5,w0,w309],[w5,w0,w3,w660,w394,w309],[w0,w360,w348,w51,w291,w309],[w52,w284,w0,w360,w348,w309],[w0,w360,w3,w429,w291,w309],[w430,w284,w0,w360,w3,w309],[w0,w360,w3,w661,w291,w309],[w662,w0,w360,w51,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_42 : LevelN true stop_T 5 stop_d_5_42 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 10 [16107113617838437759,10011961426769411985,238047]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_43 : List (List Nat) := [[w0,w360,w3,w51,w329,w309],[w336,w360,w3,w324,w34,w309],[w52,w326,w0,w360,w3,w309],[w0,w360,w3,w429,w329,w309],[w336,w360,w3,w19,w327,w309],[w597,w0,w348,w51,w291,w309],[w597,w0,w3,w429,w291,w309],[w430,w284,w597,w0,w3,w309],[w597,w0,w3,w51,w329,w309],[w52,w326,w597,w0,w3,w309],[w597,w475,w3,w324,w34,w309],[w597,w0,w3,w324,w476,w309],[w478,w597,w3,w19,w327,w309],[w597,w0,w3,w429,w329,w309],[w597,w336,w3,w19,w327,w309],[w597,w475,w3,w19,w327,w309],[w597,w0,w3,w19,w437,w309],[w597,w0,w3,w388,w34,w342],[w597,w0,w3,w19,w375,w342],[w663,w5,w3,w19,w327,w309],[w5,w0,w348,w51,w329,w309],[w52,w326,w5,w0,w348,w309],[w5,w0,w3,w429,w329,w309],[w430,w326,w5,w0,w3,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_43 : LevelN true stop_T 5 stop_d_5_43 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 12 [3155839354244612575,224073732557577]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_44 : List (List Nat) := [[w478,w5,w348,w19,w327,w309],[w664,w5,w3,w19,w327,w309],[w5,w0,w348,w19,w315,w309],[w313,w5,w0,w348,w19,w315],[w313,w5,w0,w3,w19,w437],[w313,w5,w0,w348,w51,w291],[w52,w284,w313,w5,w0,w348],[w313,w5,w0,w3,w429,w291],[w430,w284,w313,w5,w0,w3],[w362,w0,w348,w19,w34,w342],[w5,w0,w348,w19,w375,w342],[w5,w348,w19,w288,w51,w342],[w5,w3,w19,w288,w429,w342],[w284,w5,w3,w348,w288,w342],[w665,w5,w0,w348,w19,w342],[w5,w0,w348,w51,w291,w342],[w52,w284,w5,w0,w348,w342],[w658,w0,w348,w19,w34,w342],[w5,w0,w3,w429,w291,w342],[w430,w284,w5,w0,w3,w342],[w5,w0,w348,w19,w642,w309],[w5,w0,w3,w661,w329,w309],[w432,w326,w5,w0,w3,w309],[w5,w666,w3,w324,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_44 : LevelN true stop_T 5 stop_d_5_44 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 7 [188096737339]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_45 : List (List Nat) := [[w478,w662,w5,w324,w34,w309],[w662,w5,w0,w51,w329,w309],[w52,w326,w662,w5,w0,w309],[w5,w666,w3,w19,w327,w309],[w478,w662,w5,w19,w327,w309],[w662,w5,w667,w19,w34,w309],[w5,w336,w3,w324,w327,w309],[w613,w0,w3,w324,w327,w309],[w5,w475,w3,w324,w327,w309],[w5,w0,w3,w324,w437,w309],[w5,w0,w3,w324,w315,w309],[w5,w369,w3,w324,w34,w342],[w478,w313,w5,w3,w324,w34],[w313,w613,w0,w3,w324,w34],[w313,w5,w0,w3,w324,w476],[w371,w313,w0,w3,w324,w34],[w313,w5,w0,w3,w324,w315],[w313,w5,w0,w3,w51,w329],[w313,w5,w336,w3,w324,w34],[w52,w326,w313,w5,w0,w3],[w362,w0,w3,w324,w34,w342],[w5,w3,w324,w288,w51,w342],[w326,w5,w3,w288,w342],[w431,w5,w3,w324,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_45 : LevelN true stop_T 5 stop_d_5_45 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 26 [13775117053124950987,17636622858138595328,912836595316116509,11797196300267]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_46 : List (List Nat) := [[w5,w0,w3,w51,w329,w342],[w52,w326,w5,w0,w3,w342],[w658,w0,w3,w324,w34,w342],[w440,w5,w0,w3,w324,w34],[w668,w475,w3,w324,w34,w309],[w373,w5,w475,w3,w324,w34],[w496,w5,w444,w3,w324,w34],[w448,w444,w3,w324,w34,w309],[w5,w369,w3,w19,w327,w342],[w313,w613,w0,w3,w19,w327],[w371,w313,w0,w3,w19,w327],[w5,w3,w667,w19,w327,w309],[w669,w5,w0,w3,w329,w309],[w5,w0,w3,w601,w429,w309],[w5,w0,w3,w19,w327,w670],[w5,w0,w3,w19,w602,w429],[w362,w0,w3,w19,w327,w342],[w81,w5,w3,w19,w327,w342],[w5,w82,w3,w19,w327,w342],[w658,w0,w3,w19,w327,w342],[w318,w5,w3,w19,w429,w342],[w5,w3,w19,w327,w671,w309],[w478,w5,w477,w3,w19,w327],[w478,w658,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_46 : LevelN true stop_T 5 stop_d_5_46 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 25 [7133615906317268527,8049886240569268351,13229670748482877371,62107651]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_47 : List (List Nat) := [[w5,w621,w3,w19,w327,w342],[w607,w0,w3,w19,w429,w309],[w5,w0,w3,w609,w429,w309],[w672,w5,w0,w3,w19,w309],[w432,w5,w3,w19,w327,w673],[w5,w336,w3,w327,w329,w309],[w440,w5,w0,w3,w19,w327],[w613,w0,w3,w327,w329,w309],[w668,w475,w3,w19,w327,w309],[w5,w475,w3,w327,w329,w309],[w5,w0,w3,w437,w329,w309],[w5,w0,w3,w437,w674,w309],[w496,w5,w444,w3,w19,w327],[w448,w444,w3,w19,w327,w309],[w0,w360,w3,w19,w315,w309],[w5,w538,w3,w19,w315,w342],[w349,w362,w0,w3,w19,w34],[w349,w5,w0,w3,w388,w34],[w349,w5,w0,w3,w19,w375],[w349,w658,w0,w3,w19,w34],[w349,w675,w0,w3,w19,w34],[w676,w349,w0,w3,w19,w34],[w349,w5,w0,w3,w677,w34],[w349,w5,w0,w3,w19,w678]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_47 : LevelN true stop_T 5 stop_d_5_47 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 11 [8915785733247907643,7388987]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_48 : List (List Nat) := [[w679,w349,w5,w0,w3,w19],[w680,w284,w349,w5,w0,w3],[w665,w349,w5,w0,w3,w19],[w349,w5,w0,w3,w51,w291],[w52,w284,w349,w5,w0,w3],[w0,w681,w3,w19,w34,w342],[w349,w5,w3,w19,w678,w309],[w5,w538,w361,w3,w19,w34],[w682,w0,w3,w19,w437,w309],[w5,w0,w3,w491,w437,w309],[w5,w683,w444,w3,w19,w34],[w444,w684,w3,w19,w34,w309],[w5,w0,w390,w19,w375,w342],[w5,w369,w0,w19,w375,w342],[w5,w3,w19,w540,w429,w342],[w330,w5,w3,w19,w540,w342],[w362,w0,w3,w388,w34,w342],[w362,w0,w3,w19,w375,w342],[w5,w0,w3,w685,w375,w342],[w5,w0,w3,w388,w686,w342],[w5,w0,w3,w687,w19,w375],[w387,w0,w3,w388,w375,w342],[w384,w0,w3,w388,w34,w342],[w387,w0,w481,w3,w19,w375]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_48 : LevelN true stop_T 5 stop_d_5_48 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 4 [33079671663]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_49 : List (List Nat) := [[w384,w0,w3,w19,w375,w342],[w387,w0,w3,w375,w394,w342],[w384,w0,w481,w3,w19,w34],[w362,w0,w3,w508,w34,w342],[w362,w0,w3,w19,w507,w342],[w362,w0,w3,w688,w19,w34],[w385,w442,w3,w19,w34,w342],[w362,w0,w483,w3,w388,w342],[w0,w442,w3,w388,w34,w342],[w362,w3,w388,w34,w288,w342],[w445,w362,w3,w388,w34,w342],[w362,w0,w3,w34,w394,w342],[w339,w362,w0,w3,w34,w342],[w362,w0,w3,w19,w498,w342],[w362,w0,w482,w3,w375,w342],[w362,w3,w19,w375,w288,w342],[w445,w362,w3,w19,w375,w342],[w362,w0,w3,w375,w291,w342],[w0,w442,w3,w19,w375,w342],[w362,w0,w3,w500,w34,w342],[w502,w362,w0,w3,w34,w342],[w689,w0,w3,w388,w34,w342],[w689,w0,w3,w19,w375,w342],[w5,w444,w3,w508,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_49 : LevelN true stop_T 5 stop_d_5_49 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [1831359]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_50 : List (List Nat) := [[w5,w444,w3,w19,w507,w342],[w5,w444,w3,w688,w19,w34],[w5,w0,w3,w688,w388,w34],[w5,w0,w3,w688,w19,w375],[w5,w509,w3,w19,w34,w342],[w618,w0,w3,w388,w34,w342],[w618,w0,w3,w19,w375,w342],[w5,w385,w3,w413,w34,w342],[w5,w0,w3,w413,w375,w342],[w5,w385,w3,w19,w370,w342],[w5,w0,w3,w388,w370,w342],[w690,w0,w3,w388,w34,w342],[w690,w0,w3,w19,w375,w342],[w445,w5,w3,w388,w375,w342],[w339,w5,w0,w3,w375,w342],[w691,w0,w3,w388,w34,w342],[w339,w373,w5,w3,w288,w342],[w692,w0,w3,w388,w34,w342],[w445,w5,w3,w388,w288,w342],[w339,w5,w0,w3,w288,w342],[w5,w3,w388,w288,w51,w342],[w339,w5,w3,w388,w288,w342],[w339,w5,w3,w288,w342],[w693,w0,w3,w388,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_50 : LevelN true stop_T 5 stop_d_5_50 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 10 [18252984828328409615,48320770584743906]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_51 : List (List Nat) := [[w445,w693,w3,w388,w34,w342],[w5,w0,w3,w51,w394,w342],[w52,w339,w5,w0,w3,w342],[w658,w0,w3,w388,w34,w342],[w363,w0,w3,w388,w34,w342],[w339,w363,w0,w3,w34,w342],[w694,w0,w3,w19,w375,w342],[w502,w5,w0,w3,w375,w342],[w5,w0,w3,w695,w375,w342],[w122,w0,w3,w19,w375,w342],[w5,w0,w519,w19,w375,w342],[w5,w0,w696,w19,w375,w342],[w697,w0,w3,w19,w375,w342],[w5,w0,w524,w19,w375,w342],[w698,w5,w0,w3,w19,w375],[w699,w0,w3,w19,w375,w342],[w527,w528,w5,w3,w19,w342],[w5,w0,w3,w529,w375,w342],[w658,w0,w3,w19,w375,w342],[w658,w0,w3,w19,w370,w309],[w284,w658,w0,w3,w488,w309],[w313,w622,w0,w3,w388,w34],[w313,w622,w0,w3,w19,w375],[w622,w0,w3,w388,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_51 : LevelN true stop_T 5 stop_d_5_51 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 1 [508383]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_52 : List (List Nat) := [[w622,w0,w3,w375,w394,w309],[w5,w0,w489,w19,w315,w309],[w313,w5,w0,w489,w19,w315],[w313,w5,w0,w489,w51,w291],[w52,w284,w313,w5,w0,w489],[w659,w0,w3,w19,w315,w309],[w349,w5,w0,w3,w700,w34],[w349,w618,w0,w3,w19,w34],[w349,w5,w0,w3,w413,w34],[w349,w5,w0,w3,w19,w370],[w371,w349,w0,w3,w19,w34],[w349,w5,w0,w3,w701,w34],[w349,w5,w0,w3,w19,w315],[w357,w349,w5,w0,w3,w19],[w349,w5,w3,w19,w319,w288],[w349,w5,w0,w3,w319,w291],[w318,w284,w349,w5,w0,w3],[w539,w364,w313,w5,w0,w3],[w349,w5,w3,w19,w315,w309],[w534,w0,w3,w19,w366,w309],[w364,w534,w0,w3,w309],[w5,w0,w3,w19,w311,w309],[w5,w361,w390,w19,w34,w309],[w5,w0,w390,w19,w311,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_52 : LevelN true stop_T 5 stop_d_5_52 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 11 [3744683449694614863,194283910777980]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_53 : List (List Nat) := [[w368,w367,w0,w19,w34,w309],[w5,w367,w361,w19,w34,w309],[w702,w5,w367,w0,w34,w309],[w5,w367,w0,w19,w311,w309],[w313,w5,w0,w3,w19,w703],[w5,w369,w0,w390,w19,w375],[w5,w0,w3,w390,w491,w34],[w5,w0,w390,w19,w629,w309],[w496,w5,w0,w390,w19,w375],[w5,w0,w3,w413,w315,w309],[w371,w0,w3,w19,w370,w309],[w5,w369,w0,w19,w370,w403],[w371,w369,w0,w19,w370,w309],[w5,w369,w475,w19,w370,w309],[w374,w5,w369,w0,w370,w309],[w5,w369,w0,w19,w311,w309],[w585,w0,w3,w19,w315,w309],[w371,w367,w0,w19,w34,w309],[w5,w367,w475,w19,w34,w309],[w374,w5,w367,w0,w34,w309],[w5,w367,w0,w19,w315,w309],[w372,w369,w312,w19,w34,w309],[w372,w371,w0,w19,w315,w309],[w313,w312,w3,w701,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_53 : LevelN true stop_T 5 stop_d_5_53 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 19 [9204264696878594703,4159341161132701945,13327272927989543615,1032671]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_54 : List (List Nat) := [[w313,w312,w3,w19,w315,w309],[w313,w411,w312,w3,w19,w34],[w373,w313,w369,w312,w19,w34],[w373,w371,w313,w374,w0,w34],[w373,w371,w313,w0,w19,w315],[w371,w313,w369,w0,w19,w375],[w371,w313,w0,w3,w388,w34],[w371,w313,w0,w3,w19,w375],[w558,w371,w313,w0,w19,w34],[w321,w371,w313,w0,w3,w19],[w313,w5,w0,w704,w19,w315],[w313,w5,w369,w0,w19,w703],[w365,w5,w0,w19,w315,w309],[w5,w0,w705,w19,w315,w309],[w5,w0,w3,w19,w706,w309],[w5,w0,w3,w334,w707,w309],[w313,w5,w0,w3,w388,w315],[w313,w5,w0,w3,w707,w530],[w708,w410,w313,w5,w0,w3],[w709,w313,w5,w0,w3,w19],[w313,w374,w5,w369,w0,w375],[w313,w5,w0,w3,w19,w380],[w313,w0,w710,w3,w19,w437],[w682,w313,w0,w3,w491,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_54 : LevelN true stop_T 5 stop_d_5_54 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 15 [17487989587136463327,15123027018441154504,12168488960533170]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_55 : List (List Nat) := [[w682,w313,w0,w3,w19,w437],[w711,w313,w5,w0,w3,w491],[w712,w313,w5,w0,w3,w34],[w713,w313,w5,w0,w3,w437],[w313,w5,w0,w3,w437,w291],[w52,w284,w313,w5,w0,w683],[w313,w5,w0,w376,w3,w34],[w682,w0,w3,w491,w34,w403],[w682,w0,w3,w19,w437,w403],[w400,w5,w0,w3,w491,w34],[w5,w0,w3,w491,w437,w403],[w313,w613,w0,w3,w388,w34],[w313,w613,w0,w3,w19,w375],[w313,w5,w630,w3,w388,w34],[w313,w5,w630,w3,w19,w375],[w313,w5,w0,w3,w388,w476],[w384,w313,w0,w3,w388,w34],[w384,w313,w0,w3,w19,w375],[w362,w385,w3,w688,w19,w34],[w448,w313,w444,w3,w388,w34],[w448,w313,w444,w3,w19,w375],[w690,w313,w0,w3,w388,w34],[w690,w313,w0,w3,w19,w375],[w5,w385,w3,w688,w388,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_55 : LevelN true stop_T 5 stop_d_5_55 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 10 [4403947852506049339,724253483]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_56 : List (List Nat) := [[w690,w313,w385,w3,w388,w34],[w692,w313,w0,w3,w388,w34],[w339,w313,w5,w0,w3,w288],[w313,w693,w0,w3,w388,w34],[w313,w5,w0,w3,w51,w394],[w52,w339,w313,w5,w0,w3],[w313,w363,w0,w3,w388,w34],[w313,w5,w714,w3,w388,w34],[w313,w5,w715,w3,w388,w34],[w339,w313,w363,w0,w3,w34],[w339,w313,w5,w714,w3,w34],[w339,w313,w5,w715,w3,w34],[w313,w699,w0,w3,w19,w375],[w5,w0,w716,w3,w19,w375],[w387,w385,w3,w439,w19,w34],[w387,w0,w3,w439,w19,w375],[w5,w444,w3,w439,w388,w34],[w5,w444,w3,w439,w19,w375],[w5,w3,w439,w19,w540,w309],[w5,w0,w3,w19,w717,w309],[w5,w3,w439,w19,w540,w403],[w384,w385,w477,w3,w19,w34],[w384,w0,w477,w3,w19,w375],[w5,w0,w3,w379,w380,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_56 : LevelN true stop_T 5 stop_d_5_56 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [171]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_57 : List (List Nat) := [[w5,w0,w3,w380,w383,w309],[w440,w5,w0,w3,w377,w34],[w440,w5,w0,w3,w19,w540],[w5,w718,w361,w3,w19,w34],[w400,w5,w0,w3,w379,w34],[w5,w0,w3,w379,w380,w403],[w440,w378,w0,w3,w379,w34],[w440,w378,w0,w3,w19,w380],[w440,w719,w0,w3,w19,w34],[w440,w5,w0,w3,w720,w34],[w440,w5,w0,w3,w19,w382],[w5,w0,w361,w3,w379,w34],[w5,w0,w361,w3,w19,w380],[w440,w5,w0,w3,w721,w34],[w440,w5,w0,w3,w19,w717],[w722,w5,w0,w3,w379,w34],[w722,w5,w0,w3,w19,w380],[w440,w5,w0,w3,w379,w380],[w440,w5,w0,w3,w380,w383],[w723,w381,w0,w19,w34,w309],[w381,w724,w0,w19,w34,w309],[w440,w381,w0,w379,w34,w309],[w440,w381,w0,w19,w380,w309],[w381,w0,w19,w380,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_57 : LevelN true stop_T 5 stop_d_5_57 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 19 [16081031685477814751,5486185841858504145,16785396019377206207,45]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_58 : List (List Nat) := [[w440,w0,w310,w19,w34,w309],[w440,w5,w0,w19,w382,w309],[w5,w0,w361,w19,w380,w309],[w440,w5,w0,w19,w717,w309],[w722,w5,w0,w19,w380,w309],[w440,w5,w0,w379,w380,w309],[w440,w5,w0,w380,w383,w309],[w362,w0,w3,w19,w540,w309],[w5,w444,w3,w19,w540,w309],[w5,w0,w3,w388,w540,w309],[w718,w442,w3,w19,w34,w309],[w52,w725,w5,w0,w3,w309],[w5,w0,w3,w19,w540,w602],[w5,w82,w3,w19,w540,w309],[w5,w0,w3,w429,w726,w309],[w5,w336,w3,w19,w540,w309],[w613,w0,w3,w388,w375,w309],[w613,w0,w3,w375,w394,w309],[w387,w385,w475,w3,w19,w34],[w387,w727,w0,w3,w19,w34],[w387,w0,w475,w3,w19,w375],[w5,w475,w444,w3,w388,w34],[w5,w475,w444,w3,w19,w375],[w5,w0,w361,w3,w388,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_58 : LevelN true stop_T 5 stop_d_5_58 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 14 [10321108716741413874,343318311133754318]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_59 : List (List Nat) := [[w5,w0,w361,w3,w19,w375],[w5,w475,w3,w388,w375,w309],[w5,w475,w3,w375,w394,w309],[w5,w630,w3,w388,w375,w309],[w5,w630,w3,w375,w394,w309],[w387,w385,w0,w3,w386,w34],[w387,w0,w3,w386,w375],[w373,w384,w0,w3,w386,w34],[w5,w0,w444,w3,w379,w34],[w5,w0,w444,w3,w386,w375],[w5,w0,w3,w388,w380,w309],[w5,w0,w3,w380,w394,w309],[w440,w387,w0,w3,w388,w34],[w440,w387,w0,w3,w19,w375],[w440,w387,w0,w3,w379,w34],[w440,w387,w0,w3,w19,w380],[w440,w384,w0,w3,w19,w34],[w440,w5,w0,w3,w508,w34],[w440,w5,w0,w3,w19,w507],[w440,w5,w0,w3,w413,w34],[w440,w5,w0,w3,w19,w370],[w440,w5,w0,w3,w388,w375],[w440,w378,w0,w3,w388,w34],[w722,w5,w0,w3,w388,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_59 : LevelN true stop_T 5 stop_d_5_59 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 11 [16085681250792971763,15122941570239560401,13442556]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_60 : List (List Nat) := [[w440,w5,w0,w3,w388,w380],[w440,w378,w0,w3,w19,w375],[w722,w5,w0,w3,w19,w375],[w440,w5,w0,w3,w379,w375],[w440,w5,w0,w3,w375,w394],[w373,w5,w0,w3,w379,w380],[w728,w387,w0,w3,w19,w34],[w496,w387,w0,w3,w508,w34],[w496,w387,w0,w3,w19,w507],[w496,w384,w385,w3,w19,w34],[w496,w387,w0,w3,w388,w375],[w496,w384,w0,w3,w19,w375],[w496,w387,w0,w3,w375,w394],[w728,w5,w444,w3,w19,w34],[w496,w5,w444,w3,w508,w34],[w496,w5,w444,w3,w19,w507],[w729,w5,w0,w3,w388,w34],[w729,w5,w0,w3,w19,w375],[w440,w362,w0,w19,w380,w309],[w440,w381,w0,w388,w34,w309],[w440,w5,w0,w388,w380,w309],[w440,w381,w0,w19,w375,w309],[w373,w381,w0,w19,w380,w309],[w384,w444,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_60 : LevelN true stop_T 5 stop_d_5_60 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 19 [2157479019671436219,13956910039087152045,12804540584041455092,769465843]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_61 : List (List Nat) := [[w384,w444,w482,w3,w34,w309],[w384,w444,w3,w19,w375,w309],[w384,w444,w483,w3,w19,w309],[w384,w444,w3,w34,w291,w309],[w284,w384,w444,w3,w34,w309],[w384,w444,w3,w19,w34,w399],[w345,w384,w444,w3,w19,w34],[w730,w444,w3,w19,w34,w309],[w284,w387,w0,w3,w446,w309],[w384,w385,w3,w388,w34,w309],[w384,w385,w482,w3,w34,w309],[w384,w385,w3,w19,w375,w309],[w384,w385,w483,w3,w19,w309],[w384,w385,w3,w34,w291,w309],[w284,w384,w385,w3,w34,w309],[w384,w385,w3,w19,w34,w399],[w345,w384,w385,w3,w19,w34],[w284,w387,w0,w3,w632,w309],[w384,w0,w3,w388,w375,w309],[w384,w0,w483,w3,w388,w309],[w384,w0,w3,w34,w394,w309],[w339,w384,w0,w3,w34,w309],[w731,w0,w3,w388,w34,w309],[w339,w387,w0,w3,w288,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_61 : LevelN true stop_T 5 stop_d_5_61 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [659403]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_62 : List (List Nat) := [[w730,w0,w3,w388,w34,w309],[w387,w0,w3,w51,w394,w309],[w52,w339,w387,w0,w3,w309],[w384,w0,w482,w3,w375,w309],[w384,w0,w3,w375,w394,w309],[w449,w384,w0,w3,w375,w309],[w384,w0,w3,w19,w375,w399],[w345,w384,w0,w3,w19,w375],[w449,w387,w0,w3,w446,w309],[w732,w0,w3,w19,w375,w309],[w401,w387,w0,w3,w19,w375],[w384,w733,w3,w19,w34,w309],[w384,w0,w3,w19,w498,w309],[w384,w0,w3,w375,w291,w309],[w284,w384,w0,w3,w375,w309],[w384,w734,w3,w19,w34,w309],[w384,w0,w3,w500,w34,w309],[w502,w384,w0,w3,w34,w309],[w284,w362,w0,w3,w446,w309],[w497,w385,w3,w19,w34,w309],[w284,w362,w0,w3,w632,w309],[w339,w362,w0,w3,w288,w309],[w362,w0,w3,w388,w34,w515],[w449,w362,w0,w3,w446,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_62 : LevelN true stop_T 5 stop_d_5_62 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 5 [223320866600479]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_63 : List (List Nat) := [[w362,w0,w3,w19,w375,w515],[w362,w0,w3,w394,w309,w530],[w735,w736,w0,w3,w19,w309],[w448,w444,w3,w508,w34,w309],[w448,w444,w3,w19,w507,w309],[w448,w509,w3,w19,w34,w309],[w737,w509,w3,w19,w34,w309],[w497,w444,w3,w19,w34,w309],[w487,w5,w444,w3,w34,w399],[w339,w5,w444,w3,w288,w309],[w339,w5,w0,w3,w446,w309],[w5,w738,w444,w3,w388,w34],[w401,w5,w444,w3,w19,w375],[w443,w647,w3,w19,w288,w309],[w444,w739,w3,w19,w34,w309],[w445,w647,w3,w19,w446,w309],[w284,w0,w647,w3,w446,w309],[w736,w448,w444,w19,w34,w309],[w735,w448,w444,w3,w19,w309],[w448,w444,w3,w125,w34,w399],[w740,w444,w3,w19,w34,w309],[w448,w444,w3,w19,w512,w309],[w284,w448,w0,w3,w446,w309],[w690,w385,w3,w413,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_63 : LevelN true stop_T 5 stop_d_5_63 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 8 [17365804007761687999,203]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_64 : List (List Nat) := [[w690,w0,w3,w19,w370,w309],[w690,w385,w3,w19,w370,w309],[w690,w509,w3,w19,w34,w309],[w690,w0,w3,w388,w375,w309],[w339,w5,w0,w3,w632,w309],[w339,w5,w385,w3,w288,w309],[w690,w0,w3,w375,w394,w309],[w692,w0,w3,w388,w375,w309],[w699,w0,w3,w388,w375,w309],[w5,w0,w3,w388,w375,w515],[w692,w514,w0,w3,w388,w34],[w339,w5,w0,w3,w741,w309],[w339,w5,w0,w3,w742,w309],[w502,w5,w0,w3,w446,w309],[w5,w743,w0,w3,w19,w309],[w5,w0,w3,w19,w375,w744],[w745,w5,w0,w3,w19,w309],[w5,w0,w746,w19,w446,w309],[w747,w0,w3,w19,w446,w309],[w699,w0,w3,w19,w375,w515],[w527,w528,w699,w3,w19,w309],[w699,w0,w3,w375,w394,w309],[w527,w528,w5,w3,w19,w515],[w527,w745,w5,w3,w19,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_64 : LevelN true stop_T 5 stop_d_5_64 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 2 [43979]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_65 : List (List Nat) := [[w5,w0,w3,w375,w394,w515],[w5,w0,w3,w529,w309,w530],[w748,w0,w3,w375,w394,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_65 : LevelN true stop_T 5 stop_d_5_65 := levelStep_fast (nl := 86) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ stop_d_5_15)))) ++ ((((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19)) ++ ((stop_d_5_20 ++ stop_d_5_21) ++ (stop_d_5_22 ++ stop_d_5_23))) ++ (((stop_d_5_24 ++ stop_d_5_25) ++ (stop_d_5_26 ++ stop_d_5_27)) ++ ((stop_d_5_28 ++ stop_d_5_29) ++ (stop_d_5_30 ++ (stop_d_5_31 ++ stop_d_5_32)))))) ++ (((((stop_d_5_33 ++ stop_d_5_34) ++ (stop_d_5_35 ++ stop_d_5_36)) ++ ((stop_d_5_37 ++ stop_d_5_38) ++ (stop_d_5_39 ++ stop_d_5_40))) ++ (((stop_d_5_41 ++ stop_d_5_42) ++ (stop_d_5_43 ++ stop_d_5_44)) ++ ((stop_d_5_45 ++ stop_d_5_46) ++ (stop_d_5_47 ++ stop_d_5_48)))) ++ ((((stop_d_5_49 ++ stop_d_5_50) ++ (stop_d_5_51 ++ stop_d_5_52)) ++ ((stop_d_5_53 ++ stop_d_5_54) ++ (stop_d_5_55 ++ stop_d_5_56))) ++ (((stop_d_5_57 ++ stop_d_5_58) ++ (stop_d_5_59 ++ stop_d_5_60)) ++ ((stop_d_5_61 ++ stop_d_5_62) ++ (stop_d_5_63 ++ (stop_d_5_64 ++ stop_d_5_65)))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 stop_l_5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19)) (LevelN_append (LevelN_append stop_l_5_20 stop_l_5_21) (LevelN_append stop_l_5_22 stop_l_5_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_24 stop_l_5_25) (LevelN_append stop_l_5_26 stop_l_5_27)) (LevelN_append (LevelN_append stop_l_5_28 stop_l_5_29) (LevelN_append stop_l_5_30 (LevelN_append stop_l_5_31 stop_l_5_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_33 stop_l_5_34) (LevelN_append stop_l_5_35 stop_l_5_36)) (LevelN_append (LevelN_append stop_l_5_37 stop_l_5_38) (LevelN_append stop_l_5_39 stop_l_5_40))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_41 stop_l_5_42) (LevelN_append stop_l_5_43 stop_l_5_44)) (LevelN_append (LevelN_append stop_l_5_45 stop_l_5_46) (LevelN_append stop_l_5_47 stop_l_5_48)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_49 stop_l_5_50) (LevelN_append stop_l_5_51 stop_l_5_52)) (LevelN_append (LevelN_append stop_l_5_53 stop_l_5_54) (LevelN_append stop_l_5_55 stop_l_5_56))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_57 stop_l_5_58) (LevelN_append stop_l_5_59 stop_l_5_60)) (LevelN_append (LevelN_append stop_l_5_61 stop_l_5_62) (LevelN_append stop_l_5_63 (LevelN_append stop_l_5_64 stop_l_5_65)))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 1563 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w478,w5,w0,w108,w19,w34,w309],[w5,w0,w390,w108,w19,w34,w309],[w5,w0,w3,w19,w749,w309],[w5,w0,w3,w19,w389,w309],[w750,w5,w0,w3,w19,w34,w342],[w478,w58,w5,w0,w19,w34,w309],[w58,w5,w0,w390,w19,w34,w309],[w5,w0,w3,w424,w19,w32,w309],[w372,w5,w0,w3,w19,w32,w309],[w373,w5,w0,w3,w19,w32,w342],[w478,w5,w0,w3,w19,w32,w309],[w5,w0,w3,w390,w19,w32,w309],[w313,w5,w0,w3,w19,w32,w403],[w373,w313,w5,w0,w3,w19,w32],[w313,w5,w0,w3,w19,w32,w399],[w345,w313,w5,w0,w3,w19,w32],[w400,w5,w0,w3,w19,w32,w309],[w5,w0,w444,w3,w19,w32,w309],[w373,w5,w0,w3,w388,w32,w309],[w5,w0,w3,w388,w32,w309],[w373,w5,w0,w3,w19,w392,w309],[w5,w0,w3,w19,w392,w309],[w5,w0,w3,w424,w19,w34,w393],[w373,w5,w0,w3,w388,w34,w393]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 42 [16076607902432439340,9808267208291997825,803880188793088246,14464860373040169903,13091765052273162484,12934209671818737905,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w5,w0,w3,w388,w34,w393],[w373,w5,w0,w3,w19,w375,w393],[w5,w0,w3,w19,w375,w393],[w751,w5,w0,w3,w19,w752,w309],[w5,w0,w3,w19,w752,w309],[w5,w0,w753,w27,w19,w34,w309],[w754,w5,w0,w3,w388,w34],[w754,w5,w0,w3,w19,w375],[w8,w0,w3,w424,w19,w34,w309],[w12,w5,w0,w3,w19,w370,w309],[w372,w8,w0,w3,w19,w34,w309],[w12,w5,w0,w3,w388,w34,w342],[w12,w5,w0,w3,w19,w375,w342],[w478,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w390,w19,w34,w309],[w313,w12,w5,w0,w3,w388,w34],[w313,w12,w5,w0,w3,w19,w375],[w8,w400,w0,w3,w19,w34,w309],[w755,w5,w0,w3,w388,w34,w309],[w755,w5,w0,w3,w19,w375,w309],[w755,w5,w0,w3,w19,w392,w309],[w8,w0,w444,w3,w19,w34,w309],[w12,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w392,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 84 [17805891160239541035,13454133725469846327,13094419705990950003,5185250320906409333,5188065159567225471,13400735205065113355,17562168599457508201,13275618811126662669,7400194495058391475,15604783040322664815,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w756,w5,w0,w3,w19,w309],[w12,w5,w0,w3,w375,w394,w309],[w757,w317,w0,w3,w19,w34,w309],[w758,w317,w0,w3,w19,w309],[w395,w317,w0,w3,w19,w34,w309],[w395,w317,w0,w3,w19,w309],[w759,w317,w0,w3,w19,w34,w309],[w396,w317,w0,w3,w19,w34,w309],[w317,w3,w19,w34,w288,w309],[w317,w313,w3,w19,w34,w309],[w317,w0,w3,w19,w34,w309,w403],[w373,w317,w0,w3,w19,w34,w309],[w317,w0,w3,w34,w291,w309],[w284,w317,w0,w3,w34,w309],[w317,w0,w3,w19,w34,w309,w399],[w345,w317,w0,w3,w19,w34,w309],[w317,w0,w3,w19,w34,w309,w398],[w320,w317,w0,w3,w19,w34,w309],[w2,w3,w27,w29,w34,w309],[w2,w3,w29,w34,w288,w309],[w0,w2,w3,w29,w34,w309,w403],[w0,w2,w3,w34,w407,w309],[w322,w0,w2,w3,w34,w309],[w0,w2,w3,w29,w34,w309,w398]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 212 [6595793642144357211,1989213699277436591,17419559556065463070,8727402759296064435,17995046671504579355,11004987554030913821,2006087490851692291,1980158910029040667,6338394018226208747,11664315467133214464,17310181071678742000,17921408271820474909,9286171725724871197,16937505946481848755,8799462685537112543,10055160877303106331,2157716187987573755,12806424365476080505,18045657745203265201,17379139835787217437,13411139745030806045,8014751427094618591,43612898532122426,13527435710856641871,801062114098613787,13244065173961841459,13641328414784417806,13744625164715011851,13308385078225125819,16264953127598862779,13540946510718549681,1016538020904558363,3303684745899963]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w2,w3,w19,w404,w309,w403],[w373,w0,w2,w3,w19,w404,w309],[w0,w2,w3,w404,w407,w309],[w409,w0,w2,w3,w404,w309],[w0,w2,w3,w19,w404,w309,w399],[w345,w0,w2,w3,w19,w404,w309],[w0,w2,w3,w19,w404,w309,w408],[w410,w0,w2,w3,w19,w404,w309],[w411,w2,w3,w27,w19,w34,w309],[w411,w0,w2,w3,w19,w34,w403],[w411,w2,w3,w19,w34,w288],[w411,w0,w2,w3,w34,w291],[w284,w411,w0,w2,w3,w34],[w323,w2,w3,w27,w19,w34,w309],[w323,w2,w3,w19,w34,w309],[w30,w2,w27,w19,w34,w309,w403],[w30,w2,w3,w424,w19,w34,w309],[w372,w30,w2,w3,w19,w34,w309],[w313,w2,w3,w546,w19,w34,w309],[w30,w2,w3,w390,w19,w34,w309],[w313,w30,w2,w3,w19,w34,w403],[w373,w313,w30,w2,w3,w19,w34],[w414,w0,w2,w3,w19,w34,w309],[w400,w30,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 142 [10082144158666709744,2157701129056665519,17920071117861493691,1984709947503139613,18378939300908338059,14343386179894713328,13813066786328743451,12817130250149043697,13598758753958305277,12804212288852373937,13743775370437463739,13107921199024946097,12817735684873499057,13310585724710203836,860665549547999665,17636622923273126367,17419707231783063764,13527446926982347805,10951560085238301151,12630941063450657467,149474456040123]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w415,w2,w3,w19,w34,w309],[w30,w0,w405,w3,w19,w34,w309],[w30,w0,w2,w3,w388,w34,w309],[w30,w0,w2,w3,w19,w375,w309],[w760,w2,w3,w27,w19,w34,w309],[w18,w2,w3,w424,w19,w34,w309],[w372,w18,w2,w3,w19,w34,w309],[w595,w2,w3,w27,w19,w34,w309],[w2,w3,w27,w324,w34,w309],[w2,w3,w27,w19,w327,w309],[w0,w2,w657,w27,w19,w34,w309],[w478,w0,w2,w27,w19,w34,w309],[w0,w2,w3,w424,w19,w34,w342],[w0,w2,w390,w27,w19,w34,w309],[w369,w0,w2,w27,w19,w34,w309],[w313,w2,w390,w27,w19,w34,w309],[w313,w369,w2,w27,w19,w34,w309],[w369,w2,w27,w19,w34,w309],[w475,w2,w3,w27,w19,w34,w309],[w313,w2,w3,w424,w27,w19,w34],[w461,w313,w2,w3,w27,w19,w34],[w611,w0,w2,w3,w19,w34,w309],[w0,w2,w477,w27,w19,w34,w403],[w400,w2,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 134 [13812535092639934704,2574002759111744512,3133478525567360825,7646542068662976175,665191319149273019,16092754726074710927,2157736452208263105,2157987019309047597,13242767290573905741,3110754462484463282,15122996418069875705,17879074931485777403,4254982159992937757,10643054011438987295,17944226638518538719,10605447097217936212,16275743217358338448,7934763870502117172,17517625519986412427,10240612378167836189]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w0,w2,w3,w424,w19,w34,w403],[w0,w761,w3,w27,w19,w34,w309],[w0,w2,w3,w614,w19,w34,w309],[w0,w2,w3,w27,w386,w34,w309],[w0,w2,w3,w27,w19,w476,w309],[w444,w2,w3,w27,w19,w34,w309],[w0,w405,w3,w27,w19,w34,w309],[w0,w2,w3,w27,w388,w34,w309],[w0,w2,w3,w27,w19,w375,w309],[w0,w2,w3,w424,w19,w34,w616],[w0,w423,w3,w27,w19,w34,w309],[w461,w372,w0,w2,w3,w19,w34],[w0,w442,w3,w27,w19,w34,w309],[w0,w2,w3,w27,w413,w34,w309],[w0,w2,w3,w27,w19,w370,w309],[w0,w2,w3,w413,w34,w309],[w0,w2,w3,w19,w370,w309],[w18,w2,w3,w426,w19,w34,w309],[w0,w2,w3,w426,w19,w34,w403],[w28,w760,w2,w3,w19,w34,w309],[w28,w18,w2,w19,w34,w309,w403],[w313,w356,w2,w3,w19,w34,w309],[w28,w400,w2,w3,w19,w34,w309],[w28,w475,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 55 [17933861029460632031,3647385698700336669,16076717471733629407,8943758244355493825,13531337492486455243,13524503959171746747,12546459984945543580,16126860283323812240,850264711886017]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w28,w0,w761,w3,w19,w34,w309],[w28,w0,w2,w3,w386,w34,w309],[w28,w0,w2,w3,w19,w476,w309],[w28,w444,w2,w3,w19,w34,w309],[w28,w0,w405,w3,w19,w34,w309],[w28,w0,w2,w3,w388,w34,w309],[w28,w0,w2,w3,w19,w375,w309],[w18,w313,w2,w3,w19,w34,w762],[w18,w400,w2,w3,w19,w34,w309],[w18,w313,w760,w2,w3,w19,w34],[w427,w18,w0,w3,w19,w34,w309],[w18,w0,w2,w3,w416,w34,w309],[w18,w0,w2,w3,w19,w417,w309],[w0,w760,w2,w3,w19,w34,w342],[w427,w0,w3,w19,w34,w309],[w0,w2,w3,w416,w34,w309],[w0,w2,w3,w19,w417,w309],[w18,w2,w3,w623,w19,w34,w309],[w18,w2,w3,w348,w19,w34,w309],[w18,w2,w3,w324,w34,w309],[w18,w2,w3,w19,w327,w309],[w478,w18,w0,w2,w19,w34,w309],[w18,w0,w2,w390,w19,w34,w309],[w18,w313,w2,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 126 [13342911780846236387,15491786642543973297,198113284566425075,7043895761550832073,2058639589768225222,13699382235471006651,16860947013624888444,16275775895409309634,10444374875123203004,12877411880770673710,3133515964870499826,13396870914406211563,16095616531112628914,17428662330758919921,17059386859116764664,13524520842823678779,13740728612480594123,17428911994961607571,1165851773696151039,2570191583]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w18,w2,w3,w390,w19,w34,w309],[w18,w2,w390,w19,w34,w309],[w18,w313,w369,w2,w19,w34,w309],[w18,w313,w2,w3,w19,w34,w403],[w373,w18,w313,w2,w3,w19,w34],[w18,w0,w405,w3,w19,w34,w309],[w18,w0,w2,w3,w388,w34,w309],[w18,w0,w2,w3,w19,w375,w309],[w428,w3,w19,w34,w288,w309],[w428,w0,w3,w19,w34,w51,w309],[w52,w428,w0,w3,w19,w34,w309],[w428,w0,w3,w34,w291,w309],[w284,w428,w0,w3,w34,w309],[w2,w3,w348,w19,w34,w288,w309],[w0,w2,w348,w19,w34,w51,w309],[w52,w0,w2,w348,w19,w34,w309],[w0,w2,w3,w19,w34,w429,w309],[w430,w0,w2,w3,w19,w34,w309],[w0,w2,w3,w348,w34,w291,w309],[w284,w0,w2,w3,w348,w34,w309],[w2,w3,w324,w34,w288,w309],[w2,w3,w324,w34,w342],[w313,w2,w3,w324,w34],[w0,w2,w3,w324,w34,w51,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 204 [17582861293230480239,3311837735928156205,10389232606631926128,18159322595289858783,17945010521134583853,2160196802468568916,3311044224452059036,12948461028958723873,4696675946630197443,13525351742060019039,3115155232875524579,4263778527929383758,3164670627080301515,3311199825759657787,8155438800411078737,3164782789652458992,3164635812607693535,1359818193219424991,13097240384209992889,13902246951163330226,16945774549741207216,16337136590904871680,7133333248875216943,7132504106093950511,3110744768724217612,16976858709583114985,12878371940713704345,917532610045488030,917533571047738347,977013632634186699,870003742667903711]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w52,w0,w2,w3,w324,w34,w309],[w0,w2,w3,w34,w329,w309],[w326,w0,w2,w3,w34,w309],[w2,w3,w19,w327,w342],[w0,w2,w3,w19,w327,w429,w309],[w432,w0,w2,w3,w19,w327,w309],[w0,w2,w3,w327,w329,w309],[w421,w0,w2,w3,w327,w309],[w428,w3,w19,w327,w309],[w662,w2,w3,w348,w19,w34,w309],[w2,w3,w348,w324,w34,w309],[w2,w3,w348,w19,w327,w309],[w662,w2,w3,w324,w34,w309],[w662,w2,w3,w19,w327,w309],[w2,w3,w324,w327,w309],[w763,w2,w3,w324,w309],[w2,w764,w3,w324,w34,w309],[w765,w2,w3,w324,w34,w309],[w2,w3,w324,w34,w51,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 461 [17428653420324138480,13244732542416544505,13241408323094006782,16999790051816552398,1359942963336887227,13893251613819059900,13740694457070702256,17202609145709657788,16999904483383258608,12748771073096822731,4304293221254479038,16135004090421478142,13540949947325087506,1004445586276739852,9363003614065516523,13528453441802645727,17199531612664831486,16987221272356109234,931096211295551152,1012442453240441787,16275986839394585835,18356408108717047472,13744069889286466544,13742937383714471099,13347326845935951515,12739482338912320414,13743080865150057662,4317707067739517131,11037076600323443003,8947414185265597440,12878583869974719356,11041581299474873234,13478317023364365056,12950447949954616507,3098637839949872019,13397025593227967612,11082174560679662258,13478148419188542395,12950447949954616507,13518095154228702867,2206395247221795275,13740706470092204523,917533567605456060,11437431735764970443,14694062421986482667,13397024772898667499,12736717461497073310,905444578991066043,1043722942441815083,12737622215467236364,14396196841977856206,14394263831247831264,16937002452962559936,13889314452067265292,13597126954632855751,14631890771406404786,2512950850741865502,153824146]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w52,w2,w3,w324,w34,w309],[w2,w3,w34,w329,w309],[w326,w2,w3,w324,w34,w309],[w326,w2,w3,w34,w309],[w533,w2,w3,w327,w309],[w2,w3,w19,w327,w429,w309],[w432,w2,w3,w19,w327,w309],[w2,w3,w327,w329,w309],[w421,w2,w3,w327,w309],[w373,w0,w405,w3,w19,w34,w342],[w0,w405,w3,w19,w34,w342],[w373,w0,w2,w3,w388,w34,w342],[w0,w2,w3,w388,w34,w342],[w373,w0,w2,w3,w19,w375,w342],[w0,w2,w3,w19,w375,w342],[w373,w0,w2,w481,w3,w19,w34],[w478,w0,w766,w3,w19,w34,w309],[w400,w2,w3,w390,w19,w34,w309],[w2,w3,w390,w19,w34,w288,w309],[w445,w2,w3,w390,w19,w34,w309],[w0,w2,w390,w19,w34,w51,w309],[w52,w0,w2,w390,w19,w34,w309],[w0,w2,w3,w19,w34,w334,w309],[w335,w0,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 356 [8938778758382037963,3110752256532614268,16990711600127274169,4768745426769616587,16942116198021909451,2196889978782047868,13527664826959797947,3110593292710689771,7074575319153183868,1020922988289911787,899730418637248780,16125996619526863996,14893623628461421346,13892403873442152647,16072346711817498823,892553512253638690,16968661570845330363,13509879603615464651,13741646704435522428,13744066590695799995,12739470348493310907,10434484854182362811,12820036331031030028,11437431245428800702,16135213547658096331,14677456296394799394,10643054381894515632,13478407182772550603,4268177390831602875,16990834745429585081,16942185467258588107,7979230425349054139,4520465842540624843,17351858963444644620,18208265412199517410,14685036682193603810,13541140780509031355,14685037631382481694,17490780199233252283,12876551894963298861,4306054718387557299,13420622410774686507,18018636214563741938,13803359082335124384,5703441889749613491,3313843242984812021,3310355882612308962,17483024263121156976,2534958155033154349]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w2,w3,w390,w34,w291,w309],[w284,w0,w2,w3,w390,w34,w309],[w0,w2,w3,w390,w19,w34,w399],[w345,w0,w2,w3,w390,w19,w34],[w328,w313,w0,w3,w19,w34,w309],[w313,w0,w2,w3,w19,w315,w309],[w328,w0,w3,w19,w34,w309],[w0,w2,w3,w701,w34,w309],[w0,w2,w3,w19,w315,w309],[w313,w0,w683,w2,w3,w19,w34],[w313,w0,w405,w3,w19,w34],[w313,w0,w2,w3,w388,w34],[w313,w0,w2,w3,w19,w375],[w369,w2,w3,w390,w19,w34,w309],[w328,w313,w369,w3,w19,w34,w309],[w328,w313,w3,w19,w34,w309],[w373,w0,w2,w3,w439,w19,w34],[w2,w3,w439,w19,w34,w288,w309],[w445,w2,w3,w439,w19,w34,w309],[w0,w2,w3,w439,w19,w34,w403],[w0,w2,w3,w19,w34,w767,w309],[w438,w0,w2,w3,w19,w34,w309],[w0,w2,w3,w439,w34,w291,w309],[w284,w0,w2,w3,w439,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 139 [16071960783268610783,12696456393317858562,13815686871757565424,10381605548926251559,3687869424534457337,12937602696251302367,14058860568079209265,2158123285726347703,5993712435349893934,3313442280467208987,1360012449287840371,13527004157662968754,1359972710388773564,13599667582607801267,11221767156812846003,13524566740131024942,14671527725548485819,17345951373346418169,834060908612256557,668383]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w440,w0,w2,w3,w19,w34],[w2,w3,w377,w34,w309],[w372,w400,w2,w3,w19,w34,w309],[w373,w0,w475,w2,w3,w19,w34],[w373,w0,w2,w3,w386,w34],[w373,w440,w0,w2,w3,w19,w34],[w496,w373,w0,w405,w3,w19,w34],[w496,w373,w0,w2,w3,w388,w34],[w496,w373,w0,w2,w3,w19,w375],[w0,w444,w405,w3,w19,w34,w309],[w0,w444,w2,w3,w388,w34,w309],[w0,w444,w2,w482,w3,w34,w309],[w0,w444,w2,w3,w19,w375,w309],[w0,w444,w2,w483,w3,w19,w309],[w444,w2,w3,w19,w34,w288,w309],[w445,w444,w2,w3,w19,w34,w309],[w448,w0,w444,w3,w19,w34,w309],[w0,w2,w3,w19,w34,w446,w309],[w443,w0,w2,w3,w19,w34,w309],[w0,w444,w2,w3,w34,w291,w309],[w284,w0,w444,w2,w3,w34,w309],[w0,w444,w2,w3,w19,w34,w399],[w345,w0,w444,w2,w3,w19,w34],[w385,w0,w405,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 116 [3310915602758184434,2457587893882002387,899730416615697179,16942027138191994859,2729954013822614652,4818618449758401247,13524920676835521456,16072821167214410674,12917132057635582274,2607006644628749233,13372229337340895163,13352323159683732070,4912863971847156147,13358852971237138187,13164223208647568886,13061247111881043440,1079662193553567935,59686]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w385,w0,w2,w3,w388,w34,w309],[w385,w0,w2,w3,w19,w375,w309],[w373,w447,w0,w3,w19,w34,w309],[w0,w405,w3,w388,w34,w309],[w0,w405,w482,w3,w34,w309],[w0,w405,w3,w19,w375,w309],[w0,w405,w483,w3,w19,w309],[w448,w0,w405,w3,w19,w34,w309],[w0,w405,w3,w19,w34,w288,w309],[w405,w3,w19,w34,w288,w309],[w445,w0,w405,w3,w19,w34,w309],[w445,w405,w3,w19,w34,w309],[w0,w768,w405,w3,w19,w309],[w433,w0,w405,w3,w19,w309],[w0,w405,w3,w19,w34,w51,w309],[w52,w0,w405,w3,w19,w34,w309],[w0,w405,w3,w34,w291,w309],[w284,w0,w405,w3,w34,w309],[w0,w2,w3,w388,w375,w309],[w0,w2,w483,w3,w388,w309],[w486,w0,w2,w3,w388,w34,w309],[w487,w0,w2,w3,w388,w34,w309],[w0,w2,w3,w388,w34,w288,w309],[w2,w3,w388,w34,w288,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 216 [4293106894722581215,13349477490329777721,16835068907953556382,13597126714450557873,3151280650415420092,1052082663557544238,12735260226785721147,4292972488703587248,3310343185374624059,3313721042700012452,13704205433270320068,2178532954219461555,12951018679173253899,4302114103254626492,810150726544902926,10643054008462981899,17986448596340915003,16844076106938819629,12735440686182097840,13525351724813104048,4311121302375281587,16071951975238569515,16338130028734954562,8006885385428579248,11294106052917423769,17954546369530075663,14696422047493383213,18208144414609214222,11294111159970108717,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w445,w0,w2,w3,w388,w34,w309],[w445,w2,w3,w388,w34,w309],[w0,w2,w3,w388,w34,w51,w309],[w52,w0,w2,w3,w388,w34,w309],[w0,w2,w3,w34,w394,w309],[w339,w0,w2,w3,w388,w34,w309],[w339,w0,w2,w3,w34,w309],[w0,w2,w482,w3,w375,w309],[w0,w2,w3,w19,w375,w446,w309],[w527,w0,w2,w3,w19,w375,w309],[w0,w2,w3,w375,w394,w309],[w449,w0,w2,w3,w375,w309],[w313,w5,w1,w27,w19,w34,w309],[w5,w0,w3,w19,w452,w309],[w769,w5,w0,w27,w19,w34,w309],[w5,w0,w27,w19,w455,w309],[w5,w0,w3,w19,w455,w309,w342],[w457,w5,w0,w3,w19,w34,w342],[w770,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w771,w19,w34,w309],[w313,w5,w0,w3,w19,w455,w309],[w5,w0,w3,w424,w19,w34,w341],[w5,w0,w3,w772,w19,w34,w309],[w313,w5,w773,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 129 [15905042506710592413,14673002240074972345,14074557136263834809,13527582908801136581,13244168078270364796,13858384491589057467,11348081866352408519,14633653127774134219,17360457082856258507,11221766502597997869,17359612722370483743,13213442247306994989,13532115920614388971,16126221544842125070,3299969806060207504,17058434432783015883,11004753208325173489,4157837535977249563,11199169077596722075,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w454,w313,w5,w0,w3,w19,w34],[w313,w5,w774,w3,w27,w19,w34],[w5,w0,w3,w27,w19,w451,w309],[w313,w5,w0,w3,w775,w19,w34],[w313,w5,w0,w3,w19,w451],[w8,w5,w3,w27,w19,w327,w309],[w8,w5,w0,w3,w19,w370,w309],[w8,w5,w0,w3,w327,w329,w309],[w421,w8,w5,w0,w3,w327,w309],[w8,w5,w0,w3,w388,w34,w342],[w8,w5,w0,w3,w19,w375,w342],[w8,w313,w5,w3,w489,w19,w34],[w8,w313,w349,w5,w3,w19,w34],[w8,w313,w5,w0,w3,w388,w34],[w8,w313,w5,w0,w3,w19,w375],[w343,w5,w0,w3,w388,w34,w309],[w343,w5,w0,w3,w19,w375,w309],[w8,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w776,w309],[w8,w5,w0,w3,w375,w394,w309],[w0,w3,w1,w19,w451,w309],[w8,w313,w1,w27,w19,w34,w309],[w343,w0,w3,w19,w34,w309],[w8,w0,w3,w506,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 68 [13065799294197297699,16409342194627227875,14180908120302074768,12804499797763666612,2025277447196056467,11172035512205249435,10023635304111106923,10813817075982]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w8,w0,w3,w19,w452,w309],[w0,w3,w19,w455,w309,w341],[w457,w0,w3,w19,w34,w309,w341],[w454,w0,w21,w19,w34,w309],[w8,w313,w21,w27,w19,w34,w309],[w8,w769,w0,w27,w19,w34,w309],[w8,w0,w27,w19,w455,w309],[w8,w0,w3,w19,w455,w309,w342],[w8,w457,w0,w3,w19,w34,w342],[w8,w770,w0,w3,w19,w34,w309],[w8,w0,w3,w771,w19,w34,w309],[w8,w313,w0,w3,w19,w455,w309],[w8,w313,w0,w3,w19,w34,w777],[w8,w457,w313,w0,w3,w19,w34],[w457,w343,w0,w3,w19,w34,w309],[w8,w457,w0,w3,w456,w34,w309],[w8,w0,w3,w456,w34,w309],[w454,w0,w774,w3,w19,w34,w309],[w8,w313,w3,w27,w19,w34,w341],[w8,w0,w3,w424,w19,w34,w341],[w8,w0,w3,w772,w19,w34,w309],[w454,w8,w0,w3,w19,w34,w342],[w8,w313,w773,w0,w3,w19,w34],[w454,w8,w313,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 101 [11181757474526574875,13426039296732817843,13055355536503060664,12942108439446403507,10055160396679294449,12942108439431977883,11212585502388194873,12734413639862164235,16514133941007981353,17667058082176491403,16108167701271722379,16113050833677843538,13380443648738877538,41611276345]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w778,w8,w313,w0,w3,w19,w34],[w8,w0,w3,w388,w34,w309,w341],[w8,w0,w3,w19,w375,w309,w341],[w454,w343,w0,w3,w19,w34,w309],[w8,w313,w774,w3,w27,w19,w34],[w8,w0,w3,w27,w19,w451,w309],[w8,w0,w774,w3,w424,w19,w34],[w8,w313,w0,w3,w775,w19,w34],[w8,w313,w0,w3,w19,w779,w34],[w8,w313,w0,w3,w19,w451],[w8,w0,w3,w19,w125,w451,w309],[w8,w0,w774,w3,w388,w34,w309],[w8,w0,w774,w3,w19,w375,w309],[w8,w780,w3,w27,w19,w34,w309],[w8,w595,w3,w27,w19,w34,w309],[w8,w3,w27,w19,w327,w309],[w478,w8,w0,w27,w19,w34,w309],[w8,w0,w3,w424,w19,w34,w342],[w8,w0,w390,w27,w19,w34,w309],[w8,w313,w0,w3,w424,w19,w34],[w461,w8,w313,w0,w3,w19,w34],[w8,w313,w390,w27,w19,w34,w309],[w8,w313,w369,w27,w19,w34,w309],[w8,w313,w475,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 52 [11206413764166004963,10502897575356074811,16127635644530695323,12693871297662993337,3311187719705835961,7752584717242916630,573976057]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w8,w313,w3,w424,w27,w19,w34],[w461,w8,w313,w3,w27,w19,w34],[w461,w8,w313,w3,w19,w34],[w8,w313,w3,w27,w19,w34,w399],[w345,w8,w313,w3,w27,w19,w34],[w8,w400,w3,w27,w19,w34,w309],[w8,w0,w3,w424,w19,w34,w403],[w343,w0,w3,w27,w19,w34,w309],[w8,w444,w3,w27,w19,w34,w309],[w8,w0,w3,w27,w388,w34,w309],[w8,w0,w3,w27,w19,w375,w309],[w373,w8,w0,w3,w424,w19,w34],[w461,w373,w8,w0,w3,w19,w34],[w8,w0,w3,w424,w19,w34,w616],[w372,w8,w0,w3,w424,w19,w34],[w8,w0,w3,w19,w34,w462,w309],[w463,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w424,w34,w291,w309],[w284,w8,w0,w3,w424,w34,w309],[w459,w0,w3,w27,w19,w34,w309],[w461,w372,w8,w0,w3,w19,w34],[w8,w0,w3,w27,w413,w34,w309],[w8,w0,w3,w27,w19,w370,w309],[w372,w384,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 45 [3310394841774829042,3100274104133689942,17778068240944984683,7752434349103879725,3314156358759637727,16124626073565490070,7124631036137356130,13646715413066034676,15667988671999]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w372,w448,w0,w3,w19,w34,w309],[w372,w8,w444,w3,w19,w34,w309],[w372,w8,w0,w390,w19,w34,w309],[w372,w8,w0,w3,w413,w34,w309],[w8,w0,w3,w413,w34,w309],[w372,w8,w0,w3,w466,w34,w309],[w372,w8,w0,w3,w19,w370,w309],[w8,w0,w3,w19,w34,w370,w309],[w8,w0,w3,w19,w370,w309],[w781,w8,w0,w3,w19,w34,w309],[w372,w8,w0,w3,w464,w19,w309],[w372,w8,w0,w3,w34,w291,w309],[w284,w372,w8,w0,w3,w34,w309],[w372,w8,w0,w3,w19,w34,w399],[w345,w372,w8,w0,w3,w19,w34],[w395,w8,w0,w3,w19,w309],[w8,w759,w0,w3,w19,w34,w309],[w8,w317,w313,w3,w19,w34,w309],[w373,w8,w0,w3,w19,w34,w470],[w8,w0,w3,w426,w19,w34,w403],[w373,w8,w0,w3,w426,w19,w34],[w8,w0,w3,w19,w34,w471,w309],[w472,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w426,w34,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 107 [15041849991639104875,3310553503317751477,7712183429422571303,8277436715093947103,14525642476450873265,8277436125835374069,16138136885332537591,3311397929053188722,6671851918075038583,7761723036488669691,17617813445464274374,9740706275407124269,18157325323040939019,17365809453910384395,13380724155785149435,1007031402802819505,12870141614334173383,7712905237439655417,2895235679859112639,61769962848991]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w284,w8,w0,w3,w426,w34,w309],[w8,w0,w3,w426,w19,w34,w399],[w345,w8,w0,w3,w426,w19,w34],[w8,w0,w3,w426,w19,w34,w398],[w320,w8,w0,w3,w426,w19,w34],[w8,w313,w356,w3,w19,w34,w309],[w28,w8,w313,w3,w19,w34,w399],[w345,w28,w8,w313,w3,w19,w34],[w28,w8,w400,w3,w19,w34,w309],[w28,w8,w444,w3,w19,w34,w309],[w28,w8,w0,w3,w388,w34,w309],[w28,w8,w0,w3,w19,w375,w309],[w8,w313,w0,w3,w19,w34,w762],[w0,w760,w473,w3,w19,w34,w309],[w8,w0,w760,w3,w19,w34,w342],[w8,w313,w0,w760,w3,w19,w34],[w8,w0,w760,w3,w416,w34,w309],[w8,w0,w3,w416,w34,w309],[w8,w0,w760,w3,w19,w417,w309],[w8,w0,w3,w19,w417,w309],[w478,w8,w18,w0,w19,w34,w309],[w8,w18,w0,w390,w19,w34,w309],[w782,w8,w0,w3,w19,w34,w309],[w8,w0,w348,w19,w85,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 72 [9430335506916499211,5201077798468320005,11664048719070371312,3311731080155504113,8277451317089845207,16081079033254316542,9430423467841403010,18195351426668343962,6628598125068777517,17711393856407075211,3303440842882211675,16116181782637386507,6120562515067665538,30869775872]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w86,w8,w0,w348,w19,w34,w309],[w8,w0,w348,w19,w34,w51,w309],[w52,w8,w0,w348,w19,w34,w309],[w8,w0,w477,w348,w19,w34,w309],[w373,w8,w0,w348,w19,w34,w309],[w8,w0,w3,w19,w34,w429,w309],[w430,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w348,w34,w291,w309],[w284,w8,w0,w3,w348,w34,w309],[w8,w0,w3,w324,w34,w51,w309],[w52,w8,w0,w3,w324,w34,w309],[w8,w0,w477,w3,w324,w34,w309],[w8,w0,w3,w324,w34,w309,w403],[w496,w8,w0,w3,w324,w34,w309],[w373,w8,w0,w3,w324,w34,w309],[w8,w0,w3,w34,w329,w309],[w326,w8,w0,w3,w34,w309],[w8,w0,w3,w324,w34,w309,w398],[w320,w8,w0,w3,w324,w34,w309],[w8,w3,w19,w327,w309,w342],[w8,w0,w3,w19,w85,w327,w309],[w86,w8,w0,w3,w19,w327,w309],[w8,w0,w3,w19,w327,w429,w309],[w432,w8,w0,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 95 [1870886891650019504,3313452134446502623,14639282575633222425,3110660429491442399,16072322349187161243,8731905499177334418,8947504059115944112,13741488378470956267,16937489454613786830,16959689557837286412,3146096386669469486,11185720114315629279,14496510728758860603,13524324605455186700,3313729794338584760,153704009359353]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w8,w0,w477,w3,w19,w327,w309],[w8,w0,w3,w19,w327,w309,w403],[w496,w8,w0,w3,w19,w327,w309],[w373,w8,w0,w3,w19,w327,w309],[w8,w0,w3,w327,w329,w309],[w421,w8,w0,w3,w327,w309],[w8,w0,w3,w19,w327,w309,w399],[w345,w8,w0,w3,w19,w327,w309],[w318,w8,w0,w3,w19,w327,w309],[w8,w349,w3,w19,w34,w309],[w8,w538,w477,w3,w19,w34,w342],[w478,w8,w538,w3,w19,w34,w309],[w8,w538,w3,w439,w19,w34,w309],[w8,w783,w0,w3,w19,w34,w309],[w8,w0,w683,w3,w19,w34,w309],[w8,w538,w475,w3,w19,w34,w309],[w8,w538,w0,w3,w386,w34,w309],[w8,w538,w0,w3,w19,w476,w309],[w8,w538,w444,w3,w19,w34,w309],[w8,w538,w0,w3,w388,w34,w309],[w8,w538,w0,w3,w19,w375,w309],[w373,w8,w313,w3,w19,w34,w342],[w478,w8,w313,w3,w19,w34,w309],[w784,w8,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 136 [266757253374336827,17351453478100135067,16135442243672291885,12804209578478601378,16135014476737854387,16976650782633803666,14631083493093477900,18352840142685522923,2165667065162043153,16406862970998483771,2021590532447874544,7274353721879208671,17923362103666057951,18425846919491357229,17489046215009712685,2002961321755875885,2428463703472549362,12876552896232631794,9437809389642329592,3281204319606487867,11736316917259099931,14568577046569168377,433263]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w343,w0,w3,w19,w34,w309,w342],[w8,w0,w3,w388,w34,w309,w342],[w8,w0,w3,w19,w375,w309,w342],[w8,w0,w481,w3,w19,w34,w309],[w373,w343,w0,w3,w19,w34,w342],[w343,w0,w3,w19,w34,w342],[w373,w448,w0,w3,w19,w34,w342],[w373,w8,w0,w3,w388,w34,w342],[w8,w0,w3,w388,w34,w342],[w373,w8,w0,w3,w19,w375,w342],[w8,w0,w3,w19,w375,w342],[w373,w8,w0,w481,w3,w19,w34],[w8,w0,w481,w3,w19,w34,w342],[w785,w0,w3,w19,w34,w309,w342],[w478,w785,w0,w3,w19,w34,w309],[w478,w448,w0,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w488,w309],[w786,w8,w0,w3,w19,w34,w309],[w478,w8,w3,w19,w34,w288,w309],[w445,w478,w8,w3,w19,w34,w309],[w478,w8,w0,w3,w34,w291,w309],[w284,w478,w8,w0,w3,w34,w309],[w478,w8,w0,w3,w19,w34,w399],[w345,w478,w8,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 64 [13520614953328419551,16874422254808215027,17416227948104491743,17526218506161040173,16094508222334843693,17920631587405936306,3142155706902239789,12889226464711597867,16116744760476773884,3314546933643476658,1005344713598778251,11736129038260035526,17769827738509035260,17344348285394736909,1004498167427495693,2162162440]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w8,w3,w489,w19,w34,w288,w309],[w8,w313,w3,w489,w19,w34,w309],[w8,w0,w489,w19,w34,w51,w309],[w52,w8,w0,w489,w19,w34,w309],[w8,w0,w3,w19,w34,w787,w309],[w490,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w489,w34,w291,w309],[w284,w8,w0,w3,w489,w34,w309],[w8,w313,w349,w3,w19,w34,w309],[w539,w8,w313,w477,w3,w19,w34],[w539,w8,w0,w3,w388,w34,w309],[w539,w8,w0,w3,w19,w375,w309],[w8,w313,w3,w439,w19,w34,w309],[w8,w788,w0,w390,w19,w34,w309],[w373,w8,w313,w0,w390,w19,w34],[w8,w0,w390,w19,w85,w34,w309],[w86,w8,w0,w390,w19,w34,w309],[w8,w0,w390,w19,w34,w51,w309],[w52,w8,w0,w390,w19,w34,w309],[w8,w0,w477,w390,w19,w34,w309],[w373,w8,w0,w390,w19,w34,w309],[w8,w0,w3,w19,w34,w334,w309],[w335,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w390,w34,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 33 [4336400601432584370,10647317710984364767,17988495983397741279,13097276184628653048,9021819146297357311,14042078700018627295,203147114720760]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w284,w8,w0,w3,w390,w34,w309],[w8,w0,w3,w390,w19,w34,w399],[w345,w8,w0,w3,w390,w19,w34],[w8,w313,w444,w3,w19,w34,w309],[w8,w313,w0,w3,w413,w34,w309],[w8,w313,w0,w3,w19,w370,w309],[w372,w8,w369,w0,w19,w34,w309],[w313,w0,w458,w3,w19,w34,w309],[w8,w313,w0,w3,w701,w34,w309],[w8,w313,w0,w3,w19,w315,w309],[w373,w8,w313,w369,w0,w19,w34],[w8,w313,w0,w477,w19,w34,w403],[w373,w8,w313,w0,w19,w34,w403],[w8,w313,w0,w683,w3,w19,w34],[w8,w0,w683,w3,w19,w34,w403],[w789,w313,w0,w3,w19,w34,w309],[w8,w313,w0,w3,w386,w34,w309],[w8,w313,w0,w3,w19,w476,w309],[w343,w313,w0,w3,w19,w34,w309],[w8,w313,w0,w3,w388,w34,w309],[w8,w313,w0,w3,w19,w375,w309],[w373,w343,w313,w0,w3,w19,w34],[w343,w313,w0,w3,w19,w34],[w373,w448,w313,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 54 [3312030959832970047,17558459570838280455,3904043198508387373,3310757891550200543,17429770782355152860,3311195359739091501,3732408749975870332,17497292818705601247,11212324751825386797,15194983711936536371,15195105507104599543,12398074]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w373,w8,w313,w444,w3,w19,w34],[w373,w8,w313,w385,w3,w19,w34],[w373,w8,w313,w0,w3,w388,w34],[w8,w313,w0,w3,w388,w34],[w373,w8,w313,w0,w3,w19,w375],[w8,w313,w0,w3,w19,w375],[w440,w8,w0,w19,w34,w309],[w8,w0,w3,w377,w34,w309,w403],[w8,w0,w3,w19,w540,w309,w403],[w8,w0,w3,w19,w34,w494,w309],[w495,w8,w0,w3,w19,w34,w309],[w8,w400,w0,w19,w34,w51,w309],[w52,w8,w400,w0,w19,w34,w309],[w8,w400,w0,w3,w34,w291,w309],[w284,w8,w400,w0,w3,w34,w309],[w8,w400,w0,w3,w19,w34,w399],[w345,w8,w400,w0,w3,w19,w34],[w343,w0,w3,w19,w34,w309,w403],[w8,w0,w3,w388,w34,w309,w403],[w8,w0,w3,w19,w375,w309,w403],[w373,w343,w0,w19,w34,w309,w403],[w373,w8,w0,w388,w34,w309,w403],[w373,w8,w0,w19,w375,w309,w403],[w8,w0,w19,w375,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 82 [15937672638948758239,13822355452965289407,3312602940780129790,16111924732606209997,3327581656413633186,15194894167105065695,4480515118215278077,17708962945240850329,13106283283839171629,3110609800932503026,10245112698448591675,828149901895351099,12907936626048437035,3314191082310329841,13703884990454926270,16126314878342379039,116423523554]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w373,w440,w8,w0,w19,w34,w309],[w496,w373,w343,w0,w19,w34,w309],[w496,w373,w8,w0,w388,w34,w309],[w496,w373,w8,w0,w19,w375,w309],[w496,w8,w0,w19,w375,w309],[w8,w343,w0,w3,w388,w34,w309],[w8,w343,w0,w3,w19,w375,w309],[w343,w0,w444,w3,w19,w34,w309],[w372,w343,w0,w3,w19,w34,w309],[w373,w343,w0,w3,w388,w34,w309],[w343,w0,w3,w19,w388,w34,w309],[w343,w0,w3,w388,w34,w309],[w790,w343,w0,w3,w19,w34,w309],[w373,w343,w0,w482,w3,w34,w309],[w343,w0,w482,w3,w34,w309],[w373,w343,w0,w3,w19,w375,w309],[w343,w0,w3,w19,w34,w375,w309],[w343,w0,w3,w19,w375,w309],[w791,w343,w0,w3,w19,w34,w309],[w373,w343,w0,w483,w3,w19,w309],[w343,w0,w483,w3,w19,w309],[w373,w343,w0,w3,w34,w291,w309],[w284,w373,w343,w0,w3,w34,w309],[w373,w343,w0,w3,w19,w34,w399]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 122 [3310918557687997151,16073116163564837886,16073116167859810802,17415968277874471666,4259063216697323309,15194976598883562207,10042796224129481136,6884726395066839775,3312664567656347838,18276415432987741087,17500723367200628013,16081776610411228666,16136166509969705755,16134759191464689650,16076494469368509138,12807941432013617890,12623011429030575601,4408460685268040587,16077619710981758747,4464478862998106883,1961872577624214368,14984284716259319563,12805091495928266703,18082760761175568561,17345818490608259133,13043514734343299133,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w345,w373,w343,w0,w3,w19,w34],[w792,w343,w0,w3,w19,w34,w309],[w503,w343,w0,w3,w19,w34,w309],[w343,w0,w3,w19,w125,w34,w309],[w343,w0,w3,w19,w34,w288,w309],[w373,w343,w0,w3,w19,w34,w309],[w343,w0,w3,w19,w34,w291,w309],[w343,w0,w3,w34,w291,w309],[w284,w343,w0,w3,w34,w309],[w343,w0,w3,w19,w34,w309,w399],[w343,w0,w3,w19,w34,w399],[w345,w343,w0,w3,w19,w34,w309],[w345,w343,w0,w3,w19,w34],[w343,w0,w3,w19,w34,w309,w398],[w320,w343,w0,w3,w19,w34,w309],[w373,w8,w0,w3,w506,w34,w309],[w373,w8,w0,w3,w19,w452,w309],[w793,w8,w0,w3,w388,w34,w309],[w793,w8,w0,w3,w19,w375,w309],[w794,w448,w0,w3,w19,w34,w309],[w448,w385,w0,w3,w19,w34,w309],[w373,w448,w0,w3,w388,w34,w309],[w448,w0,w3,w388,w34,w309],[w373,w448,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 124 [12925399069034209075,3313527686373064177,16080997471032106843,12905972897471753475,17560344170426547704,13764090675041369389,13816965285190625457,3310635025429446129,89494618899668811,18157142872605922271,1431963459531834335,17587646234959065907,7007030034684662077,18125600083053826783,4465527954382490619,18426680983048937456,15570033646417834301,15570033854964085170,17344161595314158073,2357937729684918061,13390502741550153529,11339128374752894872,12289142604703]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w448,w0,w3,w19,w375,w309],[w373,w8,w0,w3,w508,w34,w309],[w373,w8,w0,w3,w19,w507,w309],[w794,w8,w444,w3,w19,w34,w309],[w794,w8,w0,w3,w388,w34,w309],[w794,w8,w0,w3,w19,w375,w309],[w8,w0,w444,w3,w388,w34,w309],[w8,w0,w444,w482,w3,w34,w309],[w8,w0,w444,w3,w19,w375,w309],[w8,w0,w444,w483,w3,w19,w309],[w8,w444,w3,w19,w125,w34,w309],[w126,w8,w444,w3,w19,w34,w309],[w8,w444,w3,w19,w34,w288,w309],[w445,w8,w444,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w446,w309],[w443,w8,w0,w3,w19,w34,w309],[w8,w0,w444,w3,w34,w291,w309],[w284,w8,w0,w444,w3,w34,w309],[w8,w0,w444,w3,w19,w34,w399],[w345,w8,w0,w444,w3,w19,w34],[w373,w8,w0,w3,w413,w34,w309],[w373,w8,w0,w3,w19,w370,w309],[w372,w8,w385,w3,w19,w34,w309],[w372,w8,w0,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 97 [13460083768881445147,1431965028083383793,17996029054078913292,14921515241964540221,18164106922837455280,16073978156521873725,1871600648579571475,12726928721435235295,13028837030194182322,12736126488025100723,14966626903186603967,13185504235019550911,18089642754249306303,6656089350732981215,16139646943674594015,3312101617754306339,2584945505892229110,2584955183145565690,10016279503738912240,42314489612]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w372,w8,w0,w482,w3,w34,w309],[w372,w8,w0,w3,w19,w375,w309],[w372,w8,w0,w483,w3,w19,w309],[w8,w385,w0,w3,w388,w34,w309],[w8,w385,w0,w3,w19,w375,w309],[w373,w8,w0,w3,w388,w375,w309],[w8,w0,w3,w388,w34,w375,w309],[w8,w0,w3,w388,w375,w309],[w791,w8,w0,w3,w388,w34,w309],[w373,w8,w0,w483,w3,w388,w309],[w8,w0,w483,w3,w388,w309],[w373,w8,w0,w3,w34,w394,w309],[w339,w373,w8,w0,w3,w34,w309],[w8,w486,w0,w3,w388,w34,w309],[w8,w487,w0,w3,w388,w34,w309],[w8,w0,w3,w388,w34,w288,w309],[w445,w8,w0,w3,w388,w34,w309],[w8,w0,w3,w34,w394,w309],[w339,w8,w0,w3,w388,w34,w309],[w339,w8,w0,w3,w34,w309],[w8,w0,w3,w388,w34,w309,w398],[w320,w8,w0,w3,w388,w34,w309],[w8,w0,w3,w19,w388,w375,w309],[w790,w8,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 115 [1131034562321665275,15502480066779134687,2584822360561405618,11444455393946366200,17866588950222716815,16102050726760603465,16122374266182552611,17923521533451825906,17973757876136144880,11317033464099740144,1125185180444843933,2584958155570002111,12889269414351325660,4466641604710182394,14633107716128623602,16946473410386648989,16094912467493315295,6655347401546125875,14752866340458214367,18425034894993126853,4465845494200741421,3737797741262397267,264954106212790]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w373,w8,w0,w482,w3,w375,w309],[w8,w0,w482,w3,w375,w309],[w373,w8,w0,w3,w375,w394,w309],[w449,w373,w8,w0,w3,w375,w309],[w373,w8,w0,w3,w19,w375,w399],[w345,w373,w8,w0,w3,w19,w375],[w8,w0,w3,w19,w375,w776,w309],[w8,w0,w795,w3,w19,w375,w309],[w8,w0,w3,w19,w125,w375,w309],[w126,w8,w0,w3,w19,w375,w309],[w8,w796,w0,w3,w19,w375,w309],[w8,w0,w3,w19,w375,w446,w309],[w527,w8,w0,w3,w19,w375,w309],[w8,w528,w0,w3,w19,w375,w309],[w8,w0,w3,w19,w375,w309,w530],[w8,w0,w3,w19,w375,w394,w309],[w8,w0,w3,w375,w394,w309],[w449,w8,w0,w3,w375,w309],[w797,w8,w0,w3,w19,w375,w309],[w8,w0,w3,w19,w375,w309,w399],[w345,w8,w0,w3,w19,w375,w309],[w5,w0,w22,w19,w404,w309],[w5,w30,w22,w19,w34,w309,w342],[w28,w5,w22,w19,w125,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 113 [17363100146553778911,15519191207975772057,4463915912728277218,16095598960049315761,17363099692585318195,278972423600407519,12887107367055716598,4463552338150886907,3737920886715703203,17419417443552328637,4463141856236925757,16079044678129797908,17601157115445171011,4890834132937692221,4552572849682136565,17357675410675936557,16090320006858747253,2238850930814349635,10023655380350448342,12914548997581026847,18356455106909507897,33853]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w28,w313,w5,w22,w19,w34,w309],[w5,w0,w22,w3,w324,w34,w309],[w5,w0,w22,w3,w19,w327,w309],[w5,w538,w22,w3,w19,w34,w342],[w313,w5,w538,w22,w3,w19,w34],[w5,w538,w22,w3,w324,w34,w309],[w5,w22,w3,w324,w34,w309],[w533,w5,w538,w22,w3,w34,w309],[w5,w538,w22,w3,w19,w327,w309],[w5,w22,w3,w19,w327,w309],[w5,w0,w798,w3,w19,w34,w342],[w478,w5,w0,w22,w19,w34,w309],[w5,w0,w22,w390,w19,w34,w309],[w313,w5,w22,w390,w19,w34,w309],[w313,w5,w369,w22,w19,w34,w309],[w313,w5,w798,w22,w3,w19,w34],[w799,w313,w5,w22,w3,w19,w34],[w313,w5,w22,w3,w19,w34,w399],[w345,w313,w5,w22,w3,w19,w34],[w5,w0,w22,w3,w535,w34,w309],[w5,w0,w798,w3,w19,w34,w800],[w799,w801,w5,w0,w3,w19,w34],[w5,w0,w22,w3,w19,w802,w309],[w5,w0,w3,w19,w802,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 100 [11170549756922971103,15122854058147791839,16069893795576745676,18033502535628486979,17744134419353748541,16070462214069331005,6043651429035789891,6657434905999571376,1063504679612051532,2157247577496739756,4467222645390098637,17829921371944119365,2047854663136404797,16110366793125423997,17710788346476702035,18182122090146665789,6686100095580816701,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w5,w718,w22,w3,w19,w34,w309],[w400,w5,w22,w3,w19,w34,w309],[w5,w444,w22,w3,w19,w34,w309],[w5,w385,w22,w3,w19,w34,w309],[w5,w0,w22,w3,w388,w34,w309],[w5,w0,w22,w3,w19,w375,w309],[w5,w803,w0,w3,w19,w34,w403],[w313,w11,w5,w3,w19,w34,w399],[w345,w313,w11,w5,w3,w19,w34],[w400,w11,w5,w3,w19,w34,w309],[w11,w5,w444,w3,w19,w34,w309],[w11,w5,w0,w3,w388,w34,w309],[w11,w5,w0,w3,w19,w375,w309],[w28,w5,w0,w27,w65,w34,w309],[w5,w0,w27,w65,w34,w309,w403],[w28,w5,w0,w65,w34,w309,w403],[w5,w0,w3,w348,w65,w34,w309],[w5,w0,w348,w65,w34,w309],[w5,w0,w3,w65,w327,w309],[w5,w538,w0,w3,w65,w34,w342],[w347,w5,w538,w0,w3,w309],[w373,w5,w0,w3,w65,w34,w342],[w478,w5,w0,w3,w65,w34,w309],[w347,w5,w0,w3,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 164 [3137710168520154118,12876404122855291675,3653742445984986504,4014874075419343659,18138018181151701835,16518631376721787793,17698880982334831483,8897965780675327293,17633761555066676191,16100648304031503933,18136949934421569635,5424090935353887602,17361578560916769659,17361578533058633595,12397982557977128891,12085338492024059834,3111559865457686458,2049065128994160114,16203859840680714463,14276373495309583549,18072680369826324986,4467305898180292637,16077476897963670326,12442564022139399648]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w5,w0,w3,w489,w65,w34,w309],[w539,w313,w5,w0,w3,w65,w34],[w539,w347,w5,w0,w3,w309],[w5,w0,w3,w390,w65,w34,w309],[w5,w0,w390,w65,w34,w309],[w313,w5,w0,w3,w65,w34,w403],[w313,w5,w0,w65,w34,w403],[w347,w313,w5,w0,w3,w309],[w5,w718,w0,w3,w65,w34,w309],[w400,w5,w0,w3,w65,w34,w309],[w347,w5,w0,w309,w403],[w5,w0,w444,w3,w65,w34,w309],[w5,w385,w0,w3,w65,w34,w309],[w5,w0,w3,w65,w375,w309],[w804,w5,w3,w27,w19,w34,w309],[w5,w0,w3,w424,w19,w34,w805],[w5,w0,w3,w426,w19,w34,w805],[w28,w804,w5,w3,w19,w34,w309],[w313,w5,w806,w0,w3,w19,w34],[w345,w5,w0,w807,w3,w19,w34],[w5,w0,w3,w27,w19,w808,w309],[w28,w5,w0,w3,w19,w808,w309],[w313,w5,w0,w3,w19,w808],[w9,w5,w0,w19,w404,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 212 [4463562439913764603,18068640419412921190,795919910030139376,18071479298450684795,6893992870457158869,8891862661591001805,13539217939789229228,1295905825570536317,14029124322885308027,3133145431516374257,16117273088620174379,14752520570276198499,135091460456824399,13451261474416357619,13449920810447791351,17431108465992644535,9673159971411027517,13670590643758136187,18118811093082455540,1946397590894589878,14461542981858369419,12806769156015305146,9673159913886955704,13682181338754064044,1980363497251664239,13022856772937147359,7196606135731991731,4255430716305748922,11235339541476128059,2483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w313,w9,w5,w0,w19,w404,w309],[w356,w9,w5,w0,w19,w34,w309],[w9,w5,w0,w546,w19,w34,w309],[w9,w5,w3,w27,w19,w327,w309],[w9,w5,w0,w3,w19,w370,w309],[w9,w5,w0,w3,w19,w507,w309],[w9,w5,w0,w426,w19,w34,w403],[w28,w9,w5,w3,w19,w327,w309],[w28,w400,w9,w5,w19,w34,w309],[w28,w9,w5,w444,w19,w34,w309],[w28,w9,w5,w0,w19,w375,w309],[w28,w313,w5,w95,w19,w34,w309],[w28,w9,w5,w19,w327,w309],[w28,w356,w9,w5,w19,w34,w309],[w313,w356,w9,w5,w19,w34,w309],[w28,w313,w9,w5,w19,w34,w399],[w345,w28,w313,w9,w5,w19,w34],[w5,w0,w543,w3,w324,w34,w309],[w533,w5,w0,w543,w3,w34,w309],[w5,w0,w543,w3,w19,w327,w309],[w313,w5,w0,w543,w3,w19,w34],[w5,w0,w543,w3,w19,w34,w342],[w5,w0,w543,w3,w809,w34,w309],[w810,w5,w0,w543,w3,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 69 [13380646960172020635,16103478619123726771,4464107922568493923,12746235570575633862,11212697507171908025,4467117693421352975,6631884032271621062,17008401912697772955,8894883831563663792,4430690206575708]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w9,w5,w0,w348,w19,w327,w309],[w313,w9,w5,w0,w348,w19,w34],[w9,w5,w0,w348,w19,w34,w342],[w662,w9,w5,w0,w19,w327,w309],[w9,w5,w0,w3,w324,w327,w309],[w313,w9,w5,w0,w3,w324,w34],[w811,w5,w0,w3,w34,w309],[w9,w5,w0,w3,w324,w34,w342],[w533,w9,w5,w0,w3,w327,w309],[w313,w9,w5,w0,w3,w19,w327],[w5,w0,w3,w19,w327,w544,w309],[w9,w5,w0,w3,w19,w327,w342],[w9,w5,w0,w19,w327,w429,w309],[w432,w9,w5,w0,w19,w327,w309],[w9,w5,w0,w3,w327,w329,w309],[w421,w9,w5,w0,w3,w327,w309],[w349,w9,w5,w0,w3,w19,w34],[w9,w5,w0,w3,w388,w34,w342],[w9,w5,w0,w3,w19,w375,w342],[w313,w812,w5,w0,w3,w19,w34],[w5,w813,w0,w3,w19,w34,w399],[w345,w5,w813,w0,w3,w19,w34],[w313,w9,w5,w0,w19,w315,w309],[w313,w9,w5,w0,w683,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 84 [12695176618914322352,10432501487446358787,14535662994907717531,896480845331882181,13331028592113195819,12356495557620975545,12950857621447590879,16962031727116795065,16121569415449899999,13210148058198572387,7196723883468436670,4463571586114355842,78331474223927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w313,w9,w5,w0,w3,w388,w34],[w313,w9,w5,w0,w3,w19,w375],[w9,w5,w0,w3,w19,w540,w309],[w9,w5,w0,w19,w540,w309],[w9,w5,w0,w3,w388,w375,w309],[w9,w5,w0,w3,w375,w394,w309],[w5,w0,w93,w19,w404,w309],[w313,w5,w30,w93,w19,w34,w309],[w28,w5,w93,w27,w19,w34,w309],[w5,w814,w3,w27,w19,w34,w309],[w550,w5,w3,w27,w19,w34,w309],[w5,w93,w3,w424,w19,w34,w309],[w372,w5,w93,w3,w19,w34,w309],[w28,w5,w93,w19,w34,w309,w342],[w794,w5,w93,w3,w19,w34,w309],[w5,w93,w3,w426,w19,w34,w309],[w28,w5,w814,w3,w19,w34,w309],[w28,w550,w5,w3,w19,w34,w309],[w28,w5,w93,w19,w34,w309,w403],[w5,w0,w93,w3,w324,w34,w309],[w5,w0,w93,w3,w19,w327,w309],[w5,w538,w93,w3,w19,w34,w342],[w313,w5,w538,w93,w3,w19,w34],[w5,w93,w3,w348,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 94 [12364137975538219810,11185723955240254380,13094795613610655291,10029968341971186611,12806188620334707123,4463941459896039857,16075444798000853607,4465727908681181299,4465273569348535911,9058777292708114871,18263186770827014623,1066493153339238205,8349398228859608987,10516722333085285885]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w5,w538,w93,w3,w324,w34,w309],[w5,w93,w3,w324,w34,w309],[w533,w5,w538,w93,w3,w34,w309],[w5,w538,w93,w3,w19,w327,w309],[w5,w93,w3,w19,w327,w309],[w5,w538,w93,w3,w19,w34,w549],[w550,w5,w538,w93,w3,w19,w34],[w5,w0,w814,w3,w19,w34,w342],[w478,w5,w0,w93,w19,w34,w309],[w539,w550,w5,w0,w3,w19,w34],[w5,w0,w93,w390,w19,w34,w309],[w313,w5,w93,w390,w19,w34,w309],[w5,w93,w3,w390,w19,w34,w309],[w5,w93,w390,w19,w34,w309],[w313,w5,w369,w93,w19,w34,w309],[w313,w5,w814,w93,w3,w19,w34],[w815,w313,w5,w93,w3,w19,w34],[w313,w5,w93,w3,w19,w34,w403],[w373,w313,w5,w93,w3,w19,w34],[w313,w5,w93,w3,w19,w34,w399],[w345,w313,w5,w93,w3,w19,w34],[w5,w0,w93,w3,w556,w34,w309],[w5,w0,w93,w3,w19,w547,w309],[w5,w0,w814,w3,w19,w34,w549]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 125 [7201682273039582175,6629846066592117727,14285238093924398528,17619172024960021957,7202880635455625277,4463151190421915199,16117273420820851576,14924348878386753923,12123120116744064704,14428968945296072684,17830792976232561563,17691229156410386493,17802613345154894141,2971797147141216573,9023311463100646111,17623675496895098358,4465274909940865341,4463767834100446057,2020214049811069305,4327381625676075999,10791236670758403570,6742978919296177119,1001767408607]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w5,w0,w3,w19,w547,w309],[w816,w5,w0,w93,w3,w34,w309],[w817,w5,w0,w93,w3,w19,w309],[w815,w550,w5,w0,w3,w19,w34],[w550,w5,w0,w3,w19,w34,w403],[w5,w718,w93,w3,w19,w34,w309],[w400,w5,w93,w3,w19,w34,w309],[w5,w0,w818,w3,w19,w34,w309],[w5,w557,w0,w3,w19,w34,w309],[w5,w0,w93,w3,w388,w34,w309],[w5,w0,w93,w3,w19,w375,w309],[w819,w5,w3,w27,w19,w34,w309],[w819,w5,w0,w3,w19,w34,w403],[w5,w561,w27,w19,w34,w309,w403],[w5,w561,w3,w424,w19,w34,w309],[w372,w5,w561,w3,w19,w34,w309],[w5,w561,w3,w390,w19,w34,w309],[w313,w5,w561,w3,w19,w34,w403],[w373,w313,w5,w561,w3,w19,w34],[w313,w5,w561,w3,w19,w34,w399],[w345,w313,w5,w561,w3,w19,w34],[w820,w5,w0,w3,w19,w34,w309],[w400,w5,w561,w3,w19,w34,w309],[w5,w0,w821,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 59 [4466572334060142281,17447439881716741401,3428329328059279677,16099484002064782948,13372277005971800227,6285682694915224248,2496083922295047680,7038145111007]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w5,w561,w0,w3,w388,w34,w309],[w5,w561,w0,w3,w19,w375,w309],[w5,w538,w3,w27,w19,w34,w562],[w564,w5,w3,w27,w19,w34,w309],[w5,w0,w3,w424,w19,w34,w562],[w5,w0,w3,w822,w19,w34,w309],[w794,w5,w0,w3,w19,w34,w562],[w5,w0,w3,w823,w19,w34,w309],[w28,w5,w538,w3,w19,w34,w562],[w28,w564,w5,w3,w19,w34,w309],[w5,w0,w3,w348,w19,w34,w562],[w5,w538,w0,w3,w324,w34,w562],[w5,w0,w3,w324,w34,w562],[w5,w538,w0,w3,w19,w327,w562],[w5,w0,w3,w19,w327,w562],[w563,w5,w538,w0,w3,w19,w34],[w564,w5,w538,w0,w3,w19,w34],[w373,w564,w5,w0,w3,w19,w34],[w5,w385,w0,w3,w19,w34,w562],[w373,w5,w0,w3,w388,w34,w562],[w373,w5,w0,w3,w19,w375,w562],[w5,w0,w3,w19,w375,w562],[w5,w538,w3,w565,w27,w19,w34],[w5,w0,w565,w27,w19,w34,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 104 [6315087519400086315,6502623668840578546,18361855445130232422,18066088609120529297,3124419915863001661,11114304337515076651,13232665578604011179,4268265571221126650,4464373310816009131,3079516426512234346,4463747432740175346,4466906584595029914,13809126674203014122,16263548011615842739,11808172629497590704,5887295063624382334]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w28,w5,w538,w3,w565,w19,w34],[w5,w538,w0,w3,w566,w19,w34],[w373,w5,w0,w3,w566,w19,w34],[w345,w5,w0,w3,w566,w19,w34],[w5,w0,w3,w565,w348,w19,w34],[w5,w0,w565,w348,w19,w34],[w5,w0,w3,w565,w324,w34],[w5,w0,w3,w565,w19,w327],[w5,w0,w3,w489,w565,w19,w34],[w5,w718,w0,w3,w565,w19,w34],[w5,w385,w0,w3,w565,w19,w34],[w5,w0,w3,w565,w19,w375],[w4,w5,w0,w19,w404,w309,w342],[w4,w313,w5,w0,w19,w404,w309],[w4,w356,w5,w0,w19,w34,w309],[w4,w5,w0,w546,w19,w34,w309],[w5,w824,w3,w27,w19,w34,w309],[w4,w5,w3,w27,w19,w327,w309],[w567,w5,w3,w27,w19,w34,w309],[w4,w5,w0,w3,w19,w370,w309],[w4,w5,w0,w3,w19,w507,w309],[w4,w5,w0,w426,w19,w34,w403],[w28,w5,w824,w3,w19,w34,w309],[w4,w28,w5,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 79 [16080452084884697538,12913425278176195507,4268834884401935797,4463546480029185461,6582920281788243755,1987807532457374546,11184045024500626399,16112590406208970651,16089740720735983219,11808323040426832307,4464573827684711921,16098747919982137271,553844454067]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w28,w567,w5,w3,w19,w34,w309],[w4,w28,w400,w5,w19,w34,w309],[w4,w28,w5,w444,w19,w34,w309],[w4,w28,w5,w0,w19,w375,w309],[w28,w5,w824,w19,w34,w309],[w4,w28,w5,w19,w327,w309],[w4,w28,w356,w5,w19,w34,w309],[w4,w313,w356,w5,w19,w34,w309],[w4,w28,w313,w5,w19,w34,w399],[w345,w4,w28,w313,w5,w19,w34],[w5,w0,w824,w3,w324,w34,w309],[w533,w5,w0,w824,w3,w34,w309],[w5,w0,w824,w3,w19,w327,w309],[w4,w5,w0,w348,w19,w327,w309],[w4,w313,w5,w0,w348,w19,w34],[w4,w5,w0,w348,w19,w34,w342],[w4,w662,w5,w0,w19,w327,w309],[w4,w5,w0,w3,w324,w327,w309],[w4,w313,w5,w0,w3,w324,w34],[w4,w5,w0,w3,w324,w34,w342],[w4,w533,w5,w0,w3,w327,w309],[w4,w313,w5,w0,w3,w19,w327],[w5,w0,w3,w19,w327,w569,w309],[w4,w5,w0,w3,w19,w327,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 108 [9293656366565798637,17994149357778636699,17562265832073465728,4268176050083568512,13262990517890423707,16103533035337515257,12961081679747332275,692423325713697065,12339286512871518444,9502378954291666688,14645136137713344257,969364204058787317,541522237763304952,16126087017373865387,12737269847411261363,2483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w4,w5,w0,w19,w327,w429,w309],[w432,w4,w5,w0,w19,w327,w309],[w4,w5,w0,w3,w327,w329,w309],[w421,w4,w5,w0,w3,w327,w309],[w567,w5,w538,w0,w3,w19,w34],[w5,w538,w0,w3,w568,w19,w34],[w4,w349,w5,w0,w3,w19,w34],[w373,w5,w0,w3,w568,w19,w34],[w4,w5,w0,w3,w388,w34,w342],[w4,w5,w0,w3,w19,w375,w342],[w539,w567,w5,w0,w3,w19,w34],[w567,w5,w0,w3,w19,w34,w403],[w373,w567,w5,w0,w3,w19,w34],[w567,w5,w0,w3,w19,w34,w399],[w345,w567,w5,w0,w3,w19,w34],[w4,w313,w5,w0,w19,w315,w309],[w4,w313,w5,w0,w683,w19,w34],[w4,w313,w5,w0,w3,w388,w34],[w4,w313,w5,w0,w3,w19,w375],[w4,w5,w0,w3,w19,w540,w309],[w4,w5,w0,w19,w540,w309],[w4,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w825,w309],[w4,w5,w0,w3,w375,w394,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 62 [14573084063450479419,17003408527221308251,17639673654021174239,18209143644961213245,18281201307718183741,13962248949489142845,8736406874757021169,10655336664509726195,10655326244598070778,4299877355951617807,4484367226270096300,810083949490724763,91]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w826,w5,w0,w27,w19,w34,w309],[w28,w5,w0,w27,w827,w34,w309],[w828,w5,w3,w27,w19,w327,w309],[w28,w828,w5,w3,w19,w327,w309],[w28,w5,w829,w27,w19,w34,w309],[w736,w5,w0,w27,w19,w34,w309],[w736,w5,w829,w27,w19,w34,w309],[w830,w5,w0,w3,w19,w309],[w831,w5,w0,w3,w27,w34,w309],[w830,w5,w0,w3,w27,w19,w309],[w832,w5,w3,w27,w19,w327,w309],[w832,w28,w5,w3,w19,w327,w309],[w116,w313,w3,w27,w19,w34,w309],[w116,w0,w3,w424,w19,w34,w309],[w372,w116,w0,w3,w19,w34,w309],[w373,w116,w0,w3,w19,w34,w342],[w478,w116,w0,w3,w19,w34,w309],[w345,w116,w0,w3,w19,w34,w342],[w116,w0,w3,w390,w19,w34,w309],[w116,w313,w0,w3,w19,w34,w403],[w373,w116,w313,w0,w3,w19,w34],[w116,w313,w0,w3,w19,w34,w399],[w345,w116,w313,w0,w3,w19,w34],[w116,w400,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 54 [18410960722185631276,3593718228410169357,14642155883241468101,1113427681410660795,823100953132964632,16075206946582938591,2358828417316420035,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w373,w570,w0,w3,w19,w34,w309],[w116,w0,w444,w3,w19,w34,w309],[w373,w116,w0,w3,w388,w34,w309],[w116,w0,w3,w388,w34,w309],[w373,w116,w0,w3,w19,w375,w309],[w116,w0,w3,w19,w375,w309],[w313,w5,w3,w27,w29,w34,w309],[w5,w0,w27,w29,w34,w309,w403],[w5,w0,w3,w29,w34,w309,w616],[w461,w5,w0,w3,w29,w34,w309],[w5,w3,w29,w34,w288,w309,w342],[w5,w0,w3,w29,w34,w342,w403],[w373,w5,w0,w3,w29,w34,w342],[w478,w5,w0,w3,w29,w34,w309],[w5,w0,w3,w34,w407,w309,w342],[w322,w5,w0,w3,w34,w309,w342],[w5,w0,w3,w29,w34,w342,w398],[w320,w5,w0,w3,w29,w34,w342],[w5,w0,w3,w29,w34,w309,w833],[w571,w5,w0,w3,w29,w34,w309],[w5,w0,w3,w390,w29,w34,w309],[w5,w0,w3,w29,w34,w319,w309],[w313,w5,w0,w3,w29,w34,w403],[w322,w313,w5,w0,w3,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 66 [12807608280202100214,17023031240808456038,11258427064137231164,4466095001270434876,17925416249912409324,17383046004872096829,4017225427508464957,15267045442368388593,18036140200129673154,17311060651533098301,13239381919203806525,2176722611813883]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w313,w5,w0,w3,w29,w34,w398],[w400,w5,w0,w3,w29,w34,w309],[w5,w0,w444,w3,w29,w34,w309],[w5,w0,w3,w29,w375,w309],[w5,w3,w27,w19,w404,w309,w342],[w5,w0,w27,w19,w404,w309,w403],[w373,w5,w0,w27,w19,w404,w309],[w5,w0,w3,w424,w19,w404,w309],[w5,w0,w3,w19,w404,w309,w616],[w461,w5,w0,w3,w19,w404,w309],[w372,w5,w0,w3,w19,w404,w309],[w5,w0,w27,w19,w834,w404,w309],[w835,w5,w0,w27,w19,w404,w309],[w573,w5,w0,w27,w19,w404,w309],[w5,w0,w424,w27,w19,w404,w309],[w5,w0,w27,w19,w404,w309,w616],[w461,w5,w0,w27,w19,w404,w309],[w372,w5,w0,w27,w19,w404,w309],[w5,w0,w27,w404,w407,w309],[w409,w5,w0,w27,w404,w309],[w5,w0,w27,w19,w404,w309,w399],[w345,w5,w0,w27,w19,w404,w309],[w5,w0,w27,w19,w404,w309,w408],[w410,w5,w0,w27,w19,w404,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 75 [16076649143143988155,15266987763601748691,10177558580103995158,491982088344255984,16090144575302861723,15267146927885233107,15266984705379876349,16983025675842436600,13406721261877988891,16865448351943599332,4465915232041909744,33251383303982]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w5,w3,w19,w125,w404,w309,w342],[w313,w5,w3,w19,w404,w309,w342],[w5,w0,w3,w19,w404,w342,w403],[w373,w5,w0,w3,w19,w404,w342],[w478,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w404,w407,w309,w342],[w409,w5,w0,w3,w404,w309,w342],[w5,w0,w3,w19,w404,w342,w399],[w345,w5,w0,w3,w19,w404,w342],[w5,w0,w3,w19,w404,w309,w484],[w485,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w19,w404,w342,w408],[w410,w5,w0,w3,w19,w404,w342],[w574,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w390,w19,w404,w309],[w5,w0,w3,w19,w492,w404,w309],[w358,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w19,w404,w576,w309],[w313,w5,w0,w3,w19,w404,w403],[w373,w313,w5,w0,w3,w19,w404],[w313,w5,w0,w3,w404,w407,w309],[w409,w313,w5,w0,w3,w404,w309],[w313,w5,w0,w3,w19,w404,w399],[w345,w313,w5,w0,w3,w19,w404]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 46 [16069126065091765215,4467205360280532195,17934424053295082350,4465882660135255613,9096690734741784494,2009695787826078687,12385989545814713311,18438827228474041311,3901]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w313,w5,w0,w3,w19,w404,w408],[w410,w313,w5,w0,w3,w19,w404],[w400,w5,w0,w3,w19,w404,w309],[w373,w5,w0,w19,w404,w309,w403],[w373,w387,w0,w3,w19,w404,w309],[w5,w0,w444,w3,w19,w404,w309],[w373,w5,w0,w3,w388,w404,w309],[w5,w0,w3,w388,w404,w309],[w373,w5,w0,w3,w19,w406,w309],[w5,w0,w3,w19,w406,w309],[w5,w0,w3,w407,w309,w408],[w410,w5,w0,w3,w19,w309,w408],[w409,w410,w5,w0,w3,w309],[w313,w5,w3,w27,w19,w34,w578],[w373,w5,w0,w27,w19,w34,w578],[w5,w0,w3,w424,w19,w34,w578],[w372,w5,w0,w3,w19,w34,w578],[w5,w0,w3,w836,w19,w34,w309],[w5,w0,w3,w390,w19,w34,w578],[w5,w0,w444,w3,w19,w34,w578],[w373,w5,w0,w3,w388,w34,w578],[w5,w0,w3,w388,w34,w578],[w373,w5,w0,w3,w19,w375,w578],[w5,w0,w3,w19,w375,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 122 [18279864476080464863,11496316824724929853,17572791569285231030,13740267230450727089,4464443678816812536,4557064164626676942,6790849594780219964,12817029375559853023,16099873862086160829,1919858025343659747,14106340620341284412,13741009260890469572,17862366433487297441,16083021938988023357,12876672558658717427,14233823107544768392,8343186450714702787,8465183169249418043,1017069047]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w5,w0,w3,w836,w19,w34,w578],[w5,w727,w0,w3,w19,w34,w309],[w411,w5,w3,w27,w19,w34,w342],[w411,w5,w0,w27,w19,w34,w403],[w411,w5,w0,w3,w19,w34,w616],[w461,w411,w5,w0,w3,w19,w34],[w643,w5,w3,w27,w19,w34,w309],[w5,w727,w3,w27,w19,w34,w309],[w411,w5,w3,w424,w27,w19,w34],[w461,w411,w5,w3,w27,w19,w34],[w5,w0,w3,w19,w34,w579,w342],[w410,w5,w0,w3,w19,w34,w342],[w411,w5,w3,w19,w34,w288,w342],[w478,w411,w5,w0,w3,w19,w34],[w411,w5,w0,w3,w34,w291,w342],[w284,w411,w5,w0,w3,w34,w342],[w411,w5,w0,w3,w19,w34,w833],[w571,w411,w5,w0,w3,w19,w34],[w411,w5,w0,w3,w390,w19,w34],[w400,w411,w5,w0,w3,w19,w34],[w411,w5,w0,w444,w3,w19,w34],[w411,w5,w0,w3,w388,w34],[w411,w5,w0,w3,w19,w375],[w411,w5,w727,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 42 [12627516356377515627,12627527054566093791,16117525308763927450,10773622408574008819,14245371216133897355,915]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w323,w5,w3,w19,w34,w309,w342],[w313,w323,w5,w3,w19,w34,w309],[w323,w5,w0,w19,w34,w309,w403],[w373,w323,w5,w0,w19,w34,w309],[w356,w5,w3,w27,w19,w34,w309],[w478,w5,w30,w27,w19,w34,w309],[w5,w30,w3,w424,w19,w34,w342],[w5,w30,w390,w27,w19,w34,w309],[w313,w5,w30,w27,w19,w34,w403],[w400,w5,w30,w27,w19,w34,w309],[w5,w30,w444,w27,w19,w34,w309],[w5,w30,w0,w27,w388,w34,w309],[w5,w30,w0,w27,w19,w375,w309],[w588,w5,w0,w3,w19,w34,w309],[w5,w412,w0,w3,w19,w34,w309],[w5,w30,w0,w3,w413,w34,w309],[w5,w30,w0,w3,w19,w370,w309],[w5,w0,w27,w19,w34,w837,w309],[w573,w5,w0,w27,w19,w34,w309],[w323,w5,w0,w19,w834,w34,w309],[w835,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w19,w34,w419,w309],[w325,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w424,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 63 [13970165210862051093,16068929179147517428,351028022007345412,17572817382434660179,9024634021107154430,17367251860769998047,4746548051547774836,14824565085273275897,12808057643855592950,8015833094556738045,5727307819267645333,17390636626756845055,351087591800127565,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w323,w5,w0,w19,w34,w309,w616],[w461,w323,w5,w0,w19,w34,w309],[w372,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w27,w34,w291,w309],[w284,w323,w5,w0,w27,w34,w309],[w323,w5,w0,w19,w838,w34,w309],[w839,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w19,w34,w837,w309],[w573,w323,w5,w0,w19,w34,w309],[w643,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w19,w34,w309,w840],[w841,w323,w5,w0,w19,w34,w309],[w323,w5,w842,w0,w19,w34,w309],[w323,w5,w0,w34,w291,w309],[w284,w323,w5,w0,w34,w309],[w323,w5,w0,w19,w34,w309,w399],[w345,w323,w5,w0,w19,w34,w309],[w323,w5,w0,w19,w34,w309,w398],[w320,w323,w5,w0,w19,w34,w309],[w588,w5,w0,w27,w19,w34,w309],[w5,w412,w0,w27,w19,w34,w309],[w5,w30,w0,w27,w413,w34,w309],[w5,w30,w0,w27,w19,w370,w309],[w5,w842,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 61 [8092388009170285467,16115010725281587019,351157960544294404,5616270545107237306,13410571439474428848,5425607080345095668,12588047062557281786,351263513670340090,5620443815012748797,15267062334285406064,1367839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w323,w5,w3,w424,w19,w34,w309],[w323,w5,w3,w19,w34,w309,w616],[w461,w323,w5,w3,w19,w34,w309],[w372,w323,w5,w3,w19,w34,w309],[w643,w323,w5,w3,w19,w34,w309],[w323,w5,w3,w19,w34,w309,w840],[w841,w323,w5,w3,w19,w34,w309],[w323,w5,w842,w3,w19,w34,w309],[w5,w30,w3,w424,w19,w34,w616],[w588,w5,w3,w27,w19,w34,w309],[w5,w412,w3,w27,w19,w34,w309],[w5,w30,w3,w27,w413,w34,w309],[w5,w30,w3,w27,w19,w370,w309],[w313,w356,w5,w3,w19,w34,w309],[w5,w0,w3,w19,w34,w843,w309],[w574,w5,w0,w3,w19,w34,w309],[w356,w5,w3,w19,w125,w34,w309],[w356,w5,w3,w19,w34,w288,w309],[w356,w5,w0,w3,w19,w34,w403],[w373,w356,w5,w0,w3,w19,w34],[w356,w5,w0,w3,w34,w291,w309],[w284,w356,w5,w0,w3,w34,w309],[w356,w5,w0,w3,w19,w34,w399],[w345,w356,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 49 [4463948274328489457,18032780096340025327,17239202547889295693,16116154215821299185,17515870149568043284,12776142685468639565,15081987893704649484,12255665869833502394,16071962643465035755,36]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w356,w5,w0,w3,w19,w34,w398],[w320,w356,w5,w0,w3,w19,w34],[w414,w5,w0,w3,w19,w34,w342],[w5,w0,w415,w3,w19,w34,w342],[w5,w30,w0,w3,w388,w34,w342],[w5,w30,w0,w3,w19,w375,w342],[w478,w18,w5,w0,w19,w34,w309],[w5,w0,w3,w546,w19,w34,w403],[w373,w5,w0,w3,w546,w19,w34],[w5,w0,w3,w19,w34,w576,w309],[w589,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w546,w34,w291,w309],[w284,w5,w0,w3,w546,w34,w309],[w5,w0,w3,w546,w19,w34,w399],[w345,w5,w0,w3,w546,w19,w34],[w5,w0,w3,w546,w19,w34,w398],[w320,w5,w0,w3,w546,w19,w34],[w18,w5,w0,w390,w19,w34,w309],[w313,w414,w5,w0,w3,w19,w34],[w313,w5,w0,w415,w3,w19,w34],[w313,w5,w30,w0,w3,w388,w34],[w313,w5,w30,w0,w3,w19,w375],[w28,w400,w5,w3,w19,w34,w309],[w5,w30,w0,w19,w375,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 71 [17590801617778958080,1115834920324030320,4305808457914900359,16420030977217709023,5616310750991933301,5617155175755341602,2656891037178932274,5616114414498668420,11249417165541863506,1318989421038250225,16137232790903864825,12411350073835109603,12852110319418466171,375721016003]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w387,w0,w415,w3,w19,w34,w309],[w387,w30,w0,w3,w388,w34,w309],[w387,w30,w0,w3,w19,w375,w309],[w5,w0,w415,w3,w388,w34,w309],[w5,w0,w415,w3,w19,w375,w309],[w0,w415,w590,w3,w19,w34,w309],[w5,w0,w415,w3,w591,w34,w309],[w5,w0,w415,w3,w19,w406,w309],[w28,w5,w444,w3,w19,w34,w309],[w5,w30,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w406,w309],[w5,w30,w0,w3,w375,w394,w309],[w5,w0,w3,w424,w19,w34,w844],[w5,w0,w3,w27,w19,w845,w309],[w70,w5,w3,w27,w19,w327,w309],[w70,w5,w0,w3,w19,w370,w309],[w5,w538,w3,w27,w19,w34,w592],[w313,w5,w3,w27,w19,w34,w592],[w5,w0,w3,w424,w19,w34,w592],[w372,w5,w0,w3,w19,w34,w592],[w28,w5,w0,w27,w19,w34,w592],[w564,w5,w3,w27,w19,w34,w592],[w5,w538,w3,w27,w593,w19,w34],[w313,w5,w3,w27,w593,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 96 [17488317835225052779,13092513731575532605,11484732919178541906,16099484158716523446,11801602676138165235,3443042459540285228,17632658126290062204,11728439014802031181,4557063446774693369,12955207819773337435,13413091864680838087,10788922524282255285,14001121398737550091,4855088364371976804,65162740]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w28,w5,w0,w27,w593,w19,w34],[w550,w5,w3,w27,w593,w19,w34],[w5,w846,w3,w27,w19,w34,w309],[w847,w5,w3,w27,w19,w327,w309],[w847,w5,w0,w3,w19,w370,w309],[w313,w118,w3,w27,w19,w34,w309],[w118,w0,w27,w19,w34,w309,w403],[w118,w0,w3,w424,w19,w34,w309],[w372,w118,w0,w3,w19,w34,w309],[w478,w5,w0,w27,w19,w34,w309],[w5,w0,w3,w424,w19,w34,w470],[w5,w0,w390,w27,w19,w34,w309],[w5,w0,w426,w27,w19,w34,w403],[w461,w5,w0,w3,w426,w19,w34],[w28,w5,w760,w27,w19,w34,w309],[w28,w18,w5,w19,w34,w309,w616],[w461,w28,w18,w5,w19,w34,w309],[w28,w313,w5,w3,w424,w19,w34],[w461,w28,w313,w5,w3,w19,w34],[w28,w400,w5,w27,w19,w34,w309],[w28,w613,w0,w27,w19,w34,w309],[w28,w5,w475,w27,w19,w34,w309],[w28,w5,w0,w27,w386,w34,w309],[w28,w5,w0,w27,w19,w476,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 37 [5619406976247896886,3878247962905648098,17459880460663062556,3459694631984573451,5363512688968927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w28,w362,w0,w27,w19,w34,w309],[w28,w5,w444,w27,w19,w34,w309],[w28,w5,w0,w27,w388,w34,w309],[w28,w5,w0,w27,w19,w375,w309],[w28,w5,w0,w3,w413,w34,w309],[w28,w5,w0,w3,w19,w370,w309],[w313,w356,w5,w27,w19,w34,w309],[w28,w313,w5,w424,w27,w19,w34],[w461,w28,w313,w5,w27,w19,w34],[w28,w313,w5,w27,w19,w34,w399],[w345,w28,w313,w5,w27,w19,w34],[w28,w617,w0,w27,w19,w34,w309],[w28,w618,w0,w27,w19,w34,w309],[w28,w5,w0,w27,w413,w34,w309],[w28,w5,w0,w27,w19,w370,w309],[w400,w5,w3,w27,w19,w34,w309],[w5,w0,w3,w424,w19,w34,w762],[w5,w444,w3,w27,w19,w34,w309],[w313,w5,w760,w3,w27,w19,w34],[w5,w0,w3,w27,w416,w34,w309],[w5,w0,w3,w27,w19,w417,w309],[w461,w5,w0,w760,w3,w19,w34],[w18,w5,w3,w27,w324,w34,w309],[w18,w5,w3,w27,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 27 [5620251402690985398,16074803014031259155,1957924771928273460,34616543]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w478,w18,w5,w27,w19,w34,w309],[w18,w5,w3,w424,w19,w34,w342],[w595,w5,w3,w27,w19,w34,w309],[w18,w5,w390,w27,w19,w34,w309],[w18,w5,w0,w3,w413,w34,w309],[w18,w5,w0,w3,w19,w370,w309],[w760,w594,w3,w27,w19,w34,w309],[w5,w760,w3,w27,w416,w34,w309],[w5,w760,w3,w27,w19,w417,w309],[w5,w3,w27,w19,w417,w309],[w5,w760,w3,w424,w27,w19,w34],[w461,w5,w760,w3,w27,w19,w34],[w18,w5,w3,w424,w19,w34,w616],[w18,w5,w3,w27,w413,w34,w309],[w18,w5,w3,w27,w19,w370,w309],[w597,w313,w3,w27,w19,w34,w309],[w595,w313,w5,w3,w27,w19,w34],[w5,w0,w3,w19,w34,w848,w309],[w420,w5,w0,w3,w19,w34,w309],[w595,w5,w3,w19,w125,w34,w309],[w595,w5,w3,w19,w34,w288,w309],[w595,w313,w5,w3,w19,w34,w309],[w595,w5,w0,w19,w34,w51,w309],[w52,w595,w5,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 29 [17524878104382791429,13816853776053886971,16069773632537316849,8308563131975845428,663400800171911948,3423]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w595,w5,w0,w3,w34,w291,w309],[w284,w595,w5,w0,w3,w34,w309],[w5,w2,w3,w27,w324,w34,w309],[w5,w3,w27,w324,w34,w288,w309],[w313,w5,w3,w27,w324,w34,w309],[w313,w5,w3,w27,w324,w34],[w5,w0,w27,w324,w34,w51,w309],[w52,w5,w0,w27,w324,w34,w309],[w5,w0,w3,w324,w34,w419,w309],[w325,w5,w0,w3,w324,w34,w309],[w5,w0,w3,w27,w34,w329,w309],[w326,w5,w0,w3,w27,w34,w309],[w5,w2,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w125,w327,w309],[w5,w3,w27,w19,w327,w309,w342],[w313,w5,w3,w27,w19,w327,w309],[w420,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w27,w327,w329,w309],[w421,w5,w0,w3,w27,w327,w309],[w349,w5,w3,w27,w19,w34,w309],[w478,w5,w538,w27,w19,w34,w309],[w5,w538,w390,w27,w19,w34,w309],[w5,w369,w538,w27,w19,w34,w309],[w313,w5,w538,w390,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 78 [16965989926387900395,5617610196126125407,16772335178577062819,13231450587982417392,91443102034690738,4322768672154338527,5616064461173703903,17385266422757625636,14104926883060331597,12325292166418920382,8607590512529392863,2159551749870712863,16072817099866824701,17691350975371981410,16101580296190649421,3717310356257092]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w313,w5,w369,w538,w27,w19,w34],[w313,w5,w538,w475,w3,w19,w34],[w662,w360,w3,w27,w19,w34,w309],[w595,w360,w3,w27,w19,w34,w309],[w360,w3,w27,w19,w324,w34,w309],[w360,w3,w27,w324,w34,w309],[w360,w3,w27,w19,w34,w327,w309],[w360,w3,w27,w19,w327,w309],[w538,w360,w3,w27,w34,w291,w309],[w284,w538,w360,w3,w27,w34,w309],[w597,w5,w3,w27,w19,w327,w309],[w597,w595,w3,w27,w19,w34,w309],[w597,w3,w27,w19,w34,w327,w309],[w597,w3,w27,w19,w327,w309],[w597,w538,w3,w27,w34,w291,w309],[w284,w597,w538,w3,w27,w34,w309],[w595,w5,w3,w348,w19,w34,w309],[w5,w3,w348,w27,w19,w327,w309],[w662,w5,w3,w27,w324,w34,w309],[w662,w5,w3,w27,w19,w327,w309],[w595,w5,w3,w27,w324,w34,w309],[w595,w533,w5,w3,w27,w34,w309],[w595,w5,w3,w27,w19,w327,w309],[w595,w763,w5,w3,w27,w19,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 49 [12876038149009978591,18105842185511546882,4268156792738923597,17604006090217569024,5616082054400459999,6115630243477601236,6115671943591213234,13050852642014973427,541204995979]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w595,w5,w3,w19,w324,w34,w309],[w595,w5,w3,w324,w34,w309],[w595,w5,w3,w19,w34,w327,w309],[w595,w5,w3,w19,w327,w309],[w595,w5,w538,w3,w34,w291,w309],[w284,w595,w5,w538,w3,w34,w309],[w5,w3,w27,w19,w34,w848,w309],[w420,w5,w3,w27,w19,w34,w309],[w595,w5,w3,w19,w834,w34,w309],[w835,w595,w5,w3,w19,w34,w309],[w595,w5,w3,w19,w34,w419,w309],[w325,w595,w5,w3,w19,w34,w309],[w595,w5,w3,w424,w19,w34,w309],[w372,w595,w5,w3,w19,w34,w309],[w595,w5,w3,w27,w34,w291,w309],[w284,w595,w5,w3,w27,w34,w309],[w5,w360,w3,w27,w324,w34,w309],[w5,w3,w27,w324,w34,w327,w309],[w5,w3,w27,w324,w327,w309],[w5,w538,w3,w27,w34,w329,w309],[w326,w5,w538,w3,w27,w34,w309],[w5,w360,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w324,w327,w309],[w533,w5,w3,w27,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 56 [16097358159191943979,8574918816533706580,17894172776923092191,5620134258687120717,5619459754008900789,13064378166018042837,43335386766708267,8022404041447439983,7299766844255391230,8006902145905284319,188750937793022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w5,w538,w3,w27,w327,w329,w309],[w421,w5,w538,w3,w27,w327,w309],[w5,w3,w26,w27,w19,w327,w309],[w10,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w72,w19,w327,w309],[w71,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w16,w327,w309],[w110,w5,w3,w27,w19,w327,w309],[w849,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w551,w309],[w850,w5,w3,w27,w19,w327,w309],[w851,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w309,w532],[w548,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w85,w327,w309],[w86,w5,w3,w27,w19,w327,w309],[w5,w852,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w429,w309],[w432,w5,w3,w27,w19,w327,w309],[w853,w5,w3,w27,w19,w327,w309],[w5,w477,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w309,w403],[w496,w5,w3,w27,w19,w327,w309],[w373,w5,w3,w27,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 79 [5616585999086666975,4268081273161178886,17562671713059487216,17879033569714590797,18316011639649543757,7268588032102448098,18181558422892913140,2447254358798849613,12431709546347460411,17970733657010944940,2289603202688984653,16078410754374202546,5616119632899145316,5618002275884916487,2258359433290899255,31394]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w5,w3,w27,w19,w834,w327,w309],[w835,w5,w3,w27,w19,w327,w309],[w420,w5,w3,w27,w19,w327,w309],[w5,w3,w424,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w309,w616],[w461,w5,w3,w27,w19,w327,w309],[w372,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w329,w309],[w5,w3,w27,w327,w329,w309],[w421,w5,w3,w27,w327,w309],[w854,w5,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w309,w399],[w345,w5,w3,w27,w19,w327,w309],[w318,w5,w3,w27,w19,w327,w309],[w611,w5,w538,w3,w19,w34,w309],[w5,w538,w477,w27,w19,w34,w403],[w783,w5,w3,w27,w19,w34,w309],[w613,w538,w3,w27,w19,w34,w309],[w5,w683,w3,w27,w19,w34,w309],[w5,w538,w3,w614,w19,w34,w309],[w362,w538,w3,w27,w19,w34,w309],[w5,w538,w3,w27,w388,w34,w309],[w5,w538,w3,w27,w19,w375,w309],[w313,w5,w3,w424,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 66 [8607750422594592524,8679808003747640543,13208485580087325919,15514328370257884383,16986376174129095199,10068847992542207979,5616586093541190539,5618275350383566711,13455243718541864935,1006396757736115706,16073575658142372522,17614949457643565428,11163469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_62 : List (List Nat) := [[w5,w538,w3,w424,w19,w34,w616],[w460,w5,w3,w27,w19,w34,w309],[w617,w538,w3,w27,w19,w34,w309],[w461,w313,w5,w3,w27,w19,w34],[w461,w372,w5,w538,w3,w19,w34],[w618,w538,w3,w27,w19,w34,w309],[w5,w538,w3,w27,w413,w34,w309],[w5,w538,w3,w27,w19,w370,w309],[w478,w313,w5,w27,w19,w34,w309],[w5,w0,w3,w27,w388,w34,w342],[w5,w0,w3,w27,w19,w375,w342],[w855,w5,w0,w27,w19,w34,w309],[w478,w5,w0,w3,w424,w19,w34],[w478,w856,w0,w27,w19,w34,w309],[w478,w658,w0,w27,w19,w34,w309],[w478,w5,w444,w27,w19,w34,w309],[w5,w0,w27,w19,w34,w488,w309],[w786,w5,w0,w27,w19,w34,w309],[w478,w5,w27,w19,w34,w288,w309],[w445,w478,w5,w27,w19,w34,w309],[w478,w5,w0,w424,w27,w19,w34],[w461,w478,w5,w0,w27,w19,w34],[w478,w5,w0,w27,w34,w291,w309],[w284,w478,w5,w0,w27,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 24 [17475337749584704735,17449282494344927309,16129446336601769805,14088631166547832148,17547395428956786162,18509]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_63 : List (List Nat) := [[w478,w5,w0,w27,w19,w34,w399],[w345,w478,w5,w0,w27,w19,w34],[w5,w0,w3,w424,w19,w34,w616],[w857,w5,w0,w3,w19,w34,w309],[w5,w3,w424,w19,w34,w288,w342],[w445,w5,w3,w424,w19,w34,w342],[w5,w0,w3,w19,w34,w462,w342],[w463,w5,w0,w3,w19,w34,w342],[w857,w5,w0,w3,w424,w19,w34],[w857,w5,w0,w3,w19,w34,w342],[w5,w0,w3,w424,w34,w291,w342],[w284,w5,w0,w3,w424,w34,w342],[w5,w0,w3,w424,w19,w34,w342],[w461,w372,w5,w0,w3,w19,w34],[w5,w0,w3,w413,w34,w309,w342],[w5,w0,w3,w19,w370,w309,w342],[w313,w622,w3,w27,w19,w34,w309],[w622,w0,w3,w424,w19,w34,w309],[w372,w622,w0,w3,w19,w34,w309],[w5,w0,w623,w19,w34,w51,w309],[w52,w5,w0,w623,w19,w34,w309],[w5,w0,w3,w19,w34,w331,w309],[w624,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w623,w34,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 29 [5617823680227017951,9574521201242726264,5618105155767367065,16106497500911034264,5618011528796093060,9574573977918300104,716]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_64 : List (List Nat) := [[w284,w5,w0,w3,w623,w34,w309],[w539,w5,w0,w3,w413,w34,w309],[w539,w5,w0,w3,w19,w370,w309],[w5,w0,w3,w390,w424,w19,w34],[w461,w5,w0,w3,w390,w19,w34],[w400,w5,w390,w27,w19,w34,w309],[w5,w390,w27,w19,w34,w288,w309],[w445,w5,w390,w27,w19,w34,w309],[w313,w5,w390,w27,w19,w34,w309],[w5,w0,w27,w19,w34,w334,w309],[w335,w5,w0,w27,w19,w34,w309],[w5,w0,w390,w19,w34,w419,w309],[w325,w5,w0,w390,w19,w34,w309],[w5,w0,w390,w424,w27,w19,w34],[w461,w5,w0,w390,w27,w19,w34],[w5,w0,w390,w27,w34,w291,w309],[w284,w5,w0,w390,w27,w34,w309],[w5,w0,w390,w27,w19,w34,w399],[w345,w5,w0,w390,w27,w19,w34],[w313,w5,w0,w27,w19,w315,w309],[w422,w5,w0,w27,w19,w34,w309],[w5,w0,w27,w19,w315,w309],[w313,w5,w369,w27,w19,w34,w309],[w313,w5,w0,w3,w27,w388,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 27 [16111005172845692719,18412086560566409860,5616764530427955533,16071462450490564600,1023128414839501204,43537]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_65 : List (List Nat) := [[w313,w5,w0,w3,w27,w19,w375],[w313,w460,w5,w0,w3,w19,w34],[w313,w5,w858,w27,w19,w34,w309],[w313,w5,w859,w27,w19,w34,w309],[w313,w5,w3,w27,w700,w34,w309],[w788,w5,w390,w27,w19,w34,w309],[w5,w369,w390,w27,w19,w34,w309],[w5,w475,w3,w390,w19,w34,w309],[w5,w475,w390,w27,w19,w34,w309],[w5,w390,w27,w19,w34,w319,w309],[w318,w5,w390,w27,w19,w34,w309],[w313,w5,w390,w424,w27,w19,w34],[w461,w313,w5,w390,w27,w19,w34],[w313,w5,w390,w27,w34,w291,w309],[w284,w313,w5,w390,w27,w34,w309],[w313,w5,w390,w27,w19,w34,w399],[w345,w313,w5,w390,w27,w19,w34],[w313,w5,w390,w27,w19,w34,w398],[w320,w313,w5,w390,w27,w19,w34],[w313,w618,w3,w27,w19,w34,w309],[w313,w5,w3,w27,w413,w34,w309],[w313,w5,w3,w27,w19,w370,w309],[w372,w5,w475,w3,w19,w34,w309],[w371,w313,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_65 : LevelN true stop_T 6 stop_d_6_65 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 25 [2976302381395174111,6435068362819718641,17696014341778937055,17539635949521037645,9893831316319734093,395922936]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_66 : List (List Nat) := [[w313,w422,w5,w3,w19,w34,w309],[w5,w534,w369,w27,w19,w34,w309],[w554,w5,w369,w27,w19,w34,w309],[w5,w369,w27,w19,w492,w34,w309],[w358,w5,w369,w27,w19,w34,w309],[w5,w369,w27,w19,w34,w319,w309],[w318,w5,w369,w27,w19,w34,w309],[w313,w369,w860,w27,w19,w34,w309],[w371,w313,w369,w27,w19,w34,w309],[w313,w422,w5,w369,w19,w34,w309],[w313,w422,w5,w27,w19,w34,w309],[w313,w5,w369,w424,w27,w19,w34],[w461,w313,w5,w369,w27,w19,w34],[w313,w5,w369,w27,w34,w291,w309],[w284,w313,w5,w369,w27,w34,w309],[w313,w5,w369,w27,w19,w34,w399],[w345,w313,w5,w369,w27,w19,w34],[w313,w5,w369,w27,w19,w34,w398],[w320,w313,w5,w369,w27,w19,w34],[w313,w5,w3,w424,w19,w34,w616],[w668,w313,w3,w27,w19,w34,w309],[w313,w5,w475,w3,w424,w19,w34],[w668,w313,w475,w3,w19,w34,w309],[w475,w861,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_66 : LevelN true stop_T 6 stop_d_6_66 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 20 [13352603987528029407,2059516298110211295,18344533306596103391,3614441706061224269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_67 : List (List Nat) := [[w5,w475,w3,w424,w19,w34,w309],[w611,w313,w5,w3,w19,w34,w309],[w313,w5,w477,w27,w19,w34,w403],[w313,w613,w3,w27,w19,w34,w309],[w313,w5,w3,w614,w19,w34,w309],[w313,w362,w3,w27,w19,w34,w309],[w313,w5,w3,w27,w388,w34,w309],[w313,w5,w3,w27,w19,w375,w309],[w461,w313,w5,w3,w424,w19,w34],[w313,w5,w3,w27,w19,w862,w34],[w863,w313,w5,w3,w27,w19,w34],[w313,w5,w3,w27,w19,w34,w462],[w463,w313,w5,w3,w27,w19,w34],[w313,w5,w3,w424,w27,w34,w291],[w284,w313,w5,w3,w424,w27,w34],[w313,w617,w3,w27,w19,w34,w309],[w461,w460,w5,w3,w27,w19,w34],[w313,w460,w5,w3,w27,w19,w34],[w461,w313,w584,w3,w27,w19,w34],[w461,w313,w617,w3,w27,w19,w34],[w313,w5,w3,w27,w19,w864,w34],[w865,w313,w5,w3,w27,w19,w34],[w313,w5,w3,w27,w19,w34,w628],[w866,w313,w5,w3,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_67 : LevelN true stop_T 6 stop_d_6_67 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 20 [1751327994865126930,742514104508960249,5616451490477002228,42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_68 : List (List Nat) := [[w461,w313,w5,w3,w19,w834,w34],[w461,w835,w313,w5,w3,w19,w34],[w461,w313,w5,w3,w19,w34,w419],[w461,w325,w313,w5,w3,w19,w34],[w461,w313,w5,w3,w27,w34,w291],[w461,w284,w313,w5,w3,w27,w34],[w611,w5,w0,w27,w19,w34,w403],[w611,w867,w0,w3,w19,w34,w309],[w440,w5,w0,w27,w19,w34,w309],[w5,w718,w477,w27,w19,w34,w403],[w400,w5,w477,w27,w19,w34,w403],[w440,w5,w0,w27,w19,w34,w403],[w5,w0,w477,w348,w19,w34,w403],[w868,w5,w3,w27,w19,w34,w309],[w5,w3,w27,w19,w34,w540,w309],[w5,w718,w3,w27,w34,w291,w309],[w284,w5,w718,w3,w27,w34,w309],[w400,w5,w0,w3,w424,w19,w34],[w5,w3,w27,w19,w34,w494,w309],[w495,w5,w3,w27,w19,w34,w309],[w400,w5,w27,w19,w34,w51,w309],[w52,w400,w5,w27,w19,w34,w309],[w400,w5,w3,w424,w27,w19,w34],[w461,w400,w5,w3,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_68 : LevelN true stop_T 6 stop_d_6_68 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 18 [17484345163587495135,11880313632852101709,8812972333328911862,11880263314551923167,61466103289]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_69 : List (List Nat) := [[w400,w5,w3,w27,w34,w291,w309],[w284,w400,w5,w3,w27,w34,w309],[w400,w5,w3,w27,w19,w34,w399],[w345,w400,w5,w3,w27,w19,w34],[w362,w0,w27,w19,w34,w309,w403],[w5,w0,w27,w19,w375,w309,w403],[w729,w5,w0,w3,w19,w34,w309],[w729,w5,w0,w3,w424,w19,w34],[w729,w5,w0,w3,w19,w34,w403],[w5,w0,w3,w424,w34,w291,w403],[w284,w5,w0,w3,w424,w34,w403],[w5,w0,w3,w424,w19,w34,w403],[w5,w0,w3,w413,w34,w309,w403],[w5,w0,w3,w19,w370,w309,w403],[w0,w312,w3,w27,w19,w34,w309],[w613,w0,w3,w424,w19,w34,w309],[w372,w613,w0,w3,w19,w34,w309],[w373,w5,w630,w27,w19,w34,w309],[w5,w630,w3,w424,w19,w34,w309],[w372,w5,w630,w3,w19,w34,w309],[w373,w5,w0,w27,w19,w476,w309],[w5,w0,w3,w424,w19,w476,w309],[w372,w5,w0,w3,w19,w476,w309],[w496,w5,w0,w27,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_69 : LevelN true stop_T 6 stop_d_6_69 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 48 [16081415621293956908,15786923566590917028,18204921415313186668,13665292934996768285,10350643253376578608,17520591204170904799,16883422957625940813,387855237599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_70 : List (List Nat) := [[w496,w5,w0,w3,w413,w34,w309],[w496,w5,w0,w3,w19,w370,w309],[w387,w444,w3,w27,w19,w34,w309],[w387,w385,w3,w27,w19,w34,w309],[w387,w0,w3,w27,w388,w34,w309],[w387,w0,w3,w27,w19,w375,w309],[w387,w0,w483,w3,w27,w19,w309],[w362,w444,w3,w27,w19,w34,w309],[w362,w385,w3,w27,w19,w34,w309],[w362,w0,w3,w489,w19,w34,w309],[w362,w0,w3,w27,w388,w34,w309],[w362,w0,w3,w27,w19,w375,w309],[w461,w373,w362,w0,w3,w19,w34],[w5,w444,w3,w27,w388,w34,w309],[w5,w444,w482,w3,w27,w34,w309],[w5,w444,w3,w27,w19,w375,w309],[w5,w444,w483,w3,w27,w19,w309],[w5,w0,w444,w3,w424,w19,w34],[w461,w5,w0,w444,w3,w19,w34],[w444,w647,w3,w27,w19,w34,w309],[w448,w444,w3,w27,w19,w34,w309],[w5,w3,w27,w19,w34,w446,w309],[w443,w5,w3,w27,w19,w34,w309],[w5,w444,w27,w19,w34,w51,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_70 : LevelN true stop_T 6 stop_d_6_70 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 41 [18284514292135753161,18276979021800857569,16137795703096187213,2474229978056997796,11052642256991644891,17424194047822960306,19277]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_71 : List (List Nat) := [[w52,w5,w444,w27,w19,w34,w309],[w5,w444,w3,w19,w34,w419,w309],[w325,w5,w444,w3,w19,w34,w309],[w5,w444,w3,w424,w27,w19,w34],[w5,w444,w3,w424,w19,w34],[w461,w5,w444,w3,w27,w19,w34],[w5,w444,w3,w27,w34,w291,w309],[w284,w5,w444,w3,w27,w34,w309],[w5,w444,w3,w27,w19,w34,w399],[w345,w5,w444,w3,w27,w19,w34],[w5,w385,w3,w27,w388,w34,w309],[w5,w385,w482,w3,w27,w34,w309],[w5,w385,w3,w27,w19,w375,w309],[w5,w385,w483,w3,w27,w19,w309],[w869,w5,w3,w27,w19,w34,w309],[w5,w3,w27,w19,w34,w632,w309],[w5,w385,w27,w19,w34,w51,w309],[w52,w5,w385,w27,w19,w34,w309],[w5,w385,w3,w19,w34,w419,w309],[w325,w5,w385,w3,w19,w34,w309],[w5,w385,w3,w27,w34,w291,w309],[w284,w5,w385,w3,w27,w34,w309],[w5,w0,w3,w489,w388,w34,w309],[w5,w0,w3,w489,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_71 : LevelN true stop_T 6 stop_d_6_71 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 27 [16110982113247748319,5616768681449599668,16131346247501765451,8885027481090110900,17921194675335115999,41689250637]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_72 : List (List Nat) := [[w5,w0,w3,w27,w388,w375,w309],[w5,w0,w483,w3,w27,w388,w309],[w461,w373,w5,w0,w3,w388,w34],[w5,w3,w27,w388,w34,w288,w309],[w445,w5,w3,w27,w388,w34,w309],[w5,w0,w27,w388,w34,w51,w309],[w52,w5,w0,w27,w388,w34,w309],[w5,w0,w3,w388,w34,w419,w309],[w325,w5,w0,w3,w388,w34,w309],[w5,w0,w3,w27,w34,w394,w309],[w339,w5,w0,w3,w27,w34,w309],[w5,w0,w482,w3,w27,w375,w309],[w461,w373,w5,w0,w3,w19,w375],[w5,w3,w27,w19,w375,w446,w309],[w527,w5,w3,w27,w19,w375,w309],[w5,w0,w27,w19,w375,w309,w530],[w490,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w27,w375,w394,w309],[w449,w5,w0,w3,w27,w375,w309],[w373,w633,w5,w0,w3,w19,w34],[w788,w5,w3,w424,w19,w34,w616],[w617,w0,w3,w424,w19,w34,w309],[w425,w5,w0,w3,w27,w19,w34],[w425,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_72 : LevelN true stop_T 6 stop_d_6_72 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 29 [16085937912553321695,5620128258554985652,16085973097042468811,14186188450743320244,12347545319586313648,13593235845749060831,42262374]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_73 : List (List Nat) := [[w5,w3,w424,w19,w34,w288,w616],[w445,w5,w3,w424,w19,w34,w616],[w400,w5,w3,w424,w19,w34,w616],[w478,w5,w0,w424,w19,w34,w616],[w5,w0,w3,w19,w862,w34,w616],[w863,w5,w0,w3,w19,w34,w616],[w425,w5,w0,w3,w424,w19,w34],[w425,w5,w0,w3,w19,w34,w616],[w425,w5,w0,w3,w19,w34],[w5,w0,w3,w424,w34,w291,w616],[w284,w5,w0,w3,w424,w34,w616],[w478,w400,w5,w27,w19,w34,w309],[w5,w0,w3,w413,w34,w309,w616],[w5,w0,w3,w19,w370,w309,w616],[w584,w475,w3,w27,w19,w34,w309],[w461,w372,w584,w0,w3,w19,w34],[w461,w372,w617,w0,w3,w19,w34],[w372,w617,w0,w3,w19,w34,w309],[w461,w372,w5,w475,w3,w19,w34],[w461,w5,w0,w3,w413,w34,w309],[w461,w5,w0,w3,w19,w370,w309],[w461,w425,w5,w0,w3,w19,w34],[w372,w425,w5,w0,w3,w19,w34],[w461,w372,w585,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_73 : LevelN true stop_T 6 stop_d_6_73 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 53 [17565409828031022303,17475338514088938573,16103832089830317133,5618912197668106884,14186211617670487836,11262925170501504505,6656931323764720863,14496459237830184440,10727517472690884085,15874621084535639545,18180467392275186911,17497855769195893983,3164990352073375053,382175]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_74 : List (List Nat) := [[w461,w372,w618,w0,w3,w19,w34],[w461,w372,w5,w444,w3,w19,w34],[w461,w372,w5,w0,w390,w19,w34],[w461,w372,w5,w0,w3,w413,w34],[w461,w372,w5,w0,w3,w466,w34],[w461,w372,w5,w0,w3,w19,w370],[w461,w372,w5,w0,w3,w464,w19],[w461,w372,w5,w3,w19,w34,w288],[w461,w445,w372,w5,w3,w19,w34],[w461,w372,w5,w0,w19,w34,w51],[w461,w52,w372,w5,w0,w19,w34],[w461,w372,w5,w0,w3,w34,w291],[w461,w284,w372,w5,w0,w3,w34],[w585,w444,w3,w27,w19,w34,w309],[w585,w0,w390,w27,w19,w34,w309],[w585,w0,w3,w27,w413,w34,w309],[w585,w0,w3,w27,w19,w370,w309],[w585,w0,w3,w464,w27,w19,w309],[w618,w444,w3,w27,w19,w34,w309],[w618,w0,w390,w27,w19,w34,w309],[w618,w0,w3,w27,w413,w34,w309],[w618,w0,w3,w27,w19,w370,w309],[w5,w444,w390,w27,w19,w34,w309],[w5,w444,w3,w27,w413,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_74 : LevelN true stop_T 6 stop_d_6_74 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 46 [958693689837733087,18002259408498185439,16117624368252546381,17488274359646548436,16113120760035229005,17560032885447981780,17562865227097914445,13640825721766006093,13072768078041433311,6256871408917602134,155366108681439]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_75 : List (List Nat) := [[w5,w444,w3,w466,w27,w34,w309],[w5,w444,w3,w27,w19,w370,w309],[w5,w444,w3,w464,w27,w19,w309],[w5,w0,w390,w27,w413,w34,w309],[w5,w0,w390,w466,w27,w34,w309],[w5,w0,w390,w27,w19,w370,w309],[w5,w0,w390,w464,w27,w19,w309],[w5,w0,w3,w27,w413,w370,w309],[w5,w0,w3,w464,w27,w413,w309],[w5,w3,w27,w413,w34,w288,w309],[w445,w5,w3,w27,w413,w34,w309],[w5,w0,w27,w413,w34,w51,w309],[w52,w5,w0,w27,w413,w34,w309],[w5,w0,w3,w413,w34,w419,w309],[w325,w5,w0,w3,w413,w34,w309],[w5,w0,w3,w27,w34,w467,w309],[w465,w5,w0,w3,w27,w34,w309],[w5,w0,w3,w466,w27,w370,w309],[w5,w3,w27,w19,w370,w446,w309],[w5,w0,w27,w19,w370,w334,w309],[w5,w0,w3,w19,w370,w309,w870],[w5,w0,w3,w27,w370,w467,w309],[w468,w5,w0,w3,w27,w370,w309],[w585,w0,w3,w413,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_75 : LevelN true stop_T 6 stop_d_6_75 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 35 [7843912230124971372,13678803550915612149,1030761179492732405,13822919297896207583,17704183258126634485,16081877029298843213,15433265537717940708,23387]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_76 : List (List Nat) := [[w585,w0,w3,w19,w370,w309],[w618,w0,w444,w3,w19,w34,w309],[w618,w0,w3,w390,w19,w34,w309],[w618,w0,w390,w19,w34,w309],[w618,w0,w3,w413,w34,w309],[w618,w0,w3,w19,w370,w309],[w5,w0,w444,w390,w19,w34,w309],[w5,w0,w444,w3,w413,w34,w309],[w5,w0,w444,w3,w19,w370,w309],[w5,w444,w3,w390,w19,w34,w309],[w5,w444,w390,w19,w34,w309],[w5,w444,w3,w413,w34,w309],[w5,w444,w3,w19,w370,w309],[w372,w448,w444,w3,w19,w34,w309],[w5,w0,w3,w390,w413,w34,w309],[w5,w0,w3,w390,w19,w370,w309],[w5,w0,w390,w19,w370,w309],[w5,w0,w3,w413,w370,w309],[w5,w0,w3,w464,w413,w309],[w5,w0,w3,w413,w34,w288,w309],[w445,w5,w0,w3,w413,w34,w309],[w5,w0,w3,w413,w34,w51,w309],[w52,w5,w0,w3,w413,w34,w309],[w465,w5,w0,w3,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_76 : LevelN true stop_T 6 stop_d_6_76 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 88 [7752237965902228985,10787728358861667734,15020313541326365407,2823186717403701143,6582941377145220601,16110983034821383547,5617780216483395300,13033257127750459214,8277499247762530194,13093570996631614900,2158839085349621244,15825171888455606182,5617613497616550875,411438234113629054]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_77 : List (List Nat) := [[w5,w0,w3,w466,w370,w309],[w5,w0,w3,w19,w370,w446,w309],[w5,w0,w3,w19,w370,w334,w309],[w5,w0,w3,w370,w467,w309],[w468,w5,w0,w3,w370,w309],[w18,w117,w3,w426,w19,w34,w309],[w117,w0,w3,w426,w19,w34,w403],[w323,w117,w3,w19,w34,w309],[w28,w117,w760,w3,w19,w34,w309],[w28,w18,w117,w19,w34,w309,w403],[w313,w356,w117,w3,w19,w34,w309],[w313,w117,w3,w19,w34,w120,w309],[w28,w117,w3,w19,w34,w319,w309],[w318,w28,w117,w3,w19,w34,w309],[w28,w313,w117,w3,w34,w291,w309],[w284,w28,w313,w117,w3,w34,w309],[w28,w313,w117,w3,w19,w34,w399],[w345,w28,w313,w117,w3,w19,w34],[w28,w313,w117,w3,w19,w34,w398],[w320,w28,w313,w117,w3,w19,w34],[w117,w0,w3,w614,w19,w34,w309],[w28,w400,w117,w3,w19,w34,w309],[w611,w117,w0,w3,w19,w34,w309],[w28,w871,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_77 : LevelN true stop_T 6 stop_d_6_77 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 83 [18209596300649246201,16115900350764212163,18209660468974697188,3313723259112618996,4599289833340030135,16492109602563143101,16085047736491986428,1959857410276441572,5616779349923502363,17560085660908707790,5617030737159991117,17644891469115612991,13525986295822545842,7711839176553876978,13862]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_78 : List (List Nat) := [[w28,w117,w475,w3,w19,w34,w309],[w28,w117,w0,w3,w386,w34,w309],[w28,w117,w0,w3,w19,w476,w309],[w28,w872,w0,w3,w19,w34,w309],[w28,w117,w444,w3,w19,w34,w309],[w28,w117,w0,w3,w388,w34,w309],[w28,w117,w0,w3,w19,w375,w309],[w373,w118,w0,w3,w19,w34,w470],[w478,w118,w0,w3,w19,w34,w309],[w345,w118,w0,w3,w19,w34,w470],[w118,w0,w3,w390,w19,w34,w309],[w118,w0,w3,w426,w19,w34,w403],[w373,w118,w0,w3,w426,w19,w34],[w118,w0,w3,w19,w34,w471,w309],[w472,w118,w0,w3,w19,w34,w309],[w118,w0,w3,w426,w34,w291,w309],[w284,w118,w0,w3,w426,w34,w309],[w118,w0,w3,w426,w19,w34,w399],[w345,w118,w0,w3,w426,w19,w34],[w118,w0,w3,w426,w19,w34,w398],[w320,w118,w0,w3,w426,w19,w34],[w313,w356,w118,w3,w19,w34,w309],[w28,w118,w3,w19,w34,w319,w309],[w318,w28,w118,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_78 : LevelN true stop_T 6 stop_d_6_78 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 40 [10572402387603055075,11479104755836992283,17645014614436066923,14937874767226555899,16131698086655614731,859991747044704244,17559822878421021919,8285]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_79 : List (List Nat) := [[w28,w313,w118,w3,w34,w291,w309],[w284,w28,w313,w118,w3,w34,w309],[w28,w313,w118,w3,w19,w34,w399],[w345,w28,w313,w118,w3,w19,w34],[w28,w313,w118,w3,w19,w34,w398],[w320,w28,w313,w118,w3,w19,w34],[w28,w400,w118,w3,w19,w34,w309],[w28,w118,w444,w3,w19,w34,w309],[w28,w118,w0,w3,w388,w34,w309],[w28,w118,w0,w3,w19,w375,w309],[w373,w118,w0,w3,w19,w34,w342],[w345,w118,w0,w3,w19,w34,w342],[w313,w118,w0,w3,w19,w34,w403],[w373,w313,w118,w0,w3,w19,w34],[w313,w118,w0,w3,w19,w34,w399],[w345,w313,w118,w0,w3,w19,w34],[w400,w118,w0,w3,w19,w34,w309],[w118,w0,w444,w3,w19,w34,w309],[w373,w118,w0,w3,w388,w34,w309],[w118,w0,w3,w388,w34,w309],[w373,w118,w0,w3,w19,w375,w309],[w118,w0,w3,w19,w375,w309],[w5,w0,w3,w508,w34,w51,w309],[w52,w5,w0,w3,w508,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_79 : LevelN true stop_T 6 stop_d_6_79 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 59 [16077953966646091563,423072437876237061,4300741900817607459,5791051599329227999,6770887020144625119,3127382844186161792,6771358550943812747,13957703997969522512,423086830400650490,15782265779140976118,13219366575602]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_80 : List (List Nat) := [[w5,w0,w3,w508,w34,w309,w403],[w496,w5,w0,w3,w508,w34,w309],[w640,w5,w0,w3,w34,w309],[w5,w0,w3,w19,w507,w429,w309],[w5,w0,w3,w19,w507,w309,w403],[w496,w5,w0,w3,w19,w507,w309],[w5,w0,w3,w507,w641,w309],[w873,w5,w0,w3,w507,w309],[w5,w0,w3,w426,w19,w34,w403],[w728,w5,w0,w3,w19,w34,w309],[w794,w613,w0,w3,w19,w34,w309],[w794,w5,w475,w3,w19,w34,w309],[w794,w5,w0,w3,w19,w476,w309],[w323,w5,w3,w19,w34,w309,w470],[w28,w5,w760,w3,w19,w34,w470],[w28,w5,w666,w3,w19,w34,w309],[w28,w18,w5,w19,w34,w470,w403],[w28,w5,w0,w3,w388,w34,w470],[w28,w5,w0,w3,w19,w375,w470],[w5,w0,w760,w3,w19,w34,w470],[w5,w0,w666,w3,w19,w34,w309],[w5,w3,w19,w327,w470],[w373,w362,w0,w3,w19,w34,w470],[w373,w5,w0,w3,w388,w34,w470]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_80 : LevelN true stop_T 6 stop_d_6_80 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 120 [6769136399231612361,6560860491018427360,6623488743403416555,17320269902829182811,899313744037895673,17320279836982384095,8866475352902032219,4561105098769108059,17784065558249320941,98507842539757917,8148664897578676747,16100955667707584306,17644869230327173909,5863110957103790936,2196599594345174495,9321878477049896619,6769577033253119979,12362765749194186641]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_81 : List (List Nat) := [[w5,w0,w3,w388,w34,w470],[w373,w5,w0,w3,w19,w375,w470],[w5,w0,w3,w19,w375,w470],[w373,w5,w0,w874,w3,w19,w34],[w323,w5,w3,w426,w19,w34,w309],[w28,w5,w842,w3,w19,w34,w309],[w28,w5,w760,w3,w426,w19,w34],[w28,w18,w5,w390,w19,w34,w309],[w28,w18,w5,w426,w19,w34,w403],[w356,w5,w3,w426,w19,w34,w309],[w28,w5,w0,w3,w426,w388,w34],[w28,w5,w0,w3,w426,w19,w375],[w5,w0,w3,w875,w19,w34,w309],[w5,w0,w3,w426,w19,w34,w762],[w18,w5,w0,w426,w19,w34,w403],[w613,w0,w3,w426,w19,w34,w309],[w5,w475,w3,w426,w19,w34,w309],[w5,w0,w3,w426,w19,w476,w309],[w5,w0,w426,w19,w34,w51,w403],[w52,w5,w0,w426,w19,w34,w403],[w728,w5,w0,w3,w426,w19,w34],[w728,w5,w0,w3,w19,w34,w403],[w5,w0,w3,w426,w34,w291,w403],[w284,w5,w0,w3,w426,w34,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_81 : LevelN true stop_T 6 stop_d_6_81 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 47 [13283519635576250155,17562551600578542266,16136184101453948717,15086488935661148949,18092613086476170207,17644989743755808333,6771075062282968955,18325130794611367905,605]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_82 : List (List Nat) := [[w5,w0,w3,w426,w19,w34,w530],[w644,w5,w0,w3,w426,w19,w34],[w5,w0,w3,w426,w388,w34],[w5,w0,w3,w426,w19,w375],[w28,w313,w5,w760,w3,w19,w34],[w28,w5,w0,w3,w416,w34,w309],[w28,w5,w0,w3,w19,w417,w309],[w28,w18,w5,w19,w34,w342,w403],[w28,w373,w18,w5,w19,w34,w342],[w28,w18,w313,w5,w19,w34,w403],[w28,w18,w5,w444,w19,w34,w309],[w28,w18,w5,w0,w388,w34,w309],[w28,w18,w5,w0,w19,w375,w309],[w323,w5,w0,w19,w34,w309,w762],[w323,w5,w0,w760,w19,w34,w309],[w18,w323,w5,w19,w34,w309,w342],[w28,w18,w5,w19,w34,w762,w342],[w28,w18,w5,w760,w19,w34,w342],[w28,w18,w5,w0,w416,w34,w309],[w28,w18,w5,w0,w19,w417,w309],[w18,w5,w546,w19,w34,w309,w342],[w28,w18,w5,w19,w34,w342,w399],[w345,w28,w18,w5,w19,w34,w342],[w28,w643,w5,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_82 : LevelN true stop_T 6 stop_d_6_82 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 63 [6389474284917429727,6771459281720531803,13699375371348654354,16093074366439433695,2476400366618524897,3460136701076383199,351037082957841631,21941421097218482,5618894048588998111,2729025647097011968,5617437751572822196,587120548234861315,51765137]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_83 : List (List Nat) := [[w28,w323,w5,w19,w34,w309,w403],[w28,w760,w594,w3,w19,w34,w309],[w28,w5,w760,w19,w34,w309,w403],[w28,w5,w760,w3,w416,w34,w309],[w28,w5,w760,w3,w19,w417,w309],[w28,w5,w3,w19,w417,w309],[w28,w5,w415,w19,w34,w309,w403],[w110,w28,w5,w3,w19,w327,w309],[w850,w28,w5,w3,w19,w327,w309],[w28,w5,w3,w19,w85,w327,w309],[w86,w28,w5,w3,w19,w327,w309],[w28,w5,w3,w19,w327,w429,w309],[w432,w28,w5,w3,w19,w327,w309],[w28,w5,w477,w3,w19,w327,w309],[w28,w5,w3,w19,w327,w309,w403],[w496,w28,w5,w3,w19,w327,w309],[w28,w373,w5,w3,w19,w327,w309],[w28,w5,w3,w327,w329,w309],[w421,w28,w5,w3,w327,w309],[w28,w5,w3,w19,w327,w309,w399],[w345,w28,w5,w3,w19,w327,w309],[w318,w28,w5,w3,w19,w327,w309],[w28,w783,w5,w3,w19,w34,w309],[w28,w613,w538,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_83 : LevelN true stop_T 6 stop_d_6_83 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 127 [16086563061092971215,16076484937261119781,13413373091085859109,16085945677954309617,4710195677398937844,16117017331647714783,9291968028498709797,12951831221932781771,2254979239387037939,7268652972085263282,8421515023685123259,16112725314269297522,6771644978884230949,13528455530266615555,4466836218724806331,16937489452246035323,14105871131823815659,13310591781388566003,18354204734622971060,12841415600495130141,6769263325699235699,242]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_84 : List (List Nat) := [[w28,w5,w683,w3,w19,w34,w309],[w28,w362,w538,w3,w19,w34,w309],[w28,w5,w538,w3,w388,w34,w309],[w28,w5,w538,w3,w19,w375,w309],[w28,w5,w0,w3,w388,w34,w342],[w28,w5,w0,w3,w19,w375,w342],[w28,w313,w5,w0,w3,w388,w34],[w28,w313,w5,w0,w3,w19,w375],[w356,w5,w3,w19,w119,w34,w309],[w356,w5,w3,w19,w34,w120,w309],[w28,w5,w3,w19,w34,w843,w309],[w574,w28,w5,w3,w19,w34,w309],[w28,w356,w5,w3,w34,w291,w309],[w284,w28,w356,w5,w3,w34,w309],[w28,w356,w5,w3,w19,w34,w399],[w345,w28,w356,w5,w3,w19,w34],[w28,w356,w5,w3,w19,w34,w398],[w320,w28,w356,w5,w3,w19,w34],[w356,w5,w3,w390,w19,w34,w309],[w372,w356,w5,w3,w19,w34,w309],[w356,w5,w3,w19,w492,w34,w309],[w358,w356,w5,w3,w19,w34,w309],[w356,w5,w3,w19,w34,w319,w309],[w318,w356,w5,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_84 : LevelN true stop_T 6 stop_d_6_84 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 53 [13270704429023269906,16081134323525443060,17560139537086018821,16083020513875550301,18001254908927384596,16087805593059819613,6770658323090765109,3881895474675179315,351161327763709718,16072233496191655411,16937534484027145269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_85 : List (List Nat) := [[w313,w356,w5,w3,w34,w291,w309],[w284,w313,w356,w5,w3,w34,w309],[w313,w356,w5,w3,w19,w34,w399],[w345,w313,w356,w5,w3,w19,w34],[w313,w356,w5,w3,w19,w34,w398],[w320,w313,w356,w5,w3,w19,w34],[w876,w313,w5,w3,w19,w34,w309],[w28,w313,w5,w3,w700,w34,w309],[w28,w788,w5,w390,w19,w34,w309],[w28,w313,w618,w3,w19,w34,w309],[w28,w313,w5,w3,w413,w34,w309],[w28,w313,w5,w3,w19,w370,w309],[w372,w28,w5,w369,w19,w34,w309],[w28,w371,w313,w3,w19,w34,w309],[w28,w313,w5,w477,w19,w34,w403],[w28,w313,w613,w3,w19,w34,w309],[w28,w313,w362,w3,w19,w34,w309],[w28,w313,w5,w3,w388,w34,w309],[w28,w313,w5,w3,w19,w375,w309],[w28,w440,w5,w0,w19,w34,w309],[w28,w588,w5,w3,w19,w34,w309],[w400,w588,w5,w3,w19,w34,w309],[w28,w5,w3,w19,w34,w494,w309],[w495,w28,w5,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_85 : LevelN true stop_T 6 stop_d_6_85 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 53 [16137345238501766623,11771828902562942005,17081931147348144363,5546509830853750059,16111968376342306617,2421006260646130245,17533404450782918930,6769952877058929757,84]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_86 : List (List Nat) := [[w28,w400,w5,w19,w34,w51,w309],[w52,w28,w400,w5,w19,w34,w309],[w28,w400,w5,w3,w34,w291,w309],[w284,w28,w400,w5,w3,w34,w309],[w28,w400,w5,w3,w19,w34,w399],[w345,w28,w400,w5,w3,w19,w34],[w28,w362,w0,w19,w34,w309,w403],[w28,w5,w444,w19,w34,w309,w403],[w28,w5,w0,w19,w375,w309,w403],[w28,w0,w312,w3,w19,w34,w309],[w28,w373,w613,w0,w19,w34,w309],[w28,w475,w861,w3,w19,w34,w309],[w28,w373,w5,w475,w19,w34,w309],[w496,w28,w5,w444,w19,w34,w309],[w496,w28,w5,w0,w19,w375,w309],[w478,w362,w0,w3,w19,w34,w309],[w478,w5,w0,w3,w388,w34,w309],[w478,w5,w0,w3,w19,w375,w309],[w373,w646,w0,w3,w19,w34,w309],[w28,w387,w444,w3,w19,w34,w309],[w28,w387,w0,w3,w388,w34,w309],[w28,w387,w0,w3,w19,w375,w309],[w28,w387,w0,w483,w3,w19,w309],[w28,w362,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_86 : LevelN true stop_T 6 stop_d_6_86 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 63 [3117720139203558203,4259932332484806111,16097094266994907052,9538047067263612741,17817892916768949727,10028221923302540381,17994490611867169720,16119612263196763229,13422379642713406533,16139867228385262418,40005]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_87 : List (List Nat) := [[w28,w362,w385,w3,w19,w34,w309],[w28,w362,w0,w3,w388,w34,w309],[w28,w362,w0,w3,w19,w375,w309],[w28,w877,w0,w3,w19,w34,w309],[w877,w0,w3,w19,w34,w309],[w28,w0,w442,w3,w19,w34,w309],[w28,w5,w444,w3,w388,w34,w309],[w28,w5,w444,w482,w3,w34,w309],[w28,w5,w444,w3,w19,w375,w309],[w28,w5,w444,w483,w3,w19,w309],[w28,w5,w412,w3,w19,w34,w309],[w5,w412,w444,w3,w19,w34,w309],[w5,w444,w3,w19,w34,w120,w309],[w878,w5,w444,w3,w19,w34,w309],[w28,w444,w647,w3,w19,w34,w309],[w28,w448,w444,w3,w19,w34,w309],[w28,w5,w444,w19,w34,w309,w616],[w28,w5,w3,w19,w34,w446,w309],[w443,w28,w5,w3,w19,w34,w309],[w28,w5,w444,w3,w34,w291,w309],[w284,w28,w5,w444,w3,w34,w309],[w28,w5,w444,w3,w19,w34,w399],[w345,w28,w5,w444,w3,w19,w34],[w28,w5,w385,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_87 : LevelN true stop_T 6 stop_d_6_87 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 47 [17418050984311756137,3715954810804347229,16092807442812443419,16455580973805729780,386745818596793845,15815258009666707283,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_88 : List (List Nat) := [[w28,w5,w385,w3,w19,w375,w309],[w28,w5,w0,w3,w388,w375,w309],[w28,w5,w0,w483,w3,w388,w309],[w5,w0,w3,w388,w34,w120,w309],[w878,w5,w0,w3,w388,w34,w309],[w28,w5,w3,w388,w34,w288,w309],[w445,w28,w5,w3,w388,w34,w309],[w28,w5,w0,w3,w34,w394,w309],[w339,w28,w5,w0,w3,w34,w309],[w28,w5,w0,w482,w3,w375,w309],[w5,w0,w3,w19,w375,w488,w309],[w28,w5,w3,w19,w375,w446,w309],[w527,w28,w5,w3,w19,w375,w309],[w28,w5,w0,w3,w375,w394,w309],[w449,w28,w5,w0,w3,w375,w309],[w5,w0,w760,w3,w19,w34,w342],[w652,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w416,w34,w309,w762],[w5,w0,w3,w19,w417,w309,w762],[w313,w5,w879,w0,w3,w19,w34],[w18,w0,w594,w3,w416,w34,w309],[w18,w0,w594,w3,w19,w417,w309],[w18,w5,w0,w3,w416,w34,w342],[w18,w5,w0,w3,w19,w417,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_88 : LevelN true stop_T 6 stop_d_6_88 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 55 [2692578269669347223,12922480634753485611,13094978736237038772,16094645968151902684,4998426819619033941,12334738912789116343,17849400782195384155,1953431885377922397,491202684383]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_89 : List (List Nat) := [[w18,w313,w5,w0,w3,w416,w34],[w18,w313,w5,w0,w3,w19,w417],[w18,w5,w0,w3,w416,w417,w309],[w558,w18,w5,w0,w416,w34,w309],[w5,w0,w3,w19,w417,w309,w651],[w18,w5,w0,w3,w417,w474,w309],[w384,w0,w760,w3,w19,w34,w309],[w0,w760,w594,w3,w19,w34,w342],[w0,w594,w3,w416,w34,w309],[w0,w594,w3,w19,w417,w309],[w653,w0,w444,w3,w19,w34,w309],[w653,w0,w760,w3,w19,w34,w342],[w653,w0,w3,w416,w34,w309],[w653,w0,w3,w19,w417,w309],[w5,w0,w444,w3,w416,w34,w309],[w5,w0,w444,w3,w19,w417,w309],[w539,w5,w0,w3,w416,w34,w309],[w539,w5,w0,w3,w19,w417,w309],[w5,w0,w3,w416,w34,w309,w342],[w5,w0,w3,w19,w417,w309,w342],[w5,w760,w3,w19,w34,w288,w342],[w445,w5,w760,w3,w19,w34,w342],[w5,w0,w760,w3,w416,w34,w342],[w5,w0,w3,w416,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_89 : LevelN true stop_T 6 stop_d_6_89 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 96 [6770375750809957599,2717735318073506421,14507748046011233750,14221799544548843007,10546853310785478137,10763032855255340511,1971263680894861247,16111183006728411931,10055299419162410325,1988650789649602015,6393241594011967262,8140460135372527375,16137908148040047509,6769585198718644325,16275787355650383781,6187788619451215359,5070480400713145855]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_90 : List (List Nat) := [[w655,w5,w0,w760,w3,w34,w342],[w5,w0,w760,w3,w19,w417,w342],[w5,w0,w3,w19,w34,w417,w342],[w5,w0,w3,w19,w417,w342],[w880,w5,w0,w3,w19,w34,w342],[w654,w5,w0,w760,w3,w19,w342],[w652,w5,w0,w760,w3,w19,w34],[w652,w5,w0,w3,w19,w34,w342],[w5,w0,w760,w3,w34,w291,w342],[w284,w5,w0,w760,w3,w34,w342],[w313,w5,w0,w3,w416,w34],[w313,w5,w0,w3,w19,w417],[w5,w0,w3,w416,w34,w309,w403],[w5,w0,w3,w19,w417,w309,w403],[w5,w0,w3,w416,w417,w309],[w654,w5,w0,w3,w416,w309],[w5,w0,w3,w416,w34,w288,w309],[w445,w5,w0,w3,w416,w34,w309],[w359,w5,w0,w3,w34,w309],[w655,w5,w0,w3,w417,w309],[w5,w0,w3,w19,w417,w446,w309],[w881,w5,w0,w3,w19,w417,w309],[w5,w0,w3,w19,w417,w309,w530],[w5,w0,w3,w417,w474,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_90 : LevelN true stop_T 6 stop_d_6_90 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 99 [6772100882396739343,7340592918256017381,16073098542061084146,16095009439617473154,8139805388282131301,9430272186697344479,6582875475036921755,2729119998992014581,2728991493640609691,3917557454000604604,10058901780300692661,12782868569563686367,14106892290095799292,14246123530747272693,4336281324176650467,16076615090658729788,16730304970093361765,13503445152352842975,16201794501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_91 : List (List Nat) := [[w882,w5,w0,w3,w417,w309],[w18,w5,w3,w623,w19,w34,w342],[w18,w5,w3,w348,w19,w34,w342],[w5,w0,w3,w324,w34,w56,w309],[w330,w5,w0,w3,w324,w34,w309],[w18,w5,w2,w3,w324,w34,w309],[w18,w5,w3,w324,w34,w309,w342],[w18,w5,w3,w324,w34,w342],[w18,w5,w0,w324,w34,w51,w309],[w52,w18,w5,w0,w324,w34,w309],[w18,w5,w0,w3,w34,w329,w309],[w326,w18,w5,w0,w3,w34,w309],[w5,w0,w3,w19,w327,w331,w309],[w18,w5,w2,w3,w19,w327,w309],[w18,w5,w3,w19,w327,w309,w342],[w18,w5,w3,w19,w327,w342],[w18,w5,w0,w3,w327,w329,w309],[w421,w18,w5,w0,w3,w327,w309],[w18,w349,w5,w3,w19,w34,w309],[w5,w538,w444,w3,w19,w34,w342],[w18,w349,w5,w3,w19,w34,w342],[w18,w5,w538,w657,w19,w34,w342],[w478,w18,w5,w538,w19,w34,w342],[w18,w5,w390,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_91 : LevelN true stop_T 6 stop_d_6_91 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 110 [5489266980405587516,4748119727274736716,18259246307316265439,3124643124921450269,12877287176724569131,16093278769342087170,8493550706668650869,7448379245346643443,17471116135229781471,17543173797986731869,16099236984330884957,18403361380122883701,16111449509357141789,13748211890924682737,8486855371590124467,8493696173175683927,8493744220788956666,6608854325571051006,3311479704874189535,16129463882096780320,6770165740623229061,1679357805715431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_92 : List (List Nat) := [[w18,w5,w0,w3,w388,w34,w342],[w18,w5,w0,w3,w19,w375,w342],[w478,w588,w5,w0,w19,w34,w309],[w18,w588,w5,w0,w19,w34,w309],[w478,w18,w856,w0,w19,w34,w309],[w478,w18,w658,w0,w19,w34,w309],[w18,w5,w0,w19,w34,w488,w309],[w786,w18,w5,w0,w19,w34,w309],[w478,w18,w5,w19,w34,w288,w309],[w445,w478,w18,w5,w19,w34,w309],[w478,w18,w5,w0,w34,w291,w309],[w284,w478,w18,w5,w0,w34,w309],[w478,w18,w5,w0,w19,w34,w399],[w345,w478,w18,w5,w0,w19,w34],[w539,w18,w5,w390,w19,w34,w309],[w18,w5,w412,w0,w19,w34,w309],[w5,w412,w0,w390,w19,w34,w309],[w5,w0,w390,w19,w34,w56,w309],[w330,w5,w0,w390,w19,w34,w309],[w18,w5,w2,w390,w19,w34,w309],[w18,w13,w5,w390,w19,w34,w309],[w18,w5,w390,w19,w34,w309,w616],[w18,w5,w0,w19,w34,w334,w309],[w335,w18,w5,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_92 : LevelN true stop_T 6 stop_d_6_92 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 27 [17403561742460659167,16084709361068222557,3311418821051282309,17676679079891689280,5724125661021300829,18015207016929224670,38383929499023453]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_93 : List (List Nat) := [[w18,w5,w0,w390,w34,w291,w309],[w284,w18,w5,w0,w390,w34,w309],[w18,w5,w0,w390,w19,w34,w399],[w345,w18,w5,w0,w390,w19,w34],[w18,w313,w5,w0,w19,w315,w309],[w18,w313,w5,w0,w3,w388,w34],[w18,w313,w5,w0,w3,w19,w375],[w5,w0,w3,w591,w34,w309,w403],[w5,w0,w3,w19,w406,w309,w403],[w18,w5,w0,w19,w375,w309,w403],[w414,w387,w0,w3,w19,w34,w309],[w414,w5,w0,w3,w388,w34,w309],[w414,w5,w0,w3,w19,w375,w309],[w18,w387,w0,w3,w388,w34,w309],[w18,w387,w0,w3,w19,w375,w309],[w18,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w660,w309],[w18,w5,w0,w19,w375,w309,w530],[w18,w5,w0,w3,w375,w394,w309],[w0,w360,w348,w19,w34,w51,w309],[w52,w0,w360,w348,w19,w34,w309],[w0,w360,w3,w19,w34,w429,w309],[w430,w0,w360,w3,w19,w34,w309],[w0,w360,w3,w348,w34,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_93 : LevelN true stop_T 6 stop_d_6_93 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 29 [3314173754182730463,17852233935967608784,12806676804460011403,412508035762118129,18196195852404032991,18214912023469217885]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_94 : List (List Nat) := [[w284,w0,w360,w3,w348,w34,w309],[w0,w360,w3,w19,w34,w661,w309],[w432,w0,w360,w3,w19,w34,w309],[w662,w0,w360,w19,w34,w51,w309],[w52,w662,w0,w360,w19,w34,w309],[w662,w0,w360,w3,w34,w291,w309],[w284,w662,w0,w360,w3,w34,w309],[w0,w360,w3,w324,w34,w51,w309],[w52,w0,w360,w3,w324,w34,w309],[w0,w360,w3,w34,w329,w309],[w326,w0,w360,w3,w34,w309],[w0,w360,w3,w19,w327,w429,w309],[w432,w0,w360,w3,w19,w327,w309],[w0,w360,w3,w327,w329,w309],[w421,w0,w360,w3,w327,w309],[w597,w0,w348,w19,w34,w51,w309],[w52,w597,w0,w348,w19,w34,w309],[w597,w0,w3,w19,w34,w429,w309],[w430,w597,w0,w3,w19,w34,w309],[w597,w0,w3,w348,w34,w291,w309],[w284,w597,w0,w3,w348,w34,w309],[w597,w0,w3,w324,w34,w51,w309],[w52,w597,w0,w3,w324,w34,w309],[w597,w0,w3,w324,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_94 : LevelN true stop_T 6 stop_d_6_94 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 130 [9646666825085978079,13199770099574583054,13800682837800148466,6772489356099911618,12868437573279014665,16999832945654482894,13237686449758735963,14247050288357754293,5620139102751864240,14636236905418320820,6772487731648257883,13742505336946155321,16999932242077596603,13237686462643637851,14247050288357754293,5620139102817924528,2187601464322419700,6769110032004897739,17840411142539128665,824986348751378781,16126133927495046623,178581]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_95 : List (List Nat) := [[w496,w597,w0,w3,w324,w34,w309],[w597,w0,w3,w34,w329,w309],[w326,w597,w0,w3,w34,w309],[w597,w3,w19,w327,w309,w342],[w597,w0,w3,w19,w327,w429,w309],[w432,w597,w0,w3,w19,w327,w309],[w597,w0,w3,w19,w327,w309,w403],[w496,w597,w0,w3,w19,w327,w309],[w597,w0,w3,w327,w329,w309],[w421,w597,w0,w3,w327,w309],[w597,w0,w3,w390,w19,w34,w309],[w597,w313,w0,w3,w19,w34,w403],[w597,w349,w3,w19,w34,w309],[w478,w597,w538,w3,w19,w34,w309],[w597,w783,w0,w3,w19,w34,w309],[w597,w0,w683,w3,w19,w34,w309],[w597,w538,w475,w3,w19,w34,w309],[w597,w538,w0,w3,w19,w476,w309],[w373,w597,w0,w3,w19,w34,w342],[w478,w597,w0,w3,w19,w34,w309],[w597,w400,w0,w3,w19,w34,w309],[w883,w0,w3,w19,w34,w309],[w597,w0,w444,w3,w19,w34,w309],[w597,w0,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_95 : LevelN true stop_T 6 stop_d_6_95 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 166 [6769129801507534281,1075090286363499449,13094134233693544283,13525911419114012869,13096104627353337022,4277112985382925758,13099104292457255861,6772734203051135923,18359209426385940713,6560159095942347101,16135249282331261755,8888799278688809812,890441600819026779,5498028643083598683,13308452536004662495,2500538296500073912,2768341771814373691,16078425758819993522,6769503947728272021,11952308978645412793,12805623467859402225,10055178058441734321,392374101471]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_96 : List (List Nat) := [[w597,w0,w3,w19,w375,w309],[w5,w3,w489,w19,w327,w309],[w539,w5,w3,w19,w327,w429,w309],[w539,w432,w5,w3,w19,w327,w309],[w5,w0,w348,w324,w34,w51,w309],[w52,w5,w0,w348,w324,w34,w309],[w5,w0,w3,w324,w34,w429,w309],[w430,w5,w0,w3,w324,w34,w309],[w5,w0,w3,w348,w34,w329,w309],[w326,w5,w0,w3,w348,w34,w309],[w5,w3,w348,w19,w327,w309,w342],[w5,w0,w3,w348,w327,w329,w309],[w421,w5,w0,w3,w348,w327,w309],[w5,w0,w390,w348,w19,w34,w309],[w5,w369,w0,w348,w19,w34,w309],[w313,w5,w3,w348,w19,w34,w342],[w313,w5,w0,w390,w348,w19,w34],[w313,w5,w369,w0,w348,w19,w34],[w313,w5,w0,w683,w3,w19,w34],[w313,w5,w0,w348,w19,w34,w51],[w52,w313,w5,w0,w348,w19,w34],[w313,w5,w0,w3,w19,w34,w429],[w430,w313,w5,w0,w3,w19,w34],[w313,w5,w0,w3,w348,w34,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_96 : LevelN true stop_T 6 stop_d_6_96 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 73 [4274661373979081499,12819215118732319515,11952285940614585852,18211290029573930164,12373627494484114013,17688553817821798347,16986340147932269149,2300155973088951919,6771083986316473778,8033097536136495274,18040855670694764031,1127553410698098143]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_97 : List (List Nat) := [[w284,w313,w5,w0,w3,w348,w34],[w349,w5,w3,w348,w19,w34,w309],[w478,w5,w538,w348,w19,w34,w309],[w664,w5,w538,w3,w19,w34,w309],[w5,w0,w3,w348,w884,w34,w309],[w5,w0,w3,w348,w593,w19,w34],[w5,w0,w477,w348,w19,w34,w342],[w373,w5,w0,w348,w19,w34,w342],[w5,w0,w657,w348,w19,w34,w309],[w478,w5,w0,w348,w19,w34,w309],[w664,w5,w0,w3,w19,w34,w309],[w5,w3,w348,w19,w34,w288,w342],[w5,w0,w348,w19,w85,w34,w342],[w86,w5,w0,w348,w19,w34,w342],[w5,w0,w348,w19,w34,w51,w342],[w52,w5,w0,w348,w19,w34,w342],[w5,w0,w657,w348,w19,w34,w342],[w478,w5,w0,w348,w19,w34,w342],[w5,w0,w3,w19,w34,w429,w342],[w430,w5,w0,w3,w19,w34,w342],[w5,w0,w3,w836,w19,w34,w342],[w664,w5,w0,w3,w19,w34,w342],[w5,w0,w3,w348,w34,w291,w342],[w284,w5,w0,w3,w348,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_97 : LevelN true stop_T 6 stop_d_6_97 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 41 [11952365443374556639,3415919979954828328,3211614872237989367,16101694538134713963,6769954636051641781,13105364268578365307,9532913005821812548,6583691645185144287,804735464927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_98 : List (List Nat) := [[w728,w5,w0,w348,w19,w34,w309],[w613,w0,w3,w348,w19,w34,w309],[w5,w475,w3,w348,w19,w34,w309],[w5,w0,w3,w348,w386,w34,w309],[w5,w0,w3,w348,w19,w476,w309],[w496,w373,w5,w0,w348,w19,w34],[w362,w0,w3,w348,w19,w34,w309],[w5,w444,w3,w348,w19,w34,w309],[w5,w0,w3,w348,w388,w34,w309],[w5,w0,w3,w348,w19,w375,w309],[w362,w0,w348,w19,w34,w309],[w5,w0,w348,w19,w375,w309],[w618,w0,w3,w348,w19,w34,w309],[w5,w0,w3,w348,w413,w34,w309],[w5,w0,w3,w348,w19,w370,w309],[w5,w0,w3,w324,w34,w661,w309],[w432,w5,w0,w3,w324,w34,w309],[w662,w5,w3,w324,w34,w309,w342],[w662,w5,w0,w324,w34,w51,w309],[w52,w662,w5,w0,w324,w34,w309],[w662,w5,w0,w3,w34,w329,w309],[w326,w662,w5,w0,w3,w34,w309],[w662,w5,w3,w19,w327,w309,w342],[w662,w5,w0,w3,w327,w329,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_98 : LevelN true stop_T 6 stop_d_6_98 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 63 [11880240390120274207,13092567866190157750,13094063270723166101,16959989608271969461,16125996488428576245,16117024473658425797,12329833228486229429,3196991397109817259,8019888344301172597,25873412810866366]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_99 : List (List Nat) := [[w421,w662,w5,w0,w3,w327,w309],[w662,w5,w0,w390,w19,w34,w309],[w5,w538,w666,w3,w19,w34,w309],[w662,w349,w5,w3,w19,w34,w309],[w478,w662,w5,w538,w19,w34,w309],[w478,w662,w5,w0,w19,w34,w309],[w662,w5,w0,w19,w375,w309],[w5,w0,w3,w324,w327,w429,w309],[w432,w5,w0,w3,w324,w327,w309],[w5,w0,w3,w324,w327,w309,w403],[w496,w5,w0,w3,w324,w327,w309],[w5,w0,w3,w390,w324,w34,w309],[w5,w369,w0,w3,w324,w34,w309],[w313,w5,w3,w324,w34,w342],[w313,w5,w0,w3,w324,w34,w403],[w496,w313,w5,w0,w3,w324,w34],[w313,w5,w0,w3,w390,w324,w34],[w313,w5,w369,w0,w3,w324,w34],[w313,w5,w0,w3,w324,w34,w51],[w52,w313,w5,w0,w3,w324,w34],[w313,w5,w0,w3,w34,w329],[w326,w313,w5,w0,w3,w34],[w349,w5,w3,w324,w34,w309],[w478,w5,w538,w3,w324,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_99 : LevelN true stop_T 6 stop_d_6_99 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 164 [5470689698911007263,17601129334479647257,1390589673643924573,13257669064743548842,14258283496086095327,11267426583201996279,17351727892684380507,14258329684795960413,13454657568740913851,12370205505470824458,8865230160320333867,3809925119066103564,18013375936763654285,16094472390461337721,204314675339116084,13093576802693406667,16934746255336914619,14247902362205279711,13094984156167450848,18209670394762148789,15411136900243330125,12370127223380947635,17487753734002489477,54859336797]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_100 : List (List Nat) := [[w783,w5,w0,w3,w324,w34,w309],[w613,w538,w0,w3,w324,w34,w309],[w5,w0,w683,w3,w324,w34,w309],[w5,w538,w475,w3,w324,w34,w309],[w5,w538,w0,w3,w324,w476,w309],[w5,w0,w477,w3,w324,w34,w342],[w373,w5,w0,w3,w324,w34,w342],[w5,w0,w657,w3,w324,w34,w309],[w478,w5,w0,w3,w324,w34,w309],[w5,w3,w324,w34,w288,w342],[w5,w0,w3,w324,w34,w51,w342],[w52,w5,w0,w3,w324,w34,w342],[w5,w0,w657,w3,w324,w34,w342],[w478,w5,w0,w3,w324,w34,w342],[w5,w0,w3,w34,w329,w342],[w326,w5,w0,w3,w34,w342],[w885,w0,w3,w324,w34,w309],[w5,w0,w3,w324,w886,w309],[w887,w5,w0,w3,w324,w34],[w5,w0,w3,w439,w324,w34,w309],[w5,w0,w477,w3,w324,w34,w403],[w400,w5,w0,w3,w324,w34,w309],[w613,w0,w3,w324,w34,w309],[w5,w0,w475,w3,w324,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_100 : LevelN true stop_T 6 stop_d_6_100 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 188 [8961591698650770176,13296247547825086379,6769667441000576717,13231482849598122921,16117147618894241266,16090620340667649733,3099236008589197685,13454992919784785244,13173006556320363186,38400847237925562,15411079734400851627,7849929585236238085,196423213450655279,6771960144185482741,13602523815873785879,13147659942349700795,12370136236280885738,913011420380728844,7132222686204259275,7880730619996921835,13390854995463351211,14249917822803495610,12737621260274365664,10432952798710092980,12707288270212107276,6633287141474262514,12820267946819631147,34331546929933810]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_101 : List (List Nat) := [[w5,w475,w3,w324,w34,w309],[w5,w0,w3,w324,w476,w309],[w496,w373,w5,w0,w3,w324,w34],[w362,w0,w3,w324,w34,w309],[w5,w0,w444,w3,w324,w34,w309],[w5,w444,w3,w324,w34,w309],[w5,w0,w3,w324,w375,w309],[w5,w0,w3,w390,w19,w327,w309],[w5,w369,w0,w3,w19,w327,w309],[w313,w5,w3,w19,w327,w342],[w313,w5,w0,w3,w19,w327,w403],[w496,w313,w5,w0,w3,w19,w327],[w313,w5,w0,w3,w390,w19,w327],[w313,w5,w369,w0,w3,w19,w327],[w313,w5,w0,w3,w19,w327,w429],[w432,w313,w5,w0,w3,w19,w327],[w349,w5,w3,w19,w327,w309],[w478,w5,w538,w3,w19,w327,w309],[w533,w5,w0,w3,w327,w429,w309],[w5,w538,w0,w3,w429,w329,w309],[w432,w533,w5,w0,w3,w327,w309],[w783,w5,w0,w3,w19,w327,w309],[w613,w538,w0,w3,w19,w327,w309],[w5,w0,w683,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_101 : LevelN true stop_T 6 stop_d_6_101 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 153 [17882530492958314027,16081135649098168441,6771930318231275154,17104093830800859069,6581120111762008363,8493608764030450011,17491934632215752785,13093581317433792349,13455270835555199319,17022199728833532869,1035247765056630905,8623173989725190971,17793941686978476288,8876135239863105371,12948030476785774348,13091974724785692147,4254113701237224378,13026063282614343135,15662942904094799866,5404916669765445087,16101422840522213323,4268038460683237317,48905579857900]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_102 : List (List Nat) := [[w5,w538,w475,w3,w19,w327,w309],[w5,w538,w0,w3,w19,w437,w309],[w5,w0,w3,w888,w19,w327,w309],[w889,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w601,w327,w309],[w849,w5,w0,w3,w19,w429,w309],[w5,w0,w3,w19,w327,w602],[w850,w5,w0,w3,w19,w327,w342],[w850,w5,w0,w3,w19,w429,w309],[w5,w0,w477,w3,w19,w327,w342],[w373,w5,w0,w3,w19,w327,w342],[w5,w0,w657,w3,w19,w327,w309],[w478,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w327,w329,w309,w342],[w318,w5,w0,w3,w19,w327,w342],[w680,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w19,w85,w327,w342],[w86,w5,w0,w3,w19,w327,w342],[w5,w0,w3,w19,w327,w429,w342],[w432,w5,w0,w3,w19,w327,w342],[w5,w0,w657,w3,w19,w327,w342],[w478,w5,w0,w3,w19,w327,w342],[w680,w5,w0,w3,w19,w327,w342],[w5,w3,w19,w327,w429,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_102 : LevelN true stop_T 6 stop_d_6_102 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 136 [13314293561619242811,13386351142340868986,585195409232588666,16999887839574084411,6769162847343895775,795918103598619486,10646168205513844191,16132560123735266796,14247108693144065765,265906668472419764,5709295894607936695,969927097322812678,17022199576074244011,13133868468471574608,13203155361926986427,12731216524507810746,8205282225285049851,16091427061107908354,969927303481245301,16564085184567566139,1884]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_103 : List (List Nat) := [[w432,w5,w3,w19,w327,w309,w342],[w5,w477,w3,w19,w327,w342],[w478,w5,w3,w19,w327,w309],[w318,w5,w3,w19,w327,w342],[w607,w0,w3,w19,w327,w309],[w5,w0,w3,w609,w327,w309],[w5,w0,w852,w3,w19,w429,w309],[w432,w5,w0,w3,w19,w429,w309],[w5,w0,w3,w19,w429,w329,w309],[w5,w0,w3,w327,w429,w329,w309],[w5,w0,w3,w429,w329,w309],[w421,w5,w0,w3,w327,w429,w309],[w854,w5,w0,w3,w19,w429,w309],[w318,w5,w0,w3,w19,w429,w309],[w432,w5,w336,w3,w19,w327,w309],[w432,w5,w890,w3,w19,w327,w309],[w432,w853,w5,w0,w3,w19,w309],[w432,w5,w0,w3,w327,w329,w309],[w432,w421,w5,w0,w3,w327,w309],[w5,w0,w3,w610,w327,w309],[w853,w5,w0,w3,w329,w309],[w5,w0,w3,w439,w19,w327,w309],[w5,w3,w439,w19,w327,w309],[w5,w0,w477,w3,w19,w327,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_103 : LevelN true stop_T 6 stop_d_6_103 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 159 [12355409231034054517,16410806840127216555,16563973351546969585,12948103939654661054,17822848992593436499,16999746346440969821,16554878988026076107,6578452059914198512,16999887839569840971,6769162847344420063,14675730675882744623,285379545940489695,3311760611183502047,1031875950596513554,9174101532390395563,13267405546025088187,13021021287048240636,13095547974570696188,13541122638833459700,13453869182489717739,13455265526730962933,10643044204783050430,16100596521692241413,1781]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_104 : List (List Nat) := [[w400,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w327,w329,w309,w403],[w891,w5,w0,w3,w19,w327,w309],[w613,w0,w3,w19,w327,w309],[w5,w0,w475,w3,w19,w327,w309],[w5,w475,w3,w19,w327,w309],[w5,w0,w3,w386,w327,w309],[w5,w0,w3,w19,w327,w437,w309],[w5,w0,w3,w19,w437,w309],[w496,w373,w5,w0,w3,w19,w327],[w496,w5,w0,w3,w327,w329,w309],[w362,w0,w3,w19,w327,w309],[w5,w0,w444,w3,w19,w327,w309],[w5,w444,w3,w19,w327,w309],[w5,w0,w3,w388,w327,w309],[w5,w0,w3,w620,w19,w327,w309],[w5,w0,w621,w3,w19,w327,w309],[w5,w538,w0,w3,w19,w315,w309],[w5,w369,w538,w3,w19,w34,w342],[w478,w313,w5,w538,w3,w19,w34],[w313,w613,w538,w0,w3,w19,w34],[w313,w5,w538,w0,w3,w19,w476],[w371,w313,w538,w0,w3,w19,w34],[w313,w5,w538,w0,w3,w19,w315]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_104 : LevelN true stop_T 6 stop_d_6_104 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 174 [12947983871122029319,8421515196513706938,16077391009024204273,17022228001241872373,8071498323326810887,4286511208353193463,17815021297834897639,11736164761651097437,13789458486795678643,14942367109059305387,16978392439773444923,16842145355829802463,16069791199902277312,6582920406325508325,6734535023502437881,17830804213399786416,6322198316473964381,16093417526786912489,10412169367142117685,1107305536871197755,6770017851684662139,17717010625996911018,16121864055737414703,14258157604469604581,17797880340075666941,6769242696172560226,1112122330288873471]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_105 : List (List Nat) := [[w5,w0,w3,w667,w19,w34,w309],[w349,w5,w0,w477,w3,w19,w34],[w373,w349,w5,w0,w3,w19,w34],[w362,w538,w0,w3,w19,w34,w342],[w5,w538,w0,w3,w388,w34,w342],[w5,w538,w0,w3,w19,w375,w342],[w5,w0,w3,w667,w19,w34,w342],[w349,w5,w0,w657,w3,w19,w34],[w478,w349,w5,w0,w3,w19,w34],[w892,w349,w5,w0,w3,w19,w34],[w349,w893,w5,w0,w3,w19,w34],[w894,w349,w5,w0,w3,w19,w34],[w349,w5,w0,w3,w667,w19,w34],[w664,w349,w5,w0,w3,w19,w34],[w349,w5,w895,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w896,w34],[w897,w349,w5,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w34,w898],[w680,w349,w5,w0,w3,w19,w34],[w349,w5,w3,w19,w34,w288],[w349,w5,w0,w3,w19,w85,w34],[w86,w349,w5,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w34,w51],[w52,w349,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_105 : LevelN true stop_T 6 stop_d_6_105 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 56 [9646429399069371888,16111381848626589168,7924336291596857781,16117099874647747328,13105258493822349574,16077852898253142706,4642633156310987526,495202917180016095,5224296477371064198,18016333031596951263,51654930541]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_106 : List (List Nat) := [[w349,w5,w0,w3,w34,w291],[w284,w349,w5,w0,w3,w34],[w658,w538,w0,w3,w19,w34,w342],[w5,w538,w3,w667,w19,w34,w309],[w894,w349,w5,w3,w19,w34,w309],[w349,w5,w3,w667,w19,w34,w309],[w664,w349,w5,w3,w19,w34,w309],[w349,w5,w895,w3,w19,w34,w309],[w478,w5,w538,w477,w3,w19,w34],[w478,w658,w538,w3,w19,w34,w309],[w652,w5,w3,w439,w19,w34,w309],[w440,w5,w538,w0,w3,w19,w34],[w682,w0,w683,w3,w19,w34,w309],[w5,w0,w683,w3,w491,w34,w309],[w5,w0,w683,w3,w19,w437,w309],[w373,w5,w0,w683,w3,w19,w34],[w668,w538,w475,w3,w19,w34,w309],[w373,w5,w538,w475,w3,w19,w34],[w496,w5,w538,w444,w3,w19,w34],[w0,w899,w3,w19,w34,w309],[w448,w538,w444,w3,w19,w34,w309],[w857,w5,w444,w3,w19,w34,w309],[w373,w5,w0,w390,w19,w34,w342],[w5,w0,w657,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_106 : LevelN true stop_T 6 stop_d_6_106 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 107 [8424118372445711163,9129561615309499895,6771672685526572830,495323794883600283,4738418331199757811,17593277232271006757,495149556185624157,17923585405913867055,16090336871584329565,1648155310393700374,16100393815880993457,2408848518162329878,17716927620143261617,18290771685364801976,15411080151292649837,1648136436765908478,7923484714245414691,65]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_107 : List (List Nat) := [[w478,w5,w0,w390,w19,w34,w309],[w5,w0,w3,w701,w34,w309,w342],[w5,w0,w3,w19,w315,w309,w342],[w373,w5,w369,w0,w19,w34,w342],[w478,w5,w369,w0,w19,w34,w309],[w313,w5,w0,w3,w388,w34,w342],[w313,w5,w0,w3,w19,w375,w342],[w313,w5,w0,w481,w3,w19,w34],[w478,w313,w5,w390,w19,w34,w309],[w313,w5,w3,w19,w315,w309,w342],[w478,w313,w5,w369,w19,w34,w309],[w313,w5,w3,w388,w34,w342],[w313,w5,w3,w19,w375,w342],[w478,w313,w658,w3,w19,w34,w309],[w5,w0,w477,w3,w388,w34,w342],[w5,w0,w477,w3,w19,w375,w342],[w784,w900,w0,w3,w19,w34,w309],[w5,w3,w19,w540,w342],[w362,w0,w3,w388,w34,w309,w342],[w362,w0,w3,w19,w375,w309,w342],[w362,w0,w481,w3,w19,w34,w309],[w0,w442,w3,w19,w34,w309,w342],[w373,w362,w0,w3,w19,w34,w342],[w5,w0,w3,w388,w375,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_107 : LevelN true stop_T 6 stop_d_6_107 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 56 [2033322452480869757,9003846704909120180,6772467018515013435,6537740508900475391,16911552879979603726,9130791918185086641,11048373691424353054,45926516466]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_108 : List (List Nat) := [[w5,w0,w481,w3,w388,w34,w309],[w5,w0,w481,w3,w19,w375,w309],[w5,w0,w3,w375,w394,w309,w342],[w901,w5,w0,w3,w19,w375,w342],[w902,w5,w0,w3,w19,w375,w309],[w373,w5,w0,w481,w3,w19,w34],[w373,w5,w0,w3,w685,w34,w342],[w373,w5,w0,w3,w19,w686,w342],[w373,w5,w0,w3,w687,w19,w34],[w903,w5,w0,w3,w388,w34,w342],[w903,w5,w0,w3,w19,w375,w342],[w373,w387,w0,w3,w388,w34,w342],[w387,w0,w3,w388,w34,w342],[w373,w387,w0,w3,w19,w375,w342],[w387,w0,w3,w19,w375,w342],[w373,w387,w0,w481,w3,w19,w34],[w387,w0,w481,w3,w19,w34],[w373,w384,w0,w3,w19,w34,w342],[w362,w5,w0,w3,w388,w34,w342],[w362,w5,w0,w3,w19,w375,w342],[w794,w362,w0,w3,w19,w34,w342],[w362,w385,w0,w3,w19,w34,w342],[w373,w362,w0,w3,w388,w34,w342],[w362,w0,w3,w19,w388,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_108 : LevelN true stop_T 6 stop_d_6_108 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 73 [1648179661650966405,8052838519316280250,7922871262654852592,1648043668426173345,1126179281029538045,17559939159275023194,2801022969858478445,7057464830740609872,12837193154233596731,17994610271002473395,16078534497877877101,7923000384517173685,2801005130381390418,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_109 : List (List Nat) := [[w362,w0,w3,w388,w34,w342],[w790,w362,w0,w3,w19,w34,w342],[w373,w362,w0,w482,w3,w34,w342],[w373,w362,w0,w3,w19,w375,w342],[w362,w0,w3,w19,w34,w375,w342],[w362,w0,w3,w19,w375,w342],[w791,w362,w0,w3,w19,w34,w342],[w373,w362,w0,w483,w3,w19,w342],[w373,w362,w0,w481,w3,w19,w34],[w362,w0,w481,w3,w19,w34,w342],[w373,w0,w442,w3,w19,w34,w342],[w373,w362,w3,w19,w34,w288,w342],[w445,w373,w362,w3,w19,w34,w342],[w373,w362,w0,w3,w34,w291,w342],[w284,w373,w362,w0,w3,w34,w342],[w373,w689,w0,w3,w19,w34,w342],[w373,w5,w0,w3,w508,w34,w342],[w373,w5,w0,w3,w19,w507,w342],[w373,w5,w0,w3,w688,w19,w34],[w794,w5,w444,w3,w19,w34,w342],[w794,w5,w0,w3,w388,w34,w342],[w794,w5,w0,w3,w19,w375,w342],[w5,w0,w444,w3,w388,w34,w342],[w5,w0,w444,w3,w19,w375,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_109 : LevelN true stop_T 6 stop_d_6_109 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 87 [17953282684704270047,14010130160193741421,17487600302657924907,7925815134431994477,2800978856150228978,17561039847272181243,2821187506227065709,3954022406584167925,17563799813444465586,1400041897830883949,3953926566462564063,7922718911301381621,7923000386287009907,7923281861255676035,16984039500696444819,17885728657007982303,7924845741588845421,12334055316548172707,17561077759277217503,363309]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_110 : List (List Nat) := [[w5,w0,w444,w481,w3,w19,w34],[w373,w618,w0,w3,w19,w34,w342],[w373,w5,w0,w3,w413,w34,w342],[w373,w5,w0,w3,w19,w370,w342],[w372,w5,w385,w3,w19,w34,w342],[w372,w5,w0,w3,w388,w34,w342],[w372,w5,w0,w3,w19,w375,w342],[w372,w5,w0,w481,w3,w19,w34],[w5,w385,w0,w3,w388,w34,w342],[w5,w385,w0,w3,w19,w375,w342],[w373,w690,w0,w3,w19,w34,w342],[w373,w5,w0,w3,w388,w375,w342],[w5,w0,w3,w388,w34,w375,w342],[w791,w5,w0,w3,w388,w34,w342],[w373,w5,w0,w483,w3,w388,w342],[w5,w0,w483,w3,w388,w342],[w373,w5,w0,w481,w3,w388,w34],[w5,w0,w481,w3,w388,w34,w342],[w373,w5,w3,w388,w34,w288,w342],[w445,w373,w5,w3,w388,w34,w342],[w373,w5,w0,w3,w34,w394,w342],[w339,w373,w5,w0,w3,w34,w342],[w904,w5,w0,w3,w388,w34,w342],[w5,w486,w0,w3,w388,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_110 : LevelN true stop_T 6 stop_d_6_110 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 75 [17540955635314814450,2625019444518481400,1472113264367463927,12332102560649764651,5106872443133681467,5419077140738914992,3777950240841003957,16072973036113118943,5106848517585761606,12889197641927205111,18018717454160280249,2801134481449128557,12857207456418524666,7236717420145080491,16110622656252272555,1895283378]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_111 : List (List Nat) := [[w487,w5,w0,w3,w388,w34,w342],[w5,w0,w3,w388,w34,w288,w342],[w5,w3,w388,w34,w288,w342],[w445,w5,w0,w3,w388,w34,w342],[w445,w5,w3,w388,w34,w342],[w5,w0,w3,w388,w34,w51,w342],[w52,w5,w0,w3,w388,w34,w342],[w5,w0,w657,w3,w388,w34,w342],[w478,w5,w0,w3,w388,w34,w342],[w5,w0,w3,w34,w394,w342],[w339,w5,w0,w3,w388,w34,w342],[w339,w5,w0,w3,w34,w342],[w5,w0,w3,w19,w388,w375,w342],[w790,w5,w0,w3,w19,w375,w342],[w373,w5,w0,w482,w3,w375,w342],[w5,w0,w482,w3,w375,w342],[w373,w5,w0,w481,w3,w19,w375],[w5,w0,w481,w3,w19,w375,w342],[w373,w5,w0,w3,w375,w394,w342],[w449,w373,w5,w0,w3,w375,w342],[w905,w5,w0,w3,w19,w375,w342],[w906,w5,w0,w3,w19,w375,w342],[w5,w0,w3,w19,w125,w375,w342],[w126,w5,w0,w3,w19,w375,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_111 : LevelN true stop_T 6 stop_d_6_111 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 103 [7925406117813531359,5106989493828116388,5106989431327353532,16080980617003399870,7925687592789851974,5106806472366336932,12370157800237939386,12850703869880846047,12388045752032914930,18066947841828019115,1140657501828492144,12353643531345132215,7924663725639727631,13094984192928754612,16085639245639580346,18067921495920391766,8705192733687603041,2266838868947969759,17562838668905609910,16119911363209303405,768785]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_112 : List (List Nat) := [[w5,w796,w0,w3,w19,w375,w342],[w5,w0,w3,w19,w375,w446,w342],[w527,w5,w0,w3,w19,w375,w342],[w528,w5,w0,w3,w19,w375,w342],[w5,w0,w3,w19,w85,w375,w342],[w86,w5,w0,w3,w19,w375,w342],[w5,w0,w657,w3,w19,w375,w342],[w478,w5,w0,w3,w19,w375,w342],[w5,w0,w3,w19,w375,w394,w342],[w797,w5,w0,w3,w19,w375,w342],[w902,w5,w0,w3,w19,w375,w342],[w373,w5,w0,w482,w481,w3,w34],[w373,w5,w0,w483,w481,w3,w19],[w373,w5,w481,w3,w19,w34,w288],[w445,w373,w5,w481,w3,w19,w34],[w373,w5,w0,w481,w3,w34,w291],[w284,w373,w5,w0,w481,w3,w34],[w478,w5,w0,w481,w3,w19,w34],[w373,w658,w0,w3,w19,w34,w342],[w478,w658,w0,w3,w19,w34,w309],[w478,w5,w0,w3,w19,w907,w309],[w478,w384,w0,w3,w19,w34,w309],[w658,w0,w444,w3,w19,w34,w309],[w372,w658,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_112 : LevelN true stop_T 6 stop_d_6_112 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 37 [7924036737743380283,17322778960896932837,7922870125360518765,17357483253961567014,6731111995428255085,14251598923349263839,188116468]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_113 : List (List Nat) := [[w658,w0,w3,w19,w34,w488,w309],[w786,w658,w0,w3,w19,w34,w309],[w478,w0,w442,w3,w19,w34,w309],[w478,w658,w3,w19,w34,w288,w309],[w445,w478,w658,w3,w19,w34,w309],[w478,w658,w0,w3,w34,w291,w309],[w284,w478,w658,w0,w3,w34,w309],[w478,w658,w0,w3,w19,w34,w399],[w345,w478,w658,w0,w3,w19,w34],[w478,w618,w0,w3,w19,w34,w309],[w478,w5,w0,w3,w413,w34,w309],[w478,w5,w0,w3,w19,w370,w309],[w622,w0,w3,w390,w19,w34,w309],[w373,w313,w622,w0,w3,w19,w34],[w622,w0,w444,w3,w19,w34,w309],[w373,w622,w0,w3,w388,w34,w309],[w622,w0,w3,w388,w34,w309],[w373,w622,w0,w3,w19,w375,w309],[w622,w0,w3,w19,w375,w309],[w5,w0,w489,w390,w19,w34,w309],[w5,w369,w0,w489,w19,w34,w309],[w313,w5,w0,w489,w390,w19,w34],[w313,w5,w369,w0,w489,w19,w34],[w313,w5,w0,w3,w667,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_113 : LevelN true stop_T 6 stop_d_6_113 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 60 [18229487944610375391,14965659915689655051,3922064997356060596,7401216147043774981,10028297520410037035,17805891160239402488,7923832009794483821,14952736606172182374,174514058]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_114 : List (List Nat) := [[w313,w5,w727,w0,w3,w19,w34],[w313,w5,w3,w489,w19,w125,w34],[w313,w5,w3,w489,w19,w34,w288],[w313,w5,w0,w489,w19,w34,w51],[w52,w313,w5,w0,w489,w19,w34],[w313,w5,w0,w3,w19,w34,w787],[w490,w313,w5,w0,w3,w19,w34],[w313,w5,w0,w3,w489,w34,w291],[w284,w313,w5,w0,w3,w489,w34],[w313,w5,w489,w390,w19,w34,w309],[w313,w5,w369,w489,w19,w34,w309],[w313,w5,w3,w667,w19,w34,w309],[w313,w5,w727,w3,w19,w34,w309],[w5,w0,w908,w390,w19,w34,w309],[w539,w5,w0,w3,w701,w34,w309],[w539,w5,w0,w3,w19,w315,w309],[w539,w313,w5,w3,w439,w19,w34],[w539,w313,w362,w0,w3,w19,w34],[w539,w313,w5,w444,w3,w19,w34],[w539,w313,w5,w0,w3,w388,w34],[w539,w313,w5,w0,w3,w19,w375],[w909,w349,w5,w0,w3,w19,w34],[w349,w910,w5,w0,w3,w19,w34],[w788,w349,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_114 : LevelN true stop_T 6 stop_d_6_114 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 24 [13145440406134484472,17570351888760334047,16071198594307060140,17951469015459139846,9785780102765]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_115 : List (List Nat) := [[w349,w5,w0,w3,w390,w19,w34],[w372,w349,w5,w0,w3,w19,w34],[w349,w5,w369,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w492,w34],[w358,w349,w5,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w34,w319],[w318,w349,w5,w0,w3,w19,w34],[w664,w313,w5,w0,w3,w19,w34],[w313,w5,w0,w3,w19,w34,w898],[w680,w313,w5,w0,w3,w19,w34],[w313,w349,w5,w3,w19,w34,w288],[w313,w349,w5,w0,w3,w34,w291],[w284,w313,w349,w5,w0,w3,w34],[w911,w313,w5,w0,w3,w19,w34],[w539,w313,w5,w0,w3,w700,w34],[w652,w313,w5,w0,w3,w19,w34],[w857,w313,w5,w0,w3,w19,w34],[w539,w313,w618,w0,w3,w19,w34],[w539,w313,w5,w0,w3,w413,w34],[w539,w313,w5,w0,w3,w19,w370],[w539,w371,w313,w0,w3,w19,w34],[w539,w313,w5,w0,w3,w701,w34],[w539,w313,w5,w0,w3,w19,w315],[w349,w5,w3,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_115 : LevelN true stop_T 6 stop_d_6_115 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 41 [535348388505742834,16079941881891876344,17894892554081502070,5221606522021242733,16102470306822057460,16088209161893922934,7922243919795847014,749532390635265831]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_116 : List (List Nat) := [[w349,w5,w369,w3,w19,w34,w309],[w664,w313,w5,w3,w19,w34,w309],[w539,w313,w5,w3,w19,w315,w309],[w784,w362,w0,w3,w19,w34,w309],[w784,w5,w0,w3,w388,w34,w309],[w784,w5,w0,w3,w19,w375,w309],[w539,w362,w0,w3,w388,w34,w309],[w539,w362,w0,w3,w19,w375,w309],[w539,w0,w442,w3,w19,w34,w309],[w539,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w912,w309],[w539,w5,w0,w3,w375,w394,w309],[w313,w5,w0,w3,w19,w366,w309],[w5,w0,w3,w390,w700,w34,w309],[w313,w5,w0,w3,w700,w34,w403],[w364,w313,w5,w0,w3,w309],[w313,w5,w0,w913,w3,w19,w34],[w5,w0,w390,w439,w19,w34,w309],[w313,w5,w3,w439,w19,w34,w403],[w5,w367,w0,w3,w19,w34,w309],[w5,w367,w0,w390,w19,w34,w309],[w5,w367,w0,w19,w34,w309],[w788,w5,w390,w19,w34,w309,w616],[w313,w5,w0,w704,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_116 : LevelN true stop_T 6 stop_d_6_116 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 109 [17458106571287108644,1962312363796047725,15893606724145220503,17899239766159158777,4554254314843649901,4597255320433325251,14370414414454436067,4547417755787942747,13601130040328828339,12916099386730924987,12809841799829714357,14928543732118436198,14985567224782100436,10719375316742496148,17475901124722656991,17851836673333868653,18541]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_117 : List (List Nat) := [[w371,w0,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w701,w34,w309],[w5,w0,w3,w390,w19,w315,w309],[w373,w5,w369,w0,w390,w19,w34],[w5,w0,w683,w3,w390,w19,w34],[w313,w5,w0,w3,w390,w388,w34],[w313,w5,w0,w3,w390,w19,w375],[w313,w5,w0,w390,w19,w375],[w313,w5,w0,w3,w390,w508,w34],[w313,w5,w0,w3,w390,w19,w507],[w5,w0,w3,w390,w914,w34,w309],[w5,w915,w3,w390,w19,w34,w309],[w729,w5,w0,w390,w19,w34,w309],[w613,w0,w3,w390,w19,w34,w309],[w5,w630,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w386,w34,w309],[w5,w0,w3,w390,w19,w476,w309],[w496,w373,w5,w0,w390,w19,w34],[w362,w0,w3,w390,w19,w34,w309],[w5,w385,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w388,w34,w309],[w5,w0,w3,w390,w19,w375,w309],[w362,w0,w390,w19,w34,w309],[w5,w0,w390,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_117 : LevelN true stop_T 6 stop_d_6_117 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 45 [17764131501067071867,6372018709165594733,9021825493092806137,8896982003553893670,10774983009807234993,16103796916572856957,6582987801002071062]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_118 : List (List Nat) := [[w689,w0,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w508,w34,w309],[w5,w0,w3,w390,w19,w507,w309],[w313,w618,w0,w3,w19,w34,w403],[w5,w369,w0,w444,w19,w34,w309],[w448,w313,w444,w3,w19,w34,w309],[w313,w5,w444,w3,w19,w34,w403],[w5,w369,w0,w3,w413,w34,w309],[w313,w5,w0,w3,w413,w34,w403],[w5,w369,w0,w3,w19,w370,w309],[w5,w369,w0,w19,w370,w309],[w313,w5,w0,w3,w19,w370,w403],[w372,w371,w0,w3,w19,w34,w309],[w372,w5,w0,w3,w19,w315,w309],[w372,w5,w369,w0,w19,w34,w403],[w5,w369,w367,w0,w19,w34,w309],[w372,w371,w369,w0,w19,w34,w309],[w372,w5,w369,w475,w19,w34,w309],[w372,w374,w5,w369,w0,w34,w309],[w372,w5,w369,w0,w19,w315,w309],[w372,w5,w0,w683,w3,w19,w34],[w313,w0,w860,w3,w19,w315,w309],[w313,w369,w312,w3,w19,w34,w309],[w371,w313,w475,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_118 : LevelN true stop_T 6 stop_d_6_118 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 103 [2408850639550558976,16132454309431317961,5618707200409450886,17679961629607820185,11278948175871681629,6772717709567385358,6627167791627598628,18124419333866882783,16072124885412202116,15523332568284868758,3573289197144301370,4138235988565126649,16086724687764428511,7923405007312777622,17554335215590962025,17624519651404757357,1303474499003349101,3132655932657819515,7924530904456271583,681]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_119 : List (List Nat) := [[w371,w313,w0,w3,w701,w34,w309],[w371,w313,w374,w0,w3,w34,w309],[w371,w313,w0,w3,w19,w315,w309],[w371,w313,w0,w3,w19,w34,w403],[w371,w313,w411,w0,w3,w19,w34],[w373,w371,w313,w369,w0,w19,w34],[w373,w371,w313,w0,w3,w19,w34],[w371,w313,w0,w3,w19,w34,w399],[w345,w371,w313,w0,w3,w19,w34],[w313,w5,w0,w3,w701,w315,w309],[w313,w916,w5,w0,w3,w701,w309],[w313,w5,w0,w3,w701,w34,w403],[w5,w0,w3,w701,w34,w319,w309],[w917,w313,w5,w0,w3,w34,w309],[w313,w5,w0,w3,w701,w34,w398],[w313,w374,w5,w0,w3,w315,w309],[w313,w5,w0,w3,w19,w315,w403],[w313,w411,w5,w0,w3,w19,w315],[w373,w313,w5,w369,w0,w19,w315],[w5,w534,w0,w3,w19,w315,w309],[w554,w5,w0,w3,w19,w315,w309],[w5,w0,w3,w19,w492,w315,w309],[w358,w5,w0,w3,w19,w315,w309],[w5,w0,w3,w19,w315,w334,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_119 : LevelN true stop_T 6 stop_d_6_119 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 42 [1771849643474786015,11055759607211661023,7925719245843699423,17451332969522131401,8897745834227993197,7922859646315980730,7923141121485823945,13636702025787699546,16577978]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_120 : List (List Nat) := [[w373,w313,w5,w0,w3,w19,w315],[w313,w5,w0,w3,w315,w707,w309],[w708,w313,w5,w0,w3,w315,w309],[w313,w5,w0,w3,w19,w315,w399],[w345,w313,w5,w0,w3,w19,w315],[w313,w5,w0,w3,w19,w315,w530],[w410,w313,w5,w0,w3,w19,w315],[w313,w374,w411,w5,w0,w3,w34],[w313,w5,w369,w0,w3,w388,w34],[w313,w5,w369,w0,w3,w19,w375],[w313,w5,w369,w0,w704,w19,w34],[w313,w5,w369,w0,w19,w375],[w373,w313,w374,w5,w369,w0,w34],[w5,w369,w0,w19,w375,w309],[w440,w313,w5,w0,w3,w19,w34],[w313,w5,w0,w3,w19,w437,w309],[w313,w362,w0,w3,w19,w34,w403],[w313,w5,w385,w3,w19,w34,w403],[w313,w5,w0,w3,w388,w34,w403],[w313,w5,w0,w3,w19,w375,w403],[w313,w362,w0,w19,w34,w403],[w313,w5,w0,w19,w375,w403],[w682,w313,w0,w3,w19,w34,w403],[w313,w5,w0,w3,w491,w34,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_120 : LevelN true stop_T 6 stop_d_6_120 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 81 [18085599063726255601,16116815140183054957,16116864013563116454,16137232812768991910,17973295846102775974,8888777926746693499,17679001237257580671,8916051913404709244,12024429836614018783,18047980488222235900,8276048175887136124,13211154148031081015,2935002770931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_121 : List (List Nat) := [[w313,w5,w0,w3,w19,w437,w403],[w313,w0,w683,w710,w3,w19,w34],[w682,w313,w0,w683,w3,w19,w34],[w313,w5,w0,w683,w3,w491,w34],[w313,w5,w0,w3,w491,w34],[w713,w313,w5,w0,w683,w3,w34],[w313,w5,w0,w683,w3,w19,w437],[w313,w5,w0,w3,w19,w34,w437],[w313,w5,w0,w3,w19,w437],[w918,w313,w5,w0,w3,w19,w34],[w711,w313,w5,w0,w683,w3,w19],[w313,w5,w0,w683,w19,w34,w51],[w52,w313,w5,w0,w683,w19,w34],[w313,w5,w0,w683,w3,w34,w291],[w284,w313,w5,w0,w683,w3,w34],[w682,w0,w683,w3,w19,w34,w403],[w400,w5,w0,w683,w3,w19,w34],[w5,w0,w683,w3,w491,w34,w403],[w5,w0,w3,w491,w34,w403],[w5,w0,w683,w3,w19,w437,w403],[w919,w313,w0,w3,w19,w34,w403],[w313,w5,w0,w3,w377,w34,w403],[w313,w5,w0,w3,w19,w540,w403],[w373,w313,w613,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_121 : LevelN true stop_T 6 stop_d_6_121 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 83 [18045345564125543207,16139333142535255775,8892478378355110326,8875308401471709115,13177508792729562616,16680008580568149488,5133539263198211568,17867741211728921567,13177398055189027693,17463672893780916148,13382128708737792877,13239099349205216754,13382129095320284658,13794432672471637895,3222008579526586498]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_122 : List (List Nat) := [[w373,w313,w5,w630,w3,w19,w34],[w373,w313,w5,w0,w3,w19,w476],[w496,w313,w5,w0,w3,w388,w34],[w496,w313,w5,w0,w3,w19,w375],[w313,w387,w0,w3,w388,w34],[w313,w387,w0,w3,w19,w375],[w373,w384,w313,w0,w3,w19,w34],[w313,w362,w385,w0,w3,w19,w34],[w313,w362,w385,w3,w19,w34],[w313,w362,w0,w3,w388,w34],[w313,w362,w0,w3,w19,w375],[w313,w5,w385,w444,w3,w19,w34],[w313,w5,w0,w444,w3,w388,w34],[w313,w5,w0,w444,w3,w19,w375],[w313,w5,w444,w3,w388,w34],[w313,w5,w444,w3,w19,w375],[w373,w448,w313,w444,w3,w19,w34],[w313,w5,w385,w0,w3,w388,w34],[w313,w5,w385,w0,w3,w19,w375],[w373,w690,w313,w0,w3,w19,w34],[w313,w5,w385,w3,w388,w34],[w373,w5,w385,w3,w688,w19,w34],[w373,w690,w313,w385,w3,w19,w34],[w313,w5,w0,w483,w3,w388]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_122 : LevelN true stop_T 6 stop_d_6_122 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 129 [13177284805497941489,13177457115727031807,10571566492484302781,1287884269544060639,12878191428342803963,12949456074429142354,2048567560562364851,7922050405869771611,14330275616738696988,10407631502937396562,10759503398676648671,17982239527086576351,15195030437827824941,14330331854883970973,7924461436610655667,17565973532336381772,10792559410478533741,7813175477597557471,7923457780671828703,6596768472492799340,14330334639750045531,16112395919644679159,95793378]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_123 : List (List Nat) := [[w313,w5,w486,w0,w3,w388,w34],[w487,w313,w5,w0,w3,w388,w34],[w313,w5,w0,w3,w388,w34,w288],[w445,w313,w5,w0,w3,w388,w34],[w313,w5,w0,w3,w388,w34,w51],[w52,w313,w5,w0,w3,w388,w34],[w313,w5,w0,w3,w34,w394],[w339,w313,w5,w0,w3,w388,w34],[w339,w313,w5,w0,w3,w34],[w313,w5,w0,w482,w3,w375],[w313,w5,w0,w3,w19,w375,w446],[w527,w313,w5,w0,w3,w19,w375],[w313,w5,w0,w3,w19,w375,w530],[w5,w444,w3,w439,w19,w34,w309],[w5,w385,w3,w439,w19,w34,w309],[w5,w0,w3,w439,w388,w34,w309],[w5,w0,w3,w439,w19,w375,w309],[w373,w5,w0,w439,w19,w34,w403],[w373,w387,w0,w3,w439,w19,w34],[w373,w5,w444,w3,w439,w19,w34],[w373,w5,w385,w3,w439,w19,w34],[w373,w5,w0,w3,w439,w388,w34],[w373,w5,w0,w3,w439,w19,w375],[w440,w5,w0,w439,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_123 : LevelN true stop_T 6 stop_d_6_123 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 77 [14330396477240506699,17707233150572141242,13094984190781279341,13095560478072896437,16139896105614677941,16077127176930439382,12370081386372920022,18209657355829467995,13456129924265651309,6259790374241195962,1525697100612296606,17858706730291000709,16099645162738650477,548715640838392022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_124 : List (List Nat) := [[w5,w718,w3,w439,w19,w34,w309],[w400,w5,w3,w439,w19,w34,w309],[w722,w5,w0,w3,w19,w34,w309],[w5,w718,w3,w439,w19,w34,w403],[w400,w5,w3,w439,w19,w34,w403],[w5,w0,w3,w836,w19,w34,w403],[w722,w5,w0,w3,w19,w34,w403],[w5,w0,w3,w439,w413,w34,w309],[w5,w0,w3,w439,w19,w370,w309],[w920,w5,w444,w3,w19,w34,w309],[w920,w5,w0,w3,w388,w34,w309],[w920,w5,w0,w3,w19,w375,w309],[w920,w440,w5,w0,w19,w34,w309],[w920,w400,w5,w3,w19,w34,w309],[w5,w0,w444,w477,w19,w34,w403],[w387,w385,w0,w477,w3,w19,w34],[w387,w0,w477,w3,w19,w375],[w373,w384,w0,w477,w3,w19,w34],[w5,w0,w444,w477,w3,w388,w34],[w5,w0,w444,w477,w3,w19,w375],[w5,w0,w477,w3,w19,w540,w309],[w5,w0,w361,w3,w19,w34,w309],[w440,w5,w0,w3,w379,w34,w309],[w440,w5,w0,w3,w19,w380,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_124 : LevelN true stop_T 6 stop_d_6_124 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 66 [17784071074976814815,3899550852170169709,2680300502710258475,7924485338328559091,12805898548949737453,17108601854664586677,7923975165045167839,495172062204883117,5421486700180845247,3187701285016155064]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_125 : List (List Nat) := [[w5,w0,w3,w19,w380,w309],[w5,w0,w477,w3,w377,w34,w403],[w5,w0,w477,w3,w19,w540,w403],[w440,w5,w718,w0,w3,w19,w34],[w440,w400,w5,w0,w3,w19,w34],[w5,w0,w361,w3,w19,w34,w403],[w440,w5,w0,w3,w379,w34,w403],[w5,w0,w3,w379,w34,w403],[w440,w5,w0,w3,w19,w380,w403],[w440,w378,w0,w3,w19,w34],[w723,w440,w5,w0,w3,w19,w34],[w440,w5,w0,w361,w3,w19,w34],[w722,w440,w5,w0,w3,w19,w34],[w440,w5,w724,w0,w3,w19,w34],[w440,w5,w0,w3,w379,w34],[w440,w5,w0,w3,w19,w380],[w440,w5,w0,w477,w19,w380,w309],[w440,w381,w0,w19,w34,w309],[w723,w440,w5,w0,w19,w34,w309],[w440,w5,w0,w361,w19,w34,w309],[w722,w440,w5,w0,w19,w34,w309],[w440,w5,w724,w0,w19,w34,w309],[w440,w5,w0,w379,w34,w309],[w440,w5,w0,w19,w380,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_125 : LevelN true stop_T 6 stop_d_6_125 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 178 [16103282708431117115,13232632227962977702,3345608098002660850,16098765520609635825,2659058314601529830,6804367888633554655,5442686383905516348,16078798921033024696,17445676592207673062,1631674371579547245,16636150680541325023,10225105410685038075,1111826050087577311,16122444631020855090,17564591461646438374,13251524403391087405,2264731130744696305,3417653487148693308,14735566247226186556,17789020943165648372,16078443424582070710,7924218999760173302,3095907257384507295,17789073353379132195,17907990931671533564,13453908909977493357,17788967218536755642,16099802380164361719,17789058196777854891,2750]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_126 : List (List Nat) := [[w919,w0,w3,w377,w34,w309,w403],[w919,w0,w3,w19,w540,w309,w403],[w919,w400,w0,w3,w19,w34,w309],[w5,w0,w3,w377,w540,w309,w403],[w400,w5,w0,w3,w377,w34,w309],[w400,w5,w0,w3,w19,w540,w309],[w373,w5,w0,w3,w19,w540,w309],[w5,w0,w3,w540,w726,w309,w403],[w495,w5,w0,w3,w19,w540,w309],[w362,w718,w0,w3,w19,w34,w309],[w5,w718,w444,w3,w19,w34,w309],[w5,w718,w0,w3,w388,w34,w309],[w5,w718,w0,w3,w19,w375,w309],[w5,w0,w3,w377,w34,w51,w309],[w52,w5,w0,w3,w377,w34,w309],[w725,w5,w0,w3,w34,w309],[w921,w5,w0,w3,w19,w540,w309],[w5,w0,w3,w19,w85,w540,w309],[w86,w5,w0,w3,w19,w540,w309],[w5,w0,w3,w19,w540,w429,w309],[w330,w5,w0,w3,w19,w540,w309],[w5,w0,w3,w540,w726,w309],[w922,w5,w0,w3,w540,w309],[w318,w5,w0,w3,w19,w540,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_126 : LevelN true stop_T 6 stop_d_6_126 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 120 [17561570178221882155,12756409660775333741,16098586873482148522,2359876168686719495,3137649119403670286,4276233887719235547,17822814809330367259,14053446778433429346,18354350783370997952,12370239584757082978,268732405875977195,5425618519997840887,9076467248914565087,16954769939276226400,13742992367739723755,4599288770594781882,3016487513404605]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_127 : List (List Nat) := [[w400,w362,w0,w3,w19,w34,w309],[w400,w5,w444,w3,w19,w34,w309],[w400,w5,w385,w3,w19,w34,w309],[w400,w5,w0,w3,w388,w34,w309],[w400,w5,w0,w3,w19,w375,w309],[w400,w5,w0,w3,w923,w34,w309],[w400,w618,w0,w3,w19,w34,w309],[w400,w5,w0,w3,w413,w34,w309],[w400,w5,w0,w3,w19,w370,w309],[w362,w0,w3,w388,w34,w309,w403],[w362,w0,w3,w19,w375,w309,w403],[w0,w442,w3,w19,w34,w309,w403],[w5,w0,w3,w388,w375,w309,w403],[w5,w0,w3,w375,w394,w309,w403],[w362,w0,w444,w19,w34,w309,w403],[w362,w385,w0,w19,w34,w309,w403],[w362,w0,w19,w375,w309,w403],[w5,w0,w444,w19,w375,w309,w403],[w5,w385,w0,w19,w375,w309,w403],[w5,w0,w388,w375,w309,w403],[w5,w0,w19,w375,w446,w309,w403],[w527,w5,w0,w19,w375,w309,w403],[w5,w0,w375,w394,w309,w403],[w613,w0,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_127 : LevelN true stop_T 6 stop_d_6_127 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 73 [6353262018956570101,3311610218532271029,3580435230901854179,4332088883793758175,13093437104073118245,8846115693543928245,12820259038498257237,6605599975360789187,77265914437291]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_128 : List (List Nat) := [[w613,w385,w0,w3,w19,w34,w309],[w373,w613,w0,w3,w388,w34,w309],[w613,w0,w3,w388,w34,w309],[w373,w613,w0,w3,w19,w375,w309],[w613,w0,w3,w19,w375,w309],[w373,w0,w475,w861,w3,w19,w34],[w5,w475,w444,w3,w19,w34,w309],[w5,w385,w475,w3,w19,w34,w309],[w5,w0,w475,w3,w388,w34,w309],[w5,w0,w475,w3,w19,w375,w309],[w373,w387,w0,w475,w3,w19,w34],[w373,w5,w475,w444,w3,w19,w34],[w373,w5,w385,w475,w3,w19,w34],[w373,w5,w0,w361,w3,w19,w34],[w373,w5,w727,w0,w3,w19,w34],[w373,w5,w0,w475,w3,w388,w34],[w373,w5,w0,w475,w3,w19,w375],[w5,w475,w361,w3,w19,w34,w309],[w5,w727,w475,w3,w19,w34,w309],[w373,w5,w475,w3,w388,w34,w309],[w5,w475,w3,w388,w34,w309],[w373,w5,w475,w3,w19,w375,w309],[w5,w475,w3,w19,w375,w309],[w5,w630,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_128 : LevelN true stop_T 6 stop_d_6_128 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 111 [12954612984783745378,14173892954659195058,12954612984397935555,5034920718487368624,9075288971909980023,12876672330207804560,17416459569374737080,9077576655251670109,567401317589835696,107522375408451070,18376902891068393439,2810666172463169661,12907684897953701363,14461818995350669490,8340974233319617475,1720224993074879291,205762]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_129 : List (List Nat) := [[w5,w630,w0,w3,w388,w34,w309],[w5,w630,w0,w3,w19,w375,w309],[w5,w630,w666,w3,w19,w34,w309],[w373,w5,w630,w3,w388,w34,w309],[w5,w630,w3,w388,w34,w309],[w373,w5,w630,w3,w19,w375,w309],[w5,w630,w3,w19,w375,w309],[w5,w0,w444,w3,w386,w34,w309],[w5,w385,w0,w3,w386,w34,w309],[w5,w0,w3,w386,w375,w309],[w373,w387,w0,w3,w386,w34],[w373,w5,w0,w444,w3,w386,w34],[w373,w5,w385,w0,w3,w386,w34],[w373,w5,w0,w3,w379,w34],[w373,w5,w0,w3,w386,w375],[w924,w5,w0,w3,w19,w925,w309],[w926,w5,w0,w3,w925,w309],[w5,w0,w444,w3,w19,w476,w309],[w5,w385,w0,w3,w19,w476,w309],[w373,w5,w0,w3,w388,w476,w309],[w5,w0,w3,w388,w476,w309],[w373,w5,w0,w3,w19,w380,w309],[w440,w5,w0,w3,w388,w34,w309],[w440,w5,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_129 : LevelN true stop_T 6 stop_d_6_129 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 179 [13670359290314722091,18349036349282300339,3566279756556200813,4340585406246103868,12949885436791561019,16964487700836981665,3609550592555868023,16662377126245282737,1720228974983674784,9075236694474076709,16103589678340053857,2672850312149989399,12819632135404566451,7025036765148459975,14391102771138861851,13957700965365430131,11651854329228075235,3617085024761564187,3115542604646394644,1962228295263975563,14823794673555963383,8896609530127941110,182076]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_130 : List (List Nat) := [[w496,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w19,w375,w380,w309],[w496,w5,w0,w3,w375,w394,w309],[w373,w440,w387,w0,w3,w19,w34],[w440,w387,w0,w3,w19,w34],[w794,w440,w5,w0,w3,w19,w34],[w440,w5,w0,w444,w3,w19,w34],[w372,w440,w5,w0,w3,w19,w34],[w440,w5,w385,w0,w3,w19,w34],[w373,w440,w5,w0,w3,w388,w34],[w440,w5,w0,w3,w388,w34],[w373,w440,w5,w0,w3,w19,w375],[w440,w5,w0,w3,w19,w375],[w373,w440,w378,w0,w3,w19,w34],[w722,w373,w5,w0,w3,w19,w34],[w373,w440,w5,w0,w3,w379,w34],[w373,w440,w5,w0,w3,w19,w380],[w496,w794,w387,w0,w3,w19,w34],[w496,w387,w385,w0,w3,w19,w34],[w496,w373,w387,w0,w3,w388,w34],[w496,w373,w387,w0,w3,w19,w375],[w496,w387,w0,w3,w19,w375],[w496,w373,w384,w0,w3,w19,w34],[w728,w373,w5,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_130 : LevelN true stop_T 6 stop_d_6_130 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 169 [3566271564783582713,8623086660691758971,18138146102368212959,16087277822680207485,12370166678958750487,12807419162590805491,1720109164308329255,17519760870565945791,8225788990228228685,17884495553462015967,13553547009834041981,7097097640749817736,17891519830134611851,14107721833020949117,8342117723971616243,16069263422581628795,4818704527420946983,7097096030092390835,8868075513259220779,13697662680661698527,16107330448172507016,2873045811299863847,16320478972349215688,567175917758570363,4025994968544869883,9075377632098483697,16263292341798534097,1720229020643130864,1962218678702432694,1720096322646980575,17848103414256885559,22412255869]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_131 : List (List Nat) := [[w496,w373,w5,w0,w3,w508,w34],[w496,w373,w5,w0,w3,w19,w507],[w496,w794,w5,w444,w3,w19,w34],[w496,w5,w0,w444,w3,w388,w34],[w496,w5,w0,w444,w3,w19,w375],[w729,w373,w5,w0,w3,w19,w34],[w496,w373,w5,w0,w3,w413,w34],[w496,w373,w5,w0,w3,w19,w370],[w496,w372,w5,w0,w3,w388,w34],[w496,w372,w5,w0,w3,w19,w375],[w496,w373,w5,w0,w3,w388,w375],[w496,w373,w5,w0,w3,w375,w394],[w440,w362,w0,w19,w34,w309],[w440,w5,w0,w444,w19,w34,w309],[w440,w5,w385,w0,w19,w34,w309],[w440,w5,w0,w388,w34,w309],[w440,w5,w0,w19,w375,w309],[w373,w440,w381,w0,w19,w34,w309],[w373,w440,w5,w0,w19,w380,w309],[w496,w362,w0,w444,w19,w34,w309],[w496,w362,w385,w0,w19,w34,w309],[w496,w362,w0,w19,w375,w309],[w496,w5,w0,w444,w19,w375,w309],[w496,w5,w385,w0,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_131 : LevelN true stop_T 6 stop_d_6_131 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 106 [4026203214732928991,9074814682134642166,16096847996003016563,9078984031659226935,1720095223323287425,10627923614520513465,16103538001387399135,16085586367487653943,12841978583228217478,12955365430154919418,2457737782999101994,4025984086482557753,16347833189097404555,12356702540534561470,2498191565557838311,3106308905898817503,9077629430834018271,7934096674311875523,12948327996685662523,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_132 : List (List Nat) := [[w496,w5,w0,w388,w375,w309],[w496,w5,w0,w19,w375,w446,w309],[w496,w527,w5,w0,w19,w375,w309],[w496,w5,w0,w375,w394,w309],[w5,w0,w927,w3,w388,w34,w309],[w5,w0,w927,w3,w19,w375,w309],[w5,w928,w0,w3,w388,w34,w309],[w5,w928,w0,w3,w19,w375,w309],[w5,w0,w444,w3,w685,w34,w309],[w5,w385,w0,w3,w685,w34,w309],[w5,w0,w3,w685,w375,w309],[w5,w0,w444,w3,w19,w686,w309],[w5,w385,w0,w3,w19,w686,w309],[w5,w0,w3,w388,w686,w309],[w362,w0,w444,w3,w19,w34,w309],[w362,w385,w0,w3,w19,w34,w309],[w929,w0,w3,w19,w34,w309],[w387,w0,w3,w508,w34,w309],[w387,w0,w3,w19,w507,w309],[w387,w0,w444,w3,w388,w34,w309],[w387,w0,w444,w482,w3,w34,w309],[w387,w0,w444,w3,w19,w375,w309],[w387,w0,w444,w483,w3,w19,w309],[w373,w384,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_132 : LevelN true stop_T 6 stop_d_6_132 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 115 [4268474765963525803,14106385500591794971,5887244543223576755,13074428784689228631,6491621222461614946,13345919845162922421,2768471003619225080,10771303381989020566,13093581669621144475,6558223975107377495,13081597867418024795,12774424389781585394,13817685630286254515,9074832276339947952,38264596]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_133 : List (List Nat) := [[w384,w0,w444,w3,w19,w34,w309],[w384,w444,w3,w19,w34,w309],[w387,w444,w3,w19,w34,w288,w309],[w445,w387,w444,w3,w19,w34,w309],[w387,w0,w3,w19,w34,w446,w309],[w443,w387,w0,w3,w19,w34,w309],[w387,w0,w444,w3,w34,w291,w309],[w284,w387,w0,w444,w3,w34,w309],[w387,w0,w444,w3,w19,w34,w399],[w345,w387,w0,w444,w3,w19,w34],[w930,w0,w3,w19,w34,w309],[w387,w0,w3,w413,w34,w309],[w387,w0,w3,w19,w370,w309],[w387,w385,w0,w3,w388,w34,w309],[w387,w385,w0,w482,w3,w34,w309],[w387,w385,w0,w3,w19,w375,w309],[w387,w385,w0,w483,w3,w19,w309],[w373,w384,w385,w3,w19,w34,w309],[w384,w385,w3,w19,w34,w309],[w387,w0,w3,w19,w34,w632,w309],[w387,w385,w3,w19,w34,w288,w309],[w387,w385,w0,w3,w34,w291,w309],[w284,w387,w385,w0,w3,w34,w309],[w387,w385,w0,w3,w19,w34,w399]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_133 : LevelN true stop_T 6 stop_d_6_133 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 98 [5178915812114085483,18433169811842563572,13166352537965327485,12990596892725640688,13062655519859011775,6586227914105141183,3312779450901199195,16080650805775653862,11852903296573552967,14212151502148942731,5178960470341448127,14158749089636056569,15955683630921930463,18322859712719173599,18164563143288681597,17419837310205107195,13813032369245906045,34775334368083448]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_134 : List (List Nat) := [[w345,w387,w385,w0,w3,w19,w34],[w387,w0,w3,w388,w375,w309],[w387,w0,w483,w3,w388,w309],[w373,w384,w0,w3,w388,w34,w309],[w384,w0,w3,w388,w34,w309],[w387,w486,w0,w3,w388,w34,w309],[w487,w387,w0,w3,w388,w34,w309],[w387,w0,w3,w388,w34,w288,w309],[w445,w387,w0,w3,w388,w34,w309],[w387,w0,w3,w388,w34,w51,w309],[w52,w387,w0,w3,w388,w34,w309],[w387,w0,w3,w34,w394,w309],[w339,w387,w0,w3,w388,w34,w309],[w339,w387,w0,w3,w34,w309],[w387,w0,w482,w3,w375,w309],[w373,w384,w0,w3,w19,w375,w309],[w384,w0,w3,w19,w375,w309],[w387,w0,w3,w19,w375,w446,w309],[w527,w387,w0,w3,w19,w375,w309],[w387,w0,w3,w375,w394,w309],[w449,w387,w0,w3,w375,w309],[w387,w0,w3,w19,w375,w399],[w345,w387,w0,w3,w19,w375],[w448,w384,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_134 : LevelN true stop_T 6 stop_d_6_134 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 182 [6331938308193254283,13052414618651160050,6489464403234633141,16137380396900768603,12923043007883622727,9074971914013635250,3127043997656670021,9075517787146878133,6331956578399628165,11597991557766413817,13094134233706258267,13238855252661883573,6332003194242989237,13427446397500716471,13093479223788541365,16076507020014802869,17462671527676604743,17560589202137855357,4318228502909223533,6331996745856399327,467810689199996413,16121579706119610171,16553560264179317847,6582990912635502064,14653413520557088715,6559068414516484063,15399424576051328543,8927680322061514162,13237802404884493855,1969796571218006449,8932183945353304917,2511713823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_135 : List (List Nat) := [[w384,w0,w3,w19,w388,w34,w309],[w790,w384,w0,w3,w19,w34,w309],[w373,w384,w0,w482,w3,w34,w309],[w384,w0,w3,w19,w34,w375,w309],[w791,w384,w0,w3,w19,w34,w309],[w373,w384,w0,w483,w3,w19,w309],[w384,w0,w483,w3,w19,w309],[w373,w384,w0,w3,w34,w291,w309],[w284,w373,w384,w0,w3,w34,w309],[w373,w384,w0,w3,w19,w34,w399],[w345,w373,w384,w0,w3,w19,w34],[w362,w0,w3,w508,w34,w309],[w362,w0,w3,w19,w507,w309],[w362,w0,w444,w3,w388,w34,w309],[w362,w0,w444,w482,w3,w34,w309],[w362,w0,w444,w3,w19,w375,w309],[w362,w0,w444,w483,w3,w19,w309],[w0,w444,w442,w3,w19,w34,w309],[w444,w442,w3,w19,w34,w309],[w362,w444,w3,w19,w34,w288,w309],[w445,w362,w444,w3,w19,w34,w309],[w362,w0,w3,w19,w34,w446,w309],[w443,w362,w0,w3,w19,w34,w309],[w362,w0,w444,w3,w34,w291,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_135 : LevelN true stop_T 6 stop_d_6_135 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 124 [17992839145034873724,9076099875017842432,18111189621785747204,6331892292280377328,16112602375129251764,2629522403589339239,14920202905697667039,5178915812013093359,17362599082942955005,4935365412884408287,16108246009351391199,13715677463411815751,13859792000959165119,3633830722113765303,4786755842715530677,501459952833245413,14490038348423679929,14653688661911449791,18202349833277748171,18205377067942398219,3216751798]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_136 : List (List Nat) := [[w284,w362,w0,w444,w3,w34,w309],[w362,w0,w444,w3,w19,w34,w399],[w345,w362,w0,w444,w3,w19,w34],[w362,w0,w3,w413,w34,w309],[w362,w0,w3,w19,w370,w309],[w362,w385,w0,w3,w388,w34,w309],[w362,w385,w0,w482,w3,w34,w309],[w362,w385,w0,w3,w19,w375,w309],[w362,w385,w0,w483,w3,w19,w309],[w385,w0,w442,w3,w19,w34,w309],[w385,w442,w3,w19,w34,w309],[w362,w0,w3,w19,w34,w632,w309],[w527,w362,w0,w3,w19,w34,w309],[w411,w362,w385,w0,w3,w19,w34],[w362,w385,w3,w19,w34,w288,w309],[w445,w362,w385,w3,w19,w34,w309],[w362,w385,w0,w3,w34,w291,w309],[w284,w362,w385,w0,w3,w34,w309],[w362,w0,w3,w388,w375,w309],[w362,w0,w483,w3,w388,w309],[w0,w442,w3,w388,w34,w309],[w362,w486,w0,w3,w388,w34,w309],[w487,w362,w0,w3,w388,w34,w309],[w362,w0,w3,w388,w34,w288,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_136 : LevelN true stop_T 6 stop_d_6_136 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 125 [13524514636280101835,10787728361549776831,17981630544871383775,1987648281592040198,17661869465175529209,11198164612324478765,7092593044794137651,14302865879131744569,13045683169349383010,12877394129217368243,17967984875713461424,8245521204721177929,2200949281011381685,16826132077442980956,7925409055212616625,630674]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_137 : List (List Nat) := [[w445,w362,w0,w3,w388,w34,w309],[w362,w0,w3,w34,w394,w309],[w339,w362,w0,w3,w388,w34,w309],[w339,w362,w0,w3,w34,w309],[w362,w0,w482,w3,w375,w309],[w0,w442,w3,w19,w375,w309],[w362,w0,w3,w19,w375,w446,w309],[w527,w362,w0,w3,w19,w375,w309],[w362,w0,w3,w19,w375,w309,w530],[w362,w0,w3,w375,w394,w309],[w449,w362,w0,w3,w375,w309],[w0,w442,w482,w3,w34,w309],[w0,w6,w442,w19,w34,w309],[w736,w0,w442,w3,w19,w34,w309],[w736,w0,w442,w19,w34,w309],[w735,w0,w442,w3,w19,w309],[w689,w0,w444,w3,w19,w34,w309],[w689,w0,w3,w388,w34,w309],[w689,w0,w3,w19,w375,w309],[w5,w0,w444,w3,w508,w34,w309],[w5,w444,w3,w508,w34,w309],[w5,w0,w3,w508,w375,w309],[w5,w0,w483,w3,w508,w309],[w5,w0,w444,w3,w19,w507,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_137 : LevelN true stop_T 6 stop_d_6_137 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 213 [7923446608870373561,6626408202376100770,6393063473080392539,13096286827903146875,16094626974201928885,6583115924544797734,6320157444876923609,17999704342874954510,9078338463268938605,6614410196715420150,16118732692562999263,15903817459697037687,14178137249863284658,6562291249044684276,2273063399188040539,1295086131332321777,10498375309775277644,16384572317657938233,13527602594790735345,13527015277305175228,1052641309786103996,16108016212420753375,3953908939604317494,11246578528565704022,17543736684476555100,13093571842735960941,16950523521656551767,16230402787219191054,96992702316025]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_138 : List (List Nat) := [[w5,w444,w3,w19,w507,w309],[w5,w0,w3,w388,w507,w309],[w5,w0,w482,w3,w507,w309],[w5,w509,w0,w3,w19,w34,w309],[w5,w509,w444,w3,w19,w34,w309],[w5,w509,w3,w19,w34,w309],[w794,w448,w444,w3,w19,w34,w309],[w690,w0,w444,w3,w19,w34,w309],[w5,w0,w444,w3,w388,w375,w309],[w5,w0,w444,w483,w3,w388,w309],[w0,w444,w647,w3,w388,w34,w309],[w448,w0,w444,w3,w388,w34,w309],[w5,w486,w444,w3,w388,w34,w309],[w487,w5,w444,w3,w388,w34,w309],[w5,w444,w3,w388,w34,w288,w309],[w445,w5,w444,w3,w388,w34,w309],[w5,w0,w3,w388,w34,w446,w309],[w443,w5,w0,w3,w388,w34,w309],[w788,w5,w0,w444,w3,w388,w34],[w5,w0,w444,w3,w34,w394,w309],[w339,w5,w0,w444,w3,w34,w309],[w931,w5,w0,w444,w3,w388,w34],[w5,w0,w444,w482,w3,w375,w309],[w0,w444,w647,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_138 : LevelN true stop_T 6 stop_d_6_138 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 96 [16072881112829361657,13096208092423214903,7400957194957545669,8637794369803533817,7923652396687220565,17831966817400501699,7730285770046396285,17545455381245108118,3311208812858489017,16117042536903456123,13436453939835525495,6583273682471192754,9076364548539009963,5969956128026213543,2598264377958315]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_139 : List (List Nat) := [[w448,w0,w444,w3,w19,w375,w309],[w788,w5,w0,w444,w3,w19,w375],[w5,w0,w444,w3,w375,w394,w309],[w449,w5,w0,w444,w3,w375,w309],[w5,w0,w444,w3,w19,w375,w399],[w345,w5,w0,w444,w3,w19,w375],[w0,w444,w647,w482,w3,w34,w309],[w0,w444,w647,w483,w3,w19,w309],[w448,w0,w444,w482,w3,w34,w309],[w448,w0,w444,w483,w3,w19,w309],[w5,w0,w444,w3,w19,w932,w309],[w444,w647,w3,w19,w34,w288,w309],[w445,w444,w647,w3,w19,w34,w309],[w0,w647,w3,w19,w34,w446,w309],[w443,w0,w647,w3,w19,w34,w309],[w0,w444,w647,w3,w34,w291,w309],[w284,w0,w444,w647,w3,w34,w309],[w0,w444,w647,w3,w19,w34,w399],[w345,w0,w444,w647,w3,w19,w34],[w448,w444,w442,w3,w19,w34,w309],[w448,w444,w3,w19,w125,w34,w309],[w126,w448,w444,w3,w19,w34,w309],[w448,w444,w3,w19,w34,w288,w309],[w445,w448,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_139 : LevelN true stop_T 6 stop_d_6_139 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 60 [7924280216488113081,12888381927659902877,13098576527035974645,802905123730218906,9079201288544886713,9790816235455766503,12918540172759449536,18428879067236564464,16097632945409053821,9790628756526592391,13821465376594623987,12569776]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_140 : List (List Nat) := [[w448,w0,w3,w19,w34,w446,w309],[w443,w448,w0,w3,w19,w34,w309],[w448,w0,w444,w3,w34,w291,w309],[w284,w448,w0,w444,w3,w34,w309],[w448,w0,w444,w3,w19,w34,w399],[w345,w448,w0,w444,w3,w19,w34],[w618,w385,w0,w3,w19,w34,w309],[w618,w0,w3,w388,w34,w309],[w618,w0,w3,w19,w375,w309],[w5,w385,w0,w3,w413,w34,w309],[w5,w385,w3,w413,w34,w309],[w5,w0,w3,w413,w375,w309],[w5,w0,w483,w3,w413,w309],[w5,w385,w0,w3,w19,w370,w309],[w5,w385,w3,w19,w370,w309],[w5,w0,w3,w388,w370,w309],[w5,w0,w482,w3,w370,w309],[w372,w690,w0,w3,w19,w34,w309],[w5,w385,w509,w3,w19,w34,w309],[w372,w690,w385,w3,w19,w34,w309],[w5,w385,w0,w3,w388,w375,w309],[w5,w385,w0,w483,w3,w388,w309],[w373,w690,w0,w3,w388,w34,w309],[w385,w0,w933,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_140 : LevelN true stop_T 6 stop_d_6_140 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 111 [13815843813744697291,16139699347284426684,17922419319452779399,3953909327667254125,4465702303582762334,16102758980147606882,16100999758991810358,9384931236131000390,10537853067741191003,5106968169278631413,5106978889521650513,6583051259578374994,13296841943895618939,9076375501157162896,9077454190733156264,10027815686243194296,689816801332682572]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_141 : List (List Nat) := [[w690,w385,w0,w3,w388,w34,w309],[w690,w0,w3,w388,w34,w309],[w5,w0,w3,w388,w34,w632,w309],[w527,w5,w0,w3,w388,w34,w309],[w411,w5,w385,w0,w3,w388,w34],[w5,w385,w486,w3,w388,w34,w309],[w487,w5,w385,w3,w388,w34,w309],[w5,w385,w3,w388,w34,w288,w309],[w445,w5,w385,w3,w388,w34,w309],[w5,w385,w0,w3,w34,w394,w309],[w339,w5,w385,w0,w3,w34,w309],[w5,w385,w0,w482,w3,w375,w309],[w373,w690,w0,w3,w19,w375,w309],[w385,w0,w933,w3,w19,w375,w309],[w690,w385,w0,w3,w19,w375,w309],[w690,w0,w3,w19,w375,w309],[w411,w5,w385,w0,w3,w19,w375],[w5,w385,w0,w3,w375,w394,w309],[w449,w5,w385,w0,w3,w375,w309],[w5,w486,w0,w3,w388,w375,w309],[w487,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w388,w375,w446,w309],[w527,w5,w0,w3,w388,w375,w309],[w5,w0,w3,w388,w375,w309,w530]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_141 : LevelN true stop_T 6 stop_d_6_141 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 88 [3138003955297476395,11339039589114765195,13355507745453541343,6038632070103391672,6574317969771019467,17567050987546320331,4175904149002246269,12803930396561484827,17416459571813104531,9075240087031071853,13729187983777017320,17968021370007903413,9074920235806488701,16285807897]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_142 : List (List Nat) := [[w5,w486,w0,w483,w3,w388,w309],[w373,w692,w0,w3,w388,w34,w309],[w487,w5,w0,w483,w3,w388,w309],[w373,w5,w0,w738,w3,w388,w34],[w486,w0,w934,w3,w388,w34,w309],[w692,w486,w0,w3,w388,w34,w309],[w692,w0,w3,w388,w34,w309],[w5,w0,w3,w935,w388,w34,w309],[w487,w5,w486,w0,w3,w34,w309],[w5,w0,w3,w388,w34,w741,w309],[w936,w5,w0,w3,w388,w34,w309],[w514,w5,w486,w0,w3,w388,w34],[w514,w5,w0,w3,w388,w34],[w5,w486,w3,w388,w34,w288,w309],[w445,w5,w486,w3,w388,w34,w309],[w339,w5,w486,w0,w3,w34,w309],[w5,w0,w3,w937,w388,w34,w309],[w5,w0,w3,w388,w34,w742,w309],[w938,w5,w0,w3,w388,w34,w309],[w487,w5,w3,w388,w34,w288,w309],[w445,w487,w5,w3,w388,w34,w309],[w339,w487,w5,w0,w3,w34,w309],[w5,w0,w482,w3,w375,w446,w309],[w449,w373,w5,w0,w3,w446,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_142 : LevelN true stop_T 6 stop_d_6_142 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 68 [9790628275537824217,10572403228744219103,7924280024480320299,16284376155506007956,17979927388614793183,6583104036136298877,11370197338507918539,9077099279537117151,10943532533164006217,467799968959427524,1375692767]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_143 : List (List Nat) := [[w373,w699,w0,w3,w19,w375,w309],[w527,w5,w0,w482,w3,w375,w309],[w373,w5,w0,w3,w394,w309,w530],[w5,w0,w939,w3,w19,w375,w309],[w940,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w695,w375,w309],[w527,w905,w5,w0,w3,w19,w309],[w5,w0,w3,w19,w375,w941],[w906,w527,w5,w0,w3,w19,w309],[w697,w0,w3,w19,w375,w309],[w5,w0,w3,w524,w19,w375,w309],[w5,w0,w524,w19,w375,w309],[w5,w0,w3,w525,w375,w309],[w526,w5,w0,w3,w19,w375],[w5,w796,w0,w3,w19,w446,w309],[w5,w0,w3,w19,w942,w446,w309],[w943,w5,w0,w3,w19,w446,w309],[w527,w5,w0,w3,w19,w446,w309],[w5,w0,w3,w19,w446,w309,w530],[w944,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w375,w446,w394,w309],[w449,w5,w0,w3,w375,w446,w309],[w449,w5,w0,w3,w446,w309],[w527,w747,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_143 : LevelN true stop_T 6 stop_d_6_143 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 124 [3245263522442078175,16114149619280304395,12948328086847603063,11309026527275103427,5502075050139523931,1987132623998880572,11797924115073054122,4254506690743589707,13095437332721122251,6621204032754397621,13093573207965229003,1033360671874694651,13585528273282285049,17768916887612677915,14120399188239296893,16097322955884690206,6187677941988901187,12213183510847272372,833851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_144 : List (List Nat) := [[w527,w699,w0,w3,w19,w375,w309],[w699,w0,w3,w19,w375,w309],[w5,w0,w3,w945,w19,w375,w309],[w527,w5,w0,w3,w19,w375,w515],[w527,w5,w0,w3,w19,w375,w946],[w5,w0,w3,w19,w375,w946],[w527,w528,w5,w0,w3,w19,w309],[w527,w528,w5,w3,w19,w309],[w527,w5,w0,w3,w375,w394,w309],[w527,w449,w5,w0,w3,w375,w309],[w5,w0,w3,w947,w19,w375,w309],[w5,w0,w3,w529,w375,w309],[w528,w5,w0,w3,w19,w309,w530],[w449,w528,w5,w0,w3,w309],[w5,w948,w0,w3,w19,w375,w309],[w949,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w375,w394,w309,w530],[w5,w0,w3,w394,w309,w530],[w5,w950,w0,w3,w375,w394,w309],[w951,w5,w0,w3,w375,w394,w309],[w952,w5,w0,w3,w375,w394,w309],[w5,w0,w953,w3,w19,w375,w309],[w5,w954,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_144 : LevelN true stop_T 6 stop_d_6_144 := levelStep_fast (nl := 1563) (nx := stop_x_5) (decHints stop_P 118 [4308112995744472891,1994053869848944411,18066609865804847071,6156905967993350525,4890851511731733946,18209671327345176050,18136248306175560061,15903817429464111485,4890833832551105522,16551194683311025651,5700006772659701682,14178949351979398591,6583088364982105524,13093003927077773259,4371715094574769095,12347651555707451919,5704510397976133903,12949176416019400127,1393]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)) ++ ((stop_d_6_13 ++ stop_d_6_14) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))))) ++ ((((stop_d_6_18 ++ stop_d_6_19) ++ (stop_d_6_20 ++ stop_d_6_21)) ++ ((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)))) ++ (((stop_d_6_27 ++ stop_d_6_28) ++ (stop_d_6_29 ++ stop_d_6_30)) ++ ((stop_d_6_31 ++ stop_d_6_32) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))))) ++ (((((stop_d_6_36 ++ stop_d_6_37) ++ (stop_d_6_38 ++ stop_d_6_39)) ++ ((stop_d_6_40 ++ stop_d_6_41) ++ (stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)))) ++ (((stop_d_6_45 ++ stop_d_6_46) ++ (stop_d_6_47 ++ stop_d_6_48)) ++ ((stop_d_6_49 ++ stop_d_6_50) ++ (stop_d_6_51 ++ (stop_d_6_52 ++ stop_d_6_53))))) ++ ((((stop_d_6_54 ++ stop_d_6_55) ++ (stop_d_6_56 ++ stop_d_6_57)) ++ ((stop_d_6_58 ++ stop_d_6_59) ++ (stop_d_6_60 ++ (stop_d_6_61 ++ stop_d_6_62)))) ++ (((stop_d_6_63 ++ stop_d_6_64) ++ (stop_d_6_65 ++ stop_d_6_66)) ++ ((stop_d_6_67 ++ stop_d_6_68) ++ (stop_d_6_69 ++ (stop_d_6_70 ++ stop_d_6_71))))))) ++ ((((((stop_d_6_72 ++ stop_d_6_73) ++ (stop_d_6_74 ++ stop_d_6_75)) ++ ((stop_d_6_76 ++ stop_d_6_77) ++ (stop_d_6_78 ++ (stop_d_6_79 ++ stop_d_6_80)))) ++ (((stop_d_6_81 ++ stop_d_6_82) ++ (stop_d_6_83 ++ stop_d_6_84)) ++ ((stop_d_6_85 ++ stop_d_6_86) ++ (stop_d_6_87 ++ (stop_d_6_88 ++ stop_d_6_89))))) ++ ((((stop_d_6_90 ++ stop_d_6_91) ++ (stop_d_6_92 ++ stop_d_6_93)) ++ ((stop_d_6_94 ++ stop_d_6_95) ++ (stop_d_6_96 ++ (stop_d_6_97 ++ stop_d_6_98)))) ++ (((stop_d_6_99 ++ stop_d_6_100) ++ (stop_d_6_101 ++ stop_d_6_102)) ++ ((stop_d_6_103 ++ stop_d_6_104) ++ (stop_d_6_105 ++ (stop_d_6_106 ++ stop_d_6_107)))))) ++ (((((stop_d_6_108 ++ stop_d_6_109) ++ (stop_d_6_110 ++ stop_d_6_111)) ++ ((stop_d_6_112 ++ stop_d_6_113) ++ (stop_d_6_114 ++ (stop_d_6_115 ++ stop_d_6_116)))) ++ (((stop_d_6_117 ++ stop_d_6_118) ++ (stop_d_6_119 ++ stop_d_6_120)) ++ ((stop_d_6_121 ++ stop_d_6_122) ++ (stop_d_6_123 ++ (stop_d_6_124 ++ stop_d_6_125))))) ++ ((((stop_d_6_126 ++ stop_d_6_127) ++ (stop_d_6_128 ++ stop_d_6_129)) ++ ((stop_d_6_130 ++ stop_d_6_131) ++ (stop_d_6_132 ++ (stop_d_6_133 ++ stop_d_6_134)))) ++ (((stop_d_6_135 ++ stop_d_6_136) ++ (stop_d_6_137 ++ (stop_d_6_138 ++ stop_d_6_139))) ++ ((stop_d_6_140 ++ stop_d_6_141) ++ (stop_d_6_142 ++ (stop_d_6_143 ++ stop_d_6_144))))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)) (LevelN_append (LevelN_append stop_l_6_13 stop_l_6_14) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_18 stop_l_6_19) (LevelN_append stop_l_6_20 stop_l_6_21)) (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_27 stop_l_6_28) (LevelN_append stop_l_6_29 stop_l_6_30)) (LevelN_append (LevelN_append stop_l_6_31 stop_l_6_32) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 stop_l_6_37) (LevelN_append stop_l_6_38 stop_l_6_39)) (LevelN_append (LevelN_append stop_l_6_40 stop_l_6_41) (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_45 stop_l_6_46) (LevelN_append stop_l_6_47 stop_l_6_48)) (LevelN_append (LevelN_append stop_l_6_49 stop_l_6_50) (LevelN_append stop_l_6_51 (LevelN_append stop_l_6_52 stop_l_6_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_54 stop_l_6_55) (LevelN_append stop_l_6_56 stop_l_6_57)) (LevelN_append (LevelN_append stop_l_6_58 stop_l_6_59) (LevelN_append stop_l_6_60 (LevelN_append stop_l_6_61 stop_l_6_62)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_63 stop_l_6_64) (LevelN_append stop_l_6_65 stop_l_6_66)) (LevelN_append (LevelN_append stop_l_6_67 stop_l_6_68) (LevelN_append stop_l_6_69 (LevelN_append stop_l_6_70 stop_l_6_71))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_72 stop_l_6_73) (LevelN_append stop_l_6_74 stop_l_6_75)) (LevelN_append (LevelN_append stop_l_6_76 stop_l_6_77) (LevelN_append stop_l_6_78 (LevelN_append stop_l_6_79 stop_l_6_80)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_81 stop_l_6_82) (LevelN_append stop_l_6_83 stop_l_6_84)) (LevelN_append (LevelN_append stop_l_6_85 stop_l_6_86) (LevelN_append stop_l_6_87 (LevelN_append stop_l_6_88 stop_l_6_89))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_90 stop_l_6_91) (LevelN_append stop_l_6_92 stop_l_6_93)) (LevelN_append (LevelN_append stop_l_6_94 stop_l_6_95) (LevelN_append stop_l_6_96 (LevelN_append stop_l_6_97 stop_l_6_98)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_99 stop_l_6_100) (LevelN_append stop_l_6_101 stop_l_6_102)) (LevelN_append (LevelN_append stop_l_6_103 stop_l_6_104) (LevelN_append stop_l_6_105 (LevelN_append stop_l_6_106 stop_l_6_107)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_108 stop_l_6_109) (LevelN_append stop_l_6_110 stop_l_6_111)) (LevelN_append (LevelN_append stop_l_6_112 stop_l_6_113) (LevelN_append stop_l_6_114 (LevelN_append stop_l_6_115 stop_l_6_116)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_117 stop_l_6_118) (LevelN_append stop_l_6_119 stop_l_6_120)) (LevelN_append (LevelN_append stop_l_6_121 stop_l_6_122) (LevelN_append stop_l_6_123 (LevelN_append stop_l_6_124 stop_l_6_125))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_126 stop_l_6_127) (LevelN_append stop_l_6_128 stop_l_6_129)) (LevelN_append (LevelN_append stop_l_6_130 stop_l_6_131) (LevelN_append stop_l_6_132 (LevelN_append stop_l_6_133 stop_l_6_134)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_135 stop_l_6_136) (LevelN_append stop_l_6_137 (LevelN_append stop_l_6_138 stop_l_6_139))) (LevelN_append (LevelN_append stop_l_6_140 stop_l_6_141) (LevelN_append stop_l_6_142 (LevelN_append stop_l_6_143 stop_l_6_144))))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 3474 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w5,w0,w3,w108,w19,w34,w309,w342],[w313,w5,w0,w3,w108,w19,w34,w309],[w955,w5,w0,w3,w19,w34,w309],[w750,w5,w0,w3,w19,w34,w309],[w58,w5,w0,w3,w19,w34,w309,w342],[w313,w58,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w19,w32,w309],[w5,w0,w3,w19,w32,w309,w342],[w313,w5,w0,w3,w19,w32,w309],[w5,w0,w3,w19,w32,w309,w403],[w373,w5,w0,w3,w19,w32,w309],[w5,w0,w3,w27,w19,w34,w309,w393],[w373,w5,w0,w3,w19,w34,w393],[w751,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w753,w19,w34,w309],[w754,w5,w0,w3,w27,w19,w34,w309],[w754,w5,w0,w3,w19,w34,w403],[w373,w754,w5,w0,w3,w19,w34],[w956,w5,w0,w3,w27,w19,w34,w309],[w313,w12,w5,w3,w27,w19,w34,w309],[w12,w5,w0,w3,w424,w19,w34,w309],[w372,w12,w5,w0,w3,w19,w34,w309],[w373,w12,w5,w0,w3,w19,w34,w342],[w478,w12,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 499 [2393258106060021235,7137760476620934437,17128715734463792822,12862029103129610416,12804212660384219569,6611396613194999992,7803347114565964128,1351865642539887724,4950787091396752273,2438732120707044527,14277243425237995285,13837503576120818799,17343839012485904564,8054129053067328346,12626750867318520828,13028402703686122294,6920555655404569795,3710850588460121340,3521598353338817612,8500701527815356601,8054181578885468639,9880317293858077692,5515655255031931787,3682549331091213451,4595695683331362294,14067841707586482278,14179786525839694068,12804215872626880692,3691605202515996848,3408822356221660043,2158420517594747977,8188071372914555129,5219976821213722799,4637511786447680104,4187770164193638084,1612618711066877431,7737433807020049458,13057065632097236662,14325314582425574200,12804215401378591154,15155828093500053688,3612778790054536452,1955461308799280674,3846371366980989483,13310003730227273734,1531700750535564120,7715143021581873461,4679855688043858847,17705250296444659442,18425851614890158365,17968016647340661277,8552234522842741277,9358368933853879657,500361076216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w12,w5,w0,w3,w390,w19,w34,w309],[w313,w12,w5,w0,w3,w19,w34,w403],[w373,w313,w12,w5,w0,w3,w19,w34],[w957,w5,w0,w3,w19,w34,w309],[w400,w12,w5,w0,w3,w19,w34,w309],[w373,w755,w5,w0,w3,w19,w34,w309],[w755,w5,w0,w3,w19,w34,w309],[w12,w5,w0,w444,w3,w19,w34,w309],[w373,w12,w5,w0,w3,w388,w34,w309],[w12,w5,w0,w3,w388,w34,w309],[w373,w12,w5,w0,w3,w19,w375,w309],[w12,w5,w0,w3,w19,w375,w309],[w317,w0,w3,w19,w34,w309],[w0,w2,w3,w29,w34,w309],[w0,w2,w3,w19,w404,w309],[w0,w2,w3,w19,w34,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 426 [10876864246980345167,16152029163415458319,17883548593650540016,12990270747676597109,12882209998838838118,12745805034493755825,16081332972055894833,12649391940620679313,7736446693938504123,7225580694082577166,13020433379602717548,1612618709520312305,17976109909811508061,13090548729281026333,2592345708926009592,17922274798675016079,10037269624903117603,13235971052529310683,2159629452872763576,68317750717102090,6699700362256788363,4259188205622860701,17705197173566790831,4259004408235629085,1962473753185202618,16094487497861345051,17661843058585614513,11664071365595200029,206795164395183612,17311726179743106736,16076597204876833539,13668952407520426929,702475640844787185,10031908211684138910,3657449776952850611,17921161982110707903,8943577877334137782,216344434536959771,13969935179995719920,16103843184517013003,13242773901908243840,17690385061457555896,12933418374290692109,12941079352395926328,12804507297392345531,2016519657162848200,11219578282297196731,10066664163787406143,17418586026007019291,4085762367026076595,12813267866039202587,4403949457547153905,6709792475350797083,4468134037763755803,3476746330770169899,3106957846071391019,6468458461995]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w411,w0,w2,w3,w19,w34,w309],[w411,w0,w2,w3,w19,w34],[w30,w2,w3,w27,w19,w34,w309],[w313,w30,w2,w3,w19,w34,w309],[w30,w0,w2,w3,w19,w34,w309,w403],[w373,w30,w0,w2,w3,w19,w34,w309],[w18,w0,w2,w3,w27,w19,w34,w309],[w18,w2,w3,w27,w19,w34,w309],[w538,w2,w3,w27,w19,w34,w309],[w0,w2,w3,w27,w19,w34,w309,w342],[w313,w0,w2,w3,w27,w19,w34,w309],[w313,w2,w3,w27,w19,w34,w309],[w0,w2,w477,w3,w27,w19,w34,w309],[w0,w2,w3,w27,w19,w34,w309,w403],[w496,w0,w2,w3,w27,w19,w34,w309],[w373,w0,w2,w3,w27,w19,w34,w309],[w0,w2,w3,w424,w27,w19,w34,w309],[w0,w2,w3,w424,w19,w34,w309],[w0,w2,w3,w27,w19,w34,w309,w616],[w461,w0,w2,w3,w27,w19,w34,w309],[w372,w0,w2,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 471 [2466120380685783264,52296123017580467,10727797563459367694,13514119113356145518,2202788609301526923,12806189755573856499,17501194026974452636,18203440426388598045,11285769478175503305,1961515048136122315,16108176428695138739,16069702742536469713,16188462299359346129,4431787450971324848,4598701889239773619,2157472569859214219,16083201863404165918,1005024954814428129,17357040149673860905,845462878487609286,4268005724932539056,16275796602642244096,10956687800360902132,17978615079883673823,10316506440312789005,15122927148837315516,16275866245391064575,16113349475046645512,12735928774587628257,16275888360929489595,13164550275032023813,4296219510344719160,13310585627251175859,122086953081237937,17897040906977217807,140138812610187037,1093546918611471630,4263707884791058685,17879169751473846303,4548058319361474693,17428809788529373663,1099123676859538933,17866306614729441839,17479096459343400733,1007575824407065195,5557693522391392202,12879093935527552210,2158276045575949811,11592145384133269951,1007857296509373948,16136148966413643978,16136148975003570129,16108257387023966210,17578396927898022146,13857626575974171359,17799033907612495352,16082399568226082803,17982923832702139873,652425869169392038,17999704342882617647,2443602567832882973,18129187218482130976,2160808326902434571,13804254334884634623,3238615459622259718,207038383879029471,18392648298962820604,12695077626225614893]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w372,w0,w2,w3,w19,w34,w309],[w0,w958,w3,w19,w34,w309],[w0,w2,w3,w426,w19,w34,w309],[w28,w18,w2,w3,w19,w34,w309],[w28,w313,w2,w3,w19,w34,w309],[w28,w0,w2,w477,w3,w19,w34,w309],[w28,w0,w2,w3,w19,w34,w309,w403],[w496,w28,w0,w2,w3,w19,w34,w309],[w28,w373,w0,w2,w3,w19,w34,w309],[w788,w0,w2,w3,w19,w34,w309],[w18,w0,w2,w3,w19,w34,w309,w762],[w18,w0,w760,w2,w3,w19,w34,w309],[w0,w760,w2,w3,w19,w34,w309],[w18,w538,w2,w3,w19,w34,w309],[w18,w0,w2,w3,w19,w34,w309,w342],[w18,w313,w0,w2,w3,w19,w34,w309],[w18,w313,w2,w3,w19,w34,w309],[w18,w0,w2,w3,w19,w34,w309,w403],[w373,w18,w0,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 452 [12743329393153762777,10430266065849121951,17983067623122984907,13527614190681717010,12684876309159910588,12740651464255778822,13765535804898718689,16802381212959714824,17951579143518382896,14631064443886838061,705829001518645433,121750229034540531,12937434470750063600,1953170201548550961,4696677286042251487,436573267487207859,265735399761752141,17392644420256348418,17388185272365174548,17515890172723552020,144698887606640685,2158933820426084109,17875595727918522335,233828820884164909,16112484267536300290,13696254662929153042,13813444317066899262,2177825440621394744,4115044970327149451,9155557318907244979,3313926960342507002,10030129838097919250,4147917550072898271,13527602799383027187,1038975357109116092,8980089842178383769,14668434816519054047,2203158178300437215,17334968466323258163,13527602374726590980,10646141044918186930,16069021788646869282,16135005418196565936,16077293157977295906,6710984818624163504,15646135275421314816,3062324617989191972,9836377849818894,17420168803898866475,16078678799423314957,3665914900870959394,16078745661156306416,1004796257434990016,16076740110928773148,1005484551028208064,13897928190048919324,2157841875910528501,12101228471205945230,3665769391627050483,3582387964294147573,4402674]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w428,w0,w3,w19,w34,w309],[w0,w2,w3,w348,w19,w34,w309],[w662,w0,w2,w3,w19,w34,w309],[w0,w2,w3,w324,w34,w309],[w0,w2,w3,w19,w327,w309],[w538,w2,w3,w19,w34,w342],[w313,w538,w2,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 376 [10504958393939571200,2025654202112526635,9452483734837271611,16085498579382933472,3139617226348165426,4306336189242335163,851245347780633131,13412528097813782302,12748521893296004875,18139285489144216534,14397930627131237165,12773016702219763639,234995477059805840,18086516536774962691,10530272661769008011,4107312584303063088,10606456007937864559,17428664527901170459,12745323345193405952,16198055896232693250,4818730518980719281,13551261952550879478,3152799782699970754,14395686677173243851,11436964781201686192,906399967356726059,16974826417965122271,2157470722300652331,842420254917320735,4255353537259515662,1121924846661644768,881351972571787507,18209094599341488955,16937118710671227696,12950641500017672927,3310372512734112659,12951993242409036788,379110695737884819,4603309987213556558,3110613098532299440,10531951427873286971,16775503039507246,14649653522174004745,12838393313218892256,12879093935570662035,12879093935590128819,956]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w428,w538,w3,w19,w34,w309],[w538,w2,w3,w348,w19,w34,w309],[w662,w538,w2,w3,w19,w34,w309],[w538,w2,w3,w324,w34,w309],[w2,w3,w324,w34,w309],[w538,w2,w3,w19,w327,w309],[w2,w3,w19,w327,w309],[w373,w0,w2,w3,w19,w34,w342],[w0,w2,w657,w3,w19,w34,w309],[w478,w0,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 474 [3106519166724718624,13988677085817281595,13348106701514714625,10645591099180825522,12951423147788384546,2164265159566209570,16121480746543174367,1009741862599000658,14680533021588267497,14644346698624375243,5971715637388065739,3151318157643360513,17334515671543565115,16160373396933186861,13487877227197365424,648742352940944315,311556575503507214,2163507792137028272,10827462263843250123,16945799310790464185,14680521761418220217,13342806281786539696,12876018644467563454,13551261980184800146,13241347901429367026,16337950913480162482,13353981570864983538,3142592604611620348,5971708432138156331,13371946753350512125,17356878658895123122,12817338195299546413,17667053654636834299,14103466096120052480,16409309144025895856,13599954641293652162,12739482398773427102,4268264091471105724,12902585280679063801,4265186695998323635,13527655438567542731,12782023910065225263,2751131735373331356,10643054558125620783,2621903270214611897,16081059241978585823,16085598025987307362,11813687488838613346,12840574611589608114,16082515829419877043,12745779698914243313,863339552509684518,12906792125162631963,16072901914062029489,13813299543495879522,17481550985954571184,12948608404047216413,2964252745251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w780,w3,w19,w34,w309],[w0,w2,w3,w489,w19,w34,w309],[w0,w2,w908,w3,w19,w34,w309],[w313,w0,w2,w3,w390,w19,w34,w309],[w0,w2,w3,w390,w19,w34,w309],[w313,w369,w0,w2,w3,w19,w34,w309],[w369,w0,w2,w3,w19,w34,w309],[w313,w0,w2,w3,w19,w34,w403],[w373,w313,w0,w2,w3,w19,w34],[w313,w2,w3,w390,w19,w34,w309],[w313,w369,w2,w3,w19,w34,w309],[w0,w2,w477,w3,w439,w19,w34,w309],[w0,w2,w3,w439,w19,w34,w309],[w920,w0,w2,w477,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 446 [16005810532217023232,12876549869333585451,194745638529852083,155007410327642171,12880209325711340208,4259878253725007794,2449987895711244331,12910688734712083051,1957713309942788287,17866306635122717219,15946967662234497581,16297953045705006576,4475997569841902303,3313448327364604418,7723902994024161238,16121685557126195981,8970321192484208482,803661573546511355,16088878717431906848,153284073105519986,13290930829245492722,689669628701306915,9580016685927304739,8277487745836348127,8277364536319652666,3674992421851149115,13309045034804769247,9579640532801532344,3612363784761488267,17448900743576859315,12948608361365982749,4268052536857985539,1011404611525491497,10533201406105524483,11150854466040946619,16111680012697547305,14685037422931998177,11497864939943211497,12963938236585712560,13527602416005725115,13524347698915619762,11498587735645199292,17357487164505132688,13487041906940123181,10529481675266272187,14680496510919752526,16372886954986748347,10773418759725759411,10589852146250781433,9430370691248564527,8659842364716076979,10965694448540353247,3337981952735]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w373,w0,w2,w477,w3,w19,w34],[w0,w2,w477,w3,w19,w34,w403],[w718,w2,w3,w19,w34,w309],[w400,w0,w2,w3,w19,w34,w309],[w400,w2,w3,w19,w34,w309],[w0,w475,w2,w3,w19,w34,w309],[w475,w2,w3,w19,w34,w309],[w630,w2,w3,w19,w34,w309],[w0,w761,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 299 [3682705041219330713,10600096434096407263,16078724898372069659,1957706012368516738,4288235137477632539,3310907550773457330,12700118573783507144,4263548880653890018,938555681401867819,4268018245252676361,17861802978793627659,2174015920456859421,3108241184894623291,16124626069748769378,4484246210497871234,16407144163832890082,16289004435372973603,3312044802333090482,2428482199857836913,12898369131860665886,50581592542982847,16730294526960082978,17779989441761389371,12818284350587236653,12910468501285511201,16335596753961229105,12889349678855904800,3653311208957828611,3115131031445943067,1165855223670432270,2178364798590784223,12876683224080704027,3115965047876819762,6468458461995]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w2,w3,w386,w34,w309],[w0,w2,w3,w19,w476,w309],[w496,w373,w0,w2,w3,w19,w34],[w373,w0,w444,w2,w3,w19,w34,w309],[w0,w444,w2,w3,w19,w34,w309],[w373,w385,w0,w2,w3,w19,w34,w309],[w373,w0,w405,w3,w19,w34,w309],[w0,w405,w3,w19,w34,w309],[w373,w0,w2,w3,w388,w34,w309],[w0,w2,w3,w388,w34,w309],[w373,w0,w2,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 427 [12939173726160630322,503877256225075682,17501581002188468915,3954739001623784379,16335577492142350130,12900277603351638449,12876321416054778674,3310602496440972210,17488096253172380344,10583215140884374203,3110618567459861170,689809075753589531,10583275703255621469,3617121207313837558,1359893770817470361,11138210677435120571,2451759536880180585,14496507481788239792,17430569932189176543,16071708795929094445,11736323427362263458,2711976127285293251,7719956982801494249,13373055225331626210,9956892223683046898,13525170158949055385,10524512531590724795,11222050745101447694,16275844826108697791,5993723837087231481,18132300494966537003,4317313760170592813,11345376230903771801,12879091153968401805,4254544836456754675,16085498579382932009,13339144480422228402,13020714849450982322,16110416158426014387,68320988107871634,11507227796952815915,12889244518077824185,7124585469897341334,13525068974826147478,2157240868536294332,3665878617050767278,13308945574590623222,13487712105207115260,8515729349439959775,1092968407892883755,71128196446667440,1006489519636073259,14693888776877362105,18425034752610448057,3110746826083339309,16111507680986344345,3312841431533065378,10786930054325484426,11027973237877111737,16827187608336175199,13532115368401564596,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w2,w3,w19,w375,w309],[w5,w0,w1,w27,w19,w34,w309],[w5,w0,w3,w1,w19,w34,w309,w342],[w313,w5,w0,w3,w1,w19,w34,w309],[w793,w5,w0,w3,w19,w34,w309],[w5,w0,w21,w27,w19,w34,w309],[w5,w0,w21,w3,w19,w34,w309,w342],[w313,w5,w0,w21,w3,w19,w34,w309],[w5,w0,w3,w19,w455,w309],[w457,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w341],[w313,w5,w0,w3,w19,w34,w341],[w454,w5,w0,w3,w19,w34,w309],[w5,w0,w774,w3,w27,w19,w34,w309],[w5,w0,w774,w3,w19,w34,w342],[w313,w5,w0,w774,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 482 [207093143853621165,15640428878804102648,4336399907337215675,10821573458164761311,15768152169471801659,13464834604686619578,13535865491892657331,14487503529625837499,14042148646164871627,4295227617723354613,3895114195447552315,3472727431481702838,13936321837557029646,13014101217753804898,3943379329302686521,13070924033030030863,7797145711575183590,1968854544187190709,10606754209577091807,11208205046178339251,11605797797090779411,12406847511640334106,17616888632196508177,7619460409413717037,17303048507531386731,843282196994718765,1228932615954805038,12820092596971553503,2170667811062164985,16870003849113443851,1252038106394572129,3201052504781182662,16083290027707149482,2786122107829968066,12813549359331249152,13295528000827984966,9411567900976607408,5220748249413207928,10118750744870020936,14371767947846140992,8613172985321120786,3997089611003835204,16070568402208977124,11948858074516432082,7089160714545012261,13380689632647332418,2432985799783989938,6152111372527942435,817318877787996710,4974728631016854027,8887522772487319026,411434329778903893]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w5,w0,w3,w775,w19,w34,w309],[w5,w0,w3,w19,w451,w309],[w8,w5,w538,w3,w27,w19,w34,w309],[w8,w313,w5,w3,w27,w19,w34,w309],[w8,w5,w0,w3,w424,w19,w34,w309],[w372,w8,w5,w0,w3,w19,w34,w309],[w8,w5,w0,w3,w426,w19,w34,w309],[w28,w8,w313,w5,w3,w19,w34,w309],[w8,w5,w0,w3,w348,w19,w34,w309],[w8,w5,w0,w3,w324,w34,w309],[w8,w5,w0,w3,w19,w327,w309],[w373,w8,w5,w0,w3,w19,w34,w342],[w478,w8,w5,w0,w3,w19,w34,w309],[w8,w5,w0,w3,w489,w19,w34,w309],[w539,w8,w313,w5,w3,w19,w34],[w8,w5,w0,w3,w390,w19,w34,w309],[w8,w313,w5,w0,w3,w19,w34,w403],[w373,w8,w313,w5,w0,w3,w19,w34],[w5,w0,w959,w3,w19,w34,w309],[w8,w400,w5,w0,w3,w19,w34,w309],[w373,w343,w5,w0,w3,w19,w34,w309],[w343,w5,w0,w3,w19,w34,w309],[w8,w5,w0,w444,w3,w19,w34,w309],[w373,w8,w5,w0,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 492 [14166977209937486781,4086232516222807361,3201175170615206683,12805443577348627227,12902585268560246961,1011934075112453088,8868134921190956827,4274958047412035451,13236395402321017628,4259098044602716657,1294135216705762587,10097804005298216763,2865098107718072498,17465628831028948466,18320479898060524845,6658209993637410531,6464189072993533947,17121281461945002857,2749055716570274715,193662164532797373,14825208525786668075,3100033841692785328,908421572178526448,6695547095749516380,12683895064915303579,8911387728213195523,393877770233949051,11235526608300339259,17000134127253232396,12684620208324516844,13383522575786569731,13381933726499155449,13961752703109871209,13144708357038913969,18243502174345440758,3110580259935936256,4261164055500307259,980493576393534267,2029351480484855165,2174659052284434864,2789476559095008809,3934781255773725454,1953485184428633187,2549343243042757404,13125378736351488795,16347848642119493302,7364004532804516018,13164131024624118683,3201175170616411654,11185168058252270363,12905963804364944099,10055160396669426489,10046236327217424054,67571086422893279,169139618446219]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w8,w5,w0,w3,w388,w34,w309],[w373,w8,w5,w0,w3,w19,w375,w309],[w8,w5,w0,w3,w19,w375,w309],[w0,w774,w3,w1,w19,w34,w309],[w8,w0,w1,w27,w19,w34,w309],[w8,w0,w3,w1,w19,w34,w309,w342],[w8,w313,w0,w3,w1,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w960],[w793,w8,w0,w3,w19,w34,w309],[w0,w21,w3,w19,w34,w309,w341],[w8,w0,w21,w27,w19,w34,w309],[w8,w0,w21,w3,w19,w34,w309,w342],[w8,w313,w0,w21,w3,w19,w34,w309],[w8,w0,w3,w19,w455,w309],[w8,w0,w3,w19,w34,w309,w777],[w8,w457,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 475 [5443597729570458507,4362753885922384779,12686359717806966923,10042054497163477234,17919840006998372367,11338953552490061568,12514688743717920539,1986284063079480091,1980206842444921614,8193650491823954748,1994280642742524759,12473753925165198638,3314036758938365211,16839758226585762590,3611378667396739632,13250398292493961998,795768383317369008,7161631273596455819,16357928936777419675,10245119268923947184,7616063827670887174,1124608746983109275,184135158274406838,2463947469271243675,12840385618924646947,2356156330507182769,13164274545246477067,12550961213220264966,16076613770603629451,13334649082144209890,12837713811149633977,16071996369008499513,4459371833089637602,16347955795295443726,3918325983231389886,3472338755438130075,16347955713106742030,17500736586347896639,17500822923256116017,3312030512165364658,17500824993787190095,17500986150240465365,12734194988115426502,3313207535473505264,1022865630838000590,11177401089181397279,12818211207680029407,1950605856661713376,16293490785988948255,14997126594457642544,18098597674132595249,2427635959922343858,10440309718146478946,6925727209108664547,17500860261492307506,12804209553192827067,12914338972136502064,1862819951025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w774,w3,w19,w34,w309,w341],[w8,w0,w3,w27,w19,w34,w309,w341],[w8,w0,w3,w19,w34,w341,w342],[w8,w313,w0,w3,w19,w34,w309,w341],[w8,w313,w0,w3,w19,w34,w341],[w373,w8,w0,w3,w19,w34,w309,w341],[w454,w8,w0,w3,w19,w34,w309,w341],[w454,w8,w0,w3,w19,w34,w309],[w8,w0,w774,w3,w27,w19,w34,w309],[w8,w0,w774,w3,w19,w34,w342],[w8,w313,w0,w774,w3,w19,w34,w309],[w8,w313,w0,w774,w3,w19,w34],[w8,w0,w3,w775,w19,w34,w309],[w8,w0,w3,w19,w451,w309],[w373,w8,w0,w774,w3,w19,w34,w309],[w8,w0,w3,w29,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 417 [2029763557707067618,2465353447617797131,7352983096472416927,17500860668522210971,2027336880327155502,7089259804155915163,4463676025192297394,12838393311374549760,11250660813286977715,13898787699158080667,3006638502303087033,1170356119940743986,17992445702163324827,12899399617968087101,4464408651543198921,11500842589204187984,3739662660283010594,13310599470464658694,3678987006399066303,3581359983778980642,278941968102533619,12804211144266558258,4465530560291338424,17416439128376777584,7089169058592755773,2025665025319902210,1016858100790664347,11172035790868622387,16267032667963038502,11245095806602484577,6655250452011031580,13187629445252385547,14536216481191968249,14757201534257069249,126271434562681811,12937465390050516077,863437186901220913,12805461238251985691,12902585267754940593,800706198149918896,16073894324946803470,279062768759979267,12808713562376442364,2022663521879306689,12808553020639002911,14844954221432386528,12809112702021549556,16265282072080483073,8081500339]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w8,w0,w3,w19,w404,w309],[w8,w0,w3,w19,w34,w309,w578],[w8,w0,w3,w19,w34,w578],[w8,w411,w0,w3,w19,w34,w309],[w8,w411,w0,w3,w19,w34],[w8,w0,w7,w3,w27,w19,w34,w309],[w8,w538,w3,w27,w19,w34,w309],[w8,w0,w3,w27,w19,w34,w309,w342],[w8,w313,w0,w3,w27,w19,w34,w309],[w8,w313,w3,w27,w19,w34,w309],[w8,w0,w3,w27,w19,w34,w309,w403],[w373,w8,w0,w3,w27,w19,w34,w309],[w8,w0,w3,w424,w27,w19,w34,w309],[w8,w0,w3,w424,w19,w34,w309],[w8,w0,w3,w27,w19,w34,w309,w616],[w8,w0,w3,w19,w34,w309,w616],[w461,w8,w0,w3,w27,w19,w34,w309],[w461,w8,w0,w3,w19,w34,w309],[w372,w8,w0,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 384 [11398628111638474800,2522611843106291227,2464351035892049458,18099881905581371827,121792950708607787,7943751823823929870,12804211691851264802,3702910736326111778,13312556051696983600,16154412626568331192,2169361228313075250,12818121992238727651,16264155897094320616,1431968889410533571,1431866546713238272,16072799446916337153,17446961727727862291,17578690573749915149,1365192274905870653,13844102119677773,16108404385196151775,16081775732919761122,10465793873311892447,4674608368211063347,17487826937126850047,18392946967961583933,16136747101309629453,17510626406265913152,2467393355068346941,4463088061318839795,7079079949589515074,4463825060306035679,16112580297528434562,1431916191663652594,17375976987065138676,16072216069317288509,17952437780956969507,2585015874799001362,2391174061690535408,14263502224607308642,3108244272524276658,2466577455981245179,13924560977602159583,7359670261872999922,2503916730961769248,4259330065549691899,13624478656655991355,4090029010768044979,233609186438751199,16110006925327064971,3875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w372,w8,w0,w3,w19,w34,w309],[w8,w317,w0,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w470],[w8,w0,w3,w426,w19,w34,w309],[w28,w8,w18,w19,w34,w309],[w28,w8,w313,w3,w19,w34,w309],[w28,w8,w0,w3,w19,w34,w309,w403],[w28,w373,w8,w0,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w762],[w8,w0,w760,w3,w19,w34,w309],[w8,w18,w0,w3,w19,w34,w309,w342],[w8,w18,w313,w0,w3,w19,w34,w309],[w8,w0,w780,w3,w19,w34,w309],[w8,w0,w3,w348,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 411 [7148302286587117046,5715980485264621046,14354062025254895549,3737719392625180149,14068677011189218809,8039556388776391647,4467346392058034586,3734381498758061828,12905971500945980686,3460654243758971697,10055407011605624502,16076613835280817147,16184567293658837571,12989470941821731632,266211719974494641,2464950996686471726,13813379169783101871,6958065481723624226,17497877899870058139,6655471340214279954,834359967470259195,4890825898632404736,17599502486305259004,1948649313318994688,4917350380253121342,3404966510792214655,12914557635895343536,17296040144436852920,16074822579807813133,2159441796844614227,276109499087843884,860520722441917407,4989411813200577503,3582142773200240112,17302958677274535458,2499976089375546309,1948687215860316971,3906354067481727778,17965948748965115888,13498378777341764925,863560330335567352,1953406917606724575,2934290533983652619,16082362511956464607,16074176952040357715,4465974199701077824,13675670379578786566,2787761300245177017,2522050976032948331,2359801211552621535,13631054029632768827,4465284513536784816,7196547961451700006,14253812985228574197,13358766687368822709,16115636422679111408,2915]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w8,w0,w3,w324,w34,w309],[w8,w0,w3,w19,w327,w309],[w8,w538,w3,w19,w34,w309,w342],[w8,w538,w0,w477,w3,w19,w34,w309],[w8,w538,w0,w3,w19,w34,w309,w403],[w496,w8,w538,w0,w3,w19,w34,w309],[w373,w8,w538,w0,w3,w19,w34,w309],[w8,w313,w0,w3,w19,w34,w309,w342],[w8,w313,w3,w19,w34,w309,w342],[w8,w0,w477,w3,w19,w34,w309,w342],[w8,w0,w3,w19,w34,w342,w403],[w373,w8,w0,w3,w19,w34,w309,w342],[w373,w8,w0,w3,w19,w34,w342],[w8,w0,w657,w3,w19,w34,w309,w342],[w478,w8,w0,w3,w19,w34,w309,w342],[w478,w8,w0,w3,w19,w34,w309],[w8,w428,w0,w3,w19,w34,w309],[w8,w0,w3,w489,w19,w34,w309],[w539,w8,w313,w3,w19,w34,w309],[w539,w8,w0,w477,w3,w19,w34,w309],[w539,w373,w8,w0,w3,w19,w34,w309],[w8,w313,w961,w0,w3,w19,w34,w309],[w8,w788,w313,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 489 [11194993596412510448,16959601730597444620,13889118708164238172,7196688699129644485,4467399168666500797,2827686409147768583,13890720619700674316,392903794116918965,14537278468352049935,14897566438235490736,16150257839892253118,8592288379576991227,16111414356038153183,18191129297991678579,16091923037512783677,16072479590809915251,15051007037765894531,2027114622082743995,2315096942494068960,9502351501166937055,153126450951795638,16590684222754327151,17327667674749329291,4463840616343820349,11169639825474001863,4463252214856802268,4463681567878745272,15896336407310838535,9502328598808309552,7196509126438809806,2010643896982560567,12808831137218570287,17440539143357465523,16645172250745149,2171460559083766751,12826287071018302236,12872397014275699378,9072219458839219,17488765839446982130,665959434886535485,17994294899754221042,11815919158917372221,14501021526443922399,16138930257972297615,17942216820840595091,11817321396604631087,11808172320191934478,1018257577565483456,4465794292746173942,18096027556115408426,4464091834028350556,16076755702965799754,4464654787895227155,16078441373585629034,4465780686006908835,13380697733195759786,14101273681908058546,11182445256501215777,12732185983987987228,14297639505046391216,11212558637914136074,16193323527818668470,11808204211685572081,18112454035069615613,2525124376981135115,10502441876076093234,14573072816463887856,4463071301040464384,16110416190369935947,4580886358238557843,12961125923476851130,698663340007343030,16115354975699145465,14515]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w8,w313,w0,w3,w390,w19,w34,w309],[w8,w0,w3,w390,w19,w34,w309],[w372,w8,w313,w0,w3,w19,w34,w309],[w8,w313,w369,w0,w3,w19,w34,w309],[w8,w313,w0,w477,w3,w19,w34,w309],[w8,w313,w0,w3,w19,w34,w309,w403],[w8,w313,w0,w3,w19,w34,w403],[w496,w8,w313,w0,w3,w19,w34,w309],[w373,w8,w313,w0,w3,w19,w34,w309],[w373,w8,w313,w0,w3,w19,w34],[w8,w0,w3,w439,w19,w34,w309],[w8,w0,w477,w19,w34,w309,w403],[w8,w0,w959,w3,w19,w34,w309],[w8,w718,w0,w3,w19,w34,w309,w403],[w8,w400,w0,w3,w19,w34,w309,w403],[w8,w400,w0,w3,w19,w34,w309],[w373,w8,w0,w3,w19,w34,w309,w403],[w373,w8,w0,w19,w34,w309,w403],[w789,w0,w3,w19,w34,w309],[w8,w0,w475,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 443 [1431921703437155833,940410575559454760,17659704422436339069,4463401232884565565,12961284127469068115,18103906125607550460,17348955432116051195,17493070577857666109,2115634046424792125,9437226908539286428,4465707424376472543,17986440393994264403,14114004840770040788,17304796574607442683,85290413037949245,12961086721721545695,2991479969451836148,11178774568284446466,2237710606712119963,17356591614502425567,17883555467999776241,17433679515920366653,14038809821813088013,17569631782251806201,16078456486741925762,7799657311319475667,14735001691983003120,14114009918893407730,17994646743476420095,18146092527818878269,16079820736298011965,3423578852696456659,1026253783115316728,10655404319299100895,4450646714624484336,17546864591185836079,13310586488034342546,2321521905309184433,12803944540708778800,2427916489561927857,3617264830471462670,2536901164882869746,13128953550978706178,12808714256626792639,12804637686823432625,16080997738047125681,2315630803459093475,16315247007186821743,13098103446416740098,51197519014523071,17447881598643859490,16108881052040130109,4466414005308488163,13755083066424816590,17572796149309580081,13159301641569100464,14114015316563604403,7725558895256712127,3137754582968577251,7940642048319364635,12804211691851264802,13118459813530087970,2175840287865596710,9502346840818551595,10055406776666944042,1946153221048962043,28422371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w8,w475,w3,w19,w34,w309],[w8,w630,w3,w19,w34,w309],[w8,w0,w3,w386,w34,w309],[w8,w0,w3,w19,w476,w309],[w496,w373,w8,w0,w19,w34,w309],[w373,w8,w343,w0,w3,w19,w34,w309],[w373,w343,w0,w3,w19,w34,w309],[w8,w343,w0,w3,w19,w34,w309],[w343,w0,w3,w19,w34,w309],[w793,w373,w8,w0,w3,w19,w34,w309],[w373,w448,w0,w3,w19,w34,w309],[w794,w373,w8,w0,w3,w19,w34,w309],[w373,w8,w0,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 415 [2534087789288516386,17429408539342975971,12908000654284466237,12836017264724652466,3614951248676135346,12804211698037571040,12835736891138617778,12876885499765263905,2501817702087309496,12876690951761023967,12876392431191503281,3328770229263249953,9502346840818551595,3112593050161771052,3108094088258984731,16419912301703537179,13111068358728449569,13255183437204943074,12905947303732457905,13399299106854008377,17572956951740288561,17923451168210418107,16136184150819327805,12755565832718647283,4633626793882963441,351029396396901599,15267054568883752503,5617382775413006136,351175552708960128,4085762317608000315,7740291051573850907,12736101374856933984,12914557586626359729,13382087550097207729,11208111487905905078,15009927674799588575,2584800352229580571,13310879101809801650,10655405786264522225,4464707562948345331,3682591767510168477,16076444729134080991,12904184620975517972,17921253241296648369,9317368972730917197,17419946308442316571,11182925048061862221,3584043828811746803,5755967553670223071,5490397109292318198,10055150719128839391,5616466081738345548,16109625503674735410,12804632882039355795,4464653684587411633,1968721717683871606,442724822157999807,16135133361248609503,4845299412347714291,12848200348234567152,4197281451503002847]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w8,w0,w444,w3,w19,w34,w309],[w372,w373,w8,w0,w3,w19,w34,w309],[w373,w8,w385,w0,w3,w19,w34,w309],[w373,w8,w0,w3,w388,w34,w309],[w8,w0,w3,w388,w34,w309],[w373,w8,w0,w3,w19,w375,w309],[w8,w0,w3,w19,w375,w309],[w5,w30,w0,w22,w19,w34,w309],[w28,w5,w0,w22,w3,w19,w34,w309],[w28,w5,w0,w22,w19,w34,w309],[w5,w538,w0,w22,w3,w19,w34,w309],[w5,w538,w22,w3,w19,w34,w309],[w5,w0,w22,w3,w19,w34,w309,w342],[w539,w5,w0,w22,w3,w19,w34,w309],[w313,w5,w0,w22,w3,w19,w34,w309],[w313,w5,w22,w3,w19,w34,w309],[w5,w0,w798,w22,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 487 [7372224046206180701,17520092455296380779,16132542564835214653,4466871399277788964,18112454034646311020,219307824523829003,17668993511291412272,5620408631293928269,7079079962759629683,17596653580242908127,16119313228313367373,18380561839563865140,17351864549158809719,10073776058135079801,18371273111287690207,1318983701305999693,18029281027737199839,10078561121194730317,1463089632565394315,15295595650196063455,10655404067998944761,17920091058756992506,4572365241800679229,10041952443899639986,279095210688744284,17592150361294895284,17709781307838125373,11363793489987736653,18128078430762075103,10082783271078288189,11352268409417993052,6673529774077632395,14863250773163918559,4962858537049662453,17439308964231510495,16127757451039579965,17880661827716756004,17572898395148759629,310170952978546161,17461827002241733855,12804213492205565261,15267142529826533808,17794811860252225983,16101861763114292557,15110371566559090772,13426601698660315570,17419646140463201777,5616782266305827389,8058432813723344821,17887717611030269438,17776798278301881311,15110370257448959293,17415524328984670642,6881286864005754429,17497439886847636176,7371815163409679949,12803838219844378413,4157730317183693073,7268705212854770097,13359048317188390424,1014383274411739817,4159671750757038512,15687114590604866459,13383043996055367955,17765752725715701241,16090172131781958864,2364361551968779620,991021649073983734,1232892132717350159,16094764791918261471,5138038792670540404,12740952523505990415,17765576562453726217,8421490365799831117,17765688214528869957,6081702457486662864,7268539064531766774,4676597119280352507,1267567549636089444,15190906318405524572,15337506445575887908,5617298588430650868,8421668965791351991,16428508467683970253,13723839475386117391,1601494932]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w5,w0,w798,w3,w19,w34,w309],[w5,w0,w22,w3,w19,w34,w309,w800],[w799,w5,w0,w22,w3,w19,w34,w309],[w801,w5,w0,w22,w3,w19,w34,w309],[w801,w5,w0,w3,w19,w34,w309],[w5,w0,w22,w3,w19,w34,w309,w403],[w373,w5,w0,w22,w3,w19,w34,w309],[w5,w803,w0,w3,w19,w34,w309],[w313,w11,w5,w3,w19,w34,w309],[w11,w5,w0,w3,w19,w34,w309,w403],[w373,w11,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w65,w34,w309],[w28,w5,w0,w3,w65,w34,w309],[w5,w538,w0,w3,w65,w34,w309],[w5,w0,w3,w65,w34,w309,w342],[w539,w5,w0,w3,w65,w34,w309],[w313,w5,w0,w3,w65,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 516 [15895091387585752521,96111469869141593,3201052529994853392,10097569223763215707,8421473259213498822,4746549665769875654,7548179069904834047,799474633342317596,7734378540981406108,13065177175015449963,6580540592495183542,11283015437934298335,10098011227444042185,5463227322612375318,469745831511493780,13295997515138462290,7225463113447248432,12882209998838517969,13093538952187489365,6634195883885549493,346779511541255260,13280546324782828612,4902595763775917260,7615677183605801229,5617324113125016799,1242132439228353528,18425975380571455414,12745478650796953357,1894626299823695028,863525491428136159,5452305724228701098,7363648989819790522,18148340994781011729,16103512358341290507,4463312684130057712,12802127676534509041,5450686650370619924,14681653951522652086,8868347118377356221,1259736075550823647,813827149572832075,827390580043222907,12876555035126496011,16118647944254764983,7111942211335534484,12442596271913118715,17645868260336768223,14612374151792527693,17490455791245594106,841095451281935216,17272067817451817771,13516673674521240240,3146902660064168722,3110610939109321483,16338097234416217260,7896181980104673986,12766345287863040891,1709045229743066615,13239668887072388273,16697601092300027824,16081082322447626928,2196396635250143396,557540045677191116]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w5,w0,w3,w65,w34,w309,w403],[w5,w0,w65,w34,w309,w403],[w496,w5,w0,w65,w34,w309],[w373,w5,w0,w3,w65,w34,w309],[w347,w5,w0,w3,w309],[w5,w0,w3,w27,w19,w34,w309,w805],[w28,w5,w0,w3,w19,w34,w309,w805],[w313,w5,w0,w3,w19,w34,w805],[w804,w5,w0,w3,w19,w34,w309],[w5,w0,w807,w3,w19,w34,w309],[w5,w0,w3,w19,w808,w309],[w962,w5,w0,w3,w27,w19,w34,w309],[w28,w962,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 443 [3652731641426809643,5616546614802038710,17340229841371586329,5410130330787723853,11723198782028518577,854553476549289146,3106413586068644026,12876815167424506699,3110635710720977714,3146550259870301003,4344744260544028462,5450944204577131436,18107615085071125291,16225241003012045355,16369233531963224111,12746078868945888432,11867805383368024548,17273475138484222539,5618159879408281136,5408501200426445690,12288720271435365371,16084519292477967115,13448050514983368852,5408272619454286756,795798253767801374,17501186832328753631,16115204077831008285,5619811598367324052,339100768977336874,6074182350356980959,17298559543198741602,12734069870470220365,6086404460791877104,15079290387274433671,14371767947846140240,11118809807113709122,14256223847359227103,2043907873575824225,7787921491855430926,5056605718634617819,12735798074416082020,12811299183015279312,18017580494603919584,12808736179746470673,14563319535686662997,6501972706322358179,17559850898098204959,5616644393023878417,3829789498562456314,16543075825]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w962,w5,w0,w3,w19,w34,w342],[w313,w962,w5,w0,w3,w19,w34],[w9,w5,w0,w19,w404,w309],[w9,w5,w0,w19,w34,w578],[w9,w5,w30,w0,w19,w34,w309,w342],[w313,w9,w5,w30,w0,w19,w34,w309],[w963,w5,w0,w3,w27,w19,w34,w309],[w28,w9,w5,w0,w27,w19,w34,w309],[w9,w5,w538,w3,w27,w19,w34,w309],[w313,w9,w5,w3,w27,w19,w34,w309],[w9,w5,w0,w27,w19,w34,w309,w403],[w9,w5,w0,w3,w424,w19,w34,w309],[w372,w9,w5,w0,w3,w19,w34,w309],[w28,w5,w95,w0,w3,w19,w34,w309],[w794,w9,w5,w0,w3,w19,w34,w309],[w9,w5,w0,w3,w426,w19,w34,w309],[w28,w9,w5,w538,w3,w19,w34,w309],[w28,w313,w9,w5,w3,w19,w34,w309],[w28,w9,w5,w0,w19,w34,w309,w403],[w28,w373,w9,w5,w0,w19,w34,w309],[w28,w5,w95,w0,w19,w34,w309],[w28,w9,w5,w0,w19,w34,w309,w470],[w28,w9,w5,w0,w426,w19,w34,w309],[w28,w9,w5,w538,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 339 [12808996768911983042,2027114757566476739,3115102418862024230,7302024833681896114,383000261827055906,5617595498523533397,1250694049678578971,12966776890471608595,4269187178428674275,3120424659370003214,1290877551717240731,2182877056685039905,2171273911201571306,10830578892274971626,11190123401636082587,14982850279547728795,16099115308805718049,7732101296633725076,3610002333160763803,1517141008064064466,15113486572027815135,13237451475422897840,1427666042295023536,16139595658154463504,8887305623980521652,965658981893673439,1733640858980011505,2535193516798856689,11183164510433817823,14649633010189317343,15247951652722789275,12957871225113091603,17994618428873494761,11178429751052200781,17083168902272063923,2421544797070138267,16841227965183930657,18108402420279902451,141802907438747]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w28,w9,w5,w0,w19,w34,w309,w342],[w28,w313,w9,w5,w0,w19,w34,w309],[w28,w313,w9,w5,w19,w34,w309],[w5,w538,w0,w543,w3,w19,w34,w309],[w5,w0,w543,w3,w19,w34,w309],[w9,w5,w538,w0,w348,w19,w34,w309],[w9,w5,w0,w3,w348,w19,w34,w309],[w9,w5,w0,w348,w19,w34,w309],[w662,w9,w5,w538,w0,w19,w34,w309],[w9,w5,w538,w0,w3,w324,w34,w309],[w9,w5,w0,w3,w324,w34,w309],[w9,w5,w538,w0,w3,w19,w327,w309],[w9,w5,w0,w3,w19,w327,w309],[w313,w9,w5,w538,w0,w3,w19,w34],[w9,w5,w538,w0,w3,w19,w34,w342],[w964,w5,w0,w3,w19,w34,w309],[w373,w9,w5,w0,w3,w19,w34,w342],[w478,w9,w5,w0,w3,w19,w34,w309],[w478,w9,w5,w0,w19,w34,w309],[w812,w5,w0,w3,w19,w34,w309],[w9,w5,w0,w3,w489,w19,w34,w309],[w539,w313,w9,w5,w0,w3,w19,w34],[w313,w5,w813,w0,w3,w19,w34,w309],[w5,w813,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 511 [13033396678750953250,17996062387307393572,5614667061232864333,18362881173330208271,16058070138001252637,6998019952635371774,17731198658033140959,5498321242307780893,5619101917913662687,7911655195804503932,15982103813220449643,10110011314538958283,5617896044520522975,14323358611803134876,12751210425749582066,16076040855717208094,5618571234193832900,10517712254509596473,5282150312446591165,18146508264747638651,10519237445243726737,18157330958016372514,15013300896355972511,14186219215533375787,526341010680049838,5620414668006803376,6655364830791614460,14249799200430486976,13901967464267427845,13098226570417270981,13099862737494050906,13099862095028089522,14249623276003129785,5616098642575188981,17350029841045449836,14186264394227903536,5616186462203301374,7268787821495491405,4268006089440054781,13747156038580956331,6178593256869982714,12952004048377329015,17996035631216341235,18108405331479194445,3408466202076828895,4291171746777654014,16099151843381534523,5618535732555483076,16112557088996384716,9697621150550395076,7876218319443611122,7045519544462071007,15811130333394705422,7225511285069999323,12817872614611231170,5619600489867584179,5617795376960823261,1232876250954057881,5616582618632682491,12835754011019451495,7720906039216972723,2624308994768247822,12948630465597064884,12835753839139513027,12893047010608003513,16078611197350621874,5619319014962203540,330483012776961261,7225634233612940804,14325314582450867563,17432519802010520770,3839884621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w313,w9,w5,w0,w390,w19,w34,w309],[w9,w5,w0,w3,w390,w19,w34,w309],[w9,w5,w0,w390,w19,w34,w309],[w313,w9,w5,w369,w0,w19,w34,w309],[w313,w9,w5,w0,w3,w19,w34,w403],[w313,w9,w5,w0,w19,w34,w403],[w373,w313,w9,w5,w0,w3,w19,w34],[w9,w5,w718,w0,w3,w19,w34,w309],[w400,w9,w5,w0,w3,w19,w34,w309],[w9,w5,w718,w0,w19,w34,w309],[w9,w5,w630,w0,w19,w34,w309],[w9,w5,w630,w19,w34,w309],[w9,w5,w0,w19,w476,w309],[w9,w5,w0,w444,w3,w19,w34,w309],[w9,w5,w385,w0,w3,w19,w34,w309],[w373,w9,w5,w0,w3,w388,w34,w309],[w9,w5,w0,w3,w388,w34,w309],[w373,w9,w5,w0,w3,w19,w375,w309],[w9,w5,w0,w3,w19,w375,w309],[w5,w30,w0,w93,w19,w34,w309],[w5,w0,w93,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 424 [10771351702620409173,9010913398927364845,11060127436528670315,17723872076376275837,7745361689457808765,17725992194207218957,952598534626959121,16492161586733469170,2027115265557131553,17487972254156644130,2457904621950802509,2394545782068552220,17507660971517038066,4201278152022977494,16139595656728831672,7739732151772427748,16125224178396631254,16267596394807854244,2432192748441744050,13178903856705960750,4295059834037937075,2788690408276828459,3075887837730714398,2385396945194706098,2443799055862476257,12964207608350001982,16285295606121800164,16479764082671792689,16870003986552463009,17465642722346421745,2068523761004407373,8812964376608793186,12686406620349360908,10037153837737705400,5469707460887764811,5414950391164221515,10016275536998583100,14793753786032474923,14106597594821289183,4359007198395421619,9821781358938127115,9965889564637154810,8621501826133343402,18022188612207098581,14577674796438379341,16374118810774119347,1961514560645904816,12746149487252314931,12806188623185464817,4296182375237155249,7401879010679156064,2481]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w5,w93,w3,w27,w19,w34,w309],[w28,w5,w0,w93,w3,w19,w34,w309],[w28,w5,w0,w93,w19,w34,w309],[w28,w5,w93,w3,w19,w34,w309],[w5,w538,w0,w93,w3,w19,w34,w309],[w5,w538,w93,w3,w19,w34,w309],[w5,w0,w93,w3,w19,w34,w309,w342],[w539,w5,w0,w93,w3,w19,w34,w309],[w313,w5,w0,w93,w3,w19,w34,w309],[w313,w5,w93,w3,w19,w34,w309],[w5,w0,w814,w93,w3,w19,w34,w309],[w5,w0,w814,w3,w19,w34,w309],[w5,w0,w93,w3,w19,w34,w309,w549],[w815,w5,w0,w93,w3,w19,w34,w309],[w550,w5,w0,w93,w3,w19,w34,w309],[w550,w5,w0,w3,w19,w34,w309],[w5,w0,w93,w3,w19,w34,w309,w403],[w373,w5,w0,w93,w3,w19,w34,w309],[w819,w5,w0,w3,w19,w34,w309],[w5,w561,w3,w27,w19,w34,w309],[w313,w5,w561,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 533 [12937638821671877535,3176756957201167153,16018737509552560918,12806188619832118771,7408898243551972849,13712883883783687667,4159671489227501979,15687112391581610907,17922271777532402099,2279377424844037025,16491956874467401578,17434805364977273659,12937485145507573581,12804082367858602801,1984738287108967921,5721490937769577971,5617333390255328704,11479104755844451199,22244066738529602,359654990878195932,12632018344301550812,17644923841777104095,12753900437121136076,11479107070049907935,26443393415098927,6925444072295751492,2463345086112784237,3485209238526100959,17593787057296438893,5791055538231328861,17645013514833371891,7225570607887041833,9249820814283398646,14757271631615095503,703162914684138719,14538234894753083292,17447559767661683449,6772513084802987068,16167356193873190848,17971295234747729375,16090237071729161732,7910944474351579413,16097101380554503531,2400988007739817188,3201052529994853394,6137329136611227061,423177156632009563,5507116477295045056,7380644828242253279,4805444095329456207,11256417537218713055,7738897058698911225,7788146984692242027,10759879455119563739,6770404811212119964,13077146390861569856,16095669315794903893,17593617468991863813,7885036287640432989,16099081289237220854,13625041768433974037,7740391722204394032,14825206488990368870,6770478006823924422,13093571539917398241,122442810481007447,170559658214383088,16074013312688896179,2728901850763997733,57645592303787507,16087524122550075906,2729008055022568741,838855]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w5,w561,w0,w3,w19,w34,w309,w403],[w373,w5,w561,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w562],[w28,w5,w0,w3,w19,w34,w309,w562],[w5,w538,w0,w3,w19,w34,w562],[w564,w5,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w19,w34,w562],[w5,w0,w3,w565,w27,w19,w34,w309],[w28,w5,w0,w3,w565,w19,w34,w309],[w5,w0,w3,w566,w19,w34,w309],[w5,w538,w0,w3,w565,w19,w34],[w539,w5,w0,w3,w565,w19,w34],[w5,w0,w3,w565,w19,w34,w403],[w373,w5,w0,w3,w565,w19,w34],[w4,w5,w0,w19,w404,w309],[w4,w5,w0,w19,w34,w578],[w4,w5,w30,w0,w19,w34,w309,w342],[w4,w313,w5,w30,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 503 [6770797066682581522,6768983211166261122,17294564043510946706,14005619569543029341,16074021233373745675,17650273235756846373,1395542114509194077,16082702966426350596,15880371458780627765,16462776693000244774,7160144196271300081,16102679701846449656,15158540903292303669,1043486970799666655,11174634001437977032,14371767947846140300,13898754094766384194,16311462013207485481,5147865833111041503,7364061900855588319,3881897078421534175,8090118043098615438,16072862703037916215,16491909467682077749,7718081544904789245,17304272449673766172,2058982528028462925,5034932764590958262,6769413477432106068,12401836319928183892,14612709926727195692,10544710874745298417,5034870855315631561,10690973448565821016,17640412429872902373,13092560414017795165,13991353492819026533,423087797155078833,7071533995084985268,16100753435768675830,2536005063007087685,1955321086440844075,3197875505914536790,13710609949013882134,12832186165359776177,16491956495973464248,16403018362470993465,5418827835079111667,13023072215249394490,6771648140318914744,5411949752665218036,13410497809572215323,3721296231018991121,1020710938879942186,1991913415810212515,11724191111137077787,16112527248525144651,12559969475851398981,386745321547233715,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w4,w28,w5,w0,w27,w19,w34,w309],[w4,w5,w538,w3,w27,w19,w34,w309],[w4,w313,w5,w3,w27,w19,w34,w309],[w4,w5,w0,w27,w19,w34,w309,w403],[w4,w5,w0,w3,w424,w19,w34,w309],[w372,w4,w5,w0,w3,w19,w34,w309],[w4,w794,w5,w0,w3,w19,w34,w309],[w4,w5,w0,w3,w426,w19,w34,w309],[w4,w28,w5,w538,w3,w19,w34,w309],[w4,w28,w313,w5,w3,w19,w34,w309],[w4,w28,w5,w0,w19,w34,w309,w403],[w4,w28,w373,w5,w0,w19,w34,w309],[w4,w28,w5,w0,w19,w34,w309,w470],[w4,w28,w5,w0,w426,w19,w34,w309],[w4,w28,w5,w538,w19,w34,w309],[w4,w28,w5,w0,w19,w34,w309,w342],[w4,w28,w313,w5,w0,w19,w34,w309],[w4,w28,w313,w5,w19,w34,w309],[w5,w538,w0,w824,w3,w19,w34,w309],[w5,w0,w824,w3,w19,w34,w309],[w4,w5,w538,w0,w348,w19,w34,w309],[w4,w5,w0,w3,w348,w19,w34,w309],[w4,w5,w0,w348,w19,w34,w309],[w4,w662,w5,w538,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 358 [16074309155844054924,1318707130009781077,3307013616816117215,2620516650180334098,2729161917762184076,4569858338530157153,13895411789194468318,6769700837743525813,16069394185851418146,6773332251668861237,13125219958157937525,10763022740515393750,1090191367804771824,18110626678997643544,13111349807351484237,11212609378007773753,15374712032870553055,11183031810049149851,13749941809451029403,9293661681319320361,1117167283762225051,16328663437778495928,9293194991636703664,1052441938584608411,17442245585770385389,6187925198507025757,6985817415841592097,6769303723885539026,6989254770261626662,1124663996146721247,2158930585934954198,7340645694977466354,15868150858042711540,6770711099699230217,3960152484868722550,14320820553893983964,15914655646753961725,11183948576730792815,1636691181997479391,12752803453309016940,1521655833184068908,16080495954464630239,17669274365435710196,853748150549050461,7712052282716715295,2274869294038743931,13649121370356178777,3159591325433143229,18428652047418416626,1010388900061224793,736148532181]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w4,w5,w538,w0,w3,w324,w34,w309],[w4,w5,w0,w3,w324,w34,w309],[w4,w5,w538,w0,w3,w19,w327,w309],[w4,w5,w0,w3,w19,w327,w309],[w4,w313,w5,w538,w0,w3,w19,w34],[w4,w5,w538,w0,w3,w19,w34,w342],[w5,w0,w3,w568,w19,w34,w309],[w4,w373,w5,w0,w3,w19,w34,w342],[w4,w478,w5,w0,w3,w19,w34,w309],[w4,w478,w5,w0,w19,w34,w309],[w965,w5,w0,w3,w19,w34,w309],[w4,w5,w0,w3,w489,w19,w34,w309],[w539,w4,w313,w5,w0,w3,w19,w34],[w313,w567,w5,w0,w3,w19,w34,w309],[w567,w5,w0,w3,w19,w34,w309],[w4,w313,w5,w0,w390,w19,w34,w309],[w4,w5,w0,w3,w390,w19,w34,w309],[w4,w5,w0,w390,w19,w34,w309],[w4,w313,w5,w369,w0,w19,w34,w309],[w4,w313,w5,w0,w3,w19,w34,w403],[w4,w313,w5,w0,w19,w34,w403],[w4,w373,w313,w5,w0,w3,w19,w34],[w4,w5,w718,w0,w3,w19,w34,w309],[w4,w400,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 526 [17347669984391093744,6773336172613952349,6655365694348476358,14253036161203041728,12740047487779385349,3881968487846667258,18162783738440014983,14704018773617892544,13383589082005829061,7202880665017085177,17038909527253435967,3527870322612063728,18115130844362553836,530845035938170461,17867151826442251419,12338520479272599373,13745397139887586171,16095521554019380309,14104925552984177221,3530473627918250942,11188452176304270572,12859429529465804255,16132736293135053747,8493572548030493557,17644918028831776245,18259246101158259465,6770045987661219677,2836694712023118471,7739073241758135775,16323118675701096902,14588811819808287504,7116729416596438454,16087898192233084484,7045703476640164469,7730061645480113771,2612583688837383860,4268282127639669611,12948451126778380514,1038966105746682403,7740322926760953372,14101811425152186049,12838392666876429410,12876393539427742243,13144708461338276786,10907140415736373062,5736570001756216818,13144258009099623928,7740304867598238966,14757384238097348289,17892692040625448450,6699191979777760388,14804985053821228511,14758144108436257996,6686932327455022588,3375747914824441333,7739073337123866079,5791057172214756989,966984570028688863,15048030346819631979,15048726275255875543,6914714001705326551,10402740366837412143,2487640580642669811,18160166750442649055,3106388774825837149,2465824089449380651,12838420213018112555,2729129001186975219,7882853916820238869,7765434960182632198,7520448109052238886,1576098695398142219,6769491704263368185,197]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w4,w5,w718,w0,w19,w34,w309],[w4,w5,w630,w0,w19,w34,w309],[w4,w5,w630,w19,w34,w309],[w4,w5,w0,w19,w476,w309],[w4,w5,w0,w444,w3,w19,w34,w309],[w4,w5,w385,w0,w3,w19,w34,w309],[w4,w373,w5,w0,w3,w388,w34,w309],[w4,w5,w0,w3,w388,w34,w309],[w4,w373,w5,w0,w3,w19,w375,w309],[w4,w5,w0,w3,w19,w375,w309],[w5,w0,w966,w3,w27,w19,w34,w309],[w28,w5,w0,w966,w3,w19,w34,w309],[w826,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w967,w19,w34,w309],[w5,w0,w968,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 431 [16315251843651453468,13384627388294046384,11173679419534892531,7727667967008813538,18157125161243042411,13423870579252009755,16361035050686521777,5430824601950303409,12962101958760149218,2173579575700927156,2644259093408232122,5418757369698003498,11867844993884529466,5416470579008647394,5411967351507759546,7882041115780889131,7881894552509266358,1615618391487667974,3881869232833272594,11351426213683924830,6771368841882323787,10028350731249724338,10016275538072341405,12686511903840349003,5214600427236030648,12473736613737618475,17560021850168095671,1576008811748886621,1980191973547307453,1953220256518314812,16016453191868898807,13461737411014533562,8493759613894316465,4259062937527279100,17381115214669668123,3733540587461589085,13988574163926674214,2504478249192373686,12804780879178310212,7739073121522228769,3111989541990700544,12882209998838571803,1018571844944576945,1306350338762520099,7809547566978911006,2612699843229703131,43546]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w5,w0,w3,w19,w969,w309],[w5,w0,w3,w27,w827,w34,w309],[w28,w5,w0,w3,w827,w34,w309],[w970,w5,w0,w3,w309],[w5,w0,w3,w27,w971,w19,w34,w309],[w972,w5,w0,w3,w27,w19,w34,w309],[w28,w828,w5,w0,w27,w19,w34,w309],[w828,w5,w538,w3,w27,w19,w34,w309],[w313,w828,w5,w3,w27,w19,w34,w309],[w28,w5,w973,w0,w3,w19,w34,w309],[w28,w828,w5,w538,w3,w19,w34,w309],[w28,w313,w828,w5,w3,w19,w34,w309],[w828,w5,w0,w3,w348,w19,w34,w309],[w828,w5,w0,w3,w324,w34,w309],[w828,w5,w0,w3,w19,w327,w309],[w828,w5,w0,w3,w390,w19,w34,w309],[w828,w5,w0,w444,w3,w19,w34,w309],[w828,w5,w385,w0,w3,w19,w34,w309],[w828,w5,w0,w3,w388,w34,w309],[w828,w5,w0,w3,w19,w375,w309],[w5,w0,w829,w3,w27,w19,w34,w309],[w5,w829,w3,w27,w19,w34,w309],[w28,w5,w0,w829,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 457 [12875240560405908235,2171273911199469792,16479209926395212257,18425930587045830305,16721302149568129037,13310583191059165411,16086436618173280689,14825204298447273093,12805290995657846964,17271359406569797809,15802071738209232432,6378516658285923547,3472802241540272607,1953308293380726259,10023635095844303327,16483421691470121755,802450738919448101,2429895072282620462,17776594170624734046,16134160998676088925,9286178673015074432,161291974595841534,16084622613420045378,15086780703899135621,9286396103260005726,13046412486153835006,18148375456064950274,16336011241009707995,12878186851633116611,4274166393430825810,13046430777159693568,12952004961129681123,16129745366763683523,2762214394329022085,7380130067813359398,2767092669263770210,9823308121650618118,5443492176460458891,18098836449760377739,10028261956966361995,13219672070933940267,1962191868174382001,12804775741316381211,4259063446855988145,13219537270364576571,1439003376522417589,3895108801642141151,5562819895056213542,12769453261867835155,9447417725737304497,4940644167957646219,4396464258945233337,1017311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w28,w5,w829,w3,w19,w34,w309],[w5,w0,w3,w974,w19,w34,w309],[w736,w5,w0,w829,w3,w19,w34,w309],[w736,w5,w0,w3,w19,w34,w309],[w736,w5,w829,w3,w19,w34,w309],[w5,w0,w3,w975,w19,w34,w309],[w5,w976,w3,w27,w19,w34,w309],[w5,w976,w3,w975,w19,w34,w309],[w5,w0,w3,w977,w19,w34,w309],[w5,w0,w3,w27,w974,w19,w34,w309],[w5,w0,w3,w978,w27,w19,w34,w309],[w5,w0,w3,w978,w19,w34,w309],[w832,w28,w5,w0,w27,w19,w34,w309],[w832,w5,w538,w3,w27,w19,w34,w309],[w832,w313,w5,w3,w27,w19,w34,w309],[w28,w979,w5,w0,w3,w19,w34,w309],[w979,w5,w0,w3,w19,w34,w309],[w832,w28,w5,w538,w3,w19,w34,w309],[w832,w28,w313,w5,w3,w19,w34,w309],[w832,w5,w0,w3,w348,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 488 [9646485440850714870,800263095140792383,3581359159281423433,1953154979813482739,4087416225703267897,10635561798297269019,13172393091076484235,14021358324389429953,7365111287747668818,10599606499792468243,3523558059977411939,12804515277521208209,3692122872329011905,3500949686145102731,10606456009584745230,4121750444120087323,5263330392484133048,3581359180873611668,4087458329178379155,13144705497803862811,7654118669880838,3201175170613096457,7629873122908955,21673689977267750,12804209522252677915,171805296186442896,9447145261843546894,4940644167957646219,1636613590007001529,15842374956330101278,10640409725695044716,4133729095674360035,7401166135267778042,1953209157744190315,3201175170610235033,1953250206118845211,16080547580258256351,232326964148499861,16587147816167947539,14325314582442369328,16397724350607897010,12914409598470009808,4783087312810119601,4799440176045850868,7739752166245075437]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w832,w5,w0,w3,w324,w34,w309],[w832,w5,w0,w3,w19,w327,w309],[w832,w5,w0,w3,w390,w19,w34,w309],[w832,w5,w0,w444,w3,w19,w34,w309],[w832,w5,w385,w0,w3,w19,w34,w309],[w832,w5,w0,w3,w388,w34,w309],[w832,w5,w0,w3,w19,w375,w309],[w0,w96,w3,w29,w34,w309],[w0,w96,w3,w19,w404,w309],[w0,w96,w3,w19,w34,w578],[w411,w0,w96,w3,w19,w34,w309],[w411,w0,w96,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 331 [9910593229162021560,3136945752745237467,3133145430996245518,4285943301412718763,8842703068168952176,13745236439828240299,13221640220513124035,10441430113354899315,7739393531296983995,12722784835934262937,9914825867777315686,14459802605976860811,13308896355275683971,13234860601474844850,13233576239097812849,16263544395584191610,10912705071069377456,1864558500826037111,16221457789435450142,1242432652243058345,2182859464395197968,2182907343738384874,2441406203922612714,16905969714069628081,7740335223222690995,1291120544010935827,11664655298357956609,16221457746491466938,16149367167104705713,6778456329998769685,1002]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w116,w0,w3,w29,w34,w309],[w116,w0,w3,w19,w404,w309],[w116,w0,w3,w19,w34,w309,w578],[w116,w0,w3,w19,w34,w578],[w116,w411,w0,w3,w19,w34,w309],[w116,w411,w0,w3,w19,w34],[w116,w0,w3,w27,w19,w34,w309],[w116,w0,w3,w19,w34,w309,w342],[w116,w313,w0,w3,w19,w34,w309],[w116,w0,w3,w19,w34,w309,w403],[w373,w116,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 332 [2175777510826841056,2182907343746761185,11665643762586878442,16257432671239660318,2175240725062172329,6794711783889188406,16230411318465704426,16149364980966352049,3899732330992541209,16479200030522277942,2166759315476226225,1432177881233902506,12817559008044796702,11952938248182866404,1157766185086747454,11535853755553853454,9898332240380814513,2044645954306382876,17420416060641427910,14612938201241856349,6650440386569171402,13114671278618029084,16073377856958012265,13098091358338284949,8745409937381572788,17968798007923055616,14707170821288217804,1050991400322474700,13970624863285407772,11581581753921969169,7364234158872065553,12762085983362113008,12818576594802728436,840636416696933872,17968793609879818507,5174271742401]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w28,w411,w5,w3,w19,w34,w309],[w18,w5,w0,w19,w404,w309],[w5,w0,w3,w29,w404,w309],[w5,w0,w3,w29,w34,w309,w578],[w5,w0,w3,w29,w34,w578],[w411,w5,w0,w3,w29,w34,w309],[w411,w5,w0,w3,w29,w34],[w5,w0,w3,w27,w29,w34,w309],[w5,w0,w3,w29,w34,w309,w342],[w313,w5,w0,w3,w29,w34,w309],[w5,w0,w3,w29,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 320 [1022565235959010016,1239300969004247569,16365696099553418768,16149523317440290305,2175777510826122771,12964348311309783057,16145525820857688548,15801964709443952149,16479007355003016682,11385347252703927969,2175777510828976609,16882829363033018848,2166759259867447569,1288062693158046634,12817594192416885534,11952938256772800996,1157739770895336254,1160140756231696398,15842338692029946443,13794449096409475659,15735005092076587687,6773033268872196576,16072042987996967418,5436116394760335797,5430764688149007323,14051348888772369914,1709034553269237687,8902312418023824203,695206911729709066,16103600799819499440,9186141877214624437,11952301235780858169,6769115152569294334,12284438461345254347,77100896233393739]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w373,w5,w0,w3,w29,w34,w309],[w5,w0,w3,w19,w404,w309,w578],[w5,w0,w3,w19,w404,w578],[w411,w5,w0,w3,w19,w404,w309],[w411,w5,w0,w3,w19,w404],[w5,w0,w3,w27,w19,w404,w309],[w5,w0,w27,w19,w404,w309],[w5,w0,w3,w19,w404,w309,w342],[w313,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w19,w404,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 344 [6768943455082067891,1070584898880830427,2210904439281815115,1707282048998423313,16214897166331984545,6820108701020544512,16870003799657537553,11392383220853055025,2162259016819192810,3530840931121279457,2183025490516774958,2182871506514489834,11665643762586878442,16887959704738730270,3319171746744176643,5408841824271467696,16073564632091595953,17493633650248692165,12275789990178274397,4086094941350212576,1016040670226397771,13242235935878592992,6771879324979158948,14258322057103531932,17032038461690821804,11589414733557396666,5615991852934223327,16071574224611172139,11537641966752763829,16090620330336187104,17382871953246647765,16113138365122968925,13607027365562415829,18257028658967174644,12898325129588645370,2188169997042268601,6769725937091462623,12002338534619499326,16072784488947315168,17790871499392943317,16113419840368115293,14482703250850970341,6727798453779489555,16563962102877119967,16077540466204742845,4818763870023397]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w373,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w404,w407,w309],[w5,w0,w3,w19,w404,w309,w408],[w410,w5,w0,w3,w19,w404,w309],[w5,w0,w3,w980,w34,w309],[w5,w0,w3,w19,w981,w309],[w411,w5,w0,w3,w19,w34,w309,w578],[w411,w5,w0,w3,w19,w34,w578],[w5,w0,w3,w27,w19,w34,w309,w578],[w313,w5,w0,w3,w19,w34,w578],[w373,w5,w0,w3,w19,w34,w578],[w5,w0,w3,w27,w19,w34,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 365 [16069375307466825203,12821288476093575413,16479504325888925172,2208160058195697569,1280675071439003409,17176150010186094047,15122835877774731793,16263318606587158962,12818305477425101477,16044044947423059454,2178632425697946187,12905963832557550991,16135656357425405425,12002338241016433637,13449426203086297626,12030767233560261572,16069717699150149087,14173296489770383873,4319209806686892995,18257023537186454043,9177766751770568159,15789079199260564986,16257433771239926302,4468109792302460345,4472605625660256737,2207296753774762464,13267059436576452833,3328441674675750068,2183025490516774416,17716902345089872362,16122708494820695833,17716901732301425909,2594608978553953789,2179752071750877216,16069726576522578037,17717021574187319029,1183873987437322127,17443322142511885815,596851281696497501,45283390990201616,6769220391070660063,495249343938607263,733355045955]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w5,w0,w3,w982,w34,w309],[w5,w0,w3,w19,w983,w309],[w411,w5,w0,w3,w19,w34,w309,w342],[w411,w5,w0,w3,w19,w34,w309,w403],[w411,w5,w0,w3,w27,w19,w34,w309],[w411,w5,w3,w27,w19,w34,w309],[w411,w5,w0,w3,w19,w34,w342],[w313,w411,w5,w0,w3,w19,w34],[w411,w5,w0,w3,w19,w34,w403],[w373,w411,w5,w0,w3,w19,w34],[w411,w5,w0,w3,w27,w19,w34],[w323,w5,w0,w3,w27,w19,w34,w309],[w323,w5,w0,w3,w19,w34,w309],[w5,w30,w3,w27,w19,w34,w309,w342],[w313,w5,w30,w3,w27,w19,w34,w309],[w5,w30,w0,w27,w19,w34,w309,w403],[w373,w5,w30,w0,w27,w19,w34,w309],[w5,w30,w0,w3,w424,w19,w34,w309],[w5,w30,w0,w3,w19,w34,w309,w616],[w461,w5,w30,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 430 [2180277814335247328,2223544640720470497,16722461437097561528,2181396014284676721,360409195246815713,495207190983954708,495202917142449140,17371932347435769686,1382915878141530221,13451133744856297744,1112657665018471604,10600925995564297719,17324767752720146323,17300260308582864128,13022075524545974637,3459915563497086887,6319871167801873241,6320028042476763723,12777015907460318555,7922644369150121140,13120919785663562080,1290877553523890708,8173452911404070193,2182846092474520837,12760128492068600410,7921920177831384244,727013954737361248,11550341131491225648,1434992739183431696,13114781447579701505,13168772704974759606,379519298873773501,16227331681744445187,721895676469903616,5412225999412059914,16077031392253973681,18425879403603602966,2800960164596764781,17840411021008101137,17716950900072759661,15090999203246271992,17728102227399845343,7922846611609170541,12044559768315883602,6769409278445754079,16073595420283894175,14258138095012879605,82998927382410674,5133080998155514306,16074362479508391647,16109216558715323398,551600551109]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w372,w5,w30,w0,w3,w19,w34,w309],[w323,w5,w0,w27,w19,w34,w309],[w323,w5,w0,w19,w34,w309],[w5,w30,w0,w424,w27,w19,w34,w309],[w5,w30,w0,w27,w19,w34,w309,w616],[w461,w5,w30,w0,w27,w19,w34,w309],[w372,w5,w30,w0,w27,w19,w34,w309],[w323,w5,w3,w27,w19,w34,w309],[w323,w5,w3,w19,w34,w309],[w5,w30,w3,w424,w27,w19,w34,w309],[w5,w30,w3,w27,w19,w34,w309,w616],[w461,w5,w30,w3,w27,w19,w34,w309],[w372,w5,w30,w3,w27,w19,w34,w309],[w356,w5,w0,w3,w19,w34,w309,w342],[w356,w5,w0,w3,w19,w34,w309],[w313,w5,w30,w3,w19,w34,w309,w342],[w5,w30,w0,w3,w19,w34,w342,w403],[w373,w5,w30,w0,w3,w19,w34,w342],[w478,w5,w30,w0,w3,w19,w34,w309],[w313,w5,w0,w3,w546,w19,w34,w309],[w5,w0,w3,w546,w19,w34,w309],[w5,w30,w0,w3,w390,w19,w34,w309],[w313,w5,w30,w0,w3,w19,w34,w403],[w373,w313,w5,w30,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 376 [17634450032598840219,2170165017559347821,17716979911370874747,2801171270713016411,7923152368397135885,17309268116519706594,17525440343220818797,16096830393107301229,17631891623813789494,3954060113251107693,3954093874979499514,5421787729759530493,11185168662676157323,7923151462891039200,5106883122297092628,7923317045776015267,14258171492713226019,16085085623180094970,8389629531066856502,5106883534613980895,1157931283128967081,16403356659119794702,18106404674547789841,12314088215721002093,7922370635351593443,6259745568996122612,16221457789435452946,495134181262311081,3850009263413161465,17304764107508696799,1875431750094501229,4431788050904598239,13138934301866677983,1442528941669969396,14934224897770036464,14325314582359576905,1225764523065306610,1539655705303192580,6259734474804727024,6259956675387534860,1616212165930610174,317186248642029279,17674180328634915873,6727807103843549852,7922119158921522679,16080215579477012582,17829009823763397269,13357098270910571885,5151376868705696463,16275728688286275295,6187764803342188610,1154069463578340194,7833569524092719373,7925322552974302171,16604191287750438102,17399339433395709663,15662939870087554925,2268510143034679775,14978794179874676211,6769656181018488311,6771332867594248169,16074234235701819230,7924214246511867510,17849421050230471094,24543354866]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w414,w5,w0,w3,w19,w34,w309,w403],[w414,w5,w0,w3,w19,w34,w309],[w400,w5,w30,w0,w3,w19,w34,w309],[w373,w5,w30,w0,w19,w34,w309,w403],[w373,w387,w30,w0,w3,w19,w34,w309],[w373,w5,w0,w415,w3,w19,w34,w309],[w5,w0,w415,w3,w19,w34,w309],[w5,w30,w0,w444,w3,w19,w34,w309],[w373,w5,w30,w0,w3,w388,w34,w309],[w5,w30,w0,w3,w388,w34,w309],[w373,w5,w30,w0,w3,w19,w375,w309],[w5,w30,w0,w3,w19,w375,w309],[w5,w0,w3,w27,w19,w34,w309,w844],[w984,w5,w0,w3,w27,w19,w34,w309],[w28,w70,w5,w0,w27,w19,w34,w309],[w70,w5,w538,w3,w27,w19,w34,w309],[w313,w70,w5,w3,w27,w19,w34,w309],[w70,w5,w0,w3,w424,w19,w34,w309],[w372,w70,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w592],[w5,w0,w3,w27,w19,w34,w592],[w5,w0,w3,w27,w593,w19,w34,w309],[w5,w0,w3,w27,w593,w19,w34],[w847,w28,w5,w0,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 430 [16214155368336858644,1354073612717242049,17683066251945041742,957942539499493229,18216917684827053857,1648115009025788765,2027085397967924726,8565623599340058747,2431230076344823291,4322995989367727583,5469461155316948818,6771297568009713375,16099070755004815167,5459542985578819718,2168050972493738261,14322767249877163884,12272130838609392326,17713981948111694892,6770098184734329437,17717086233285369819,8565588272983666174,14161251595411388604,2260241690917199763,1102022136554708827,13466289877116303536,13022241111595152568,17565363174215299309,13022456549154172765,16070802024937480068,8565695230847006246,8565595628358583239,17988437420204846591,6575077270912465501,18022189243980383967,11653657489135274589,12589213782689858015,6770465909960143818,2336796094351780431,16072967905525298599,16116824918920656998,8677866543524333190,7716251516615215300,7045153364629199956,15148342810569142835,8677863320912514772,14251595443396896965,17590483064308919796,2728913672628366835,7736769503359954430,7089616770580740292,16083228624604634610,12803984396750372673,9718539945445453297,1953167545237778879,2014267868451364619,7922279107772936219,4562640951155213609,1023327425103541822,17517625177778788063,13025848405217982829,12803929117346285752,7926202164723972289,210489]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w847,w5,w538,w3,w27,w19,w34,w309],[w847,w313,w5,w3,w27,w19,w34,w309],[w847,w5,w0,w3,w424,w19,w34,w309],[w847,w372,w5,w0,w3,w19,w34,w309],[w118,w0,w3,w27,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w470],[w5,w0,w3,w426,w27,w19,w34,w309],[w28,w18,w5,w27,w19,w34,w309],[w28,w313,w5,w3,w27,w19,w34,w309],[w28,w5,w0,w477,w27,w19,w34,w309],[w28,w5,w0,w27,w19,w34,w309,w403],[w496,w28,w5,w0,w27,w19,w34,w309],[w28,w373,w5,w0,w27,w19,w34,w309],[w28,w5,w0,w3,w424,w19,w34,w309],[w28,w5,w0,w3,w19,w34,w309,w616],[w461,w28,w5,w0,w3,w19,w34,w309],[w372,w28,w5,w0,w3,w19,w34,w309],[w28,w313,w5,w27,w19,w34,w309],[w28,w5,w0,w424,w27,w19,w34,w309],[w28,w5,w0,w27,w19,w34,w309,w616],[w461,w28,w5,w0,w27,w19,w34,w309],[w372,w28,w5,w0,w27,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w762],[w5,w0,w760,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 273 [7925076262324115167,16132560142286118681,16125259354032963044,16082042966300766870,7739654642069822854,6664598222795567823,7161620612087471948,9902835045746544131,5492587105911091968,16071969498169379723,1160551964740799126,1447020446705180493,2276252855347203349,11605777342045049172,13020805540435042320,10158611846589315748,17629023111742938957,7922281916993198701,17992141027394641913,17350582516274618364,12810891497220844141,7921845655402343929,10871582567176277210,7922119650931982602,1498837204478992458,12024401831583259393,17553700555618676208,823583410854246509,5552377275532300186,7286250603658505713,4282345687954091264,17633527016403128799,388749886610168685,17329826549602151921,4650650471610948588,13589294371977799391,10046964137377623545,12352793642580500236,4387033064984524511,16076282752019661708,16090212951127248310,53384425398]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w18,w5,w538,w3,w27,w19,w34,w309],[w18,w5,w3,w27,w19,w34,w309,w342],[w539,w18,w5,w3,w27,w19,w34,w309],[w18,w313,w5,w3,w27,w19,w34,w309],[w18,w5,w0,w3,w424,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309,w616],[w461,w18,w5,w0,w3,w19,w34,w309],[w372,w18,w5,w0,w3,w19,w34,w309],[w5,w760,w3,w27,w19,w34,w309],[w18,w5,w3,w424,w27,w19,w34,w309],[w18,w5,w3,w27,w19,w34,w309,w616],[w461,w18,w5,w3,w27,w19,w34,w309],[w372,w18,w5,w3,w27,w19,w34,w309],[w597,w0,w3,w27,w19,w34,w309],[w5,w0,w3,w348,w27,w19,w34,w309],[w595,w5,w0,w3,w27,w19,w34,w309],[w595,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w27,w324,w34,w309],[w5,w0,w3,w27,w19,w327,w309],[w5,w538,w3,w27,w19,w34,w309,w342],[w313,w5,w538,w3,w27,w19,w34,w309],[w313,w5,w538,w3,w27,w19,w34],[w538,w360,w3,w27,w19,w34,w309],[w597,w5,w538,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 355 [14330255124792064500,4354401451647112354,4880201905727653599,7925691989389401872,16094658763323138412,14918169113256730081,17349800085676965914,8966099300561205869,11271944098393022283,5452854151209746707,1016314636081546975,14330414904070219487,18189473500611222190,16085852848764186100,16087906740186513350,13401224711068581574,7923152081369460211,3521874445675485725,12787251540439088,12803932514799633179,1441435218495033521,7921850702528372544,1569187013728100413,14325314582359577601,4905200470819958258,15483109461897186817,17930764286495743750,16122163165170474349,4255044994989270,2048558251114244956,1069287727899110896,864706994061631262,15784041843771498252,13035351630696593627,497330405535746138,10173053154431067871,269868251723415024,16069625081537945390,585201934204340454,12685205145904901616,16636262894534113210,16027744717401191803,6910456893386909407,15294777247423919188,18261525665808215540,347977905356012575,56282073630176991,16110816159647789090,16077299066510115046,7922061476257200721,16104711671929237599,12641034567798360310,13793947452994539744,16108006773032285919,3574]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w597,w538,w3,w27,w19,w34,w309],[w5,w538,w3,w348,w27,w19,w34,w309],[w662,w5,w538,w3,w27,w19,w34,w309],[w595,w5,w538,w3,w27,w19,w34,w309],[w595,w5,w538,w3,w19,w34,w309],[w595,w5,w3,w27,w19,w34,w309],[w5,w538,w3,w27,w324,w34,w309],[w5,w538,w3,w27,w19,w327,w309],[w5,w3,w27,w19,w327,w309],[w5,w538,w477,w3,w27,w19,w34,w309],[w5,w538,w3,w27,w19,w34,w309,w403],[w496,w5,w538,w3,w27,w19,w34,w309],[w373,w5,w538,w3,w27,w19,w34,w309],[w5,w538,w3,w424,w27,w19,w34,w309],[w5,w538,w3,w27,w19,w34,w309,w616],[w461,w5,w538,w3,w27,w19,w34,w309],[w372,w5,w538,w3,w27,w19,w34,w309],[w313,w5,w3,w27,w19,w34,w309,w342],[w5,w0,w3,w27,w19,w34,w342,w403],[w373,w5,w0,w3,w27,w19,w34,w342],[w5,w0,w657,w27,w19,w34,w309,w342],[w5,w0,w657,w27,w19,w34,w309],[w478,w5,w0,w3,w27,w19,w34,w309],[w478,w5,w0,w27,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 328 [16208294462304161039,35465807857760432,567209462229496032,567225395546455537,567173409358693380,17795656213262628021,16105010767419404141,2451038878178343175,3494212776820590303,17357084611200933632,15483109497347494013,17294121738806787576,16072785297353412989,9076186871679021847,1720235960695250785,17788949250300804601,16070259499745849352,9074900518219675399,18435167376129908673,9078720147652349549,16118222468983681265,17310494464046730742,10411742210770878589,1720113914786482143,585188846851977229,16083055720983619295,6770361455352869927,2873182685334331205,17561830587431252919,17446842143391342369,16128091737521369725,6773176206949744167,9075350344098635609,17525721811826237203,16096847985310122877,9077347957065250615,18174240783282085795,9366704234692480801,323687373403469791,16079115048476507639,6088290860798178119,8394131497132356127,16250251860099792399,11852903881395895792,11852906080420199924,15311671693757444324,16127659179924932575,17897029482720599879,17386770742739146109,17592606050205266301,16088403778958472573,6332009348394254310,9075990740634951445,1111810238677061493,2280367292042018292,8466188165521178104,63336630116146964,2114404589388431380,3670960449560960782,1016376995000418574,6057846646887983684,5717283702605620959,61393592084]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w478,w5,w0,w27,w19,w34,w309],[w5,w0,w3,w424,w27,w19,w34,w342],[w5,w0,w3,w424,w19,w34,w309,w342],[w5,w0,w3,w424,w19,w34,w342],[w461,w5,w0,w3,w27,w19,w34,w342],[w372,w5,w0,w3,w19,w34,w309,w342],[w5,w0,w3,w439,w27,w19,w34,w309],[w5,w0,w3,w439,w19,w34,w309,w342],[w622,w0,w3,w27,w19,w34,w309],[w5,w0,w3,w489,w27,w19,w34,w309],[w5,w0,w3,w623,w27,w19,w34,w309],[w5,w0,w3,w623,w19,w34,w309],[w539,w313,w5,w3,w27,w19,w34,w309],[w539,w5,w0,w3,w424,w19,w34,w309],[w539,w372,w5,w0,w3,w19,w34,w309],[w313,w5,w0,w390,w27,w19,w34,w309],[w5,w0,w3,w390,w27,w19,w34,w309],[w5,w0,w390,w27,w19,w34,w309],[w313,w5,w369,w0,w27,w19,w34,w309],[w5,w369,w0,w27,w19,w34,w309],[w313,w5,w0,w475,w3,w19,w34,w309],[w5,w0,w475,w3,w27,w19,w34,w309],[w313,w5,w0,w3,w27,w19,w34,w403],[w373,w313,w5,w0,w3,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 304 [2773636924922947551,7484749571198822111,3548260301596425715,7484767548770032668,13077890260009385461,7484780716677883871,14302864415150996985,5145326451414058719,17428902511608355231,7922155961312165364,539868351947887692,17802717773426524245,8637666032195460976,7457386453191327219,9691172830436620255,9077171616148007412,16091645011455506343,220116053328742263,9447145431431643571,9074948625883761547,72534496332694727,4613575440576282894,16134002660093198657,9075534786058440567,9076179671167000328,16090779199669264168,8637653911497689975,14039828875618153799,6131466715747876337,3417652130125181407,7922232438991282004,17836470489106699435,16075554705083686685,14330380314933658150,1111820144509222390,9790549801746270175,18340873728941391356,5879413375793887357,17624801104756905951,10312668233477347709,4570580328993330143,16401861314363732245,18018365100205805073,7924827590330780029,11915016860276875039,17585570953580979274,16213267238499173227,9074999625658822129,60592480169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w313,w5,w0,w3,w424,w27,w19,w34],[w313,w5,w0,w3,w424,w19,w34],[w461,w313,w5,w0,w3,w27,w19,w34],[w461,w313,w5,w0,w3,w19,w34],[w909,w313,w5,w3,w27,w19,w34,w309],[w313,w910,w5,w3,w27,w19,w34,w309],[w788,w313,w5,w3,w27,w19,w34,w309],[w313,w5,w3,w390,w27,w19,w34,w309],[w313,w5,w390,w27,w19,w34,w309],[w372,w313,w5,w3,w27,w19,w34,w309],[w313,w5,w369,w3,w27,w19,w34,w309],[w313,w5,w369,w27,w19,w34,w309],[w313,w5,w3,w27,w19,w34,w309,w616],[w313,w5,w475,w3,w27,w19,w34,w309],[w313,w5,w475,w3,w19,w34,w309],[w5,w475,w3,w27,w19,w34,w309],[w313,w5,w477,w3,w27,w19,w34,w309],[w313,w5,w3,w27,w19,w34,w309,w403],[w496,w313,w5,w3,w27,w19,w34,w309],[w373,w313,w5,w3,w27,w19,w34,w309],[w313,w5,w3,w424,w27,w19,w34,w309],[w313,w5,w3,w424,w27,w19,w34],[w461,w313,w5,w3,w27,w19,w34,w309],[w461,w313,w5,w3,w27,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 320 [18154537148920928223,16092931582857294141,5964249519471155063,17462671915823861392,6175977705353267821,18059225151321430875,17598780898312965917,2470022360399661437,4463316450354388804,12024441121893769073,10943704754591529093,5561378329132397102,16089558128488762658,17341074154496851382,10943470200081685117,4214789430081912313,17507426181202618335,12096504213275479917,12285249857941831159,2136922609000622047,9076082000341229389,9075895691091124218,5553404392041340709,17633808312601589727,1232435967309077373,17922038963631470559,16077690089322290045,9078333120423262903,14402506651917082587,4358906954620108272,6331801988588947423,12096498715786509819,8970595214362099987,14402341724926613471,9075500775664378440,1019159257471156507,8134846661838620639,1311167257458985032,17387565422442343921,16103367606026144365,17429399067954531271,18250801333942602877,16090715496670092413,9076108818080726727,15555364882413995021,17635108710958317810,16098818304241527933,10123518875699306167,15555199389216989081,6736809825619246579,17931046171476154335,12501417333494881661,15555359986627214836,4430977811529694716,17359089568555620319,16103321899842346621,16094297103467302839,9076134095070557110,16708212222046232414,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w611,w5,w0,w3,w27,w19,w34,w309],[w611,w5,w0,w3,w19,w34,w309],[w5,w0,w477,w27,w19,w34,w309,w403],[w5,w0,w477,w27,w19,w34,w403],[w5,w718,w3,w27,w19,w34,w309,w403],[w5,w718,w3,w27,w19,w34,w309],[w400,w5,w0,w3,w27,w19,w34,w309],[w400,w5,w3,w27,w19,w34,w309,w403],[w400,w5,w3,w27,w19,w34,w309],[w373,w5,w0,w27,w19,w34,w309,w403],[w5,w0,w3,w424,w27,w19,w34,w403],[w5,w0,w3,w424,w19,w34,w309,w403],[w5,w0,w3,w424,w19,w34,w403],[w461,w5,w0,w3,w27,w19,w34,w403],[w372,w5,w0,w3,w19,w34,w309,w403],[w5,w0,w3,w348,w19,w34,w309,w403],[w613,w0,w3,w27,w19,w34,w309],[w5,w630,w3,w27,w19,w34,w309],[w5,w0,w3,w614,w27,w19,w34,w309],[w5,w0,w3,w614,w19,w34,w309],[w5,w0,w3,w27,w386,w34,w309],[w5,w0,w3,w27,w19,w476,w309],[w496,w373,w5,w0,w27,w19,w34,w309],[w496,w5,w0,w3,w424,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 379 [16098653288261555084,13171024939268356839,17312965936856616381,16110640282408836893,16115143882032917703,17230197493711371719,16032248321328946707,18367894870629973489,16708261631412797053,1116312239033290316,4613043778377085152,16820368429225573876,16069474589895250961,16069200776839099430,2801107567744273895,9076433161924395284,9078922377967979887,9076054512455114623,9078403489234547887,10229081570278891487,11475628688851407104,16068893983717151065,1510922052274065699,10228626790002062673,639300650521911072,11478259137826578197,17834410622566921002,639335121598570637,17371054892487931158,14402446178708939260,11581089229453643550,12324345866143789242,11592548093491613706,639249056555683072,15027939843139914636,16073362577837055812,12025010568943448578,7799706547967524346,6072308781980376027,16073667179148664746,1916965476107164070,4934672676770658318,2531921514968623739,13449682657577721617,9562471252127455764,1264935626493360807,17820673966577541034,10230298295327256717,17847994631502421920,6957487136037606669,81]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w496,w372,w5,w0,w3,w19,w34,w309],[w373,w387,w0,w3,w27,w19,w34,w309],[w373,w362,w0,w3,w27,w19,w34,w309],[w362,w0,w3,w27,w19,w34,w309],[w373,w5,w444,w3,w27,w19,w34,w309],[w5,w0,w444,w3,w27,w19,w34,w309],[w5,w444,w3,w27,w19,w34,w309],[w373,w5,w385,w3,w27,w19,w34,w309],[w5,w385,w3,w27,w19,w34,w309],[w373,w5,w0,w3,w489,w19,w34,w309],[w373,w5,w0,w3,w27,w388,w34,w309],[w5,w0,w3,w27,w388,w34,w309],[w373,w5,w0,w3,w27,w19,w375,w309],[w5,w0,w3,w27,w19,w375,w309],[w373,w5,w0,w3,w424,w27,w19,w34],[w373,w5,w0,w3,w424,w19,w34],[w461,w373,w5,w0,w3,w27,w19,w34],[w461,w373,w5,w0,w3,w19,w34],[w788,w5,w3,w424,w27,w19,w34,w309],[w461,w5,w0,w3,w424,w19,w34,w309],[w372,w5,w0,w3,w424,w27,w19,w34],[w5,w0,w3,w424,w27,w19,w34,w616],[w5,w0,w3,w424,w19,w34,w309,w616],[w5,w0,w3,w424,w19,w34,w616]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 396 [1981015426642020575,12761195705771362527,3981619642695021349,16079299145519929567,10229953903538861848,12794157101166110097,10231079800917719007,1792241053619686353,7922081760559508991,16137661841797079994,17517748263906652375,12733022742115516285,10228151620258017713,17305327124505747281,5850894937115005581,7922830316890555103,1534767458029068114,17737672678060599519,1326273897223385741,2945216227474325948,10231235931133571353,14019133583565316002,17477896082288355551,2561968989610719455,17733169014008658143,6020737711820747149,6357076561429412063,736584363909583104,14091195030790213633,6188946431657606011,13947069722412398815,4715911884594274116,17305327659294071007,16089976693653328781,16092643453058282312,3137649442505488130,1030157105576158943,17318556583767460063,16077144760025859453,16101766490095484225,13669815612037003336,10230569627153665533,10231132577578958004,2945320681192611796,16093419792470609394,17703167308736623176,1968704122523743373,12024513315498302267,16074910508391534254,9078016461510668631,4746770290409856813,16130190003926212089,4358212562602291208,16093460828032726875,16324983772259677272,16072887747312196081,6957481869764850728,1595364510725909585,2158732044265657614,6403919242981859316,16077327856565292614,10228882701810532120,8584950677397960788,16130888893491775534,17418935964358645592,16133013852009657497,18059322291304398376,17615405505065253997,7817672086918632845,10962851728289585375,3854518085712440825,18183529466372249823,16137943366823268221,10227790064865115736,7556818683036229398,5672436]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w372,w5,w0,w3,w424,w19,w34],[w5,w0,w3,w424,w439,w19,w34,w309],[w5,w0,w3,w424,w348,w19,w34,w309],[w400,w5,w3,w27,w19,w34,w309,w616],[w478,w5,w0,w27,w19,w34,w309,w616],[w461,w5,w0,w3,w27,w19,w34,w616],[w372,w5,w0,w3,w19,w34,w309,w616],[w461,w584,w0,w3,w27,w19,w34,w309],[w461,w617,w0,w3,w27,w19,w34,w309],[w617,w0,w3,w27,w19,w34,w309],[w461,w5,w475,w3,w27,w19,w34,w309],[w461,w372,w5,w0,w3,w27,w19,w34],[w461,w372,w5,w0,w3,w19,w34,w309],[w461,w372,w5,w0,w3,w19,w34],[w372,w585,w0,w3,w27,w19,w34,w309],[w372,w618,w0,w3,w27,w19,w34,w309],[w618,w0,w3,w27,w19,w34,w309],[w372,w5,w444,w3,w27,w19,w34,w309],[w372,w5,w0,w390,w27,w19,w34,w309],[w372,w5,w0,w3,w27,w413,w34,w309],[w5,w0,w3,w27,w413,w34,w309],[w372,w5,w0,w3,w27,w19,w370,w309],[w5,w0,w3,w27,w19,w370,w309],[w372,w585,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 355 [10228845592149114773,10512857650503218674,4977985410999854047,6199450168452413407,9076113954759565076,17646666804382078127,9077840536498308733,16106957899773419398,7556823154755074152,12001517814150713593,9077102765200503692,2754242404047254765,12803983791159894822,13177315733548662257,1953167545237778870,2001443164738084619,16121899236788330267,17696206430347937367,17589228290372006941,2429656567868138893,16104706101876416284,10228089128034891607,7556959420658802486,2483980915940097533,2945151356324339470,7461892320562482677,17976363685944719583,16116005918526648365,10231466830976646008,10227825246182367207,10231774691564843544,2850204498604384056,16076839728724893580,10229112401953339272,16072843726694833975,17895016951890982838,13025284764225235581,2040326007930800312,9862611114703041820,9862787036695027477,16324982988599758331,9862628706935693141,9862857405306015222,683968357309451775,9862646299138514773,8542763932013071863,10229145410465226571,14509475664253607783,13177362557700595605,967701928472309240,17967074814144583903,16108089437004495485,18283979104586692248,6600462827744353249,11015627018090221045,9839788530068983290,17899801951113873631,9767733288484415885,11134832402457559775,8461693357693310687,17926260684286965471,6331854357576752493,11199872516557078010,17849945995270330591,17679799527233510388,17341355966064461453,6895245626365516429,6903947539279044475,17681079108498939739,395009839316466147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w372,w618,w0,w3,w19,w34,w309],[w372,w5,w0,w444,w3,w19,w34,w309],[w372,w5,w444,w3,w19,w34,w309],[w372,w5,w0,w3,w390,w19,w34,w309],[w372,w5,w0,w390,w19,w34,w309],[w372,w5,w0,w3,w413,w34,w309],[w5,w0,w3,w413,w34,w309],[w372,w5,w0,w3,w19,w370,w309],[w5,w0,w3,w19,w370,w309],[w117,w0,w3,w426,w19,w34,w309],[w28,w18,w117,w3,w19,w34,w309],[w28,w313,w117,w3,w19,w34,w309],[w28,w117,w0,w477,w3,w19,w34,w309],[w28,w117,w0,w3,w19,w34,w309,w403],[w496,w28,w117,w0,w3,w19,w34,w309],[w28,w373,w117,w0,w3,w19,w34,w309],[w118,w5,w0,w3,w426,w19,w34,w309],[w28,w313,w118,w5,w3,w19,w34,w309],[w118,w0,w3,w19,w34,w309,w470]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 477 [6525141135687773077,6316544198183397599,6388601654714090693,13092865577071980725,11136826459696224181,18143781199556552927,3692381336711545485,10231238130599182565,17703902930760349146,10230474720011483789,6525136234818001675,10228553381895252191,16109628104056639275,15409785178421155496,4291356160067064512,6320157441948357093,8830988588524894478,13321470302185229813,6104874878268898129,7151145928337782197,17710334709641993051,12821107521494807357,18025340134447864981,2223507652919877601,17679860611832930139,6565926462856075133,10229182852301895903,13321400150126026608,16109628047641210298,12168542200507225000,13321414111502437883,16103558675586069843,10609910441366477752,3312848454370941787,8885032188106358529,6599945795831946745,4589851871850904761,8932037494011817460,13195489243792625531,17651111612644843349,2295584521691560827,13060876490791409079,18126424793955563445,24125163485771099,14474289829436109721,2365114248501734912,18229330835131895289,14671527725388253643,12721314555902161673,16083228381294751745,1949479959200216008,1953212900737923251,13476125099767401968,10385365641042264752,1081018451944333107,10230710366255313382,14474530229781585852,2057566905900261182,976700905798815776,15627259319801731295,16959867836981370627,7894240295411261491,10227895587538720991,11197526934164007837,16267003979367393718,2030572301770431585,3585900553475048416,14811760602779474143,2020898095613353036,44043]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w118,w0,w3,w426,w19,w34,w309],[w28,w313,w118,w3,w19,w34,w309],[w28,w118,w0,w3,w19,w34,w309,w403],[w28,w373,w118,w0,w3,w19,w34,w309],[w118,w0,w3,w19,w34,w309,w342],[w313,w118,w0,w3,w19,w34,w309],[w118,w0,w3,w19,w34,w309,w403],[w373,w118,w0,w3,w19,w34,w309],[w5,w0,w3,w508,w34,w309],[w5,w0,w3,w19,w507,w309],[w794,w5,w0,w3,w19,w34,w309,w403],[w496,w794,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w426,w19,w34,w309,w470],[w28,w18,w5,w3,w19,w34,w309,w470],[w28,w313,w5,w3,w19,w34,w309,w470],[w28,w5,w0,w3,w19,w34,w470,w403],[w28,w373,w5,w0,w3,w19,w34,w470],[w28,w478,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309,w470],[w5,w538,w3,w19,w34,w470]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 429 [16083445047611733504,15627470426103299544,1048758947450045647,16081947381329946847,10229338174435226600,1083371754990657390,10228572077811429414,10231860388549943198,16780375438020632510,10871444278777646590,15627211160129761737,17347177402162081853,4161283035914695388,10230124435046856927,2045133529834068815,17933083147826749612,2066216259186531381,13962782556241197279,11212661296567795898,5493775670938108358,3321401478765660,618927858223423644,14481570340744987072,14756880768371129548,14094417400944603692,13544821077934312945,1953185863427103544,1948804424638696331,17322589242784946955,10229015178923462541,14179786557134703583,12684915136810315956,6885426737785647537,10023635301973948639,12821107521494442123,12686605350688480405,12829030276004164077,17128667804905103189,6176041676861119985,14516612300264043488,10762419578308376496,12738352040805130329,16092965591087881717,11382766374353762057,8897799746318437520,17883967787917597525,711302318363472029,14389247778608504732,9514381095180738032,1864209930470820319,11381187654173974272,2026905712890773297,4616244172528749023,11381750603935747570,11225624474640393553,1447372776908811763,4477669487919176159,11382757906347618792,16437700932273299585,404815902849]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w373,w5,w0,w3,w19,w34,w470],[w28,w18,w5,w3,w426,w19,w34,w309],[w28,w313,w5,w3,w426,w19,w34,w309],[w28,w5,w0,w3,w390,w19,w34,w309],[w28,w5,w0,w3,w426,w19,w34,w403],[w28,w373,w5,w0,w3,w426,w19,w34],[w18,w5,w0,w3,w426,w19,w34,w309],[w5,w0,w3,w426,w19,w34,w309,w342],[w5,w0,w3,w426,w390,w19,w34,w309],[w496,w5,w0,w3,w426,w19,w34,w309],[w5,w0,w3,w426,w19,w34,w309,w403],[w5,w0,w3,w426,w19,w34,w403],[w373,w5,w0,w3,w426,w19,w34],[w28,w5,w0,w3,w19,w34,w309,w762],[w28,w5,w0,w760,w3,w19,w34,w309],[w28,w18,w5,w3,w19,w34,w309,w342],[w28,w18,w313,w5,w3,w19,w34,w309],[w28,w18,w5,w0,w19,w34,w309,w403],[w28,w373,w18,w5,w0,w19,w34,w309],[w18,w323,w5,w0,w19,w34,w309],[w28,w18,w5,w0,w19,w34,w309,w762],[w28,w18,w5,w0,w760,w19,w34,w309],[w28,w18,w5,w19,w34,w309,w342],[w28,w323,w5,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 358 [9951230334812134898,11382779467426109919,6070274290020743121,1864354486399878263,3017133152738774527,3017185929298353649,10871651627195962516,2057578571071348558,11380601727704029407,16073434862967644210,5868926924484375849,11383920188305451487,12726593165793952914,12740879737407790992,11382210521269870071,1360017397147324848,9610111735115824626,5836740513578850015,16329486180200184657,3017189777626750805,2566472593528036863,6143927984637049723,1165308261658068304,11382198132245657525,8885972964956788067,4902214233273775541,11380659054260464095,3680249406409364593,16076282712559649691,10636926967001061177,11381588975911267834,13938060850489843619,3017257397750010415,11381670953608666898,11789846860795727762,1648226137564527071,13707232188777314750,1160584959907569140,1880838546081714963,12258254244721740255,164908096676889344,572882800542867370,17553678565383642608,13063217679965410205,17294466741357026804,5323101506291947037,3734502172273188339,17891077105425146335,138874775187199133,229686642757075216,1864219808899287809,11383588098745687808,16076244365100048292,11148105]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w28,w5,w760,w3,w19,w34,w309],[w28,w18,w5,w19,w34,w309,w403],[w28,w662,w5,w19,w34,w309],[w28,w5,w3,w19,w327,w309],[w28,w5,w538,w477,w3,w19,w34,w309],[w28,w5,w538,w3,w19,w34,w309,w403],[w496,w28,w5,w538,w3,w19,w34,w309],[w28,w373,w5,w538,w3,w19,w34,w309],[w5,w0,w3,w546,w19,w34,w309,w342],[w28,w313,w5,w3,w19,w34,w309,w342],[w28,w5,w0,w3,w19,w34,w342,w403],[w28,w373,w5,w0,w3,w19,w34,w342],[w313,w356,w5,w0,w3,w19,w34,w309],[w28,w313,w5,w0,w3,w19,w34,w403],[w28,w373,w313,w5,w0,w3,w19,w34],[w28,w313,w356,w5,w3,w19,w34,w309],[w28,w356,w5,w3,w19,w34,w309],[w313,w356,w5,w3,w19,w34,w309],[w28,w909,w313,w5,w3,w19,w34,w309],[w28,w313,w910,w5,w3,w19,w34,w309],[w28,w788,w313,w5,w3,w19,w34,w309],[w28,w313,w5,w3,w390,w19,w34,w309],[w372,w28,w313,w5,w3,w19,w34,w309],[w28,w313,w5,w369,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 313 [188572952352245983,1341493357445228255,16272805012835158495,16118182814782103024,11609516636794167385,11381524855824621050,11685115933426835249,3681021932425048545,18302911329832160170,11665201140495933696,1097486335580457790,9339893391729573379,17996301508740510176,17992102270805714269,12923606466472715677,14534969635010797054,18352385471323414000,9628131641828271517,13500067260432734687,15392723861894025726,17698566879697636587,1298899259896225771,1334646522482935775,16075209614225772772,2551816020834236743,17993026497297641793,11380813316869932701,5136882821124713318,7922326610706039044,16078977713051746470,16102231174888158712,16086928245020031081,16069326014416549138,14095690723816844630,112464620143113216,17710651441342409183,16185075051016457869,894491241123646704,11384371839850683888,16075139208622051814,11381011732154417001,16068922214178217767,11382700583625291129,2369077700934098823,16079642812544392770,11384389435096169337,9934668777691668455,210995276122021665,4170214197913542898,9077382859810446839,16096130330647196856,7538446743099012233,16111198716897915215,8691368497440397193,2292053519]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w28,w313,w5,w477,w3,w19,w34,w309],[w28,w313,w5,w3,w19,w34,w309,w403],[w496,w28,w313,w5,w3,w19,w34,w309],[w28,w373,w313,w5,w3,w19,w34,w309],[w28,w5,w0,w3,w614,w19,w34,w309],[w28,w5,w0,w3,w439,w19,w34,w309],[w28,w5,w0,w477,w19,w34,w309,w403],[w5,w0,w3,w390,w19,w34,w309,w403],[w28,w5,w718,w3,w19,w34,w309,w403],[w28,w400,w5,w0,w3,w19,w34,w309],[w28,w400,w5,w3,w19,w34,w309,w403],[w28,w400,w5,w3,w19,w34,w309],[w28,w373,w5,w0,w19,w34,w309,w403],[w28,w611,w5,w0,w3,w19,w34,w309],[w28,w613,w0,w3,w19,w34,w309],[w28,w5,w0,w475,w3,w19,w34,w309],[w28,w5,w475,w3,w19,w34,w309],[w28,w5,w0,w3,w386,w34,w309],[w28,w5,w0,w3,w19,w476,w309],[w496,w28,w373,w5,w0,w19,w34,w309],[w373,w478,w5,w0,w3,w19,w34,w309],[w28,w373,w387,w0,w3,w19,w34,w309],[w28,w373,w362,w0,w3,w19,w34,w309],[w28,w362,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 369 [4798759060872396274,9077438115728978190,3065226628862435276,18125263782783755329,1247453794675968157,16229054417326819551,11383281124384190977,1217117597764285928,17419797956402216143,1027644194822250797,15627219806200651521,13177511558716001824,187426160629584970,4151751877261479408,17769479380762139103,6143404983785060765,1988866630053632479,6989889653417283057,18226373781639846111,11380801457814719361,1425844454809355472,17467738551207579411,12509274706811791517,16085084842813887274,16361053910647969958,8668104927549976848,18098242064484267946,11608211516575443357,12320051914498945034,16073644148179963379,8897608241039022502,7922167340720945988,6741312129009848730,13266099129367277794,17604300323854714036,7922167345015931549,15680969345690374570,17341637259737143775,12240575609576888989,5919159492186595203,11198937091794443762,17918097968481151455,16084977887122659997,13447179669906086169,12240656014566332895,4587443155684516285,13309478004262647395,17663769412621087944,1960115244208688029,11087783796159405851,1776441]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w28,w373,w5,w444,w3,w19,w34,w309],[w28,w5,w0,w444,w3,w19,w34,w309],[w28,w5,w444,w3,w19,w34,w309],[w28,w373,w5,w385,w3,w19,w34,w309],[w28,w373,w5,w0,w3,w388,w34,w309],[w28,w5,w0,w3,w388,w34,w309],[w28,w373,w5,w0,w3,w19,w375,w309],[w28,w5,w0,w3,w19,w375,w309],[w788,w5,w0,w3,w19,w34,w309,w342],[w539,w788,w5,w0,w3,w19,w34,w309],[w5,w0,w760,w3,w19,w34,w309,w762],[w18,w5,w0,w3,w19,w34,w762,w342],[w18,w313,w5,w0,w3,w19,w34,w762],[w18,w400,w5,w0,w3,w19,w34,w309],[w313,w5,w0,w3,w19,w34,w762],[w5,w0,w3,w985,w34,w309],[w5,w0,w3,w19,w986,w309],[w18,w0,w760,w594,w3,w19,w34,w309],[w18,w5,w0,w444,w3,w19,w34,w309],[w18,w5,w0,w760,w3,w19,w34,w342],[w18,w313,w5,w0,w760,w3,w19,w34],[w18,w5,w0,w760,w3,w416,w34,w309],[w18,w5,w0,w3,w416,w34,w309],[w18,w5,w0,w760,w3,w19,w417,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 370 [16071844997256573157,11381363576210848409,16127264877612490555,4158040576185202982,9047153117648168671,17778486588606707935,11382768604352072301,16112645768929206139,16077100664459492025,16126156552693218233,17341637759759097273,16072394891839138717,16121371511936582089,12955131046489092998,18300622919072079710,18206328686351065501,5520837766954294173,1093122975470045663,13760994450590266032,5696481026032661684,7826679760525712347,16106026614357739999,17670400169832581913,15739505332363186477,14546499931473852895,10853102711123385849,6614063460248226271,11385092022184749535,11384442210630890945,14546549409481088827,4295745688941927924,44457330915359661,8897772395778465706,11382104229064694588,17681868774709262161,16097340604553323421,16134829539365617076,16139948882223148857,11383527416889472617,15699296091870191576,16094671934345551344,11382933398963327961,11380898460301399901,16095604342586740788,9804693351868201654,8592996997941090783,2166849219405842260,17127718377937641179,13267283161670491761,8207843384377892429,16437700931699729438,7923489870482808337,11383050204556964508,11381560859548392333,17602845814289134035,13177266543196609949,16122215900053967181,13021271977328770265,14833132363277245940,16964484445517690035,14175608554196241995,17675306503356269747,13063217708647789101,11381928702706032116,18142433598711217389,11381080979241852317,670941]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w18,w5,w0,w3,w19,w417,w309],[w0,w760,w594,w3,w19,w34,w309],[w653,w0,w760,w3,w19,w34,w309],[w5,w0,w760,w444,w3,w19,w34,w309],[w539,w5,w0,w760,w3,w19,w34,w309],[w5,w0,w760,w3,w19,w34,w309,w342],[w5,w0,w760,w3,w19,w34,w342],[w313,w5,w0,w760,w3,w19,w34],[w5,w0,w760,w3,w19,w34,w309,w403],[w5,w0,w760,w3,w416,w34,w309],[w5,w0,w3,w416,w34,w309],[w5,w0,w760,w3,w19,w417,w309],[w5,w0,w3,w19,w417,w309],[w18,w5,w0,w3,w623,w19,w34,w309],[w18,w5,w0,w3,w348,w19,w34,w309],[w18,w5,w0,w3,w324,w34,w309],[w18,w5,w0,w3,w19,w327,w309],[w18,w5,w538,w3,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 510 [14330448989082329530,12671404921149197996,12980182655245875803,16117712340184332961,10747227241174662361,18179307233810180575,13113129867589004957,13113633271881571831,12818367125119737333,6247915698494354869,6262782168343636447,13310364370041356771,13324426280963458248,10023635212123025841,17586085498267327883,16121952759441235613,2027422337228935897,14014333286804479828,17865390464037680449,16110851365049154973,18440515634251821801,8138560738954645405,11381715421363370463,18005232559477874511,12654545379573865975,8897933766244818705,1536010236738772469,5788702581069878651,13066195541312331604,17266226686528036343,16090598266636032853,16109905213415985145,17693304409206340435,13735409221419499165,2278256579758026229,14321698285366932661,12534579139767655251,10037251826826234656,5448321868793785849,14463744642921499531,16135110987770206387,3507727699033765945,11384512578454817503,17131123295302311727,18419147103951635633,3376381053662770507,10501642125844437820,6165038615967473141,13577778719354448351,783526621557508575,14218157453548440144,13092503069300665843,16076586428793575349,1980206842444947027,11897263050186103612,17958631058228360927,17704714151932855709,16852282579588444333,18005211994796301822,6604822284157467822,783480359324003834,4358143428914967498,16075918687133653845,783363148927470602,16148903266144662989,18305689561148939136,7563920687231149,16072786073789270463,16072234364883038490,12534954684037591834,200093439163624545,16103385417355628047,16093460827253634842,14330187984603645978,45508756659703298,16092564066651544287,3688722221363482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w18,w5,w538,w3,w19,w34,w342],[w5,w0,w444,w3,w19,w34,w309,w342],[w18,w313,w5,w3,w19,w34,w309,w342],[w18,w5,w0,w3,w19,w34,w342,w403],[w373,w18,w5,w0,w3,w19,w34,w342],[w18,w5,w0,w657,w19,w34,w309,w342],[w478,w18,w5,w0,w3,w19,w34,w309],[w478,w18,w5,w0,w19,w34,w309,w342],[w478,w18,w5,w0,w19,w34,w309],[w18,w595,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w489,w19,w34,w309],[w539,w18,w313,w5,w3,w19,w34,w309],[w313,w400,w5,w0,w3,w19,w34,w309],[w18,w313,w5,w0,w390,w19,w34,w309],[w18,w5,w0,w3,w390,w19,w34,w309],[w18,w5,w0,w390,w19,w34,w309],[w18,w313,w5,w369,w0,w19,w34,w309],[w18,w313,w5,w0,w3,w19,w34,w403],[w373,w18,w313,w5,w0,w3,w19,w34],[w5,w0,w415,w3,w19,w34,w309,w403],[w373,w18,w5,w0,w19,w34,w309,w403],[w373,w414,w5,w0,w3,w19,w34,w309],[w373,w18,w387,w0,w3,w19,w34,w309],[w373,w18,w5,w0,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 218 [8205426640005291810,16069091607716503026,151678965288799498,17357050732354854670,16079853921679438253,2157912374368923690,3287053652685079079,1013348046698005524,7922131514437297887,17371556800791179350,17305889713751700381,4354401632594091948,17666177759634842640,1261762122704970413,16076756254834895583,18240386927334126534,16123640910207513917,12537787028691877162,16073874905936819203,12534997911004379350,6595485736010400019,10551370027235420895,1308822823521759967,16134548046697430397,4242245143084528186,3311899306861243892,4242116237115711458,12534126751086468887,4242271749292089122,15253124842765135354,14941140223971441375,7922147557233602043,7925273075064369511,1013673712851743063,12534667431012217567,12534412865105164324,7254722119784915268,5395049852290391883,1987404619332640565,5443590457303686947,5174157003487]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w18,w5,w0,w3,w388,w34,w309],[w373,w18,w5,w0,w3,w19,w375,w309],[w18,w5,w0,w3,w19,w375,w309],[w0,w360,w3,w348,w19,w34,w309],[w662,w0,w360,w3,w19,w34,w309],[w0,w360,w3,w324,w34,w309],[w0,w360,w3,w19,w327,w309],[w597,w5,w0,w3,w348,w19,w34,w309],[w597,w5,w0,w3,w324,w34,w309],[w597,w5,w0,w3,w19,w327,w309],[w597,w0,w3,w348,w19,w34,w309],[w597,w0,w3,w324,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 441 [13021964033443179339,4344632562071362436,5425583434186983499,5395086601329981919,4340426863678452912,5395061204000918239,1991068129872358900,12535554761823017466,1977975193643367092,12534690803084812202,4948887288189012500,12748520528295538170,16478098979922820054,14967633920598690527,2476910916109970943,17788940741962477045,15470913297264133,17607631970802301947,7922078387973936557,17849932938350747743,9632624933550908845,4470965207665564383,13903140003145905887,12877958131740315435,14391165485359870645,6177631230472615344,920332978284210987,3122449381773368031,16086298282964157739,4265174792497138422,13093010524088808207,12738352040852569267,4275533818282487285,16072228514433447227,4268098784750580074,7091233801920485637,14509505096375275010,12347914362499741845,14509487531343501445,13099101100353195157,4255352672661903701,8911390877769663408,393877761375579003,12738973187595866171,6455166570853353399,11293814020446746335,8897844067571437792,8884569858230086367,6245916998078516347,8551762206320108811,10793259266091190528,6176063856897129228,899447842077017497,17679890436114276187,16103565340786534061,13237587657324809322,1437971799]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w597,w0,w3,w19,w327,w309],[w597,w313,w0,w3,w19,w34,w309],[w597,w538,w3,w19,w34,w309,w342],[w597,w538,w0,w3,w19,w34,w309,w403],[w496,w597,w538,w0,w3,w19,w34,w309],[w597,w0,w3,w19,w34,w309,w342],[w597,w0,w3,w19,w34,w309,w403],[w373,w597,w0,w3,w19,w34,w309],[w5,w538,w3,w489,w19,w34,w309],[w539,w5,w3,w19,w327,w309],[w662,w5,w0,w3,w348,w19,w34,w309],[w5,w0,w3,w348,w324,w34,w309],[w5,w0,w3,w348,w19,w327,w309],[w313,w5,w0,w3,w348,w19,w34,w309],[w313,w5,w0,w3,w348,w19,w34],[w5,w538,w3,w348,w19,w34,w309,w342],[w987,w5,w0,w3,w348,w19,w34,w309],[w988,w5,w0,w3,w348,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 455 [11441935941955946752,6178016589548059404,12536860280433411481,17703869726951858406,8853889608897787565,4012135202857397745,6159652523389673228,6413161201544813403,14230051239595209474,204596024375095476,8888798716532555808,4255340632022865333,8623814952124050143,2462109155967496741,12534285681098358843,186809183694166807,8866315392418446793,13163443529763708684,13983116236783542059,17446982203381408353,3115338301534623661,12829412983698670258,12534140250267583408,3581254471464788071,2648875429055893027,17534239698759758514,367234617649072301,10055175320701848610,1961508891355991116,8853851614411950875,39277970298446685,16433077084822495266,16086298282964158580,12330426848733168778,6586705725137836830,3311272031662289383,6629339530729099285,12533729727664053291,10213513891586695032,9631977693231374251,16071597394823405400,14440193780087784274,3315783880073462718,15613402530824062943,13453753700798935520,8895136277846472631,16138840573445363573,5551043955458437274,187707804304911860,6462089637634743007,4674901743627460352,8767935194595031808,16112100425156492155,12537329631166855834,4926263851535228713,18418279276938697439,13333738887208050451,15461403612421512694,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w5,w0,w3,w348,w19,w34,w309,w342],[w5,w0,w3,w348,w19,w34,w342],[w5,w0,w477,w3,w348,w19,w34,w309],[w5,w0,w477,w348,w19,w34,w309],[w496,w5,w0,w3,w348,w19,w34,w309],[w373,w5,w0,w3,w348,w19,w34,w309],[w373,w5,w0,w348,w19,w34,w309],[w372,w5,w0,w3,w348,w19,w34,w309],[w662,w5,w0,w3,w324,w34,w309],[w662,w5,w0,w3,w19,w327,w309],[w662,w313,w5,w0,w3,w19,w34,w309],[w662,w5,w538,w3,w19,w34,w309,w342],[w662,w5,w0,w3,w19,w34,w309,w342],[w373,w662,w5,w0,w19,w34,w309],[w5,w0,w3,w324,w327,w309],[w313,w5,w0,w3,w324,w34,w309],[w313,w5,w0,w3,w324,w34],[w5,w538,w3,w324,w34,w309,w342],[w5,w538,w0,w3,w324,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 486 [3075379836754701812,5149830210760452831,16068943173582124511,15036939578514472388,30027649852064772,12312694793728858847,13451683273828380152,15757522316931410655,17346423182524852959,16123060331829205933,403448628578967527,6319600170499223024,13093391276381889883,6126508336317594581,5834337309557177055,12536256507875474143,16074468275044548779,16507253588457749690,13840687920118947728,16567526924958923602,17606025244943048593,16122138679005252525,16073517355533991866,6147679344989040842,16163557533924666204,17495041628222249860,5971501906720930989,14618435922423647748,14618504817606180868,13747460923766732118,1013035072058475443,16091633784477952830,6137826391918754673,9074953763974078208,8897706161733754976,13595798599338646363,10505963299673035073,17639156140881167440,5749653472515431597,1184901836481338868,13042440142488394463,4747262526674850020,16169380548375651217,12738931127922478577,6455166570853353399,8897719567923011328,6574602289596553996,8888792688083447285,6320720008543522591,17656523635350156725,13672286893695659437,40579678520851127,12535785023978035605,12514933657977282701,6582949269170664885,12534934873993468245,13077142381351794109,2163490196694260565,8866634827253732575,7921838052666444923,17703869726952316942,17849372529473346989,195256681671490989,5525336387520823339,9263251289470054528,13453073282694769375,13432794214373754970,16113226334089174914,33770]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w496,w5,w538,w0,w3,w324,w34,w309],[w989,w5,w0,w3,w324,w34,w309],[w5,w0,w3,w324,w34,w309,w342],[w5,w0,w3,w324,w34,w342],[w5,w0,w764,w3,w324,w34,w309],[w765,w5,w0,w3,w324,w34,w309],[w5,w0,w477,w3,w324,w34,w309],[w5,w0,w3,w324,w34,w309,w403],[w496,w5,w0,w3,w324,w34,w309],[w373,w5,w0,w3,w324,w34,w309],[w313,w5,w0,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 473 [7975300904260644345,16081047494098732976,12536532464396581738,13293513446000539821,13669189857635778562,902910205697771466,17127946704822384581,3099233891064529584,17306075712096578304,15771468321536348589,18008451837596661768,14608194958776643245,9997349998778448000,17305959024495868600,14928075202643383341,3146656528756425398,16081794310876608047,16199076156139242010,896487969853910514,16117238122532233131,17663024347401981930,9280426772704010157,16072358246352646392,6683606565999659090,866315943372578572,12383505738798861440,12325239816566677260,16091581533995687551,13668651028104197626,15782878113000763588,6534939799132507355,868232852721354120,2165346374250093660,16111957361694613211,16070412169334931043,15805529740107122426,12535024872829189083,4463316500789692543,11362010300777442294,18077356182626758784,3899546268573437575,2200774273951914764,9268317816141647659,6341218632176696031,12360170893397121928,3137012204487637727,12535817403091902222,12361812390179482541,12536142005424313771,6125104400347123951,5439023502161446912,9199540194229204395,16080972449404073310,6583011388963510762,13687970308449588603,8842109418599216416,6455066260370643799,18223267299649247,6582949889323351541,94238919866293]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w313,w5,w0,w3,w19,w327],[w5,w538,w3,w19,w327,w309,w342],[w5,w538,w0,w3,w19,w327,w429,w309],[w432,w5,w538,w0,w3,w19,w327,w309],[w5,w538,w0,w3,w19,w327,w309,w403],[w496,w5,w538,w0,w3,w19,w327,w309],[w5,w538,w0,w3,w327,w329,w309],[w849,w5,w0,w3,w19,w327,w309],[w850,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w19,w327,w309,w342],[w5,w0,w3,w19,w327,w342],[w5,w3,w19,w327,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 440 [855490693218473365,6581928921788047191,8493671064243406261,13599000658991320208,16094471417823534597,899412999687502091,16622205936878202971,16072655335599848304,507423173288921546,8600480967682997751,24623265305332703,10006941157382052575,16091639696025562613,5836115221952723825,14629853226789178895,12613420637385820895,12788779538296998879,17657452482149408627,2008343466455007677,4737207123508837874,15771451630477589339,6609977440659798709,6572913452098022111,6623488745808849851,6583045143484336863,16094558745190055551,16194364704632517415,13092187379290823515,5890134023995880446,13688609405939736411,6031374468719008625,18209107436251624823,13485993055213009745,13688044227042457022,814126016154590081,918383458179046155,13238254949496569536,13247089779038991290,13748571242546061148,13597972234344778931,17560031212868894204,13482615973428830653,49738387200718028,4253214299775021115,11416044768648182647,8102163792039882224,13960586016669529056,16102587198798028663,12355532853688008475,12766543274859788203,16069883471601727349,6769955690260597570,13741535998111333159,16157639184409017843,2157235984899616242,3161433757990445072,17666460166574489075,13688540622739956413,13221089365211458434,16689842770520014522,16094491414119740338,14032643987169212971,8842570116689164007,246421570445230]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w5,w0,w852,w3,w19,w327,w309],[w5,w0,w3,w19,w327,w429,w309],[w432,w5,w0,w3,w19,w327,w309],[w853,w5,w0,w3,w19,w327,w309],[w5,w0,w477,w3,w19,w327,w309],[w5,w0,w3,w19,w327,w309,w403],[w496,w5,w0,w3,w19,w327,w309],[w373,w5,w0,w3,w19,w327,w309],[w5,w0,w3,w327,w329,w309],[w318,w5,w0,w3,w19,w327,w309],[w5,w538,w0,w3,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 513 [6573949149908822987,12699010471986770703,3710393271830443454,13455473514800475115,2282018082656221109,6562797943975687615,14675625191218563854,13363269736972698335,9348896089077272060,9075807422010563551,1082288125857357635,3161336439173668622,1422566886706032122,3728400935861083995,17743020707718380511,8205413022536790973,8467820584605302267,10645929991570451543,11798850970658602511,16117111462561536768,4818793702800552507,5619571441878314493,6475986589619445645,7542961116765404663,4314206266822626271,4314250272121861563,16937109883063018685,13688609405922138887,6176052606748285923,13096114484303148407,6623488745803054588,16094547809188699950,13203984095260294971,341693412792317243,17813952387121200629,8947490808838194589,6581366177987737461,4277112702256275285,17561630494887763726,855418368585335677,13453179933153093381,4953387092024802810,17831363596844185515,4284947393686230205,5467216831893097439,10717998354067883896,16115214237325831031,1025544680084306763,4026001947935732703,12349079024921058809,13640241621363554219,5467252554107958618,382906985768416526,13065325009383896944,11941962362524135930,9075807078963559253,6158621629348437923,16958222713963724279,16079590089639836603,15339185477986941650,14680428270527052729,13527506766526135131,16948309822860684123,16999782037126404575,13688045789282823003,13687630997982276354,2302392697639133011,17603409151817922485,13771992220617659581,13093580945851086261,17658184484271798199,13077234190308943293,4267228789067831162,8154856769797507039,12347607655257091039,8482342503886596955,12533688048048332557,16082907164225573324,71429049610763]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w5,w369,w538,w0,w3,w19,w34,w309],[w313,w5,w538,w3,w19,w34,w342],[w313,w5,w538,w0,w3,w19,w34,w403],[w496,w313,w5,w538,w0,w3,w19,w34],[w313,w5,w538,w0,w3,w390,w19,w34],[w313,w5,w369,w538,w0,w3,w19,w34],[w349,w5,w0,w3,w19,w34,w309],[w5,w538,w0,w477,w3,w19,w34,w342],[w373,w5,w538,w0,w3,w19,w34,w342],[w5,w538,w0,w657,w3,w19,w34,w309],[w478,w5,w538,w0,w3,w19,w34,w309],[w349,w5,w0,w3,w19,w34,w342],[w349,w5,w0,w3,w19,w34],[w5,w538,w0,w657,w3,w19,w34,w342],[w478,w5,w538,w0,w3,w19,w34,w342],[w349,w5,w538,w3,w19,w34,w309],[w349,w5,w3,w19,w34,w309],[w5,w538,w477,w3,w19,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 466 [8864211347731447234,16073798827752406520,2264741274889533402,9609519782905076703,11731730012833656,291572276792241656,12534107609552077838,5138816050324697703,900537054211596180,16079000451179023483,4156251866985790170,17789061014413303556,11050671943268110402,16072356463779355359,18220120750024931931,5074267482250772669,7788319008410693982,3332712614612229083,4757072100246691904,9282391557291241508,6620080544651702400,5153323621862470732,16070945596436771444,13689847614284886442,3287048172575281349,7773089106611804895,16080856677991969392,3268451683018967530,1417190296052953379,2595619418428599007,5770706374205763804,12535351607413104420,13688900721672118090,2181532087112038385,4645331124400253919,1088427460789273090,7773006415051096184,5097502226700863603,7403337263602196258,9902253975509887967,7773064208131451871,3158394696206040572,8336857986968942047,7773073185297004512,13686856942277344767,8925997554528388903,16121389066635571828,17654792096692699114,841592965027725997,18077390277727623903,1345999508290584048,16098044249838607327,12533555154972315290,14618416774773882999,8072843077785452558,9832576277377911775,9781246077114918724,2193790300650568671,9359639400157159908,16433221109014456094,16101919963398427254,4924537212535012395,142310367]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w478,w5,w538,w3,w19,w34,w309],[w5,w538,w0,w3,w439,w19,w34,w309],[w5,w538,w3,w439,w19,w34,w309],[w5,w538,w0,w477,w3,w19,w34,w403],[w783,w5,w538,w0,w3,w19,w34,w309],[w783,w5,w0,w3,w19,w34,w309],[w400,w5,w538,w0,w3,w19,w34,w309],[w613,w538,w0,w3,w19,w34,w309],[w5,w538,w0,w683,w3,w19,w34,w309],[w5,w0,w683,w3,w19,w34,w309],[w5,w538,w0,w475,w3,w19,w34,w309],[w5,w538,w475,w3,w19,w34,w309],[w5,w538,w0,w3,w386,w34,w309],[w5,w538,w0,w3,w19,w476,w309],[w496,w373,w5,w538,w0,w3,w19,w34],[w362,w538,w0,w3,w19,w34,w309],[w5,w538,w0,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 467 [12537400000146960866,9776737237071029481,16924523748895940386,17833458338315886466,17902059996614780349,16086187130432230290,2689873853860329210,6561284493734385042,6582930047631444959,17437513282885644850,11852901531487076269,10929657970797559284,13146037959099342658,13929863312750765750,1243775742883249590,5178873663673273892,9747046920678186491,12534695867654881668,14271386356453079183,12533874160125993581,17892429650740240203,17803219643446894509,5141948638103561405,13686690122089383903,15862425203092023157,16100962264641363732,522907906665760154,7400095208928309474,1446821110542728159,2180703054641099076,629930831692274399,1782847963061030619,1244167966559616503,10078849771256519391,5603225870412187458,9171427525433208308,16077326991563612684,16094648945080542091,13811968786463989257,8668267593286513128,17638331327668059934,16078474861110315197,1708758575914044291,16102540265606985656,8883264384887847243,4463669521201422983,711423253155160776,16775818419767212063,2196432666371022705,17904161332723735519,8883559114414745533,17922883009121083154,16094008838083633069,3614662131135637131,14066252068358434293,13025753033988864852,5814346535539792720,16554656540849896949,1778347726106404130,16133721243950530041,12536841912486854650,17889]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w5,w538,w444,w3,w19,w34,w309],[w5,w538,w0,w3,w388,w34,w309],[w5,w538,w0,w3,w19,w375,w309],[w5,w0,w3,w489,w19,w34,w342],[w5,w0,w3,w390,w19,w34,w309,w342],[w5,w369,w0,w3,w19,w34,w309,w342],[w373,w313,w5,w0,w3,w19,w34,w342],[w313,w5,w0,w657,w3,w19,w34,w309],[w478,w313,w5,w0,w3,w19,w34,w309],[w313,w5,w3,w390,w19,w34,w309,w342],[w313,w5,w369,w3,w19,w34,w309,w342],[w373,w313,w5,w3,w19,w34,w342],[w478,w313,w5,w3,w19,w34,w309],[w373,w5,w0,w477,w3,w19,w34,w342],[w784,w5,w0,w477,w3,w19,w34,w309],[w784,w5,w0,w3,w19,w34,w309],[w478,w5,w0,w477,w3,w19,w34,w309],[w5,w718,w3,w19,w34,w342],[w373,w362,w0,w3,w19,w34,w309,w342],[w362,w0,w3,w19,w34,w309,w342],[w373,w5,w0,w3,w388,w34,w309,w342],[w5,w0,w3,w388,w34,w309,w342],[w373,w5,w0,w3,w19,w375,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 487 [10078865169614803541,5767949468589338104,16088017099361835790,6582952853220118042,16093806848267302267,3163846880345109130,15804621324675926920,13688045915556263182,16137230177678415125,6381420211796308055,16091848368553941851,4321271984596169610,6191233413729442423,1206392632974880250,6554977941758884949,6331979772173164379,8599465622099107313,8683190772165532507,2498926546559468615,13312071552235781620,10127433660594470916,6620011356017757151,17429204052614888949,16080592789902920125,74658982324468107,379780464959545109,16120843723269063185,16119928917764026251,4630716225303168603,13688826428141190640,6168769691436533577,8469135363906225440,8383298236478626783,2182165402046471416,6620141204580572127,16088111881428148806,7225203385014548891,6611678675898263218,8270523980411126801,5148339910582997703,5439186252819891998,2180277812871708164,9512761352416885472,16433221109014456094,13734816868026151461,2432132773683248627,16554655758391059996,17447818784489492706,12836598908398021277,17488079544841354018,11231884195749484989,13011989126415302137,18066949360686643330,11231837402643887549,9564835855160178774,17910006115294944760,14607577938831072624,17864018251412584579,12384804133661256381,1876]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w5,w0,w3,w19,w375,w309,w342],[w373,w5,w0,w481,w3,w19,w34,w309],[w5,w0,w481,w3,w19,w34,w309],[w903,w373,w5,w0,w3,w19,w34,w342],[w373,w387,w0,w3,w19,w34,w342],[w373,w362,w5,w0,w3,w19,w34,w342],[w373,w362,w0,w3,w19,w34,w342],[w794,w373,w5,w0,w3,w19,w34,w342],[w373,w5,w0,w444,w3,w19,w34,w342],[w372,w373,w5,w0,w3,w19,w34,w342],[w373,w5,w385,w0,w3,w19,w34,w342],[w373,w5,w0,w3,w388,w34,w342],[w5,w0,w3,w388,w34,w342],[w373,w5,w0,w3,w19,w375,w342],[w5,w0,w3,w19,w375,w342],[w373,w5,w0,w481,w3,w19,w34,w342],[w373,w5,w0,w481,w3,w19,w34],[w5,w0,w481,w3,w19,w34,w342],[w373,w5,w0,w657,w3,w19,w34,w342],[w373,w478,w5,w0,w3,w19,w34,w342],[w478,w5,w0,w657,w3,w19,w34,w309],[w478,w658,w0,w3,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 501 [8193093854712553275,8186382449983222711,17503145110162349023,13090802253453294242,11743900686272133818,8844497328173473655,9487922527326827127,7583483721793448927,4933429578324207286,15842374948455881695,12384633173373824108,12384766530254070808,16103372394192428833,16130413908293790635,13739320427956347307,12735017747834650098,2502839463422180851,6031363044974771167,13537576573560140338,13688616159445499381,18067280190126482059,16130695383538973629,13686663430440615611,14690527296025779996,7835693340197436916,16108458819467070431,12536556672043694539,16103970528553590570,1066191459364486603,16135005199425063903,16081718690883505867,13687003701776950235,13688794137909518157,16108740314417534829,629342432676149723,15843396023188184031,14609102274851450556,16081222588184832991,13689742060314032571,15843537861058748412,18284050282497908363,16996491667243592671,7362810259720551922,6263345304796042207,13324989657951548597,17826055653984958391,14793747238435671341,3143158440175984427,3110756932004263695,16124432542406224776,8141078620286089065,18224906245817366287,12393552127146843837,17908172354441223135,18149242331956322160,12969205327953001137,16095792453140836602,9995474978284943099,17559741517239548600,7763641415514135485,17499826027192437727,16116991620903050685,13688968004732059355,13816471339426360223,6670921240456002527,13240296893465885349,3312787711828041207,4313689727343779805,4278969104183621087,4268005956421417951,16128936146328566647,17369503789512259689,4669655625270763725,17409754391396027615,8128428568974702093,18027807017186888927,14842380086404419789,18066043378308459440,4957301199433856930,13687984063691156447,16085940817142608427,4521035565419590619,18378310194011442399,130025077895833133,2435875341799070943,8071100978723757279,13688542087394999799,13687644831023580298,4593095756223405871,5894633851740359903,2674257611109712673,3800677875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w658,w0,w3,w19,w34,w309,w342],[w990,w478,w5,w0,w3,w19,w34,w309],[w478,w856,w0,w3,w19,w34,w309],[w478,w658,w5,w0,w3,w19,w34,w309],[w478,w658,w0,w3,w19,w34,w309],[w478,w5,w0,w444,w3,w19,w34,w309],[w372,w478,w5,w0,w3,w19,w34,w309],[w659,w0,w3,w489,w19,w34,w309],[w659,w0,w908,w3,w19,w34,w309],[w622,w0,w3,w489,w19,w34,w309],[w313,w622,w0,w3,w19,w34,w309],[w373,w622,w0,w3,w19,w34,w309],[w5,w0,w908,w3,w489,w19,w34,w309],[w991,w5,w0,w3,w489,w19,w34,w309],[w992,w5,w0,w3,w489,w19,w34,w309],[w313,w5,w0,w3,w489,w19,w34,w309],[w313,w5,w0,w3,w489,w19,w34],[w313,w5,w3,w489,w19,w34,w309],[w5,w0,w477,w3,w489,w19,w34,w309],[w313,w5,w0,w908,w3,w19,w34,w309],[w313,w349,w5,w0,w3,w19,w34,w309],[w539,w5,w0,w3,w390,w19,w34,w309],[w539,w5,w369,w0,w3,w19,w34,w309],[w539,w313,w5,w0,w477,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 446 [12809968092369169375,3326401878157030323,12949569523227630815,2356422928373656354,16079571265473624843,15687768257440413468,18229211384609151893,16321552967641348923,2572601206916939249,4675412280843385630,16109883787439119388,814127184131275292,3612744253093649631,9075347166859173087,2080629827616562966,14839968372078657023,3233341325385195266,2401411321100629459,2426582745404842975,9596290890573556959,2080556752628493535,16151996402508103770,12990484145150115955,2308220033605548175,16431169945710539371,8683472376189980593,4468241953888695367,16736633541453956103,7072488828836475057,16734663591966143300,2594108724368339121,8659541504543127519,14839473136623634504,11731305575537434514,14037140260487613944,3621750669218860535,16466434632905313780,7729829830180873904,13686987709102219042,56926055967880629,16069914344402337869,17294733923108909372,14839435324007968045,4386334298371014739,17959475171235968951,16123957569858282445,540217412605050172,1028870515913395748,2379252939591638801,16077866337992785997,3233429286309594035,11381921985669156350,16074337662436826994,17589971571323257862,6620017831913723085,5539228796083355132,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w539,w373,w313,w5,w0,w3,w19,w34],[w313,w349,w5,w0,w3,w19,w34],[w539,w909,w313,w5,w0,w3,w19,w34],[w539,w313,w910,w5,w0,w3,w19,w34],[w539,w788,w313,w5,w0,w3,w19,w34],[w539,w313,w5,w0,w3,w390,w19,w34],[w539,w372,w313,w5,w0,w3,w19,w34],[w539,w313,w5,w369,w0,w3,w19,w34],[w313,w349,w5,w3,w19,w34,w309],[w539,w313,w5,w3,w390,w19,w34,w309],[w539,w313,w5,w369,w3,w19,w34,w309],[w5,w0,w477,w481,w3,w19,w34,w309],[w539,w5,w0,w3,w439,w19,w34,w309],[w539,w373,w5,w0,w477,w3,w19,w34],[w373,w784,w5,w0,w3,w19,w34,w309],[w539,w373,w362,w0,w3,w19,w34,w309],[w539,w362,w0,w3,w19,w34,w309],[w539,w5,w0,w444,w3,w19,w34,w309],[w539,w373,w5,w0,w3,w388,w34,w309],[w539,w5,w0,w3,w388,w34,w309],[w539,w373,w5,w0,w3,w19,w375,w309],[w539,w5,w0,w3,w19,w375,w309],[w313,w5,w0,w3,w858,w19,w34,w309],[w313,w5,w0,w859,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 330 [14839932710962420703,14841723407745998660,5539184020475365236,14842541520355980361,14843385944891776964,5122226583437801716,13236744368243470340,3310150523045662199,6692073467732799741,9569577861001891318,2035790643931237874,17531633348369865951,17592131001136428237,18184654776776504781,9105398344877823181,1427065160282754271,7845130281004944882,16092044124955493489,14839963312730309484,5220833113678864355,16123957560898090824,17567971735221128764,7845138273450315252,6140991349905638517,4911364368874294495,14841743198940220914,16085000578832476038,7845037002602979755,2676934955975730106,12733015537012709599,12948354072127343395,15182673254659519011,6110806085299523061,13627790002983718388,9848183598116949490,6391397263553335083,15986612665352228344,4463838123804887736,12359650750319274843,11744311267122012075,8844063475336273723,9019829462781213454,8342825377118871413,17562401886567230687,16072915292182244157,16109775046284328556,966981234927349143,16134565610478194962,89423724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w313,w5,w0,w3,w700,w34,w309],[w909,w5,w0,w3,w390,w19,w34,w309],[w909,w313,w5,w0,w3,w19,w34,w403],[w910,w5,w0,w3,w390,w19,w34,w309],[w313,w910,w5,w0,w3,w19,w34,w403],[w313,w5,w0,w3,w439,w19,w34,w309],[w313,w5,w3,w439,w19,w34,w309],[w788,w5,w0,w3,w390,w19,w34,w309],[w788,w5,w0,w390,w19,w34,w309],[w788,w313,w5,w0,w3,w19,w34,w403],[w5,w369,w0,w3,w390,w19,w34,w309],[w313,w5,w3,w390,w19,w34,w309,w616],[w313,w5,w0,w3,w390,w19,w34,w403],[w373,w313,w5,w0,w3,w390,w19,w34],[w373,w313,w5,w0,w390,w19,w34],[w794,w313,w5,w0,w3,w390,w19,w34],[w993,w5,w0,w3,w390,w19,w34,w309],[w994,w5,w0,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w19,w34,w309,w616],[w400,w5,w0,w3,w390,w19,w34,w309],[w5,w0,w477,w3,w390,w19,w34,w309],[w5,w0,w477,w390,w19,w34,w309],[w496,w5,w0,w3,w390,w19,w34,w309],[w373,w5,w0,w3,w390,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 276 [3127277922186898262,15842339904853766955,14524871106467924812,11384985368485728953,8997958502914897192,12861400219867896657,17328971228285066071,16105291040313301297,2773533915368821628,12961242359344717596,4904795014968434519,14839445580850508481,13093569630536226135,756034536700468055,5174061567571102175,6581932226889895413,8998078478818382053,8998011028339465721,11508893806961872373,3601891100369518064,1908954286058732767,9077423821672996689,430038724468530986,5876316842719463375,16535904206916058335,11006217931386123696,13381284750969785845,10150906417569920437,6399041903035731443,6770753980828472095,5204717568049723698,1566398933353860063,16126533232773325535,14841998173619179784,16526899703420245319,16107350501551878416,18054050221352940199,2057264462553734961,10151054796309454605,11303808563373080926,23952193036528]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w373,w5,w0,w390,w19,w34,w309],[w794,w5,w0,w3,w390,w19,w34,w309],[w313,w618,w0,w3,w19,w34,w309],[w313,w5,w0,w444,w3,w19,w34,w309],[w313,w5,w444,w3,w19,w34,w309],[w313,w5,w0,w3,w413,w34,w309],[w313,w5,w0,w3,w19,w370,w309],[w372,w5,w369,w0,w3,w19,w34,w309],[w372,w5,w369,w0,w19,w34,w309],[w372,w313,w5,w0,w3,w19,w34,w403],[w313,w369,w0,w860,w3,w19,w34,w309],[w371,w313,w369,w0,w3,w19,w34,w309],[w371,w313,w0,w3,w19,w34,w309],[w313,w5,w369,w475,w3,w19,w34,w309],[w313,w5,w369,w0,w3,w701,w34,w309],[w313,w5,w0,w3,w701,w34,w309],[w313,w5,w369,w0,w3,w19,w315,w309],[w313,w5,w0,w3,w19,w315,w309],[w313,w5,w369,w0,w3,w19,w34,w403],[w313,w411,w5,w369,w0,w3,w19,w34],[w373,w313,w5,w369,w0,w3,w19,w34],[w373,w313,w5,w369,w0,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 515 [17989874253148688613,8886377019724913293,16109909309792825573,14469489826283257779,17554150695982446001,17626208304032114893,6222110054864969521,6154887926994916124,816753197891406899,11384721486838294869,6241108771416790344,10228032463154404187,11251896084120526746,5966077933177327093,13077140340173744351,6071566765279809109,13093540601496129012,8637720850538911669,15806118325172887385,17359500089444629467,6163703831981554749,13093575785893449205,8637720850538911669,17677676231007270234,6320093294078446029,11007887167951582555,6692161479110604767,13077146390987857758,12235706778816892757,18012654656871522123,6560282298552097661,3698917287508090357,11303850883066547701,16562495559750220631,11079944761961668497,12456810852306431199,6580230605876415989,17770323563962006363,9123412735871130061,2959102092659838448,4290468037439112719,17990999981502101906,18063057649132484557,16125927896574298269,18423346375237094828,14539480386311797629,8997930104521343529,13021531346201857531,16130932608354536640,17422557649087361719,18351288652318701005,14840131391538863053,12456695606553660475,16112047614235303716,16108158569143803004,13237975822206104764,17422384030048549943,11870852776587937741,16121615062127852767,16103472374287416259,8897859205541115580,14839879526786907359,13609837177112158058,13609803092234849780,13609855868729019900,14839880557526769471,17351488977846984663,11920796001852136653,17902616959384181727,16080205763034729533,13689355034770142871,13609692041455656777,6687270182470864379,17927949943779544287,16919445572039056589,14938576015122152671,14841541846229140759,18049546691047907244,11420248069894028493,12955976462668774623,8867127850836054293,14839613577416257765,17966465832254830055,14762654289406528461,61670673919]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w5,w0,w3,w701,w34,w309],[w5,w0,w3,w19,w315,w309],[w373,w5,w369,w0,w19,w34,w309],[w920,w313,w5,w3,w19,w34,w309],[w313,w5,w0,w477,w3,w19,w34,w403],[w313,w5,w0,w477,w19,w34,w403],[w313,w5,w0,w683,w3,w19,w34,w309],[w373,w313,w5,w0,w3,w19,w34,w403],[w373,w313,w5,w0,w19,w34,w403],[w313,w5,w0,w683,w3,w19,w34,w403],[w313,w5,w0,w683,w3,w19,w34],[w5,w0,w683,w3,w19,w34,w403],[w313,w5,w718,w0,w3,w19,w34,w403],[w313,w400,w5,w0,w3,w19,w34,w403],[w313,w783,w5,w0,w3,w19,w34,w309],[w313,w613,w0,w3,w19,w34,w309],[w313,w5,w630,w3,w19,w34,w309],[w313,w5,w0,w3,w386,w34,w309],[w313,w5,w0,w3,w19,w476,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 428 [17127718309093105459,16870162176372055713,1707230257779439537,3683560687149177790,16479007354201535199,16251659204683832993,13687666181335540912,4515387864964194264,16074770066602335819,994726318060165020,13686743068123980202,2451377274696148456,6557335276488772864,1562922730548198235,10997224899996012018,16072823764093623519,5005619337911742147,16107037088232379527,4453481762797941468,9645830027181923551,2401135341528866015,8434820875258032722,2618984901524380895,16113261482283615199,3333267888124431068,18190847563437931743,16131275926232042813,15915439883974210276,17360496387238524862,16086521362253815501,17068496882559218924,11443075924463898102,2603835734127099378,10154736527122232337,12535750656214822111,1762078150574507097,16105150302988853028,1300393361043386876,10150854376573501924,826141282298531320,14402276041760922591,8578872800107339262,4747485069754486260,2198284993515282196,21710957141295591,16317813066296062436,13670702758877926465,8880322151038707597,4908403835287351780,8207829119413046769,2471699881301630750,5221075903245212639,1864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w496,w373,w313,w5,w0,w3,w19,w34],[w313,w362,w0,w3,w19,w34,w309],[w313,w5,w385,w3,w19,w34,w309],[w313,w5,w0,w3,w388,w34,w309],[w313,w5,w0,w3,w19,w375,w309],[w373,w313,w387,w0,w3,w19,w34],[w373,w313,w362,w0,w3,w19,w34],[w373,w313,w5,w0,w444,w3,w19,w34],[w373,w313,w5,w444,w3,w19,w34],[w373,w313,w5,w385,w0,w3,w19,w34],[w373,w313,w5,w385,w3,w19,w34],[w373,w313,w5,w0,w3,w388,w34],[w313,w5,w0,w3,w388,w34],[w373,w313,w5,w0,w3,w19,w375]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 493 [4597597962511703263,14839742645479092091,6440931204030848863,5880821335700353574,13068051166262510389,972203134678898000,14839999373464275423,8888798699401900605,13077149902130468277,4901122902465839189,6581929172460752368,14840689569345747125,6574265740261897720,3129225458209870789,17710579196668893589,9677355344564062653,6582949824899698165,4259092111528802229,14839533255295179579,14230033477595190569,4465762912551197523,11381396562599295869,16103110811626370520,10218095180552435532,8897799727722462431,10751721721894230869,6340188096183251173,6139010306189253390,6006495269942286259,14842453556901532499,8887815241011688895,6772533521834376415,17967026416904822542,16093356941998009661,1441395972287434492,17502586008539839993,15994452273819676621,6076799409888224528,411431813141330702,15996500961358831515,15906149512517717056,16501414700746071545,16095580154519936912,6561277424220984540,16110918849152282853,5426959658339645709,18221446822501519589,17676925268126463324,6187065553088102621,6489088221477819771,16110703753775332639,701991279025044947,17656588794779311071,6581365971828980941,1021752459814478303,9646591538064446431,6614545101596900244,17972141707054511839,15994454615649092781,6620535531163835328,999618741395767087,2152574779205475839,1032928630430359025,6165372884464849263,15992297529662230009,17788338184604570912,2152574753978027469,10771384742486301524,24524084191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w313,w5,w0,w3,w19,w375],[w920,w5,w0,w3,w439,w19,w34,w309],[w373,w5,w0,w3,w439,w19,w34,w309],[w373,w5,w0,w3,w439,w19,w34],[w5,w0,w477,w439,w19,w34,w309,w403],[w5,w0,w3,w439,w19,w34,w309,w403],[w5,w0,w3,w439,w19,w34,w403],[w372,w5,w0,w3,w439,w19,w34,w309],[w920,w995,w0,w477,w3,w19,w34,w309],[w920,w373,w5,w0,w3,w19,w34,w309],[w920,w5,w0,w477,w19,w34,w309,w403],[w920,w5,w0,w3,w19,w34,w309,w403],[w5,w0,w444,w477,w3,w19,w34,w309],[w5,w385,w0,w477,w3,w19,w34,w309],[w5,w0,w477,w3,w388,w34,w309],[w5,w0,w477,w3,w19,w375,w309],[w373,w5,w0,w477,w19,w34,w403],[w373,w387,w0,w477,w3,w19,w34],[w373,w5,w0,w444,w477,w3,w19,w34],[w373,w5,w385,w0,w477,w3,w19,w34],[w373,w5,w0,w477,w3,w388,w34],[w373,w5,w0,w477,w3,w19,w375],[w5,w718,w0,w477,w3,w19,w34,w309],[w400,w5,w0,w477,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 411 [3420974237364491669,14840813012055285594,6581928921901359052,16347974258499909045,6771529611526159857,13599001257002645848,12006028811348438517,16103600893235120863,13122890431936707345,13479800881145781749,13093577516389621237,17357217314427182583,6055404019770061714,17702275605193678324,2152506345415623133,13687596082122579454,18019709102060330890,5425449598444582957,17672738326808753578,17384701548119939021,5545584008066220509,11664664445586693620,16072809605920644602,3305504541318102045,8998053370783791785,6535530052433338180,11192626311358092019,16090185944380136947,3399618834132545069,8259025850345583635,16105397778741321473,3608471753950583853,5443603530775598145,15995129871437892395,13668680340634291154,5428161108299265981,11653428297303083912,18094864763409013531,14559704017232650973,13436390144499727523,5856108734453556165,1261502529651414872,2788328768430880884,1960154293030783826,2467161015622433051,17383296136637428619,16275432454995530717,1777759913871531796,13066417924210630111,16108130966778371508,6035884218832433197,7196173525126602523,17418140210022828629,3619868959373398749,15994669664646323986,3017152279248574323,17594964653397695991,989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w440,w5,w0,w3,w19,w34,w309],[w5,w718,w0,w477,w3,w19,w34,w403],[w400,w5,w0,w477,w3,w19,w34,w403],[w440,w5,w0,w3,w19,w34,w403],[w440,w5,w0,w3,w19,w34],[w440,w5,w0,w477,w19,w34,w309],[w440,w5,w0,w19,w34,w309],[w919,w718,w0,w3,w19,w34,w309,w403],[w919,w0,w3,w19,w34,w309,w403],[w5,w718,w0,w3,w377,w34,w309,w403],[w5,w0,w3,w377,w34,w309,w403],[w5,w718,w0,w3,w19,w540,w309,w403],[w5,w0,w3,w19,w540,w309,w403],[w400,w5,w718,w0,w3,w19,w34,w309],[w373,w5,w718,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 454 [17887698513510165286,17780458999239430877,17493888365112300509,3183050651050943453,16073984929135011297,4965145960886696935,1015305633245813983,2829518701637930516,16077824140105342755,17739080236284218429,10582880660374212221,15996196398380741201,1266318469412893427,17906960690720923412,9075391116774683869,2251200875728859630,15992905993961113716,17748087262130942532,17633877430703715549,11879926771288347869,2166851236856478330,5440877741753021624,8830055141490718795,2168400611051770930,3305398988140847410,9746195800924443679,15996027074965795554,16107130518319783908,1040997678232535389,2198352819510186308,9359639400157168103,12924731844326385784,16140564554265779698,16078803267185943901,1959828202637627372,5488518717475185203,17488077345818094370,17918527546449409501,1020919118018056141,16105638088913642463,18066954468951851260,17918604141700629469,13297649451411453469,6764190336596293770,8673333785077971638,13218315268094114567,6764132870452616819,15992537173940943544,8843582766145468309,4717439099638561463,17903459934349942560,5840146029760447965,15994786817997397489,8745391825375930357,1105]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w5,w0,w3,w377,w34,w309],[w5,w0,w3,w19,w540,w309],[w373,w400,w5,w0,w3,w19,w34,w309],[w996,w400,w5,w0,w3,w19,w34,w309],[w400,w997,w5,w0,w3,w19,w34,w309],[w372,w400,w5,w0,w3,w19,w34,w309],[w5,w0,w475,w3,w19,w34,w403],[w5,w0,w3,w386,w34,w403],[w373,w362,w0,w3,w19,w34,w309,w403],[w362,w0,w3,w19,w34,w309,w403],[w5,w0,w444,w3,w19,w34,w309,w403],[w5,w385,w0,w3,w19,w34,w309,w403],[w373,w5,w0,w3,w388,w34,w309,w403],[w5,w0,w3,w388,w34,w309,w403],[w373,w5,w0,w3,w19,w375,w309,w403],[w5,w0,w3,w19,w375,w309,w403],[w373,w362,w0,w19,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 396 [13096996341738908416,13097235939706713538,2223371932004811442,8911241430159974315,17127873137906252680,17718532291543206578,8673359512221740621,17563673226209110843,8998257438767134429,17612979643752422367,15994091935151904477,10799059573015571318,7917235265678417835,15994391942036897465,7917247734305789350,7917203272498601468,9258801766267442559,9070004605574099554,9070111651684343281,1021616586197819251,1244250823564858147,3594584166225167496,2166763715153108498,2199021133370388968,6331483508172596708,7053259880659039003,2565255185465029474,7917084903168269535,16299005455826627387,3108130440988439090,12222192205773713931,5507304028989136095,1460047253817540884,13649811257608311873,5452583569099054578,13295397836350507909,16107376808766005122,9587746594249805421,4385254508632517547,15993828049406176136,17167145336769588087,18047858003228171835,17817557321914450061,17788646229591158221,15994343756436807339,8483294556055907207,15993856631232427943,16085540322833410983,14511216138390846333,37568661140769]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w362,w0,w19,w34,w309,w403],[w373,w5,w0,w444,w19,w34,w309,w403],[w373,w5,w385,w0,w19,w34,w309,w403],[w373,w5,w0,w388,w34,w309,w403],[w373,w5,w0,w19,w375,w309,w403],[w5,w0,w19,w375,w309,w403],[w612,w0,w475,w3,w19,w34,w309],[w612,w475,w3,w19,w34,w309],[w612,w630,w0,w3,w19,w34,w309],[w612,w630,w3,w19,w34,w309],[w612,w0,w3,w386,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 300 [3581253625443004867,12948888731191206427,3110613124187631137,10943166689307405115,2029928528552123893,13982970817602777413,9070156571227149633,4463838780131556030,3331406263789246479,17710368107079267253,12387113368965339101,17572829951633487646,2178466423145608561,6565873728962672287,17503058570441096671,1791863906518928845,2464364136610860715,9502913433837154923,13299043805081757470,2173110933786992255,2180277812825547043,8349988452520853985,2788394752166888673,1302159515574284907,16221475372448414526,3594584016619511425,1289188867908443666,9844325506939480094,2441271085403213447,2198285613204446849,4677120755196903911,94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w612,w0,w3,w19,w476,w309],[w613,w0,w475,w3,w19,w34,w309],[w613,w475,w3,w19,w34,w309],[w613,w630,w0,w3,w19,w34,w309],[w613,w630,w3,w19,w34,w309],[w613,w0,w3,w386,w34,w309],[w613,w0,w3,w19,w476,w309],[w0,w312,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 277 [2193789658017706466,1289188867909226980,3687926806289549470,2198848597324931682,8577983458433712615,2530504505912583179,9358794769051845089,16751292612996097822,3692430758097870400,4663319848573342226,1737898967116669214,1305500947447234839,8207843383073206760,5035432171235566622,16222843430807439240,2198285613204446849,8684876819244925415,1305500947444547816,8207843383073206760,5179547359311422494,10228535009469171592,5484869002618068880,16288149726457642507,12817875707693806785,129035543520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w373,w613,w0,w3,w19,w34,w309],[w5,w630,w0,w475,w3,w19,w34,w309],[w5,w630,w475,w3,w19,w34,w309],[w5,w0,w475,w3,w386,w34,w309],[w5,w0,w475,w3,w19,w476,w309],[w0,w475,w861,w3,w19,w34,w309],[w668,w0,w475,w3,w19,w34,w309],[w373,w5,w0,w475,w3,w19,w34,w309],[w373,w5,w0,w475,w3,w19,w34],[w475,w861,w3,w19,w34,w309],[w668,w475,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 361 [10223119056016449062,16105228019075943922,16071973254161466509,1202662824617145997,16090686227027665697,5208537300060345084,2536338090241499943,2193789846794941246,9359639400157155812,2536338246808494449,13670709741330399713,3640894316207007629,5150008977821741794,8179069217692720660,14402286359350297057,12948325990906043898,12942092118324552115,3441792176645911231,3115234054089947998,10028142195958526690,17447943171762498443,13026865008655703165,3583108480312127920,15996233780689574670,15992467947989229464,16108124482218882435,13690830576128523405,15993365149521286216,11375822032841072616,11789824913443778881,16228877247017659891,11647633209036158129,4510882433728717610,10367879108814913067,2171213424765381424,12554032511777975083,1957811892864823858,16401122421908430622,1953202258815169062,29833298649643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w373,w5,w475,w3,w19,w34,w309],[w5,w630,w0,w3,w386,w34,w309],[w5,w630,w0,w3,w19,w476,w309],[w373,w5,w630,w0,w3,w19,w34,w309],[w630,w998,w3,w19,w34,w309],[w999,w630,w3,w19,w34,w309],[w373,w5,w630,w3,w19,w34,w309],[w5,w0,w3,w386,w476,w309],[w373,w5,w0,w3,w386,w34,w309],[w373,w5,w0,w3,w386,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 363 [5322689652974564066,15994556452814567391,11375936427052103785,4769893777925857144,1243350339679788529,2392013053541778567,1289188897768309729,3687929610999658625,16437700932236612386,16069732375268458769,16180864592170211097,2533215270617079280,17959405897077779,16311478967182507522,2428314528651096095,423916893765315358,2480988477851362050,2499974649210843827,226075128556008114,16105225075652664799,15994286203807436445,1378402645237954314,1446777941127106034,2198075343974049905,4748797875261948391,16311546267581538590,15994449061478085170,13190622117092660282,4769893777843019639,1244138644877638436,12528771670691039367,15994453459524596517,9563584983277322618,13773036432637536075,12283650771326673723,16247482794101972503,494213]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w5,w0,w3,w19,w476,w925,w309],[w924,w5,w0,w3,w19,w476,w309],[w373,w5,w0,w3,w19,w476,w309],[w5,w0,w3,w476,w1000,w309],[w373,w440,w5,w0,w3,w19,w34,w309],[w496,w5,w0,w444,w3,w19,w34,w309],[w496,w5,w385,w0,w3,w19,w34,w309],[w496,w373,w5,w0,w3,w388,w34,w309],[w496,w5,w0,w3,w388,w34,w309],[w496,w373,w5,w0,w3,w19,w375,w309],[w496,w5,w0,w3,w19,w375,w309],[w373,w440,w5,w0,w3,w19,w34],[w496,w373,w387,w0,w3,w19,w34],[w496,w794,w373,w5,w0,w3,w19,w34],[w496,w373,w5,w0,w444,w3,w19,w34],[w496,w372,w373,w5,w0,w3,w19,w34],[w496,w373,w5,w385,w0,w3,w19,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 497 [4333346237680589627,11635663691703088956,9496045276809164705,12931031793835833148,14419014690310655523,4284127737764873155,15994318830485748251,17338281472869853098,5597375178380979679,2202169918490533761,1290197584178830839,16087403836421051169,13004223574537868540,1954178172399628977,8684957802094599802,1042731877663666666,9731864864890687098,2008029504857470750,17904976426934459896,2944780022488435677,9502016500697501151,16069391774026669553,10078786164584336557,4642632017433440581,17348901363027664641,10501795183944522461,13735380084338232799,17909456016951344599,68311456105118685,13321076525326347144,11376015546769710559,10222564287525178255,9876179066868855752,12954751649259762360,15994616798691768452,15994707659468962091,4277025318978419466,12747341147439757083,16102471887324936913,18202950973676977293,8407621530169055965,15993616944172430279,13410377700873041843,11381186557088604593,8343547947562007066,3537476102012238430,17357761085262183903,16117219756177591261,15993615700384107453,12591465825598917595,17513617118806916575,15992585818470287837,15993606881983548204,13681701066689346108,16346058874202873334,17451978910935986736,7844692370130947293,10150534906898222635,12804608526096931611,17521176000949181938,8993089822476176301,17995785825751977439,17775108566762383581,3674055482472914141,16083053197386636767,17811136159042894988,16121723334866976221,16103427507283235229,206285]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w496,w373,w5,w0,w3,w388,w34],[w496,w373,w5,w0,w3,w19,w375],[w373,w440,w5,w0,w19,w34,w309],[w496,w373,w362,w0,w19,w34,w309],[w496,w362,w0,w19,w34,w309],[w496,w373,w5,w0,w444,w19,w34,w309],[w496,w373,w5,w385,w0,w19,w34,w309],[w496,w373,w5,w0,w388,w34,w309],[w496,w373,w5,w0,w19,w375,w309],[w496,w5,w0,w19,w375,w309],[w373,w5,w0,w927,w3,w19,w34,w309],[w373,w5,w928,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w685,w34,w309],[w373,w5,w0,w3,w19,w686,w309],[w903,w5,w0,w444,w3,w19,w34,w309],[w903,w5,w385,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 388 [1030158686258847563,10006426294800260575,17068071626825735755,17565689871987891679,18031353301920590125,11375827331728796637,16077474283998949027,16076473586662094797,6763827091614859213,15995222042636941116,9069671662388067437,17895226695989714421,8925535732033433053,15994670200728457502,5220784532710770653,15987596031497729319,1958550522359045982,4117149993723097525,3018267162360032027,12876321428560816926,17932734886630830514,15987552310342839773,17691022166301990393,18065495369120787933,4463832815819767517,13681361150454508383,17140448745321773031,6035647994037919568,8841633396689854379,12081850958690367399,4463546290062532583,4259062860750732159,12955372559299722011,2194860426671349237,8843578485271145276,15992400732617071966,4986101308275510398,17140506679476709813,7301515921634227401,6624196189056143157,9290280945208585695,2008286514048101452,6461503527155600155,3848528954918122163,15993952288748483501,18293493407579061246,13554516240827463856,12303257570583295771,16108121440757431093,15992317181421007357,15993921639492533486,15302667209157840078,21346]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w903,w5,w0,w3,w388,w34,w309],[w903,w5,w0,w3,w19,w375,w309],[w794,w387,w0,w3,w19,w34,w309],[w373,w387,w0,w444,w3,w19,w34,w309],[w387,w0,w444,w3,w19,w34,w309],[w372,w387,w0,w3,w19,w34,w309],[w373,w387,w385,w0,w3,w19,w34,w309],[w387,w385,w0,w3,w19,w34,w309],[w373,w387,w0,w3,w388,w34,w309],[w387,w0,w3,w388,w34,w309],[w373,w387,w0,w3,w19,w375,w309],[w387,w0,w3,w19,w375,w309],[w373,w384,w0,w3,w19,w34,w309],[w362,w5,w0,w444,w3,w19,w34,w309],[w362,w5,w385,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 512 [10051715478757280651,13310599469427453407,13334943591698521589,13093571374024800600,13325552181766386097,1953219851009842673,1221532893087391611,13394934499024583451,6176037849416777201,13113282933009931769,13113633271882702327,13354858430731378165,8888798675245291961,17797627160679144949,16113842053235834845,18293356004841302781,17540215889441316347,12240591982364636772,6844873161267722166,18433153799673815605,17519670778912571357,16082615893227409645,960908639080109070,18157200197471942139,18229539335205926396,13093567427514351445,9290351355296079703,18090642635474144991,3174719984038454237,16571480498337395541,2464978689509464939,16207891901581868979,18203366840593546395,13767186832365937037,14834615133797063513,2444875287624805877,8060869293322215135,6581442537469308405,6147956605902397151,17488988820243344889,69097001595923677,17489481621058883371,13236844301600631552,14370409041651479986,17891358187411937503,17706217355182047725,16081041156621705709,12876556581312053163,17148615425787108855,16103565303337016273,6174486628496440862,2159851140199820075,4296695683447911814,17849265189727982862,4458376697933927149,4275336331698036627,12490651883544235487,13462300725043113275,13093010524272310995,1792388043943165107,8890661239379369464,3377491835348197243,16092401313987122613,12949572393761896700,4265997317926231539,16103565307734253326,4275524833202271790,4276500857882160863,17991903459946657083,15995016362476149733,3737934768063242159,12838934466256760306,8209493874501086719,18229440800066645727,17523189365892853471,1436085057354724077,17634934103641177567,3012309072530612173,17599749807938879199,7089336956724270061,161792056191842]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w362,w5,w0,w3,w388,w34,w309],[w362,w5,w0,w3,w19,w375,w309],[w794,w362,w0,w3,w19,w34,w309],[w373,w362,w0,w444,w3,w19,w34,w309],[w362,w0,w444,w3,w19,w34,w309],[w372,w362,w0,w3,w19,w34,w309],[w373,w362,w385,w0,w3,w19,w34,w309],[w362,w385,w0,w3,w19,w34,w309],[w373,w362,w0,w3,w388,w34,w309],[w362,w0,w3,w388,w34,w309],[w373,w362,w0,w3,w19,w375,w309],[w362,w0,w3,w19,w375,w309],[w373,w0,w442,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 525 [9563546965522321035,9821009982671936475,11004460927118186677,13688000130462562699,12185492515989080411,12949885342254343963,16265061841853982129,10499493514873780146,13524788764928242971,17667583908892244316,16103558135173585837,16094546430664201790,1504084974359631678,6185049434632207870,9506528707459669493,11186624419600088799,18176210969015743794,17756388376150266861,12294257542524409444,6193555588796873595,5511134136215658275,2525135028242800395,5683522792394186546,6119816088255786482,16091922079200173973,17147373444691525004,17146810216412370276,3692381413166503284,2296265942882802517,5683407412409524053,16110391055096278521,5617833492393308587,18252772376678311665,14063643083323076941,16133281383228880820,17145811518721408846,8915612114112951045,13687888346349494139,15995656537770876811,6836242055687954343,17146756214324001108,6146441021776328068,7344796726481313627,6466006891011607435,10055266225339544971,10056859985431096825,10041773282216868654,14600103850276509881,10803563449575989131,17679924795885412187,17696558266871437757,17923938988403183565,6391872170214787931,16129059308676545371,13093524922835517022,17146791398707402069,13068177141950969252,13789704829860703735,17448316673184543153,13093570620589206461,2656872021748161367,1986572438328974227,18309629593502948187,6570043200371415709,13687946865221398239,14840951550507737065,7989134144527080415,9070064785302073779,17147373895479587259,8897799726538108230,18176210994791668565,15343196921210196973,7484412539990096169,16090404300470860108,13371309201135023726,17999704342877057200,13599667155110550717,155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w0,w442,w3,w19,w34,w309],[w373,w689,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w508,w34,w309],[w373,w5,w0,w3,w19,w507,w309],[w794,w5,w0,w444,w3,w19,w34,w309],[w794,w5,w444,w3,w19,w34,w309],[w794,w5,w0,w3,w388,w34,w309],[w794,w5,w0,w3,w19,w375,w309],[w5,w385,w0,w444,w3,w19,w34,w309],[w373,w5,w0,w444,w3,w388,w34,w309],[w5,w0,w444,w3,w388,w34,w309],[w373,w5,w0,w444,w3,w19,w375,w309],[w5,w0,w444,w3,w19,w375,w309],[w373,w0,w444,w647,w3,w19,w34,w309],[w373,w448,w0,w444,w3,w19,w34,w309],[w373,w788,w5,w0,w444,w3,w19,w34],[w1001,w5,w0,w444,w3,w19,w34,w309],[w0,w444,w647,w3,w19,w34,w309],[w448,w5,w0,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 516 [3511083401009639654,17983964803972707523,7989167603687819965,10719577486891343767,10428769791690624187,16082882811296173086,10721862091267454589,16070641406903197195,7989257460148886382,16076532032154941628,17519900510854954350,13308613757106498749,4530503942427088216,387150000908268806,8899374226722119504,17705146015920379244,14690533412168865773,8888798739399904859,4530503946722054373,383789890169337095,5183071104394714960,6612891006668864341,13687887185164027319,13093571383151093196,16098097057211833687,16112685942011199086,426924963662894628,16093752766663356645,6561286636925835962,16111607846152666847,6582958419124051659,10039280098560488827,6609840940215201503,6088549329592524667,16110846873363870661,5887811881090807588,17714607806691913019,6038969620708062530,13047196149276925819,2657007480476103157,17714264480693468664,7922217762776917997,16100331219757954417,13253513294506186814,166062899884490463,10542352313904517621,16107969580975991691,2945166324802649726,643451242157940208,2143138553837752031,16106192840524037343,16085887815133737897,2143138636968620942,4458365001441792504,8713891947534409205,17147734717729992735,9142245524683838883,16111132748115668475,5618120549498573348,17418474815974218674,10229174157524842733,6176044463630704418,2368318363139234783,4358212564801937274,17811100963234102363,16096953562334885794,17145746802652085373,11448142478860804056,18266282644058257808,16080645604897659373,9142218449293122301,16712294257348283897,10709242949292760799,1648099295908388338,2152660071258971991,13572140595934083406,18293443290046502493,18139296132132670972,6729778172799183341,14967651581528517046,2494934402778918399,18131175070774715865,15408621499814234605,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w448,w0,w444,w3,w19,w34,w309],[w5,w0,w444,w3,w19,w34,w309,w616],[w788,w5,w0,w444,w3,w19,w34,w309],[w373,w618,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w413,w34,w309],[w373,w5,w0,w3,w19,w370,w309],[w372,w5,w385,w0,w3,w19,w34,w309],[w372,w5,w385,w3,w19,w34,w309],[w372,w5,w0,w3,w388,w34,w309],[w372,w5,w0,w3,w19,w375,w309],[w373,w5,w385,w0,w3,w388,w34,w309],[w5,w385,w0,w3,w388,w34,w309],[w373,w5,w385,w0,w3,w19,w375,w309],[w5,w385,w0,w3,w19,w375,w309],[w373,w385,w0,w933,w3,w19,w34,w309],[w373,w690,w385,w0,w3,w19,w34,w309],[w373,w690,w0,w3,w19,w34,w309],[w373,w411,w5,w385,w0,w3,w19,w34],[w373,w5,w0,w3,w388,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 529 [15942425763542638303,17345859375993370069,16139192400774918797,13687194490785099950,3649005435402116984,17559217236782898252,12600844990676683501,10010929877159177717,17387393069063467458,10924852296925794957,10229194499669778771,17921314085307020618,13045604637251185389,3678045731735399921,1953211296394239801,17966372863671110539,16901440579799704813,10229322844323372885,13066850962199238000,6894693662927285749,17358383409247084437,17946378003067248093,16092897408917532909,17347548375046552488,16103558903219166189,6581232323720991422,9461492536387007932,6580565955629734879,9142196115472743259,11434849319095299574,15843480097736933087,17692371300873342551,12746835035940055245,17779894196612361717,13081645980577004989,17702222937780322546,4543559960022086913,1097846056335815996,6164792347266618713,13050120783185305055,13572634175270533843,8886660468744769013,17705076149251387103,15843596753775701773,8888798709603569241,6125449985841491445,17147890910369865484,12388825025096785819,13600553922949853199,17633103497215487474,4385903347999708301,16090021077719039711,8025342928352152539,931667646784703984,6039009534414016223,8132926161051966431,18018584749378162399,17149001354266322157,17856455445335433083,13463738544188773794,3311195548725079537,14587802268395347786,11940220998508853171,6615470618529553375,13237145691325591919,5827091514162263479,14766725856694361589,16126257463792881375,11034922502507776702,17145388422028124059,16977706313746145131,5617836868144840178,12100592095562429185,11235905764185128671,13025756718028480395,12806775948015627760,16131258292276080817,10055160396670318093,16091486185592905627,4131185954883948478,6191879207277951317,15993825913636122101,6580057553105706871,17131112736186784015,6320157442652893413]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w5,w0,w3,w388,w375,w309],[w373,w5,w486,w0,w3,w388,w34,w309],[w373,w487,w5,w0,w3,w388,w34,w309],[w931,w373,w5,w0,w3,w388,w34],[w904,w5,w0,w3,w388,w34,w309],[w5,w486,w0,w3,w388,w34,w309],[w487,w5,w0,w3,w388,w34,w309],[w373,w5,w0,w3,w19,w375,w446,w309],[w527,w373,w5,w0,w3,w19,w375,w309],[w373,w5,w0,w3,w19,w375,w309,w530],[w373,w5,w0,w3,w375,w394,w309],[w905,w5,w0,w3,w19,w375,w309],[w906,w5,w0,w3,w19,w375,w309],[w5,w796,w0,w3,w19,w375,w309],[w5,w0,w3,w19,w375,w446,w309],[w527,w5,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 509 [16090849051932597423,10990436309140476484,10762419578454375355,14546403105727504217,17849945443830902260,2156644636601089261,1106879314176898395,17500670784228014001,18338058963640474512,1115585748735572957,6159652523332276473,6367772672284515163,868330509776684509,5615418354782097119,17147771001562289629,18311386418180448149,5827479615989349613,12818571507758093494,5828983209683028823,13669484543612598588,5443492436795443389,9839024380708641579,11438565470307399621,17860958550316932027,3142929768121338624,17932167702596006623,13685863900621286893,4385923282455444699,6836147084707433973,16122303860092952287,15995356370088882414,12876557363257007024,7281744379806334392,5687469969384595275,10028941911093800671,16073025728919717087,15995637846676207342,10299166882348915648,17397087889132494811,13591562344237889501,13757927025470731311,16079801156882094639,13744122804875161741,12334776600471925685,18137602888513222567,13001575170049794797,17707255293627919861,10445454684949809117,18137602887203650395,16063765642223768909,13237686476736499291,16076706000545101237,17848242211122806766,12804031966418243565,1953378183631303091,13687000977815313243,6578663096353250303,14631661973621463884,13958820984388242203,13220349653303931315,13093056742269312849,12685759716064539068,13027986566112457148,13462864236848919756,6115830274596926897,17146812654501541309,4376555137775099743,17565645723488189275,6176612627701783312,16072884862582324959,18333938776094913292,12804773586537525229,11524147164494532083,4669653258162069339,18048946126596677087,4561827561971118061,16069122730305252860,16087693170442486031,18298611782786993406,17416281635425172256,12056415454187176189,12379549710480538428,6273478521825660895,18398575895997059039,16074910524061458413,13335123105810857929,7052062027172347381,18090923826714021343,49405]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w528,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w19,w375,w309,w530],[w5,w0,w3,w375,w394,w309],[w901,w5,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 3474) (nx := stop_x_6) (decHints stop_P 181 [18300302710328212251,16212386593381178320,8598978835603282779,16072885047674141877,13118105697171912975,17707959320373689845,12782587088413065725,2706086920317940659,9155782720330943199,2296685254141222367,16082914997576613490,12068159859443020831,16094789727574532327,13323019592831727330,6614586480388496891,6610082880758184891,17355148128876398303,12753631189917226157,7061072159176646491,6583109052596477787,17706200186091675615,8213993663874785168,13681681534610693979,13092211572840783349,13237686486156677365,12114647408355026359,8591922277337604063,13221008757413230938,2154650669462964]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20))))) ++ ((((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25))) ++ ((stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28)) ++ (stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31)))) ++ (((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36))) ++ ((stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)) ++ (stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42)))))) ++ (((((stop_d_7_43 ++ stop_d_7_44) ++ (stop_d_7_45 ++ (stop_d_7_46 ++ stop_d_7_47))) ++ ((stop_d_7_48 ++ stop_d_7_49) ++ (stop_d_7_50 ++ (stop_d_7_51 ++ stop_d_7_52)))) ++ (((stop_d_7_53 ++ stop_d_7_54) ++ (stop_d_7_55 ++ (stop_d_7_56 ++ stop_d_7_57))) ++ ((stop_d_7_58 ++ (stop_d_7_59 ++ stop_d_7_60)) ++ (stop_d_7_61 ++ (stop_d_7_62 ++ stop_d_7_63))))) ++ ((((stop_d_7_64 ++ stop_d_7_65) ++ (stop_d_7_66 ++ (stop_d_7_67 ++ stop_d_7_68))) ++ ((stop_d_7_69 ++ (stop_d_7_70 ++ stop_d_7_71)) ++ (stop_d_7_72 ++ (stop_d_7_73 ++ stop_d_7_74)))) ++ (((stop_d_7_75 ++ stop_d_7_76) ++ (stop_d_7_77 ++ (stop_d_7_78 ++ stop_d_7_79))) ++ ((stop_d_7_80 ++ (stop_d_7_81 ++ stop_d_7_82)) ++ (stop_d_7_83 ++ (stop_d_7_84 ++ stop_d_7_85)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25))) (LevelN_append (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36))) (LevelN_append (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)) (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_43 stop_l_7_44) (LevelN_append stop_l_7_45 (LevelN_append stop_l_7_46 stop_l_7_47))) (LevelN_append (LevelN_append stop_l_7_48 stop_l_7_49) (LevelN_append stop_l_7_50 (LevelN_append stop_l_7_51 stop_l_7_52)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_53 stop_l_7_54) (LevelN_append stop_l_7_55 (LevelN_append stop_l_7_56 stop_l_7_57))) (LevelN_append (LevelN_append stop_l_7_58 (LevelN_append stop_l_7_59 stop_l_7_60)) (LevelN_append stop_l_7_61 (LevelN_append stop_l_7_62 stop_l_7_63))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_64 stop_l_7_65) (LevelN_append stop_l_7_66 (LevelN_append stop_l_7_67 stop_l_7_68))) (LevelN_append (LevelN_append stop_l_7_69 (LevelN_append stop_l_7_70 stop_l_7_71)) (LevelN_append stop_l_7_72 (LevelN_append stop_l_7_73 stop_l_7_74)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_75 stop_l_7_76) (LevelN_append stop_l_7_77 (LevelN_append stop_l_7_78 stop_l_7_79))) (LevelN_append (LevelN_append stop_l_7_80 (LevelN_append stop_l_7_81 stop_l_7_82)) (LevelN_append stop_l_7_83 (LevelN_append stop_l_7_84 stop_l_7_85)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1551 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w5,w0,w3,w108,w19,w34,w309],[w58,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w19,w32,w309],[w5,w0,w3,w19,w34,w309,w393],[w754,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 314 [16603380285599812710,7712629226251235337,2157257255379578899,13025312550389608584,15797980345600455648,16369509371103374412,10037465887137809216,7739067512075815756,1037711246919905638,12880495873818826433,7182975409977475808,5404603093767579350,9358203700396471472,12961555308538961437,8714468570548974052,135306727209693232,814087981672367535,5484833799838298910,2164932957474009311,482138507481866854,4630228972926601583,2200887231376550702,1217120377720020491,5099344594895336948,16191220079884790798,7401220953284326080,13922509576432937734,7803633316668186097,12880495890660711291,22489536435241696,16191778194868113887,814087981697605633,11033244216722400030,17488238275025714699,1040954381]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w12,w5,w0,w3,w27,w19,w34,w309],[w12,w5,w0,w3,w19,w34,w309,w342],[w313,w12,w5,w0,w3,w19,w34,w309],[w12,w5,w0,w3,w19,w34,w309,w403],[w373,w12,w5,w0,w3,w19,w34,w309],[w30,w0,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 452 [15676749940565172016,34042735500495622,250264173457457658,3472522064591978636,12905909685172943024,17343839012669405375,7417993399015252567,193737180913201376,2612218627284512776,4281628802850888992,17448045696188948960,18099881905724586269,144180107055182379,17339385438249118562,1004513504332329831,5736475421632946067,12742968064034742281,8071435226748815367,8858582460527807263,16107952694778266112,1007223980031867184,11467170764440002470,1961180385617580591,16078710771935295151,16078805476416055441,2789535083058570145,3653723176887755231,3108242071721489179,2457570256726504187,3848921762567681635,7363639072203879039,8069080568668233200,18157259754376657082,1953359501166980875,1382924098356841227,14353895540783593656,2995420775970718523,2532020241485996941,16069954941615807259,9286142034812341409,3113540741274356,1004498296107335903,16077304907666940021,16189015706225209521,16170189798869831155,283796711543126773,12699899758089189555,4583261382358533113,3581236059034040752,16091908713986961887,16107998488506709632,9286170952947250304,1745744310]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w2,w3,w27,w19,w34,w309],[w28,w0,w2,w3,w19,w34,w309],[w18,w0,w2,w3,w19,w34,w309],[w538,w0,w2,w3,w19,w34,w309],[w538,w2,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 444 [12610266904553283468,17577790099426368252,3401045599368187711,12649236895884324611,7741279544786530062,4543582168457725580,2160797493610344943,13781009491022700507,3670630714965947391,13970034037241088814,3438204479053283106,3315180592243667939,1004578731903270909,796556639413002490,13969899971114217696,1004308554805399559,2158877934477304058,908599015530954140,18301955975576092059,11591997829989268971,17343608365631802879,9204264700432026381,867802699652643065,935075200544776415,16135002244721385695,13174780215987728560,10086709530893052726,4591614025089982687,13803778321997044491,17452288711570960561,18207771879447584712,1004479596630835418,17946264570101100554,16069335574373175519,16090549961319379665,13174956023740184017,10030051633438052792,10439132352719042739,1004781825833251263,2015657670242000889,1948385150557544331,15195418981033808095,2157471512588733436,15122887497456005293,15559937472706846219,527166395244138975,626527074618704336,12745392614309748494,17438002688720571906,15915388891329256733,17560145325099699500,13527453383057978071,10532015002439596843,4272242532726848299,2159822514508472875,2170154538884976125,2158527001829178288,333511749444431934,423865958568943563,2156412755487473023,2500108214827404749,12876603655694679867,10645805659656993723,11592032172515703074,266314578368050100]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w2,w3,w19,w34,w309,w342],[w539,w0,w2,w3,w19,w34,w309],[w313,w0,w2,w3,w19,w34,w309],[w313,w2,w3,w19,w34,w309],[w0,w2,w477,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 430 [275246306405017330,12698808457075108651,1017828710828475315,12853953968541389341,16275778301429146294,13322174562069241638,12838405881526989490,12842909488943664687,11592052151467839008,16275743013947252740,193930812429635082,49786139920366350,266521804296814624,2441991010142642798,11016383217340721950,16081220799934130982,18262016198300269793,10489129530611727901,18208250929377022175,17424673297146378660,13483213989637791124,6709788202088799728,12694288057029604016,266761651583165683,2097868195172048784,2106315399348998610,3107996260563538866,4297835162620378043,3107235223745716009,17450106760810090427,17454572328501516557,10509469042580107940,18136756500793848287,14644345999933905165,18361702981345188431,3107995918224149005,15141616184144372402,4263707884793221665,13487034214883064399,1004913202027477583,11885627345378390553,17650133613848884146,17522365986368347933,3107126587272710941,10532109396749639451,3941253277565472569,3108242564592902735,16295417297782043058,15050804352380566325,3517556616222192306,15560464000091214047,16078329074085497656,13487013275800316145,3106090721559498975,253975276322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w2,w3,w19,w34,w309,w403],[w496,w0,w2,w3,w19,w34,w309],[w373,w0,w2,w3,w19,w34,w309],[w5,w0,w3,w1,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 348 [18280637876191558130,2586108397465091101,11465586317311729470,16338810900153762018,4268897235592720479,3109968512716501566,18096222936698141483,1018010200242630882,14924350959934222859,16352321689141244383,18383114109247207089,16080985356439183138,12835455733325504514,8434662323927395827,12941092094179684834,647992444300932066,3724955364801819315,12876389666326190907,206894407765636018,361096897101835763,16111260891400186073,12876040306087745026,3313401240463735743,13515547860620147088,16113930030051213247,4307989884610411664,2159886199034777823,9191041966095261567,13486939460729511415,10642547501417835294,15645256586444791593,12838393313024092376,13525069317048838355,13587606130392281787,2450766399135670163,13334580963412261675,1005062174729710395,4028185532250078137,7545327537160106726,13847991884731255598,10037515524322300387,13619694080438783115,13025312550397423097,15797980345600455136,16369509371103374412,10037465888547095360,504073036]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w5,w0,w21,w3,w19,w34,w309],[w5,w0,w3,w19,w34,w309,w341],[w5,w0,w774,w3,w19,w34,w309],[w8,w5,w0,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 339 [7723217524222869350,1013562820943810790,16213290647001563499,11208326640015893680,16274626696859226847,1359817778835535552,1014451289804890291,12817559047571247839,16584050295523554272,16593484287767504421,13047736486673147570,1359856472966686777,801225878023127110,3311290197779690526,1028725631354801009,13898305008719213676,13035332452868993202,15845578178718231766,3941285651701636716,5511134136334029535,3311598262030769675,4017029529248469921,7803853449886876865,13552139467519372299,14090439483828912608,14114480459122598068,13173274286486511396,13847991823365047264,13314529553992773939,12937517279841313638,3311079408850377636,7161254486878204033,3943119959662234731,14090691979461047179,17415904337399579400,18100441951871422765,16071969498180848523,29805595733778]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w28,w8,w5,w0,w3,w19,w34,w309],[w8,w5,w538,w0,w3,w19,w34,w309],[w8,w5,w0,w3,w19,w34,w309,w342],[w539,w8,w5,w0,w3,w19,w34,w309],[w8,w313,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 448 [7712052280660344624,18088918679088947307,81872942940560139,13020255128912998448,699073041417259832,3733733943078354179,4157696781272692915,16068873754325868699,13979771515150905890,11202839843606219197,7399532249529735132,15852896096929999712,16937154857123175579,16184772247870495899,3311765286078787056,13622808382128455746,16112754325692162783,1007628597845822738,17423585690639270077,2482525420364413067,7737862639549792484,135678302150223540,12842896911000257052,13125295978026774051,2493903616461204262,12949857595274175199,809278764780038946,459592682369691826,17356985142906743659,12736091974171394605,2061272049369746179,4788368429578107035,3107978643379331108,16157558818970739378,7738700058750803745,16285134066582711069,9372799639380425152,17625777897601530747,7622926069769986349,7621980294298907094,14966490679451005478,1009013904124130757,13968408860241809874,14756550820968907225,2512974704543384025,3312889635464675842,14757197504765021378]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w8,w5,w0,w3,w19,w34,w309,w403],[w373,w8,w5,w0,w3,w19,w34,w309],[w8,w0,w3,w1,w19,w34,w309],[w8,w0,w21,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w341]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 417 [1979387802406686243,3910888257057210995,3612383047784214002,7737855833420214834,702322614640731826,16299401381136228098,13813379169782968880,3311943574111330482,7365565949995250674,3942541756137526883,18096037793626976358,10055186865573737183,3310625331677494267,1306575003484625747,4915452182553919795,4085578007393653301,16108593921519629195,1953193499883861538,7162469324566203275,7146638552085719222,246343510955056947,12817443313681745587,1038417125053771257,13024941315510252364,16383545668363586367,843068067882937840,7358331534082526270,3313213573579563071,3941497857784211139,14463508943849336307,16112721878450299060,14067191327985921842,12700959138295889844,16072838283411731424,2175767161970410050,2164977206752460299,1006110532512408166,7152524823379502685,14094934422930599414,11177383748832136692,4818680274811629042,13026303138430323127,3311027753990179896,4818625802741625732,1004949496224034297,17508671938882613853,818826043500682509,59070]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w8,w0,w774,w3,w19,w34,w309],[w8,w30,w0,w3,w19,w34,w309],[w8,w0,w3,w27,w19,w34,w309],[w28,w8,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 329 [17754107683294530918,12746933167423120173,16084247285242469385,14535034504859990850,2072832244991516852,16076781824922960607,18107905046413426498,5507073285509144348,12705462737573907451,16191781563347657696,4470690342193185585,7858206059576368204,125822629779525855,70653715258794755,5827652549147287435,2162663364252142338,5971567694550403851,32983108250705413,12819694121377848835,3707357440776913377,3311894743205360351,1959544723415985029,216370891561643507,13308274397840158256,17301481699287457544,18109782287043237165,1961515048121713965,4418839588959630175,2196927585193972447,12804265212938812299,1598197750241242608,17609882916764148447,6860655373013964333,13245332292646598835,3887085174461894136,17501210382015061760,18090403216567021621,16144012711944978608,15030251318977900016,10031965205135872783,3738158362837856691,16203670582075220703,4085762374133308934,7124479530872451867,1006755593652924861,1006754494145043294,7930260286628371294]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w8,w18,w0,w3,w19,w34,w309],[w8,w538,w0,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w342],[w539,w8,w0,w3,w19,w34,w309],[w8,w313,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 443 [16387811154635174755,4085885474293805103,3508553815642340110,1108693710555766542,12721272992205636400,16068969772589521672,12961840090056634738,16069532722546192872,11230932994490173921,11235087837039467484,17573217117809732572,1004319966312281901,5827652549182939086,6281953929764801282,16069007228982571488,873142468205218130,16135004169122406623,17830560078295333840,16980591469421102893,13533562126052750623,13610123320003260622,1021139400680869374,3162421879813365532,12811267262263382239,4818601072671007171,16070727784929059276,923483116631165522,267523301304627243,3313368252971167216,13579161657442230215,17560305502364962290,3310945268433055590,2528821702262780647,9430300322554864351,4280375361229222579,14775732802230809131,17491896071502363435,7418469166429752589,7418467291487144763,16086300138610225888,17153631516602795394,16212411033209254112,14533608717899792560,14534156899117611441,16203808530319393713,17153633421417737743,16140353454869504223,9430294044299476960,1005076639397311160,4261033253888801774,12814601775657907868,16112915392497836502,14539923744446074674,4818680274936973772,3314159904896186823,4216177834587250615,18267409089426064095,18426529820916540973,10732285512358239768,16119840958111796254,17300347051285875794,17297412014746038296,7506920090154022701,5750114798244788271,10583206218389296377,5273138550855511537,17406275106906918860,10735668432087822104,10237406660943]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w8,w0,w477,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309,w403],[w496,w8,w0,w3,w19,w34,w309],[w373,w8,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 366 [18317844160286089011,10033510026483544067,15505321164848110366,10033934086474007263,796628829148786915,2177088958472798003,3522410960382541339,2463947400544488238,16076833222795879196,12954091944218146706,17416179387881885170,3310857307469881337,9884822370258645735,16111959651286966048,16203725925706840722,3584758924011319986,14496513595584097779,18010665198802957903,1004913066014588831,17508635453135434286,1958518224202116621,12732513914493549346,10583193275025521139,16802353172917052205,3504608654952207071,3610248597473309198,1959922504849947406,18010775278038756543,10028177380590104802,17449604533832067979,3328638289966213421,12804211700192448050,12835736891138617778,3311732180906800689,3665800551735680874,17341723851501002555,16130255578468432429,10583288635227764322,18027331240051079676,10026123548041278015,6848597504309572159,6857625368012729840,1022511386969441776,3581359204325330573,17515956849645318939,17455823776479438125,16076449824775047971,16107174578784828018,12937496697229931410,3731564302167120689,17919927525290779359,4578792969507380003,1673114695705586]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w5,w0,w22,w3,w19,w34,w309],[w11,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w65,w34,w309],[w5,w0,w3,w19,w34,w309,w805]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 281 [16603518844004778214,1433988212074112689,3311468299221709535,13020441919917592923,3312312723599913952,12889208872508776331,12889175193283169307,16099325691150675444,7803572049372100336,18208861624256375819,5742898003952261933,5410143786966762207,4336387188279295499,1005629762465119755,13144717589015825263,482167236513058406,805030992112627820,5489307679591509038,76562362700005606,3315740800962203120,1288228166989890271,12961561775166636767,16193238777024417268,13766926708803237473,14041960746398382822,13023774281196908024,3313456216783319520,1079697655648673740,2288637766133685771,5417279621725999839,13023764368432750347,7399537222046834877,1500507079724591886,5031329123492999656,16192718946516807232,5093927880221606163,1028725631354801084,13898305008719213676,241217714]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w962,w5,w0,w3,w19,w34,w309],[w9,w5,w30,w0,w19,w34,w309],[w9,w5,w0,w3,w27,w19,w34,w309],[w28,w9,w5,w0,w3,w19,w34,w309],[w28,w9,w5,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 421 [13858110877355004134,1160833787672473073,13165906006310658667,823116237444200132,16192924315616545580,7553353019096744641,12478909139594415550,17460984297073128625,12775336459981995309,16191884397028434100,2157985878157239475,7716549706997697424,18308173581275017441,16358185687777897218,1022386604202910896,11592823091347143953,16279718746730123999,13822356063680324785,2207296753765330425,15123895750156140849,3407836836800016671,14825590294734051867,7162615420976763704,11592597690681363563,16347808137018748410,18092616525877547986,16347797997351553867,1793241525001253414,16073740905277806220,12253163512007430882,17379863949359341323,11253920088690084653,15194892367149615889,4400882425846226708,11592597690678067153,12775336528708513274,16347818032621034004,15687036950382107310,12745535725688501951,18085131858015551412,3312884205749936033,4412738129088852495,5411554139021636561,15077235826810466621,4086094943938779955,12957979396013144651,11671724513663251641,3399647873711323679,17500793735866479327,17634585363389299877,12258693808858534173,2591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w9,w5,w538,w0,w3,w19,w34,w309],[w9,w5,w0,w3,w19,w34,w309,w342],[w539,w9,w5,w0,w3,w19,w34,w309],[w313,w9,w5,w0,w3,w19,w34,w309],[w9,w5,w0,w3,w19,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 467 [16100137760845123036,16130783417667971058,2450201036807075506,17932343795718274504,7738666678861494053,14761905037458697165,17375693086143599149,6894780106072362797,17708892585457561086,13816964568697331501,1152690585957510640,13384702349043020027,3313491400871259641,3098544653776183087,12752803411502239531,14421090918299795996,13224867772614177457,15194900780116243379,4463661398181962347,2789432557356302880,17500985050839524971,3008653110470226867,3476200441358527275,5782043854344626465,12838631345029786427,2028418780359237811,16623364989759390687,2811335857268745760,12842871935624786190,2313894930166170144,9417797315938950274,2457877172748761976,17447986991629132316,12948451133347770937,11546659661396534866,12812994498031122885,18087545797496914150,16104359882238443581,13889019637031575043,11285120167206501580,14540912495615146432,16103636975386550025,11298541146709933506,16094110647867186263,11249185498140060882,17645911541984903634,16095634157406736173,14757217543267491843,1431898476247974879,14700276674943831233,14041962791339957452,1765726351224675862,2387797110148044570,7090550837619006482,17446349980488823147,3548258309614071869,2387718836771820721,814020461427641258,1155258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w9,w5,w0,w19,w34,w309,w403],[w496,w9,w5,w0,w19,w34,w309],[w373,w9,w5,w0,w3,w19,w34,w309],[w5,w0,w93,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 324 [12809557974263603650,13407977720218660338,16292913087388465939,16330661700985102786,5416470579762833077,17438287345549030330,3119652225469792573,18107619179905098938,12961706254704747170,16243101438583707318,16283633152294993398,16244833475090169778,1212276764241432867,11665644866414451262,11664919665518567966,13318869377540311870,16105221905185124582,5332176276645869538,13816960870121725771,840714344588197360,3310493369111732491,15569257470012547452,1013935353928030749,16082422434277299085,5452189132758126867,7740961387715814987,16604040020300837350,1431916972762620082,1314470703133703678,2158564741972370399,17592150027009793777,16100999745176031805,15123437140026718243,14177673260318512822,14825588151492353526,4463844451005019844,4464406702093229986,13028671691486524626,17510907891073895480,14920952559006585661,129049370100]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w5,w561,w0,w3,w19,w34,w309],[w5,w0,w3,w19,w34,w309,w562],[w5,w0,w3,w565,w19,w34,w309],[w4,w5,w30,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 329 [1037713466863300838,1183046680367726176,12880495873802045120,3737710631202243296,2458388016360452098,14137889043972665568,5998217589091481780,2440753352420834803,7090387696507286722,7241331572346348126,8304060772882213678,16087386398653952991,9958548590784563507,1491604015010417438,9431731738385663668,14186547408821700292,5705604089954492594,17563588506757594722,16076730530227274557,8884742512812609075,2518424739610578043,7718161629733471199,16191781563353735698,4890716652280082993,7803853449886876866,16190693737822366731,2440716957245187267,16230395689120817332,2178110152261284067,4554101378467982129,12944668285077229104,12771420210345517873,17416442284264731839,4890666414684320829,1991920038649737748,4890798506466982427,13309467425173609382,7417342132]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w4,w5,w0,w3,w27,w19,w34,w309],[w4,w28,w5,w0,w3,w19,w34,w309],[w4,w28,w5,w0,w19,w34,w309],[w4,w5,w538,w0,w3,w19,w34,w309],[w4,w5,w0,w3,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 497 [3675568411647094801,13314529486112505328,12937517279841313638,4464038365572045732,13144709206530821315,1408556975468755142,17889387452356763327,3582810582106215485,863437186903196639,4463677751182433051,7403872389695216580,1314473852263230307,4086087780725367775,16084663103000787531,17372181526220729651,12803944540708778987,16015890040542326961,3682599454025519935,17415898132162745341,4085762326637048893,6043603461251117851,15234548801540829618,17569618831275899315,12937491364669760061,11183514559471360824,10020003204082396157,17419844991540387835,16112502474341490593,15686958059427144531,10033245744810114367,4157898994938270131,13310875927829020059,11176704994191581681,6043720084087985119,10061598054035045879,16108164334016903711,15981620431219178273,11906947128470823020,4773250184930684358,8899711057296434143,16090734187733022843,15471821017321326899,15910598624730179260,14829471544972029378,14212792336694521053,2185336346870895583,13863169668320985011,7196483906439421429,13479186764847362289,4890798815574880432,4464566826948229560,12750449978583753286,17303334511587765007,8659062546434384445,7224444926445435707,2432438949419031652,13144708111056120606,4279895144500521766,12876525869159669563,3609181961318544306,12950210538593574674,809278764780038946,35893426]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w539,w4,w5,w0,w3,w19,w34,w309],[w4,w313,w5,w0,w3,w19,w34,w309],[w4,w5,w0,w3,w19,w34,w309,w403],[w4,w5,w0,w19,w34,w309,w403],[w496,w4,w5,w0,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 448 [7080302257473594980,2390516838307377678,18096237019895849951,4463104348380085003,4285222511309757554,305666552043284283,12836299261194912194,12877548294702873017,7305599123232895666,7622014981086896028,17996556308865480092,16071598610975785533,11298538036914168883,13164539264727598167,18402798682340663910,3537364186002556733,850278781500022011,14023115350868190175,15693299543461450281,8448182545922932209,2550127577384637407,16126488851486827487,14155903397116453491,14755236997188418764,2680731601337266460,1027426759479602050,7400658157959372579,1306537723631397732,12856482493769069106,16078718450578743094,3923725038955393651,16290102263105631019,13813379169782968880,14060732890351345842,12910460253534100529,2171231871256179633,16297223196865405547,16335236594002699186,8349442956451885489,4263548880747224867,9092682090618687019,7716555887723340347,16106910702459822370,13813185549054974323,16330644283765500447,5418722281979579921,3522460863803104058,12877115020538686027,12878639250611610802,3038281246806553777]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w4,w373,w5,w0,w3,w19,w34,w309],[w5,w0,w966,w3,w19,w34,w309],[w1002,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w1003,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 298 [12856479953609733686,2752789199670161686,16087762980569320322,7749958577423600435,18119071828507255566,16139509273697698877,18125734950576110963,593896530467818491,2455461326186289947,2683568740756043953,3581121772276573151,2370735683428622625,2767094624264041958,4463493700372540134,2585264930935849768,7791547879617601870,16191215501536079282,13026294969867641538,2585261770835446834,13144717589015825182,1216051330247839334,12880495873802045120,7399484833187152608,1009567041188683790,13025302153288236555,16190970891476017632,16603380285599786593,3119923621234089529,5480425420351032363,7804214652291986099,16191215501536079282,16192325301750670018,504045091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w1004,w5,w0,w3,w19,w34,w309],[w5,w0,w3,w827,w34,w309],[w828,w5,w0,w3,w27,w19,w34,w309],[w28,w828,w5,w0,w3,w19,w34,w309],[w828,w5,w538,w0,w3,w19,w34,w309],[w313,w828,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 439 [17357187865358569702,12784612022241286205,17343655923778588189,1635136707706447933,13718314532293250580,2441146593829785186,3320244400600846622,2765738700833022130,9502367503895372518,16191245344590806519,2171263554166664737,12829515355293625867,9502317251533979581,12123112280597663793,10030838774443959138,3583373217575175135,7749687122676452410,14428954740777203254,9502551499334594787,10055406784069492542,1969274851069463547,3467810162662072347,16083311054485967078,1948927840535395459,2899737838344276763,9817276211679932675,15687061266243734323,9502329406064766527,10655245405034492732,7400095199466205617,5765259404692712293,4262419701791097426,16315245566834205223,16083553029839793600,12939931531747742355,10655300461382316722,15581876714147656628,7373153131072361439,12830298402900588210,3844171871971332326,809305480687725563,2676580897064502309,16317582079773314600,16734798164950919618,3115173882438456287,3875506]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w373,w828,w5,w0,w3,w19,w34,w309],[w5,w0,w829,w3,w19,w34,w309],[w5,w829,w3,w19,w34,w309],[w5,w976,w0,w3,w19,w34,w309],[w5,w976,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 345 [16579639955633677923,6238575470960339744,10655282933428360159,16076532079314252472,3765625773888747923,3522520873198293554,4909806562458104450,12838393309376558370,12814630889176505953,7049929825131896422,16083214507633412910,4466607519539526291,6776659729885705177,18344251522039276697,13361196240409196861,3317793978065992637,13308692612999547180,9502798916297472056,2116236448303724612,10600732867311312230,10511604646134522847,10683415775853381956,12746908830131568139,7840800377688976134,1216018344898987774,12880495873802045120,2235672637764453088,1009666150258118155,136234292647878843,834365627291634569,16631061278177380414,9276011175963721759,16192754825622986251,16192767793412260913,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w5,w0,w3,w1005,w19,w34,w309],[w5,w0,w1006,w3,w19,w34,w309],[w832,w5,w0,w3,w27,w19,w34,w309],[w832,w28,w5,w0,w3,w19,w34,w309],[w832,w5,w538,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 388 [1037713466005556582,15413019068675285867,9453124422676262456,1038436582416747403,7819126651661026104,16191215501636746675,845610978560258754,7083993018105350206,16213238375541795646,5425575178511465968,1639607584624337080,14042420178910765531,12817732820125027858,4937036666826199520,16116480855461978296,7003963440033381267,7164826644962472803,4086093775900392947,6981578381254048331,1961518542443932515,12746200961252901347,16085630675113079217,863437186902636963,439975712293329691,3906549686556942134,15653945591844582144,11867982597612175411,7137761195573093147,13310599476801303350,4600783882582864063,18239070188101385486,11808186551632543219,2131368222505188862,9548920473312860484,13156821175420351604,4933561646931775014,9942603322797264450,17838968954169701343,11808237059774556989,149056385596922]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w832,w313,w5,w0,w3,w19,w34,w309],[w832,w373,w5,w0,w3,w19,w34,w309],[w30,w0,w96,w3,w19,w34,w309],[w116,w30,w0,w3,w19,w34,w309],[w116,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 316 [10705131739323616660,13142986354512397460,10643095760019352358,2634807476892503987,4775072931619445774,8731998066648523743,11043991927438919752,8391477708507420996,12961243604783408708,4465494627150192532,12961211344974743659,8683559262052464503,5208537094569600071,12763115450579091735,2170664316129983988,1743420417136868858,13492206010214773278,11385910203398271967,1288907599033479649,12768020099247631006,2207296742085443078,15798052125591802339,11605971485154652641,17429224175278404575,14114032814556969789,16257434870264643057,7401210695788478121,16069129085231490667,5493811132291025201,2164906598128696816,4470803660580601329,834043292909952843,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w28,w5,w30,w3,w19,w34,w309],[w18,w5,w30,w0,w19,w34,w309],[w5,w30,w0,w3,w29,w34,w309],[w5,w0,w3,w29,w34,w309],[w5,w30,w0,w3,w19,w404,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 258 [16257432809399915488,11390134653301338423,12964348306542005786,1351327496852644324,16870003983837552897,11258429994119011889,2207296753774757857,4463403179810304225,2182859464294535643,7803381425891062250,2160072071581770209,2072746253106667939,16213499884505128734,16870003986686647810,2679065200224689921,1991925557682582288,17390665299896693667,2157306743671028797,2107104140343681187,3260027381784190385,5450232949636939249,12516837848344310239,1373063737902772703,80699614018778079,16365696099508412734,12817697804321358097,9803761008687988212,4464426085866719761,1716961543241982301,16479773426238631440,7841]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w5,w0,w3,w19,w404,w309],[w5,w1007,w0,w3,w19,w34,w309],[w5,w30,w0,w3,w19,w34,w309,w578],[w5,w30,w0,w3,w19,w34,w578],[w5,w0,w3,w19,w34,w309,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 344 [17366815706830582768,10037137376753737005,12966905611124712627,4463359511294197233,9286146112904622236,2005191496707279367,2077249156347638091,17635766146578633695,16090103687233046541,1217062270587086976,16171043171129715478,1233478229546442259,1289120050341223952,16420019868342709278,6049811017430212114,2182907343746761697,142775919328760298,14114082349693461264,8148370583253975323,17387903329033473559,16239418272800259645,17375698108975200933,16145699599279041341,2175777510826122771,2169824484294266897,1572846581255970296,17646193029144246046,4515388170185015635,4984905216054402635,16439298014382776848,4463466655278982178,16430380969048936542,9345517762911288818,4464212114679099777,16751292488224084350,5098325931901995072,3174548198851376347,57716]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w5,w0,w3,w19,w34,w578],[w1008,w5,w0,w3,w19,w34,w309],[w411,w5,w30,w0,w3,w19,w34,w309],[w411,w5,w30,w0,w3,w19,w34],[w411,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 391 [17367378656822943520,9450826099777006893,1192959057204507431,8071609350947544560,1880275596718502976,4746579086613091351,8378811078652583808,1612595092842549601,16130505646416113409,8147787347281189347,17586886587853759455,8207830241274557213,16221479736714585118,4463598699656280201,16870003846697468222,4463414349428624913,10105497102798815516,16089973731341152737,4584970994885661249,16234981824426614293,16481663774558839040,16074723517209452193,2207296745025441585,4463403454688211169,2182859464294535468,17023031224236577258,16114408486945993185,207448518025942995,7734573245959364958,50090777172181091,14173140036524171025,12883228757105424310,10380254851336852469,1382893513581048287,17956875478378974027,16131399023972398025,5406483498093448931,4466414002395698160,5410143731400900862,2251233444385366433,4560831354180859153,13020541900783569829,12273423591449681748,21493]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w411,w5,w0,w3,w19,w34],[w5,w30,w0,w3,w27,w19,w34,w309],[w5,w30,w0,w27,w19,w34,w309],[w5,w30,w3,w27,w19,w34,w309],[w5,w30,w0,w3,w19,w34,w309,w342],[w313,w5,w30,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 433 [16140406216560986611,5410686958864236787,6051231667819004383,5971558013024118079,1991914346045976839,2602500112261181859,1491055526765593776,1897128927340309018,17307355099966966803,1157956250777093034,5409209347155943182,18019380348099478495,16419861741482118461,4466976952633146869,11550330824055328831,107873018947956896,10321671597501125809,4463606121539517937,17572992136149983151,4157723918458690221,4193337560295324083,4467276020273755035,12906735994200392191,1153203052062823391,4746605019908399118,18064815495023928501,16077936367276851277,2158555944290394884,4746595356923706035,9086911509869748133,3319684121053409763,16259931239689225439,2183012236248628728,5617964417607922154,16870003986672181120,1010147579012448769,11185168323950138079,4466165512765108448,4465884037789515789,16419843745676460205,351175552574307835,17343395081749782283,5616200176350830621,4463595331262930880,2160041032598548927,16090147736522973088,18014925931968510721,11537653385997754397,16068866419436663552,17443812519751577876,10439195562114932541,750146165577589943,17319786370580677134,4463316678141997254,17847768136475934820,10439063238522969405,17582248619681857014,4463083989502291517,1503921626506387583,7569977650760994291,17766946240994971871,26893]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w5,w30,w0,w3,w19,w34,w309,w403],[w373,w5,w30,w0,w3,w19,w34,w309],[w70,w5,w0,w3,w27,w19,w34,w309],[w847,w5,w0,w3,w27,w19,w34,w309],[w28,w5,w0,w3,w27,w19,w34,w309],[w28,w5,w0,w27,w19,w34,w309],[w18,w5,w0,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 464 [12816988095036727585,17632121650812956980,14789251704558791997,18222653782520592145,17732043173157478205,1504149833737408317,1492684749707403011,12111550592428482074,10470291963560322234,5616447566450459635,16072770787501535409,5617322532581087252,5619068802309180385,16074346603700414978,15284637904052099011,2150487776799535585,17587045213876248481,1870083916465012285,5616342013537738510,1783481850923716993,12937517279837487888,5616853286270475172,14079212071545965602,1953170476219960888,3624820809923831007,12733022742115457853,16076755978345820593,18380279756285392676,7749635041830044221,16083378033392847691,18024777021234477092,10102527656907813453,5616895571264768908,16128038916030784450,5490367178834132516,16071969498169379723,1953158496698617636,16218392389172890624,17338949757380869888,16347785392729105229,1196613569574861234,16068934664994943232,18352388656656860468,3809872996415647570,9508428350025321975,5618894698117904447,3809978549473173411,16153440505071358717,11186152359961055987,9509826468521977055,14428968835306220300,16211815208210128795,4543256048087094003,16956885133159072760,5616345934948333471,13055667395209718564,5980419936127021262,1490974133072506859,5616327719678746955,1014967820723630916,4962718995061915408,9533547861390937589,4962718995060989953,12305045823470668281]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w18,w5,w3,w27,w19,w34,w309],[w5,w538,w0,w3,w27,w19,w34,w309],[w5,w538,w3,w27,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w342],[w539,w5,w0,w3,w27,w19,w34,w309],[w313,w5,w0,w3,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 458 [16095330972174173921,2207296745058999620,13033878987576775139,17604006090215694820,16479772838701585631,6115610718969536161,1359958573199716354,12880624256999181,16088350937310383601,456235143492797780,8452691416033981616,5616798254797814272,17325943634491469908,9605598021133856901,1081045664883072768,1144186467627098366,15055780936083064190,960638659046626527,15057859982675665631,1140059360961242335,15057541124303904557,9502543528380659743,8003126312747127037,5616099644797148942,5617996301869571862,18306858852349767734,16208549951881299533,11911450732393461791,16100964570386793487,18307098366569740065,7268658400817635201,16100964570395725304,18307098366569740065,5617315081267502977,1144187395853120710,2159581033242002942,16210741433709649778,2064106576114939935,8015827396827750850,16097076693250100720,17331344435335525441,292705723283924557,16072489733934292464,5703613152531255412,8421528228328693532,16102677770903084933,16097921117454201921,4942504828699801460,18191410773236544735,5617183990710292373,16375615203749339047,17528536738792600752,11835987192279155741,17510149884643394015,1041702734023153485,2157233352601820929,16071658640578490613,16072786439980450625,16142622862205716292,2157331831917661681,17838566671369762822,4793201577200387613,17662537616764456436,3755437373492086979,7515933304181771761,1551575771129967679,5617993436906671937,18167322722634620824,12610259342058998721,16225901773871314135,14023168849000223455,16092291588847169577,9533542684427157044,10758519097587264543,1751320702058386655,5619231054477135616,8362974464928364744,9574457665403061471,2252068160298868559,278972580348]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w313,w5,w3,w27,w19,w34,w309],[w5,w0,w477,w3,w27,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w403],[w496,w5,w0,w3,w27,w19,w34,w309],[w373,w5,w0,w3,w27,w19,w34,w309],[w5,w0,w3,w424,w27,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 468 [16080469658440930527,16093980456250184596,16075762557432755860,17768071937006703508,3443369133031270733,10758523245689750012,17641975091497161951,16079210923961455677,5603028637678100004,16033904621264360463,213134691056369140,17430073082608760031,16139016495473613133,5616520963899388068,5617283195300273946,4681092549348482874,12817031513210887998,5616236276359573820,12253756052460146871,5616237058763154655,1879321880580906842,1894632484576382746,5440656921243307505,2160220684224723019,4890731271964254171,10321679439757455930,17622384066335821297,10727495482311931469,887114903492812558,18276979247761040607,2440812588271198008,5618140338197580024,16883422500687311242,5257820769043488248,16072025455579853967,16076993337145377204,4955354936051102548,17622429150302434368,16090097158939860808,18034940144560420897,6579181887350235464,17298828980459462417,13033271421317507917,3407836901761397016,1450054741112365339,1311166602160239759,9677666743174254065,1879329481741538527,12283650771491544862,4228234496195644919,17580731267464213727,17493352165273504845,5616072633024986189,5710570138573791068,16099328491719488844,8428421690966802036,12895133184961332447,11505656899724660218,18424752815763806717,16076148484568507693,7268768006917724468,742527161193680377,8428292721734402527,5616527830798695839,9052193433195100347,14186141759684986079,1041736274761015117,10104041221810864607,18320536789885265119,17843086136520794083,5619946591951578189,17961726541400314039,18042792104436950093,16076247571103704909,11767325367207924388,16139297964460013471,16090026313809525700,3446091865274577232,12776957625763159981,15203359985314428855,15339046260843011931,15339068830564306420,221238005]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w5,w0,w3,w424,w19,w34,w309],[w5,w0,w3,w27,w19,w34,w309,w616],[w5,w0,w3,w19,w34,w309,w616],[w461,w5,w0,w3,w27,w19,w34,w309],[w461,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 395 [7124678315268347263,7321520246809091984,13365412364042016441,16426209211829701525,5618861621020128223,9574536220178843028,1006475013934486850,5617497071963560725,5617440425560563575,13033224871992038888,1006475013934482716,5617497071963560725,5617619645842644747,7817082773792277964,3196380313797636805,15201818865322249717,6176041852357401358,2432537630319231455,8092389108687321283,5618416406773122271,5619195872320180212,11880369708100542361,5747983203033107965,6290958947179777532,14192965865723665912,16086099149386120271,18146374284640908500,14194307476539891523,4746595769240994271,14193873756654269627,2751120903265710511,7729916671013323490,5619454117848462436,6867501141715361715,9562816445905233994,13899353407241644152,8371081487275318086,5616244701773377764,16140142336734524381,17349640315351202436,17353740527858479584,16203755806149914578,12487912335399167156,2027116136709749839,2327797240815689202,17317711745446839519,17415167903583417421,16138734998485190221,5619424568680510372,5616750555607183124,17835627673985874140,12487902138840755994,16491933680556891972,5095458242259000050,5489820814962738283,14128043020160074817,16461831220341562182,16304770017844413120,14933358219918515842,2200928570745680303,8207881329027466215,1046955986888352830,1508]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w372,w5,w0,w3,w27,w19,w34,w309],[w372,w5,w0,w3,w19,w34,w309],[w28,w117,w0,w3,w19,w34,w309],[w28,w118,w5,w0,w3,w19,w34,w309],[w28,w118,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 425 [3811416438237711859,17493352517461206239,16093698995500563533,16090037999073359492,2297392046339651812,17599977518728934590,16087414513711693389,6209888574734791124,351157852722111711,1535149425625681395,4896608055593813215,18245453633757734111,13240054331236885581,16094532409652666871,16122127959289975252,4896227391842414820,16492065691460039743,7412447770341455548,17362748462721852639,17644957570224299853,16282691563930123698,2256107655997516908,14348287482831785463,10844618381011669698,16347950523781479279,13365412364862873495,18299215286787361685,13699884430723964739,6589319443877328823,13699760421637410293,6589319443877328823,2268507295335783669,2258482780572070119,14042346577374960478,1130650647980473096,2369170541247586062,13826002341944226016,12740641224176689113,15690504542457806814,16086303667312789951,2157445175555525473,13122924924524158918,17644997022395883999,5908367521068568058,931037987692306911,16135207921881211359,6947700408894536545,13024562968397861638,1005673815420371376,12771379734008356880,12942001939432552628,12912894231004257801,11185168078930676536,12807943628904935648,86939681601605633,49623218936471310,5616235073415172575,4410114752306536703,12905971500945980723,16086298483999611697,12937488255843958865,16082923675463129912,17919912936901554949,17920194412837274909,2157699562169111837,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w118,w0,w3,w19,w34,w309],[w794,w5,w0,w3,w19,w34,w309],[w28,w5,w0,w3,w19,w34,w309,w470],[w5,w0,w3,w19,w34,w309,w470],[w1009,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 347 [1391032766643465062,135306725902118960,4086107390938973663,6769860621495044940,17636467635258264432,7740280797387232541,7783644221329639088,7812652473388096256,650171114415194816,6862933048349699102,899447844698840990,71500800211073371,17505737333733554956,6558893885242421005,3390630814535351131,24125163485771099,16072801664521469986,5899442847230132788,16072227626657122050,4463334270325488645,15014421580190692149,2165674926919537119,18376339058499903233,1251422023887946077,17533040174839255519,2158547285637281053,2160079781827305269,16072820267199363621,3333199317478541410,158997106754087750,5147745250462275039,4661014775509409600,16437700932455579918,13111122986960772594,1028725631351687048,13899283034203337836,7730066695814793026,5099277593442805316,13899362083486622939,2193789847093644866,9512697586842993124,16433221109014456094,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w28,w5,w0,w3,w426,w19,w34,w309],[w5,w0,w3,w426,w19,w34,w309],[w28,w18,w5,w0,w3,w19,w34,w309],[w28,w18,w5,w0,w19,w34,w309],[w28,w18,w5,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 405 [18299496378873542912,6768966649784565853,10660021546086237376,16081804538743227824,16184593128009626098,1575993792082828784,1591423432161952502,9321885207249753567,1287749246622701023,10660031948644132016,10660039967480084799,17375696036520593727,16446575940717286957,13239376419859699289,16070419438859017111,12780636343166239540,80484779620782084,49924356346778608,15086480476243620181,16103600137321258833,16092972526194765841,16095044694863379989,14392859938419134501,14247488548710853718,6174691547986726402,5769638165347426171,4463358873326665563,72360166008488031,150271396797526091,5408277876629444063,16073670185207862449,3679493901078692389,11550330827509400033,12772874779394699424,17389064403611110164,4465079195280237149,4980404906576044287,1134629836216407264,9393930074262803633,11974491085554736625,11185307300723733680,311275041619577267,2158290808089206574,5899517205998947141,18033853243882075317,5786546844623521053,142973014671417136,938401331587362891,2729003367892587999,2175777510826122780,15158538971683009249,538890809024737]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w28,w5,w538,w3,w19,w34,w309],[w28,w5,w0,w3,w19,w34,w309,w342],[w28,w313,w5,w0,w3,w19,w34,w309],[w28,w313,w5,w3,w19,w34,w309],[w28,w5,w0,w477,w3,w19,w34,w309],[w28,w5,w0,w3,w19,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 483 [1170947954271133920,4625581597222899456,17992710504080864736,17992102291978581053,13340189432004518429,702178772690484734,2159160334214049281,17347917708219768722,2161359253382603293,16069791243997142930,18353072138952241461,16974662865516617553,16979166465160765196,2450118854814802399,4746527942712957952,946282622414348035,16071963743864753671,17578357486963782709,6769157197230466365,17429161584116490034,6768962275042677597,16076501427600875363,2160920641394307349,5467965834580320226,12475498536332304863,16072798559269626335,13835570430658607157,554014157466263033,3820182842210529032,1575996344847539099,12789967806478372343,436583125039984548,13127412518445760991,5615996792141196784,9152481982669971283,1009174653714915073,3881983435484771807,212090398253712122,6772347174561640495,2314050815723106515,17668992499470759135,98799361866064717,4633647521968619567,6986789341120304607,16090500569747109343,17401651610892759621,1509233842965274391,6986757439985938656,1582469384011535327,17730413305028670991,4464772681672560386,6852210886199087098,6769278588952712433,5034853263133237060,212055123687314679,17392646611914846543,5693376963955228439,5704359642464715505,5616415749318959906,12070971603999317899,3536224259998500218,3809796866336223457,1460818859706196246,4746541231590427406,17644886328665825053,1586919849657830954,18168048132224667121,4393042580258472477,6771186087513490911,3809767997624934369,12996815772973270091,3313632138911150607,16076077824004579294,10363448983583323956,16096812783724607731,17349094951326972213,18322296762228847437,10358875061642851421,386730831276751091,4103780938679140831,2440752820156899807,4105656659951350972,17]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w496,w28,w5,w0,w3,w19,w34,w309],[w28,w373,w5,w0,w3,w19,w34,w309],[w788,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309,w762],[w5,w0,w3,w19,w34,w309,w762]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 367 [18244388462827757041,17534165988971246353,6698174125733659997,1609438324844350225,3167401850485157793,5440774195620406030,16088177686507845707,1744264228725325077,5432570345382980110,17316527988303585697,17600267421961097565,15190445776128299853,17372360543796846376,16102756238144541517,4617842561520631361,2728997849684776415,6771654456566472496,16124397329286296485,6772627550865587541,16090016698595213557,2157617708498022501,6771870076875431892,4746572309597380390,18126726073283780094,17376362902216234541,18321170045337572173,16101316391941956637,17367390829645003317,1068511989457712477,1828199083841859937,1351480171071368222,3166944777953087002,2175777510826840291,5070478267402990561,2182907352331937247,1014230065976840682,7376319914302341451,16428038523932007921,16102160809565483282,16260639938194638949,17429512331173608100,4748797872056755757,4962710278420252206,3333199317431377395,1736805258556499423,4689392083263387416,9431679494898073876,3183567423899846340,60519792868]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w1010,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w760,w3,w19,w34,w309],[w5,w0,w760,w3,w19,w34,w309],[w18,w5,w538,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309,w342],[w539,w18,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 474 [1612595092842549601,15785517045488009969,1351480574805239263,1237412505457123185,4748797875262266916,16221475368740184350,3557352122867966323,16077081970496893233,11646672663595796069,16413633692827513057,490612960718642672,6769352647089341663,8493590014741307382,6771758297836811441,16258295827701561911,17518191081709419168,13075602746314978861,1383004579425023542,6022336465847159627,6090940357006450437,16128601877043418911,13238248305242010149,17975519069519970212,1978733182326908765,7803350279923391985,13107548584871845755,12883228897810707645,17656465691050991093,1491220531485604599,5844676017354023243,8884387651188683722,6605057578319339743,16069272141952113754,13258844625789907076,8102502426276759479,5693398120727073861,2908746045549829888,15865890274738192,5214588315428211531,16164630656413903360,2157231393557994992,17745553743670943239,5899562808453903389,17610727621966362503,8493778305577940573,9939803221883575801,18142616818537283908,491856839166606621,11699774750959486175,8572442964527632863,9646436098898419184,17829600259553044728,1983236515934738525,16129745404586563743,16101808991297273477,5899517003264472913,535830978672686839,7854371543621951246,1155558069069086829,392339853788257776,8380620297699028746,8666928943617507552,6223402213632733663,523788708046298948,2163260398687608590,8205292813419648479,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w18,w313,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309,w403],[w373,w18,w5,w0,w3,w19,w34,w309],[w538,w0,w360,w3,w19,w34,w309],[w597,w5,w538,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 378 [11957784748155072849,2493993594030780737,9224514708479205276,16093376815685991291,5797785605939087461,9826277613301888479,16089494444530669423,12760551382504568213,10350602012921105908,17641126556536023282,5616027155740712221,17332206452422340740,17840410865859238237,17992125878306310493,17379708896751360781,1015308931724009800,17984526000303574548,16073679334083113293,16111731008761435429,1493336760046782357,12291976063254212122,1987740075175437498,16387821233463760095,12204175291156188929,13733128155598550193,11575904362452460004,12745596999695393054,17658073239715977236,12132118375991153467,12204175660475258335,16171532222758365713,12694061788830522864,2162754625531146255,11952402906560396283,130612574864285188,13064366238712328718,2500286335527430880,13236838939519857195,13218592084005728951,3132005015551812179,2572314199295750623,2162293273717113778,14670343534328793564,2441176408125686871,13236301254218604688,16166116558913253575,828482012340444656,551092592405955776,144332126756581552,834480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w597,w538,w0,w3,w19,w34,w309],[w597,w0,w3,w19,w34,w309],[w539,w5,w538,w3,w19,w34,w309],[w5,w538,w0,w3,w348,w19,w34,w309],[w5,w0,w3,w348,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 349 [333511602180132048,899447844707621918,16086301075140557147,18046450501843552421,12729175808847944285,2164724950636556288,5616001542369839883,13236292476802359509,13362707409520668871,13093629181057949525,6177093566718221815,7714214654780996475,3469264781162997430,16069372012365553136,5492338532332539813,1971999442004549131,2158572711843741195,280574617953635239,2585275379839091756,17847204452590807070,2193789856186907485,851283962444153316,9970389420981986783,17938645457099944080,6770564101968803133,16074455383365513291,5832162887873856949,16070267685640254943,17501242072766478261,699710509297831910,13282611689456106270,6072388381222340535,2512983285325427983,17500881696637529587,18148754293924953050,15473064259056216925,5835487813873956539,16122087587251031997,16068902079313989811,16087012029536141957,5832183439292371589,987941757825077488,1436895170312779231,13105452229427793726,2044054538541551103,18280462095897249247,1093337830278552339,5619700125253419749,2250777203654390859,2184511769005674743]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w662,w5,w538,w0,w3,w19,w34,w309],[w662,w5,w0,w3,w19,w34,w309],[w5,w538,w0,w3,w324,w34,w309],[w5,w0,w3,w324,w34,w309],[w5,w538,w0,w3,w19,w327,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 410 [4976201292459025116,13238399334758700255,5006720616416278407,217063789994373204,16122655699856645897,3315975195319995987,5425430504092234207,12249892545168006912,17429200273018740208,18118508497325816925,13194978949762234141,1783954735940153697,16274626700393508894,1014084941415978688,3723665396679511572,2175777510826122768,12703249245678928609,14258124591221836292,14258218411813548310,1084806665285090985,11952284576214540044,11465604870464675337,899447844733443986,16086301075140557147,2733690221711197621,2164760133663580268,6772224026254704255,14258306274878750924,8024020885575573005,14258374833570793204,6577209032295799647,13902706288612587445,3311238502114262031,16081786985839255362,963203036786588687,5114980765826800603,1963002154918476815,253854172303002639,17359107476190261467,18142151877203008861,6772777994720103517,16134132948847722317,6771115720364127701,16130502188425183117,5115666805951413184,6768964051050888831,16188855097963180106,17234697294702309521,12738352040956542457,6769156915300387733,6769156991680045115,2164760136532484188,17294604592468852511,5065969085190217053,13236292475835775712,13679085516345422023,13093650071798800213,8887219579752701431,23007548795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w5,w0,w3,w19,w327,w309],[w313,w5,w538,w0,w3,w19,w34,w309],[w313,w5,w538,w0,w3,w19,w34],[w5,w538,w0,w3,w19,w34,w309,w342],[w5,w538,w0,w3,w19,w34,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 393 [16275953106855866608,17514223466798263797,17514259523379920685,2188172243781226481,5277641584876057359,6115610182677295887,9646695412128959991,4541140317823246084,16564044119922827015,15411209476731428613,9105705488764301818,18079102150423143903,2296376200775319133,6867692558867231231,10531102983209309685,9364636539002245348,656683351192077691,5015127659673003487,30502584928038926,12685320186791059323,6115802493417774581,6770322025582903305,13237587127550992191,12821912607744439639,6871917999501017792,6175978080644849141,17429191270770008155,13236300539647033405,6769719874753507527,5624087596884025483,11911444735771670335,8355779055482620128,4543133631852689215,70472030121756087,2469134123230306818,14258128920548491844,8072843077433131016,6770040569835283935,9248245122415325311,3413152377286455424,16113701295532400448,9532017867314449141,16160169213154526280,1170357426270892069,4262519275530894834,987940884609909799,17645153221553020734,17716947649856213021,16170277759809969660,17716930040960057474,16102655780649557890,4967292229721649409,16105155802621277663,127850510840065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w5,w538,w3,w19,w34,w309,w342],[w5,w538,w0,w477,w3,w19,w34,w309],[w5,w538,w0,w3,w19,w34,w309,w403],[w496,w5,w538,w0,w3,w19,w34,w309],[w373,w5,w538,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 409 [16653891279984201248,699710517584997953,612731845473715679,1040435271603936759,16086865424958840308,4757735530506912006,5206416773532278638,2545418849672382382,5013230218101258642,1014722845228732676,9301445840154090997,13075278294941562805,7921925921730092533,7268616629476259136,495194704879771126,6293137838250935618,3325263690023857653,3310675739543447007,5426258401019683463,7880728617040745423,8927787572178940392,8101398826477543198,1395543472173247988,495182929695994084,8381450009349421193,15140617356667291720,18088390462416036940,16171860042914775149,4967591302055329860,17817367597596026360,2171837134550484083,6769266636561674975,17941318335723855628,16104825948165668189,7268604146400263397,9822172605814365688,15156168834611627127,9175240168408323372,3561772264987948383,17849318108654999263,1648136418498205052,6020558665914742102,4802858077535712735,1536507984931058964,6164686783424087519,14363631081703701976,3701388680417703259,4690181550812820959,91970395]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w539,w5,w0,w3,w19,w34,w342],[w313,w5,w0,w3,w19,w34,w309,w342],[w313,w5,w3,w19,w34,w309,w342],[w5,w0,w477,w3,w19,w34,w309,w342],[w5,w0,w3,w19,w34,w342,w403],[w373,w5,w0,w3,w19,w34,w309,w342]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 342 [5201172783220131300,16725845511822526254,292179263604661873,1046955101922991748,16070801038690362852,2323890882297133684,4909705544093327150,6007237187186216434,6770038232006034911,5410757886759527471,8395915339375930868,15090987436127581255,6770104798804012533,2198286773000291375,3333199317454176743,16751279718446024911,3310794744770604608,17349921783263978199,495194704887367261,7922367337718895682,2801030227979006994,2800979557146893891,5135360627380340852,8207896282285415972,6769138733505963038,5711662870778208099,4504413620007076931,5557176137773302759,16465974438442993544,16290053060006306934,6769036056481394162,9398440968508989304,8801968202068422136,16087182083675072223,4911948544247548966,16088158994806490146,16434318886457788950,9819123137992659986,1204259291166788]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w373,w5,w0,w3,w19,w34,w342],[w5,w0,w657,w3,w19,w34,w309,w342],[w5,w0,w657,w3,w19,w34,w309],[w478,w5,w0,w3,w19,w34,w309,w342],[w478,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 429 [3953930841854191327,3953881432548666864,9287554064776916467,8317582398077140255,16114714897879792927,3432579880085289014,18101901645280063354,17789745394199020397,16078699351502709293,4788367058014840419,3881829435372265252,17837948685764812279,10159891654752280226,8804434980640903672,13322613005689370335,9570699547319509754,5629924904137948447,17610727162495566404,17248214257797896013,16653890191780344036,7925525335735479873,16488643546425193715,4938276702630384656,9087685929451419464,2168115302592025139,2612785593732872211,2832185689382449377,6771067998410866913,12784626543894676655,3174503455199596061,16265909073484923361,8666200741452570952,5106835991225575236,9529800764823035649,16488228968419419934,16296325769396973042,8635755589997110336,16090260715961578975,17540955635302940710,4933491375989093348,12918257936071783495,6083787256880637622,18142266072518483814,1027366407666365549,13785764595183253192,17493985044355050637,17384578397295641949,17808041678057175325,2667220871343650861,9417733283861980127,16136483167789333287,6769215763901182836,1008613762653347784,18155663153187223797,175073135702585453,13112106417630023160,6187697691089140575,16089245319071509384,32730215125372752]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w539,w659,w0,w3,w19,w34,w309],[w539,w622,w0,w3,w19,w34,w309],[w622,w0,w3,w19,w34,w309],[w539,w5,w0,w3,w489,w19,w34,w309],[w5,w0,w3,w489,w19,w34,w309],[w539,w5,w0,w908,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 382 [5106816225535877700,16466562429713583688,16144919840817041328,136359363813588515,16653893620013598590,7721390837204524609,4831881118465540164,12746440437167704078,2193789709654691392,9512416111866282468,16433221109014456094,8421466211013277285,135310360463737613,2164968681242025796,9531936831590757443,17457223663345737227,16086368267912127597,8395980866603404614,16149380528617768052,9531719631329575027,16275763343040571166,278947761573998074,12857291910492184359,8659059149230075382,1041702605530756018,634573098632961520,577360011098414576,13105201437636686943,7921927261515079490,3593740622488854293,17806746906113809907,17782582210698949997,7822105154602873629,3850000193491956423,6893757340443418177,4932646125354377092,7922962258396999154,2183479318225903572,16149380516544989256,4748797871015608435,580969269278]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w5,w0,w908,w3,w19,w34,w309],[w539,w313,w5,w0,w3,w19,w34,w309],[w539,w313,w5,w0,w3,w19,w34],[w539,w313,w5,w3,w19,w34,w309],[w539,w5,w0,w477,w3,w19,w34,w309],[w539,w373,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 439 [1635194806229655328,12283650771326692118,279506352916808743,7923028496924822273,1639558595458752837,1014451289773416748,1014486505563021756,17614782676030098088,4908119060390040941,17583581214956350962,16304284594776327533,5617773102417966145,288765969434074936,163291118311580162,578714295320282335,16088156327305807623,17295868177276238166,3315775560489084269,134830912987127556,16068918245285167173,7922083281148980054,7412913364442472405,16102708557258022784,2512777725771379713,12863043862896701449,360814902668633986,5773043036439306030,134897011295322591,4620121747016562804,1027109745240962119,16338569439026758098,2198714152433147729,4748797875280954343,8683472375958216258,5702761292262949096,7923070753577313346,8395980827656057298,162660067356853364,17602166748994692831,7380821339281613980,8533745731313201636,7922470067487581919,9548779565328979140,7412694283008111732,4057174159066320680,10117019402753770560,16710164378626684702,5150010068798172657,8134739449378860532,2120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w909,w313,w5,w0,w3,w19,w34,w309],[w313,w910,w5,w0,w3,w19,w34,w309],[w788,w313,w5,w0,w3,w19,w34,w309],[w313,w5,w0,w3,w390,w19,w34,w309],[w5,w0,w3,w390,w19,w34,w309],[w372,w313,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 467 [6874427419719461666,6131490328357664479,11614208769507439864,2841194269011746085,816753197891406901,5617494830738936405,17489005615693291289,2691841640233252717,14930032901895902898,13387806740847051675,11079420511095445904,4646792842658417052,10932410700832281172,3022863071356868043,14680491748127168223,6422791810675685819,13283074044270638815,4284576178647038039,17903742922237367129,6603602494777021900,5618706925390222757,17714185609712885561,17679821200122292077,15090994793084168045,5617621477732864111,17685555944545902351,17429510130238601069,18222091381011079005,18087546387458633501,17619453012631938621,10799435049106098509,213022701825946627,18237009341774468575,17849935013624145261,16676263682217479968,2375516551613214197,17596958850143318543,17518757299500353645,17352547343961034545,993094270185365021,7196485917605626847,964200087788404223,15212995771512577899,946020706734125552,16072567782374740959,6770745184592196116,1504019060635328369,16070837843949707026,2171000978183419014,2375181369378665951,3598926817772238047,9718583750155177790,9830785720270478838,18280989861982340831,1093285053751876401,6771513614465680098,17341231249065112756,6133375974384811552,17706022852599031121,13079033162206529645,6581928359111454199,5617496300885870303,16092952796752877032,16071497644807942388,6175942896273543574,17768072297481965205,10871512852214391901,94237947026258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w313,w5,w369,w0,w3,w19,w34,w309],[w5,w369,w0,w3,w19,w34,w309],[w313,w5,w0,w477,w3,w19,w34,w309],[w313,w5,w0,w3,w19,w34,w309,w403],[w313,w5,w0,w3,w19,w34,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 435 [13217486628585440499,16073718086027309583,5411477307353160566,6267405287452209631,11249813709463201135,17624520053359209970,16086609368326494573,17300364654763024002,17634211550017317229,8749922695055946845,17935336990817312635,12208684024535578548,17644242087280309615,16073133720964297780,6771325727285311364,1648158438000549684,17849932902516026878,17715311546111192918,18334681122579933549,1635195165825034013,18311059076188037483,3596720560200880355,1161396745367839006,2170619433613093918,1199892233638210668,6048863447602179102,16479481962041513279,6259747235536248481,17861736685638866679,2530638044271876717,2257873470032790578,7524940512027009287,6157928637924905301,8565567843758504338,5617404859188174678,9287720904744624089,16137230170270958971,13093570798111638438,12996809374526954327,4897065491688329679,11461146509731800799,16811359358490517025,16429945351411418591,4874829351153655283,8385648968578934495,4933487200144213128,5005433373920719943,7925621619835723534,8655485336222027561,12024481735006024527,17428686062073048569,18375776239892798448,2554630773285191997,16079049634302405416,6771502749714346772,17836331362098739321,17312975678860382004,5726360418590968429,12362328144719344099,5143356276722336591,3816593217000181240]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w496,w313,w5,w0,w3,w19,w34,w309],[w373,w313,w5,w0,w3,w19,w34,w309],[w373,w313,w5,w0,w3,w19,w34],[w5,w0,w477,w3,w439,w19,w34,w309],[w5,w0,w3,w439,w19,w34,w309],[w920,w5,w0,w477,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 513 [2099882520624131572,17979741099453706820,4923835642712209741,17817565004171013624,2544327845635955565,2140581431241425950,17357511736640303592,5035017021572655405,17602170163582426614,8211565463544802157,2100174209577992021,18196476880124508498,6360291509309659245,13077133377087659899,2546136840196025845,10983708324382458930,6591114502885732693,11047955705516676469,1648131946247245301,5678850655909367626,8887209225112911823,16098663210883437947,13177414952225599731,17993814576112466263,916165570313169773,13177386632463843023,17852039531761496829,18113723972258739698,6980398784923896941,15130071240392923483,7923511171220954901,17722499840930668505,16111820473732791282,16110663256744260081,8897911735074132243,5617137584788182457,13776380821872435144,1007505454084061111,6625630370374048694,8888799127022559455,2158841809054949599,16072804126914974543,7922079502590415302,16076190496028561436,5507324968539386566,6072394532483545105,10583236962298295210,3943235051309863669,1991914346051769078,8421469151055508387,1737814080360832507,16114417538702606815,7925337946741142534,16073759859232137046,5408986283669769076,7923457780946179249,14173891114090492268,13668849142499646966,16081406393129412292,7412727576530187988,10805202521829072709,17632016812179283787,7922841072965392413,14330191291984704140,12070971604131733265,1382946973041313146,16237071146397654814,11271931118876300464,730440953329]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w920,w5,w0,w3,w19,w34,w309],[w496,w5,w0,w477,w19,w34,w309],[w373,w5,w0,w477,w3,w19,w34,w309],[w373,w5,w0,w477,w3,w19,w34],[w5,w0,w477,w3,w19,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 344 [1612296021384822880,986407070213914670,1010075011261688846,1432307341583245356,4193337560295321907,16086296087263556507,1491055485864772737,12233710748192152090,13423011626215399228,16115429637656944116,16225570144982639745,8207830241246306891,16437700931699729438,9766129328015376657,5828540066069603342,6359449665370113759,6290267216382713675,1378446353243074042,5880696102925046243,12772513547874805471,16216738728358058004,15483150250581211808,4426463584242175537,13020202763553610689,15483281022292684276,16216960820179046053,1425071596730705077,16234119936264260430,4760904117834104492,14330274166583083556,16076238645984358683,5104512669716858374,8174457189193051636,1664106557276635457,5226217418521845271,1257708760684841092]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w5,w0,w477,w3,w19,w34,w403],[w5,w0,w477,w19,w34,w309,w403],[w5,w718,w0,w3,w19,w34,w309,w403],[w5,w718,w0,w3,w19,w34,w309],[w400,w5,w0,w3,w19,w34,w309,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 367 [5442003266142592803,7922133303453972555,5440596333993058668,16088156864506394699,13649837493119228630,12286056038848583391,16077330894788265896,4748797871990580882,16724898828556038494,1289237229421731441,15483172596578025864,9866663257093043264,7922643244757028487,2923644428610887677,4392334406803670046,2198573415741710209,4748850566291942903,16636073774234333470,5496044774101770053,9648644710338060062,7957280981317973880,308290382834714740,30124445459835654,17443531101844922114,2842861355595350333,16439337604492045096,30400457210790144,13865576229004304347,2164233469643583490,1509583233975594028,5323442011268390656,1287888774279651136,2160621572733345277,9720702330712487873,5223069319668293547,5034765181628204932,14586580743074422011,314809918991643892,16079049011107852514,14586580733509106852,15483225470967080671,5225450219132358218,1148471172]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w400,w5,w0,w3,w19,w34,w309],[w496,w5,w0,w3,w19,w34,w403],[w373,w5,w0,w3,w19,w34,w309,w403],[w373,w5,w0,w19,w34,w309,w403],[w496,w612,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 352 [16636133362476181215,5219093171315729515,8164453415471936015,1661262776114310273,3202598504525908187,495133058458097119,17428767770687954697,4463676990987316731,2847034187599180337,11880338921617631035,17608508594638704123,1661249304658535903,16469784747702902648,8133244800819879409,4935221674806474625,8817918738919188191,5122578461058195272,16107090937757753716,16222843417395076838,9358794769051844897,1670298973602178846,17501654734786298926,7922903834650934893,4570582079442636575,16102047482282297336,3325432377494107894,6773032169465836100,7957296282896555781,17587092138207141700,8666201427737120109,17473805973457868612,12641029794192265069,17789068094937161608,967697906754051964,3211874804793916484,4748797892492161512,16433221109015367470,17788970133530403970,16068981948290133502,2341300137413710087,3494220594663109089,3594507017519067617,1289188867908443666,16249288601990457374,424480240149389682]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w496,w613,w0,w3,w19,w34,w309],[w613,w0,w3,w19,w34,w309],[w496,w5,w0,w475,w3,w19,w34,w309],[w496,w5,w475,w3,w19,w34,w309],[w5,w0,w475,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 366 [9075887803922297361,1659540593232175440,7052498347008849998,12817684885163543316,1305500947442634928,8207843383073206760,5107489765273494558,11564670335635589000,2692578309422718950,16192769554678669185,5412947280005197297,842311605453458305,7922413515238033470,9076126816165564911,16216345013100470208,1324585511071244161,17589986407500734321,1311460237393452653,2166763715153116690,4747200284917133800,17446417151645835655,16216051618549944445,1256752170972275075,16653890454573751844,2180277812838080065,16751284422374725649,2160867861884788288,2520096037899547615,16096827147304743523,8661127085516022039,18051798595375736626,1244504171736975693,14048830061849730952,16492302768940218142,5616300536528129521,17782481834695691432,7822104261249672733,15018927269378978503,1491168636870532672,7922983770498726424,4360355111331819998,8378811078602099759]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w5,w475,w3,w19,w34,w309],[w496,w5,w630,w0,w3,w19,w34,w309],[w496,w5,w630,w3,w19,w34,w309],[w5,w630,w0,w3,w19,w34,w309],[w5,w630,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 384 [2388341424809041699,17376086324653795347,2746624113989634381,16103798881992729055,1735207165879406086,3403742855470257946,1257708829420564364,17393040239525658098,18160729342809718909,9301929804131586173,8149289774169285087,2536619724585046191,16221475368740315425,2168228263835934337,2441250606130534516,2031071196301690847,1661290661846849598,8207830241246306881,16437700931699729438,9766133726061887761,434228387796870158,3526069950435322630,3625747280307039728,4788214273091859423,486407453802684708,16143979886145495259,17298803288564564672,6205380706734992205,31771534987133152,11637665511417774564,789194886928744817,17439983365352000248,1431881561035481469,3636712231271265062,16069132319341036583,16087991468392187233,17384300975099682726,9730862670810759549,121927748]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w496,w5,w0,w3,w386,w34,w309],[w5,w0,w3,w386,w34,w309],[w496,w5,w0,w3,w19,w476,w309],[w5,w0,w3,w19,w476,w309],[w496,w373,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 369 [9075349261895279073,9075001603453411712,1720218795680915825,7922976508450643485,8207830241246307054,16437700931699729438,9766133726061887761,3310990348384592910,3636898434913538586,9321599883982029863,2890733175455669211,15785317763984158199,16077541566309310849,2890745506609102359,4935298991675416056,16078379743077080599,16072818238799354119,9358991839619586071,2171879802872947167,2180277812825547043,1734200599913595361,6791683842390234926,4463397905373519651,2847163483506553457,6187852764276867699,17836050986366269462,4618124145008247421,1664669489416596980,9450767794034958100,17398609893916041695,1264703460928864893,9075342445946895858,16267421837839765857,17803254348597682049,2535003341978673789,15802556219118345715,16106886433213917151,9076884643703064615,4909242534365095842,7922242266036756242,1664106530969961489,8378811078787997207]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w496,w373,w5,w0,w3,w19,w34],[w496,w373,w5,w0,w19,w34,w309],[w903,w373,w5,w0,w3,w19,w34,w309],[w373,w387,w0,w3,w19,w34,w309],[w373,w362,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 414 [17789725875338993425,16280932617931534717,15167546519390646839,1168648860914821087,8410554851204053012,2318775716136844794,8838178705455845939,4474232188451914209,4026011884995481114,1459522608040865267,2514156762527187268,16092830275003211582,9475002450699048503,11780844413116707560,9383863290482790887,16437700931702875934,3941255978391468161,9075795027619618291,3734467023137202883,14354066567425392088,7364103531365528891,13898676339062570485,14179786498330561364,12804211237346562228,3618046837527883952,15591989231960043954,9075958173042341224,9076802598777779540,10699980692410917508,15212585203164590559,13818098911936634667,14158750094659452405,18432162209770708469,2941500494443823901,2941568732245233037,16081830567789900331,6771537934942075156,3593656085606247369,3397648319907044860,4263637241177009653,7923304828635984351,17848524821629035037,2500549140504363805,2575269396497641951,2705864470100583346,16353834659122903437,14463504094759457984,12804111831342822596,9314316187711090865,4122275900336604043,3581236059034037817,12804351911019803961,571569]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w373,w362,w0,w3,w19,w34,w309],[w362,w0,w3,w19,w34,w309],[w794,w373,w5,w0,w3,w19,w34,w309],[w373,w5,w0,w444,w3,w19,w34,w309],[w5,w0,w444,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 407 [9075412815849248985,9076257240739471157,17789216801391370085,13026865292612955639,17696188843373723127,800490596436249577,6331927064418443099,830384105314180955,11736165502061503243,1959544723415950233,4203512097657803667,17897831703544298379,3953987222257763869,4085762591342095857,18439671134907642763,17848244950306881389,13308621104358327837,1971199953565641207,16082389345624782437,11523010243002757316,2800994249340925134,5492338498258054391,4104713367756938763,5493841266094716895,2257743824714780319,17718706792974591287,13079233829881640258,17705195878185532919,170562135445014141,2701589495840373077,5766105503995690485,8887069354340209615,6144737235856257247,18060243288143748955,13093602930003878765,6720635079051138997,5178916911610939359,7484725835954748926,17683347846241509202,7924636457063931714,9074787774211563295,13584683846252633974,16081630730220300255,17454723860274216134,11736299806024115837,8918637930048607529,13177307582076599419,9332969105796816729,3953975465982065531,7922144451974995779,4026185622585007917,8799453262919748550,11736120242039086941,16608702261662184924,6728509644822011755,6752934292366810987,16077494827410116639,16492002938197497491,14186269891770675710,16527644752778907122,1648104966855980751,11992513537105817075,2023488253247391455,14967139720889464799,12691103076434583318,3183688886923297277,16088975390788777439,13970200208284273254,9075306165196157419,138419580930276434]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w372,w373,w5,w0,w3,w19,w34,w309],[w373,w5,w385,w0,w3,w19,w34,w309],[w5,w385,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w388,w34,w309],[w5,w0,w3,w388,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 440 [3998619580055760981,6383973385979780037,6581972945142800251,14186151619151099871,6331943798911767900,8637713663329695061,11491872457031646710,8637723034741355866,15721496019599734105,6584025019210544863,13206769642673371995,9076538716910288377,13571173047462256628,16097973885730680837,17348700155165931383,17334275242307069821,3442858972985363464,3452927155851722228,9075384123463134708,2344088385132662247,5616364674589459167,3405556430520456300,9076109996360331636,17680556838525465880,6011730745522879355,4426471871136642783,17813952057178781407,7711852026249097026,4464158405921474224,17992102322580200337,4467205996970445832,80512519350754169,1012659469148226655,1165321814713483372,17295299573727888384,4824164479906372685,644172029681858528,14330431212113357580,16952382598484553213,17352004528467277087,3452927200960908296,70166294741638996,17895017454205814751,17539232848637003133,9077743196672321149,17789006794739670951,10445374610915182587,6019025240641232731,5579384956292282639,16104922817748715231,4465681843507556914,13599001257002645975,17853640912852588885,8883488793082922589,13335036406654295931,7412752835641007957,13679604419257622363,17642534149540516085,16101070138935033709,16793777168466178359,7529444064378967472,16069117944089916853,67750666116659458,71622045715862495,16793642625297516511,1111049834339057137,1611717766121868784,16130727869633435103,10551361970942048647,17705585028395120351,16793885471844199277,1117594180972735985,13681285758061351161,131281567197]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w373,w5,w0,w3,w19,w375,w309],[w5,w0,w3,w19,w375,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1551) (nx := stop_x_7) (decHints stop_P 170 [16117737094572703221,6331961561584589895,7484778612520222193,8637789177566887416,14946873178978745852,8867858006263920351,1104375725767690207,3223658532554471345,17947688694640897525,17949991266664030253,13239380001133543741,5617564703732095895,10799392616521981937,9076355304089391359,18025340117908447144,18426160517683839853,14446973320492186384,6876422509283357775,17453664701169596127,1224284067631698813,1105546913594585359,16117743279262096209,18073704926834195202,1223519513596514621,12535908079214518046,16117674147560657887,6769866676210888740,10943476056067215114,7020535227750120945,18331585157556545247,13555290554746497901,18189463091315775455,18025622184289302239,9075051289621013373,18141712356539961177,27005]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ ((stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)) ++ ((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ stop_d_8_13)))) ++ (((stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16)) ++ ((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20))) ++ (((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24)) ++ ((stop_d_8_25 ++ stop_d_8_26) ++ (stop_d_8_27 ++ stop_d_8_28))))) ++ ((((stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)) ++ ((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ stop_d_8_35))) ++ (((stop_d_8_36 ++ stop_d_8_37) ++ (stop_d_8_38 ++ stop_d_8_39)) ++ ((stop_d_8_40 ++ stop_d_8_41) ++ (stop_d_8_42 ++ stop_d_8_43)))) ++ (((stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46)) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ stop_d_8_50))) ++ (((stop_d_8_51 ++ stop_d_8_52) ++ (stop_d_8_53 ++ stop_d_8_54)) ++ ((stop_d_8_55 ++ stop_d_8_56) ++ (stop_d_8_57 ++ stop_d_8_58))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)) (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 stop_l_8_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16)) (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24)) (LevelN_append (LevelN_append stop_l_8_25 stop_l_8_26) (LevelN_append stop_l_8_27 stop_l_8_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)) (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 stop_l_8_35))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_36 stop_l_8_37) (LevelN_append stop_l_8_38 stop_l_8_39)) (LevelN_append (LevelN_append stop_l_8_40 stop_l_8_41) (LevelN_append stop_l_8_42 stop_l_8_43)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46)) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 stop_l_8_50))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_51 stop_l_8_52) (LevelN_append stop_l_8_53 stop_l_8_54)) (LevelN_append (LevelN_append stop_l_8_55 stop_l_8_56) (LevelN_append stop_l_8_57 stop_l_8_58))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 298 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w12,w5,w0,w3,w19,w34,w309],[w0,w2,w3,w19,w34,w309],[w8,w5,w0,w3,w19,w34,w309],[w8,w0,w3,w19,w34,w309],[w9,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 298) (nx := stop_x_8) (decHints stop_P 363 [16577305553441044075,7405722021126479344,13142284830020808927,12614128194927601648,18332854351643479651,3521809620829859840,6552870430515657477,3710739459335228411,12731886912176895663,16191901773832850943,10877459099995207345,12819620446608947343,1004838663851675135,10511253224903794549,18332881920416357880,18124470586072627970,17829996627188207839,18343688394850137357,8578784929376893213,16139622392458698747,17820989496653494384,7743673440151762701,1036005893686290102,16610698152657396191,16585647336234706624,13144663837681027824,7737437829422867942,16624490928834786830,11664101718279220064,16106295034237296116,16098712742684244048,4089191091568834465,13411142528092998651,16139505835696655355,7718619477453027408,1006161951507478030,17729370693496075909,14263095595414451924,9587585610906532527,2368624182796243167,8643729156360769017,9587585610908630191,2368624182796243167,16931478370629324281,16798671851568889775,1006643436046905521,833744208552582949,2157477570469765343,14271462858028017355,2192885642848761446,7115940347821583468,12736706474276937486,7740534054703555046,13969897706389211121,18135729595878472468,17852795709148831243,16194873553252514644,13555256161502093075,12731886912176896383,16193520254954966527,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w4,w5,w0,w3,w19,w34,w309],[w828,w5,w0,w3,w19,w34,w309],[w832,w5,w0,w3,w19,w34,w309],[w5,w30,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 298) (nx := stop_x_8) (decHints stop_P 376 [13767059373084292715,16587353321776408242,16585647336234706624,2192066580638866928,7126584045724939958,17424953838690265963,12920015839031143709,16194859743107489279,13024194607596772849,17527459976652046271,2160551202949029864,18089565501113760717,2164879150307025375,1039717844941977195,1040280794895929823,17596090850111185375,13126980017720794653,7126583908282142304,17501515053025111659,3593664823787994653,16078499510185148340,2530473214245582305,863295899662425586,7399942721071414027,7557567382465668715,17358753257515769630,7405833265248386589,820436249535263199,13144718018522300646,7739073903261869542,16139561240289473326,16077300894355289905,12937710396897513441,13813087473346142399,13329335142431305904,3941478565781311968,17323963420675874294,9795611428461510403,11867982597589163827,2157228563788702491,12325779273873387359,17983119049146808001,10439145582004113181,16113630952073643721,1007249467951019904,17428859218268269688,18383129568792747516,2318774377799233009,17654918955987567327,1581290165389713453,17314943710177718751,3310286660916246541,3310604915215479184,8650838511113335200,13371432809688784715,1007249468104969716,120]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w5,w0,w3,w27,w19,w34,w309],[w28,w5,w0,w3,w19,w34,w309],[w18,w5,w0,w3,w19,w34,w309],[w5,w538,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 298) (nx := stop_x_8) (decHints stop_P 429 [17627616256017138143,3251028021391363269,207002358734053260,10138439262722034797,14042750906613154847,3311556260165197304,17852233935942246240,12744906767440216365,16086367426302675962,3311292375836258834,207008550098231121,16437890918935135998,11614212873512889843,14045372006790795999,3310922961102062070,1360053200124829633,16078464133361543167,4751837669993083682,483772071868719134,3311942525503332203,3312257747816149106,8867014546963283936,7819365717073440991,5978650587355869888,3312717344264810540,15145038348627472546,17341943390732353488,16086046428660621067,17848011603203577041,2158683853258305411,17722191267912219966,2512975804153978925,9507234113170648575,17317176672959563504,17524314300588430125,12745040770411479853,5978651130764166135,17812545093269533407,9509473238622634797,4574265206390323311,17667488250819448312,1359914924082684294,1006257507181497328,1004789860494918008,1923282931009997755,16110270805894148319,16123781607033010738,17543199313401609522,11867982597612203450,8006821163908178715,3314124719312081631,16121494635682127858,12325783392756218800,1454082424726302202,1007140218371982047,1387916940815495595,17634601763764191967,16090159762326072077,770361460485237680,4818688135602289878,482030493085392742,16102934887486442957,14823313195080218273,13898052538127995359,17816053195332331003,16072467331393867293,16122638109251598658,16105485729268628034,13550758161881627714,1099687257813435103,14324755104429490399,17680856357028178950,3194731362086032685,459144158470397740,1382024754687513311,170868233867309791,5971567694640514399,5971654555944168949,16121776100710100466,17680945182484593600,5971638063385993075,17680945182492929529,13550753345608965925,4563825650519896671,22007]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w5,w0,w3,w19,w34,w309,w342],[w539,w5,w0,w3,w19,w34,w309],[w313,w5,w0,w3,w19,w34,w309],[w5,w0,w477,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 298) (nx := stop_x_8) (decHints stop_P 439 [9185687343411963791,8659058884689903399,2758090155419136946,3665720287393144683,2368878070829690354,16088315783240284047,16119840968935339346,7348839813269552210,17441877448530416351,17646561255293816696,17393709928492102957,5697861959091693101,9611490047274267359,2368691598776438699,2368689757888575567,5012304015228693583,17810687107946469623,2759390316038321240,3310826627528024799,6887180241222891126,7124578259567828805,5504207668148551498,14443076940667418732,6925960495622466630,16077948506163069639,2864816083563903377,4788367058014839743,17299502578814283812,134932195549671453,17623761752602828550,16133633281410184493,8678469428668501858,517341524409057759,9656245003763244868,16101573201233314271,8277452414225572466,17694595854445502307,16093382341755356973,3311028494219998834,16334393898031046535,2190423748005115121,17533321650084432671,17847652012667547477,2113580008813337117,13038676413315667135,6781852726162742047,16109426383720144669,3311046086305379858,3094729085650394947,18095293936639802191,16124344563960587565,3314195089301830994,2284717745137995766,18046732612262651387,16129411152732993325,17753020385360346738,12622177225365938100,7348501486305785074,2662583913547953759,12925653056084718975,12937516900357445174,17376280602334141348,9430282730326703901,3310589026623827442,17330378354669576065,8205548754217666589,8277586625715953583,1287827380616244720,9358216700682267678,17435437442706883760,9430353099107268381,3312989152060579286,3310594524304301944,17566967843113852744,16090146997323691805,17806663414462066817,16195066]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w5,w0,w3,w19,w34,w309,w403],[w496,w5,w0,w3,w19,w34,w309],[w373,w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 298) (nx := stop_x_8) (decHints stop_P 347 [16081983815366419327,3085493411322067393,7071850379561413416,3312963634483054260,1006611888726007697,16129094472387583990,5715876378807598432,18051236303017308895,16112741408543389741,2230986027838602370,17835063154747432824,18339466139427375149,12358334627171114939,16089247523802013919,16088767677949562720,8378936171608952672,1006321752589943495,2746776720808735958,3310826421369279199,16068893984527611433,3311996063949124754,3312559015680930169,5201078560685744025,16125470485765911007,17903530293225977697,10583303824417256989,1287782734133009918,9430329549185474430,12627690792758414846,2004628718154019119,3310467068912436008,16102090469088092065,9084288081346398049,17632110608504148703,2160065866865145373,4936753435205562849,17411724344182080223,16221395078612240587,15436701212794700935,16099116785467010552,16103233953983231394,3312858081753168034,11736154327027474346,6980326516493790716,16131306923564125661,17495295734410239906,17416228196184153924,16081277044226543428,7710006291421066626,12817167702524288909,15626595565152237787,2160536290993095149,12695076505217109358,15295033039008764639,3313457795599942125,8277359026692612005,18141042297803320817,9430353099257827140,11736110346394385398,14834246187115924465,310673903779573211]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w5,w0,w3,w19,w34,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 44 [4247597487356412383,7812575601808945003,7735766578202815518,2192293095476491135,17767227702727613996,10511153230143846685,4480090941601422840,506207852]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446674614673129678
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 25) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129120__k13

theorem PEqualNP.Outside.V_meta_129120__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674614673129678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674614673129678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129120__k13.upper, PEqualNP.Outside.V_meta_129120__k13.lower⟩
