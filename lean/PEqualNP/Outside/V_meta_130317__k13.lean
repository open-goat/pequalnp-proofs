import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130317__k13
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
def w19 : Nat := 16204198715729174752
def w20 : Nat := 15914838024376868060
def w21 : Nat := 12295014589755599520
def w22 : Nat := 18158790778715962368
def w23 : Nat := 70932776479359228
def w24 : Nat := 18374966859414961920
def w25 : Nat := 18377781652132396810
def w26 : Nat := 2814792717434890
def w27 : Nat := 47851476196393130
def w28 : Nat := 18082228416801733360
def w29 : Nat := 18442521884633399280
def w30 : Nat := 6147507294877799760
def w31 : Nat := 191968863329059498
def w32 : Nat := 12297266423929547432
def w33 : Nat := 216176080698999552
def w34 : Nat := 12249977906276641280
def w35 : Nat := 17364456273855836410
def w36 : Nat := 144680345676153346
def w37 : Nat := 18445899635894321148
def w38 : Nat := 11577242446809702570
def w39 : Nat := 1080880403494997760
def w40 : Nat := 18229719139968940280
def w41 : Nat := 18446537661876225092
def w42 : Nat := 18446650250148948650
def w43 : Nat := 3688579418595293040
def w44 : Nat := 18446742978492890880
def w45 : Nat := 71776849222369450
def w46 : Nat := 18446462603027742720
def w47 : Nat := 3452792929535052
def w48 : Nat := 14757320200119158920
def w49 : Nat := 1085090450698601476
def w50 : Nat := 4919131752989213764
def w51 : Nat := 75058848482372
def w52 : Nat := 57421771435671756
def w53 : Nat := 70932759299490040
def w54 : Nat := 18432388338792857480
def w55 : Nat := 14770831480040753400
def w56 : Nat := 18374967151472738116
def w57 : Nat := 14754017507706719424
def w58 : Nat := 14757394382794312704
def w59 : Nat := 876173328588
def w60 : Nat := 18442428082547632800
def w61 : Nat := 93802085766480
def w62 : Nat := 18229723503655714032
def w63 : Nat := 66991774617174186
def w64 : Nat := 17216886076613765802
def w65 : Nat := 3688729501932519408
def w66 : Nat := 52636550801588394
def w67 : Nat := 13527593556008217258
def w68 : Nat := 18445242875265067690
def w69 : Nat := 3602876266761420
def w70 : Nat := 49258851080274090
def w71 : Nat := 12299236757356915370
def w72 : Nat := 18229710309516177648
def w73 : Nat := 18432387754677305088
def w74 : Nat := 57421479377895560
def w75 : Nat := 18446650542206724846
def w76 : Nat := 292057776196
def w77 : Nat := 18389228770771053090
def w78 : Nat := 3472398939849781360
def w79 : Nat := 67555025218437360
def w80 : Nat := 18446743708637331370
def w81 : Nat := 14757394966909865096
def w82 : Nat := 14699973779589745732
def w83 : Nat := 1085086087011827724
def w84 : Nat := 18446463479201071308
def w85 : Nat := 18441958634032136106
def w86 : Nat := 18445899584354713584
def w87 : Nat := 14757170082422194176
def w88 : Nat := 18442465603381939392
def w89 : Nat := 4222176191250444
def w90 : Nat := 71776995251257548
def w91 : Nat := 225176545447116
def w92 : Nat := 18427603410216550314
def w93 : Nat := 18389322083230547712
def w94 : Nat := 18446687728033582272
def w95 : Nat := 18442240478376099840
def w96 : Nat := 281406257299440
def w97 : Nat := 18445843354642861260
def w98 : Nat := 14757395207428033728
def w99 : Nat := 3689348801857008432
def w100 : Nat := 3689292520605548544
def w101 : Nat := 71776119077928960
def w102 : Nat := 18446687779573189836
def w103 : Nat := 6148895926524396612
def w104 : Nat := 1085099281151364108
def w105 : Nat := 3377751260921868
def w106 : Nat := 3688504376926679856
def w107 : Nat := 18446744009285042160
def w108 : Nat := 4222124651642880
def w109 : Nat := 12321754755499010730
def w110 : Nat := 187647121205930
def w111 : Nat := 6148820867675914240
def w112 : Nat := 18432388630850633676
def w113 : Nat := 12288259087233755784
def w114 : Nat := 6124988953138320640
def w115 : Nat := 18424209174871142560
def w116 : Nat := 18397485201154441040
def w117 : Nat := 18446727516610621680
def w118 : Nat := 264913582878960
def w119 : Nat := 22518341739479120
def w120 : Nat := 71776462675312720
def w121 : Nat := 17289262675069488332
def w122 : Nat := 18446740762289765628
def w123 : Nat := 52982716575792
def w124 : Nat := 14771750482783227084
def w125 : Nat := 17339123139398922400
def w126 : Nat := 18422818335611355050
def w127 : Nat := 1085086035472220160
def w128 : Nat := 71777149870080240
def w129 : Nat := 14974412466062085324
def w130 : Nat := 6148909172203540560
def w131 : Nat := 12659524727630441130
def w132 : Nat := 6148913587429921876
def w133 : Nat := 71777201409687804
def w134 : Nat := 12659529142856822446
def w135 : Nat := 18433176980687932620
def w136 : Nat := 1085350949055099120
def w137 : Nat := 18398892576038322000
def w138 : Nat := 23925716623360080
def w139 : Nat := 18446550907555369040
def w140 : Nat := 12659337080509235200
def w141 : Nat := 17361376567555522560
def w142 : Nat := 17361588498421825728
def w143 : Nat := 18446743854666219468
def w144 : Nat := 18446463633819894000
def w145 : Nat := 18378908608601456640
def w146 : Nat := 18229670572478745804
def w147 : Nat := 18442520853841248000
def w148 : Nat := 18374967890207113200
def w149 : Nat := 18379188984066604800
def w150 : Nat := 16927600444109941482
def w151 : Nat := 13889313184910721216
def w152 : Nat := 12658122850304700330
def w153 : Nat := 18374910784321932288
def w154 : Nat := 18432294880304474760
def w155 : Nat := 18446742978240245760
def w156 : Nat := 18446744073456906480
def w157 : Nat := 281470681805040
def w158 : Nat := 71777214293606640
def w159 : Nat := 4294945450
def w160 : Nat := 71777214277878000
def w161 : Nat := 17361641481390850044
def w162 : Nat := 4291624908
def w163 : Nat := 93750546158916
def w164 : Nat := 18432388630598185152
def w165 : Nat := 18374967954379960560
def w166 : Nat := 4223219867320560
def w167 : Nat := 1085367505901383920
def w168 : Nat := 252448524
def w169 : Nat := 93750798606156
def w170 : Nat := 57421771687333836
def w171 : Nat := 17361553245582699192
def w172 : Nat := 18446744069414584320
def w173 : Nat := 18445805816628685480
def w174 : Nat := 71777214294393084
def w175 : Nat := 14757320200169687690
def w176 : Nat := 4503595332464880
def w177 : Nat := 71777141279949036
def w178 : Nat := 14757395259823292364
def w179 : Nat := 17361641481390063600
def w180 : Nat := 71777214545268720
def w181 : Nat := 14757395259017973708
def w182 : Nat := 17577817561837401072
def w183 : Nat := 71777214289412272
def w184 : Nat := 6144129543616877892
def w185 : Nat := 18446744072110514352
def w186 : Nat := 1598840652
def w187 : Nat := 18446556353573901636
def w188 : Nat := 18446744069414646000
def w189 : Nat := 4291563276
def w190 : Nat := 4279041804
def w191 : Nat := 71777218572648444
def w192 : Nat := 18442521884634185724
def w193 : Nat := 71777214546055164
def w194 : Nat := 18374966859415748364
def w195 : Nat := 67555025470885884
def w196 : Nat := 17348130476094714048
def w197 : Nat := 18446650104120060552
def w198 : Nat := 17361641481391042800
def w199 : Nat := 18374687579167457520
def w200 : Nat := 1095216660720
def w201 : Nat := 18442505391959961840
def w202 : Nat := 18432201129758315844
def w203 : Nat := 18446463698244206832
def w204 : Nat := 18445883091680293104
def w205 : Nat := 4281401136
def w206 : Nat := 18446744073692839680
def w207 : Nat := 4278255360
def w208 : Nat := 18446744073695985456
def w209 : Nat := 18446515585744318512
def w210 : Nat := 71776852695288490
def w211 : Nat := 18446744070223048752
def w212 : Nat := 4294967040
def w213 : Nat := 1084258154755919628
def w214 : Nat := 18374966859163299840
def w215 : Nat := 1085102592318504960
def w216 : Nat := 18446744069414584560
def w217 : Nat := 71777214290460864
def w218 : Nat := 18446744073453760704
def w219 : Nat := 18446479147241770764
def w220 : Nat := 4294905612
def w221 : Nat := 18374966855136768000
def w222 : Nat := 17361553176610775200
def w223 : Nat := 1085097073538173450
def w224 : Nat := 18446744069431296170
def w225 : Nat := 16711850
def w226 : Nat := 18374873400926579200
def w227 : Nat := 1084346390564069196
def w228 : Nat := 71777214293606560
def w229 : Nat := 18446744073456885920
def w230 : Nat := 281251638476748
def w231 : Nat := 71776849221386400
def w232 : Nat := 18374967224235520080
def w233 : Nat := 71776119076945920
def w234 : Nat := 18374873400927562250
def w235 : Nat := 18446462602775101440
def w236 : Nat := 18446650249896304800
def w237 : Nat := 252643850
def w238 : Nat := 18374967954631622640
def w239 : Nat := 18446744073708568560
def w240 : Nat := 18374966859415944970
def w241 : Nat := 18446744073456906240
def w242 : Nat := 18446744073709486080
def w243 : Nat := 18446744072850558156
def w244 : Nat := 18445634722311442188
def w245 : Nat := 4293984240
def w246 : Nat := 4222167601315850
def w247 : Nat := 18445880875477167852
def w248 : Nat := 4487081184194810
def w249 : Nat := 18446744073659022588
def w250 : Nat := 3689348814691381296
def w251 : Nat := 18446725308946902252
def w252 : Nat := 18442521880339415280
def w253 : Nat := 18446744069415567370
def w254 : Nat := 18446744069414649840
def w255 : Nat := 281470681808880
def w256 : Nat := 4278255600
def w257 : Nat := 18432295017743428264
def w258 : Nat := 18446744073692839920
def w259 : Nat := 264917861072880
def w260 : Nat := 71776853500562090
def w261 : Nat := 18442521541036015520
def w262 : Nat := 18446479160125689600
def w263 : Nat := 1085102592319488010
def w264 : Nat := 281474959998960
def w265 : Nat := 14757395255545037004
def w266 : Nat := 18389322302273683248
def w267 : Nat := 3689348814691577906
def w268 : Nat := 251662080
def w269 : Nat := 3674993371882992384
def w270 : Nat := 3675218767471768560
def w271 : Nat := 18446744073507238896
def w272 : Nat := 14771750701624246512
def w273 : Nat := 18432388630800301260
def w274 : Nat := 71776849474030250
def w275 : Nat := 13455272147882261178
def w276 : Nat := 17361641481340517628
def w277 : Nat := 14757395258765525184
def w278 : Nat := 57421771434885312
def w279 : Nat := 18432107379212160780
def w280 : Nat := 270428320888308
def w281 : Nat := 17723060866057041396
def w282 : Nat := 18374966857821102080
def w283 : Nat := 11578931322440163504
def w284 : Nat := 18432123923426184972
def w285 : Nat := 18446727310452191424
def w286 : Nat := 71777214277877952
def w287 : Nat := 18446744069414645952
def w288 : Nat := 1098613597362192432
def w289 : Nat := 18446744073706205376
def w290 : Nat := 71777214291247296
def w291 : Nat := 281470681804992
def w292 : Nat := 18432388626559070400
def w293 : Nat := 71777218572779760
def w294 : Nat := 12297829383904668330
def w295 : Nat := 17361641477096141040
def w296 : Nat := 4294901760
def w297 : Nat := 12321754755498683050
def w298 : Nat := 18446463698244403440
def w299 : Nat := 18374686483950796800
def w300 : Nat := 18422724877123300010
def w301 : Nat := 18084954904991541930
def w302 : Nat := 1084522862180368332
def w303 : Nat := 18441865175543753386
def w304 : Nat := 13775712468136176
def w305 : Nat := 18446744073709351152
def w306 : Nat := 14636694497194224
def w307 : Nat := 18432107379212156928
def w308 : Nat := 18446650250064734890
def w309 : Nat := 281251890921420
def w310 : Nat := 18432388630850629824
def w311 : Nat := 71777214546247920
def w312 : Nat := 12297829382557248170
def w313 : Nat := 252641280
def w314 : Nat := 18446742978492887040
def w315 : Nat := 18389322302022021168
def w316 : Nat := 18446463697991762160
def w317 : Nat := 67555025219223804
def w318 : Nat := 18446744073709547760
def w319 : Nat := 71777214294589680
def w320 : Nat := 18442521678474969024
def w321 : Nat := 18442521678223306944
def w322 : Nat := 17361588498673487808
def w323 : Nat := 6148633211964773716
def w324 : Nat := 18445618178097414144
def w325 : Nat := 281457796907004
def w326 : Nat := 18442521884381737200
def w327 : Nat := 71777214291247356
def w328 : Nat := 18442521880339476720
def w329 : Nat := 868294004923223244
def w330 : Nat := 18446463698193875196
def w331 : Nat := 67555025470099440
def w332 : Nat := 71777214495722748
def w333 : Nat := 13527612320703494842
def w334 : Nat := 12302614530092608186
def w335 : Nat := 14771750482783030476
def w336 : Nat := 14699974363706084556
def w337 : Nat := 18446744073524278516
def w338 : Nat := 13527612320535064752
def w339 : Nat := 18446744073457692924
def w340 : Nat := 14771526401454244080
def w341 : Nat := 14356319032049904
def w342 : Nat := 18446744073659019504
def w343 : Nat := 3689573991236825328
def w344 : Nat := 18446744073507434736
def w345 : Nat := 14757451552901886192
def w346 : Nat := 18446744073457889520
def w347 : Nat := 18446687779522661580
def w348 : Nat := 225176747560140
def w349 : Nat := 6148914691236451668
def w350 : Nat := 281470681808892
def w351 : Nat := 1085102592570953484
def w352 : Nat := 18446744069430313200
def w353 : Nat := 18379189048440585228
def w354 : Nat := 18442521884617670640
def w355 : Nat := 18446744069431099644
def w356 : Nat := 18446744069431296240
def w357 : Nat := 278159262022908
def w358 : Nat := 18388477864458649392
def w359 : Nat := 14974339614826793610
def w360 : Nat := 71777214281023536
def w361 : Nat := 18374966855942025216
def w362 : Nat := 3472936704
def w363 : Nat := 1030792151280
def w364 : Nat := 61680
def w365 : Nat := 18446479155831767040
def w366 : Nat := 17361640450346250240
def w367 : Nat := 18446744073709551360
def w368 : Nat := 18446744073708546720
def w369 : Nat := 65520
def w370 : Nat := 18432388837009063932
def w371 : Nat := 3674993578041422640
def w372 : Nat := 71776162027601930
def w373 : Nat := 4278193920
def w374 : Nat := 18446744072850570492
def w375 : Nat := 3689348813882929200
def w376 : Nat := 4294904330
def w377 : Nat := 18374966859414962160
def w378 : Nat := 18229705894289796332
def w379 : Nat := 18446744073708568480
def w380 : Nat := 983050
def w381 : Nat := 18446650245870715050
def w382 : Nat := 18446744073457889530
def w383 : Nat := 18446650250147965600
def w384 : Nat := 18446743708636348320
def w385 : Nat := 3473172729747943474
def w386 : Nat := 281470681808844
def w387 : Nat := 18446650250145606280
def w388 : Nat := 1085102592571150080
def w389 : Nat := 14974415777480888256
def w390 : Nat := 3435973836
def w391 : Nat := 202116108
def w392 : Nat := 18424507211241815984
def w393 : Nat := 18446744070845125956
def w394 : Nat := 18446744069667032844
def w395 : Nat := 18432388626811457292
def w396 : Nat := 18432388626571591872
def w397 : Nat := 264707424448704
def w398 : Nat := 16544214028044
def w399 : Nat := 18432372086636605632
def w400 : Nat := 4294963440
def w401 : Nat := 4042322160
def w402 : Nat := 15728880
def w403 : Nat := 12321755120570903290
def w404 : Nat := 23925738097868880
def w405 : Nat := 18446744073625336570
def w406 : Nat := 6148914691152302160
def w407 : Nat := 280375465148160
def w408 : Nat := 65484
def w409 : Nat := 18446462603027808204
def w410 : Nat := 264913582882812
def w411 : Nat := 1085155575035080752
def w412 : Nat := 4294770684
def w413 : Nat := 18446744070273381168
def w414 : Nat := 4294967280
def w415 : Nat := 14771750701826362620
def w416 : Nat := 14355442858721328
def w417 : Nat := 14699973487532755980
def w418 : Nat := 18445336677350834170
def w419 : Nat := 14757395259826438140
def w420 : Nat := 858796848
def w421 : Nat := 18446462603027808240
def w422 : Nat := 18446744073709355004
def w423 : Nat := 3689348814741713712
def w424 : Nat := 18446744073709551600
def w425 : Nat := 4919131753275479380
def w426 : Nat := 18446744072853703932
def w427 : Nat := 3689348813886062640
def w428 : Nat := 18389322302270537520
def w429 : Nat := 67555025202708720
def w430 : Nat := 18446479160123330316
def w431 : Nat := 17361641477111808240
def w432 : Nat := 3689348818164318000
def w433 : Nat := 18374966859430690800
def w434 : Nat := 17361641481391046640
def w435 : Nat := 18446744069417730096
def w436 : Nat := 17361657973812822000
def w437 : Nat := 3689573115063500592
def w438 : Nat := 14771750701826556144
def w439 : Nat := 93823560602948
def w440 : Nat := 18446744073692817920
def w441 : Nat := 17365863648739717370
def w442 : Nat := 18446744073706209228
def w443 : Nat := 18446650250132236800
def w444 : Nat := 18374966859431477244
def w445 : Nat := 16515324
def w446 : Nat := 205308026731194
def w447 : Nat := 18379189044211875840
def w448 : Nat := 4039176384
def w449 : Nat := 1098613597359046656
def w450 : Nat := 18446462603027804400
def w451 : Nat := 17361641477099225136
def w452 : Nat := 18446744073456894144
def w453 : Nat := 18374966859431673804
def w454 : Nat := 1085102528146640640
def w455 : Nat := 16711920
def w456 : Nat := 18374966859431673840
def w457 : Nat := 240
def w458 : Nat := 252645120
def w459 : Nat := 18432388630853779452
def w460 : Nat := 3674993371886138160
def w461 : Nat := 6148914691235403076
def w462 : Nat := 17361641481135255744
def w463 : Nat := 18446462603027742960
def w464 : Nat := 17361641481138401280
def w465 : Nat := 4244438268
def w466 : Nat := 4294954188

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
def s2_d_1 : List (List Nat) := [[w4,w19],[w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w1,w2],[w13,w4,w2],[w14,w4,w2],[w12,w4,w2]]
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

def s4_T : Nat := 170013480133067356
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[1,2,0],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(0,[(1,1,2),(0,3,0)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(1,0,2)]),(2,[(2,0,1)]),(1,[(1,0,2),(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,64,512]
def s4_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,1,3,19,5,6,14,18,20,9,21,7,22,23,24],[26,16,10,25,27,28,29,31,4,30,15,8,11,12,13,32],[33,34,35,36,37,38,17]]
def s4_d_2 : List (List Nat) := [[w21,w22,w17],[w23,w21,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [7]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w3,w17,w24,w25],[w26,w3,w17,w24],[w27,w11,w17,w24],[w11,w9,w17,w24],[w3,w28,w17,w24],[w21,w3,w17,w24],[w21,w17,w24,w29],[w21,w17,w24],[w30,w17,w24,w29],[w3,w22,w17,w29],[w23,w3,w17,w29],[w31,w2,w17,w24],[w32,w2,w17,w24],[w23,w33,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 12 [79668564357205]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 14 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w24,w25],[w26,w3,w4,w2,w24],[w27,w11,w4,w2,w24],[w11,w3,w17,w24],[w11,w3,w4,w24,w29],[w3,w4,w2,w28,w24],[w34,w3,w2,w17,w24],[w3,w4,w2,w35,w24],[w27,w3,w2,w17,w24],[w9,w3,w2,w17,w24],[w36,w3,w2,w17,w24],[w3,w17,w24,w29],[w3,w2,w22,w17,w24],[w3,w2,w17,w24,w37],[w23,w3,w2,w17,w24],[w33,w3,w2,w17,w24],[w21,w3,w4,w2,w24],[w21,w4,w2,w24,w29],[w21,w4,w2,w24],[w30,w4,w2,w24,w29],[w38,w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 72 [10835859169866220632,666564219095437746,5239009867041259697,12689936486459218779,14658033347792170681,6393512481572237744,23310]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w11,w3,w4,w2,w24],[w34,w3,w4,w2,w24],[w27,w3,w4,w2,w24],[w3,w2,w17,w24],[w3,w4,w2,w24,w29],[w39,w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 131 [2320623890553745696,1310594770750257438,3522556117746979596,10016422814765073586,13092212851872948740,7257176319967567367,13740729556871812699,8965570761687680204,1156211703659250316,2463472307826766187,16157720157253251500,48]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 6 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 19 [1202762994874974689,990031950]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 119347211219239336
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,128,256]
def s5_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [49120]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 282042230286975978
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,256,512]
def s6_QM : List Nat := [1,4,16,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [36832]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17451714848096318
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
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
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2016]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,3,2]]
def s8_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [801]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 790393795055717112
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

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
def s10_d_3 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 920196743382250
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (14757395258967641292,5,[2,0,3,4],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,7,[1,0,4,3],false),(6148914691236517205,6,[1,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(361700864190383365,5,[1,3,4],false),(23925738098196565,5,[1,2,4],false),(14757395258967641292,5,[2,0,3,4],false),(281470681808895,5,[1,2,0,3],false),(868082074056920076,4,[0,3,4],false),(225176545447116,4,[2,0,3],false),(16557098929935,4,[1,0,3],false),(3689348814741910323,4,[0,4,2,3],false),(17361641481138401520,4,[1,0,3,4],false),(14355442858917939,3,[0,4,2],false),(4222189076152335,3,[0,4,1],false),(264913582878960,3,[1,0,3],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(4,[(1,0,2)]),(3,[(1,0,2)]),(4,[(1,0,2),(2,3,1)]),(0,[(1,1,2)]),(0,[(2,0,1),(0,0,2)]),(4,[(3,0,2)]),(1,[(0,0,3)]),(8,[(1,0,1)]),(1,[(0,0,3),(1,4,1)]),(1,[(2,0,3)]),(4,[(2,0,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(2,4,3)]),(8,[(1,0,2)]),(0,[(1,1,2),(1,2,3),(3,0,3)]),(4,[(1,1,2)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,4,2)]),(4,[(0,0,2)]),(4,[(0,0,2),(1,3,1)]),(3,[(0,0,2),(3,3,1)]),(0,[(1,2,3)]),(3,[(1,0,2),(0,3,1)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,2,3)]),(4,[(0,0,1)]),(2,[(1,1,2)]),(4,[(1,0,1)]),(4,[(1,0,1),(0,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(0,[(1,2,3),(3,0,3)]),(4,[(0,1,2)]),(2,[(3,2,3)]),(3,[(0,1,2)]),(3,[(0,1,2),(1,3,0)]),(3,[(0,1,2),(3,3,0)]),(3,[(1,1,2),(0,3,0)]),(2,[(1,2,3),(2,4,1)]),(3,[(1,1,2),(2,3,0)]),(3,[(2,1,2)]),(4,[(3,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,10,14,16,17],[0,2,4,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,1024,16384,65536,131072]
def s11_QM : List Nat := [1,4,16,256,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 57 57 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[4,8,6,5,9,7,1,2,3,12,14,0,15,11,10,28],[13,20,33,57,59,60,61,69,36,16,67,73,58,25,66,71],[72,77,26,18,62,63,64,70,78,85,86,88,31,17,74,75],[76,79,80,81,89,92,102,38,22,65,68,82,30,83,84,87],[56,90,21,24,91,93,42,23,34,47,94,96,97,98,99,100],[101,109,111,116,118,120,40,44,45,43,48,95,103,104,105,106],[107,108,110,112,123,124,126,127,128,129,130,131,29,35,37,46],[49,50,51,52,53,54,19,27,32,113,114,115,117,119,39,121],[122,125,41,132,133,134,135,136,55,137,138,139]]
def s11_d_3 : List (List Nat) := [[w40,w24,w41,w42],[w43,w4,w42,w44],[w45,w43,w4,w46],[w47,w29,w42,w44],[w47,w45,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 5 = s11_d_3.length := rfl
def s11_d_4_0 : List (List Nat) := [[w48,w2,w24,w41,w42],[w49,w4,w24,w41,w42],[w50,w40,w24,w46,w42],[w51,w52,w45,w2,w46],[w51,w40,w24,w46,w42],[w53,w4,w24,w46,w42],[w4,w40,w24,w42,w44],[w4,w2,w54,w42,w44],[w43,w4,w24,w46,w42],[w48,w4,w29,w42,w44],[w45,w48,w4,w29,w46],[w4,w55,w24,w46,w42],[w45,w48,w4,w2,w44],[w4,w56,w29,w46,w42],[w4,w2,w56,w42,w44],[w51,w4,w29,w42,w44],[w51,w45,w4,w29,w46],[w51,w45,w4,w2,w44],[w57,w4,w29,w42,w44],[w58,w4,w29,w42,w44],[w59,w4,w29,w42,w44],[w4,w60,w29,w42,w44],[w61,w4,w29,w42,w44],[w45,w4,w60,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 5) (nx := s11_x_3) (decHints s11_P 21 [698562184768786059,9559817183104604955,187]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w61,w45,w4,w29,w46],[w47,w24,w29,w46,w42],[w4,w62,w24,w42,w44],[w63,w4,w64,w29,w46],[w4,w64,w29,w44],[w65,w3,w4,w44],[w66,w67,w4,w29,w46],[w4,w29,w68,w44],[w69,w3,w29,w44],[w70,w71,w4,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 5) (nx := s11_x_3) (decHints s11_P 3 [310187]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ s11_d_4_1)
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 s11_l_4_1)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 34 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := [[w50,w4,w2,w24,w41,w42],[w49,w50,w3,w4,w24,w46],[w4,w2,w24,w41,w42],[w49,w3,w4,w24,w46,w41],[w49,w3,w4,w24,w46],[w50,w48,w2,w24,w46,w42],[w50,w3,w72,w24,w46],[w50,w3,w2,w73,w46],[w3,w4,w40,w24,w46,w42],[w3,w4,w40,w24,w46],[w74,w4,w2,w24,w46,w42],[w4,w2,w24,w46,w42,w75],[w76,w4,w2,w24,w46,w42],[w4,w2,w24,w77,w46,w42],[w51,w52,w2,w24,w46,w42],[w52,w45,w4,w2,w46,w42],[w51,w48,w2,w24,w46,w42],[w48,w4,w40,w24,w46,w42],[w4,w40,w24,w46,w42],[w78,w48,w4,w24,w46,w42],[w4,w2,w24,w54,w46,w42],[w48,w4,w24,w29,w46,w42],[w79,w48,w4,w24,w46,w42],[w48,w4,w2,w24,w42,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 34) (nx := s11_x_4) (decHints s11_P 105 [1953182012338282161,13410606323571825899,11208169344659010238,1842501770112733525,15941579126901430673,13954555808092056123,13310013879878681010,14603426174952180667,4390354090102684330,915287064227413499]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w48,w4,w2,w24,w46,w80],[w45,w48,w4,w2,w24,w46],[w4,w2,w24,w56,w46,w42],[w51,w4,w2,w24,w41,w42],[w51,w18,w2,w24,w46,w42],[w51,w4,w24,w29,w46,w42],[w51,w79,w4,w24,w46,w42],[w51,w4,w2,w24,w42,w44],[w51,w4,w2,w24,w46,w80],[w51,w45,w4,w2,w24,w46],[w57,w4,w24,w29,w46,w42],[w4,w29,w46,w42,w44],[w4,w29,w42,w44],[w45,w4,w29,w46,w42],[w4,w24,w60,w29,w46,w42],[w61,w4,w24,w29,w46,w42],[w45,w4,w2,w46,w42,w44],[w58,w4,w2,w24,w42,w44],[w59,w4,w2,w24,w42,w44],[w45,w4,w2,w42,w44],[w81,w4,w2,w24,w46,w42],[w45,w4,w2,w46,w42,w80],[w82,w4,w2,w24,w46,w42],[w52,w83,w3,w4,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 34) (nx := s11_x_4) (decHints s11_P 123 [9694844498886836144,342749410061503723,4399078953551925275,613802659526952154,6650475570420090910,12023164371716496715,578853839495776892,5404475121072799880,7859045816093638671,7788360938235584653,7539030022630189585,432]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w83,w3,w4,w24,w46,w84],[w83,w3,w4,w24,w46],[w4,w64,w2,w24,w85,w46],[w63,w4,w64,w2,w24,w46],[w4,w64,w24,w29,w46],[w4,w64,w2,w24,w44],[w3,w4,w24,w86,w46],[w3,w4,w73,w29,w46],[w3,w4,w2,w73,w85,w46],[w3,w4,w73,w86,w46],[w65,w3,w4,w24,w46],[w3,w87,w4,w29,w44],[w3,w4,w24,w88,w46],[w89,w3,w4,w24,w46],[w89,w90,w3,w4,w24,w46],[w91,w3,w4,w29,w44],[w67,w4,w2,w24,w92,w46],[w66,w67,w4,w2,w24,w46],[w67,w4,w24,w29,w46],[w3,w4,w93,w29,w46],[w3,w4,w24,w29,w46,w94],[w3,w57,w24,w37,w46],[w3,w57,w4,w29,w46,w44],[w3,w58,w4,w29,w46,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 34) (nx := s11_x_4) (decHints s11_P 180 [5225037116977337611,2616249714899600532,16441282439209915570,4903088113112880307,12197103461186762507,5279384215727682788,10706380464563373308,4565428925635080420,12733265719799887027,801256810124522672,5447569348342616773,13061658862975104015,8577962292910770310,6461225077632357050,15391777736445548954,2537832261]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w59,w3,w4,w29,w46,w44],[w3,w4,w95,w29,w44],[w96,w3,w4,w29,w44],[w4,w24,w29,w68,w46],[w3,w24,w29,w97,w46],[w69,w3,w24,w29,w46],[w3,w98,w24,w29,w46],[w99,w3,w24,w29,w46],[w71,w4,w24,w29,w46],[w3,w4,w62,w24,w46,w44],[w3,w4,w62,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 34) (nx := s11_x_4) (decHints s11_P 98 [15317274553459108891,8379393211855297353,6580873620612668327,5024438241299022036,2181782450535155028,11037102795600993609,6533104114119383595,1089387900490021541,4297194608656692370,68]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ s11_d_5_1) ++ (s11_d_5_2 ++ s11_d_5_3))
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) (LevelN_append s11_l_5_2 s11_l_5_3))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 83 = s11_d_5.length := by decide +kernel
def s11_d_6_0 : List (List Nat) := [[w50,w3,w4,w2,w24,w46,w41],[w3,w4,w2,w24,w46,w41],[w51,w3,w4,w2,w24,w46],[w50,w4,w2,w24,w46,w42],[w50,w3,w87,w2,w24,w46],[w100,w50,w3,w2,w24,w46],[w3,w48,w4,w2,w24,w46,w42],[w3,w48,w4,w2,w24,w46],[w51,w3,w4,w2,w24,w46,w42],[w52,w4,w2,w24,w46,w42],[w48,w4,w2,w24,w46,w42],[w51,w4,w2,w24,w46,w42],[w4,w24,w29,w46,w42],[w4,w2,w24,w46,w42,w44],[w4,w2,w24,w42,w44],[w101,w4,w2,w24,w42],[w4,w2,w24,w46,w42,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 83) (nx := s11_x_5) (decHints s11_P 466 [2054595489297480465,1590721856364485393,3898817521869828406,12876001000756982070,4256384451509662384,13362377674458217233,12770816671306824563,2440984560537604371,9449415350154801547,7052777836523884552,7016855864596325174,14487546511536036241,7148931356009115931,7740299295629685590,15496776445579324177,1013897197742920590,14029751539435936059,7166275325728633779,13262874064192082230,18095764575581896723,342520962078264317,11878874591604530222,16223762527278893149,70036130868498627,12830483391804371185,5485033471385734924,15063767795820989457,12290589329632354553,5475334656393262155,1111837220451254504,1047652036620102223,2308886740349293057,1292570605375488580,6686406703439904,2238886121851129345,8953684516023304211,297006711325870020,2162297239412695072,136302066520687073,9223876803416657182,21968039338445450]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := [[w45,w4,w2,w24,w46,w42],[w52,w3,w4,w2,w24,w46,w84],[w3,w4,w2,w24,w46,w84],[w59,w3,w4,w2,w24,w46],[w52,w3,w2,w24,w46,w102],[w91,w52,w3,w2,w24,w46],[w3,w4,w64,w2,w24,w46],[w4,w64,w2,w24,w46],[w3,w4,w72,w24,w46],[w3,w4,w2,w24,w73,w46],[w3,w4,w2,w73,w46],[w3,w87,w4,w24,w29,w46],[w3,w87,w4,w2,w24,w44],[w103,w3,w4,w2,w24,w46],[w3,w4,w24,w29,w46,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 83) (nx := s11_x_5) (decHints s11_P 420 [2165062272705040891,17730391313500628486,296975826693451971,8303269581403766030,8205870102526108405,3101805799101543283,8318459961091762955,12732022920940239635,6168011826770523058,3826682205974503987,1257543475841406835,10453439341164995383,8140178391105200398,13189710749353713193,16224134623911966647,2982215487932603945,4476829138967224930,2182769524410820399,1519142313309229305,16289035101860144405,2492315136769628437,16465997258650907361,16303228612330995889,4580693792890517299,17601160662382450622,9664522182539142387,10698598091014321284,4931989923054241839,10440826466971176795,10458047670483452404,3679840187701469714,13128946405723348884,3896008518774338896,1959377228153336243,13050171137364963765,13211058041896852049,11033628550787716529,5]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := [[w104,w3,w4,w24,w46],[w90,w3,w4,w2,w24,w46],[w91,w3,w4,w24,w29,w46],[w91,w3,w4,w2,w24,w44],[w3,w67,w4,w2,w24,w46],[w67,w4,w2,w24,w46],[w3,w4,w2,w24,w93,w46],[w100,w3,w4,w24,w29,w46],[w3,w57,w4,w24,w29,w46],[w3,w4,w24,w29,w37,w46],[w105,w3,w4,w24,w29,w46],[w106,w3,w4,w24,w29,w46],[w3,w4,w29,w46,w44],[w3,w4,w24,w95,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 83) (nx := s11_x_5) (decHints s11_P 451 [3667497939680244197,6788016650712902430,817178439744971233,1671692608195589387,1247974160561019761,3110746652966163144,5307935009343624539,2961567689175553109,10439785352372097394,2493201960433431441,3702488988949304291,7360970225156968630,17604407246381602482,17679411565207645012,13144712857975317906,17777152364893123110,8134120298712356258,8455654918482253863,6580521529684194997,6143443860336325957,17946758725661489220,17606102222564436913,10748881691148372324,18090771367652947290,12752039861909393268,2113774707553777066,9630184928133685717,3144689400328403999,13065710717382541812,9642761143590410658,12994210478316107605,6581083648150196725,13021512569471545573,9225674457416044037,5425573062339379952,17603413109281606175,813475718997453554,5714522079997136500,10733292753651008648,8121128648202407753,12746579976682474356,239252549]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := [[w3,w4,w24,w29,w46,w107],[w96,w3,w4,w24,w29,w46],[w108,w3,w4,w24,w29,w46],[w3,w58,w4,w2,w24,w46,w44],[w3,w58,w4,w2,w24,w46],[w59,w3,w4,w2,w24,w46,w44],[w109,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 83) (nx := s11_x_5) (decHints s11_P 176 [12758559999002734863,17488932399133463730,16441308192164168900,6599279259875980720,3110655218421074807,18040087890241605467,1101203444189584131,13669714959272305909,1093056391238921037,2446628043976127557,3403341514723708751,12770820113770642285,795794883849925552,1014351665694827031,4265457619815162171,6945641470894400241,2171825865344687632,480]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 : List (List Nat) := ((s11_d_6_0 ++ s11_d_6_1) ++ (s11_d_6_2 ++ s11_d_6_3))
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) (LevelN_append s11_l_6_2 s11_l_6_3))
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 53 = s11_d_6.length := by decide +kernel
def s11_d_7_0 : List (List Nat) := [[w3,w4,w1,w2,w24,w46],[w50,w3,w4,w2,w24,w46],[w3,w4,w2,w24,w46,w42],[w4,w2,w24,w46,w42],[w110,w4,w2,w24,w46],[w111,w3,w4,w2,w24,w46],[w3,w4,w2,w24,w112,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 53) (nx := s11_x_6) (decHints s11_P 299 [16734920460816757734,12891566585836420611,9453352701664298752,829196926519142408,14461646839893504744,6948600188505797553,13480364668705221422,16581696272646914835,7498044840747263504,16728166023392288782,17091649508322975233,12747451245783429531,1035835671128705152,18095764585084128280,9547785746048884689,6638390289948511362,2200219798648717504,2163108844284223968,828982439881262630,71608091468149480,613019642807979618,436292819156337896,3347052422555894046,796627730496164323,3616644588685962835,209166]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := [[w52,w3,w4,w2,w24,w46],[w3,w87,w4,w2,w24,w46],[w3,w4,w2,w24,w46,w102],[w91,w3,w4,w2,w24,w46],[w100,w3,w4,w2,w24,w46],[w3,w4,w24,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 53) (nx := s11_x_6) (decHints s11_P 355 [2097845443531825248,6723066598429891899,4323489142485904443,3534889263433994464,16651247443470897628,1307774698569672225,8140178623093740307,16285284679624515113,2526274140388765873,16362443119727441694,4477780810588687904,2441428070623666940,16375355842576458209,6146905578154419025,3509160845456237837,3977260292258335502,12745575284423472910,13100142356010509849,3679690971845367568,2990657099153788241,15065406951036101089,15389077919051751990,3904939379124408988,12818201244519604467,16357904471995331888,16623320158553912176,1031358765336837665,578844624248931810,2445770288227994376,142161415711617823,3439921586582785547,53420785]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := [[w3,w4,w2,w24,w46,w44],[w101,w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 53) (nx := s11_x_6) (decHints s11_P 121 [3316000354417407456,8176036295634980358,5977454466371142158,2269171492195807025,5601827799267679861,1041025459973511947,1019609981989691488,8120238901431444259,6638552272175373938,16654626027953066464,992689462819]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := (s11_d_7_0 ++ (s11_d_7_1 ++ s11_d_7_2))
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append s11_l_7_0 (LevelN_append s11_l_7_1 s11_l_7_2))
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 15 = s11_d_7.length := rfl
def s11_d_8 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 15) (nx := s11_x_7) (decHints s11_P 35 [13147702888259938486,14611680551249865401,14630800999912893819,328510950923]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 3997755560047600
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,12,13,17,18,19],[0,1,2,3,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,4096,8192,131072,262144,524288]
def s12_QM : List Nat := [1,2,4,8,1024,2048,16384,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_7 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [135136]) s12_cfg (LevelN_nil true s12_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 272471935047697352
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,256,512]
def s13_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [53216]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12442509728149187756
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128]
def s14_QM : List Nat := [1,2,16,64]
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

def s15_T : Nat := 772379121664133816
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,128,512,2048]
def s15_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s15_d_3 : List (List Nat) := [[w113,w2,w24,w112],[w79,w3,w2,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w3,w2,w24,w112],[w3,w4,w2,w24,w29],[w79,w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 9 [13173409090]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 11 [10751085182327264]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 781386458359925464
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,64,128,512,2048]
def s16_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [45024]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 3371961645005512
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,6,[1,0,4,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(3689348814741910323,6,[0,3,2,4],false),(1085102592571150095,6,[0,1,4,3],false),(71777214294589695,6,[1,0,4,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,12,13,14,15,16,17,19],[0,1,2,4,5,8,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,65536,131072,524288]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_7 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 14 [16306992458181387232,7733]) s17_cfg (LevelN_nil true s17_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 2170205185142300190
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16]
def s18_QM : List Nat := [1,32,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,1,2,5]]
def s18_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w3,w1,w2],[w1,w2],[w13,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 3 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 3) (nx := s18_x_2) (decHints s18_P 5 [274960]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 287671815721845758
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s19_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2272]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 215050163612025596
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,512]
def s20_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2272]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 193094780416033454
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,128,512]
def s21_QM : List Nat := [1,16,64,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12609145457021333244
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,256,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,3,1]]
def s22_d_3 : List (List Nat) := [[w114,w4,w2,w24],[w3,w2,w17,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 4 [12816]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 3021423594093560
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (281470681808895,5,[0,2,3,1],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[0,2,3,1],false),(2459565876494606882,4,[2,3,4],false),(723401728380766730,4,[1,3,4],false),(47851476196393130,4,[1,2,4],false),(217020518514230019,4,[0,3,4],false),(14355442858917939,4,[0,2,4],false),(93823560602965,3,[2,3,1],false),(57421771435671756,3,[0,2,4],false),(16557098929935,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(1,1,3)]),(1,[(1,1,2),(1,0,3)]),(5,[(1,1,2)]),(0,[(1,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,15,17,19],[0,1,2,10,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,256,512,2048,4096,8192,32768,131072,524288]
def s23_QM : List Nat := [1,2,4,1024,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 18 18 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[5,4,0,2,3,9,1,8,7,10,6,16,18,19,12,17],[11,14,20,21,15,13,22]]
def s23_d_4 : List (List Nat) := [[w96,w3,w24,w29,w102],[w96,w3,w4,w29,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w3,w24,w29,w46,w102],[w3,w4,w29,w46,w44],[w3,w4,w24,w29,w46,w107],[w96,w3,w4,w24,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 31 [12950541311948339611,3101666848434114992,47395528970530]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 4 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w110,w3,w4,w2,w24,w46],[w3,w2,w24,w46,w102],[w91,w3,w2,w24,w46],[w3,w4,w24,w29,w46],[w3,w4,w2,w24,w46,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 4) (nx := s23_x_5) (decHints s23_P 136 [16579844971984864096,6603832862919652992,13165497538350267034,16437577769216994129,16543218830317776433,9731742308361526784,6438266554420791175,1014067552191074745,29105657823853323,12847398726172099395,4564454932]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 5 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 5) (nx := s23_x_6) (decHints s23_P 35 [7040822171616306275,2628750557052154338,118938806450]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 1080317444951510782
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s24_QM : List Nat := [1,256,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 792082670686178046
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s25_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 49536211478379756
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,6,[2,0,4,3],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (1085102592571150095,3,[1,4,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[2,0,4,3],false),(1229782938247303441,5,[2,3,4],false),(71777214294589695,5,[0,1,4,2],false),(12297829382473034410,4,[1,2,4,3],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,3,[1,4,3],false),(2459565876494606882,3,[2,4,3],false),(361700864190383365,3,[1,4,3],false),(723401728380766730,3,[1,4,3],false),(23925738098196565,3,[1,4,2],false),(3472328296227680304,3,[0,3,4],false),(14355442858917939,3,[0,4,2],false)]
set_option maxRecDepth 16384 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(2,0,1),(1,4,3)]),(3,[(3,0,3)]),(1,[(2,0,1),(2,0,2)]),(0,[(3,1,3)]),(1,[(2,0,2)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(3,[(1,1,2)]),(1,[(1,1,3),(0,4,0)]),(1,[(1,1,3),(2,2,3)]),(1,[(0,0,2)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,4,2)]),(1,[(2,0,3),(3,4,2)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(3,1,3),(1,4,0)]),(0,[(1,2,3)]),(0,[(3,2,3),(1,4,0)]),(0,[(3,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,4,8,9,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s26_QM : List Nat := [1,2,16,256,512,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 33 33 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[5,2,0,3,1,4,6,8,11,20,9,10,13,7,38,39],[33,35,14,37,42,43,48,19,34,36,40,41,45,46,47,49],[50,51,52,53,58,59,23,81,15,12,44,54,55,56,57,60],[17,63,66,68,69,24,18,16,22,61,62,64,65,67,28,72],[27,77,32,21,25,26,29,31,70,71,73,74,75,76,78,79],[80,30,82,83]]
def s26_d_3 : List (List Nat) := [[w4,w24,w115,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4_0 : List (List Nat) := [[w2,w24,w116,w46,w102],[w4,w24,w116,w46,w117],[w118,w4,w24,w116,w46],[w4,w2,w116,w46,w44],[w119,w2,w24,w46,w102],[w119,w4,w24,w46,w117],[w119,w101,w4,w2,w46],[w120,w12,w4,w2,w46],[w12,w121,w2,w24,w46],[w12,w24,w46,w102,w117],[w118,w12,w24,w46,w102],[w12,w24,w46,w102,w122],[w123,w12,w24,w46,w102],[w12,w124,w2,w24,w46],[w125,w2,w24,w46,w102],[w101,w2,w126,w46,w102],[w90,w2,w126,w46,w102],[w127,w4,w125,w24,w46],[w101,w4,w125,w2,w46],[w128,w4,w2,w126,w46],[w129,w2,w24,w126,w46],[w101,w124,w2,w126,w46],[w30,w2,w24,w46,w102],[w3,w2,w24,w95,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 5 [24675671131]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w96,w3,w2,w24,w102],[w130,w2,w24,w46,w102],[w128,w3,w2,w46,w102],[w131,w2,w24,w46,w102],[w132,w2,w24,w46,w102],[w133,w3,w2,w46,w102],[w134,w2,w24,w46,w102],[w3,w2,w24,w97,w46],[w3,w2,w24,w135,w46],[w136,w3,w4,w24,w46],[w4,w2,w24,w137,w46],[w138,w128,w4,w2,w46],[w70,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 0 []) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := (s26_d_4_0 ++ s26_d_4_1)
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append s26_l_4_0 s26_l_4_1)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 37 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w12,w4,w2,w24,w116,w46],[w4,w2,w24,w116,w46],[w119,w4,w2,w24,w46],[w12,w4,w2,w24,w46,w139],[w12,w140,w4,w2,w24,w46],[w12,w2,w24,w46,w102],[w12,w4,w24,w46,w117],[w118,w12,w4,w24,w46],[w12,w4,w2,w24,w46,w44],[w101,w12,w4,w2,w24,w46],[w2,w24,w126,w46,w102],[w4,w125,w2,w24,w46],[w4,w2,w24,w126,w46,w117],[w127,w4,w2,w24,w126,w46],[w101,w4,w2,w126,w46],[w3,w2,w24,w29,w46,w102],[w79,w3,w2,w24,w46,w102],[w3,w141,w2,w24,w46,w102],[w3,w2,w24,w46,w102,w117],[w118,w3,w2,w24,w46,w102],[w127,w3,w2,w24,w46,w102],[w3,w142,w2,w24,w46,w102],[w3,w2,w24,w46,w102,w122],[w123,w3,w2,w24,w46,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 37) (nx := s26_x_4) (decHints s26_P 146 [13669030020124893621,13126615596554696022,13236649176057754296,13382646064916467919,11172537587272372170,7710283242592536584,5431361829765558502,7354743898181307196,13098262884500639548,13049396573425088192,14833646825773258176,12771413721149912246,13928977980329139080,8028495828295627]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w104,w3,w2,w24,w46,w102],[w3,w2,w24,w46,w102,w44],[w101,w3,w2,w24,w46,w102],[w3,w2,w24,w46,w102,w143],[w90,w3,w2,w24,w46,w102],[w30,w4,w2,w24,w46],[w118,w3,w4,w24,w29,w46],[w3,w4,w2,w24,w95,w46],[w96,w3,w4,w2,w24,w46],[w3,w4,w2,w24,w46,w144],[w3,w4,w2,w24,w145,w46],[w79,w3,w4,w24,w46,w117],[w79,w101,w3,w4,w2,w46],[w3,w2,w146,w24,w46],[w3,w4,w2,w24,w147,w46],[w3,w4,w141,w24,w46,w117],[w130,w4,w2,w24,w46],[w128,w3,w4,w2,w24,w46],[w128,w3,w4,w2,w46],[w3,w4,w2,w24,w148,w46],[w118,w127,w3,w4,w24,w46],[w131,w4,w2,w24,w46],[w3,w129,w2,w24,w46],[w3,w4,w2,w24,w149,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 37) (nx := s26_x_4) (decHints s26_P 81 [5886808133526798701,3260623353080304304,17586822972725076947,8378848583129215904,8958270559184953981,9054676169197155087,721337707331932714,160066238656]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w101,w3,w4,w2,w46,w44],[w101,w3,w124,w2,w24,w46],[w3,w124,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 37) (nx := s26_x_4) (decHints s26_P 9 [1206794744433986]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ (s26_d_5_1 ++ s26_d_5_2))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 (LevelN_append s26_l_5_1 s26_l_5_2))
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 51 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w12,w4,w2,w24,w46],[w4,w2,w24,w126,w46],[w3,w2,w24,w46,w102],[w3,w4,w2,w24,w29,w46],[w79,w3,w4,w2,w24,w46],[w3,w4,w141,w2,w24,w46],[w3,w4,w2,w24,w46,w117],[w118,w3,w4,w2,w24,w46],[w127,w3,w4,w2,w24,w46],[w3,w4,w2,w24,w46,w44],[w101,w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 51) (nx := s26_x_5) (decHints s26_P 352 [8893304924181242337,436307902975401653,8866597073798759942,18204080818525823387,16361052747743259477,1241636790189732802,14323075521323786667,14527649031662917831,158470473340505498,10067867645233877586,17294086687312195635,8850741728217554960,3703683990892512052,15238161543306987437,15057710895056889129,1096481123677795444,5832408306518197118,17316993687094412464,4679395079415688432,8151233984516338144,2446430170983322912,6736394362830585911,5989594153816717165,3459960800179929632,14415128229499307295,2535744428282273928,8105305863869809957,4779765323413589552,523767531601442591,3967560706116799600,14095489181585978172,828]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 11 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 11) (nx := s26_x_6) (decHints s26_P 25 [13250801961800152802,18107631841676824134,2872685324]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 1880844493789993498
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16]
def s27_QM : List Nat := [1,4,32,64,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[w3,w6],[w150,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w3,w1,w2],[w50,w3,w2],[w3,w151,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 7378697629483820646
def s28_R : List Nat := [0,1]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,4]
def s28_QM : List Nat := [1,8]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 3 2 2 4 5 15 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_1 : LevelN true s28_T 1 s28_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 2 := lowSearch s28_B s28_l_1 (by decide +kernel)

def s29_T : Nat := 241509215155913562
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (71777214294589695,2,[0,2],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(71777214294589695,2,[0,2],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(1,0,2)]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,64,256,512]
def s29_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,6,5,2,4,9,10,11,3,7,8]]
def s29_d_3 : List (List Nat) := [[w4,w2,w126,w29],[w39,w4,w2,w126],[w152,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 3 [1322]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 3 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w4,w2,w24,w126],[w3,w4,w2,w24,w29],[w39,w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 3) (nx := s29_x_3) (decHints s29_P 22 [819663254588642083,121702465]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 15 [8738638321554581472,137]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 4279221946889198
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,8,9,12,13,16,17,18,19],[0,4,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,64,128,256,512,4096,8192,65536,131072,262144,524288]
def s30_QM : List Nat := [1,16,1024,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [143328]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 16918030148870662856
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s31_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 211109453807616750
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,32,64,128,512]
def s32_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 2870816270856958
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,5,[0,1,4,3],false),(6148914691236517205,4,[2,1,3,4],false),(12297829382473034410,4,[3,4,2,1],true),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[0,2,1,3],false),(93823560602965,3,[2,1,3],false),(14355442858917939,3,[0,2,4],false),(16557098929935,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,17,19],[0,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,512,4096,8192,131072,524288]
def s33_QM : List Nat := [1,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 9 9 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,3,1,2,4,5,10,9,8,6,11,12,7]]
def s33_d_4 : List (List Nat) := [[w90,w3,w4,w2,w46],[w3,w2,w24,w102,w44],[w3,w2,w153,w46,w102],[w90,w3,w2,w46,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 4 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w3,w4,w2,w24,w46,w102],[w3,w2,w24,w46,w102],[w91,w3,w2,w24,w46],[w3,w4,w2,w24,w46,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 4) (nx := s33_x_4) (decHints s33_P 15 [10976645631944787777,6]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 4 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 4) (nx := s33_x_5) (decHints s33_P 32 [226063040131379762,6774998678539186462,344244]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 67272382010556384
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s34_B s9_B s9_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,1,2,3,4,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608]
def s34_QM : List Nat := [1,2,4,8,16,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2784]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 1076376735147101936
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s35_B s2_B s2_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,64,128,512,1024,2048]
def s35_QM : List Nat := [1,2,4,8,256,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2784]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 283168147373949934
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s36_B s27_B s27_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,32,64,128,256,512]
def s36_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w3,w4,w2,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [1504]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def stop_T : Nat := 4222945241860792
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,4,1,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,4,5,2,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,8,[0,1,4,3,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,5,2,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[0,5,1,4,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1229782938247303441,7,[4,5,2,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,5,4,3,2],false) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,5,4,3,2],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16711935,6,[1,0,2,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1431655765,6,[4,1,3,2],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925738098196565,6,[5,1,4,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,4,3,2],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (286331153,5,[3,4,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (5570645,5,[1,4,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592571150095,6,[0,4,1,5,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1095216660735,5,[0,5,2,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16557098929935,5,[0,1,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,3,5,2],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (225176545447116,5,[0,5,2,3],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (56294136361779,5,[0,2,5,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (217020518514230019,5,[0,4,5,3],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2863311530,5,[1,3,4,2],false) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,3,5,2],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (187647121205930,5,[1,2,5,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (361695345157406720,4,[1,3,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (11038065953290,4,[1,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3689292520605548544,4,[3,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (723390690314813440,4,[1,3,5],false) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (572662306,4,[3,4,2],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (43690,4,[1,2,3],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3311419785987,4,[0,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (13107,4,[0,2,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (2459528347070365696,4,[3,5,2],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1229764173535182848,4,[3,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (37529424241186,4,[2,5,3],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (72340172838076673,4,[4,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,5,3,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3435973836,4,[0,4,3,2],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (57421771435671756,4,[0,5,4,2],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (868082074056920076,4,[0,4,5,3],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (93823560602965,4,[5,2,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (47851476196393130,4,[1,5,2,4],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,5,4],true) := mkSlice (w := 3) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (365072220245,3,[5,2,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (255,3,[0,2,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (13245679143948,3,[0,5,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (9570295239278626,3,[5,2,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (289360691352306692,3,[4,5,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (4785147619639313,3,[5,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[5,4,1,3,2],false),(3689348814741910323,8,[0,4,5,2,3],false),(4294967295,8,[0,1,4,3,2],false),(281470681808895,8,[0,1,5,2,3],false),(71777214294589695,8,[0,5,1,4,2],false),(1229782938247303441,7,[4,5,2,3],false),(12297829382473034410,7,[1,5,4,3,2],false),(14757395258967641292,7,[0,5,4,3,2],false),(16711935,6,[1,0,2,4],false),(1431655765,6,[4,1,3,2],false),(858993459,6,[0,3,4,2],false),(23925738098196565,6,[5,1,4,2],false),(2459565876494606882,6,[5,4,3,2],false),(65535,6,[0,1,2,3],false),(286331153,5,[3,4,2],false),(5570645,5,[1,4,2],false),(1085102592571150095,6,[0,4,1,5,3],false),(1095216660735,5,[0,5,2,1],false),(16557098929935,5,[0,1,5,3],false),(6148820867675914240,5,[1,3,5,2],false),(225176545447116,5,[0,5,2,3],false),(56294136361779,5,[0,2,5,3],false),(217020518514230019,5,[0,4,5,3],false),(2863311530,5,[1,3,4,2],false),(12297641735351828480,5,[1,3,5,2],false),(187647121205930,5,[1,2,5,3],false),(361700864190383365,5,[4,1,5,3],false),(361695345157406720,4,[1,3,5],false),(11038065953290,4,[1,3,5],false),(3689292520605548544,4,[3,5,2],false),(723390690314813440,4,[1,3,5],false),(572662306,4,[3,4,2],false),(43690,4,[1,2,3],false),(3311419785987,4,[0,5,3],false),(13107,4,[0,2,3],false),(2459528347070365696,4,[3,5,2],false),(1229764173535182848,4,[3,5,2],false),(37529424241186,4,[2,5,3],false),(72340172838076673,4,[4,5,3],false),(4919131752989213764,4,[4,5,3,2],false),(3435973836,4,[0,4,3,2],false),(57421771435671756,4,[0,5,4,2],false),(868082074056920076,4,[0,4,5,3],false),(93823560602965,4,[5,2,1,3],false),(47851476196393130,4,[1,5,2,4],false),(9838263505978427528,4,[2,3,5,4],true),(365072220245,3,[5,2,1],false),(255,3,[0,2,1],false),(13369548,3,[0,4,2],false),(13245679143948,3,[0,5,3],false),(11141290,3,[1,2,4],false),(9570295239278626,3,[5,2,4],false),(289360691352306692,3,[4,5,3],false),(4785147619639313,3,[5,2,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(0,[(1,0,3)]),(4,[(1,0,3)]),(20,[(1,1,3)]),(0,[(3,0,3)]),(20,[(3,1,3)]),(33,[(1,1,2)]),(4,[(1,2,4),(1,0,3)]),(33,[(3,1,2)]),(19,[(1,1,2)]),(4,[(3,2,4),(1,0,3)]),(5,[(1,2,3),(1,4,1)]),(5,[(1,1,3),(1,4,2)]),(5,[(1,1,2),(1,4,3)]),(27,[(1,1,2)]),(19,[(2,1,2)]),(27,[(2,1,2)]),(0,[(3,2,4),(1,5,0)]),(1,[(1,2,3)]),(4,[(3,2,4),(1,5,1)]),(5,[(1,1,2)]),(0,[(1,2,3),(2,5,4)]),(5,[(3,2,3)]),(27,[(1,0,1)]),(0,[(1,2,3)]),(4,[(1,0,3),(3,3,4)]),(3,[(1,1,4)]),(0,[(3,1,4),(1,0,3)]),(4,[(3,3,4)]),(8,[(2,2,3)]),(0,[(3,1,4)]),(0,[(1,2,3),(0,5,1)]),(4,[(1,0,3),(0,5,2)]),(12,[(3,1,3),(1,2,3)]),(3,[(1,2,3)]),(4,[(1,1,4)]),(8,[(1,1,3),(0,4,0)]),(4,[(1,0,3),(1,1,4)]),(5,[(1,1,2),(2,4,3)]),(0,[(1,0,4),(2,5,3)]),(3,[(1,2,3),(2,5,4)]),(10,[(3,1,3)]),(13,[(2,2,3)]),(0,[(1,0,4)]),(12,[(1,0,3)]),(0,[(1,2,3),(2,5,0)]),(5,[(0,0,3),(1,0,3),(1,1,2)]),(45,[(1,1,3),(1,0,2)]),(0,[(1,2,3),(1,0,4)]),(12,[(1,2,3),(1,0,3)]),(45,[(1,0,2)]),(29,[(1,1,2)]),(0,[(2,0,4)]),(0,[(1,1,3)]),(45,[(1,1,3)]),(0,[(1,0,1)]),(0,[(3,3,4),(1,2,3)]),(27,[(3,1,2),(1,0,1)]),(2,[(1,1,3),(0,5,4)]),(4,[(0,2,4)]),(8,[(0,0,2)]),(2,[(1,1,3),(2,5,4)]),(4,[(2,2,4)]),(8,[(2,0,2)]),(8,[(1,1,3),(2,2,3)]),(0,[(3,1,4),(1,2,3)]),(4,[(1,0,3),(1,1,4),(3,3,4)]),(13,[(1,1,3)]),(13,[(2,2,3),(1,1,3)]),(3,[(1,1,4),(1,2,3)]),(0,[(2,1,3),(1,2,3)]),(14,[(3,1,2),(0,0,1)]),(4,[(2,2,3),(2,5,0)]),(27,[(3,1,2)]),(30,[(3,1,2)]),(4,[(1,1,4),(2,5,3)]),(17,[(1,1,2)]),(28,[(0,1,2),(1,0,1)]),(3,[(2,0,4),(1,1,4),(1,2,3)]),(27,[(1,0,1),(1,1,2)]),(27,[(1,0,1),(2,3,2)]),(0,[(1,2,3),(1,1,3)]),(13,[(1,1,3),(2,0,3)]),(3,[(2,0,4),(1,1,4)]),(3,[(2,1,4)]),(29,[(1,0,1)]),(5,[(1,2,3),(1,1,2)]),(27,[(2,0,1)]),(29,[(1,0,2)]),(35,[(1,0,2)]),(1,[(1,3,4),(1,0,1)]),(0,[(1,3,4),(1,0,2)]),(5,[(1,2,3)]),(12,[(1,2,3)]),(0,[(1,3,4)]),(3,[(1,3,4)]),(0,[(3,1,4),(1,3,4)]),(4,[(1,3,4),(2,5,3)]),(3,[(1,3,4),(1,2,3)]),(29,[(1,0,2),(1,1,2)]),(4,[(3,3,4),(1,1,4)]),(0,[(1,3,4),(1,0,4)]),(1,[(1,3,4),(2,5,1)]),(0,[(3,1,4),(1,5,0)]),(13,[(1,2,3)]),(28,[(0,1,2)]),(27,[(1,0,2)]),(27,[(1,0,2),(2,3,1)]),(0,[(2,1,3)]),(3,[(2,0,4)]),(0,[(1,0,4),(1,5,3)]),(3,[(1,2,3),(1,5,4)]),(5,[(1,2,3),(1,1,3)]),(5,[(1,2,3),(2,4,1)]),(0,[(3,3,4)]),(0,[(3,1,4),(1,5,3)]),(11,[(3,2,3)]),(43,[(1,0,1)]),(9,[(3,0,3)]),(0,[(1,0,4),(3,0,3)]),(27,[(2,1,2),(1,0,2)]),(28,[(2,1,2)]),(5,[(1,1,2),(2,4,0)]),(3,[(0,0,4)]),(8,[(2,0,3),(1,1,3)]),(4,[(1,2,4)]),(7,[(1,3,4)]),(4,[(1,2,4),(1,1,4)]),(7,[(1,1,4),(1,3,4)]),(7,[(1,1,3)]),(35,[(1,0,1)]),(4,[(1,2,4),(1,3,4)]),(4,[(3,3,4),(1,2,4)]),(7,[(1,1,4)]),(7,[(3,1,3),(1,1,4)]),(7,[(1,1,4),(2,5,3)]),(7,[(2,1,4)]),(7,[(3,1,3)]),(4,[(1,2,4),(2,5,3)]),(4,[(3,2,4),(1,5,0)]),(4,[(3,2,4),(1,3,4)]),(4,[(3,3,4),(3,2,4)]),(4,[(3,2,4),(1,1,4)]),(14,[(1,0,2)]),(4,[(3,2,4)]),(4,[(3,2,4),(1,5,3)]),(4,[(1,1,4),(0,2,4)]),(4,[(3,0,2)]),(4,[(3,0,2),(1,1,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(1,0,4)]),(4,[(0,2,4),(1,5,1)]),(4,[(2,2,4),(1,1,4)]),(1,[(1,2,4),(3,3,4)]),(5,[(3,2,3),(1,1,3)]),(4,[(1,3,4)]),(35,[(2,0,1)]),(4,[(3,3,4),(1,5,1)]),(35,[(1,1,2)]),(7,[(1,1,2)]),(1,[(1,2,3),(3,5,4)]),(5,[(1,1,2),(3,4,3)]),(4,[(2,2,3)]),(28,[(1,0,1)]),(15,[(1,0,2)]),(32,[(1,0,2)]),(4,[(3,0,2),(1,5,3)]),(8,[(2,0,1),(1,4,3)]),(8,[(2,0,1),(2,0,2)]),(4,[(1,1,4),(3,5,2)]),(30,[(1,0,1),(2,3,2)]),(4,[(2,2,4),(3,0,2)]),(4,[(2,2,4),(3,0,2),(1,1,4)]),(30,[(1,0,1)]),(30,[(1,0,1),(1,1,2)]),(4,[(3,0,2),(1,3,4)]),(5,[(2,1,2),(1,0,2)]),(8,[(1,2,3)]),(0,[(1,2,3),(1,1,4)]),(4,[(3,0,2),(3,3,4)]),(52,[(2,1,2)]),(30,[(3,1,2),(1,0,1)]),(24,[(1,1,2)]),(0,[(3,3,4),(1,0,4),(1,2,3)]),(15,[(0,0,2),(1,3,1)]),(15,[(0,0,2)]),(14,[(0,0,2)]),(4,[(0,2,4),(1,5,3)]),(28,[(1,1,2)]),(0,[(1,2,3),(0,5,4)]),(4,[(2,2,4),(1,5,3)]),(15,[(2,0,2)]),(4,[(1,3,4),(1,1,4)]),(0,[(2,0,4),(1,1,4),(1,2,3)]),(0,[(1,1,4),(1,0,3),(1,2,3)]),(15,[(1,1,2),(0,3,0)]),(15,[(3,1,2)]),(4,[(2,2,3),(3,3,4)]),(8,[(2,0,3)]),(4,[(2,2,3),(1,1,4)]),(15,[(1,1,2)]),(4,[(1,2,3),(1,1,4)]),(4,[(1,2,3)]),(4,[(1,2,4),(2,5,0)]),(27,[(3,0,1)]),(27,[(3,0,2)]),(14,[(3,0,2),(1,0,2)]),(35,[(1,0,2),(1,1,2)]),(8,[(2,2,3),(1,2,3)]),(27,[(2,1,2),(1,3,0)]),(10,[(2,1,3)]),(0,[(3,0,4),(1,5,1)]),(0,[(3,0,4)]),(14,[(2,0,1)]),(15,[(2,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,7,9,11,18,24,25,26,32,34,36,39,48,49],[0,1,2,6,8,10,13,15,16,17,23,38,41,43,52,53])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,128,512,2048,262144,16777216,33554432,67108864,4294967296,17179869184,68719476736,549755813888,281474976710656,562949953421312]
def stop_QM : List Nat := [1,2,4,64,256,1024,8192,32768,65536,131072,8388608,274877906944,2199023255552,8796093022208,4503599627370496,9007199254740992]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 268 268 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,15,13,18,22,27,33,10,14,16,17,20,19,42,7,49],[2,9,5,4,34,11,29,12,59,35,23,3,1,76,51,31],[6,40,82,38,48,28,26,46,67,62,88,56,0,117,186,47],[21,61,24,32,157,52,188,90,120,41,39,43,126,110,129,36],[210,182,78,81,181,139,69,58,91,151,93,55,208,71,73,230],[111,44,114,97,30,128,116,164,179,95,145,66,196,218,148,121],[87,79,68,122,45,89,50,187,226,183,221,119,222,153,64,190],[142,25,245,53,249,94,189,115,272,159,178,102,274,282,316,216],[113,180,273,311,321,329,334,195,150,96,270,293,313,314,317,320],[330,234,449,268,269,104,280,133,294,300,302,312,223,319,337,423],[201,271,37,281,284,287,292,308,315,318,331,211,339,354,362,408],[411,241,72,101,275,279,283,286,296,297,298,299,301,303,305,309],[326,333,335,338,345,366,367,387,399,403,418,419,422,424,429,432],[439,448,473,475,703,166,278,140,288,291,295,307,310,322,325,332],[336,340,347,350,353,356,390,392,398,407,412,416,420,437,446,450],[451,459,460,470,482,483,526,660,213,780,85,204,197,285,289,304],[306,324,327,328,341,342,343,351,352,355,358]]
def stop_d_4_0 : List (List Nat) := [[w4,w2,w154,w155,w156],[w157,w158,w4,w2,w154],[w4,w154,w29,w44,w156],[w159,w160,w2,w112,w42],[w161,w112,w42,w44,w156],[w162,w163,w158,w2,w46],[w163,w161,w24,w46,w156],[w2,w154,w164,w44,w156],[w2,w154,w112,w155,w156],[w158,w2,w165,w112,w42],[w166,w2,w112,w42,w156],[w158,w167,w2,w112,w42],[w158,w2,w154,w164,w46],[w157,w158,w2,w154,w112],[w168,w163,w158,w2,w46],[w169,w158,w2,w46,w42],[w154,w112,w29,w44,w156],[w170,w2,w154,w46,w156],[w157,w158,w112,w29,w42],[w171,w2,w24,w46,w172],[w157,w52,w158,w29,w42],[w4,w29,w173,w44,w156],[w96,w4,w24,w173,w156],[w166,w4,w29,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [323389820406]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w158,w167,w4,w29,w42],[w157,w174,w4,w29,w42],[w175,w4,w29,w44,w156],[w158,w4,w165,w29,w42],[w176,w158,w4,w29,w42],[w177,w29,w46,w42,w156],[w159,w45,w160,w4,w2],[w157,w158,w178,w2,w42],[w157,w158,w4,w179,w42],[w157,w180,w4,w2,w42],[w157,w158,w181,w2,w42],[w157,w158,w4,w182,w42],[w162,w183,w184,w2,w46],[w184,w161,w24,w46,w185],[w186,w183,w184,w2,w46],[w162,w158,w2,w46,w187],[w161,w24,w46,w187,w156],[w168,w158,w2,w46,w187],[w162,w160,w184,w2,w46],[w184,w161,w24,w46,w188],[w189,w160,w184,w2,w46],[w158,w184,w161,w46,w156],[w190,w158,w184,w2,w46],[w158,w191,w184,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [4075856095]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w158,w184,w2,w161,w46],[w158,w184,w192,w46,w156],[w193,w184,w2,w46,w156],[w168,w193,w184,w2,w46],[w158,w193,w184,w2,w46],[w168,w158,w184,w161,w46],[w168,w79,w158,w184,w46],[w184,w161,w194,w46,w156],[w168,w158,w184,w29,w46],[w195,w3,w164,w46,w156],[w158,w3,w196,w161,w46],[w166,w3,w112,w117,w156],[w158,w167,w3,w112,w117],[w160,w2,w112,w197,w188],[w158,w3,w161,w164,w46],[w157,w158,w3,w198,w112],[w158,w3,w164,w192,w46],[w3,w2,w199,w112,w156],[w200,w3,w112,w201,w156],[w157,w158,w3,w112,w201],[w169,w158,w3,w2,w46],[w168,w158,w2,w202,w46],[w157,w3,w2,w112,w203],[w157,w158,w3,w112,w204]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [642863]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w3,w4,w199,w29,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 73 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w205,w4,w2,w46,w42,w206],[w207,w4,w2,w46,w42,w208],[w207,w4,w2,w209,w42,w206],[w210,w4,w2,w24,w46,w211],[w212,w213,w4,w2,w42,w172],[w160,w4,w2,w112,w42,w172],[w118,w4,w2,w154,w172,w206],[w4,w2,w24,w148,w154,w172],[w118,w4,w24,w154,w29,w172],[w207,w118,w4,w2,w154,w172],[w4,w2,w154,w44,w172,w156],[w158,w4,w2,w154,w46,w172],[w162,w158,w4,w2,w46,w42],[w207,w4,w2,w154,w46,w156],[w4,w161,w24,w46,w42,w156],[w4,w2,w154,w44,w156],[w4,w2,w112,w42,w155,w156],[w158,w4,w2,w154,w46,w156],[w168,w158,w4,w2,w46,w42],[w157,w158,w4,w2,w112,w42],[w4,w24,w154,w29,w46,w156],[w4,w2,w24,w154,w44,w156],[w4,w2,w214,w154,w46,w156],[w157,w4,w2,w24,w154,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 59 [13527541674333232364,13525641995765567711,5497694253839327984,16081311022292085835,3395233933337867104,17493305625297061370,17635901849430744981,14034541095909537293,10304889791986]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w215,w4,w2,w154,w44],[w2,w112,w42,w172,w216],[w79,w112,w42,w172,w188],[w217,w2,w112,w46,w42,w218],[w196,w2,w154,w46,w172,w206],[w2,w112,w219,w42,w172,w206],[w220,w2,w24,w112,w42,w172],[w212,w213,w2,w112,w42,w172],[w163,w213,w2,w46,w172,w206],[w207,w118,w2,w112,w42,w188],[w118,w160,w2,w112,w42,w172],[w2,w24,w148,w112,w42,w188],[w118,w24,w112,w29,w42,w188],[w118,w2,w221,w112,w42,w188],[w118,w160,w2,w112,w42,w188],[w45,w2,w112,w42,w172,w188],[w160,w2,w112,w42,w172,w188],[w160,w2,w112,w42,w172],[w159,w2,w24,w112,w42,w188],[w118,w222,w112,w42,w172,w206],[w118,w45,w223,w112,w172],[w118,w223,w112,w42,w172,w206],[w118,w158,w2,w112,w42,w172],[w118,w158,w2,w112,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 85 [13415990518328471371,7371067868742611172,13513257096045087658,7354708234471171771,13504717164861591340,13167236368116329398,13527555969674543835,13217989482189844269,15439173147502734267,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w118,w2,w112,w42,w172,w224],[w225,w118,w2,w112,w42,w172],[w118,w45,w2,w154,w112,w172],[w118,w2,w154,w112,w172,w206],[w163,w118,w2,w112,w172,w206],[w162,w118,w2,w112,w42,w206],[w118,w2,w226,w154,w112,w172],[w2,w24,w148,w154,w112,w172],[w118,w24,w154,w112,w29,w172],[w207,w118,w2,w154,w112,w172],[w163,w2,w24,w148,w112,w172],[w163,w118,w24,w112,w29,w172],[w207,w163,w118,w2,w112,w172],[w162,w163,w118,w2,w24,w172],[w227,w2,w46,w42,w172,w206],[w228,w2,w112,w46,w42,w172],[w228,w2,w112,w46,w42,w229],[w2,w154,w112,w44,w172,w156],[w162,w2,w112,w42,w44,w156],[w2,w112,w42,w155,w172,w156],[w2,w112,w46,w42,w224,w156],[w157,w158,w2,w112,w42,w172],[w200,w158,w2,w112,w42,w172],[w230,w158,w2,w112,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 41 [5457161861487950696,17634887461033152187,3199890803048302349,4592488593668370959,14039527320146202813,1970]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w158,w2,w154,w112,w46,w172],[w163,w158,w2,w112,w46,w172],[w162,w158,w2,w112,w46,w42],[w159,w158,w2,w112,w46,w42],[w207,w2,w154,w112,w46,w156],[w157,w2,w24,w154,w112,w172],[w207,w163,w2,w112,w46,w156],[w162,w163,w2,w24,w46,w156],[w161,w24,w112,w46,w42,w156],[w207,w157,w2,w112,w42,w156],[w2,w154,w112,w44,w156],[w2,w164,w112,w42,w44,w156],[w168,w2,w112,w42,w44,w156],[w2,w112,w42,w155,w156],[w231,w2,w112,w46,w42,w156],[w2,w232,w112,w46,w42,w156],[w45,w2,w154,w112,w46,w156],[w233,w158,w2,w112,w42,w156],[w200,w158,w2,w112,w42,w156],[w2,w234,w112,w46,w42,w156],[w158,w141,w2,w112,w42,w156],[w158,w2,w154,w112,w46,w156],[w163,w158,w2,w112,w46,w156],[w158,w2,w164,w112,w46,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 82 [17820545520470047691,5457038027120163700,17759084553494612923,16479903447590719443,13366450920954307315,17785833678014848500,16340204998779299376,17492560979956609265,2158006390338889741,17442301912844138065,18113244932505859769,6854745054717430662,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w168,w158,w2,w112,w46,w42],[w158,w2,w112,w235,w42,w156],[w157,w158,w2,w112,w42,w156],[w157,w158,w2,w112,w42],[w158,w2,w112,w46,w236,w42],[w237,w158,w2,w112,w46,w42],[w2,w226,w154,w112,w46,w156],[w24,w154,w112,w29,w46,w156],[w2,w24,w154,w112,w44,w156],[w2,w214,w154,w112,w46,w156],[w2,w24,w154,w164,w46,w156],[w157,w2,w24,w154,w112,w156],[w163,w24,w112,w29,w46,w156],[w163,w2,w214,w112,w46,w156],[w168,w163,w2,w24,w46,w156],[w2,w24,w238,w112,w42,w156],[w157,w24,w112,w29,w42,w156],[w157,w2,w214,w112,w42,w156],[w157,w2,w24,w112,w42,w239],[w157,w158,w2,w24,w112,w42],[w169,w2,w24,w46,w42,w156],[w2,w240,w112,w46,w42,w156],[w215,w2,w154,w112,w44],[w45,w215,w2,w154,w112,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 81 [15432746250170331663,8007666284460306706,14173603301130248440,5446815055746497236,5497536341731401951,9726191121737316735,17636464667417922379,2375135090822753316,17879568143604809951,17634459109453168581,13415990893362163618,21440800134197732]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w2,w112,w42,w172,w241],[w2,w161,w112,w42,w44,w172],[w45,w2,w154,w112,w172,w242],[w163,w2,w161,w24,w46,w172],[w157,w52,w2,w42,w156,w206],[w207,w157,w52,w2,w42,w156],[w52,w2,w24,w238,w42,w156],[w157,w52,w24,w29,w42,w156],[w157,w52,w2,w24,w42,w239],[w157,w52,w158,w2,w24,w42],[w4,w24,w29,w42,w188,w243],[w4,w29,w42,w44,w243,w156],[w4,w24,w29,w244,w42,w172],[w118,w4,w24,w29,w173,w172],[w4,w29,w37,w42,w44,w156],[w96,w4,w24,w37,w42,w156],[w4,w24,w29,w173,w46,w156],[w4,w2,w29,w173,w44,w172],[w96,w4,w2,w24,w173,w172],[w106,w4,w29,w42,w44,w156],[w96,w106,w4,w24,w42,w156],[w160,w4,w2,w29,w42,w172],[w245,w4,w2,w24,w42,w188],[w118,w158,w4,w29,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 55 [14720944792812632934,13523109895826287134,13663861885904070385,13137245758285619453,2458391886159476324,1004902909541134415,2158548792441244632,51144226]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w118,w158,w4,w29,w42,w156],[w207,w118,w4,w29,w42,w188],[w45,w4,w29,w42,w172,w188],[w245,w4,w24,w29,w42,w188],[w159,w4,w24,w29,w42,w188],[w118,w4,w29,w42,w172,w224],[w225,w118,w4,w29,w42,w172],[w118,w45,w4,w60,w29,w172],[w159,w118,w45,w4,w29,w172],[w118,w4,w60,w42,w172,w206],[w118,w246,w4,w42,w172,w206],[w245,w118,w4,w29,w42,w206],[w159,w118,w4,w29,w42,w206],[w118,w24,w29,w247,w42,w172],[w248,w4,w24,w29,w42,w172],[w158,w4,w141,w29,w42,w156],[w245,w4,w29,w42,w44,w156],[w4,w29,w42,w155,w172,w156],[w157,w158,w4,w29,w42,w172],[w157,w4,w24,w29,w42,w239],[w4,w29,w42,w44,w156,w249],[w174,w4,w29,w46,w42,w156],[w157,w4,w24,w29,w42,w249],[w175,w4,w24,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 16 [13506271051537842419,12708883224681451773,54777]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w250,w4,w29,w42,w44,w156],[w157,w250,w4,w24,w29,w42],[w4,w29,w42,w155,w156],[w231,w4,w29,w46,w42,w156],[w4,w232,w29,w46,w42,w156],[w45,w4,w60,w29,w46,w156],[w233,w158,w4,w29,w42,w156],[w200,w158,w4,w29,w42,w156],[w4,w234,w29,w46,w42,w156],[w158,w4,w95,w29,w42,w156],[w96,w158,w4,w29,w42,w156],[w158,w4,w29,w235,w42,w156],[w157,w158,w4,w29,w42,w156],[w157,w158,w4,w29,w42],[w158,w4,w29,w46,w236,w42],[w237,w158,w4,w29,w46,w42],[w24,w29,w247,w46,w42,w156],[w4,w24,w238,w29,w42,w156],[w157,w4,w214,w29,w42,w156],[w157,w158,w4,w24,w29,w42],[w24,w29,w46,w42,w251,w156],[w4,w240,w29,w46,w42,w156],[w4,w2,w252,w29,w42,w172],[w4,w2,w46,w42,w224,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 53 [17358284671905945077,6814191775449736496,9217163159437048309,3526388125612916541,14288603393683427089,18194279690075525826,1229234483119407065]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w245,w96,w4,w2,w42,w206],[w4,w2,w46,w42,w253,w206],[w245,w4,w2,w24,w42,w254],[w207,w255,w4,w2,w42,w239],[w207,w4,w2,w148,w42,w188],[w160,w4,w2,w148,w42,w172],[w256,w4,w2,w24,w42,w188],[w4,w2,w221,w148,w42,w188],[w160,w4,w2,w148,w42,w188],[w4,w2,w24,w148,w257,w172],[w4,w222,w148,w42,w172,w206],[w223,w4,w148,w42,w172,w206],[w158,w4,w2,w148,w42,w172],[w158,w4,w2,w148,w42,w156],[w4,w2,w148,w42,w172,w224],[w225,w4,w2,w148,w42,w172],[w45,w4,w2,w42,w172,w258],[w256,w45,w4,w2,w42,w172],[w159,w45,w4,w2,w148,w172],[w256,w4,w2,w148,w42,w206],[w159,w4,w2,w148,w42,w206],[w207,w4,w2,w148,w42,w258],[w256,w4,w2,w24,w42,w258],[w160,w4,w2,w42,w172,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 8 [3381140775899]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w159,w4,w2,w24,w42,w258],[w259,w4,w2,w24,w42,w188],[w118,w4,w179,w24,w42,w188],[w118,w260,w4,w2,w24,w188],[w225,w4,w2,w24,w42,w188],[w45,w4,w2,w42,w188,w206],[w45,w160,w4,w2,w42,w172],[w159,w45,w4,w2,w24,w188],[w160,w4,w2,w42,w188,w206],[w159,w160,w4,w2,w24,w42],[w118,w4,w261,w42,w172,w206],[w118,w45,w223,w4,w172,w206],[w4,w2,w24,w262,w42,w156],[w118,w263,w4,w24,w42,w172],[w118,w45,w263,w4,w42,w172],[w207,w157,w4,w2,w42,w249],[w157,w175,w4,w2,w24,w172],[w207,w157,w250,w4,w2,w42],[w263,w4,w24,w46,w42,w156],[w159,w45,w158,w4,w2,w46],[w45,w263,w4,w46,w42,w156],[w263,w4,w46,w42,w224,w156],[w157,w158,w4,w2,w42,w206],[w207,w264,w4,w2,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 15 [14951782535442985261,13669231614504966956,13]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w207,w157,w178,w2,w42,w156],[w207,w157,w265,w2,w42,w156],[w207,w157,w4,w179,w42,w156],[w207,w157,w4,w2,w42,w239],[w207,w2,w46,w42,w251,w156],[w158,w4,w2,w238,w42,w172],[w207,w157,w158,w4,w2,w42],[w207,w4,w2,w238,w42,w156],[w157,w178,w2,w24,w42,w156],[w157,w4,w179,w24,w42,w156],[w157,w174,w4,w2,w24,w42],[w157,w4,w2,w24,w266,w42],[w175,w4,w2,w24,w44,w156],[w157,w175,w4,w2,w24,w156],[w4,w2,w232,w46,w42,w239],[w237,w4,w2,w24,w232,w46],[w237,w45,w158,w4,w2,w46],[w45,w267,w2,w46,w42,w156],[w157,w158,w4,w2,w42,w239],[w157,w4,w2,w214,w42,w239],[w158,w4,w2,w238,w42,w156],[w268,w157,w158,w4,w2,w42],[w157,w158,w269,w4,w2,w42],[w4,w2,w214,w238,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 34 [16130728043530358347,10325441016748793248,17358192787129624048,10327193592067215829,23238319959700977]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w270,w4,w2,w24,w42,w156],[w157,w4,w182,w24,w42,w156],[w157,w4,w2,w24,w42,w271],[w157,w4,w272,w2,w24,w42],[w157,w2,w24,w273,w42,w156],[w157,w274,w4,w2,w24,w156],[w157,w181,w2,w24,w42,w156],[w177,w2,w24,w46,w42,w156],[w245,w255,w4,w2,w42,w206],[w275,w4,w214,w29,w46,w156],[w158,w275,w4,w29,w46,w156],[w245,w275,w4,w2,w46,w206],[w207,w275,w4,w2,w46,w239],[w275,w4,w179,w24,w46,w156],[w207,w275,w4,w179,w46,w156],[w275,w2,w214,w112,w46,w156],[w168,w195,w3,w4,w46,w156],[w195,w3,w4,w46,w156],[w162,w160,w3,w4,w2,w46],[w3,w4,w161,w24,w46,w188],[w189,w160,w3,w4,w2,w46],[w3,w4,w161,w46,w44,w156],[w158,w3,w4,w161,w46,w156],[w158,w191,w3,w4,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 27 [6866664696197472075,14147736899810224127,13022952937558037170,50085927398453940]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w158,w3,w4,w2,w161,w46],[w3,w276,w24,w164,w46,w156],[w193,w3,w4,w2,w46,w156],[w168,w158,w3,w277,w2,w46],[w168,w193,w3,w4,w2,w46],[w158,w193,w3,w4,w2,w46],[w168,w158,w3,w4,w161,w46],[w168,w278,w158,w3,w2,w46],[w168,w158,w50,w3,w2,w46],[w168,w110,w158,w4,w2,w46],[w168,w158,w3,w151,w2,w46],[w168,w91,w158,w3,w2,w46],[w158,w3,w4,w2,w279,w46],[w52,w3,w164,w29,w46,w156],[w3,w2,w194,w164,w46,w156],[w158,w3,w4,w164,w29,w46],[w280,w184,w24,w112,w29,w172],[w213,w184,w281,w46,w172,w206],[w280,w184,w2,w112,w172,w206],[w207,w280,w184,w2,w112,w172],[w162,w280,w184,w2,w24,w172],[w207,w184,w2,w112,w46,w185],[w183,w184,w2,w112,w46,w172],[w162,w184,w2,w24,w46,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 16 [15326892249548131103,17550330904272488655,76]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w184,w24,w112,w29,w46,w185],[w184,w2,w282,w112,w46,w185],[w183,w184,w2,w112,w46,w185],[w186,w184,w2,w24,w46,w185],[w213,w184,w283,w46,w172,w206],[w184,w283,w161,w24,w46,w172],[w168,w2,w24,w46,w187,w172],[w213,w24,w29,w46,w187,w172],[w213,w2,w46,w187,w172,w206],[w207,w213,w2,w46,w187,w172],[w24,w112,w29,w187,w117,w172],[w2,w112,w187,w117,w172,w206],[w207,w2,w112,w187,w117,w172],[w162,w2,w24,w187,w117,w172],[w207,w2,w112,w46,w187,w156],[w158,w2,w112,w46,w187,w172],[w162,w2,w24,w46,w187,w156],[w24,w112,w29,w46,w187,w156],[w2,w214,w112,w46,w187,w156],[w158,w2,w112,w46,w187,w156],[w168,w2,w24,w46,w187,w156],[w2,w112,w187,w206,w242],[w2,w161,w24,w46,w187,w172],[w158,w213,w184,w2,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 45 [4104414563094269068,5461596656796815180,13527884076069191903,13020099791727561460,2374680324852724420,5192070741159443567,17508826333267835964]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w158,w213,w184,w2,w46,w156],[w184,w161,w24,w46,w117,w172],[w184,w2,w284,w46,w172,w206],[w207,w184,w2,w112,w46,w188],[w160,w184,w2,w112,w46,w172],[w162,w184,w2,w24,w46,w188],[w184,w24,w112,w29,w46,w188],[w184,w2,w221,w112,w46,w188],[w160,w184,w2,w112,w46,w188],[w189,w184,w2,w24,w46,w188],[w118,w184,w161,w24,w46,w172],[w162,w158,w184,w2,w46,w156],[w168,w158,w184,w2,w46,w172],[w158,w184,w2,w194,w46,w172],[w162,w158,w184,w2,w46],[w184,w2,w161,w24,w46,w156],[w184,w161,w24,w46,w156],[w158,w184,w2,w194,w46,w156],[w168,w158,w184,w2,w46,w156],[w168,w158,w184,w2,w46],[w168,w184,w161,w24,w46,w156],[w168,w184,w2,w194,w46,w156],[w168,w184,w2,w214,w46,w156],[w168,w184,w24,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 82 [1945194118842888125,8064798546615531599,15086923444919174384,6905973570819784411,17343359956269986066,11289799052888711028,7821746146024684655,17909713980721557356,2810016464012033333,18075992393159611487,3755424086637883178,15608558440098123676,29249766651]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w168,w79,w184,w24,w46,w156],[w168,w184,w2,w24,w46,w239],[w168,w158,w184,w2,w24,w46],[w162,w79,w3,w164,w46,w156],[w168,w79,w3,w164,w46,w156],[w168,w195,w3,w112,w46,w156],[w195,w3,w112,w46,w156],[w162,w3,w2,w46,w285,w206],[w286,w3,w2,w112,w46,w287],[w162,w158,w3,w196,w2,w46],[w3,w196,w161,w24,w46,w156],[w158,w288,w3,w2,w112,w46],[w168,w288,w3,w2,w24,w46],[w168,w158,w3,w196,w2,w46],[w158,w213,w3,w2,w164,w46],[w158,w3,w141,w112,w117,w156],[w3,w2,w112,w44,w172,w289],[w290,w3,w2,w112,w46,w289],[w291,w3,w2,w24,w112,w289],[w160,w3,w2,w112,w46,w156],[w162,w160,w3,w2,w112,w46],[w3,w161,w24,w112,w46,w188],[w2,w24,w112,w197,w188],[w160,w113,w2,w112,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 57 [193493137827531932,11284942716287321007,3119669817845164800,6408688807158460235,14940955832350934415,10108416340821445879,5734192745160427839,42234]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w160,w2,w112,w46,w42,w188],[w110,w160,w2,w112,w46,w188],[w160,w3,w2,w292,w112,w46],[w189,w160,w3,w2,w112,w46],[w158,w3,w2,w112,w46,w188],[w162,w118,w230,w3,w2,w206],[w118,w230,w3,w161,w24,w172],[w3,w161,w112,w46,w44,w156],[w158,w3,w161,w112,w46,w156],[w162,w158,w3,w2,w164,w46],[w293,w3,w2,w112,w46,w156],[w158,w294,w2,w112,w46,w156],[w158,w3,w198,w112,w46,w156],[w158,w3,w295,w112,w46,w156],[w296,w157,w158,w3,w2,w112],[w158,w3,w2,w112,w46,w216],[w162,w230,w158,w3,w2,w46],[w158,w191,w3,w2,w112,w46],[w158,w3,w2,w161,w112,w46],[w230,w3,w161,w24,w46,w156],[w3,w161,w24,w164,w46,w156],[w158,w3,w112,w192,w46,w156],[w158,w3,w2,w194,w164,w46],[w158,w297,w2,w112,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 40 [18248329452472897467,3175132249646821573,17795515772373304927,3815066688625407216,6846984112248391055,27027065587]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w233,w3,w2,w112,w298,w156],[w200,w3,w2,w299,w112,w156],[w158,w2,w300,w112,w46,w156],[w158,w3,w112,w201,w46,w156],[w157,w158,w3,w2,w299,w112],[w158,w2,w112,w46,w197,w156],[w168,w158,w184,w3,w2,w46],[w231,w3,w2,w112,w46,w156],[w3,w2,w234,w112,w46,w156],[w158,w3,w2,w112,w46,w236],[w237,w158,w3,w2,w112,w46],[w158,w2,w202,w112,w46,w156],[w110,w158,w2,w164,w112,w46],[w168,w110,w158,w2,w112,w46],[w166,w3,w2,w112,w46,w156],[w158,w2,w301,w112,w46,w156],[w158,w302,w3,w2,w46,w156],[w158,w167,w3,w2,w112,w46],[w158,w131,w2,w112,w46,w156],[w3,w2,w112,w46,w203,w156],[w158,w2,w112,w303,w46,w156],[w158,w3,w112,w204,w46,w156],[w304,w158,w3,w112,w46,w156],[w158,w3,w2,w112,w46,w305]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 47 [573844947559052943,8716259102039148127,1250584555784565441,9005966938195572472,1093364050629411044,9163706347628826370,1601]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w306,w158,w3,w2,w112,w46],[w157,w158,w3,w2,w307,w112],[w168,w230,w158,w3,w2,w46],[w168,w158,w3,w2,w164,w46],[w79,w158,w3,w164,w112,w46],[w193,w3,w2,w112,w46,w156],[w168,w193,w3,w2,w112,w46],[w158,w193,w3,w2,w112,w46],[w168,w158,w3,w161,w112,w46],[w158,w2,w112,w46,w308,w156],[w309,w158,w3,w2,w46,w156],[w158,w3,w2,w310,w112,w46],[w311,w3,w2,w112,w46,w156],[w158,w312,w2,w112,w46,w156],[w313,w157,w158,w3,w2,w112],[w158,w3,w2,w279,w112,w46],[w158,w3,w164,w112,w29,w46],[w79,w3,w164,w112,w46,w239],[w170,w3,w2,w164,w46,w156],[w3,w2,w164,w112,w314,w156],[w3,w2,w315,w164,w112,w46],[w3,w2,w164,w112,w46,w316],[w3,w161,w194,w112,w46,w156],[w168,w317,w3,w112,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 31 [6193099401924151542,17343908789760240640,14267983502723342149,2159018585670772210,176180]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w168,w2,w24,w202,w46,w156],[w158,w3,w112,w29,w46,w318],[w319,w3,w112,w29,w46,w156],[w52,w158,w3,w29,w46,w318],[w52,w319,w3,w29,w46,w156],[w3,w4,w214,w320,w46,w156],[w158,w3,w4,w320,w46,w156],[w3,w4,w24,w321,w46,w156],[w3,w142,w214,w112,w46,w156],[w3,w4,w322,w24,w46,w156],[w104,w3,w214,w112,w46,w156],[w323,w4,w214,w29,w46,w156],[w158,w323,w4,w29,w46,w156],[w158,w3,w57,w37,w46,w156],[w158,w3,w4,w29,w324,w156],[w325,w158,w3,w4,w29,w156],[w325,w52,w3,w24,w29,w156],[w325,w3,w4,w214,w29,w156],[w325,w3,w4,w24,w326,w156],[w245,w325,w3,w4,w2,w206],[w207,w325,w3,w4,w2,w239],[w160,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w188],[w327,w3,w4,w29,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 16 [4993295732859064543,705674642063108908]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w160,w3,w4,w328,w29,w46],[w174,w3,w151,w29,w46,w156],[w166,w3,w4,w29,w46,w156],[w158,w4,w301,w29,w46,w156],[w158,w3,w146,w29,w46,w156],[w158,w329,w3,w29,w46,w156],[w158,w167,w3,w4,w29,w46],[w158,w131,w4,w29,w46,w156],[w158,w3,w4,w192,w46,w156],[w293,w3,w4,w29,w46,w156],[w158,w294,w4,w29,w46,w156],[w296,w157,w158,w3,w4,w29],[w3,w4,w29,w46,w330,w156],[w331,w3,w4,w46,w156,w249],[w3,w4,w29,w314,w156,w249],[w332,w3,w4,w29,w46,w156],[w52,w174,w3,w29,w46,w156],[w174,w50,w3,w29,w46,w156],[w110,w174,w4,w29,w46,w156],[w174,w3,w57,w29,w46,w156],[w91,w174,w3,w29,w46,w156],[w174,w3,w277,w29,w46,w156],[w174,w3,w4,w29,w46,w318],[w157,w174,w3,w4,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 8 [17802154355256131231,100626655]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w333,w4,w214,w29,w46,w156],[w158,w333,w4,w29,w46,w156],[w331,w250,w3,w4,w46,w156],[w250,w3,w4,w29,w314,w156],[w158,w3,w4,w315,w29,w46],[w158,w334,w4,w29,w46,w156],[w158,w297,w4,w29,w46,w156],[w158,w3,w335,w29,w46,w156],[w158,w3,w336,w29,w46,w156],[w233,w3,w4,w29,w298,w156],[w200,w3,w4,w299,w29,w156],[w158,w4,w300,w29,w46,w156],[w157,w158,w3,w4,w299,w29],[w158,w3,w4,w29,w46,w337],[w158,w3,w338,w4,w29,w46],[w231,w3,w4,w29,w46,w156],[w3,w4,w234,w29,w46,w156],[w158,w3,w4,w29,w46,w236],[w237,w158,w3,w4,w29,w46],[w158,w3,w4,w29,w46,w339],[w3,w4,w340,w29,w46,w156],[w341,w3,w4,w29,w46,w156],[w158,w4,w64,w29,w46,w156],[w158,w3,w4,w86,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 13 [7707540302289510317,17802165762317744415,17]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w158,w65,w3,w4,w46,w156],[w158,w3,w4,w29,w46,w342],[w158,w343,w3,w4,w29,w46],[w158,w67,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w344],[w158,w3,w4,w345,w29,w46],[w158,w4,w29,w68,w46,w156],[w158,w3,w29,w97,w46,w156],[w69,w158,w3,w29,w46,w156],[w176,w158,w3,w4,w29,w46],[w158,w3,w4,w95,w29,w318],[w158,w71,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w346],[w158,w4,w29,w46,w308,w156],[w158,w3,w29,w46,w347,w156],[w348,w158,w3,w29,w46,w156],[w311,w3,w4,w29,w46,w156],[w158,w312,w4,w29,w46,w156],[w313,w157,w158,w3,w4,w29],[w319,w3,w4,w95,w29,w156],[w207,w349,w4,w2,w46,w239],[w207,w350,w3,w4,w2,w239],[w351,w3,w4,w46,w352,w239],[w3,w4,w353,w46,w156,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 9 [11310524379925798271,2829275]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w160,w3,w4,w354,w46,w188],[w174,w3,w4,w179,w46,w156],[w3,w4,w179,w46,w355,w156],[w333,w4,w179,w24,w46,w156],[w3,w4,w179,w46,w356,w156],[w158,w3,w178,w2,w46,w318],[w158,w3,w4,w179,w46,w318],[w319,w3,w178,w2,w46,w156],[w319,w3,w4,w179,w46,w156],[w3,w2,w112,w314,w156,w249],[w333,w2,w214,w112,w46,w156],[w250,w3,w2,w112,w314,w156],[w180,w3,w4,w2,w46,w318],[w158,w3,w181,w2,w46,w318],[w158,w3,w4,w182,w46,w318],[w319,w3,w4,w182,w46,w156],[w319,w3,w181,w2,w46,w156],[w245,w349,w4,w2,w46,w206],[w245,w350,w3,w4,w2,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 73) (nx := stop_x_4) (decHints stop_P 8 [74292349486889408]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11)))) ++ (((stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14)) ++ (stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17))) ++ ((stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20)) ++ (stop_d_5_21 ++ (stop_d_5_22 ++ stop_d_5_23)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14)) (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17))) (LevelN_append (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append stop_l_5_21 (LevelN_append stop_l_5_22 stop_l_5_23)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 571 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w357,w4,w2,w24,w42,w172,w206],[w207,w357,w4,w2,w24,w42,w172],[w212,w4,w2,w17,w24,w42,w172],[w4,w2,w358,w46,w42,w172,w206],[w4,w2,w24,w46,w42,w172,w208],[w205,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w209,w42,w172,w206],[w4,w2,w209,w42,w172,w206],[w207,w4,w2,w24,w209,w42,w172],[w207,w4,w2,w209,w42,w172],[w4,w359,w2,w24,w46,w172,w206],[w4,w359,w2,w46,w172,w206],[w207,w4,w359,w2,w46,w172],[w4,w2,w24,w46,w42,w211,w206],[w4,w2,w46,w42,w211,w206],[w207,w4,w2,w24,w46,w42,w211],[w207,w4,w2,w46,w42,w211],[w360,w4,w2,w24,w46,w42,w172],[w4,w2,w361,w24,w46,w42,w211],[w4,w2,w24,w46,w42,w211,w208],[w362,w4,w2,w24,w46,w42,w211],[w360,w4,w2,w24,w46,w42,w211],[w4,w2,w46,w42,w172,w206,w208],[w213,w4,w2,w42,w44,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 168 [6704482204549581581,12808514483387431951,13357409685915771066,6899779343916445889,2014499734461984984,13166749434764122547,861588026643034326,17653001801017006941,3419072210411305999,13382934542929360119,15471761106267068086,13901702533673698496,13090727736456427188,13455265594013759626,1123078254005269888,1123072808134053772,9802982622484674236,17969139865164403539,67748290387184517,6968790507781005327,14564981509166]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w213,w4,w2,w46,w42,w172,w206],[w213,w4,w2,w24,w42,w172,w242],[w4,w2,w24,w112,w42,w172,w188],[w118,w4,w2,w112,w42,w172,w206],[w118,w4,w2,w24,w154,w172],[w162,w118,w4,w2,w24,w42,w172],[w4,w2,w112,w42,w44,w172,w156],[w158,w4,w2,w112,w46,w42,w172],[w4,w2,w24,w154,w46,w172,w156],[w162,w4,w2,w24,w46,w42,w156],[w4,w2,w112,w42,w44,w156],[w158,w4,w2,w112,w46,w42,w156],[w4,w2,w24,w154,w46,w156],[w4,w2,w24,w164,w46,w42,w156],[w168,w4,w2,w24,w46,w42,w156],[w157,w4,w2,w24,w112,w42,w156],[w215,w4,w2,w112,w42,w44],[w215,w4,w2,w24,w154,w46],[w4,w2,w154,w44,w172],[w212,w4,w2,w112,w42,w172],[w230,w4,w2,w42,w172,w206],[w4,w2,w154,w46,w172,w206],[w162,w4,w2,w46,w42,w206],[w4,w2,w161,w24,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 357 [13487262854338609835,14000412468593773387,12832151562248291267,810291244410396859,1287831285179071262,1287771089869661364,818835219041369141,8897911796379224925,14654616417820800699,14442966990923545780,9469703262120421372,5432667235156713291,1289801239215432886,9809485726947132593,14407805948053866863,9364325805883439727,5440898881770797087,5437548928377397067,5421477191802965006,12884554570985159551,2702809664733886134,12030886241719058251,7053027211209301663,5576782673519972638,2471152069671956966,5497573859719531656,5425794442123430987,5455817079100558366,13501241630881704779,1004319407343349259,12820539482445925302,13506192979508836852,3386983313259426283,12085322646215060410,13905915050186120838,13636830341797690129,11185986460151172027,12266746121696287548,14684914629965843788,13598257012133678861,13266694981633229020,9568067890745620921,17415638228181682200,7035904]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w363,w2,w112,w42,w172],[w2,w112,w46,w42,w172,w352],[w2,w112,w46,w42,w352],[w118,w79,w112,w42,w172],[w79,w112,w46,w42,w172,w156],[w79,w112,w46,w42,w156],[w2,w24,w112,w46,w42,w172,w218],[w2,w24,w112,w46,w42,w218],[w196,w2,w112,w46,w42,w172,w206],[w196,w2,w24,w154,w46,w172],[w2,w24,w112,w219,w42,w172],[w213,w2,w112,w42,w44,w172],[w213,w2,w112,w46,w42,w172,w206],[w163,w213,w2,w24,w46,w172],[w213,w2,w24,w112,w42,w172,w242],[w118,w2,w24,w112,w42,w172,w188],[w118,w2,w24,w112,w42,w188],[w2,w24,w112,w42,w172,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 380 [13526474532276908266,13476442355165883319,5457023972366476830,7018330858319453883,5425448750601186070,13527512653224614017,7047231897876937516,16577213549402001902,13135643773749093058,14620608470943731306,7018330245749751394,12775387303895240214,3174581534829974708,14871392621414236460,3341918856051319009,13521647435898039852,7117442672057279430,10115336237602628550,3187660095101903558,801301310112205579,17955585955642362635,3173646013513272210,13021661771935451915,15126378093691058852,8871540672184433589,14702951720724446075,7339666402632842171,13141750785287434666,6980775976248587444,17404978730306931772,1025777539631230181,813826684582825483,5407431493885312075,14870616637212146702,15054322737415434627,10356990237755936610,14943737323847740338,10312886246635671140,6858246481959935219,3245673507035194989,4340426927597449038,12900882296621]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w364,w2,w24,w112,w42,w172],[w118,w2,w24,w112,w365,w42],[w118,w222,w24,w112,w42,w172],[w118,w223,w24,w112,w42,w172],[w118,w2,w24,w112,w42,w172,w156],[w118,w2,w24,w112,w42,w156],[w118,w215,w2,w24,w112,w42],[w118,w45,w2,w112,w42,w172],[w118,w2,w112,w42,w172,w206],[w118,w2,w24,w154,w112,w42,w172],[w118,w2,w24,w154,w112,w172],[w163,w118,w2,w24,w112,w172],[w162,w118,w2,w24,w112,w42,w172],[w159,w118,w2,w24,w112,w42,w172],[w227,w2,w24,w46,w42,w172],[w2,w24,w112,w46,w42,w172,w229],[w2,w24,w112,w46,w42,w229],[w222,w2,w112,w46,w42,w172,w206],[w45,w223,w2,w112,w46,w172],[w223,w2,w112,w46,w42,w172,w206],[w2,w112,w42,w44,w172,w156],[w45,w2,w112,w46,w42,w172,w156],[w158,w2,w112,w46,w42,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 459 [13237400830624904891,15126378276104362935,5412969607238234834,2214414643823652283,13495930511641226541,14289565155689377211,14433789120976993900,13508260920634883276,14757219337096838092,13933863450381052854,7088560531709533036,7916719118795947790,7121928678590537791,7256633184105972422,15600722190401023789,15433040071114960226,12881076011768946274,13450769634881680564,18139015764659319755,13102884907774622474,12883597538094283435,14603975601370695419,12888091377333351363,2807538480592958171,6858240867794343007,14176429738720737955,845523285066866092,13021238801213668107,801160714988597435,18136202114252098379,16191825704599662374,1061454295076502448,12746507119163330379,13521196657815187643,5734477278486059580,14033691132462532538,14288738975686228844,18216152720351194732,14712253670855461973,14416839122770423723,12614244345515394244,6192681237835201732,7689522235659655866,14757112243483178667,14716862858008448187,8051077943961325227,12302922428279079616,3320860908155433260,4331142650599229071,14705029869785005067,18019232043157408955,17897792194948610680,13126897499927202906,921972506]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w158,w2,w112,w46,w42,w172],[w230,w2,w24,w112,w42,w172,w156],[w2,w24,w154,w112,w46,w172,w156],[w163,w2,w24,w112,w46,w172,w156],[w162,w2,w24,w112,w46,w42,w156],[w157,w2,w24,w112,w42,w172,w156],[w157,w2,w24,w112,w42,w172],[w159,w2,w24,w112,w46,w42,w156],[w2,w112,w42,w44,w156],[w45,w2,w112,w46,w42,w156],[w158,w2,w112,w46,w42,w156],[w2,w24,w154,w112,w46,w42,w156],[w2,w24,w154,w112,w46,w156],[w163,w2,w24,w112,w46,w156],[w2,w24,w164,w112,w46,w42,w156],[w168,w2,w24,w112,w46,w42,w156],[w157,w2,w24,w112,w42,w156],[w2,w24,w112,w46,w236,w42,w156],[w237,w2,w24,w112,w46,w42,w156],[w215,w2,w112,w42,w44],[w45,w215,w2,w112,w46,w42],[w215,w2,w24,w154,w112,w46,w42],[w215,w2,w24,w154,w112,w46],[w163,w215,w2,w24,w112,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 442 [9870681124340738987,3391599530918853563,7706080362908952052,17429248252809517519,12790122545725880508,9592093876695528628,5447368391025668044,13389027944939072588,5899639693805058804,8861623592971602716,8011293636766648876,13237136947834239651,16340798238694235063,5457123538149436337,14036789079869995851,14288624979027934450,13898438742385241186,5416787104913656562,2246253726521937766,16341785335733686979,17372777614276986465,3218649942831583015,9301741732859272977,17492772391369448950,8036143506405842727,13122912618532434205,17442395305916785119,2157349427205541664,3192068516905700119,8205359701310992863,3404241338750788787,2255038941103595002,17632921504084073976,13264423380513150749,8205359833316979892,2158548835942589127,3191693269562968967,16090015638208072523,16126537133489175153,13937604966754417505,8205494878206905186,1733372071577306730,7120440354244784358,18334681673015411398,14371513871486678813,2157926886259602610,17636879407557593863,1665754355557537821,13135713552030575660,5577194005888446308,5416901215856484140,7353841705007074125,13970495958132294024,9286788332564824770,13416026241034562636,5450193580102427380,16090133253520502606,13022304303190422145,14174170207915140292,5454691224636404708,4934444]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w366,w2,w112,w42,w172],[w2,w154,w112,w42,w44,w172],[w2,w154,w112,w44,w172],[w163,w2,w112,w44,w172],[w162,w2,w112,w42,w44,w172],[w159,w2,w112,w42,w44,w172],[w2,w112,w42,w172,w367],[w212,w2,w112,w42,w172],[w2,w112,w46,w42,w172,w224],[w225,w2,w112,w46,w42,w172],[w45,w2,w154,w112,w46,w172],[w45,w2,w112,w42,w172,w242],[w230,w2,w112,w42,w172,w206],[w2,w154,w112,w46,w42,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 428 [16873948373167291306,13527456903814716912,15908046198644983014,7763303869296456884,14680534946180548140,12745393321905208524,16076297797639064492,845475024052472672,16121685774806223819,13527911392281867344,850137674956983499,5457161307710950188,18027710893601541068,13527630256492193821,838510431078173900,13532397465961741086,3317884892309293870,3183001632007502636,7055933217882976075,13527630280797815263,1205411491981338828,12792486883876621131,14730371885574947088,13306871915503094539,14680832896885528506,12760976807729810450,3174207795232485659,16239623377564802747,3322451167052020657,12152469505204490619,1093277500162185230,2074958472693137660,1005958361226398750,13899170996435505016,13453590748942178436,12788841644655255322,14714945265005041591,13601119141238721596,14680824306833472692,3403820350063233980,14685051988990164169,18138581388163201327,1767219525863652242,3183125175926827806,12374514860161740731,4371776610148065707,7384643179904777229,6705221090035961404,14392583778176089243,54975509699]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w2,w154,w112,w46,w172,w206],[w163,w2,w112,w46,w172,w206],[w162,w2,w112,w46,w42,w206],[w2,w24,w154,w112,w42,w172,w242],[w162,w163,w2,w24,w46,w172],[w2,w161,w24,w112,w46,w42,w172],[w159,w2,w24,w112,w42,w242],[w52,w2,w24,w42,w172,w188],[w52,w2,w46,w42,w156,w206],[w157,w52,w2,w24,w42,w172,w156],[w157,w52,w2,w24,w42,w156],[w118,w4,w24,w29,w42,w172,w243],[w4,w24,w29,w46,w42,w243,w156],[w4,w2,w29,w42,w44,w172,w243],[w4,w2,w24,w148,w42,w172,w243],[w4,w2,w24,w42,w188,w243],[w4,w2,w24,w42,w44,w243,w156],[w157,w4,w2,w24,w42,w243,w156],[w118,w4,w24,w29,w37,w42,w172],[w4,w24,w29,w37,w46,w42,w156],[w4,w2,w29,w37,w42,w44,w172],[w96,w4,w2,w24,w37,w42,w172],[w4,w2,w24,w29,w173,w46,w172],[w118,w106,w4,w24,w29,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 287 [5497570400756882815,4327129985919462220,14752590669122620220,958224440717298892,4344930527173729887,2255383926515026891,14608185994664724614,2178630873588486355,13511046334526536780,17637447198876351407,5479486341542344733,8861482126748158734,16090432316320198476,17927647848034909265,9333793891572209693,12806845463944544961,13239381906450550299,11181799864517157591,16770203833383726381,9286364092723396883,16125975995892845594,7532938502392408449,17993687566748363790,18267127614180843429,17316230185958924197,8875908598726887640,13239377546404346760,13527040001213919780,12933066251407307963,13513112921329075383,17358571838035833675,16785639148368501021,2158280535776026451,6729967020348410665,12867029444218191503,2158548660023533040,7037603744601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w106,w4,w24,w29,w46,w42,w156],[w106,w4,w2,w29,w42,w44,w172],[w96,w106,w4,w2,w24,w42,w172],[w4,w2,w24,w29,w42,w172,w188],[w118,w4,w24,w29,w42,w172,w156],[w118,w4,w24,w29,w42,w156],[w118,w215,w4,w24,w29,w42],[w118,w4,w2,w29,w42,w172,w206],[w118,w4,w2,w24,w42,w172,w239],[w245,w118,w4,w2,w24,w42,w172],[w118,w4,w24,w29,w42,w172,w188],[w118,w4,w24,w29,w42,w188],[w4,w24,w29,w42,w172,w188],[w364,w4,w24,w29,w42,w172],[w118,w4,w24,w29,w365,w42],[w118,w45,w4,w29,w42,w172],[w118,w4,w29,w42,w172,w206],[w118,w4,w24,w60,w29,w42,w172],[w118,w4,w24,w60,w42,w172],[w118,w246,w4,w24,w29,w42,w172],[w118,w246,w4,w24,w42,w172],[w118,w4,w24,w29,w42,w172,w239],[w245,w118,w4,w24,w29,w42,w172],[w159,w118,w4,w24,w29,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 248 [11964915154581187318,11033249601044833915,2701882646386515442,15208991232060814094,12611193119218992121,1246720906755188063,3523553431134590509,18060047265035853395,3952223076756597021,5544726445503495695,3665278280314802998,10511135645653398227,13029163384337259183,5563444406837394106,15191545536610112211,16566805645218360914,11527228923799287088,13455244678673731408,3694907526439640570,14603954202881466157,1103557090331991548,5827675290089708192,2157241058034864949,11664042613523074138,68087261660509530,4561526409458928837,18415745794233423856,13766377678345809222,993777]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w4,w24,w29,w46,w42,w172,w229],[w4,w24,w29,w46,w42,w229],[w4,w222,w29,w46,w42,w172,w206],[w223,w4,w29,w46,w42,w172,w206],[w158,w4,w2,w29,w46,w42,w172],[w245,w4,w2,w24,w46,w42,w156],[w158,w4,w2,w29,w46,w42,w156],[w4,w29,w42,w44,w172,w156],[w45,w4,w29,w46,w42,w172,w156],[w158,w4,w29,w46,w42,w172,w156],[w96,w4,w24,w29,w42,w172,w156],[w245,w4,w24,w29,w46,w42,w156],[w157,w4,w24,w29,w42,w172,w156],[w157,w4,w24,w29,w42,w172],[w159,w4,w24,w29,w46,w42,w156],[w4,w24,w29,w46,w42,w156,w249],[w250,w4,w24,w29,w46,w42,w156],[w4,w29,w42,w44,w156],[w45,w4,w29,w46,w42,w156],[w158,w4,w29,w46,w42,w156],[w96,w4,w24,w29,w42,w156],[w4,w24,w60,w29,w46,w42,w156],[w246,w4,w24,w29,w46,w42,w156],[w157,w4,w24,w29,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 255 [14073998782550690837,15414884377100465467,3950174407323284305,17370664892974888299,14564074745605592792,6130895893485501105,17679637982721843105,2159152958944832029,12370167868436641226,3303405663246562005,5971669610824291635,1953983113300262837,17560061979110006664,12637823892975471389,16522332601578839646,16506200389879980274,3595397653898530320,14461585455883311811,6539475128599830362,17679920335030443795,13824676402549612377,1085648649612827859,4563764130403543537,17311559864191888944,6034546377897574376,6138798550918431733,17502449464407339487,16083217596184615965,3166789062419676273,16139245160287393075,16114406301905844161,21794]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w4,w24,w29,w46,w236,w42,w156],[w237,w4,w24,w29,w46,w42,w156],[w4,w2,w29,w42,w44,w172,w239],[w245,w4,w2,w29,w42,w44,w172],[w212,w4,w2,w29,w42,w172],[w4,w2,w29,w46,w42,w172,w224],[w225,w4,w2,w29,w46,w42,w172],[w45,w4,w2,w60,w29,w46,w172],[w45,w4,w2,w46,w42,w172,w239],[w245,w45,w4,w2,w46,w42,w172],[w159,w45,w4,w2,w29,w46,w172],[w96,w4,w2,w29,w42,w172,w206],[w96,w4,w2,w42,w172,w206],[w4,w2,w60,w46,w42,w172,w206],[w246,w4,w2,w46,w42,w172,w206],[w245,w4,w2,w29,w46,w42,w206],[w245,w4,w2,w46,w42,w206],[w159,w4,w2,w29,w46,w42,w206],[w4,w2,w24,w29,w42,w172,w254],[w96,w4,w2,w24,w42,w172,w239],[w245,w96,w4,w2,w24,w42,w172],[w4,w2,w24,w42,w172,w254],[w2,w24,w29,w247,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w368]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 149 [1390474973581722079,6626256438939098613,17558041097795652949,1273425755201456669,2157757560902127386,12907235988538339098,12816973991183710458,12686389074143959753,8139431356659407791,11956712548712837843,68986338654781658,17661418678438190955,2168121201254711110,3285690364312330235,872295290956071391,13239372169293340154,2013376015877849287,17987903694211607323,14754567203282701341,438469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w4,w2,w24,w46,w42,w172,w253],[w245,w4,w2,w24,w46,w42,w239],[w158,w4,w2,w46,w42,w172,w239],[w255,w4,w2,w24,w42,w172,w239],[w159,w4,w2,w24,w46,w42,w239],[w369,w245,w4,w2,w24,w42,w172],[w4,w2,w24,w42,w172,w216],[w4,w2,w46,w42,w352,w206],[w4,w2,w46,w42,w172,w352,w239],[w4,w2,w46,w42,w352,w239],[w79,w4,w24,w42,w172,w188],[w79,w4,w46,w42,w156,w206],[w79,w4,w46,w42,w172,w156,w239],[w79,w4,w46,w42,w156,w239],[w4,w2,w24,w148,w42,w172,w188],[w4,w2,w24,w148,w42,w188],[w4,w2,w24,w148,w365,w42],[w118,w4,w2,w148,w42,w172,w206],[w118,w4,w2,w24,w42,w172,w258],[w256,w118,w4,w2,w24,w42,w172],[w4,w2,w24,w148,w370,w42,w172],[w371,w4,w2,w24,w148,w42,w172],[w4,w222,w24,w148,w42,w172],[w223,w4,w24,w148,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 228 [15788794314286285279,14249870599892438045,16983178844845121008,3250221973543303089,7740310191386844703,13901963208363690803,15980655883736325837,15856852260260984502,7148007628807658460,6782189407449210669,7740313055058407701,15861059691173962059,2168164116230953899,15914611517271264107,945178485155880155,17497085787074534906,1090121665113668392,2157701074064716590,12885398530986991421,1949550815604824203,1237695067040066867,3072067541602086171,6709791405531910623,3581412614405323547,7202765166214692638,18213035437214348863,13401373]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w4,w2,w24,w148,w42,w172,w156],[w4,w2,w24,w148,w42,w156],[w215,w4,w2,w24,w148,w42],[w45,w4,w2,w148,w42,w172],[w4,w2,w148,w42,w172,w206],[w372,w4,w2,w24,w148,w42,w172],[w4,w2,w24,w148,w42,w172,w258],[w4,w2,w24,w42,w172,w258],[w256,w4,w2,w24,w148,w42,w172],[w256,w4,w2,w24,w42,w172],[w159,w4,w2,w24,w148,w42,w172],[w118,w4,w2,w24,w42,w188,w206],[w207,w118,w4,w2,w24,w42,w188],[w118,w160,w4,w2,w24,w42,w172],[w118,w4,w2,w221,w24,w42,w188],[w118,w4,w2,w24,w42,w188,w258],[w373,w118,w4,w2,w24,w42,w188],[w118,w160,w4,w2,w24,w42,w188],[w4,w2,w24,w42,w172,w188,w374],[w375,w4,w2,w24,w42,w172,w188],[w4,w2,w226,w42,w172,w188],[w45,w4,w2,w24,w42,w172,w188],[w45,w4,w2,w42,w172,w188],[w4,w2,w24,w42,w188,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 274 [7073133973181771059,284305326859486195,11458271614644474674,5900510653693698327,1536630387318861101,12474402123745506097,1005809477275662495,18217587893687004058,16108248669565476125,18239001087169476561,12288620037213728051,2157754044845333275,13891273554317131549,3291004396055163600,16085340486299345375,12336241718048063441,3304830626290057131,17086090470050363949,16114674749148291551,17525443350995088865,16080904142109740317,16083187647110107601,16076498515151598545,13495984191066789857,16281869309148848607,5438996481989879247,16514079481623424443,12885599883833301664,13322174508546724273,17498148242203914006,12546462115253034525,11592139113735381471,7202765144722223386,12885592044970553786,11393529621221921972,17498374278568075053,3378717]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w4,w2,w24,w42,w172,w188,w258],[w160,w4,w2,w24,w42,w172,w188],[w160,w4,w2,w24,w42,w172],[w159,w4,w2,w24,w42,w188],[w376,w4,w2,w24,w42,w172,w188],[w4,w2,w24,w377,w42,w172],[w118,w4,w24,w261,w42,w172],[w118,w4,w222,w24,w42,w172,w206],[w159,w118,w4,w222,w24,w172],[w118,w45,w223,w4,w24,w172],[w118,w223,w4,w24,w42,w172,w206],[w118,w4,w2,w24,w42,w156,w206],[w118,w158,w4,w2,w24,w42,w172],[w118,w4,w2,w24,w42,w156,w239],[w118,w158,w4,w2,w24,w42,w156],[w118,w4,w2,w24,w42,w172,w224],[w225,w118,w4,w2,w24,w42,w172],[w118,w45,w4,w2,w42,w172,w206],[w159,w118,w45,w4,w2,w24,w172],[w118,w45,w4,w2,w42,w172,w224],[w159,w118,w4,w2,w24,w42,w206],[w2,w378,w24,w46,w42,w172,w206],[w2,w378,w46,w42,w172,w206],[w207,w2,w378,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 222 [18189812589330612013,18061606809394728477,17498541959435464107,17497286722825563464,13537290450546699805,17524114050635346875,2157472390370540314,16131363852886416318,13525103213542488992,15191118401295824823,14708257904035281586,6687530846015155398,14907442003775048718,16266088923150791100,10217557446314739024,12912631282444680987,13527413588556599729,17410772252186632671,16080844447404908309,11376644060160960721,2268110187456950751,15123054562016424510,2158097362379019962,17933860974714755871,16113349479490359093,1152391480307989713,13788863035997024784,12894332743081400529,14024013655157366694,13894942804705915100,15333847180652626404,80528582]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w4,w2,w261,w46,w42,w172,w206],[w4,w2,w24,w46,w42,w172,w379],[w4,w2,w24,w46,w42,w229,w206],[w207,w4,w2,w46,w42,w229],[w228,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w46,w42,w229,w379],[w228,w4,w2,w24,w46,w42,w229],[w4,w2,w46,w42,w172,w206,w379],[w45,w223,w4,w2,w46,w172,w206],[w380,w4,w2,w46,w42,w172,w206],[w207,w4,w2,w46,w42,w156,w249],[w157,w4,w2,w24,w42,w172,w249],[w175,w4,w2,w24,w46,w172,w156],[w207,w250,w4,w2,w46,w42,w156],[w157,w250,w4,w2,w24,w42,w172],[w4,w2,w24,w42,w155,w172,w156],[w4,w2,w24,w46,w42,w224,w156],[w225,w4,w2,w24,w46,w42,w156],[w45,w4,w2,w46,w42,w156,w206],[w45,w158,w4,w2,w46,w42,w172],[w159,w45,w4,w2,w24,w46,w156],[w45,w4,w2,w46,w42,w224,w156],[w4,w2,w46,w42,w224,w156],[w158,w4,w2,w46,w42,w156,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 139 [14225688886786258957,14747999994373000396,14757447136808193100,12739293073432734571,5401281867661930294,2160244291329401103,2159718042503420926,14119312165168017983,8873764582210793652,2158995750818542008,14244634164895125343,18426118158753444084,14178241125895549547,6677464688585998029,18116713692669211066,70036382191408671,16118653052747575775,18136269278320400881,17396015642275987377,44829]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w157,w4,w2,w24,w42,w156,w206],[w157,w4,w2,w24,w42,w206],[w4,w2,w46,w381,w42,w156],[w207,w157,w4,w2,w42,w156],[w207,w4,w2,w46,w236,w42,w156],[w237,w207,w4,w2,w46,w42,w156],[w157,w4,w2,w24,w42,w172,w239],[w157,w158,w4,w2,w24,w42,w172],[w200,w158,w4,w2,w24,w42,w172],[w159,w158,w4,w2,w24,w46,w42],[w4,w2,w24,w238,w42,w172,w156],[w207,w157,w4,w2,w24,w42,w156],[w4,w2,w24,w238,w42,w172],[w159,w4,w2,w24,w46,w236,w156],[w2,w24,w46,w42,w251,w172,w156],[w4,w2,w24,w42,w44,w156,w249],[w174,w4,w2,w24,w46,w42,w156],[w157,w4,w2,w24,w42,w156,w249],[w157,w4,w2,w24,w42,w249],[w4,w2,w24,w266,w46,w42,w156],[w175,w4,w2,w24,w46,w156],[w250,w4,w2,w24,w42,w44,w156],[w157,w250,w4,w2,w24,w42,w156],[w157,w250,w4,w2,w24,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 229 [14100521887077354671,15690205504670191309,15801806902720125362,17015422841033382701,1274792270566855148,2160867864280297951,17428665236301406175,17578076159527858431,207078700219522845,12750372223789216384,872571456920079099,16869907438108738271,17348431874323512863,18144822697030651949,16081562818315648797,7206567803058135298,16082404794734805727,18383125298391416145,14220036365232505567,13453046835785846976,14233274442262434522,17635602507309642949,17633044000976902985,7616913419041446685,16090066567709189707,13429635105823285937,5441672962327457268,17633482278259065567,17637434129189560193,16093897900694405165,10389229618387531778,3310750781324535371,13142830180552559472,11405922544628]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w4,w2,w24,w42,w155,w156],[w231,w4,w2,w24,w46,w42,w156],[w4,w2,w24,w46,w42,w156,w382],[w380,w4,w2,w24,w46,w42,w156],[w4,w2,w24,w232,w46,w42,w156],[w45,w4,w2,w46,w42,w156,w239],[w45,w158,w4,w2,w46,w42,w156],[w237,w45,w4,w2,w24,w46,w156],[w45,w4,w2,w46,w42,w156,w382],[w45,w4,w2,w232,w46,w42,w156],[w158,w4,w2,w46,w42,w156,w239],[w157,w4,w2,w24,w42,w156,w239],[w157,w4,w2,w24,w42,w239],[w255,w4,w2,w24,w42,w156,w239],[w4,w2,w24,w46,w236,w42,w239],[w237,w4,w2,w24,w46,w42,w239],[w4,w2,w24,w46,w383,w42,w156],[w200,w158,w4,w2,w24,w42,w156],[w4,w2,w234,w24,w46,w42,w156],[w157,w158,w4,w2,w24,w42,w156],[w157,w158,w4,w2,w24,w42],[w158,w4,w2,w24,w46,w236,w42],[w237,w158,w4,w2,w24,w46,w42],[w4,w2,w24,w238,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 218 [17662608637537876335,6146660554983464752,16514964700727021346,1222057867892393137,1008725991510570168,14978088519634735850,1322372601607822846,13403521388786913503,1584046670883904543,13847989478813988268,6630107183425986481,11592141324836593484,10439251966514125514,3304570084383964606,1287146293516492589,13583384134859034588,1070972678698808500,1070937515564522541,9565563205645950402,16081728315069428188,2161674915549343762,2067679031253393339,3310797803790135915,13546299269212742401,12758995784773472991,15905573561231799476,10373793228113637647,16073613232964115963,2157595723556059073,17397933105999036167,9358399890109161307,5968714326113115994,2454744568756887326,85]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w157,w269,w4,w2,w24,w42,w156],[w157,w4,w2,w214,w24,w42,w156],[w268,w157,w4,w2,w24,w42,w156],[w2,w24,w46,w236,w42,w251,w156],[w2,w24,w46,w42,w251,w156],[w4,w2,w24,w46,w42,w384,w156],[w237,w4,w2,w24,w46,w236,w156],[w4,w2,w24,w240,w46,w42,w156],[w4,w2,w24,w42,w172,w241],[w159,w45,w4,w2,w44,w172],[w212,w45,w4,w2,w42,w172],[w263,w4,w2,w24,w46,w42,w172],[w4,w2,w46,w42,w224,w206],[w159,w45,w4,w2,w24,w242],[w45,w385,w2,w46,w42,w172],[w45,w263,w4,w2,w46,w42,w172],[w263,w4,w2,w46,w42,w172,w224],[w351,w4,w2,w46,w42,w172,w206],[w386,w4,w2,w42,w172,w206],[w4,w2,w46,w387,w172,w206],[w255,w4,w2,w42,w172,w206,w239],[w255,w4,w2,w42,w172,w206],[w225,w4,w2,w46,w42,w172,w239],[w4,w2,w46,w383,w42,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 243 [5849598442020803295,1359918943243939315,16098137617847940386,10461287354159279473,11614216228162109199,1237921518136077814,16481136002270735691,9365269835924169921,17502319474702999371,18148401336725422051,16075631853998044853,2160145688885705153,16361194247030221384,12370167848707466657,1274889234009493845,13527434567577488142,13096686204418199893,16243347999732735478,7715223688892036785,2454942635602635771,16582055422418883857,10591110687512059857,17734943004665497903,16082105717990567858,1949952114605103345,13896338995860788408,940491576272600782,7713904522490023244,13893838775235174251,13920063231410094308,7778516103804513131,1635511245797625339,15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w245,w4,w2,w46,w42,w206,w239],[w158,w3,w4,w17,w29,w46,w156],[w245,w3,w4,w2,w17,w46,w206],[w3,w4,w2,w46,w355,w206],[w212,w3,w4,w2,w17,w46,w206],[w388,w3,w4,w17,w46,w172,w206],[w275,w4,w24,w29,w46,w172,w156],[w275,w4,w24,w29,w46,w156],[w275,w4,w2,w29,w46,w172,w206],[w275,w4,w2,w24,w46,w172,w239],[w245,w275,w4,w2,w24,w46,w172],[w275,w4,w2,w24,w46,w156,w206],[w207,w275,w4,w2,w24,w46,w156],[w207,w275,w4,w2,w46,w156],[w158,w275,w4,w2,w24,w46,w172],[w275,w4,w2,w214,w24,w46,w156],[w275,w4,w2,w24,w46,w156,w239],[w268,w275,w4,w2,w24,w46,w156],[w158,w275,w4,w2,w24,w46,w156],[w275,w4,w2,w46,w172,w206,w239],[w3,w4,w358,w46,w117,w172,w206],[w118,w3,w4,w358,w46,w172,w206],[w3,w4,w2,w358,w46,w156,w206],[w158,w3,w4,w2,w358,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 129 [15847335938987202225,15824784796525915422,17842236273824960156,10444757707231515792,3311053461297336564,3312827196842893265,8879693486743599345,3141768405962534392,16099678378978848248,16099561823761788962,10101440755239669794,17882594054239894286,9417973581403927085,3129177304738798811,17998755625181108376,147247417847120429,2446940971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w205,w3,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w358,w46,w156],[w205,w3,w4,w2,w46,w206],[w3,w4,w2,w29,w46,w211,w206],[w245,w3,w4,w2,w24,w46,w211],[w3,w4,w2,w46,w211,w206,w239],[w158,w16,w3,w4,w29,w46,w156],[w245,w16,w3,w4,w2,w46,w206],[w3,w4,w389,w2,w24,w46,w156],[w162,w3,w4,w2,w46,w352],[w190,w3,w4,w2,w46,w352],[w168,w79,w3,w4,w46,w172],[w162,w79,w3,w4,w46,w156],[w168,w79,w3,w4,w46,w172,w156],[w168,w79,w3,w4,w46,w156],[w168,w3,w4,w2,w46,w44,w172],[w158,w213,w3,w4,w2,w46,w172],[w158,w213,w3,w4,w2,w46,w156],[w212,w213,w3,w4,w2,w46,w172],[w213,w3,w4,w2,w46,w206,w242],[w162,w3,w4,w2,w46,w117,w206],[w3,w4,w161,w24,w46,w117,w172],[w3,w4,w2,w284,w46,w172,w206],[w160,w3,w4,w2,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 148 [412481524928460544,17897123894585519597,14538130763701591058,2239097413579124211,5409137798253754112,1009565764806566577,1020992528929663853,3110752002782227787,5416505763349539644,12758699817515884075,14028884549590264596,13052240046960014003,15184764851767283202,12745950920059434170,15006762653341470424,7813981805379629563,5711058863608021516,6434295]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w162,w3,w4,w2,w24,w46,w188],[w160,w3,w4,w2,w112,w46,w188],[w3,w4,w2,w24,w292,w46,w188],[w189,w3,w4,w2,w24,w46,w188],[w162,w118,w3,w4,w2,w46,w206],[w118,w3,w4,w161,w24,w46,w172],[w162,w3,w4,w2,w46,w44,w156],[w212,w3,w4,w2,w112,w46,w156],[w162,w158,w3,w4,w2,w46,w156],[w168,w158,w3,w4,w2,w46,w172],[w162,w158,w3,w4,w2,w46],[w158,w3,w4,w2,w112,w46,w242],[w3,w4,w2,w161,w24,w46,w156],[w3,w4,w161,w24,w46,w156],[w390,w3,w2,w24,w164,w46,w156],[w207,w3,w4,w2,w164,w46,w156],[w168,w3,w4,w2,w46,w44,w156],[w3,w4,w2,w112,w46,w155,w156],[w168,w158,w3,w4,w2,w46,w156],[w168,w158,w3,w4,w2,w46],[w158,w3,w4,w2,w112,w46,w318],[w157,w158,w3,w4,w2,w112,w46],[w110,w4,w2,w24,w164,w46,w156],[w18,w3,w2,w24,w164,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 139 [16081117572818460459,2428205609016772130,9380420454447243051,16069420104947914439,11686260991050283298,3110596305051649981,3310156994805889823,17417092235853282754,1369013722793491875,16094548244858362732,12509993076358827042,3417277803024020047,7812697263027524337,3312900866618383195,17952156316095143842,13412527892070336406,229115269815086578,3665914901015114463,1439976721330875890,3313663352348859167,8299566609923759955,759013716800223]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w52,w3,w2,w24,w164,w46,w156],[w391,w3,w2,w24,w164,w46,w156],[w3,w4,w24,w164,w29,w46,w156],[w79,w3,w4,w24,w164,w46,w156],[w3,w4,w2,w24,w164,w46,w239],[w158,w3,w4,w2,w24,w164,w46],[w168,w3,w4,w161,w24,w46,w156],[w319,w3,w4,w2,w112,w46,w156],[w3,w4,w2,w24,w310,w46,w156],[w3,w4,w2,w24,w279,w46,w156],[w3,w4,w2,w161,w46,w44,w172],[w184,w281,w24,w112,w29,w46,w172],[w213,w184,w281,w24,w46,w172],[w215,w184,w281,w24,w112,w46],[w280,w184,w2,w24,w112,w172],[w184,w2,w281,w112,w46,w172,w206],[w207,w184,w2,w281,w112,w46,w172],[w162,w184,w2,w281,w24,w46,w172],[w184,w2,w24,w392,w112,w46,w172],[w184,w2,w24,w112,w46,w172,w185],[w184,w2,w24,w112,w46,w185],[w184,w283,w24,w112,w29,w46,w172],[w213,w184,w283,w24,w46,w172],[w215,w184,w283,w24,w112,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 232 [3665879716571852272,3148911073431838474,3417303227347349568,8228885131022235057,3665774431143331184,16117164451683295016,12948889890731506738,14046683084744617138,4968526950203121619,4382897387355504125,16486230382130990668,14178544657489918672,13526877667628893428,13528777953438265019,15329183166283972286,3314296042855324378,16070019947349336035,16370005042721373490,4334730011736004808,16137292450416520268,3310344530888219088,14030880770236153092,4818758229468951748,16775864885768486866,3137958004608253904,5408344320177339691,17951176788273192779,4912858433539014033,10092227204775398284,10109452566551952765,4818652912324283452,14030090264008508360,12878263881905520868,10517229718305158322,2335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w184,w283,w2,w112,w46,w172,w206],[w207,w184,w283,w2,w112,w46,w172],[w162,w184,w283,w2,w24,w46,w172],[w213,w2,w24,w46,w187,w172],[w2,w24,w112,w187,w117,w172],[w2,w24,w112,w46,w187,w172,w156],[w2,w24,w112,w46,w187,w156],[w215,w2,w24,w112,w46,w187],[w2,w112,w46,w187,w172,w206],[w162,w2,w24,w46,w187,w172],[w2,w24,w112,w187,w172,w242],[w162,w184,w2,w24,w46,w393],[w184,w2,w112,w46,w172,w352],[w184,w2,w112,w46,w352],[w79,w213,w184,w46,w172],[w79,w184,w112,w46,w172,w156],[w79,w184,w112,w46,w156],[w184,w2,w24,w46,w172,w394],[w168,w184,w2,w24,w46,w172],[w213,w184,w2,w24,w46,w172,w156],[w213,w184,w2,w24,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 463 [8902635896386923372,4359839442692508812,4818848939177962572,5408483725686819971,3311476422401018635,795812544842189748,852356790956850685,16482685213026757692,13020100843082657968,16137573881839926196,14684854297030602834,16079308562795023291,12993693389025049552,5407621709134310896,2518843519434838751,7290759189497165855,3311474025094927071,17632207491027520389,12487122920460660514,15327074189041775695,17353711629664303834,15327069904794797101,14752860890428256464,15049150748152616132,3313471610294496176,12952560047082364837,17605379132037656752,18217306774678735650,13021226701979126562,13524516057589539520,3428697209519803899,12839496506213606130,1202668619297435872,12950056596585827032,9821503648294753475,5409246540967398653,3110859231148560715,1347334589405250225,14466102872987971976,12483497741034631864,10100214470328159262,6785536142296714283,10159324214950829643,3137930921396415485,10136350052900899883,12483042741418941995,3321618791374986827,12803079646536092491,5410147725405262514,13313406594923938123,13313406594822226610,6785550992987078162,3425070305023696459,13295950683811406527,14391167619507410100,13247289654408103622,3331718341617500850,15183901794926276413,13970412278650225587,17926629081142865395,14614949159706894225,3137916085727442104,1005627350033582891,206757662]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w213,w215,w184,w2,w24,w46],[w213,w184,w2,w46,w172,w206],[w215,w184,w24,w112,w46,w117],[w184,w2,w112,w46,w117,w172,w206],[w162,w184,w2,w24,w46,w117,w172],[w184,w2,w24,w284,w46,w172],[w184,w2,w24,w112,w46,w172,w188],[w184,w2,w24,w112,w46,w188],[w118,w215,w184,w24,w112,w46],[w118,w184,w2,w112,w46,w172,w206],[w162,w118,w184,w2,w24,w46,w172],[w158,w184,w2,w112,w46,w172,w156],[w158,w184,w2,w112,w46,w172],[w162,w184,w2,w24,w46,w156],[w168,w184,w2,w24,w46,w172,w156],[w158,w184,w2,w112,w46,w156],[w168,w184,w2,w24,w46,w156],[w184,w2,w24,w395,w46,w172],[w162,w184,w2,w46,w44,w172],[w212,w184,w2,w112,w46,w172],[w184,w2,w112,w46,w206,w242],[w184,w2,w161,w24,w46,w172],[w3,w2,w112,w46,w172,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 471 [1045599028387983147,17506705258392919948,14614949163434979115,3110734942813074616,7812808205771942731,18244890416944184879,18302037332320027693,3183186165907819660,2518127114820992060,15326364481650569035,6777342097532046042,3310905153260817995,5971574223933279732,1004917434869077981,10091172015028235037,4254506621736815676,827513874016840491,14028907125566267147,18068251347951743667,12953391991456728621,7124567873451782382,2227912889528924354,3133798656091841247,2174021610748863199,17488092130207313227,17488296260882542370,5971611005122194321,4354104463743511326,11887275603131785951,7124621057888621103,12370260066822912983,13742654794800020859,17533321619562387198,15803940045672472476,1612189907881365019,4451295839421164673,4407682158448050540,16129553302109596987,8515728419482796319,14929216347887526623,13314170665122016755,2247856290136949010,4032783109569299139,5971700117453529311,7124666220513317148,16070864338845394431,3598783882673912674,13339541091790062367,8205423478621000370,17614386520687041242,2823178000860655602,18330459067597026015,5425565946661893677,3115148623857073292,5425566019389979435,13453310606741589807,18233679682663814906,17343873296475676669,13297098690099470614,18162942234278673082,1000635304108699602,17354870687996138207,9804684092376956429,7823929003623820203,18037725321589722365,11285013773060765725,14655521767368250079,9037752545808100854,8028857362104024428,13541175368870382017,16463888235511918687,19208912429562529]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w3,w2,w112,w46,w216],[w162,w3,w2,w112,w46,w352],[w190,w3,w2,w112,w46,w172,w352],[w113,w2,w112,w46,w352],[w110,w2,w112,w46,w352],[w3,w2,w396,w112,w46,w352],[w190,w3,w2,w112,w46,w352],[w79,w3,w112,w46,w172,w218],[w79,w3,w112,w46,w218],[w162,w79,w3,w196,w46,w172],[w168,w79,w3,w112,w46,w172],[w79,w3,w112,w46,w172,w188],[w79,w3,w112,w46,w188],[w162,w79,w3,w112,w46,w156],[w79,w3,w164,w112,w46,w172,w156],[w79,w3,w164,w112,w46,w172],[w168,w79,w3,w112,w46,w172,w156],[w79,w3,w164,w112,w46,w156],[w168,w79,w3,w112,w46,w156],[w213,w3,w196,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 353 [13503514528473592292,3107037221424425910,18773835131250206,12745541755733324982,12878675676012156082,5626316528377998194,1289355378586377868,2167891812542401390,12473512046377611750,3110584384119057195,16336327485484056439,12875820861766738929,16336327485484056322,13218824345481296593,13835590279771714738,16337575871517188792,12891765331871415907,7053395568328719970,11244972659984706334,3119669815957760811,3119634769267866718,6874958929932182571,7197520465502979693,7112002674044560446,2189280147576622142,5425535737288372916,1013312882708523846,3132022594852703019,270980631593944128,13020665987747406512,3102490537198007236,300399958151609358,13461731068219370244,13126734170350203570,17489855455502754996,12514688020205246253,3126822735809293809,13020674886786031406,10019994080537522868,43]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w110,w2,w24,w112,w285,w172],[w3,w2,w112,w46,w285,w172,w206],[w162,w3,w2,w24,w46,w285,w172],[w3,w2,w24,w112,w46,w172,w287],[w3,w2,w24,w112,w46,w287],[w397,w3,w2,w112,w46,w172,w206],[w217,w3,w196,w2,w112,w46,w218],[w110,w2,w24,w112,w46,w218],[w217,w3,w2,w112,w46,w218],[w158,w3,w196,w2,w112,w46,w172],[w162,w3,w196,w2,w24,w46,w156],[w288,w3,w2,w24,w112,w46,w156],[w158,w3,w196,w2,w112,w46,w156],[w168,w3,w196,w2,w24,w46,w156],[w162,w3,w196,w2,w46,w206],[w3,w196,w2,w161,w24,w46,w172],[w3,w2,w112,w46,w219,w172,w206],[w220,w3,w2,w24,w112,w46,w172],[w398,w3,w2,w112,w46,w172,w206],[w168,w3,w2,w112,w46,w44,w172],[w158,w213,w3,w2,w112,w46,w172],[w158,w213,w3,w2,w112,w46,w156],[w213,w3,w2,w24,w164,w46,w156],[w212,w213,w3,w2,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 204 [9509011736163498939,13527418803765424358,1006623835408949471,15054205404306399198,13199480670340744181,12974848448052577340,1027881106827624126,2021116635899118592,5408414393738476604,17430769003243988620,3179058414288428931,1008700478826757164,2373976704964593918,17676554920899414812,17489385998662031149,14123291663533070125,8107287938316761542,3311640778315265088,3100778873318404120,14178676083796312799,273438506308371443,16716851536800691152,8268467618061328539,14105678266098180848,2284782945514557139,12825216959746671291,7098481338511164127,150810442]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w230,w213,w3,w2,w46,w172,w206],[w213,w3,w2,w112,w46,w206,w242],[w118,w215,w3,w24,w112,w117],[w118,w3,w2,w112,w117,w172,w206],[w158,w3,w2,w112,w46,w117,w172],[w158,w3,w2,w112,w46,w117,w156],[w3,w2,w399,w112,w44,w172],[w162,w3,w2,w112,w117,w44,w172],[w400,w3,w2,w112,w44,w172],[w3,w2,w112,w46,w172,w356],[w3,w2,w399,w112,w46,w172,w206],[w162,w3,w2,w112,w46,w117,w206],[w113,w2,w24,w399,w46,w172],[w3,w2,w24,w112,w46,w172,w289],[w3,w2,w24,w112,w46,w289],[w3,w161,w24,w112,w46,w117,w172],[w319,w3,w2,w112,w46,w172],[w3,w2,w284,w112,w46,w172,w206],[w118,w160,w3,w2,w112,w46,w172],[w118,w160,w3,w2,w112,w46,w188],[w160,w3,w2,w112,w46,w172,w188],[w160,w3,w2,w112,w46,w172],[w162,w3,w2,w24,w112,w46,w188],[w113,w2,w24,w112,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 250 [15943834354331674106,15185537441799227439,12746950747037131469,148410931165767858,2374574821866865348,810912634829996559,16098856512508373515,16934045734029649026,16951829055064992422,13143676031505576422,17356660102969735352,4681144095652036776,4335571211565918990,13021048975628389163,17344505568974029044,13020971884517985088,4340195379392995172,4354527569862413116,3311978470508430047,14463512203024049365,13540988131783651777,550510434796186811,4969147056113383610,13239579648524807036,16451929533763930791,3428348048807557056,17442296508835645684,2375792699815786541,1598201413471756156,16937546684678773547,1133684646663687950,13348537485338343620,12656724668910]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w160,w3,w2,w112,w46,w188],[w3,w2,w24,w292,w112,w46,w188],[w189,w3,w2,w24,w112,w46,w188],[w118,w158,w3,w2,w112,w46,w172],[w118,w158,w3,w2,w112,w46,w156],[w118,w230,w215,w3,w24,w112],[w118,w230,w3,w2,w112,w172,w206],[w162,w118,w3,w2,w112,w46,w206],[w162,w118,w230,w3,w2,w24,w172],[w118,w3,w161,w24,w112,w46,w172],[w401,w158,w3,w2,w112,w46,w156],[w162,w3,w2,w112,w46,w44,w156],[w3,w2,w164,w112,w46,w44,w172],[w212,w3,w2,w112,w46,w156],[w3,w2,w112,w46,w155,w172,w156],[w402,w158,w3,w2,w112,w46,w156],[w162,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w164,w112,w46,w172],[w168,w158,w3,w2,w112,w46,w172],[w158,w3,w2,w112,w46,w156,w242],[w296,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w112,w46,w172,w318],[w157,w158,w3,w2,w112,w46,w172],[w158,w3,w2,w194,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 213 [14397654729998005263,14424453887034928631,8659843805295248095,17442432758256426876,17792570036930226976,17488993439965288493,16978580688237951021,8010852805914666484,14173587505611454413,15984046788048705122,10516671625107258074,3310390020735921254,1814371041031240729,15937013086116025055,5071861975071429343,7175042476339814218,14395188101065520940,3184313803144343219,3392423000287508292,348905739567239885,13794541827623423788,10583307589134310364,6121152518107085781,3110840934908812240,17595390848918905567,3311996063005814560,3312559012801863544,3310919821728812953,17333206263767414441,2375582211827435821,10821574657888129759,5104]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w158,w3,w2,w112,w46,w298,w172],[w200,w158,w3,w2,w112,w46,w172],[w230,w158,w3,w2,w112,w46,w172],[w162,w158,w3,w2,w112,w46],[w158,w3,w2,w112,w46,w242],[w162,w230,w3,w2,w24,w46,w156],[w3,w2,w161,w24,w112,w46,w156],[w3,w161,w24,w112,w46,w156],[w162,w3,w2,w24,w164,w46,w156],[w207,w3,w2,w164,w112,w46,w156],[w207,w3,w2,w112,w46,w156,w318],[w319,w3,w2,w112,w46,w172,w156],[w3,w2,w164,w112,w46,w44,w156],[w168,w3,w2,w112,w46,w44,w156],[w3,w2,w112,w46,w155,w156],[w158,w3,w403,w2,w112,w46,w156],[w404,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w194,w112,w46,w156],[w233,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w112,w46,w298,w156],[w200,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w299,w112,w46,w156],[w158,w3,w2,w15,w112,w46,w156],[w158,w12,w3,w2,w112,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 238 [13343585295271900207,1572258262177480368,17401749212375222735,16073650524873804077,11813521406686912146,1931945481593741757,1137490940636525279,1084824417586987762,3310392158257619186,14496520261793722361,3310905193958179320,16802349858173250791,15050867693720464492,1007770438168606409,11241018120263855261,7839634221333405548,11736217944927998687,195223647339863808,435083030456722103,17812007198527860619,14922381662745934125,11165200612720428541,15295036633946532908,13776778506617812180,3182922399649640701,1733903523900474127,3313913614237660190,3310922680864931866,11736215838833496378,5345196816203128308,3526354732241317932,14338605393518558252,11736124042738544114,1225410806729019143,236486672]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w158,w113,w2,w112,w46,w156],[w158,w184,w3,w2,w112,w46,w156],[w158,w3,w2,w112,w46,w42,w156],[w110,w158,w2,w112,w46,w156],[w158,w111,w3,w2,w112,w46,w156],[w158,w3,w2,w112,w46,w156,w405],[w158,w406,w3,w2,w112,w46,w156],[w158,w3,w141,w2,w112,w46,w156],[w158,w127,w3,w2,w112,w46,w156],[w158,w3,w2,w307,w112,w46,w156],[w230,w158,w3,w2,w112,w46,w156],[w158,w3,w2,w164,w112,w46,w156],[w158,w3,w2,w164,w112,w46],[w168,w158,w3,w2,w112,w46,w156],[w168,w158,w3,w2,w112,w46],[w158,w3,w2,w112,w235,w46,w156],[w158,w3,w2,w112,w46,w156,w318],[w158,w3,w2,w112,w46,w318],[w313,w158,w3,w2,w112,w46,w156],[w157,w158,w3,w2,w112,w46,w156],[w157,w158,w3,w2,w112,w46],[w168,w230,w3,w2,w24,w46,w156],[w110,w2,w24,w164,w112,w46,w156],[w3,w24,w164,w112,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 260 [13631853749894046088,17442368502049120991,18005637057664101664,17492412692180296144,17442175397983664685,16072811121028880941,1351863311214124962,17442189765954952990,1018091497899961376,4806148947234521825,18147362309225504556,3186347269655841581,1081443450687007808,12889069934578163554,12889208872508776216,9157645099516767739,16946467906727649523,15370683470941696527,13618978666206697979,13122921810751562463,11468467010648715999,13770932278251289561,13662227059029439164,14041961113331090143,1090148021932994036,1062061359708967922,7052626218844857055,18148329483438599676,1568061001088559917,7065985285122515423,1090139593647525676,7345950576385934066,16078116816238473743,3312611789201536962,16081336188298719644,1115952568338664130,17442159954854948338,16078123077511134253,17442196124359260322,7066107330745733048,14264230918031905503,3173680905935827679,919542652182852614]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w79,w3,w24,w164,w112,w46,w156],[w3,w2,w214,w164,w112,w46,w156],[w278,w3,w2,w164,w112,w46,w156],[w407,w3,w2,w164,w112,w46,w156],[w3,w2,w24,w164,w112,w46,w239],[w158,w3,w2,w24,w164,w112,w46],[w168,w3,w2,w24,w164,w46,w156],[w168,w3,w161,w24,w112,w46,w156],[w168,w3,w2,w194,w112,w46,w156],[w168,w184,w3,w2,w24,w46,w156],[w168,w110,w2,w24,w112,w46,w156],[w3,w24,w112,w29,w46,w156,w318],[w3,w2,w214,w112,w46,w156,w318],[w3,w2,w24,w112,w46,w239,w318],[w158,w3,w2,w24,w112,w46,w318],[w319,w3,w2,w24,w112,w46,w156],[w319,w3,w2,w112,w46,w156],[w3,w2,w24,w310,w112,w46,w156],[w3,w2,w24,w279,w112,w46,w156],[w3,w2,w112,w46,w172,w241],[w162,w230,w3,w2,w44,w172],[w3,w2,w161,w112,w46,w44,w172],[w408,w3,w2,w112,w46,w206],[w162,w230,w3,w2,w46,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 190 [3101904811270815808,16072185723275193847,15194969405792320050,16126314877707628017,17339753501854466242,17997178916306913069,16086063954779900461,16114774401235154114,15608647244684898674,17404671894001414378,16081335790311525677,15463964426333259218,5192079461278872260,2375036236327948109,200553973870992128,17491983988299940592,14340783669127294162,8389163575334940146,16116345365409312240,2181914548754883713,4379172200023465515,13680914407058443178,3310908245468970682,11212773333108760633,14429302568692444268,14106615191336651209,17357928524152886212,705307653211765891]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w3,w2,w112,w46,w409,w206],[w230,w3,w2,w161,w24,w46,w172],[w410,w3,w2,w24,w112,w172],[w52,w3,w2,w46,w188,w206],[w52,w3,w2,w46,w156,w206,w318],[w157,w52,w3,w2,w46,w156,w206],[w207,w52,w3,w2,w46,w156,w318],[w52,w3,w24,w29,w46,w156,w318],[w52,w3,w2,w24,w46,w239,w318],[w52,w158,w3,w2,w24,w46,w318],[w52,w319,w3,w2,w24,w46,w156],[w158,w3,w4,w29,w46,w102,w156],[w245,w3,w4,w2,w46,w102,w206],[w3,w4,w24,w320,w46,w156],[w411,w3,w4,w24,w46,w156],[w3,w4,w142,w214,w24,w46,w156],[w3,w4,w142,w24,w46,w156,w239],[w268,w3,w4,w142,w24,w46,w156],[w158,w3,w4,w142,w24,w46,w156],[w104,w3,w4,w214,w24,w46,w156],[w104,w3,w4,w24,w46,w156,w239],[w268,w104,w3,w4,w24,w46,w156],[w158,w104,w3,w4,w24,w46,w156],[w3,w4,w24,w29,w46,w188,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 162 [13893840989902040172,8655337970720573126,14265988745388023677,13247289990878837691,14897545565028599774,13030278971909584582,18208021380656052665,17329057504224320482,1082233600077434157,3312872706032925106,17358158242307161229,11325976066537878672,13595360934900716255,14682642515136988268,14067496755906496203,13631829629739383754,13385871501712764409,15476974960224952130,16087620570965683707,1099641713976368850,2737499138753979]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w3,w4,w29,w46,w44,w243,w156],[w158,w3,w4,w29,w46,w243,w156],[w3,w4,w2,w46,w352,w243,w239],[w79,w3,w4,w46,w243,w156,w239],[w323,w4,w24,w29,w46,w172,w156],[w323,w4,w24,w29,w46,w156],[w323,w4,w2,w29,w46,w172,w206],[w323,w4,w2,w24,w46,w172,w239],[w245,w323,w4,w2,w24,w46,w172],[w3,w4,w24,w29,w244,w46,w172],[w3,w4,w24,w29,w37,w46,w188],[w325,w3,w4,w24,w29,w172,w156],[w412,w3,w4,w24,w29,w46,w156],[w3,w4,w29,w37,w46,w44,w156],[w158,w3,w4,w29,w37,w46,w156],[w3,w4,w24,w37,w46,w107,w156],[w96,w3,w4,w24,w37,w46,w156],[w325,w3,w4,w24,w29,w156],[w245,w3,w4,w2,w37,w46,w206],[w325,w3,w4,w2,w29,w172,w206],[w412,w3,w4,w2,w29,w46,w206],[w325,w3,w4,w2,w24,w172,w239],[w412,w3,w4,w2,w24,w46,w239],[w245,w325,w3,w4,w2,w24,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 88 [13812789327129918863,16915607684413835983,17361289577003560435,7805598293572192541,3198279075237114988,16072834634320459060,4480504260527976930,3236107105046107120,6146901089135252268,14331262422398395103,3388253030563634966,14686749168907175617,8269302]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w3,w4,w24,w29,w46,w413,w156],[w245,w3,w4,w2,w24,w46,w413],[w106,w3,w4,w24,w29,w46,w188],[w106,w3,w4,w29,w46,w44,w156],[w158,w106,w3,w4,w29,w46,w156],[w106,w3,w4,w24,w46,w107,w156],[w96,w106,w3,w4,w24,w46,w156],[w245,w106,w3,w4,w2,w46,w206],[w245,w3,w4,w2,w29,w46,w352],[w245,w3,w4,w2,w46,w352],[w245,w79,w3,w4,w29,w46,w156],[w245,w79,w3,w4,w46,w156],[w245,w79,w3,w4,w2,w46,w239],[w118,w3,w4,w29,w117,w172,w206],[w158,w3,w4,w29,w46,w117,w172],[w158,w3,w4,w29,w46,w117,w156],[w245,w3,w4,w2,w46,w117,w206],[w96,w3,w4,w29,w117,w172,w206],[w245,w3,w4,w29,w46,w117,w206],[w400,w96,w3,w4,w24,w29,w172],[w3,w4,w24,w29,w46,w239,w318],[w160,w3,w4,w2,w29,w46,w172],[w245,w3,w4,w2,w24,w46,w188],[w160,w3,w4,w2,w29,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 61 [16134977022218492715,17617874375966736641,6423210214756381,17951875978290539307,708082262516630800,11033248492064673755,15749614688205923039,2653811350]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w118,w158,w3,w4,w29,w46,w172],[w118,w158,w3,w4,w29,w46,w156],[w245,w118,w3,w4,w2,w46,w206],[w118,w160,w3,w4,w29,w46,w172],[w118,w160,w3,w4,w29,w46,w188],[w160,w3,w4,w29,w46,w172,w188],[w3,w4,w24,w29,w46,w188,w239],[w245,w3,w4,w24,w29,w46,w188],[w3,w4,w24,w29,w46,w188,w374],[w375,w3,w4,w24,w29,w46,w188],[w160,w3,w4,w29,w46,w188],[w3,w4,w24,w328,w29,w46,w188],[w245,w118,w3,w4,w29,w46,w206],[w401,w158,w3,w4,w29,w46,w156],[w245,w158,w3,w4,w2,w46,w156],[w245,w158,w3,w4,w2,w29,w46],[w174,w3,w4,w2,w29,w46,w156],[w158,w3,w4,w15,w29,w46,w156],[w158,w12,w3,w4,w29,w46,w156],[w110,w158,w4,w2,w29,w46,w156],[w158,w3,w151,w4,w29,w46,w156],[w158,w18,w3,w4,w29,w46,w156],[w158,w3,w4,w141,w29,w46,w156],[w158,w127,w3,w4,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 77 [18424042834976498399,2867353563860407632,11222457863670567391,8970138673680788635,1094652760786268431,17473067351145189617,1143401888673192774,16194217680676327689,2157785169840188912,17500740959161475002,1081161963899146322,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w174,w3,w4,w29,w46,w172,w156],[w333,w4,w24,w29,w46,w172,w156],[w245,w3,w4,w29,w46,w44,w156],[w3,w4,w29,w46,w155,w172,w156],[w402,w158,w3,w4,w29,w46,w156],[w390,w158,w3,w4,w29,w46,w156],[w245,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w156,w242],[w296,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w172,w318],[w157,w158,w3,w4,w29,w46,w172],[w414,w3,w4,w24,w29,w46,w156],[w3,w4,w24,w29,w46,w254,w156],[w319,w3,w4,w29,w46,w172,w156],[w3,w4,w29,w46,w44,w156,w249],[w407,w3,w4,w29,w46,w156,w249],[w3,w4,w214,w29,w46,w156,w249],[w158,w3,w4,w29,w46,w156,w249],[w174,w3,w4,w24,w29,w46,w156],[w174,w3,w4,w29,w46,w156],[w3,w4,w24,w29,w46,w249,w318],[w157,w3,w4,w24,w29,w46,w249],[w333,w4,w24,w29,w46,w156],[w3,w4,w24,w266,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 105 [11664133407470057743,356592524750502396,16095634106608579854,16347803801516636642,2158823108850671450,3310237531814039530,1145027696565531550,18010703409785466963,17798247700200664877,1139179744344072080,18298934049554911241,1152690602649787165,1085435611262718201,16133005488125132281,3476201333168124419,1082263654732967067,16077476857117607161,3101026896557503491]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w250,w3,w4,w29,w46,w44,w156],[w407,w250,w3,w4,w29,w46,w156],[w250,w3,w4,w214,w29,w46,w156],[w158,w250,w3,w4,w29,w46,w156],[w250,w3,w4,w24,w29,w46,w318],[w157,w250,w3,w4,w24,w29,w46],[w3,w4,w29,w46,w155,w156],[w158,w3,w403,w4,w29,w46,w156],[w404,w158,w3,w4,w29,w46,w156],[w278,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w415,w29,w46,w156],[w416,w158,w3,w4,w29,w46,w156],[w158,w3,w417,w4,w29,w46,w156],[w233,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w298,w156],[w200,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w299,w29,w46,w156],[w158,w3,w4,w1,w29,w46,w156],[w158,w50,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w418,w46,w156],[w158,w30,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w46,w42,w156],[w110,w158,w4,w29,w46,w156],[w158,w111,w3,w4,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 119 [13979700232052756908,4464760337232813850,13777076267721678704,5877744337866847570,3526406623526588174,17501270799014753616,18100775150887600189,278970305854066477,12817192029127699451,1081161951063588346,4464680343097827155,1431864370983591904,15204679214733772992,81414373899180762,3548261590905192705,5854100137614513119,1536257218730922975,1224082880988253982,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w158,w3,w4,w29,w46,w156,w405],[w158,w406,w3,w4,w29,w46,w156],[w158,w3,w57,w4,w29,w46,w156],[w105,w158,w3,w4,w29,w46,w156],[w158,w3,w87,w4,w29,w46,w156],[w91,w158,w3,w4,w29,w46,w156],[w158,w100,w3,w4,w29,w46,w156],[w158,w3,w277,w4,w29,w46,w156],[w391,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w95,w29,w46,w156],[w158,w3,w4,w29,w46,w107,w156],[w96,w158,w3,w4,w29,w46,w156],[w108,w158,w3,w4,w29,w46,w156],[w158,w3,w4,w29,w235,w46,w156],[w158,w3,w4,w29,w46,w156,w318],[w158,w3,w4,w29,w46,w318],[w313,w158,w3,w4,w29,w46,w156],[w157,w158,w3,w4,w29,w46,w156],[w157,w158,w3,w4,w29,w46],[w3,w4,w214,w29,w46,w156,w318],[w158,w3,w4,w24,w29,w46,w318],[w319,w3,w4,w24,w29,w46,w156],[w319,w3,w4,w29,w46,w156],[w245,w3,w4,w2,w46,w44,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 129 [652773653672427745,10465793873308750815,13924561685665420255,17582580578731758559,17303919517857955869,22287083294888509,12816983009800413919,2584789263248932349,1083450993521343989,8231999924841739521,1811537031306821105,18096553615622648287,16217234595084563728,1220476664601768208,1089066128837046543,1222339516403277649,17514236103409673183,17370120911102873104,17370202408058163061,563758494670570045,79044850530251294,3527992231037240656]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w212,w3,w4,w2,w29,w46,w239],[w212,w3,w4,w2,w46,w239],[w3,w4,w2,w252,w29,w46,w172],[w245,w3,w4,w2,w46,w107,w206],[w414,w3,w4,w2,w29,w46,w206],[w414,w3,w4,w2,w46,w206],[w245,w96,w3,w4,w2,w46,w206],[w245,w3,w4,w419,w2,w46,w206],[w420,w245,w3,w4,w2,w46,w206],[w245,w3,w4,w2,w46,w421,w206],[w369,w245,w3,w4,w2,w46,w206],[w414,w3,w4,w2,w24,w46,w239],[w245,w3,w4,w2,w24,w46,w254],[w245,w158,w3,w4,w2,w46,w239],[w402,w245,w3,w4,w2,w46,w239],[w349,w4,w2,w24,w46,w172,w239],[w207,w3,w4,w2,w46,w239,w422],[w174,w3,w4,w2,w46,w172,w239],[w350,w3,w4,w2,w24,w172,w239],[w207,w423,w3,w4,w2,w46,w239],[w158,w3,w4,w2,w46,w239,w242],[w207,w3,w4,w2,w46,w239,w424],[w319,w3,w4,w2,w46,w172,w239],[w245,w425,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 60 [15914367515824788239,660553462579261441,5570368814016302828,3394885975384517868,233608704029487575,18095353365536037675,17999130543667797808,5570350050391561021,7643]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w3,w4,w2,w46,w216,w206],[w3,w4,w2,w46,w172,w216,w258],[w3,w4,w2,w46,w216,w258],[w3,w4,w2,w46,w352,w426,w206],[w207,w3,w4,w2,w46,w352,w426],[w3,w4,w2,w266,w46,w172,w352],[w427,w3,w4,w2,w46,w352,w206],[w207,w427,w3,w4,w2,w46,w352],[w245,w3,w4,w2,w46,w352,w239],[w3,w4,w2,w46,w352,w426,w239],[w174,w3,w4,w2,w24,w46,w352],[w3,w4,w2,w24,w266,w46,w352],[w3,w4,w2,w266,w46,w352],[w427,w3,w4,w2,w46,w352,w239],[w110,w4,w2,w46,w352,w239],[w3,w4,w2,w46,w352,w239,w422],[w423,w3,w4,w2,w46,w352,w239],[w79,w3,w4,w46,w188,w206],[w79,w3,w4,w46,w172,w188,w258],[w79,w3,w4,w46,w188,w258],[w79,w3,w4,w46,w156,w249,w206],[w207,w79,w3,w4,w46,w156,w249],[w79,w3,w4,w266,w46,w172,w156],[w79,w250,w3,w4,w46,w156,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 139 [5610318885303344091,6588022357302696923,15815532325903260635,3099235963297885659,13669182275201129435,986537563981524994,15792764738408762187,5465983149206188512,15809869869754290507,3103822153111559979,13669038111786336475,13176891209826874045,8939323636248702248,14329818164563393970,13847208769952545223,13230570596350013945,11021]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w207,w79,w250,w3,w4,w46,w156],[w245,w79,w3,w4,w46,w156,w239],[w3,w4,w24,w353,w46,w156],[w79,w3,w4,w46,w156,w249,w239],[w268,w79,w3,w4,w46,w156,w249],[w79,w174,w3,w4,w24,w46,w156],[w79,w3,w4,w24,w266,w46,w156],[w79,w3,w4,w266,w46,w156],[w79,w250,w3,w4,w46,w156,w239],[w268,w79,w250,w3,w4,w46,w156],[w110,w79,w4,w46,w156,w239],[w79,w3,w4,w46,w156,w239,w422],[w79,w423,w3,w4,w46,w156,w239],[w3,w4,w2,w148,w117,w172,w206],[w3,w4,w2,w46,w356,w206],[w351,w3,w4,w46,w117,w172,w206],[w160,w3,w4,w2,w148,w46,w172],[w256,w3,w4,w2,w24,w46,w188],[w160,w3,w4,w2,w148,w46,w188],[w256,w118,w3,w4,w2,w46,w206],[w158,w3,w4,w2,w148,w46,w172],[w256,w3,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w148,w46,w156],[w256,w3,w4,w2,w148,w46,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 145 [12999157364086190299,3130762904835736242,7350070249974100663,3310193191733682076,10446013546938182559,3102332229233324188,3110662755744153643,11262177760219179995,11253329300317976279,15842338901497617841,12879651166214908945,5466203552287555021,6619125204798623051,15122966266697108827,12868704784090998721,16109852870723837425,11481286703060814033,265412359]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w256,w3,w4,w2,w46,w206],[w256,w3,w4,w2,w24,w46,w258],[w160,w3,w4,w2,w46,w172,w258],[w207,w3,w4,w2,w46,w188,w374],[w207,w375,w3,w4,w2,w46,w188],[w160,w3,w4,w2,w46,w188,w206],[w327,w3,w4,w2,w24,w46,w188],[w3,w4,w2,w24,w428,w46,w188],[w160,w3,w4,w2,w46,w188,w258],[w429,w160,w3,w4,w24,w46,w188],[w3,w4,w2,w24,w46,w262,w156],[w256,w3,w4,w2,w46,w206,w258],[w3,w4,w2,w46,w430,w172,w206],[w118,w351,w3,w4,w46,w172,w206],[w174,w3,w4,w2,w46,w156,w206],[w3,w4,w179,w24,w46,w156,w249],[w207,w3,w4,w2,w46,w249,w239],[w207,w174,w3,w4,w2,w46,w156],[w207,w3,w4,w179,w46,w156,w249],[w207,w3,w4,w431,w46,w156,w249],[w207,w3,w4,w2,w46,w352,w249],[w207,w3,w4,w2,w46,w355,w156],[w207,w3,w4,w2,w46,w249,w318],[w207,w157,w3,w4,w2,w46,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 88 [5570281613295348972,12874649894375071100,13382806712996539833,8948004521552784882,12750218153049669106,348964889171123058,17325519681155312498,5998217119087153981,13847209240982057184,3737920552513024505,12966390515920539062,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w333,w4,w2,w24,w46,w156,w206],[w207,w333,w4,w2,w24,w46,w156],[w333,w4,w2,w24,w46,w172,w239],[w158,w333,w4,w2,w24,w46,w172],[w3,w4,w2,w266,w46,w156,w206],[w207,w3,w4,w2,w266,w46,w156],[w158,w3,w4,w2,w266,w46,w172],[w250,w3,w4,w179,w24,w46,w156],[w207,w250,w3,w4,w2,w46,w239],[w207,w432,w3,w4,w2,w46,w156],[w207,w250,w3,w4,w179,w46,w156],[w207,w250,w3,w4,w431,w46,w156],[w207,w250,w3,w4,w2,w46,w352],[w207,w250,w3,w4,w2,w46,w318],[w207,w157,w250,w3,w4,w2,w46],[w158,w3,w4,w2,w433,w46,w156],[w3,w4,w2,w46,w155,w156,w206],[w212,w3,w4,w2,w46,w156,w239],[w3,w4,w2,w46,w155,w172,w239],[w3,w4,w434,w24,w46,w156],[w158,w3,w4,w2,w46,w206,w318],[w157,w158,w3,w4,w2,w46,w206],[w319,w3,w4,w2,w46,w156,w206],[w207,w3,w178,w2,w46,w156,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 83 [14354062189932431403,12451111338862901962,14988228869145931965,15835493849045529265,3102339964170076379,15802410203757010800,15208146822029574875,2295522285937954614,17703787226757778868,11190042878894099265,155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w207,w3,w265,w2,w46,w156,w318],[w207,w3,w4,w179,w46,w156,w318],[w207,w3,w4,w2,w46,w239,w318],[w207,w3,w4,w2,w46,w356,w156],[w207,w158,w3,w4,w2,w46,w318],[w158,w3,w4,w2,w238,w46,w172],[w158,w334,w4,w2,w24,w46,w172],[w158,w3,w4,w2,w24,w46,w435],[w158,w3,w4,w2,w24,w46,w216],[w3,w178,w2,w24,w46,w156,w318],[w3,w4,w179,w24,w46,w156,w318],[w207,w319,w3,w4,w2,w46,w156],[w174,w39,w3,w4,w2,w46,w156],[w3,w4,w436,w24,w46,w156,w249],[w3,w4,w2,w24,w46,w330,w156],[w3,w2,w214,w112,w46,w156,w249],[w3,w4,w2,w24,w314,w156,w249],[w3,w4,w2,w214,w46,w156,w422],[w174,w3,w4,w2,w46,w156,w239],[w268,w174,w3,w4,w2,w46,w156],[w174,w3,w4,w2,w24,w46,w318],[w157,w174,w3,w4,w2,w24,w46],[w333,w4,w2,w214,w24,w46,w156],[w333,w4,w2,w24,w46,w156,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 105 [9456979435464924059,16089959444129886722,4465657538419734579,14644316402897067427,13516110681770868140,12915743821559085492,16123799194656698882,1092970292780596019,644822907980548553,15059249764853466119,13483668085575332831,16112853683097547250,13382939231462276642,17633284550419299828,10246779329771483197,14423811974448275372,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w268,w333,w4,w2,w24,w46,w156],[w158,w333,w4,w2,w24,w46,w156],[w3,w4,w2,w266,w46,w44,w156],[w407,w3,w4,w2,w266,w46,w156],[w3,w4,w2,w214,w266,w46,w156],[w158,w3,w4,w2,w266,w46,w156],[w3,w4,w2,w24,w266,w46,w318],[w157,w3,w4,w2,w24,w266,w46],[w437,w3,w4,w2,w24,w46,w156],[w250,w3,w4,w436,w24,w46,w156],[w250,w3,w2,w214,w112,w46,w156],[w250,w3,w4,w2,w24,w314,w156],[w3,w4,w2,w46,w155,w156,w239],[w349,w4,w2,w24,w46,w156,w239],[w351,w3,w4,w24,w46,w156,w239],[w350,w3,w4,w2,w24,w156,w239],[w110,w158,w4,w2,w46,w156,w239],[w158,w3,w4,w2,w46,w239,w318],[w157,w158,w3,w4,w2,w46,w239],[w3,w4,w2,w214,w46,w239,w318],[w319,w3,w4,w2,w46,w156,w239],[w388,w3,w4,w24,w46,w156,w239],[w158,w334,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w238,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 75 [13657948908897040427,5425530429948363743,17414376342718710495,10520184288512697149,17643351834656718321,2158825191940456368,15787000831070251888,5610214907678929951,6561115871098455007,4466409448725984589,81056347536]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w268,w158,w3,w4,w2,w46,w318],[w158,w269,w3,w4,w2,w46,w318],[w3,w4,w182,w24,w46,w156,w318],[w3,w4,w2,w24,w46,w271,w318],[w3,w4,w272,w2,w24,w46,w318],[w3,w4,w438,w2,w24,w46,w156],[w319,w269,w3,w4,w2,w46,w156],[w3,w2,w24,w273,w46,w156,w318],[w3,w181,w2,w24,w46,w156,w318],[w268,w319,w3,w4,w2,w46,w156],[w351,w3,w4,w2,w46,w206,w242],[w351,w3,w4,w2,w46,w172,w367],[w439,w386,w4,w2,w172,w206],[w349,w4,w2,w46,w172,w206,w239],[w350,w3,w4,w2,w172,w206,w239],[w245,w3,w4,w2,w46,w206,w422],[w412,w3,w4,w2,w46,w206,w239],[w245,w423,w3,w4,w2,w46,w206],[w245,w3,w4,w2,w46,w239,w367],[w245,w3,w4,w2,w46,w206,w424],[w414,w3,w4,w2,w46,w206,w239],[w245,w255,w3,w4,w2,w46,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 571) (nx := stop_x_5) (decHints stop_P 78 [18028999011325723615,17366406967224164128,2327599270169945149,5426078012824272928,17601156965220699469,2255019236141253693,940668395780320011,4463124266549640207,1685540266710113364,451450256055682015,11313903853387314608,13749148628364035282,3241017029]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15))) ++ ((stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)) ++ (stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21))))) ++ ((((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26))) ++ ((stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)))) ++ (((stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)) ++ (stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38))) ++ ((stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41)) ++ (stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15))) (LevelN_append (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26))) (LevelN_append (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)) (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38))) (LevelN_append (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41)) (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1053 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w357,w4,w2,w24,w42,w172],[w4,w2,w17,w24,w42,w44,w172],[w4,w2,w17,w24,w46,w42,w172,w206],[w4,w2,w17,w46,w42,w172,w206],[w207,w4,w2,w17,w46,w42,w172],[w4,w2,w17,w24,w42,w172,w242],[w4,w2,w24,w358,w46,w42,w172],[w4,w2,w24,w209,w42,w172],[w4,w359,w2,w24,w46,w172],[w4,w2,w24,w46,w42,w172,w211]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 431 [12803948197778754587,2098144210914577457,1016418351949090331,1948857001479024819,1959544483341011742,17897194135242487123,1022513975744240533,12733845530459442699,840859434393230679,800263435281544718,804485286403484171,1005698527507207462,799493571034012344,940833804147202838,11212591879357575384,1637206575686857922,17891759574025886477,18067333034567254797,17637443850800710413,11223243778983248653,14022972462678836424,3352569861322555316,12768699432459875203,7748560854334525792,1031917067585659403,1011918177027446939,827368965129351350,13454419456487542963,7418927449154402999,13890000321965404383,13209009288659098704,845302388430847030,2164892332384792771,10247856528910650299,9157218493331989275,2105913389137075705,2169343252131598563,15218197292194168523,16379609312887250225,5527602064323638464,3713139257527808483,6139931844817945400,9903287483808384760,6354834354102681515,9442976127215782019,3873076697173]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w4,w2,w24,w46,w42,w211],[w16,w4,w2,w24,w46,w42,w172,w206],[w16,w4,w2,w46,w42,w172,w206],[w207,w16,w4,w2,w46,w42,w172],[w213,w4,w2,w24,w46,w42,w172],[w118,w4,w2,w24,w112,w42,w172],[w4,w2,w24,w112,w46,w42,w172,w156],[w4,w2,w24,w112,w46,w42,w156],[w215,w4,w2,w24,w112,w46,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 436 [9475774279824455736,16010499034845809539,9168854828656801922,2175493968670729980,2400325200462393829,1428750950935011323,3887466269530699789,13382868071625058317,17636325868731417129,7740430076928158631,13900375097801317873,9566992076730587268,1129263372953399519,5497940713326297340,13903190994365395167,14177940454499278747,17778908737234333620,13904981959103674560,827270928873603304,8893114687239360171,13884845817359676942,13164038600158933184,7124894850656678852,17344418684194415558,12955571057557441513,827390999826659520,13190968174482012939,4326757684856172779,12731935345163860859,12748208107253969083,6970359168456437947,7762998702981932815,13191036693172499926,800263093314124720,12782536318268207282,12379823596857962679,10325465300316004495,16626059143260915377,13135643731789513089,3904874646762572644,14800787665751802086,2254937073234270239,4104105251357543672,3350870986201616203,16746745064264743046,7011124716188997650,1016810080564044643,14966745019500024396,36587945908]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w4,w2,w112,w42,w44,w172],[w4,w2,w112,w46,w42,w172,w206],[w230,w4,w2,w24,w42,w172],[w4,w2,w24,w154,w46,w172],[w162,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w112,w42,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 404 [12324957703251933963,795935428161768206,12284618545774176186,11470117471739841297,17866238130997291966,12662726922492538719,795743006914437297,13509568576030296699,13524621648923949995,12369995648535646123,9567981564181721320,998417823499320094,12869988086405885709,1582101377406579657,17887319946132409595,7748364524137966373,16265624925809388459,11651288057092158656,12806602236312095758,2093640688605835703,13411168895567076123,13483226695773958368,1991124427750070795,4368613944750881307,1065958032407403419,14630839264046140171,18213881528634297422,17429124138860621568,5497572425540045783,863548395295126671,13934132800750924207,2092798385115167740,2164907612945992715,4383958999061148027,13886488504016006019,14177544595931508928,2198179623055181253,17344682878196312075,9316837193983037415,9308519007773426271,13238466475594353537,6859179461871110064,13527432893995465568,7748560854334552849,13511391635029303819,11041659]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w79,w2,w112,w46,w42,w172],[w196,w2,w24,w112,w46,w42,w172],[w213,w2,w24,w112,w46,w42,w172],[w118,w2,w24,w112,w42,w172],[w222,w2,w24,w112,w46,w42,w172],[w223,w2,w24,w112,w46,w42,w172],[w2,w24,w112,w46,w42,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 472 [13144453764233957035,7002022554344601195,11868082427067839990,17753519783932261350,11867238619136216901,6993715376772169291,6967263426818173484,822671881616993195,13598236172975057419,9683656050531011788,16576449371624062049,14105468314708066481,12947633484729183475,12745383520754712800,11580632244383364282,13603862305246743371,13131485221680368828,13886302216832902324,14932876482588766387,4326733233906561992,8139992147842610527,12955653489707432891,12748485187005100208,5745301149774707639,7381671434843124443,17747290900237055759,17910643572218772314,8140835474541565463,12463447715775314619,13281642778784133370,5899446324974648240,14685037146854838458,821532060484811446,7474469897116104206,18253616405891677051,13167151388076566154,14752860981496077051,14758238578462084028,14655501222892292972,14712359262140222412,14572534639570430924,14035691897725446076,3223394451094029964,14640124930728095675,14685056114253089995,4381101503579933644,1590276636208319436,16724141961845265503,3323321234392820753,18063685980788535757,16102090502251042333,809549941168609377,15970070023444630332,13958377026738695098,2070755039760489970,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w2,w24,w112,w46,w42,w156],[w401,w2,w24,w112,w46,w42,w172],[w215,w2,w24,w112,w46,w42],[w2,w112,w42,w44,w172],[w45,w2,w112,w46,w42,w172],[w2,w112,w46,w42,w172,w206],[w230,w2,w24,w112,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 446 [13121606732932304225,14294846770511235940,14759071196345609314,14758803277912350194,18217568248487988498,2157349425791678136,2158546323562580759,17730131548241349431,8205372832231074946,13452683286490772166,11982683377212200474,14752867326252247994,9324718839874507116,5431643245206331662,9302204326848071694,1734309271887222801,17757084525092279870,1013565193114642026,7598099710300249900,14659744170922888011,12880550346440438980,18026989821036916912,2878261199713851165,2159601224231248351,584900263172759527,17343828064546044427,12356658824342476829,12434362778555120561,2291314023038484959,142561641689238374,2209995813246696379,13959747920205930993,13294871994545705715,17428071756574030779,4371150116246687724,14661501558198156219,13479531731666268446,14924589521254198447,12461721691857408214,1734318717506735354,10961181847955576350,17637445799353261562,10196676282969606173,15931499811702314929,2169766469580194017,12748197111705731352,827267101141021632,16192605263423568651,4344742959441295280,14680526086416780107,845282400152646835,2158291006505333706,14258594060486036120,12866844606643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w2,w24,w154,w112,w46,w42,w172],[w2,w24,w154,w112,w46,w172],[w163,w2,w24,w112,w46,w172],[w162,w2,w24,w112,w46,w42,w172],[w2,w24,w112,w42,w172,w242],[w159,w2,w24,w112,w46,w42,w172],[w118,w52,w2,w24,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 418 [12732745724747729868,8205502221761953008,12356658893867654640,16072164059117243259,14698619696470605425,12114110709874019531,13344020191194631116,13316179795483797431,18208247575980786144,5461964528546483162,3428080222786076607,5899537439205145801,12786246515483259064,3457635089656029940,16072216706377116857,9358475613702242161,12731936454880263371,14741122434982786992,13596571701447014703,8133302336097136828,13424999640637682877,17897831911852143072,17058634692444235549,9358211568978931888,18195069929257033904,15633648748632006497,12328107039828356619,11581158963449199531,14685056013656375482,16071952048787098572,17343659589712607825,15572868153659693085,10325643487069735697,3175816058628017037,9424833021692807947,11219869355449366545,16249516924880163048,13478107042246359984,4376103817855440907,1707288197262612491,12775810871512369080,850243249066744506,9834590034011966475,14685247710966124235,2160515935098397151,14708224982992490792,10511150552674192444,13527541545347809553,13527530132061453149,17360171159126522810,13501153266548549917,13104267496017825550,16986001579942065627,18067240676390223459,8249784944]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w52,w2,w24,w46,w42,w172,w156],[w52,w2,w24,w46,w42,w156],[w52,w215,w2,w24,w46,w42],[w52,w2,w46,w42,w172,w206],[w52,w2,w24,w42,w172,w242],[w4,w2,w24,w29,w46,w42,w172,w243],[w118,w4,w2,w24,w42,w172,w243],[w4,w2,w24,w46,w42,w243,w156],[w4,w2,w24,w42,w44,w172,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 388 [9683047592660035608,16787194325956225128,9659800822644002177,5268643918524098694,14649307217434822843,14440907435082803304,7018522887550684292,7047395706915277902,2076583826037722390,9364551387928651981,9691325965980409676,16221486738648924414,5524150626629354696,16911545528390486046,16221545711446636672,13179806196899189953,2198297242359019655,1290487099785197243,9779715817522456638,10511392794062862862,9273114746666609398,16078548908912655194,10511168123367569809,13526715081916166698,1018009416504160432,3509191122396549599,11581775806171144971,13150706741142076315,8893320154187309700,3895198229430843320,9566985191498887400,17357580922327368011,7473859391972228090,12758892405340190843,12837435660461128624,3627644784316714528,1923506681520173835,9953547860966079355,766787690936]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w4,w2,w24,w29,w37,w46,w42,w172],[w106,w4,w2,w24,w29,w46,w42,w172],[w118,w4,w2,w24,w29,w42,w172],[w118,w4,w24,w29,w42,w172],[w4,w222,w24,w29,w46,w42,w172],[w223,w4,w24,w29,w46,w42,w172],[w4,w2,w24,w29,w46,w42,w172,w156],[w4,w2,w24,w29,w46,w42,w156],[w4,w24,w29,w46,w42,w172,w156],[w4,w24,w29,w46,w42,w156],[w401,w4,w24,w29,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 478 [7967395339398529206,17699356591611518454,18415043754792917533,11976656763397862921,4231889319175327546,13102784356572606879,3832820629719004624,2158019385837941557,13074225291400131482,3216097599378575793,6535601171568681827,2161342851306466131,1126376953914979322,7895337270011916535,10511232552836362127,8140915001060961638,18031038480064360927,17677401816728801136,16108001421023996701,3700465616563657137,12337082566329054924,2160516018483149491,14821873260187214795,3872028903106368316,13098097994532306117,1066318699124446666,18214153514214843820,14754269245653961787,5115542971758238805,13055849418988540209,12014110030885944534,16362536668878825013,3647649882899156496,15371688455751947091,13813988342433543676,5697426337876988511,13785853908858504432,18064407726061981204,15470247478880586781,13167037356348022268,16208757515034737334,16091797003910111061,7844374662792092097,6138581589348540877,13793049973913245027,15227088110758202934,14780182719062461724,6188214083448000973,2158720458717905375,17513960950839037213,6039853960149677536,17429794411865493983,3544705717637436233,8469223281331733]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w215,w4,w2,w24,w29,w46,w42],[w4,w2,w29,w42,w44,w172],[w45,w4,w2,w29,w46,w42,w172],[w4,w2,w29,w46,w42,w172,w206],[w96,w4,w2,w24,w29,w42,w172],[w96,w4,w2,w24,w42,w172],[w4,w2,w24,w60,w29,w46,w42,w172],[w4,w2,w24,w60,w46,w42,w172],[w246,w4,w2,w24,w29,w46,w42,w172],[w246,w4,w2,w24,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 485 [5626879857864290529,2157755346076133480,2464891855237632922,6138711939080147795,5814639016163794787,1056963035801147934,5884572325731710291,3433120695255518197,15122824534363783363,1536025076948896757,3846622840382006609,16912613487698861109,14669064801885167090,2157758221964200239,12305344644117165355,12474401537215542847,16107670892952944885,15122905878768590033,12347196694991474061,2159997885077101995,11318409237869223739,3445781398598581954,12762671378284470751,7740305375892193046,1517182881023570225,13454397323830300181,16388869156389475930,17680602149814323872,11664247220054986608,17708680462377564725,18361702712792710173,17789745388827293040,8867054931889978909,3967420174145007811,1953186809816882083,13520744174730142175,2214396745976887055,5988410029767893850,18022028715138635061,1977351883161984880,5412757975651704606,15122899784296423372,14753809239909311946,12686493962516608956,12347760015360835767,6179472140633746268,69061162409771868,13892141129372991733,7732697104897626576,6539478906682663391,12817150762197053455,13042694641376108022,5818902510880993463,7732697104621768221,12451551829722653151,2158731393807021285,46185958430]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w4,w2,w24,w29,w46,w42,w172,w239],[w4,w2,w24,w46,w42,w172,w239],[w245,w4,w2,w24,w29,w46,w42,w172],[w245,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w29,w42,w172,w242],[w159,w4,w2,w24,w29,w46,w42,w172],[w363,w4,w2,w24,w42,w172],[w4,w2,w24,w46,w42,w172,w352],[w4,w2,w24,w46,w42,w352],[w118,w79,w4,w24,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 424 [15407341932385972703,16075284270490000892,12916099366865255649,11664215124116746423,16251785583194414299,1017181424943307985,16275757317147630860,1106760707432452542,12946629694343550400,17786616944470652326,16275866245551210379,12370098977713650460,14544007128730218859,872320704567161024,2081189698038251535,11664214651836538126,15122821583113120252,6969333093000540444,17669082680679018773,1968377949259379017,5886813664997455131,14716104121590618907,2283342581804277675,17698053607228825515,13839310025155140893,12746166839763934709,15051906501917740711,13527227999365041713,1998379682324508923,1963070320359160606,1126376794696164323,1240162675111432103,1372325800704368979,16243264959961837875,12811915409002389840,3594271722870791958,1968930865661350193,7002588743253431633,2184777301729148118,7714994791391629798,18217435517735343409,5972633047949987613,16402640961392096046,16072848651540181920,4482539818135205361,2186117610841634410,1127887434539180518,7767]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w79,w4,w24,w46,w42,w172,w156],[w79,w4,w24,w46,w42,w156],[w79,w4,w2,w46,w42,w172,w206],[w118,w4,w2,w24,w148,w42,w172],[w4,w2,w24,w148,w42,w172],[w118,w4,w2,w24,w42,w172,w188],[w118,w4,w2,w24,w42,w188],[w4,w2,w24,w42,w172,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 460 [1255214651418948371,5900109228035825430,18064445055122141409,16361913011522993949,4383378018036684112,7018460882952905086,1382977896919749091,14778828120737010005,940551818024378829,13816395889187142328,12759526634872552911,12775422875509044918,1015264706597601517,12383792710537646555,11665347413500736427,18010421795423892238,8141366692240666397,16388866274132450747,11586086670684860608,18226594474457182643,17428894402656213872,13506566929027654446,13528797747800155919,13527435711652834807,3706730374122541535,206947933899131962,3471698207308067249,1023727647856001759,11962369236574892282,17802572072945055503,13259405560453503501,3312963635104314074,3310623819798077360,2158106833996422096,3616990503871107999,6713666045857952482,3684423004458802443,18140254871151714498,1359996866839900205,12746068623628114720,16406364897868385851,5403118550654001589,16083232483282980539,1949531848486829729,1359842093690969918,12951054134391418355,3254165172688770555,3067478161477016507,17851060640676559630,16086754373575860525,2463999317714851313,1977412232321704460,16078573246287634203,3313262700604041746,16343895083375865248,1975877430604279281,55120381285087]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w364,w4,w2,w24,w42,w172],[w118,w4,w2,w24,w365,w42],[w118,w4,w222,w24,w42,w172],[w118,w223,w4,w24,w42,w172],[w118,w4,w2,w24,w42,w172,w156],[w118,w4,w2,w24,w42,w156],[w118,w215,w4,w2,w24,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 317 [3311043900332718003,3616985397534515970,16262757444163975966,12817893477366046241,3522519573207065569,3941532723046194675,13508823865859730190,1953985208914272782,16292666864431145187,14064957017045590449,13524379925455172400,2214396743342840571,12962234037709233971,1985467457912493025,12926440207647170334,12804613547245116209,12804607969156340529,13483303271718149713,16983603819775750075,16108561413226881457,17449339562716087586,3324539599110484013,6704554889712275254,5972389804463386379,11664219697810956069,13050114870918438827,3747803250299167521,16384994717393447710,3595594685308466784,4557168805979302387,16542334891166150128,17523754769467777825,16315149703155241005,7399245095414260277,6188959766362055950,78]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w118,w4,w2,w226,w42,w172],[w118,w45,w4,w2,w24,w42,w172],[w118,w45,w4,w2,w42,w172],[w118,w4,w2,w24,w42,w172,w206],[w159,w118,w4,w2,w24,w42,w172],[w2,w378,w24,w46,w42,w172],[w4,w2,w24,w261,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 394 [17415959391854381851,12745673692929530736,16509663456902832570,13482558732182207393,11914008218968989211,18022122517260746267,1953906044077398640,12806738416968053171,13452781733780877553,1981915827262894513,1104285007369428251,3310895709468073808,17802654264575844258,3106910963180157852,6062653356821819877,16108561823549037477,13628700731806645282,2002724150151592625,13452733944086383374,2214396745531389153,10167844767145193957,16263032123181376223,2169396175498767281,207008339574334088,17490844842439176439,16081755164136087853,17802722673339218434,818823203206401964,8139044524819915231,3311591442747356943,17802497586160939618,16078658940315025965,15234448404348006834,795832248652181937,3076572042283537245,13619693563662770610,1359842681038483889,12816993557637952046,2673760706107651418,17450869925766699803,17057351835085576994,801131342464761393,12746122844076895411,13921434602904536044,2178814005477584380,12735265741575298763,6677532248013241191,6004392395434746795,868135637245449523,13068421720790709675,6006609395784560118,204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w4,w2,w24,w46,w42,w172,w229],[w4,w2,w24,w46,w42,w229],[w4,w222,w2,w24,w46,w42,w172,w206],[w4,w222,w2,w46,w42,w172,w206],[w207,w4,w222,w2,w46,w42,w172],[w159,w4,w222,w2,w24,w46,w172],[w237,w4,w2,w24,w46,w42,w172],[w45,w223,w4,w2,w24,w46,w172],[w223,w4,w2,w24,w46,w42,w172,w206],[w223,w4,w2,w46,w42,w172,w206],[w207,w223,w4,w2,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w156,w249],[w250,w4,w2,w24,w46,w42,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 486 [13025764399444218335,16409742586965702591,17361292273534809540,13128802136307225389,3977487347581057727,7713593866795561979,14967083271454026508,16385868453955518005,17525278995660929873,3833525575363054365,3665873291374712078,5972824460522028232,14758155459910918069,17776459637129607860,16074265359618364205,2003131112213036465,5512743355916520643,13669105927129642184,13417031528689415871,18126384932632497437,14747965847236443021,18144154056591854763,5513751897229280456,7781037247858670587,13168454624713112524,16120314637432969430,18157224343002070968,13098088120342003637,6655210617811422044,7780908123940410828,13056548785849325004,13814223529636047967,14609606511877470129,14609925496346706172,14180937707190022336,18113391826852072538,18144152980478212805,4229912693305226510,6655252627553242027,13067957129731972012,18216128172704836442,13050057729029098460,12401595819097206257,16130956722113819359,1103888144265818593,2512969267164065552,9447369713282693333,12856487414083374156,16130792978145263549,18148254764365519922,12379303541502348558,10164286039247334348,14179860284592421883,18143919564897647492,10200085036711803755,10356273337642974156,16370004915954616331,7778611557630981714,3312539046369782579,5416880900]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w4,w2,w24,w42,w44,w172,w156],[w4,w2,w226,w46,w42,w172,w156],[w45,w4,w2,w24,w46,w42,w172,w156],[w45,w4,w2,w46,w42,w172,w156],[w4,w2,w24,w46,w42,w156,w206],[w207,w4,w2,w46,w42,w156],[w4,w2,w24,w46,w42,w172,w156,w239],[w158,w4,w2,w24,w46,w42,w172,w156],[w158,w4,w2,w24,w46,w42,w172],[w157,w4,w2,w24,w42,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 457 [7313608854699188095,1246355050848105938,2382653041173275187,13052929716315140523,2607014784634329937,6539529169412006330,14649306977990212428,16283712322266272076,1519153549306174674,18091440308406103201,7720601118049284603,1111056697222422379,17640264810003128816,15367091148120462683,11980383886606254012,1927557530275149083,10677471458426354446,17734894956041642207,18107932844193357568,18109531920412658891,18157211557881061297,18094145787656403658,17402337749779569710,16077200727423353576,15066430496799926001,12345542991876841788,17357469361504123569,13898691381328589869,13452555839390555340,14808343332449762522,16342756888491646161,15119760412867546384,16315845290757004508,16108587377760992129,13479269267029237826,17594998882372035558,1260759404699115515,2401227420471259597,12913708159325661685,4818592949223488182,5971756552520858842,13165915858770376626,1948946967734132218,6629563366190043871,17776010218789932892,15059209296130470152,14803945498613887455,16280780802318266849,6148221780722265585,4030934843747625835,3313438143610655199,2701066798561737699,16081020420627817010,5971541307630233170,5887653122598105809,12827]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w157,w4,w2,w24,w42,w172],[w159,w4,w2,w24,w46,w42,w156],[w4,w2,w24,w46,w236,w42,w172,w156],[w4,w2,w24,w46,w236,w42,w172],[w237,w4,w2,w24,w46,w42,w172,w156],[w4,w2,w24,w46,w42,w156,w249],[w250,w4,w2,w24,w46,w42,w156],[w4,w2,w24,w42,w44,w156],[w4,w2,w226,w46,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 417 [1018027349559180059,15123570590245133068,5993765203031941553,12748489199242165045,13969975889454309857,1019258390862583096,1976565952185253403,4590591867318238082,1459975502575771571,3874779427831722210,2157479466255900508,18096988789180540316,16140371098670915579,3310626273477702738,9895216921733520517,3942246625187127291,71978785134986931,792898206234856652,13096720380922121339,12370367509079438790,17274910692885900236,2112699231063687360,6183354392125333429,14206238817204023523,18086726222689992629,7257665581181455206,3310963824689012555,3310509768073934501,5971708432022407349,13814826305635821101,16075716669656829876,18107649350436175442,7534331821525614517,7403750985978766518,9365269923953084430,3630709535967078024,15428765934756369237,7661431544850750678,1528901487131910879,5840646669115667765,1034932693070140693,1577726815439754929,13267373956128361933,1738192102229368767,16239909564979698901,15117763495887967569,1132087057863478812]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w45,w4,w2,w24,w46,w42,w156],[w45,w4,w2,w46,w42,w156],[w4,w2,w24,w46,w42,w156,w239],[w158,w4,w2,w24,w46,w42,w156],[w157,w4,w2,w24,w42,w156],[w4,w2,w24,w46,w236,w42,w156],[w237,w4,w2,w24,w46,w42,w156],[w4,w2,w24,w433,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 408 [12464832600131024056,5056963018020820258,14367291391216018143,9366595291484881396,1251540833720423885,12825070114535293669,1829270472478293215,17879093322303494849,17711863876869770369,16116709589845518861,9364327211255880802,17272989002619166540,14842562218891681360,14833676139423381709,3321443069613109727,1757212879643008205,2117500849972179405,3314195089413947889,5796941215048004342,12930642839501632223,9562470296186138111,15433256941728707533,2689901180929118157,1249517998074782431,15519349124397585039,3314385227365490172,16075989055041245586,3310408574119517538,8277483271625039719,8277428159372271193,3842430445822877274,17695170037710523126,3313614545211471661,17668292998417217237,16505170594817584413,17739114207896874483,6301344462890955487,3311474494349107006,16090068578471174119,13814042759416140753,5056962974039780447,3081173726468955989,16077387523369036581,18093262033502556546,2895235182120711352,2498489602534695647,17830278673082712799,18099497212820594561,3311735817320973819,16077387523415007015,12733841176772194690,4230774193812484279,14056104840691650830,6180562719422623936,8076857707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w215,w4,w2,w24,w42,w44],[w215,w4,w2,w226,w46,w42],[w45,w215,w4,w2,w24,w46,w42],[w45,w215,w4,w2,w46,w42],[w4,w366,w2,w24,w42,w172],[w45,w4,w2,w42,w44,w172],[w159,w4,w2,w24,w42,w44,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 344 [14335260345728390626,1518098255169658353,5972146068829459214,16237413356500881634,5547060711644876815,16221679152915357435,14179701149330710453,12784349427845649284,16074691641052571318,13065317526757755249,18090426186895528287,14043664325092029153,1521929837876666714,6895568618259610619,1013854947057269598,7683672760619280314,13050054383882411514,11583470353835801451,16877290116317899276,5902621428715547187,12734966691674567963,1949042664383659611,16505709547643211435,1930666671452840369,1016505452922518459,1946111510641173786,1245295809569824427,12733313698118638363,12838268416008992208,2427754296212417302,14635497096432447931,12745509219700381131,1635205929765449201,37499924783538]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w4,w2,w24,w42,w172,w367],[w212,w4,w2,w24,w42,w172],[w4,w2,w46,w42,w172,w440],[w4,w2,w226,w42,w172,w242],[w4,w2,w441,w24,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w224],[w225,w4,w2,w24,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 357 [1954030689295864293,13236556182336954910,1954036541544288529,10241663707510845875,13448347846006608411,13982588545156189863,5715809457768149280,1477707448252980159,17370914530986277662,2172172199411154205,5498368626457965281,11952868952167991838,1057041968677948813,12824895077648272657,2166761058434175210,12817556573620259611,12759227387277611489,16261110305975418385,17345526792921775008,1104978820330359649,14250898487244103504,1953244682985851573,17735012241341459212,2284157731179162546,14231901577709096534,8866315603896519700,16108561195780141323,16084077415389592098,18093449895537088130,7714129062587670449,6700050485656663489,12738062939242156513,1570267302496135958,18099746659443912719,2094684827996369664,12615920730888014877,14384238570133787851,16232149513595227421,2283882570188921040,14781758]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w45,w4,w2,w46,w42,w172,w206],[w45,w4,w2,w24,w42,w172,w242],[w159,w45,w4,w2,w24,w46,w172],[w45,w4,w2,w441,w46,w42,w172],[w45,w4,w2,w46,w42,w172,w224],[w4,w2,w46,w42,w172,w224],[w225,w4,w2,w46,w42,w172],[w45,w4,w2,w42,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 410 [2170166778427393224,1057056921529490223,1635113990568157035,6659518707635674219,3312628197027957836,1248673553602051010,1954026616039495839,14967082110424293809,3842556403578022677,12333871401213681947,14623675151526112107,1951555949262778811,1953258293470239573,9812764261671050001,12352154881746448811,12802361252408982379,6653448098798152474,7714683115718226268,3312628273551305905,5201078887584554962,5843564411100312545,5768863022817018101,7060718563476174367,6541903829665394635,5887963565497057525,2241303625599752987,1089392461728559862,16221558359613989360,13898391023212502962,17930181093370081508,6205784056540422701,12662116366755201759,1079472043498815373,13106811990429182812,16776441608739164655,2285931815624634289,13271534291578982395,12817542013758976481,18157135670437155311,10199841720471175183,18112999392267973345,2232411631764091166,12825000473817759665,16221492980580350751,1923348808723316657,12804292271346397669,18157127083416990140,1950588264458703281,30765305475342]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w159,w4,w2,w24,w46,w42,w206],[w4,w2,w46,w42,w172,w206,w442],[w4,w2,w46,w42,w172,w206,w239],[w402,w4,w2,w46,w42,w172,w206],[w4,w2,w46,w443,w42,w172],[w225,w4,w2,w46,w42,w172,w206],[w4,w2,w46,w381,w42,w172],[w159,w4,w2,w24,w42,w242],[w3,w4,w17,w24,w29,w46,w172,w156],[w3,w4,w17,w24,w29,w46,w156],[w3,w4,w2,w17,w29,w46,w172,w206],[w3,w4,w2,w17,w24,w46,w172,w239],[w245,w3,w4,w2,w17,w24,w46,w172],[w3,w4,w17,w24,w46,w117,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 437 [7758341726995729659,9372374190593452830,14767916645856960270,13812837067553628155,6634402245731856671,9313027076578443612,10124900159442340625,11180663929277483448,16072586534951509773,9335879356747071106,12758935294930214669,17017363692244446749,16073508560724426434,13561147697786646930,12802594177864749343,12888135693834718605,12894332526969995197,13915474007245802269,18108124445823779101,2232411102561558814,1923566984790334177,3313294570732963918,12894107460707233731,1246454836991897073,10165060925720203999,14564161937227243917,13812855596015985860,17271832403804477983,15779240617153919761,1056968203221776600,13814811578124595121,1038959047209843599,13283463911294312642,1982067740212010491,16293490539554476514,1983886151937563409,18138534672210722,12399725305135122959,5735728492251495489,5264501638721652550,5161389085837009136,17679320459973444912,14463710487631413092,4259408621256870774,7274353277193269404,15389608536048186288,11232805078608959920,87601375]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w3,w4,w17,w46,w117,w172,w206],[w207,w3,w4,w17,w46,w117,w172],[w118,w3,w4,w17,w24,w46,w172,w206],[w118,w3,w4,w17,w46,w172,w206],[w207,w118,w3,w4,w17,w46,w172],[w3,w4,w2,w17,w24,w46,w156,w206],[w207,w3,w4,w2,w17,w46,w156],[w158,w3,w4,w2,w17,w24,w46,w172],[w3,w4,w2,w17,w24,w46,w156,w239],[w158,w3,w4,w2,w17,w24,w46,w156],[w3,w4,w2,w24,w46,w172,w355],[w23,w3,w4,w2,w46,w172,w206],[w357,w3,w4,w2,w24,w46,w172,w206],[w357,w3,w4,w2,w46,w172,w206],[w207,w357,w3,w4,w2,w46,w172],[w3,w4,w2,w24,w444,w46,w172],[w3,w4,w2,w17,w46,w44,w172,w206],[w212,w3,w4,w2,w17,w24,w46,w172],[w3,w4,w2,w17,w24,w46,w206,w242],[w3,w4,w2,w17,w46,w172,w206,w239],[w445,w3,w4,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 513 [8770649889577868045,15051723914563721997,13387453166924707028,7908595531772530169,1124645424099537119,8770649892587157948,16318554844986719247,15784442751767468464,11200689336591708340,11212570663562501019,16840318904560229133,7908595531773578736,11203846988472365279,13383589352871521691,14823441916600500473,5725851457260935945,9716040575774295766,8561597457973872311,8563268669863849325,12809846431257816359,211877804421888771,8102733134401745591,13816428979767245099,13968134998705572828,7224969989588369877,17094287850817568996,3312906426060943844,17103383012070780265,4907529529261964123,7821498681801833323,13385414388057074844,15692391440727235373,13093012805034292670,12951712379580561861,12747946418086407603,629853967863437773,14538634504466078475,13816963056141012473,13382097159799413622,12740924194808248757,13900846001179964137,15617374701700905401,13166765751981031670,14012712314868252607,11223240449440725430,14466842502207597870,5099278080947896792,12995996844509903644,1953168523209879109,16354659710910814988,8731899185491004060,18397050800584115127,11272746893115658176,14323486203134718160,16097255360961382857,7812626874205910418,3294877949545126912,13386605498575330460,13386605529292980717,1004178303437]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w3,w4,w2,w17,w46,w206,w242],[w3,w4,w2,w17,w46,w172,w206,w367],[w446,w4,w2,w24,w46,w172],[w275,w4,w2,w24,w29,w46,w172],[w275,w4,w2,w24,w46,w172,w156],[w275,w4,w2,w24,w46,w156],[w215,w275,w4,w2,w24,w46],[w275,w4,w2,w24,w46,w172,w206],[w275,w4,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 344 [940821981542509432,14540357045688430807,11178175124058381097,13388878124264567451,14823251621395901949,16263029450813812214,14644787560483710401,16361237746247469870,3581276162038411311,3875265873646962958,4310494288708499859,17081754066120848507,12190674175573704409,3513053695781843433,3714786757501122590,9897921718193733560,15255864884329572413,11066152680971285427,10583334410805741960,15894012246102302607,9908450807913262590,4592492650464647236,5231363697644649534,4937023277840484413,2175494044318359449,17627897332453515999,359876471552170541,12966682018898452219,17271835697681962216,11267156744557267154,14102938568774762728,10583349428633449401,10583345776610102715,1006815685601238172,15599686065954285580,12819772922838867598,16744661489553015279,13160326922749733072,9808432132024469965,49375]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w207,w275,w4,w2,w46,w172],[w3,w4,w24,w358,w46,w117,w172],[w118,w3,w4,w24,w358,w46,w172],[w3,w4,w2,w24,w358,w46,w172,w156],[w3,w4,w2,w24,w358,w46,w156],[w215,w3,w4,w2,w24,w358,w46],[w3,w4,w2,w358,w46,w172,w206],[w3,w4,w2,w24,w46,w172,w208],[w205,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w209,w172,w206],[w3,w4,w2,w46,w209,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 452 [16135569001102712571,13897969812125962432,17575574129342115456,733515551172388931,1012009059614442728,8803958806412308662,7967469383071154399,1011973875242355091,17916127680340734132,15005207953815645197,5735947626110794563,3310197796860985052,13599916256085367738,15318036681134439275,4887535910092293075,680220498279899385,11736315702873278867,5317566741095789356,6468780698664290716,3745706242665790611,4655666778615694489,4161449722726377792,13168444711932997865,14685615810569791231,10060035013405964747,4295373688429906844,17844070463714048924,14527655589290412589,14905161865127324713,11266699203299651065,17144453488669584443,3745239244041568156,14271797733376220189,18282859330547074761,11241477374004206594,14375381079943912668,15109789714872125126,13749984261228846814,15531661060616410035,12737784718636201406,5742369736328528305,15478542340350323191,16058446062132524766,12776692273696864718,17049667025903867583,14321692064313281435,13745040696260959033,18090391717807888377,13190650842969738603,2872060277620120441,17014207333021817895,11212815847957175451,13897997403128093531,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w207,w3,w4,w2,w46,w209,w172],[w3,w4,w2,w24,w29,w46,w172,w211],[w3,w4,w2,w24,w46,w211,w206],[w3,w4,w2,w46,w211,w206],[w207,w3,w4,w2,w46,w211],[w360,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w29,w46,w211],[w3,w4,w2,w24,w46,w211,w208],[w360,w3,w4,w2,w24,w46,w211],[w16,w3,w4,w24,w29,w46,w172,w156],[w16,w3,w4,w24,w29,w46,w156],[w16,w3,w4,w2,w29,w46,w172,w206],[w16,w3,w4,w2,w24,w46,w172,w239],[w245,w16,w3,w4,w2,w24,w46,w172],[w16,w3,w4,w24,w46,w117,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 446 [13199922532611374095,11201289786539098360,13907035083144237535,11223251431711534075,2821343669795796750,11194712390603873133,9217230098767240091,12952484444713791351,8207928430477385349,3312894192647043527,3429993985435556842,10059806663970299024,17039207062062210156,4295461574716642204,10268857230244154349,11249562775056924135,14535871157584977820,14536996993437908685,2200212681410524873,16057443652539481975,9195343956147239350,8015987217916153559,8770433554965810825,7826043364028413367,2034284648625626141,1953168729371424185,14941654997114051340,15058285413119348978,13589261197633195628,5151916985290573838,10659350513159205815,213707924282843376,13848470929708711359,11285014254602171385,13848528843246385004,14826107014261218425,4165197327932772057,4285364902574347573,14075219736362719035,7841038311836415686,1222391745498386332,1083574138440965996,11138210829428059465,13897985966439960857,17524046840034726807,4149100536392545424,3312242708245890291,13900973710541564857,17422507173064079734,13569235847359033346,15649435980809321475,11736146630267252209,14254096989764002007,356952963517]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w16,w3,w4,w46,w117,w172,w206],[w207,w16,w3,w4,w46,w117,w172],[w118,w16,w3,w4,w24,w46,w172,w206],[w118,w16,w3,w4,w46,w172,w206],[w207,w118,w16,w3,w4,w46,w172],[w16,w3,w4,w2,w24,w46,w156,w206],[w207,w16,w3,w4,w2,w46,w156],[w158,w16,w3,w4,w2,w24,w46,w172],[w16,w3,w4,w2,w24,w46,w156,w239],[w158,w16,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w46,w172,w206,w208],[w16,w3,w4,w2,w46,w172,w206,w239],[w4,w2,w24,w46,w187,w172],[w184,w4,w2,w24,w46,w172,w156],[w184,w4,w2,w24,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 432 [12741417386387377677,11172757342599859497,16112644288287595419,11223247413232660928,17009984862397512463,3007295323060185520,3312900513056012146,6704622951709412746,8768745010807095519,15175738820979891163,11190685490541111728,1005077731380759963,12880540794330287916,13175170487977830185,13903345487315580633,17994609678454039195,3388687839757330733,14191011534664855696,15875027904242054864,13166414947640858294,15053042983598192342,8563268973866964870,11736259423754453943,16122056599310360337,13198708201445331874,11736232687444203981,3313481915190927125,4583560570885758747,7784127601383028403,548447179124623040,3369427942564994055,15721496519251005084,50347834169322604,3313610959896364367,14630839264054332203,12889779205864885166,16264181668472021424,16262750934757072821,13329336479812530353,1778072329677213631,8899991958615657160,9300979658419551547,9343591229775841992,12432134784278899884,12464746588119157448,6896608598668528321,10001026567811955628,9309495167527988396,17887501170093108396,13955718834888452913,6264977787557151210,514610929]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w215,w184,w4,w2,w24,w46],[w3,w4,w2,w112,w46,w172,w352],[w3,w4,w2,w112,w46,w352],[w79,w213,w3,w4,w46,w172],[w79,w3,w4,w112,w46,w172,w156],[w79,w3,w4,w112,w46,w156],[w162,w79,w3,w4,w2,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 349 [4538236999379373032,12432203244162233320,13970463508218254056,8863383229045806058,292177924617004155,14029209939009078315,12721414422812437313,3130084401697467138,4689380123097932791,1785889738264416652,10095031208957258636,16456404143205909988,2188760294481609392,4908469176409988651,4806539170223744043,3128644883052619278,4908514843421871172,1010002852575596102,773123873131639521,289403572473710144,3110582923292750862,10028936801638100464,4905552905211654879,1264457136117710401,1612618022286573892,5048043565496189286,2189506862876870158,13195092507951570475,14029469365721049970,8266498040008667827,3310193191059223223,5408307570402197579,12889023625116517040,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w3,w4,w2,w24,w46,w172,w218],[w3,w4,w2,w24,w46,w218],[w3,w4,w196,w2,w46,w172,w206],[w3,w4,w2,w24,w46,w172,w394],[w168,w3,w4,w2,w24,w46,w172],[w213,w3,w4,w2,w24,w46,w172,w156],[w213,w3,w4,w2,w24,w46,w156],[w213,w215,w3,w4,w2,w24,w46],[w213,w3,w4,w2,w46,w44,w172],[w213,w3,w4,w2,w46,w172,w206],[w213,w3,w4,w2,w24,w46,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 436 [2259713394495896627,10758883027248229957,17676413424988011310,8697892395848514641,16472250726364362635,10514713135267192465,10512560625526064158,2176850047573495033,13164552830549282620,10077801963342247615,5906134176042106295,15842298749502431195,15782706958967109042,5425446313015393499,13483511388762364957,12822508665151014066,5425495439121788459,3137727698037765919,12952828349235115191,16767958875889844690,16268066966336553920,12876004303571563456,4340411470999380930,16085779505996315709,14108285455450756786,4407717197917221363,17601110072639576923,7762848907855454065,3131143045759368187,3124131800697172996,2181546281007864637,16491071277872997419,3314016966543537249,13814428705112153035,4631608348249913023,3138008325994594535,10108547128976765428,12822951291296966284,819910977853350116,16090137068114217998,12735791666856770226,4903125035988338880,12889069085056043878,16770348891676587709,17072062922654223856,16657413930824627634,18117959370641703600,14325599531080416269,16088243313581187318,8087405191272464050,6854955487428545563,1058617950153824]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w215,w3,w4,w24,w112,w46,w117],[w3,w4,w2,w112,w46,w117,w172,w206],[w162,w3,w4,w2,w24,w46,w117,w172],[w3,w4,w2,w24,w284,w46,w172],[w3,w4,w2,w24,w112,w46,w172,w188],[w3,w4,w2,w24,w112,w46,w188],[w118,w215,w3,w4,w24,w112,w46],[w118,w3,w4,w2,w112,w46,w172,w206],[w162,w118,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w112,w46,w44,w172,w156],[w158,w3,w4,w2,w112,w46,w172,w156],[w158,w3,w4,w2,w112,w46,w172],[w162,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w164,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 500 [12870051238530947995,7256625464752184105,13460074860054875276,6801796965153000132,14142240929538500164,15048169881934549214,6929244791858060096,806621191321955834,12690314691129620379,15402837111229618676,810842219006047681,10034522106096632862,809253813449132811,14131322855946455820,13961967033325996209,12953115249039487171,14029886313813496245,10038799114171433905,4333521530217743071,16999767799414602811,16048526384585510683,5062807029744909239,5264220946288618310,16091632379188216905,3124422759348380866,10706152094680138463,13381491484083729988,5244657724439042857,12447013395960204428,7233954466933025835,7814401947991074372,4619617855695861612,4670467906417434604,18055993898316259308,3099522295357082669,12878518941663871711,15016321119206256121,11253920110696845493,3313219285424463627,1134072252241722028,18145211603952144141,17849943193269681197,12811913822534900944,16941447582164568248,647342835271531755,17297161853525356801,18145530951970569680,14041955154920258349,411719304584375805,15195140942115461934,6559217660198306768,4292972587353974098,8101979953766039672,17305926256088020797,16077298452328905517,2102604679424637890,11050475786092887101,15195]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w4,w2,w24,w164,w46,w172],[w168,w3,w4,w2,w24,w46,w172,w156],[w3,w4,w2,w24,w112,w46,w156,w242],[w3,w4,w2,w112,w46,w44,w156],[w158,w3,w4,w2,w112,w46,w156],[w3,w4,w2,w24,w164,w46,w156],[w168,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w112,w46,w156,w318],[w157,w3,w4,w2,w24,w112,w46,w156],[w3,w4,w2,w24,w395,w46,w172],[w215,w3,w4,w2,w112,w46,w44],[w162,w3,w4,w2,w46,w44,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 464 [14112098960841464861,12952854677786050787,4268352703233651384,12810688285833378651,1948998968515215816,410585031830604827,10028940036070881132,14320535179172771615,14534852619082075002,11697291550419332594,8025241657982457009,8410034586819389574,306779461124508534,3311467850851725920,9812302547932414013,5748793229505428751,198940673506635780,10357664503320874768,13677708995183366386,15929159112309149440,14991553933640323323,3312066432760410347,18426125716938743677,4444258932639326008,14784744747481944799,15194911828010586800,17662936962197958141,1021753971639873617,7781089218916984146,17429739239046513623,1044200698878622765,13780217899133305151,15850085596333267677,13672888834163948861,17383660451349648050,17569350776896068397,14226077331761339923,13381931114479438698,5417317912688849609,3110706090751483723,12417799521360489479,10173061694642413743,13968134990782483282,10023960212662501845,14142064141688146731,10035211132712193603,14348299209490416668,12953115249039487171,17731994313342471685,7430481996486808006,5415090636730099531,16069099316830499442,8585844463156196834,16193176799563284658,1004303474859903856,3317396864292817693]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w212,w3,w4,w2,w112,w46,w172],[w230,w3,w4,w2,w46,w172,w206],[w162,w3,w4,w2,w46,w206],[w3,w4,w2,w112,w46,w206,w242],[w3,w4,w2,w161,w24,w46,w172],[w184,w2,w281,w24,w112,w46,w172],[w184,w283,w2,w24,w112,w46,w172],[w184,w2,w24,w112,w46,w187,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 478 [5340174107324087163,16946500764681316210,1124704710609620897,12889232803637403660,12740859276829666813,10019795311647504054,11199341680859511310,8096324906609499035,13380317205445152007,15688775954416120025,14537269856870971824,14107178128830794409,6559984080438872502,6863064614057652448,17831456466773479042,3312854490016704352,7748082005658606460,60531931641382584,11200980990849300336,12892448870597769655,14533849762628315577,17782666202782288307,6637580299837914898,18262005901087759389,14101270443839270674,7787558052160783281,16112801516568198252,17784647718894694594,5099301124732357933,1953273726817299547,6582974281987939084,17055385543200072415,17059600052707442640,7939268559824216016,16140247945960074539,17639151498086496226,5764041804907122221,18234577901154157812,17005006200699190139,14664934236830163679,13703885093484620747,13825132638727142781,13825135893824716764,10150601152102187244,18234577901154205181,18435498182529743739,13947612723666742829,18301831926736956920,13028560443522678059,16990897422680244914,9042470685614727147,13825135910786883581,1099156196681571516,12735248128818592948,13461457974616440796,15769195679319519422,12749329564639739066,802469969298702007,9041885596305030430,13744067636307377019,2272258944]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w2,w24,w112,w46,w187,w172],[w184,w2,w24,w112,w46,w172,w393],[w79,w184,w2,w112,w46,w172],[w213,w184,w2,w24,w46,w172],[w184,w2,w24,w112,w46,w117,w172],[w118,w184,w2,w24,w112,w46,w172],[w184,w2,w24,w112,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 478 [1005627335566641995,17343563319246457789,18139293611769691949,5449124621391448950,4470683323075523119,1004917854768445295,15050956347454709693,8866192915627188987,12748758970754084363,13217798875507454128,17055637554734003963,15767538492819373440,14649362952274762463,8934380900442041291,3310705452655675320,4286168676215520239,14752865219284873707,13901119736878453432,13236838761405527992,3103752794162772167,3137883306657505067,12878257242120962737,13313112932358598890,10092634869742485730,17488235102005381931,3103746240934780989,4329283814425801006,4327461349886819115,3110715467329383211,3115377674998852363,3110668194642396127,2246718643094347693,12469250467532979260,12482865070256616159,1004549966010232124,1170356326793685774,278989028891233084,9240822588491447798,16203736860984401675,17566576081923981488,3390035075967946253,9164245518567796415,16081206155523328779,13020435064435160288,2517763640036077744,13740692129430766559,13022930981768310960,16191813811642954942,12950056544895022000,14665055988051864560,12370239234178280427,12731881415658496223,859009118394822883,13744708847832792760,17347497293798879630,12876557457511386264,16334750181527564768,17357082627342803696,13245615063724659005,17359315030400646640,1738298301421162285,4463396061973315019,1734651211184815392,1923414121329652200,4701180852717662635,17383117287217821983,17565080693510328637,13632136265248760125,758573028805396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w184,w2,w24,w112,w46,w156],[w401,w184,w2,w24,w112,w46,w172],[w215,w184,w2,w24,w112,w46],[w184,w2,w112,w46,w44,w172],[w184,w2,w112,w46,w172,w206],[w162,w184,w2,w24,w46,w172],[w184,w2,w24,w112,w46,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 458 [3601431443951955243,18010703795189586641,2282623474112520065,3110675579761531608,12957615551986660719,5416505626781938354,2102995144330572001,6264884168779674991,2255056510029075423,9312867695570703033,18287942660455877419,12793630030597508093,17488234795035179698,17377996695027814717,1783729693710134663,1014630326858157611,17429353973274507551,1734309271887222919,13026911372482187649,15331353386514591218,1494194380258356730,3129073713525369630,3143580661084324831,2102918305058657247,7823303103652580110,858830778969825003,16999703134327570911,858792299355889841,3446081779988687630,12733845348753020093,1879090720951809968,12758892077395283627,12550956849290932462,2518850205880868684,1733261462594122463,1111369795870986625,4463305841379964614,2168502465540120496,16203684694410187051,9330077857665353419,12745611087403124859,9779701904025783838,5782045558740839484,9037611229769306476,16347868796382051644,9394754088399140044,10325855841897351950,12889726472779038909,4463490208026848240,9286881194021060945,16937632169805840609,14636330112148233995,852007938396244971,9380975944109207531,1279371878236621592,16190910266731311531,809252906259778322,797392270155021693]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w3,w2,w112,w46,w144,w172],[w363,w3,w2,w112,w46,w172],[w79,w3,w2,w112,w46,w172,w352],[w79,w3,w2,w112,w46,w352],[w3,w2,w112,w46,w172,w352],[w3,w2,w112,w46,w352],[w402,w3,w2,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 413 [13160062043281901156,17201071506875661163,12000767289665668673,6731305457893657227,1027582344622959462,16463824223313226346,4907813369551955888,16497035071499210310,13541033385647996597,11665482931253240655,3147647694233968868,12970400008458955294,16158986795506477890,12802327534333791762,289633370242200602,3110580564775723147,1443023938455200432,3102488524411407425,1010510860441006308,3137910290885186577,12890582071392999009,16581708263043916866,18387624300361409201,4522154122239761,7217936169050380209,39140432369737828,17305941413294989451,2584832515176923709,3197562344328670065,1448119761068279531,1154011863972979679,4967860869684686636,14151546066070422769,3117122020126187535,8868368510182826975,2021625593040711905,3129473701637932612,7052740653487101457,385054]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w79,w3,w2,w447,w112,w46],[w79,w3,w196,w112,w46,w172],[w79,w213,w3,w112,w46,w172],[w79,w3,w112,w46,w117,w172],[w118,w79,w3,w112,w46,w172],[w79,w3,w2,w112,w46,w172,w156],[w79,w3,w2,w112,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 398 [5138537089024975233,1288097735700137742,18159639657964448558,16144918972765979104,17170171803698732649,4495352090870891691,16086372177611595404,3107028426729322019,1020943149874536222,7217937780415678660,12361302542027764836,1021016275776449323,10100327384057296459,278989724680195627,14107743860516670305,7053400399892145096,5090833696429487691,14030041901393396202,13144519268909757624,16620088214420229226,11593438942607402161,13441912341394417318,4806155175688058024,5414417064946361444,3111578660437379742,2201251304850230378,11729240274691100266,5746663795913164902,12322147742862152416,16169158699132394161,2173834211681648704,9314712042972251744,1028584516614570208,14465918320248951264,1783819173720984600,6981752662579537036,16581738287499075812,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w79,w3,w112,w46,w172,w156],[w79,w3,w112,w46,w156],[w401,w79,w3,w112,w46,w172],[w79,w215,w3,w2,w112,w46],[w162,w79,w3,w2,w112,w46,w172],[w213,w3,w196,w2,w24,w46,w172],[w3,w2,w24,w112,w46,w285,w172],[w397,w3,w2,w24,w112,w46,w172],[w3,w196,w2,w24,w112,w46,w172,w218]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 421 [1010572418695774689,1298126506591011068,1153204139239491057,1010577816085533099,18240668110132473899,10537859232649962045,3183024615576363051,3116852411956904646,14847788589047497396,10732853274919751979,7228018256870510065,3737753508665248555,10018450897046889137,4912070716907694864,424497386597912134,1015017643172749376,1738319391828632032,5063296007573211150,3138474444419489806,16457352274416375313,13002656469957942880,17488535857479201050,196552321923322429,12877118631869874312,5416473623099858690,5416470815228211889,5416423811105958699,4878438275463774896,13143976258972691246,16446053226391552947,859038797466039906,13598534635235306270,1012014970379914423,12732914899873382582,16972774728764666046,17356665422305713547,4463264802234491056,8865031304957397843,14463508162830650315,4614853387343371329,16933609860664538079,795795781046701035,16190972884339803076,17430122476788202992,14033182213302665297,246707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w3,w196,w2,w24,w112,w46,w218],[w3,w2,w24,w112,w46,w172,w218],[w3,w2,w24,w112,w46,w218],[w448,w3,w2,w24,w112,w46,w172],[w449,w3,w196,w2,w24,w112,w46],[w3,w196,w2,w24,w112,w46,w172,w156],[w3,w196,w2,w24,w112,w46,w156],[w215,w3,w196,w2,w24,w112,w46],[w3,w196,w2,w112,w46,w172,w206],[w162,w3,w196,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 465 [16457889229755173060,5063808172893815746,7197925513430828319,10127535819900974022,4363123882688724285,6121741526058613900,5905412382848406772,5709486996230221883,13051164492073554421,9214610547168466168,4268351676449827644,13899493485652501190,4363016330699098312,17565794726864174476,4362978910041551901,14935076492676447372,7217936169667018224,14271414989914100836,932472981127676610,7256062830601883452,8875577568908815164,4740241677694520267,2254692228080016412,16446097328938992597,4980853903232988772,5513464446193714237,8070701659708099656,16446097206830958452,13854146059889952449,17566220936967109958,9494640469912306493,64288629803731084,5063808172011299312,16464049682402653151,7225215562933326513,4463840410191269366,5905296984943959812,9668192602920276468,64288629803731020,5712330429668226160,12350574723068599877,17784540063444282188,3737825429211115021,12120276502079762930,2050386892928537072,14141922814586544368,17587750567788958195,14034658208102855761,16099246892118164418,12949041090392212035,4268150142500390083,13852038079494403883,2584850867524666307,4340561797469912568,66228735309087]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w2,w24,w112,w46,w219,w172],[w398,w3,w2,w24,w112,w46,w172],[w3,w2,w24,w112,w46,w172,w394],[w168,w3,w2,w24,w112,w46,w172],[w213,w3,w2,w24,w112,w46,w172,w156],[w213,w3,w2,w24,w112,w46,w156],[w213,w215,w3,w2,w24,w112,w46],[w213,w3,w2,w112,w46,w44,w172],[w213,w3,w2,w112,w46,w172,w206],[w230,w213,w3,w2,w24,w46,w172],[w213,w3,w2,w24,w112,w46,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 511 [16968731602686045163,13239658974069231371,795777224521342828,13126633074051386347,6740596376418693344,4255351063356589023,18352181589423373067,12733853990135022653,13153760384887208112,13744617637403475632,4350671543567110320,7256634566494172342,4890639866163620619,17490523767927657413,14662536742239420477,17559599839287385899,10048083957419551665,13020671281040421559,12590458494756565218,7817065653036858603,10055196624335702892,4335607095798414396,4335704149279891262,17569619432146156587,17565100966485441649,516554119989443697,4464109308707328688,4385395492183026528,13307340318606574559,13133622718499586738,3138036988417959090,4950783117643984171,3117251989596913887,17632916658620943147,4464389635113475085,5497910472003824532,4899987756182587080,3130559017850811062,5436397938457835295,278989724673870988,14135439457079571640,3119669923040422982,13117591172672105291,13451883427107872944,4464387376531029682,4382830037912563812,822127661919227659,2164906832517876494,13885375833592171308,7830436269294632434,3764440093414383468,12684141449741419487,16096135612509916786,16108523762225313008,1111301957127554288,16414287893565294278,4335889409326178112,5709453870768372284,13247289597710175050,12878718091775882163,7189445997254953888,809604819236637515,12714729665362332460,15202391743534222254,4336056311595971935]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w118,w3,w2,w24,w112,w117,w172],[w3,w2,w24,w112,w46,w117,w172,w156],[w3,w2,w24,w112,w46,w117,w156],[w215,w3,w2,w24,w112,w46,w117],[w215,w3,w24,w112,w46,w117],[w3,w2,w112,w117,w44,w172],[w128,w3,w2,w112,w46,w172],[w3,w2,w112,w46,w117,w172,w206],[w3,w2,w24,w399,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 491 [12988885592695960746,5570749243158757054,4466956085945371406,13174434377429828820,6930085301949198014,7115946549235918655,7371068282138979072,5065254662098551496,3189918377852568310,4543674816259318470,14286654636646809079,15985207112154622978,3199247610607948989,5514205521118807596,5432702776607392968,4676658625660732598,16574021098940424900,11231376704669005505,15946573230380932396,15687970295864183707,15954491867913873853,17493338586572860493,11546653641050648333,5561491178540679878,5425446002293270093,7873382298958908262,16936643197436095467,12591707128280823531,11826070750307426027,3183027625340323563,13406068110534196726,7641242140726385248,16999796367703116683,13180820852263173622,14306716007987351143,16097734299899137633,4683379347955803219,1147081973092207595,7396008615491825332,16104606145508926650,17639109673411795715,4890818832716009280,16090592723599036078,16131168549383619923,15988972712691066451,17295526665307024349,4680383135668631105,4463265210655558523,13419335336368933749,16576449371777481632,7045350050872649904,17343557138786237451,12731873718129415485,461992656260429315,62972080]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w162,w3,w2,w24,w112,w46,w117,w172],[w3,w2,w24,w112,w46,w172,w318],[w400,w3,w2,w24,w112,w46,w172],[w3,w2,w24,w284,w112,w46,w172],[w118,w3,w2,w24,w112,w46,w172,w188],[w118,w3,w2,w24,w112,w46,w188],[w3,w2,w24,w112,w46,w172,w188],[w3,w2,w24,w112,w46,w188],[w364,w3,w2,w24,w112,w46,w172],[w118,w3,w2,w24,w112,w46,w365],[w118,w3,w2,w24,w112,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 503 [17792573575545902047,167723471664270315,18356306715916623691,14662536744125852480,14035959380605026806,15127228763588123058,16972918603158209021,5425629453968744331,7416280035720117052,6944808325520018299,12949690672476031883,4680383416351720627,7617247515655949131,15987046631093977590,14662536742065934182,12956015959527328523,11723630950875182016,12745385113651120955,10036467219359642290,12987472295254602780,12699072344127222704,8954553471854330032,13180863196599220666,16451916503798690990,12717116700091959232,13019831669690007230,5052549159468463211,4464491537517804558,4557911170018621157,15954280789481373177,14662571676218429405,5342359307864558459,12090613156876398491,17503185795262558368,8974403620997659728,16081083260708279263,16961598274723295587,1147026261234355894,4680383415826255684,12974847600958377963,3452997569812119038,1100262873368891240,8985312329289978101,3423567378769461940,2227980975114535944,16091633894332364742,3118247922729968483,13240221076605461471,16464187767115988156,17853504959643601072,18140146029665446786,7226504871011597236,13835309312152946630,8954918251750493767,13541175369003874351,16464109172924594063,4934989777299456688,7978059389271309414,14143712525715435584,13126979430253853111,174]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w118,w3,w2,w24,w112,w46,w156],[w118,w215,w3,w2,w24,w112,w46],[w118,w215,w3,w24,w112,w46],[w118,w3,w2,w112,w46,w172,w206],[w118,w230,w3,w2,w24,w112,w172],[w162,w118,w3,w2,w24,w112,w46,w172],[w118,w3,w2,w24,w112,w172,w242],[w401,w3,w2,w24,w112,w46,w156],[w3,w2,w112,w46,w44,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 482 [1027452934466062536,10150512428999519040,2590807938751539982,4934955932288463076,7116450980160487270,4020109932951492,8963336741310227580,7117871830668704908,17765621971552880836,3117846521803204202,7225547606068576948,14162773853289065230,16096626116106943560,14468297346615467331,13382381257124796855,11204000843026773954,14184307786796025798,6923122988672586744,15448706637615238188,14180347064410747581,16099362078879034036,560628737880489043,4465669794012053508,1143313615484960529,15988972721242194164,4466960413716232634,8997450204640672918,16937540169885281038,13744623975751133710,13766930948735349680,13740676774137368075,15037713695003812064,3110697550402277559,7522101943425768971,16072132169755254539,11873245586803936099,7196535859167803997,804918506449788673,5527673738270579580,795989155451939404,13740498675267714736,3183033136995582206,11204000587020176139,16999818092179303659,19105668508871645,9231253767379960500,464117328175522481,2878576223587810800,3178047835078690833,8587481779227608108,861944483552294064,7115735849898492895,12527583891648709360,11531253472645267691,1059136164597953503,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w158,w3,w2,w112,w46,w172,w156],[w158,w3,w2,w112,w46,w172],[w230,w3,w2,w24,w112,w46,w172,w156],[w162,w3,w2,w24,w112,w46,w156],[w3,w2,w24,w164,w112,w46,w172,w156],[w3,w2,w24,w164,w112,w46,w172],[w168,w3,w2,w24,w112,w46,w172,w156],[w3,w2,w24,w112,w46,w156,w242],[w3,w2,w24,w112,w46,w172,w156,w318],[w157,w3,w2,w24,w112,w46,w172,w156],[w157,w3,w2,w24,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 432 [13905992785006354568,1431890358776053247,16068876524811561715,16069815300177923427,4463275413123880051,9745213651525295975,12814497893268190255,1120004362815082007,3394772103790842317,18355673586824855028,17789533056101253186,16144865224268267837,4890836343069732881,3415485533971759863,4466396754032443396,1012874368323432407,8108201130352145375,2237140076339578032,12461705552718462201,4340071728093688799,9502432795563047499,512852270495841777,12957616665230755358,1431930337268839379,2584787666098068981,4465161663973375484,16029400927097184486,15254733741797948915,5205588345690930675,4412124920053751612,13598532092157985759,3115412887915711671,14109842519812726588,10024039962771583955,14944033438344952860,12591706247198274499,3115131137595227195,17560291921190176031,13924973913485304125,15200071217845845491,63824863311266092,508301694781397824,8349505749933632556,3160694655859998735,12311997148196121388,17494718452433839148,4463215930882611261,5201379121093664104,8980733699595403168,8925548984169755615,10055389665637944267,4340128548737969020,12710428049182616555,7052562163424100030,14894181075414596539,13742285428952844722,16961880827905566670,1990]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w3,w2,w112,w46,w44,w156],[w158,w3,w2,w112,w46,w156],[w230,w3,w2,w24,w112,w46,w156],[w3,w2,w24,w164,w112,w46,w156],[w168,w3,w2,w24,w112,w46,w156],[w3,w2,w24,w112,w46,w156,w318],[w157,w3,w2,w24,w112,w46,w156],[w3,w2,w24,w395,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 475 [15200424220935197377,3198331810755961537,13126887634762804353,3190286203381762916,14174156440870071366,9502427420957813858,3197802350445982903,14520695004390946348,1982674174660317666,15056062406445748168,4463665125571419095,3240408044949200856,17372985143089730527,4463556759250872637,13327721258647019337,4463374629576719857,13687351834646090121,6043735308577791933,16072796849869045232,10655443984127351955,4463247412084424190,16085237131447876890,4464936260271469731,8205325747986385786,8523907043004036226,5416787104894772743,2255056537587002797,2182958226187007161,3191693581233105707,13175630341431315275,15187466857365594802,17569624201241791194,12267227839159285533,289359840808263467,16070285282276269885,17859655403392928931,16878919124212628781,17344452855808697311,4403181228591671613,12961145383662305990,3115919754307535537,4268832077445694431,12961078338346152479,15767861740872426449,1431930599898338266,1437411015234362872,15007083657065217835,9502381753728201203,1890932005179102200,3110609920607903549,3207340071154756669,15937724950926811848,3395199989392878813,11186370500890410488,3171308512721740767,13023200518580420080,9436777537914748404,20314768067846854,12880310519137829572,3199293156461769394,3195055389130174222,7478159985522898476,17772293808473686726,3198880315295627837,14662536743334216438,13022461646742498091,4877463279216376900,5238181910440751796,4883906729152355467,12948907430811265956,63091890]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w3,w2,w24,w112,w46,w450,w172],[w215,w3,w2,w112,w46,w44],[w230,w215,w3,w2,w24,w112,w46],[w3,w366,w2,w112,w46,w172],[w230,w3,w2,w112,w44,w172],[w162,w3,w2,w112,w46,w44,w172],[w3,w2,w112,w44,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 403 [13541122788761267179,2255379534570189023,5309997538227807812,13742934972764483252,16950263354224348776,3201503991610164283,3174506876889993184,5431764566438080991,7116921915352442038,8418965255322690772,9561190710045472331,5424804682642273480,7810938808987595851,5466768840600640876,17951149849030896861,13021706099951094673,7387660359927378612,7405824663943400236,17430240877200975802,14601442622459055168,18353311005874970536,12748049311995718464,16927691737928542392,2207859131323915841,796753175274240555,13741292461758606142,16192897016811691680,16979662074935295665,3144289760171703019,14034538888387235563,4463595797865347746,12326822683826850811,792745976108170742,16968009695996152746,16071955157279163863,17906612842892302867,17488234582990851013,13257258037161289277,16964520898353142640,13884794205548446177,1009580415916911778,12227477689053670299,53689911883706848,724526142206249502]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w3,w2,w112,w46,w172,w367],[w212,w3,w2,w112,w46,w172],[w230,w3,w2,w112,w46,w172,w206],[w162,w3,w2,w112,w46,w206],[w3,w2,w112,w46,w206,w242],[w408,w3,w2,w24,w112,w46,w172],[w162,w230,w3,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 403 [2169767154044286689,15047302039316664800,13036546578610627264,12817436673699434174,1904470351622877646,1055993157930508667,17789511000539049991,2167500118148886845,11834892540391375328,2207010139120075242,15333273149917668320,15579041464894485696,4353974417384291824,16934031440146599168,16352799839231530752,10961181860538933005,4890642292971355149,12017515197640863963,16047103788531322172,1006203569953158608,1777492062156594367,14105520788399209601,486885598288428534,9286846299958730891,79050616596729617,6986990405281594398,983541696805408060,14114066144356975072,17402216926905501378,1737827712511820093,14140723184722304792,13681330601023364570,999125245666069929,39263601864990685,16945998373833912459,12808740580632346292,13744617592099748280,12952562225007546544,12881085142574346416,15258389870586802361,16946494801176182269,4344915875192676512,4296635024781601596,12732746586846530363,49733364348291952,5425442318977797692,4385670674432384779,18290174377044729611,118795511016509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w3,w2,w161,w24,w112,w46,w172],[w3,w451,w2,w24,w112,w46,w172],[w3,w2,w24,w112,w46,w409,w172],[w52,w215,w3,w24,w46,w117],[w52,w3,w2,w46,w117,w172,w206],[w52,w3,w2,w24,w46,w172,w188],[w52,w3,w2,w24,w46,w188],[w118,w52,w215,w3,w24,w46],[w118,w52,w3,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 409 [8920359192796330047,16099362260858399947,17334882530506492368,11253259804228754701,16115354946488124383,14016292120663293027,14462262122978521318,16981504108160856070,12949749596738808684,11244430499793340099,13170430505832574108,7380307477284764855,10055206399102978884,1025484415054361520,7801473449130344452,12735826488478556644,13598531872913143760,14033995903589272759,13742943963371846070,4340896962323264984,809244612677561452,7206801397418552078,5065934843301749915,7617392272252102214,10114537175160101678,8770649889589552717,12343428757934771867,11230740583124998988,12725936539571146139,16352817205922167229,2036121693630144731,13382089128049098420,5173712093105995454,11212566736586644286,5834896856552807292,432880461794806683,7358577906218409542,4976271012857099963,5834345038469152894,9100004513445908348,16839491704792396870,8495511333967083113,13450761994403027867,13382098707937954237,12732214567358959113,13384057878744899817,11724081386713]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w52,w3,w2,w46,w156,w206],[w52,w3,w2,w24,w46,w156,w242],[w52,w3,w2,w24,w46,w172,w156,w318],[w157,w52,w3,w2,w24,w46,w172,w156],[w52,w3,w2,w24,w46,w156,w318],[w157,w52,w3,w2,w24,w46,w156],[w52,w3,w2,w46,w206,w242],[w3,w4,w24,w29,w46,w102,w172,w156],[w3,w4,w24,w29,w46,w102,w156],[w3,w4,w2,w29,w46,w102,w172,w206],[w3,w4,w2,w24,w46,w102,w172,w239],[w245,w3,w4,w2,w24,w46,w102,w172],[w3,w4,w2,w24,w320,w46,w172],[w3,w4,w2,w24,w46,w452]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 359 [10321829097419837415,701925722190532238,16112721645619092334,10019955785316104387,4613480433892714247,11504064682266420326,16072955258584317964,4902852874930616259,10105507714882985888,8530598823008533023,12411345289217107574,7827145769189224934,17350663799425450975,7406722409378012221,17311841935895852647,7362292942717460385,16618835016073309343,7827091361487239601,4504698099733675638,11212733715576842395,65792781256957450,8135349139689999230,10445278085946691687,3931907333571383542,14114262600443561299,7306043069081937262,14114170647183324869,13105176806736780415,4268107815059699155,15402833868994371421,1035214343212578241,12949486942195497756,11040772092369409497,11212611903640821659,3844837798440612620,13564334016326868573,3523455198856079646,3871289971824287006,8105401118]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w3,w4,w142,w24,w46,w156],[w104,w3,w4,w24,w46,w156],[w3,w4,w2,w24,w46,w102,w156,w206],[w207,w3,w4,w2,w46,w102,w156],[w158,w3,w4,w2,w24,w46,w102,w172],[w3,w4,w2,w24,w46,w102,w156,w239],[w158,w3,w4,w2,w24,w46,w102,w156],[w3,w4,w2,w24,w102,w206,w242],[w3,w4,w2,w46,w102,w172,w206,w239],[w3,w4,w2,w102,w206,w242],[w3,w4,w2,w24,w453,w46,w172],[w3,w4,w24,w29,w46,w117,w172,w243],[w118,w3,w4,w24,w29,w46,w172,w243],[w3,w4,w2,w24,w29,w46,w243,w156],[w3,w4,w24,w29,w46,w243,w156],[w3,w4,w2,w29,w46,w44,w172,w243],[w3,w4,w2,w24,w29,w46,w243,w242],[w3,w4,w2,w24,w46,w352,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 405 [16988671940516286948,4908414400718978705,17791766362735043645,15266971005883718973,16509692468087569907,13057152848994972993,5993820574598237781,4987283852194894622,16099592358235358787,3835329514783504339,11171682150258256757,7921565627347240528,8677854900315533552,2819789299308325666,12819385758626053167,13101467999185645817,4466927803907298227,8265624196106936125,4467223246120769139,2820070435034750813,16318545428500700316,13889318634949248465,17356710903707065462,8206295751802502654,13675674952952345150,13186796653666773453,2115978181190815349,2043908954150149468,6727549264261225531,4277112443099650971,17994607348993055547,11172138878105804627,10676760449643790235,1267529285710617103,10446678779087466256,4652493357415725327,1368201342585918431,13094058890712649591,1126169559182947637,804969913336199498,16942793857105739531,3098727430220785419,12700153911707452928,12745430203624625589,13963783737299567282,1853761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w79,w3,w4,w24,w46,w243,w156],[w3,w4,w2,w24,w148,w46,w172,w243],[w3,w4,w2,w24,w46,w188,w243],[w3,w4,w2,w24,w46,w44,w243,w156],[w3,w4,w2,w24,w46,w243,w156,w239],[w158,w3,w4,w2,w24,w46,w243,w156],[w3,w4,w2,w24,w46,w243,w156,w318],[w157,w3,w4,w2,w24,w46,w243,w156],[w454,w3,w4,w2,w24,w46,w172,w243],[w323,w4,w2,w24,w29,w46,w172],[w3,w4,w24,w29,w37,w46,w117,w172],[w118,w3,w4,w24,w29,w37,w46,w172],[w3,w4,w2,w24,w29,w37,w46,w156],[w3,w4,w24,w29,w37,w46,w172,w156],[w3,w4,w24,w29,w37,w46,w156],[w401,w3,w4,w24,w29,w37,w46,w172],[w215,w3,w4,w2,w24,w29,w37,w46],[w3,w4,w2,w29,w37,w46,w44,w172],[w3,w4,w2,w29,w37,w46,w172,w206],[w3,w4,w2,w24,w37,w46,w107,w172],[w96,w3,w4,w2,w24,w37,w46,w172],[w3,w4,w2,w24,w37,w46,w172,w239],[w245,w3,w4,w2,w24,w37,w46,w172],[w325,w3,w4,w2,w24,w29,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 457 [1225110255260205284,12970443893362667030,1068442856604217346,14524636101226156883,16954045675790365617,9014936634611277298,2462092690043710276,5280793500379173855,10656250278020291401,3119683862780976156,6335162496457719287,17379370337366914859,195672880513806354,11816552480223348571,3654472554410400319,3130975316671062683,16945272209535891783,16917555651738318386,2292883455522555329,14903232243327810751,16420121208892870362,12682663346633435840,16081859487777413072,6049531352785597411,6790853072686569995,6504336189617581244,1005476209605278401,11601224120216798428,17324852977930628164,1126167912934268816,1877737501208660170,2157474770860032428,18018702064111718377,17946722443772097696,10249616489975517088,4464274373685343823,4111624165791096750,17310961616116735503,13952427758773682064,14322761942871248458,2160261850942714361,12882797284297848569,1004834741671320128,15298134058249186394,1963848979522141689,13410495582719685757,13102109358794260931,13708382492456384465,11257665240010177068,17298112837097770971,1677245278525071165,16113279399516955615,16504314993944974067,10439293323573711283,6833628655394372459,4463601379666486239,16073133725364314094,443123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w412,w3,w4,w2,w24,w29,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w413],[w106,w3,w4,w24,w29,w46,w117,w172],[w118,w106,w3,w4,w24,w29,w46,w172],[w106,w3,w4,w2,w24,w29,w46,w156],[w106,w3,w4,w24,w29,w46,w172,w156],[w106,w3,w4,w24,w29,w46,w156],[w401,w106,w3,w4,w24,w29,w46,w172],[w215,w106,w3,w4,w2,w24,w29,w46],[w106,w3,w4,w2,w29,w46,w44,w172],[w106,w3,w4,w2,w29,w46,w172,w206],[w106,w3,w4,w2,w24,w46,w107,w172],[w96,w106,w3,w4,w2,w24,w46,w172],[w106,w3,w4,w2,w24,w46,w172,w239],[w245,w106,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w29,w46,w172,w352],[w3,w4,w2,w29,w46,w352],[w79,w3,w4,w29,w46,w172,w156],[w79,w3,w4,w29,w46,w156],[w79,w3,w4,w2,w29,w46,w172,w239],[w79,w3,w4,w2,w46,w172,w239],[w245,w79,w3,w4,w2,w29,w46,w172],[w245,w79,w3,w4,w2,w46,w172],[w118,w3,w4,w24,w29,w117,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 444 [13447567189247308736,4467539903021727219,7815982533029358623,17609274318058222559,4903286354565073747,1027588241013313545,11599318846854348272,1121662031139096260,10444785643712810762,17316064558829350656,5264507920136670985,17572779982274492943,17572904175225783542,11599520896080887288,800502310827958516,16099370359944836063,17572866820602197408,795804185605585768,17572856585470845364,13536782112538448889,17572842079646325763,12686922935696613124,11027398902365309626,13780451639150819504,409980435533086192,1265815046819360819,13552229799266728985,136267096947334081,17276339235490863374,11027397943746563584,309264789790601440,17356659657572876356,3473120334779051837,10439377544792840451,1999951457192831289,16482079252868706748,16145118920786058803,17572781588595351088,12817521620414365983,13839239683409555733,10020495835040259599,18299214953365571760,3110680620333858621,4802614705981616,7859063714835598957,1049355153758545617,814394179156810394,924627727233030411,3482124]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w3,w4,w24,w29,w46,w117,w172,w156],[w3,w4,w24,w29,w46,w117,w156],[w215,w3,w4,w24,w29,w46,w117],[w3,w4,w2,w29,w46,w117,w172,w206],[w3,w4,w2,w24,w46,w117,w172,w239],[w245,w3,w4,w2,w24,w46,w117,w172],[w3,w4,w29,w46,w117,w172,w206],[w96,w3,w4,w24,w29,w117,w172],[w3,w4,w24,w29,w46,w117,w172,w239],[w245,w3,w4,w24,w29,w46,w117,w172],[w3,w4,w24,w29,w46,w172,w318],[w400,w3,w4,w24,w29,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w188],[w3,w4,w2,w24,w29,w46,w188],[w118,w3,w4,w24,w29,w46,w172,w156],[w118,w3,w4,w24,w29,w46,w156],[w118,w215,w3,w4,w24,w29,w46],[w118,w3,w4,w2,w29,w46,w172,w206],[w118,w3,w4,w2,w24,w46,w172,w239],[w245,w118,w3,w4,w2,w24,w46,w172],[w118,w3,w4,w24,w29,w46,w172,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 504 [2170771325208444725,1518623245723514117,6005993503457702899,351126774396301363,10439960006893052466,15696906564343760185,13572656664767798569,690816860415922997,3472310656881013507,14465213015551506834,11374738210818042046,15860284205032332365,2934660486609875136,15205523901339639149,15046768023370906073,2934291467906375465,1092441984105050781,3866906542896860664,16361106843706436010,6474445896179273201,15061408743104578783,11096992961976769801,11315809755650165506,3523291836099244517,1105833319762883923,12865414820103320158,10064326029250603192,2248156391099543691,11471550472862753636,10038788104126527889,2490576339185698015,1998679711970581408,4976359155385047933,664625627298720046,17658389398246985231,2526451161694904397,16114511990602206985,10492192672194636548,3528852787522737300,17524244132515141945,351038823508010019,5032429441326636,8970123498420933849,2158120032326657986,11687731168831878042,11069003794063941520,17640813035736859871,11538854797316438557,16071382102901402203,13900870758143810721,2174681028659984887,42293]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w118,w3,w4,w24,w29,w46,w188],[w3,w4,w24,w29,w46,w172,w188],[w3,w4,w24,w29,w46,w188],[w364,w3,w4,w24,w29,w46,w172],[w118,w3,w4,w24,w29,w46,w365],[w118,w3,w4,w29,w46,w172,w206],[w118,w3,w4,w24,w29,w46,w172,w239],[w245,w118,w3,w4,w24,w29,w46,w172],[w118,w3,w4,w24,w29,w172,w242],[w401,w3,w4,w24,w29,w46,w156],[w158,w3,w4,w2,w29,w46,w172,w156],[w158,w3,w4,w2,w29,w46,w172],[w245,w3,w4,w2,w24,w29,w46,w156],[w245,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w29,w46,w156,w249],[w250,w3,w4,w2,w24,w29,w46,w156],[w158,w3,w4,w2,w29,w46,w156],[w3,w4,w24,w29,w46,w172,w156,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 499 [11389490522692033481,16989769366750460942,10440558841809723184,3827548431284499257,18420250108269411516,13455290908585889760,11059797058759673802,1504074167591271509,8944516032767141824,5300988778060589602,14685053986617474220,13610147706789612490,5833477343703481871,5036114307672130831,4833733780092351455,17853146689902482655,3824927522391658320,1085734688582923093,10055319345360480195,3525137699257423065,1234605981279925407,14848223469763102985,14684764153199931627,2866474339916320327,14989351383913411870,15254219280765456537,2864888394373908953,6325238134676591839,13308663895952325285,11144482505818579965,5617916943167213042,13242770819499916401,6159934950907048112,10655597296745095650,16059471953265555,628633703076599007,12684692777704363231,15613989497413876410,18094883929018320209,16073432763471745281,11623212161916979972,16086286903327854832,8552642112692477805,13092064369988545323,2163331274795674885,491420222122630491,5616517260854096863,85360274122084241,41003469381506271,11599319340753989753,10439621674533996331,13929054206261133564,1288396693264485873,3310186269736113375,5616310750516460827,18158551415893843744,5616249392350560508,74479410]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w250,w3,w4,w24,w29,w46,w172,w156],[w3,w4,w29,w46,w44,w172,w156],[w158,w3,w4,w29,w46,w172,w156],[w3,w4,w24,w29,w46,w107,w172,w156],[w96,w3,w4,w24,w29,w46,w172,w156],[w245,w3,w4,w24,w29,w46,w156],[w3,w4,w24,w29,w46,w156,w242],[w3,w4,w24,w29,w46,w172,w156,w318],[w157,w3,w4,w24,w29,w46,w172,w156],[w157,w3,w4,w24,w29,w46,w172],[w3,w4,w24,w29,w46,w156,w249],[w250,w3,w4,w24,w29,w46,w156],[w3,w4,w29,w46,w44,w156],[w158,w3,w4,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 485 [17946573626921985247,1161388565846289824,1082760834157619969,12705303259609173854,5827922028326160568,11971939589171831029,2657119404919165701,1225278254959496711,18428738629666684400,2657020760826090061,5616219967715598091,5617407782289470337,11555995709203939554,1106333531929436043,4468856129635606878,16147306677822043475,5930676607703268848,207536178560556800,16072789962103014720,11338756946374036004,16208461522600056146,5616202375394972565,11389327494462104067,1021513232767786480,6392204000824254709,16517480463055825547,14213215822457609713,2867138368490525495,10127646657911469362,1129307025494950367,11599319430614458617,4940723735988838644,17524877392729945311,5616148098229224269,17325479034887933779,5618017194548064400,16117416532359992195,11599318883659073844,17296372375484583408,13802561182564056077,11599319499317158134,18101338288160018676,8638834260135887693,5859553669116015839,5842634467688993105,16098367416648930577,1391038470034896627,17667874092498505206,6139216619227395552,1233512704192667891,4962704230729270495,8380625257271414260,5618316259949005308,16191652277722674580,16077081969825210128,17317711792538852932,1320925873321405469,5617207952280997361,17572875656602312533,9605613697472220663,17596935545114154207,16124379795074037069,17280123615845416276,16075121614825393664,5617225545089413732,86]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w3,w4,w24,w29,w46,w107,w156],[w96,w3,w4,w24,w29,w46,w156],[w3,w4,w24,w29,w46,w156,w318],[w157,w3,w4,w24,w29,w46,w156],[w3,w4,w24,w29,w46,w450,w172],[w3,w4,w2,w29,w46,w44,w172,w239],[w3,w4,w2,w46,w44,w172,w239],[w245,w3,w4,w2,w29,w46,w44,w172],[w245,w3,w4,w2,w46,w44,w172],[w212,w3,w4,w2,w29,w46,w172],[w3,w4,w2,w29,w46,w107,w172,w206],[w3,w4,w2,w46,w107,w172,w206],[w96,w3,w4,w2,w29,w46,w172,w206],[w96,w3,w4,w2,w46,w172,w206],[w245,w3,w4,w2,w29,w46,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 466 [4465107322826723813,5996841169071628206,4472027485839494709,5788706017342873103,379869121586725647,14988231567255789808,4549749840197656153,3882377704619523570,4491460074074480211,16564509342996619509,18069531781634528529,4111581191304344397,351111781119106643,2760127562196078071,10830582636077928528,2315586264091483663,3523290518474313808,2233878156660528403,5995789802808544858,18023302308788559646,11670325476179542861,11669484477283098382,3728062265896936060,7214673882740814780,11034382395834577817,11374984101135070517,12350241658586919131,15914607325362396613,11316435094322600923,920508870722378764,12728947093688552605,12751138462514128296,10019113935285743005,5616671680715558027,15785029767581986982,2997913779405125334,16215926841013039658,1135171049417203616,13136422124801138700,11326212257194855920,17019373806436639967,14406149872643959788,6570448723139783798,6572353247231470828,10052309958050180187,4633639768986541058,13104403393776754156,10027102308468244406,12749347247023374987,18239014229872704517,5570351224267284204,12369836683548167916,17573480653798506667,16074189175180685723,510278193797663475,707475121464277456,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w245,w3,w4,w2,w46,w206],[w3,w4,w2,w29,w46,w206,w242],[w3,w4,w2,w24,w46,w107,w172,w239],[w245,w3,w4,w2,w24,w46,w107,w172],[w414,w3,w4,w2,w24,w29,w46,w172],[w414,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w254],[w96,w3,w4,w2,w24,w46,w172,w239],[w245,w96,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w172,w254],[w158,w3,w4,w2,w29,w46,w172,w239],[w245,w3,w4,w2,w24,w29,w46,w239],[w245,w3,w4,w2,w24,w46,w239],[w3,w4,w2,w24,w29,w46,w239,w242],[w3,w4,w2,w24,w46,w172,w239,w422],[w423,w3,w4,w2,w24,w46,w172,w239],[w158,w3,w4,w2,w46,w172,w239],[w3,w4,w2,w24,w46,w239,w242],[w3,w4,w2,w24,w46,w172,w239,w424],[w255,w3,w4,w2,w24,w46,w172,w239],[w402,w245,w3,w4,w2,w29,w46,w172],[w245,w3,w4,w419,w2,w24,w46,w172],[w420,w245,w3,w4,w2,w24,w46,w172],[w402,w245,w3,w4,w2,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 414 [3985107829065445857,18357926484831502639,6561187963247286093,17379142476181010401,16113082518121437485,5618752772759551939,12784450548049174320,13895589996044344342,14901794077293808093,14830004604070026030,18281475075173527246,872298051853728371,4087595438200138331,17748121140856556704,14249910211083967389,13449351316303364565,13093568773283494357,6191114628470518193,1989919265066177567,17656910230734364443,8596799702167423824,2158029122815331338,1991081152267177326,8421569718387060928,12787091193177693959,6637494529511256497,4259344342981565469,13958009895099108437,1980471663058285287,18158529208213265179,11623219394154396811,11623227636197142752,15914605580785680656,17356904720321486080,5616000163685400381,11313341174087807111,18047294913243864028,13670480934868892467,17573001000927392991,8421621575151894977,18162962105781787614,15839443417935499744,5616005729963872203,49733113736859783,1113760199209648347,14991850707609510108,5617348628508098761,7443871539499687688,16060362992504389644,17333120333856767428,2034406545560682301,5617906456716192620,7830057385671466023,14988284880582139691,17294582043671199974,468534204237]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w245,w3,w4,w2,w24,w46,w421,w172],[w369,w245,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w46,w144,w172,w206],[w3,w4,w2,w24,w46,w172,w216],[w3,w4,w2,w24,w46,w216],[w363,w3,w4,w2,w46,w172,w206],[w79,w3,w4,w2,w46,w352,w206],[w79,w3,w4,w2,w46,w172,w352,w239],[w79,w3,w4,w2,w46,w352,w239],[w3,w4,w2,w24,w46,w172,w352,w426],[w427,w3,w4,w2,w24,w46,w172,w352],[w3,w4,w2,w46,w352,w206],[w3,w4,w2,w46,w172,w352,w239],[w3,w4,w2,w24,w46,w352,w426]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 394 [16099539364454455087,8284218542526612596,6290949176140012827,8559086058039139291,2932560083762752364,2223456447709961179,13860914015782099803,3683695950190742974,17853496103972707867,10642502562716377405,4057163717576055630,5618176453243796604,3869123678138293064,2169361257415152475,5832412337392432099,16797936103860409311,17658469133135222201,12818177977883580493,13449838025269821366,15796461419705515453,6619125406653701083,5557119968687676251,12817713875727014875,13896716476627288557,15842259077113650703,988748740607980512,13173044027270738059,17127191503292849176,15792764741577944577,12686004297054092302,7816082874488011586,38366297202638891,5617179792889725081,17428787719299194776,7515934853903175186,15784556699077369819,17067757609987399710,16211839024462879963,76579890716865968,13817091120686814175,15784498497209515533,14244899862942862832,12876042762486638152,136281454180328514,3100592965141001220,3834372550197161998,1093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w427,w3,w4,w2,w24,w46,w352],[w3,w4,w2,w46,w352,w239],[w79,w3,w4,w46,w117,w172,w206],[w79,w3,w4,w24,w46,w172,w188],[w79,w3,w4,w24,w46,w188],[w118,w79,w3,w4,w46,w172,w206],[w79,w3,w4,w2,w46,w156,w206],[w79,w3,w4,w2,w46,w172,w156,w239],[w79,w3,w4,w2,w46,w156,w239],[w79,w3,w4,w24,w46,w172,w156,w249],[w79,w250,w3,w4,w24,w46,w172,w156],[w79,w3,w4,w46,w156,w206],[w79,w3,w4,w46,w172,w156,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 411 [667290414678196913,13800401347003199632,1028619805255533234,10727361293576317739,2139605584484781552,16074738913765077468,9157646626903142804,15836993812593803030,15792761933250204895,3319085776556496095,15914556549383380187,3072053977049783515,15842294441875528667,15914646702077488043,1050068555527150555,3887133401195481378,2584921371535600579,14394793994724589130,14462629466209014007,11026194940184575543,16988671940516267968,3595194381722652225,5617413135971509278,10025544182351756393,5618171187440562702,940423005557480265,13669038111784287666,12519359019917095469,1012674054965343930,12815870243204291419,986534741522166253,10019867871040102652,1264223970849566972,12816142497610455808,15793563063651841261,10727340880819585243,1930292993727221239,17594203689324221663,6835089963275495757,1564350925928509920,17127717483863727934,12685114989623201266,15914836924865121794,18160959977719116512,1225400340274405595,3110595080879014160,16072697107786350016,4013816980]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w79,w3,w4,w24,w46,w156,w249],[w79,w250,w3,w4,w24,w46,w156],[w79,w3,w4,w46,w156,w239],[w3,w4,w2,w24,w148,w117,w172],[w118,w215,w3,w4,w24,w117],[w118,w3,w4,w2,w24,w117,w172,w206],[w118,w3,w4,w2,w117,w172,w206],[w207,w118,w3,w4,w2,w117,w172],[w3,w4,w2,w24,w46,w117,w156,w206],[w207,w3,w4,w2,w46,w117,w156],[w158,w3,w4,w2,w24,w46,w117,w172],[w3,w4,w2,w24,w46,w117,w156,w239],[w158,w3,w4,w2,w24,w46,w117,w156],[w3,w4,w2,w117,w44,w172,w206],[w400,w3,w4,w2,w24,w44,w172],[w3,w4,w2,w24,w46,w172,w356]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 424 [16081028025392623844,13018810040768318868,16081020226264908466,3098725793355660948,667750262417018352,3105735264399582217,16080951477480984236,5980827769541357988,3102490528603063349,13935907795605184324,9157423193573236157,5616427569281882902,7489881941822528346,18284215223455541233,18280874656696842829,15914556549371755085,16262745493620972508,12181124944696939568,13892847880939713001,18314425902145089968,16088016968631837705,15819542359563980099,15780698846520401755,13092494996014227346,5702966564100124093,7914221875577607421,2798655585580363087,2274931054515219726,10391217981263384004,17305942955872671551,18116611779520286896,16315827692659145579,2475766975432632016,16112290810322233691,12749969954456862531,15914328844238963197,12827697116126174290,18378944123438882613,14857353321943994337,3299691216066621629,13311994120120360013,910293386886954424,628446489971761676,16385842834439103024,2115598032734785058,2026167193754007132,3642049468145802299,18311524269678346739,6620843094329482209,15602593575707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w128,w3,w4,w2,w46,w172,w206],[w3,w4,w2,w24,w46,w206,w318],[w3,w4,w2,w46,w117,w172,w206,w442],[w3,w4,w2,w46,w117,w172,w206,w239],[w3,w4,w2,w46,w172,w206,w424],[w455,w3,w4,w2,w46,w172,w206],[w319,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w456,w46,w172],[w3,w4,w2,w24,w148,w46,w172,w188],[w3,w4,w2,w24,w148,w46,w188],[w3,w4,w2,w24,w148,w46,w365],[w118,w215,w3,w4,w24,w148,w46],[w118,w3,w4,w2,w148,w46,w172,w206],[w118,w3,w4,w2,w24,w46,w172,w258],[w256,w118,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w148,w370,w46,w172],[w371,w3,w4,w2,w24,w148,w46,w172],[w3,w4,w2,w24,w148,w46,w172,w156],[w3,w4,w2,w24,w148,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 502 [10049438178336308075,15806381093584341794,6583097016565235231,15842356561073400859,15802528402420472603,17053472745458453979,17993041163634549484,15799187920360714210,2602884720627670236,13745235568322448190,7813983804762852152,13020166190627019563,14001088271015659213,351126771371924238,7818168412659437251,2266139570278291143,7772046406377720276,3292261923729177595,16284366285960137998,14901775369231770847,17128559089649235134,2025876958084200145,1953307843874274107,1971225728042867468,16999880496133434142,13969638149432914405,14101269894829294037,11357267071292781489,3700581323125764955,11893892032543453663,2506901887835153631,5628269949959768956,3334088228334411251,3319118810999021817,5833069266314277609,2867701294476141791,12805617988697961243,5170615965069729585,4508138589954787143,8970144627071679539,16842510495810526043,14158398776427779280,14117592238615439303,16108007190741724743,17953617296748026020,17328938761768331853,2670437820083724061,11880334657526806714,11880351153631655884,14142346262685929918,17601105295073614753,5618843032234831917,169741840526826490,18116781444380709515,10678949707532532587,2371674040034607679,10937326947484623088,2320200109375353657,217600]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w215,w3,w4,w2,w24,w148,w46],[w3,w4,w2,w148,w46,w172,w206],[w3,w4,w2,w24,w148,w46,w172,w258],[w3,w4,w2,w24,w46,w172,w258],[w256,w3,w4,w2,w24,w148,w46,w172],[w256,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w148,w172,w242],[w118,w3,w4,w2,w24,w46,w188,w206],[w207,w118,w3,w4,w2,w46,w188],[w118,w160,w3,w4,w2,w24,w46,w172],[w118,w3,w4,w2,w24,w46,w188,w258],[w118,w160,w3,w4,w2,w24,w46,w188],[w3,w4,w2,w24,w46,w172,w188,w374],[w375,w3,w4,w2,w24,w46,w172,w188],[w3,w4,w2,w24,w46,w188,w206],[w207,w3,w4,w2,w46,w188],[w3,w4,w2,w24,w46,w172,w188,w258],[w160,w3,w4,w2,w24,w46,w172,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 488 [6592280945841978540,13164280960222255996,14066152168966043327,2317423962944390983,7711059983102874832,8083391617676569595,8558839423593913757,11085791762791838316,13243044499622779213,12949220552992487365,14899523546578115477,10389235487792351175,17855546426683929817,18003491272200506189,6637721926814769197,4259344341119294493,56225484721085403,5832697867839787020,13956882632696717180,16094627341559906736,14174199304326404866,14101810304300466647,7896417322511600417,5426257840751822265,3312917867442679676,16099644624353467840,17854458254339850420,16968505783798741837,6128286610085317387,13092440994631333147,11249875036359270405,7897001669911363452,15352609849235457295,13199924671411998966,6561224391210227417,10027631973963230498,2989529199731335003,18254178910822009883,16103883651292127309,16080429557723542034,3310738541064027556,16104010585340108609,5618717773040141586,17420654678719448171,16072110410289602861,11614205731507455924,11204141672112548642,12982548157907639164,12846885138754686386,14184027386300409269,16324227004965106215,3425968951531375509,5833586052651604183,14199657171189209980,1103653290011326167,8284610886217299909,3404203273019551117,7898026886384777431,13033306731805520354,3310957557117046311,1102581222742482865,11005852868603148229,6043761628144638242,17921194542963445247,33381736272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w160,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w188,w374],[w375,w3,w4,w2,w24,w46,w188],[w3,w4,w2,w24,w46,w188,w258],[w160,w3,w4,w2,w24,w46,w188],[w3,w4,w2,w24,w377,w46,w172],[w118,w3,w4,w2,w24,w46,w156,w206],[w207,w118,w3,w4,w2,w46,w156],[w118,w158,w3,w4,w2,w24,w46,w172],[w118,w3,w4,w2,w24,w46,w156,w239],[w118,w158,w3,w4,w2,w24,w46,w156],[w118,w3,w4,w2,w46,w172,w206,w258],[w3,w4,w2,w46,w172,w206,w258],[w457,w3,w4,w2,w46,w172,w206],[w118,w3,w4,w2,w46,w172,w206,w442],[w118,w3,w4,w2,w46,w172,w206,w239],[w3,w4,w2,w24,w46,w156,w249,w206],[w207,w3,w4,w2,w24,w46,w156,w249],[w207,w3,w4,w2,w46,w156,w249],[w3,w4,w2,w24,w46,w172,w249,w239],[w158,w3,w4,w2,w24,w46,w172,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 517 [2034284648625626141,13094151822238922169,13240839438398239153,18379138599805228021,16103794943399525616,1115907880038940771,13525694502751365071,5062807151672021435,12818424650257410846,12877983458917622825,4907553269059636722,12804213192351673115,14031726459627907394,12991683932957907751,12818442242469573698,14901320185126241897,4976285138573316542,17658573804843217963,17472977826891131213,14902060318653018817,16136674219130638583,14393981713871981492,17594203930510217655,13033296546099743565,1115903291838087675,17636904354593108223,5617412950569770832,5833585734203019168,14678602338825993999,2097300773356392695,3675550768047070556,10027708437018821756,3678451868530284722,17306682850031721228,14496451365542234561,4570348739811864727,7781089220023809746,15479965302560052951,11880259080870325542,3312692311700213519,12717233296680148850,14823636518342359517,16280542674530899911,16102125657950987561,17641403542427651076,13749148649989136208,15976175996956491702,17027267975853694388,14199705026100641822,13672281633198919159,15336846269138059190,8996846588122951092,5610318885303344091,15792723972160609243,12743180129318956140,8948088144038591922,351038830556798384,2039550761080512381,4912387017528322820,17836873525700592304,3408184714470636621,14186176433331953532,10110001458565631475,17836146146317361016,8948507526425227202,12750442945942183726,4345403834364309746,4285370499485617648,198955972]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w174,w3,w4,w2,w24,w46,w172,w156],[w3,w4,w2,w24,w46,w156,w249,w242],[w3,w4,w2,w24,w46,w172,w249,w318],[w157,w3,w4,w2,w24,w46,w172,w249],[w333,w4,w2,w24,w46,w172,w156],[w3,w4,w2,w24,w266,w46,w172,w156],[w250,w3,w4,w2,w24,w46,w156,w206],[w207,w250,w3,w4,w2,w24,w46,w156],[w207,w250,w3,w4,w2,w46,w156],[w250,w3,w4,w2,w24,w46,w172,w239],[w158,w250,w3,w4,w2,w24,w46,w172],[w250,w3,w4,w2,w24,w46,w156,w242],[w250,w3,w4,w2,w24,w46,w172,w318],[w157,w250,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w433,w46,w156],[w401,w3,w4,w2,w24,w46,w156,w239],[w401,w158,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w46,w44,w156,w206],[w3,w4,w2,w46,w44,w172,w156,w239],[w212,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w46,w155,w172,w156],[w458,w3,w4,w2,w24,w46,w172,w156],[w158,w3,w4,w2,w46,w156,w206],[w3,w4,w2,w24,w46,w156,w206,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 488 [15614480210383451904,5618736573252882675,13253468416054189852,5935943519105162096,12870247570075793188,17713910464374389617,16427659055454741293,6666955343114297270,9448420339332929708,17563115829849832395,5617088987986149965,15980143589179318204,9010448083043765758,12695432961345486091,18180461914945958899,3412353363488068831,16076877633525788144,10389523949006797764,3388005070660905840,5617188117287187456,3390136353691823052,5616056140473622396,17714028958825246797,7745432643790925133,17471070129120832392,3422809244346027952,16108617143544903548,4268289784646859220,13308629734520650183,17302071044874302579,13189681230216216016,15213643146170200249,2050185479807788213,3612363779229563660,18002259469008978655,8070786343236601351,410074249962718324,12840654056326183214,410074797528428549,7196570845430734683,13454141812981714429,1012674067121354618,15339154915182436572,15891895927627111595,14831725545706752176,3131885302029422381,10763274215098390315,12683743693620599561,16073666586045914005,2585154148984883906,17446958583824338416,8345578987920761901,3529648787835725023,10789027182562628831,12902616237306131897,6557483895674599094,15051491946951717116,16140142336527834635,3298820614633816292,5616267246580999199,3320240663582]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w157,w3,w4,w2,w24,w46,w156,w206],[w157,w3,w4,w2,w24,w46,w206],[w207,w3,w4,w2,w46,w156,w318],[w207,w157,w3,w4,w2,w46,w156],[w158,w3,w4,w2,w46,w172,w156,w239],[w3,w4,w2,w24,w46,w156,w239,w242],[w3,w4,w2,w24,w46,w172,w239,w318],[w157,w3,w4,w2,w24,w46,w172,w239],[w245,w3,w4,w2,w24,w46,w156,w239],[w402,w158,w3,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w24,w46,w156,w242],[w158,w3,w4,w2,w24,w46,w172,w318],[w157,w158,w3,w4,w2,w24,w46,w172],[w158,w3,w4,w415,w2,w24,w46,w172],[w416,w158,w3,w4,w2,w24,w46,w172],[w158,w3,w4,w2,w24,w46,w298,w172],[w200,w158,w3,w4,w2,w24,w46,w172],[w158,w3,w4,w2,w24,w46,w242],[w207,w3,w4,w2,w24,w46,w156,w318],[w319,w3,w4,w2,w24,w46,w172,w156],[w3,w4,w2,w24,w238,w46,w172,w156],[w3,w4,w2,w24,w238,w46,w172],[w39,w3,w4,w2,w24,w46,w156,w249],[w3,w4,w2,w24,w46,w44,w156,w249]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 421 [16119559477700529600,13899480075724507331,13746593233972871982,17009760167438892744,11204000546613490190,14823542874523447164,8957058072655613389,5617084807466841058,1107408263126388558,13164627425193824011,8706829842030507711,1092984300429605647,1054399829794292267,13816963096333384463,17463652206090399606,2514185012353491632,3326769918035805407,5615994993031392015,13904668070352109713,15698917547179627821,122186862916685300,16117291310369245979,2295887983016788306,5616002568872992268,16189681953234280327,5934344788934868464,2279470082304190770,17365615253600554494,5618367939496489507,13250962282659061698,17361386342600968961,8349433113451043619,11669078283039952377,15182131035626336527,15339007326633593819,13631218442226781681,18119071263782539228,857055631393210384,4464002774980303836,1113760591329823687,2238058250789587980,17298172095615917838,16491933406468304912,361374447630081900,16334830468133830131,796864338649304560,13980777661443531999,16280570787075586224,17403281074669348063,17855118291531652929,6560423027448450637,1989777130221505282,16076473377272634651,14101279196897720146,1031799355243582385,872320693268389403,17810465608307604571,16071974451268464800,5618006664061779940,3121856438361365267,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w407,w3,w4,w2,w24,w46,w156,w249],[w3,w4,w2,w214,w24,w46,w156,w249],[w3,w4,w2,w24,w46,w156,w249,w239],[w268,w3,w4,w2,w24,w46,w156,w249],[w158,w3,w4,w2,w24,w46,w156,w249],[w174,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w46,w156,w249,w318],[w3,w4,w2,w24,w46,w249,w318],[w157,w3,w4,w2,w24,w46,w156,w249],[w157,w3,w4,w2,w24,w46,w249],[w333,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w266,w46,w156],[w39,w250,w3,w4,w2,w24,w46,w156],[w250,w3,w4,w2,w24,w46,w44,w156],[w407,w250,w3,w4,w2,w24,w46,w156],[w250,w3,w4,w2,w214,w24,w46,w156],[w250,w3,w4,w2,w24,w46,w156,w239],[w268,w250,w3,w4,w2,w24,w46,w156],[w158,w250,w3,w4,w2,w24,w46,w156],[w250,w3,w4,w2,w24,w46,w156,w318],[w250,w3,w4,w2,w24,w46,w318],[w157,w250,w3,w4,w2,w24,w46,w156],[w157,w250,w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 479 [5616036031767639851,5910052786059299615,16088880205710198815,1108999174864094004,18344532559847706109,12714418621396327442,10727416167452172146,4807433507782654415,13665034202301404151,3098706301828445872,11814912191687043901,17327320656008884343,15059209999831863248,17569312969475304253,3809958758140678096,18324567049753546229,16100172911643434140,11181158827314509812,16594400507983033870,5617316289507648690,7944239146094159475,16426399318131662667,13169983220629010215,1041659066368768436,3312085222938275391,3809846403689211605,2951229171660693096,13459165518790196098,14967058463791758031,10001026566476173242,12432969809157176619,18071470529361203896,17431957411675804493,16122690931255123789,13814434355993038068,212742511543582646,4407619616042204459,16080950140691546864,8260972920574229044,16090783893099757680,2307496671715456223,423074885758120533,12439213936732206514,12849015262748122177,5617308573935662418,3110583291380531123,1077731516903087607,13186996341210144587,17810478818359828226,6771669141696237661,17810570982441481824,15339104956885776973,3142468338626547186,16076994010374385776,13140041589294170117,2742211720689458020,7256396459586641394,6953446904700395383,2691682715466794998,8241727623474012895,5431480850699743758,7255944552034477582,12818975368215662066,61744668516]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w3,w4,w2,w46,w44,w156,w239],[w3,w4,w2,w24,w46,w155,w156],[w458,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w46,w156,w239,w422],[w423,w3,w4,w2,w24,w46,w156,w239],[w158,w3,w4,w2,w46,w156,w239],[w3,w4,w2,w24,w46,w156,w239,w318],[w3,w4,w2,w24,w46,w239,w318],[w157,w3,w4,w2,w24,w46,w156,w239],[w157,w3,w4,w2,w24,w46,w239],[w3,w4,w2,w24,w46,w156,w239,w424],[w255,w3,w4,w2,w24,w46,w156,w239],[w158,w3,w4,w415,w2,w24,w46,w156],[w416,w158,w3,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w24,w46,w298,w156],[w200,w158,w3,w4,w2,w24,w46,w156],[w158,w3,w4,w2,w24,w46,w156,w318],[w158,w3,w4,w2,w24,w46,w318],[w157,w158,w3,w4,w2,w24,w46,w156],[w157,w158,w3,w4,w2,w24,w46],[w269,w3,w4,w2,w24,w46,w156,w318],[w3,w4,w2,w214,w24,w46,w156,w318],[w268,w3,w4,w2,w24,w46,w156,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 476 [13676803923751591132,14033764944266005949,13975475433020194253,13065895655275289634,6896899353425870774,1123716221172002293,3528356113507889395,10512831230189195959,17303690824698411355,1094646314042454576,5985095901425717283,8264869940595223310,9044646351033103,3527678951521467986,3099312197685564175,16122200974353147103,8580476618206737908,1278349918350618411,12817487376963918844,15839471076482887157,58650132167470603,16131997192828198364,361745712253176837,14114152855356173762,15914437188515050683,18378942535670439694,14033764940800639069,16082633270952591597,423234975577263714,991033810877545933,17739100510764338908,15801806876617727196,14828039938167912991,4755170280200990973,1106794725654926815,15854691530818043939,8267781816650095740,5616197247147273259,16068946760417802068,16122161176501203170,16079523017471776324,17370350711187832451,14394965600266821872,18411805198428082013,4196777674907296845,13861514641004389599,2382205513681278431,1090676778545065503,15194883394540343539,14717188141984988663,5618069969392899551,63611279141572390,150271491203727119,16098747946687735075,1223325228574688356,1220721863188033295,1102058032030744847,1093755709623008289,8587800504639353073,16114434526292279055,18023142900218591139,16081493286791894605,8168955872918451477,574694620972052560,16094397314134971871,7371815516922407445,423321868257545549,15863329688915107326,3557268475738005584,12672496]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w319,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w238,w46,w156],[w3,w4,w2,w24,w433,w459,w46,w172],[w460,w3,w4,w2,w24,w433,w46,w172],[w3,w4,w2,w24,w46,w172,w241],[w3,w4,w2,w24,w46,w241],[w3,w4,w366,w2,w46,w172,w206],[w454,w3,w4,w2,w46,w172,w206],[w212,w3,w4,w2,w46,w206],[w3,w4,w2,w434,w24,w46,w172],[w461,w4,w2,w46,w172,w206],[w3,w4,w462,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 390 [392572618395089771,2307338710136266528,18065027919745508610,17695027755409718077,6782155340950505037,13165530334708653557,2257894604028229311,16546776072892948986,11669360430472503328,2256866502131193311,4877892920112622620,15126406577078119364,12316005751096202689,5664001873073521124,15171253463119411547,10379672074039495460,16798070912206839369,10788066871919017633,12015527919852889529,12080731154122074731,12871543621353614123,11593004705045433765,16883391705515994544,17052781889497052849,2451570413577746610,6818978970118965920,6561187960743561984,8731909794907956705,17294352662587956379,13967282941389227597,6819489714828303013,11940654865259035093,13094878214959250029,16905850776064826197,16721579050538835585,2166768113663510749,13164452848494742920,16627413509608552127,6618974193060666145,6124250216730920816,22807383771]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w351,w3,w4,w2,w46,w172,w206],[w3,w4,w2,w46,w206,w442,w242],[w3,w4,w2,w46,w172,w442,w367],[w386,w3,w4,w2,w46,w172,w206],[w386,w3,w4,w2,w172,w206],[w3,w4,w2,w46,w172,w206,w239,w422],[w423,w3,w4,w2,w46,w172,w206,w239],[w402,w3,w4,w2,w46,w172,w239],[w3,w4,w2,w46,w206,w239,w242],[w3,w4,w2,w46,w172,w239,w367],[w3,w4,w2,w46,w172,w206,w239,w424],[w255,w3,w4,w2,w46,w172,w206,w239],[w255,w3,w4,w2,w46,w172,w206],[w245,w3,w4,w2,w46,w206,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 475 [17357068640112606059,12892939484542758941,12747204573842600437,18195350975159865090,14323419201425723149,11880337616011223286,2246014145366085114,8213745343648625339,8697004070931404255,974669141333510299,1010777155076937613,1575992747767826871,11180663929265232653,3003911604868803597,1268626612684904882,8205729611319576589,3110827761218148251,17297497140496113819,16120272786780792802,13897465237755379632,15687644686304329950,13380423702533818800,16112732505076514505,13972909114153089537,13387441141033527742,13896421661466365433,11199445786573233662,17009511518345891308,7812635512692055020,14857265068887567515,7826021318720604606,11199497262304291995,13766934280809476319,17419657226382777564,12824499947233542749,2729101444595965853,16099374551148944882,12981027685503975744,6557518138369376530,5616003784941679067,15979170698090372247,15861129987224964473,17067776373405065440,13990943381586292960,15046774690839186894,15135970379163348992,18284705050550918185,15336114469723817549,6770640729645383369,9430306382365776754,16114435677039215839,7812750019508221989,14395111555484221479,18360824779747209454,15919358945876773165,9001829772777246029,8421465280655902511,3319174446905495049,4782243564079673647,370947864428601088,17330517643696136093,38733]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w3,w4,w2,w46,w463,w172,w206],[w402,w3,w4,w2,w46,w352,w206],[w3,w4,w464,w2,w46,w172,w206],[w388,w3,w4,w2,w46,w172,w206],[w212,w3,w4,w2,w46,w206,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1053) (nx := stop_x_6) (decHints stop_P 168 [13167945729759304667,13170614922578474687,13669781675238601394,14825215343582885085,13672293839190474174,16231525908923286965,6557274983633120689,61643205082333403,13168444702714813403,13672285011401037023,11877595306096120498,12818599468771627099,7815645033473041629,11877595306113947500,14452859677282803803,2475587822426776797,14184578274845454817,3315212610385497357,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24))) ++ (((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)) ++ ((stop_d_7_29 ++ stop_d_7_30) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33)))))) ++ (((((stop_d_7_34 ++ stop_d_7_35) ++ (stop_d_7_36 ++ stop_d_7_37)) ++ ((stop_d_7_38 ++ stop_d_7_39) ++ (stop_d_7_40 ++ stop_d_7_41))) ++ (((stop_d_7_42 ++ stop_d_7_43) ++ (stop_d_7_44 ++ stop_d_7_45)) ++ ((stop_d_7_46 ++ stop_d_7_47) ++ (stop_d_7_48 ++ (stop_d_7_49 ++ stop_d_7_50))))) ++ ((((stop_d_7_51 ++ stop_d_7_52) ++ (stop_d_7_53 ++ stop_d_7_54)) ++ ((stop_d_7_55 ++ stop_d_7_56) ++ (stop_d_7_57 ++ stop_d_7_58))) ++ (((stop_d_7_59 ++ stop_d_7_60) ++ (stop_d_7_61 ++ stop_d_7_62)) ++ ((stop_d_7_63 ++ stop_d_7_64) ++ (stop_d_7_65 ++ (stop_d_7_66 ++ stop_d_7_67)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append (LevelN_append stop_l_7_29 stop_l_7_30) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_34 stop_l_7_35) (LevelN_append stop_l_7_36 stop_l_7_37)) (LevelN_append (LevelN_append stop_l_7_38 stop_l_7_39) (LevelN_append stop_l_7_40 stop_l_7_41))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_42 stop_l_7_43) (LevelN_append stop_l_7_44 stop_l_7_45)) (LevelN_append (LevelN_append stop_l_7_46 stop_l_7_47) (LevelN_append stop_l_7_48 (LevelN_append stop_l_7_49 stop_l_7_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_51 stop_l_7_52) (LevelN_append stop_l_7_53 stop_l_7_54)) (LevelN_append (LevelN_append stop_l_7_55 stop_l_7_56) (LevelN_append stop_l_7_57 stop_l_7_58))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_59 stop_l_7_60) (LevelN_append stop_l_7_61 stop_l_7_62)) (LevelN_append (LevelN_append stop_l_7_63 stop_l_7_64) (LevelN_append stop_l_7_65 (LevelN_append stop_l_7_66 stop_l_7_67)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 834 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w2,w17,w24,w46,w42,w172],[w16,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w112,w46,w42,w172],[w2,w24,w112,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 374 [827390435788013179,9114101740127075963,9362054963996615523,819902224614720358,12732151894747689899,13096727960332136880,9659670807306876364,17055328651193660267,15275137772197728131,13261754340357498808,5709072421143163372,4143045784808132145,14653688574882090014,3942973070812367708,2788716886371671539,13539985087150624379,14663211208425322428,14631690574559590430,8066806730843486270,2219011506007079816,6808047418522406523,8866231400101804971,13596622072639371822,141488527403692263,5695699895374818150,17878951508138920866,12325925328955559830,837874840580588026,17414236459779214251,12736391653449771993,12739061504720023984,14653810634949177532,16192332695686896843,8001630895645190640,1009363433595341739,12654845623396905055,14685086074522363439,6850414725953429375,10332084513939711935,12691050299931097778,12938589618328173244,6697046942429544954,813177620285819642,17739416044530495665,914353642316954244]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w52,w2,w24,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w243],[w4,w2,w24,w29,w46,w42,w172],[w79,w4,w2,w24,w46,w42,w172],[w118,w4,w2,w24,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 461 [142632941982269051,1584066099356347062,5730503912348314810,13452286904915438259,12925078853499141308,12569471247332147706,805716755539919071,13035583627869256571,8004787387369973692,7718830168434680162,9475768127115662578,2788832838725333544,13297643209476303646,13982588786809680103,14684949242402573856,8888996031108139883,17726713627114103566,13117635642961341185,16093041582391651575,2806069182755942272,3432563921514638102,11929809960125542195,6891898917495340275,4273659375717971701,11937768230971157262,12610636086943330335,3432026567296883381,9159064853494677699,6653441302454013089,10341705064707324623,1057056287023767033,16091664039046930257,13236328942160518481,16360464989610520810,3874041320486636274,3545420310036835093,427876490418205291,6998130174443563878,16405122140538120982,17473741245283736307,12338362535042429932,2282105591131646805,1536030548123626256,17513949726452201395,15235950970967905821,16102090443417399729,2157848690799016033,13654834886890709942,3148493034296907259,12625154613753656415,16092236431244882169,8205316323476974945,2157701072164974832,8139255629751639847,160824236834]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w4,w222,w2,w24,w46,w42,w172],[w223,w4,w2,w24,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w156],[w4,w2,w24,w46,w42,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 379 [14656716445233937355,17059212483643558779,12335612000430319046,13890010207145631219,3873310209349983536,8205425608796582748,17862257931046297145,1023845659473856029,13194977850261454428,3700892160127786956,13100252094191636021,12344619224485640124,15355880800746533093,3873307632715542993,18151509743618489180,13098416873471396715,6020456396660794828,4423061617505940789,12925246634084123484,17806656669967653713,14706537501986650972,5887150661529928159,8035414052622678723,13269889429766932729,2789462439059213455,5196581914899183544,16290222712585253131,2788409127736617201,2157823346671822515,9358233441655644760,15143778017365183223,2160233751173521196,2160744718879264696,2360491713025174488,13659376928304456204,2157904858365186598,16134415937457741593,17741476849106534001,7085618918306242348,10511230632987205461,17495900657083047733,5900370078486967122,6822897716626362847,12186174178119862261,5976894575746580429,10511222936415434021,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w401,w4,w2,w24,w46,w42,w172],[w215,w4,w2,w24,w46,w42],[w4,w2,w24,w42,w44,w172],[w4,w2,w226,w46,w42,w172],[w45,w4,w2,w24,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 423 [1217862751008536504,13991190029160805291,16360490575286116544,4058572512175076800,9404046083217123384,3931415335926454523,3633115301839757843,2284750950187315819,7718645185581837141,17429611303452484203,7719850506836929362,17886160417137519394,18123014948082638791,8205310174170125512,1216547983978378016,7712976827025826271,7998950071629903118,2281919816737423866,1953290840746081200,17302736497550502523,18037393373575951736,6349497855968484123,12691050342752096735,12745404244480359089,12330199487759952666,11503441510538015154,13596402234641271586,12818876995428203196,12745093164880802284,1289659068946952624,12299790036843035567,6629850331979886623,6633837073002262955,1007304512256433323,12892881854321246475,14916198638507127639,12736390988279694171,13892111515453665745,14564067384787061429,13452793831333949455,13452793823243661548,2259313793234748652,11592160023753874160,17502617796200214962,17389664215059527453,2157699346466843640,1006060844487519066,12890920749349166106,12754751316356439994,12655641735310521807,415632018367488223]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w45,w4,w2,w46,w42,w172],[w4,w2,w24,w46,w42,w172,w206],[w4,w2,w46,w42,w172,w206],[w207,w4,w2,w46,w42,w172],[w4,w2,w24,w42,w172,w242],[w159,w4,w2,w24,w46,w42,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 451 [4562163031667449547,18118226608423308790,3106920474032954467,13813861528403947999,16096975492051486700,14285197144791036576,18111667766816649701,2016307199461408927,16555710109203034815,15704485909226278785,2171204743543142641,13288752969728112680,3958974895344847639,2626125378240621297,7712447346142507487,11020555844496924146,12890053242291687729,7776060627981676826,7956455308453964715,2625337039685858018,12816978623879758348,13096812900164441782,13267089241557401834,1754706668860165263,9358475609226736098,2159671593040750257,12889982791930261915,2161651619275911718,18063972336619610043,142619987732864769,12838267335679680427,14636118382843986426,2173109472652820978,17429611303450480568,2788433918301030173,12835794066959139295,8035977885744506550,13526591725547062523,16074045408063959590,12837146915893238865,1993438706584722982,2788333668462632433,12816978623858886386,16196828645553940157,18104391006156209328,18068355117369909006,12775337700150409985,2119905822455677482,14636237455176264477,16558809795913609022,6724401007389619889,8205378361986326049,7719330148925957581,5328855400699261154,2787977119034141532,15789040723885321052,815591569124130]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w3,w4,w2,w17,w24,w29,w46,w172],[w3,w4,w17,w24,w46,w117,w172],[w118,w3,w4,w17,w24,w46,w172],[w3,w4,w2,w17,w24,w46,w172,w156],[w3,w4,w2,w17,w24,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 474 [14683049443235480748,16810044516890097595,4259344340134196208,15343082855548042527,12746588951427368046,14461560540544235704,12948346029210727345,6453743061733583032,17825092660126247413,12416952740375213899,12417362275307567813,806344573450074821,12912313471799669534,3522009250287805920,3585059580876538636,13740679416897473292,2158842269729491760,12942039237975400268,5280843654203749184,6704483306408975513,4941655003854620939,14684773568553954827,11154231878612618042,12906765885898623758,878396200570275296,11182632158158172683,17992126235516781023,795798687809506333,8685058319585085560,4438176382534273915,4259344340939368279,8752541657606863677,6582980921551736878,12809844513904402292,12948349327737336261,16102144902072071605,6299408704788593345,9545569108571149171,5096012398109231300,12430894181802093700,5129203542033660616,5135356225305986877,10685347696988972861,1027898253857999203,2446680837471945264,17852098444189348071,5726227521380]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w215,w3,w4,w2,w17,w24,w46],[w23,w3,w4,w2,w24,w46,w172],[w357,w3,w4,w2,w24,w46,w172],[w465,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 321 [10225241596630617063,6811325998723662055,12967967206526094982,4151273515416769255,2522267252871672982,6647827850468738132,16407107966036952516,13309293867582570947,13885077155303436515,13092215819532000064,12818945615185461987,16407878135421462720,12990141316568333123,16113014200037228096,6968770242138791873,2097371324050251035,13956869771023293499,800386307073360305,1971199009847184923,12905959989625887499,9651462160875467185,4271070179061078811,4831011217202168718,16112525837738394676,2161640818473824465,15572052444626262829,4259344345570237569,6589266654867692590,831774240626657460,6790034105032619020,4283963276498730631,12818456456640837470,13141698220049609792,32368]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w3,w4,w2,w17,w24,w46,w44,w172],[w3,w4,w2,w17,w24,w46,w172,w206],[w3,w4,w2,w17,w46,w172,w206],[w207,w3,w4,w2,w17,w46,w172],[w3,w4,w2,w17,w24,w46,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 435 [6848664255126484235,3511883830605689017,2021565793450386187,13102011201091210043,6438189288118750800,14463504499266521870,12804783364867469744,6967134197789077683,17578906001480167600,8680074613994771723,8901240758766844011,8618897656309840843,14101271381613612956,13807151805819745201,5316914708671634933,11271537397031802719,10046682074431735311,13219668050623185547,4272161481840853061,8618654166932894640,3834687474529204205,9706075295785151861,2193508547372280590,8602147374711599592,13024937731635967503,17999130586253106685,17780945375760973085,8482294266882624864,16112860179734485806,11172999252333218001,16786032338587537887,17146328379527788401,15615896629264772461,4573896762625618942,1046720673155124863,4575218416745572459,11204520738877077364,11208366518603734893,17780944765303512951,6589499822875348803,9707627160448381671,14662536743265562808,13972148974857433319,815345834520593329,13884703961712784875,13092177085683839168,4260980684450368368,6030947838606392091,13067677518196686603,837236601]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w275,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w358,w46,w172],[w3,w4,w2,w24,w46,w209,w172],[w3,w4,w2,w24,w46,w172,w211],[w3,w4,w2,w24,w46,w211]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 392 [12890930095226379899,13179700415495911351,13897999400301553587,17086091639153464208,16105854669302128521,11236693134804906209,11226287627835768200,2142777449340779708,5716014246366305452,13460074887841446849,16410869988034998755,4259545368227983808,17120981512653578110,11006465202906591689,16275889542059895795,4286896853966790133,10240615794410935054,1968553576250855405,17122155791910883523,16408079322260890079,9165303743497450385,3590314713920908857,4265440675232072477,12808487692910442030,4148828152790737891,10608523805213864393,10029995255219204579,16126860283323849523,16361080036916065984,4277027877743702450,1040586949015365662,14419828676445567096,1025444943523865525,11081650170624686876,2021686813790204819,1041269628046439863,8610725196694807007,2159978183656600031,1041160405777095838,13045856874249286517,12432970279633085361,10000302624832462680,16111315071134481324,12835139725140399089,17428780969937450869,1465880691046388]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w16,w3,w4,w2,w24,w29,w46,w172],[w16,w3,w4,w24,w46,w117,w172],[w118,w16,w3,w4,w24,w46,w172],[w16,w3,w4,w2,w24,w46,w172,w156],[w16,w3,w4,w2,w24,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 406 [12370149907753585067,1006989507239319881,2159769125382053639,1061881982963802094,2275612159465212795,2036123723588377677,10659350513160363835,3683548610327158265,17428774303204700639,801140677469478393,880788842839981881,2164861650789896419,13095442721967687100,3585764441419637216,17993256357691006475,16076740149846720285,13891799328036077041,16797351909569368513,16111922055036703170,10561155432370312417,13971044262340141614,16190971772863033835,16136148948160285505,4156825613603045361,9862071712528524115,675009911024348011,8728529775191599410,9833671912651971449,8347274010920007607,4268633015216192798,8735135126695036700,17853666471665985431,16135727991116734509,10860596657434882818,2264071024559389641,10872216787448449427,9812906045017853966,4088296255431362951,8618051013632865155,4415558670171231353,16803749891845755975,17582861932172611184,129738399684]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w215,w16,w3,w4,w2,w24,w46],[w16,w3,w4,w2,w24,w46,w172,w206],[w16,w3,w4,w2,w46,w172,w206],[w207,w16,w3,w4,w2,w46,w172],[w184,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 389 [7748979290651359607,8554220156473964696,65722336770858617,9484160694978427177,10729742493081986830,14317474342132882478,8774901827530514313,16275899774510263310,17477216282699482824,16275861468352396829,11284959653403146111,9226120514265276895,14662536743250198302,2035193891033872839,17997424004632910907,2160586388965920541,17428818173410598895,8618654783211740313,6004280995679631341,2170163690830794455,11177501133968421352,3005606761305338066,2193518960590157239,7809292304558873435,10042814421707376143,16672590695965517582,14924363714154422524,11284928274543796187,9063346682753123039,13965512484012727054,4570181572384184502,14982647427775274628,17842115693117890257,16761263409003726620,17481599863198496433,8258269069009084352,12819249077896345435,8135901108974286261,17428769598361321294,207015615488980701,6633374938302205554,14412327345316592414,12948666637711029477,12747354851268342503,9042396458791996922,10000809081749501963,1923242339698672351,34552514731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w79,w3,w4,w2,w112,w46,w172],[w3,w4,w196,w2,w24,w46,w172],[w213,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w112,w46,w117,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 422 [2025569230354938795,14043380603155497956,206958878504796609,14171608944972148220,12370062967252368056,7688410694697929396,16768559522154703542,4912090213331111488,1028585138922251264,306265527677744192,4835587222675044,2131831127468650598,16988671940516287945,14103219838980834225,4891957228473105297,10505081064525164091,10430593168223811868,16803262202418010459,4244931880376710577,4341802026470947870,12815205921759195359,12809277309760816578,1005350223871521715,3110733057682513076,12736382830540758044,13093020475543826866,12877500934511472114,5244657974960645045,4326618441365359756,4362874938252116559,17862326434379021452,16409780994552083469,13818156690027312194,17803537745946129355,17345916190693032237,4326767318854197187,8213509350320110655,12733490275198099211,1948680998294907744,8920358774305000317,6969916407528077003,4259386867982212774,7183438981770263307,16193086365070571019,1036085518034733968,12735811091394912155,16612630634475598014,13957131063707905520,12803931316419768496,12894137719944065969,7254080]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w118,w3,w4,w2,w24,w112,w46,w172],[w3,w4,w2,w24,w112,w46,w172,w156],[w3,w4,w2,w24,w112,w46,w156],[w401,w3,w4,w2,w24,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 480 [12732170671187807099,12257703362898736051,835612226340042932,17344553191977758905,16073960546045788717,13741620505960792610,15039720037452657086,16191578705262329527,801258381625920320,1029089285427120651,5335439861137596601,17357072882313698062,12803945674568581677,2675946367498695088,9707627196319206379,9262056773701064811,4428120127590595336,16203234401839417088,8196797758186967152,15254192336947460892,10653810473616540595,2512854524080100063,626153217649819142,12692641843884008159,10533339249296717237,2512905435343074736,16123500140923442107,7864093106337199634,9448412878709910432,612912073382436721,7749220183422662328,17518872820434447533,8295493210058389548,505480825542623775,7070496246962724727,3108037359709583165,18229516023149754173,4407779388349742148,1010572441759460244,503292801308164327,3109438872124194044,15181690278250960053,3311901831192245203,8920447216937465379,8337205501683155399,12971502416068353052,12987039456014144664,8223296548805750258,3136396962471348104,1010784339145229996,4632314232092780391,25655257233518816,91]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w215,w3,w4,w2,w24,w112,w46],[w3,w4,w2,w112,w46,w44,w172],[w3,w4,w2,w112,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 330 [6561187981537967584,16149494265277216224,9829966583448699009,1048353038318566207,8205756368329896167,15928804442811588720,3140332712703836640,3311501621359874783,1010269624780981810,840953936553012262,12388184226014145291,13452446402830449334,12734503728211607216,12730287084271482810,16767095745758150320,16193286259335019168,12745380505169342912,12734668115063910414,16071736196598571198,11903821985751103010,872749217482476555,1011903409328687900,12587754535009006303,8102870710292774923,12360895173858392078,6987482958383200363,554752581723355307,6985337425596188592,995549921193430667,1080894704442154094,6986989641454923254,18307941294999991823,7793954444308857389,12682870488342517263,6559830265702583813,6557271903936295360,12745445528430632704,232]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w230,w3,w4,w2,w24,w46,w172],[w162,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w112,w46,w172,w242],[w184,w2,w24,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 388 [1953256134917561115,4268036112080657500,10498394563465153419,2025226377658829595,13092440083712842779,16263311573884448945,12956590164949015458,16408054056919736753,4317683462379388594,11810022489042101594,3312345709847159226,11651017412988238467,2127326698643397403,10032766025008356411,14642010995963314235,411428495493770739,13168737197007597596,16750544737361048513,16144998530002984449,13199552912209703857,1237911418015777715,50985316003999920,16168817608363224560,13260717667676007924,17345751453275810694,8122184185541265590,16072070597332893707,16144005012390376656,14347407432317956545,3311002477665498033,5671172274203069377,3665681670145601691,626154192239112202,6560631998792796940,12835458729952456715,4261445049154515379,14682629773635488256,4674688094740230879,3665898408355555261,12700959962298907839,1454083137169500956,3310341726399249323,17672933150591999796,13277419942440821805,13349478038102520039,11830377513107590650,4286615659493777323,13565650303432449838,16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w79,w3,w2,w112,w46,w172],[w3,w196,w2,w24,w112,w46,w172],[w213,w3,w2,w24,w112,w46,w172],[w3,w2,w24,w112,w46,w117,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 432 [4677190225545165739,15289147072292596508,3314441376428731892,3311312505276653317,12361443829313564725,12514144187936584875,16116982231816291039,13065750937796111712,8443675658288048962,3312770118748286452,3311488427304869797,12710480546945167573,14390133495419973106,5244658143433641144,4484244428323327116,805878220571229195,10035161517269990540,10032924977601985675,3312011269596438331,3310227137862956054,7124507890897051446,604290843156864838,17600191446962271296,17574087831010084621,10821573808898115117,4302677024814293727,13885375842395141044,1005371866854395379,4311684227364364039,14639930512065113099,10032909718506949436,3110611012124683051,11579793005598182283,861926907877449515,3311201750650389450,15258963906151852823,1005397503175279562,18010951206643383204,14615248213574213549,17488247285089481395,445279891631562691,16080959175027011131,3312150321424102002,14118982448635132743,4556529859228431071,4283482069132586492,3310342417222393630,18042563510874868615,16087133025846946624,13417399761752864736,13742653612829139710,4683378642441977532,17374718114664508139,7132095552307229997,3314040396714270570,15885004977772617639,16938595242491719165,7546452955448111839,17731224287498464139,2278965306040448813,12791031538230472145,15941348457969529776,3311886668335865611,9430514559693535895,63158017891]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w118,w3,w2,w24,w112,w46,w172],[w3,w2,w24,w112,w46,w172,w156],[w3,w2,w24,w112,w46,w156],[w401,w3,w2,w24,w112,w46,w172],[w215,w3,w2,w24,w112,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 450 [16896357685409003444,1100146011886291777,12854081789934972408,17750988451700847536,16098167378028762925,16089535040331839362,18353295172486810242,11821739009557636160,16135002233586447375,9179169955188024386,18353311299223617213,1100146011882056512,12261927444290022904,16103828156541513206,16730300615563803778,13469046089021841276,17874681998732229294,11642613225234823808,16135166778813647740,2162151746056463250,10311083903166781448,1709116127589699968,10749514932897167563,4412848333949054448,9430439960710902495,17295913894964760028,12721277033395542317,3311996062462053896,1012703616550428025,18055739049744658493,3313684913307105581,17354953151626296599,9430512528428695682,2865325471149523,1377829352963513535,9795760165860946417,9795863519954354911,2232668857233774719,3310362527472964319,16105702892127468966,2237735066433092466,18229447190743089378,9435783252184911808,15322054635794128701,7651044223748812275,12811359646076762159,292180615193721740,3131741119210279647,17772481959460844603,14695428825365649965,9302193955301068736,16145828590690512369,4806514259765620806,13837079012398990918,1138813003894255106,1261150695140622590,79083411200991000,12969068262101016350,18190847986377816895,15994584647746967341,18289365108271351552,59519459251]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w3,w2,w112,w46,w44,w172],[w3,w2,w112,w46,w172,w206],[w230,w3,w2,w24,w112,w46,w172],[w162,w3,w2,w24,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 358 [13150756841408162731,16135178742900112048,18042258702016378496,12757144872800725858,16980104272358878218,11736281877676192479,10583189624484445884,18062299765078109685,12811243005047147362,12748052207004405424,445768002209251560,12689786926999142064,4818599474269104922,8876033129787103930,6986789215760579328,10583186642969195231,1143073534891658704,4264330370275290614,5417250772129684480,12747633221578912480,12731883613758927024,12854081526870788348,12734503042346250464,11655809175740528824,1011903305304652683,4683378639041311455,13420995238772669163,809534848459330531,18353310924056606159,5425567674991831872,17357077984920658874,11736249984423172397,4317610338586318003,13464124547876839338,11723678508197219232,16099871292346847455,1004507273506305714,4358231759655516351,16085867406404575967,10055131190806364530,12698896413963518400,3311211921137246387,2162151686690966363,1780098277392136968,12751148454018908591,9430268369217924595,689858884221349362,1054650455792040718,16077352719856361294,135158819821172402]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w3,w2,w24,w112,w46,w172,w242],[w52,w3,w2,w24,w46,w117,w172],[w118,w52,w3,w2,w24,w46,w172],[w52,w3,w2,w24,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 401 [16075618113531418648,1015707908858547266,914648043536220640,9740706210776099870,46041911637271290,16135233748010373855,62377116481532802,16095319310484573703,12889279046125225138,15050761261663947520,11172868481570807988,12733280196253912029,15446614285237231107,15409737861796582981,6730097880622456229,7687291321222194646,7473384277974693563,4692586554653907915,7209810204954348198,12009670474585733558,16073903863399102091,7667957025218735026,2180241192010036742,8884674950069492829,4939222045742903786,5598783350517284934,6720599098440613918,15302569446785348068,13541034003376254533,11235332748148957535,5353165936759672650,17874556773916973902,8532891287114807961,31649305277263966,2162264894384009671,36170496823418760,4891132979105728440,54852290126677574,16180041516748700686,14042124683707166194,288489019853663922]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w52,w3,w2,w24,w46,w156],[w401,w52,w3,w2,w24,w46,w172],[w52,w215,w3,w2,w24,w46],[w52,w3,w2,w46,w172,w206],[w52,w3,w2,w24,w46,w172,w242],[w3,w4,w2,w24,w29,w46,w102,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 343 [18168068587943069575,9856165129810831207,3600864241776623876,14194497215908749190,18160219872785884175,8485590271778582464,14667300927036385052,5352724834606254008,8097034657596051014,7530546473572769392,18303770186831757544,2260246154753599237,9461931004591119874,3311459839917547534,12889425321368880875,3889046890526477827,11509843823196932267,3312080918892513721,8102079568673038444,2021678382483701822,16644091358860142711,9779790374605029864,17296896144800080075,13001533358635752493,10028960854243674553,4492989384152887520,6536318819172600699,14104463946734706446,7863019574704938081,3311651341214852003,6392106734709825404,12740666714043053707,6031363738582434225,18069250352155605819,111077858196525]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w3,w4,w142,w2,w24,w46,w172],[w104,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w102,w172,w156],[w3,w4,w2,w24,w46,w102,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 396 [6670351514719559227,1963067861451780585,4254840740401453949,10584497903921543948,2178437572787519035,14522717489833416889,13372798132183178384,4509710377618779641,16365692655723298451,15119059914459441585,12809277279427745221,15052069833644683459,12737177064945604789,6727072775363736001,9022349303954335189,6709017443770151707,16408814354775104795,3581264631360107991,16519136223857816347,12905966235985582896,13224952708990117761,8223137338435812535,4412151555071741554,10771534933446302779,209196903569119669,9147056518856668677,3313149789359690463,873917573561902893,13094048058341809010,6730017993513592277,9621228500236350779,6155156631629170051,8311204501063554744,7434923407418225622,2689647531485718333,6428148234205082163,370792766554431246,4408459920759128293,2675392497328255199,22918616661]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w215,w3,w4,w2,w24,w46,w102],[w90,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w102,w172,w206],[w3,w4,w2,w46,w102,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 343 [16670934344451709927,16747624647578675073,16695955319011444400,6166340644327552806,8525329832746309011,1971553388161997582,4254840739879271197,6730024212103892027,1953466079424788750,16562469034114730524,15111777653522412976,6709143103300508583,16408814354775563547,4296684414611731921,11651298930598829406,13448234590290728549,6749120931624102329,8677177206690576411,11245059239753594808,14101271202631677455,14042113940858717113,3312883277231672761,12817979265641297677,11208158723321674168,9219114154303855499,873917636572836398,13385736056582141362,8621924898745988563,1046726540406558328,8507149194038315115,2370970338095231598,11196223233975032606,11302747734047582107,2171271020197389031,6987810478138226103,280435450973851]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w207,w3,w4,w2,w46,w102,w172],[w3,w4,w2,w24,w102,w172,w242],[w466,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w243],[w79,w3,w4,w2,w24,w46,w172,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 379 [17356768404047360488,11835349369771683247,9288673191928765323,12747556959450726631,2842455760380524678,17993075743216509927,12570059892193991491,2196604460794570587,868760218576515554,16512197407140931342,1954036564851642801,15194993216324082478,8194147477774016119,6589267021281740635,2127326698643394060,2034233104435715131,15615625938696788317,8482401316990954997,6811516570451429148,6405164710397637602,8206137372989859414,13598532221497406046,17433903763657522359,2034251482156502303,4615943129675931451,15195036488411661024,17942566512640208378,1012697347522755025,25665619446247563,2250458211787288411,1068161764152292285,14158133928375900762,288261416874652097,12686590530618598498,4268167471899841973,16436645138410641268,296679024673958656,5280752098968880224,6956663612998978304,67478944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w3,w4,w2,w24,w46,w117,w172,w243],[w118,w3,w4,w2,w24,w46,w172,w243],[w3,w4,w2,w24,w46,w243,w156],[w3,w4,w2,w24,w46,w44,w172,w243],[w3,w4,w2,w24,w46,w243,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 499 [2002830573170756875,2027291499543993099,12836297648764072390,2171898758204165664,11172138797405638182,11214167728970203883,12732252431363875394,8589971641171338673,2842250424235014939,12808734851197532939,16347787516418699443,2462956564792885313,4292972441388014427,2469647062899586107,16303840666832276251,16303675870580449457,12732961170920628800,13992316984571437609,8605120406839495712,5730461551639836779,8554227362247640761,4427105703503300279,14343501980852777079,18145811056215985777,8234304213966179629,17297863405221322542,535932577612054061,8434808769376215775,16347836535403390834,2049735353939295927,14662350579679762807,795900298113305467,14100968009344483504,16072784876108106161,10245114018614939090,2369064037460992735,10018451644008300576,12829665447723933920,13419384503838027781,7748279379027932083,2787846369102556023,7721060283354064562,2841902255878909554,8196805431153504487,8280745464497889026,12826501238267736247,8215136848086835726,2049390406487041804,855176059916]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w3,w4,w2,w24,w29,w37,w46,w172],[w106,w3,w4,w2,w24,w29,w46,w172],[w79,w3,w4,w2,w29,w46,w172],[w3,w4,w2,w24,w29,w46,w117,w172],[w3,w4,w24,w29,w46,w117,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 449 [1048269933113376543,14609430537978825007,2160006947229321914,2302462148162297652,4310494276849966927,5680431099483914015,3313593596950548205,16348011869272989614,1093811634405518845,3399653940305720292,16086626905788534591,17500811328003028210,17713208408730105542,12722438037515697965,10060795079284148938,11656521699007445387,3742722161796647509,17955724802084356927,2292894197440520044,17437690657998060367,16073045042967739679,3313790468636932850,279222274936201183,278973523397905984,4629123189959236850,7809309876401695755,16767439811204721579,279109931112174035,5383116092153544183,12374954557153323947,10424443576580811708,1047936011724907550,16109444009177289625,12699570536851282435,3462709423300804287,1980769908538299139,2249094167725290365,12192461399469546849,17311260387863835539,3536415328843280618,12913286438358743507,17515588627947948856,10019413186257666833,912184031162207244,11035248311534481932,6173408885521843024,3671897101903965274,12305431032216529722,16347901797753549087,4203442552019312826,11593282943616770901,11761355294866299482,18058609847896502559,12901870736302738482,17482143247342026952,9291816468513521981,11618712224447529951,95501811]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w118,w3,w4,w2,w24,w29,w46,w172],[w118,w3,w4,w24,w29,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w156],[w3,w4,w2,w24,w29,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 422 [10020109586917866667,259706343237619595,10378999524935941625,15111777679173074108,9293534705073732551,11140285419500910036,16111965193885703993,2584921711753166355,3515076080185850256,5922864570138828995,10706352345500658579,17514121520283187385,4464232573785075773,4465726115962675026,11870552147976223874,14684773606605237436,13571864861764089258,12307153383221863215,16347867090096551951,5351860461293748411,6510693135990575839,1117168282319196074,2584828420115729576,15149534799770828283,1635205856680555258,1088377607978752591,15492504892694543354,15128722258810387827,1011343847785026036,16212417557099838991,401912054072512736,16071289381464374334,13092005150937972515,3737707538053599173,12745287394196675330,11934597311171169032,10439269243570362629,13551819507300798746,1930573856690170640,13955550962118645237,11101179231865540506,8363119623889482207,4453829096511431391,4845297275040445523,10583635312465514640,4545222263143611919,238784242649009679,16511132184619318524,6561199092175716913,21331]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w3,w4,w24,w29,w46,w172,w156],[w3,w4,w24,w29,w46,w156],[w401,w3,w4,w2,w24,w29,w46,w172],[w401,w3,w4,w24,w29,w46,w172],[w215,w3,w4,w2,w24,w29,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 378 [16282469650516541921,12326821740314430976,18018864923182841345,18018757171043360557,45300760303427808,8304068231937522191,16177842387597647616,1122308835479783609,63326594997108222,13091977533691248731,409980399739702021,16208470516715216654,4467025065602331615,17429561608883134451,1198222619558605216,10439091670788772063,16077304938517056250,17302543940714437264,18370991712561717152,11600726874195681184,14970602739089884127,13849762922728799743,4917367572501630927,16210218535236795919,4467024763931089916,12326822239553851252,13333197761141557577,135666582221819400,8073059197428373169,257708897862681716,2368956205245914889,12745656530071040563,1011252594796172442,17309624611054542649,1157952999197303357,16347864200012795710,665973390857920335,12745287015331061840,411200843161861637,1157953411348454158,1016493131550482795,4543901089059083337,235659697279858507,16109960666515638558,5922480144345215011,8990]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w3,w4,w2,w29,w46,w44,w172],[w3,w4,w2,w29,w46,w172,w206],[w3,w4,w2,w24,w29,w46,w107,w172],[w3,w4,w2,w24,w46,w107,w172],[w96,w3,w4,w2,w24,w29,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 454 [4231894548786886059,12355890446903981483,12757197646930294181,17729298640338768650,17340365606486741053,6004769512304860461,4464563299154565722,14064641603054854019,5818865327891156560,12987812069817502355,65496620216370143,16446576657209424469,12370010190650219184,1923343506954697393,12889490278890255215,17699392181751570186,17506300397845712669,6985650230291128160,16185191651910803357,1431917348781090997,7929108466563694070,377738610740940809,12682872283907314655,311838004603719173,6557400350731206747,10019951916161949440,13067143431266100494,17500813463058230106,4196544810116702051,16114792014383763690,4890643342539707715,1953246327461581311,6043660541813113066,16262644755585128919,1993435590579395377,12813222258362399262,2300111621007193537,12808723440809470817,13180738349272511409,6004760560127325614,377723061914508965,1991077080030056954,12806359232884202267,17966087202466519733,17922274384659778432,16070339676685833088,9014936634538351187,16098133914582290261,4194314651583866098,4463319505257713898,1089399648415899571,17415900967430602232,4466255674794506802,854949061]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w96,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w29,w46,w172,w239],[w3,w4,w2,w24,w46,w172,w239],[w245,w3,w4,w2,w24,w29,w46,w172],[w245,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 417 [2097371324050251035,2025277445574958107,909949825908322499,6565715047945342747,16264100112908934939,1993435590579395377,5993758535361593102,13743489311745948213,4225320842624934113,11653808763105026843,1126555076202758394,1275415490994012408,1923320187108647169,3744165705691431339,17297516159897502687,2584926814168199229,13812608174806273995,6043566554621427198,4464848300461473278,4463336877107223989,11934563467902640134,1157953274068066053,1283808597152733425,4572828450117767516,14041999285703089651,16076781883754361850,12926420667707142755,17587646835462184451,4464721978554393149,316341650333360308,4463289129678290416,123677324416457574,15128905140616445424,39277891206270239,39283928001973131,1157723432119786075,3313135298674810670,278942115276955503,16123517755929333261,278957147492909363,16072797605790236157,6043678133999108947,28111279618984412,11465344146572693774,13430823960765657546,626153204750264819,13131916934878265435,17418907268402731776,449779474773038653,16247563657014173200,2160214119953669632,15753516927216246959,1432035890047180297,158715605618408949,311838325541691182,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w3,w4,w2,w24,w29,w46,w172,w242],[w3,w4,w2,w24,w46,w144,w172],[w363,w3,w4,w2,w24,w46,w172],[w79,w3,w4,w2,w24,w46,w172,w352]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 389 [5899523194786353169,13189759086152560924,11332535424770060112,419465824438190848,11102463064980403167,17429024029389503989,10018456728619734333,13957135847968748272,24274949371721136,1968549903665552219,16265346032502742299,11665354493224629137,2169429014578213331,5567257357624972089,2032164790691145382,4148845720767972275,10433304940629432985,3515686925411498291,16590681720486939163,12914698715895108090,10793190510725110581,14500345848506997084,17984484343989350033,6582888886100293181,12946189884324388379,2202789854414679857,11863693367525307466,1093987749693639219,12945614175502548472,17334360001898165153,16181592753849331773,12329360516961080754,16430328675467915329,651328736870795521,4463595593451757707,17542610201960251431,4195669507688139755,144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w79,w3,w4,w2,w24,w46,w352],[w3,w4,w2,w24,w46,w172,w352],[w3,w4,w2,w24,w46,w352],[w402,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 344 [1050480629446854929,1051594773541490180,1243346831463878291,13921491974324523289,5971768999936637979,689052822258582592,3666208256991402249,4598105156783947824,1016915288303984926,15085952441131208928,865499271989386257,17356930495476224735,6286446478999223597,16068908785064854587,1135153642472343299,409980422643715593,12745464082643279726,16166521543117893637,5819525177175715922,656330658516893723,1417523315160190993,207161224618230188,6051729334390882253,13882132497111577652,14499684229949963775,16139778484694156735,1283898988969069427,13347422213605015900,16805477299571924115,1233429816100323520,16069969501661171219,1011407769147671378,63897076201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w79,w3,w4,w2,w24,w447,w46],[w79,w3,w4,w24,w46,w117,w172],[w118,w79,w3,w4,w24,w46,w172],[w79,w3,w4,w2,w24,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 341 [8136114987659564721,16805509646969246176,16793381026360975648,2177455532585009153,11033273456876622048,10426839824511012499,16865040731594748387,11870455223712690832,12336392070401534917,3310461726821735363,5062577746340373621,17374785707558252198,4183454960156591933,903830001725804090,16837567689547094201,16072946407806245042,3355383937625881971,3355903839152412687,4306473396291626018,1100182242956884399,16475075952502975992,9294012626559250081,8552642126386800655,6582858111261869972,1216072345941834761,5267718062178571038,4630841750051554452,10633245630340829214,37118816920604163,13744731242065760192,649542679717251848]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w79,w3,w4,w2,w24,w46,w156],[w79,w3,w4,w24,w46,w172,w156],[w79,w3,w4,w24,w46,w156],[w401,w79,w3,w4,w24,w46,w172],[w79,w215,w3,w4,w2,w24,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 401 [10707192328629294769,16805509649386047246,1278055909688467488,1999935867048759449,18429926602210077116,8516693592941869,16860361043587628185,18428782665972902192,10511716264676698173,16106784554943636,1010413459085443163,16144862051127132641,7513077591314448,5989237005006865119,17582123374898896948,4465002681466107965,4463220123234263128,6138409612888027240,14165106826140452179,1216034820604313087,16077515666576392620,3314579696183753664,4593949024656030721,613579472500638533,18229455853692125957,626101002289828691,10016543967134003547,648774779925487760,12690739748639203836,1233425415353010437,16200905744489385491,7719100011578924593,2163714177335997153,18202388750904404233,10439679364072085984,16365533845002649630,16145003999744560641,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w79,w3,w4,w2,w46,w172,w206],[w118,w3,w4,w2,w24,w117,w172],[w3,w4,w2,w24,w46,w117,w172,w156],[w3,w4,w2,w24,w46,w117,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 359 [15815998379359562667,12747640898125149711,1674773630612921133,4463110377703146203,16207311957751095415,1926047139099948466,79581204662299563,15784556715566881630,15850205573551480795,5622044703651520256,10441794613919223487,1052298459313212510,2169488236787600908,12830247034130903529,8277409469543555505,4465761326838517321,10524510049118775792,18195632256154353138,12908134834937780285,14205316377233728305,8277394551090256683,6704554881119115114,10656238969455632139,3423825483232596962,4701188603871438655,873911506567773690,3829004555160723650,1019420661505176114,13570632498242699788,2441836913888932756,6612898556891444915,7371111518906693177,7233963471878169394,5977000405649055545,239538719356871321,4465107001926958899,6006453017751120185,372962]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w215,w3,w4,w2,w24,w46,w117],[w215,w3,w4,w24,w46,w117],[w3,w4,w2,w24,w117,w44,w172],[w128,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w117,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 451 [2475587975382186978,6612292733641210964,3941770311233316284,14352398357643015059,4121764886224971364,10512036993127497203,3472524166911507954,12416652744681795637,3842448076131031749,12889140998706376182,5989263403265442298,1959595508370448949,12902279918839898907,13056528073184975777,8277354425949508446,1991465264058395502,890082537675368987,2545988070520035854,1012240691057888165,4188663920147239410,1953199645192326027,3590259623973174771,12914971070493475676,10061263721385368627,12901872910922816307,9014899195715510069,1953292421028871451,16392288442846929834,7667087192335804065,3720994616672428858,16073904125794467386,17021982483687647123,18116850363587751053,16094730173442801346,3310462253093469169,8151439656557189896,18280310795505616796,2295535353741652285,14428955005245930993,17531828228925026786,2243952931017146685,10077801552750567201,10082586520406901023,2245645268324036895,873911824156663329,13092571682289141170,3755775263936020533,10616859]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w4,w2,w46,w117,w172,w206],[w207,w3,w4,w2,w46,w117,w172],[w3,w4,w2,w24,w46,w172,w318],[w400,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 313 [10226704827969998235,15474033762475291618,11208875141890977720,14924363714219073499,15814871745711157730,17994576374724961807,18282612105690604097,2602871667656220481,6570230382390164978,10655476832037421275,8285090187653025484,2279137639709741562,2386663788080927217,7893579928341887502,15505767739475042591,13174122432136009432,16355821964356466902,16099695062861404593,11188057305199291889,16350386573440972503,16350386569142156789,12804611268387153330,13957167307900721969,16961494310978703797,3365282849470251743,1953466279043799822,12817901197379719995,4463878788385938977,13308385082251338377,15218263155917012465,4265404852320033841,2360099671899911091,4509193086548255244,12840425741345786638,1980769227712346065,7242596780451816061,2369932708558529038,2707753258949944094,206]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w118,w3,w4,w2,w24,w148,w46,w172],[w3,w4,w2,w24,w148,w46,w172],[w118,w3,w4,w2,w24,w46,w172,w188],[w118,w3,w4,w2,w24,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 370 [12224433264535507385,17959785331056130443,1952941522866447327,5192531843590517582,13900783531981605725,2202481273324703632,17526200657415769754,16078065283994958397,9014853721200129187,1980769824237523995,15119065293882767899,14930269084508202439,1980769316872843711,1101147155526338941,17421114586067748008,3311449410729900605,908207054090912798,4464079580496967695,4465499211180255656,13448005404721662362,18066820990774156193,13891949102103007104,4466906586987492791,16076625503710339050,10500454318781472947,2989439710127072404,2157817249894312222,10672997998443684470,6704554880583238367,2995705821333282571,4463597247417945102,16114489961743446555,2457573568165160099,2453371913292090403,16807690111764509161,1049518891594736192,10511882776573744399,9664147673537452830,4904020429609054771,10512566128084484831,2966062499651272185,12961167253767594473,3684422944678695156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w4,w2,w24,w46,w172,w188],[w3,w4,w2,w24,w46,w188],[w364,w3,w4,w2,w24,w46,w172],[w118,w3,w4,w2,w24,w46,w365],[w118,w3,w4,w2,w24,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 398 [15112140250788101403,2158008233198342583,2097307551498822294,10685173283342212221,12889100385483107828,4765972663469221836,12961109329749204764,17969993616036172727,16326202815191766845,2716246881298292930,4463719181672767326,4466079753190515355,14645138313246899418,1986617791354353378,13245571506795453309,12849598447323129809,2512807676049733585,2670594094477618674,12961163687535713051,4465726116079067038,5977736386984611815,5832754270752678491,1954777602182853599,10509533003839803826,13334632694862297372,2491206438580641688,2169361257414864681,4908525442714180386,4465765303649469151,13330934350374562178,1050631286553123734,65612523047030311,2202789861057438354,16336277624007564827,16480973363446630807,16289125281599946272,11508579686222652048,687429994707240811,2965993031447458345,1020785683635264347,17962556226217884860,13101171230711793709,5632083563334680048,2577148749967180767,5828304696844107258,2360462466175738658,146]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w118,w3,w4,w2,w24,w46,w156],[w118,w215,w3,w4,w2,w24,w46],[w118,w215,w3,w4,w24,w46],[w118,w3,w4,w2,w24,w46,w172,w206],[w118,w3,w4,w2,w46,w172,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 383 [10707192325676504761,16832834697058723598,13555432337375992064,13560958297422180894,5585271971288226078,17383324541713068558,17452361327502827753,2793321539439943459,13360936749310882387,16316797951742250655,2963384612146876560,14536509717013735886,8205325158885083547,16088152308774936096,2584800730859589250,13276033980647083664,10708374350749431266,13276033893408169876,14612989730556510178,9430311317687642827,18116677451092516687,10077686497643293691,13520896251232771979,10055272367554265341,16078329916578104287,11808157390987208883,35069790317836228,16077939590801690092,9014936637990118513,2512898568398225887,11493460785823187188,16130498984608104697,9294789869198962979,16341379359669449695,4465685790179737072,1092754200117889314,7771983843536162344,13230286995907804045,17429627330734285053,987892378539055165,14114241152583975903,10221919826375018441,13321305606970314220,17428890543795862969,2867027988230921775,16103987633826553614,580856770647145411]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w207,w118,w3,w4,w2,w46,w172],[w118,w3,w4,w2,w24,w172,w242],[w3,w4,w2,w24,w46,w172,w156,w249],[w250,w3,w4,w2,w24,w46,w172,w156],[w401,w3,w4,w2,w24,w46,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 419 [1111698236961257658,12110039736181755304,17787671481156112283,13319033963217609344,17786856139116230879,4463597718043848003,4463677725736641256,8284610889008669339,11204437827625250189,12937788920029037,4340893771739560162,1959542695694907106,16076497036709573611,16292657523832074419,6582870818221139376,16293490402121686555,16962022856387862963,16351201268760548063,2670112671017071924,14481184829781187422,15530303135246944376,8337240117709992915,8392238269402963773,16104243207185096558,4467253912766611139,15267046416602877965,15266933619469367138,7718174997301503268,4425749292245710909,276641381984459639,2447462261698536786,9358229849658587508,16662601541726275460,4268633404674110417,5148885269725704423,17837981832251831271,16135743521718508861,4463268908763151315,10860066008264018909,8618000139202304444,43344114049093211,7718341120968177954,12712272612725323448,8919022574121694006,8247058796312267129,11033988284039103604,64140019446638002,13474325471]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w3,w4,w2,w24,w46,w44,w172,w156],[w3,w4,w2,w24,w46,w156,w206],[w207,w3,w4,w2,w46,w156],[w3,w4,w2,w24,w46,w172,w156,w239],[w158,w3,w4,w2,w24,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 432 [102200370935226145,17321457632801370129,16347789395790682413,4463155972545040483,6774258648243044483,1134910283820433922,629171199049330827,866150190319526027,6176036118749518674,18040112808923694416,7943780312993652285,7743579379818254778,2157623372985407153,1636690589512723352,8773539221335970016,54851367411450591,17855714754338565623,16090806231612030269,17887719400486666371,1135434933337244639,16180059084020465161,16078103247677491376,16113384628672133347,10055163587058338531,13865177014614953920,14970243320906190799,18229462776644959247,17779262310392969323,12114116340569852429,13592109326807392107,3312305295665532406,17023033913895679776,14114009918870470135,4463839353940892451,16213257843839537358,17645911541237356209,16083479910998601730,1746816129776319187,6773664386489269744,4464159029631116255,16072753192146034654,11384605051197718243,64140032904066015,7749287735184192479,410074354170686225,168076699990252379,10389591034030742363,128385543322318256,10583185495697526801,15055763308791401990,4466396413704590303,2179163741562466546,17357150042934080992,17572797275227283005,17362770606565683443,2078210913247]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w158,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w156,w242],[w3,w4,w2,w24,w46,w172,w156,w318],[w157,w3,w4,w2,w24,w46,w172,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 358 [14776060881701442001,17561773412054941169,10017606851189808336,17572778499985784304,58281931489276344,6779520393935831131,2161976139469361632,3471709130450603777,2163859632586678016,16208733300530740495,10655500160723009011,17154140676591205873,7743579379246756831,2788333658448082613,13165471651857127090,3313843242045633062,16101057443637622745,2841978983043609299,2329437695337703285,16326201630516782366,4467258427350995457,2308925899145080918,13051643797217091589,13990754540006285541,13245570090341305888,14042198546937462710,7193338643566747426,6788014518434649055,10249614569540624978,4752069730104196594,361682010307027935,2532467428587008991,15522777597913866803,6769999866083616595,10535378740796138064,16346644226163193266,10583315206360474960,17737002918247935487,6860072867455192381,2245576437449035301,13903702199044923178,2679398034099355127,13390427406]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w157,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w156,w249],[w250,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w46,w44,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 416 [2097371324050251035,2025277445574958107,10023618751688810690,1957008521710264091,6565726191111789346,2458432346839522843,16961494311534916123,3365282849470063327,1955218854017717006,8854831398555636706,17890704010230903288,9552661690339948593,13166328452677657375,8368241903647034050,7434072955672032212,3132009412582045501,17524596057409792829,5761194055865472061,350999630803007046,351052407289208673,194730863291813364,5617964417703796541,12856093444527748736,15768993517521282642,3600817205724183235,3140172171279802219,351066377835362139,5959752308539773628,2271090506698188582,17895367524376321923,8346422588605433393,8264702848495206943,17591613696314406518,17907402019054764861,351105842896228429,1503922234932088318,1504029741859032561,1504027788037934580,16510214938876515607,1537611289904881136,18428788307162912107,13906097101583737389,17743433826015794479,18430225974394486861,10615605761877947453,207728682605056853,2369171563394424828,1033880538900001365,89789663]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w3,w4,w2,w24,w46,w156,w239],[w158,w3,w4,w2,w24,w46,w156],[w3,w4,w2,w24,w46,w156,w318],[w157,w3,w4,w2,w24,w46,w156],[w401,w3,w4,w2,w24,w433,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 468 [17382221040577479409,17365931913250880013,17555276652699662861,1004605773538474509,17776178569550410042,17307188164530289165,17364757560959189037,215080979748019970,211973605522867423,1504044148765838839,18429437619474269148,4463792769918343229,582336526840242012,1504197881723157756,5619401418868772813,17304201692565528545,2256906904202580557,16098979848619613996,17776179166551133264,15358646083438639056,6628450514898505971,14777682550740179712,8236509096093872383,15056044763017048309,76777857346768369,18181276979125620209,1004615325545776397,3313822338884898757,11736377271034822736,5561379359967662018,1103467657995287823,18181944289275235837,18379185749162738655,13970430986742085949,13838740182217587727,1122044985334558975,5989324768378244607,6247307566857184565,2534952874171263758,14001115934373618399,7495361353288656210,8135037293975311583,3829558816869266389,2656933504748085843,16306970290898947581,64463895598212319,3337771158214954485,4420096885640614114,369958336916058341,1018065307790691829,12614109896511926757,3665757839280121183,3035246026349489651,17771289861527921237,9529042003508027725,17461913867240285523,18023144359710744481,17448442676572561997,651102218339082578,1140500361362639630,321004623876527793,25620480117149840,410446732337942025,1456]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w3,w4,w2,w24,w433,w46,w172],[w3,w4,w2,w24,w46,w450,w172],[w215,w3,w4,w2,w24,w46,w44],[w3,w4,w366,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 348 [15085952441148900833,16144876425542982673,1391033685084030097,3770422335856821307,12707760327090017760,10583737566782264216,3581799112333198592,16263026411630342156,17445588304605557649,14059452723845300253,5306048934055583269,14067892575175565926,4149009273048939313,2716246881300192803,12902287038940766732,5632136314371644216,6606224017096630875,1306572061514510560,1635054514713267186,3310237182882698545,17685888027863408810,10605455000698421427,1009369420571972437,10793259763455079451,13564457151339026717,10939727081120603130,13338696489838557468,6822006616983477907,14486967954947609060,13369933408237042064,17524877899764648344,11100974739121324877,16884925137948678734,59986]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w454,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w46,w44,w172,w206],[w3,w4,w2,w24,w44,w172,w242],[w3,w4,w2,w24,w46,w172,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 332 [11658163183303827930,12158060561478957627,13442014304603785740,1971185366517550248,13252459519088073597,17761813566799853521,6139905607825002029,12329365848661554154,12838269584212171441,12330294026920072890,16347111502965748448,436751974667306913,16305632036014525246,17007067732274110368,4463074054884127711,16767148477438418990,16144294160631865344,6559269514839459249,6557254311816310976,2162819765131873931,16072977642316243234,66323510877622178,6489129611151073515,2428039296893718043,10019955785302150158,13308236997393580064,16216912893335045557,16149385373513031173,2185865524821433617,2171262833989315328,12808716390991245792,360321096740766641,3316087009704483598,44795321858]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w212,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w206,w242],[w3,w4,w2,w46,w172,w206,w442],[w3,w4,w2,w46,w172,w206,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 358 [11658162564677505489,9461493931987679803,13979384741959340266,6559686968407513856,3022498236626505888,13101498329447006690,122405361903665241,1012821592302019102,16151562265285362146,9705503641677549041,7710459436289406827,13164549624211598080,16202958323025931046,17325430427177135600,2483122625438575661,16072786810675137280,4463069300912817491,63764243884859478,39126008297554446,13898121652940606210,3391490875568128,11474750632484716683,9707627196543143557,16686766763555711758,8637919985525022962,13457845960775938784,14570516301889625609,3809870419715711222,15226092962372775947,13118823150272491744,3809870454703721769,1657486488483343887,1159078830266244990,16074488299111113067,1006276198878017489,16185114686047575828,17730394990885211637,18002593140341937165,16095312957757434173,16081794913725710916,16092573072913990724,8380625257268632467,6043694695229407456,609087492]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w402,w3,w4,w2,w46,w172,w206],[w3,w4,w2,w46,w206,w242],[w3,w4,w2,w46,w172,w206,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 834) (nx := stop_x_7) (decHints stop_P 175 [6988944349772781233,15793473946486443995,205929998039205087,4962693508630201567,6773661895904190722,2223386245808021211,9083130291413710048,7749968788911994987,7721052585051974434,8634208797918207858,3325669764131319842,2449991323771751920,16224411346401123072,1635054514780257829,135913499957000625,18358812890652532542,4468101211380751200,14647077410156332255,17643348381717315070,16104311851587781709,2200957746500]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))) ++ (((stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14)) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))) ++ ((stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20)) ++ (stop_d_8_21 ++ (stop_d_8_22 ++ stop_d_8_23))))) ++ ((((stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)) ++ (stop_d_8_27 ++ (stop_d_8_28 ++ stop_d_8_29))) ++ ((stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)) ++ (stop_d_8_33 ++ (stop_d_8_34 ++ stop_d_8_35)))) ++ (((stop_d_8_36 ++ (stop_d_8_37 ++ stop_d_8_38)) ++ (stop_d_8_39 ++ (stop_d_8_40 ++ stop_d_8_41))) ++ ((stop_d_8_42 ++ (stop_d_8_43 ++ stop_d_8_44)) ++ (stop_d_8_45 ++ (stop_d_8_46 ++ stop_d_8_47))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14)) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))) (LevelN_append (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append stop_l_8_21 (LevelN_append stop_l_8_22 stop_l_8_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)) (LevelN_append stop_l_8_27 (LevelN_append stop_l_8_28 stop_l_8_29))) (LevelN_append (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)) (LevelN_append stop_l_8_33 (LevelN_append stop_l_8_34 stop_l_8_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_36 (LevelN_append stop_l_8_37 stop_l_8_38)) (LevelN_append stop_l_8_39 (LevelN_append stop_l_8_40 stop_l_8_41))) (LevelN_append (LevelN_append stop_l_8_42 (LevelN_append stop_l_8_43 stop_l_8_44)) (LevelN_append stop_l_8_45 (LevelN_append stop_l_8_46 stop_l_8_47))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 215 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w4,w2,w24,w46,w42,w172],[w3,w4,w2,w17,w24,w46,w172],[w16,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w112,w46,w172],[w3,w2,w24,w112,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 399 [18397058886868164475,8871541518649752422,13208912345979190028,865246927639289639,6652131044521795358,2913747571412016988,2237740049007428175,17494218249965704944,1017008462854201254,6638552975140654092,12745687986709319327,17719326769711010535,2025559070358797189,2034270355473570875,429543956871050366,17820040012143252980,12952210752446086119,881307982786249656,13093017857166105403,2954184818427894000,8894806692819959615,15125257776277453597,13309176907018912209,4254841216383519475,12949453875305495663,14246488587753179379,2039703565284913633,4282391336178170638,8014468869885857308,17842539507563454352,2089229554717905716,2052249570554376815,8871681278997175419,2093746243323657099,17651779249821678459,4255369737877081723,1016840568733130268,2034235171100564539,17561990496397245198,7849971246005369642,634863466590548911,10040204416417647183,16406828607097237294,1025513649323330288,8863290014737610383,2201085999356657887,17848817834524380027,8058080990860399629,1710594763550226358,12929706277925859451,17775452600381535155,2157432006921482338,16769592516986936453,17561275536496729586,17310646325161769850,103798045]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w52,w3,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w102,w172],[w3,w4,w2,w24,w46,w172,w243],[w3,w4,w2,w24,w29,w46,w172],[w79,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 408 [10024585464709348892,16768282112607091486,9286366325131185649,13749210934469840649,6205379806849856488,1016822976538575071,1043460153825582715,3322595617011563293,2021021239575714875,1005988221221092124,16408691378745117951,6016692682641251826,4290588070248848887,7052492301284379406,16269175588296567037,4255351922618319040,14245925148934683483,8428459974535393729,1043460153293868667,2025559001642269469,2043347923473669179,248224813581097756,6582896451339623922,3331383552975991263,12948945906412150535,16094558245916566456,13899147229528438897,18068195049570333616,18066950289959398385,13308296186844363021,16077194657365094874,12776493400076960656,770400932012297722,4506842083397926687,14924713210357600031,2304997618916728305,10020261948789109503,16083184300684599070,2161290077385129073,1737809471817854967,2158492919566336479,13506822547898560600,13596136976605378744,2159900291283218664,14064680192400547752,18271062995605871360,3670875558342822173,2137904246555794096,2200883920096674249,2962791365307232735,17623112398825318649,5186434790624024861,12370450685347044848,2201022969705839284,1168579510842946987,10057937340091109547,8205280641817294255,1048132677517488195,18082011326062911289,11498217515977118175,17938937590369419455,55578251]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w4,w2,w24,w46,w117,w172],[w118,w3,w4,w2,w24,w46,w172],[w3,w4,w2,w24,w46,w172,w156],[w3,w4,w2,w24,w46,w156],[w401,w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 495 [1959549431847812379,13957168983648836477,7143192598104101301,7025453747655630943,12804229749409970351,2758206223000125875,10511187614600994291,2513220381709177338,17445240943759268850,10029763496650738758,11664103895902314267,17374810525340393257,2165116450489158173,12892149813787866546,10507379282070412693,10439556984802096156,1146440201382518667,2158827361170147512,12817028064331554587,13093572366718648212,9014959297922185169,17348799108471356699,5269695152075325725,5093354523594411359,6277439666497060047,9196194170582989092,2369105193364914421,11177356587836594674,13483199070292614642,877553075906982367,13216805625692143372,7712046086938682614,1034471458055126607,2119888496846290511,17824373152566070863,14950208418926163961,16072884345712277261,17421994130475955825,17310546079879265053,10511395974773934109,6854015900045799950,17358476072223827383,13024937183501048667,12743768308626163125,17358482382074420728,875305492381666333,12402333665835205087,3598973643716409023,17518972808345023263,3602812768672227300,17667591596057951823,9160882733142921009,12463658238663926269,2249532758090773023,2157821788667466482,10511340994897640668,6493615824194575869,17667355648594588127,18166957694261193757,17424953980593758204,10793934059790786386,8338761338752691036,16086046397980105500,16082568171671753937,13213379939409040849,7763198015324284149,16099109681586680073,10155783491428231425,2187385298676054991,53926105581100528,64659388557371698,132493829]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w215,w3,w4,w2,w24,w46],[w3,w4,w2,w24,w46,w44,w172],[w3,w4,w2,w24,w46,w172,w206],[w3,w4,w2,w46,w172,w206],[w207,w3,w4,w2,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 362 [7748084605329063515,675785597277566647,7720569855680382641,17308731843547848927,2159210830587092900,17438397214441351094,3076485877786242841,12357221508804807664,16072234495507278717,2137835488091884128,770403376896367643,10040204416502143221,1953614325069953423,13218591588409416507,13900562018308164366,9015636967306162368,2160295096191409947,10083663752450535565,11496435503688523276,17348086426104817847,9939925620337978653,13216805646362287610,10046276298519702294,2187378790264564619,6629809220052081579,13794260174727804407,10064129784518352376,13843602531237623691,12614172691860044545,12258220441935083708,16552346404562645471,16766906356437290496,13308670926767487472,1034663660144146613,6582855332016357568,13128238566431288203,15705794486638677494,7714699538517253995,12860749459108302704,11664077288971895269,15122808159792209403,2170160756154047999,10041719860916915803,8554705533114450430,7751554736954859371,2968117806114615519,13328164465816313435,12817185294484658983,352886890587446061]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w3,w4,w2,w24,w46,w172,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 103 [1188224063113705579,16072438933354496107,2438331848357626401,392815328442018652,13859297853548919631,6582870725153910976,8336757131432194527,16195033946977972764,13313167556946443249,13988953552279445733,6582870727938928832,2187375158044250591,2187380024558954672,206461708]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w24,w46,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 51 [10804633455315369501,17423652244742426396,17420136394669198196,2158369773230693527,6560803456318999377,916471195380415327,13582624434917259631,410053650406942456]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18442521128467690823
def wit : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130317__k13

theorem PEqualNP.Outside.V_meta_130317__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521128467690823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521128467690823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130317__k13.upper, PEqualNP.Outside.V_meta_130317__k13.lower⟩
