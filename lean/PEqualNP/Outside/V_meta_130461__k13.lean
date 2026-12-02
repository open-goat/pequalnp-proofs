import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130461__k13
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
def w7 : Nat := 11719107999768421026
def w8 : Nat := 17506321826814554866
def w9 : Nat := 17216961135462248174
def w10 : Nat := 16204198715729174752
def w11 : Nat := 15914838024376868060
def w12 : Nat := 5787213827046133840
def w13 : Nat := 14702225321705917448
def w14 : Nat := 14699973487531969536
def w15 : Nat := 16927600444109941482
def w16 : Nat := 17365019232399323388
def w17 : Nat := 3326522033464553002
def w18 : Nat := 3526372316402430192
def w19 : Nat := 886096747448503372
def w20 : Nat := 17197820544983690922
def w21 : Nat := 13889313184910721216
def w22 : Nat := 17940362863843014904
def w23 : Nat := 57421771435671756
def w24 : Nat := 868082074056920076
def w25 : Nat := 8102099357864587376
def w26 : Nat := 922126094231669964
def w27 : Nat := 18374966859414961920
def w28 : Nat := 16429382133123965952
def w29 : Nat := 16493559407081481444
def w30 : Nat := 64177273957515492
def w31 : Nat := 18377781652132396810
def w32 : Nat := 17364456273855836410
def w33 : Nat := 16207013508446609642
def w34 : Nat := 14703351238792891404
def w35 : Nat := 3398580727030886186
def w36 : Nat := 18422818335611355050
def w37 : Nat := 3527498233489404148
def w38 : Nat := 17595832235228984368
def w39 : Nat := 4919131752989213764
def w40 : Nat := 5497853135693827148
def w41 : Nat := 14916149568230969088
def w42 : Nat := 6510615555426900570
def w43 : Nat := 14468034567615334600
def w44 : Nat := 14738254668489084040
def w45 : Nat := 12442509728149187756
def w46 : Nat := 11595820078744772844
def w47 : Nat := 1148435428713435120
def w48 : Nat := 2497847057451721386
def w49 : Nat := 18028747355170470450
def w50 : Nat := 14918964360948403978
def w51 : Nat := 3472328296227680304
def w52 : Nat := 17667890928795317552
def w53 : Nat := 14846905667382070794
def w54 : Nat := 778571665642490574
def w55 : Nat := 10127624197330734220
def w56 : Nat := 18388477864458649392
def w57 : Nat := 17307597460963651632
def w58 : Nat := 15875430926332779600
def w59 : Nat := 10091594850547567628
def w60 : Nat := 1083695196212432650
def w61 : Nat := 13891565019084669128
def w62 : Nat := 9857404096456984780
def w63 : Nat := 17721934948970067440
def w64 : Nat := 7668058320836127338
def w65 : Nat := 18386788988828188458
def w66 : Nat := 15348501729628968192
def w67 : Nat := 3092331279373970154
def w68 : Nat := 16873556423935191594
def w69 : Nat := 4340410370284600380
def w70 : Nat := 2515861730843304682
def w71 : Nat := 3038287259199220266
def w72 : Nat := 17161791198200524330
def w73 : Nat := 4593741714853740480
def w74 : Nat := 2893606913523066920
def w75 : Nat := 1446803456761533460
def w76 : Nat := 16351130895579276010
def w77 : Nat := 11576679488266215592
def w78 : Nat := 18442521884633399280
def w79 : Nat := 18226345803934399728
def w80 : Nat := 15010726603536781392
def w81 : Nat := 1011636502646099466
def w82 : Nat := 16186184042337591456
def w83 : Nat := 12658122850304700330
def w84 : Nat := 724527645467740686
def w85 : Nat := 5788339744133107796
def w86 : Nat := 918748342970748096
def w87 : Nat := 14754017507706719424
def w88 : Nat := 13838646915996893196
def w89 : Nat := 13892690936171643084
def w90 : Nat := 17294086455919964160
def w91 : Nat := 1080880403494997760
def w92 : Nat := 15625477333024561368
def w93 : Nat := 12316969972951591662
def w94 : Nat := 17908837185407744136
def w95 : Nat := 8606510212828919664
def w96 : Nat := 9869789184413698296
def w97 : Nat := 10342674360942759816
def w98 : Nat := 47851476196393130
def w99 : Nat := 67555025218437360
def w100 : Nat := 16141147358858633216
def w101 : Nat := 18438018216285503456
def w102 : Nat := 63051356870541536
def w103 : Nat := 2233819500556328704
def w104 : Nat := 1012762419733073422
def w105 : Nat := 18378907569219370766
def w106 : Nat := 17366145149486297344
def w107 : Nat := 1075813776603614958
def w108 : Nat := 17213020425657839328
def w109 : Nat := 17153909778591706638
def w110 : Nat := 16208139425533583598
def w111 : Nat := 15046755950319947984
def w112 : Nat := 18085043209519168250
def w113 : Nat := 17447774138291909154
def w114 : Nat := 15983518966682279376
def w115 : Nat := 2518113565017252594
def w116 : Nat := 3396328892856938274
def w117 : Nat := 17651002172490708212
def w118 : Nat := 12731870419501494448
def w119 : Nat := 14719114078010526788
def w120 : Nat := 4957412933946328268
def w121 : Nat := 12259548201515919906
def w122 : Nat := 17601461820663854148
def w123 : Nat := 13524516048731159472
def w124 : Nat := 4968672104816067828
def w125 : Nat := 5711777382218878788
def w126 : Nat := 3674993371882992384
def w127 : Nat := 6655295901103053916
def w128 : Nat := 18158790778715962368
def w129 : Nat := 70932776479359228
def w130 : Nat := 17050888365133589664
def w131 : Nat := 6866968313454157644
def w132 : Nat := 17348130476094714048
def w133 : Nat := 1084258154755919628
def w134 : Nat := 12943542831852598176
def w135 : Nat := 17577817561837401072
def w136 : Nat := 13902824189954408688
def w137 : Nat := 6868094230541131600
def w138 : Nat := 12655308057587265440
def w139 : Nat := 4195730024608447034
def w140 : Nat := 14612714913291487946
def w141 : Nat := 3673304496252531450
def w142 : Nat := 18070969245931993800
def w143 : Nat := 14482108531202509050
def w144 : Nat := 790956753599204090
def w145 : Nat := 18017488184300730890
def w146 : Nat := 14178673876263027908
def w147 : Nat := 14123503939001304064
def w148 : Nat := 55169937261723844
def w149 : Nat := 17654379923751630080
def w150 : Nat := 633891319966337228
def w151 : Nat := 17709549861013353924
def w152 : Nat := 4254277713131092746
def w153 : Nat := 18432388630850633676
def w154 : Nat := 18229723555195321596
def w155 : Nat := 12649678472152395660
def w156 : Nat := 5826620925090222300
def w157 : Nat := 8309268101867795280
def w158 : Nat := 4665800408420073664
def w159 : Nat := 12695841072718327856
def w160 : Nat := 14465782733441386688
def w161 : Nat := 18082228416801733360
def w162 : Nat := 5832250510525092080
def w163 : Nat := 16915778314696714944
def w164 : Nat := 6123863036051346684
def w165 : Nat := 12541590431802895884
def w166 : Nat := 13416428008381659696
def w167 : Nat := 13871298511519137920
def w168 : Nat := 4551519824092217130
def w169 : Nat := 17339123139398922400
def w170 : Nat := 18206079296368868520
def w171 : Nat := 17555862178641408930
def w172 : Nat := 14954993707731570570
def w173 : Nat := 3490342969619263600
def w174 : Nat := 13890439101997695172
def w175 : Nat := 13853283838127554624
def w176 : Nat := 3508357643010846896
def w177 : Nat := 904111420840086668
def w178 : Nat := 17316604797659443280
def w179 : Nat := 13901135314323947754
def w180 : Nat := 18182435037542415444
def w181 : Nat := 913681716079365294
def w182 : Nat := 3511172435728281786
def w183 : Nat := 9277556796665397440
def w184 : Nat := 8084084684473004080
def w185 : Nat := 14177547959176053952
def w186 : Nat := 5479838462302243852
def w187 : Nat := 11596945995831746800
def w188 : Nat := 15402545749803718080
def w189 : Nat := 12176793295623334140
def w190 : Nat := 6704836252929907980
def w191 : Nat := 8444378152304670000
def w192 : Nat := 6124988953138320640
def w193 : Nat := 9259542123273814144
def w194 : Nat := 13835269164735971328
def w195 : Nat := 18429010879589711808
def w196 : Nat := 54044020174749888
def w197 : Nat := 4539697694678990592
def w198 : Nat := 4629771061636907072
def w199 : Nat := 16909585770718358186
def w200 : Nat := 3074316605982386858
def w201 : Nat := 12315844055864617706
def w202 : Nat := 12261800035689867818
def w203 : Nat := 4553208699722678064
def w204 : Nat := 11577242446809702570
def w205 : Nat := 14970193588405718976
def w206 : Nat := 12153149036796881064
def w207 : Nat := 6076574518398440532
def w208 : Nat := 935637099275357436
def w209 : Nat := 18162168529976884236
def w210 : Nat := 17508573660988502778
def w211 : Nat := 11592442327483850976
def w212 : Nat := 18082791375345220338
def w213 : Nat := 5823243173829300432
def w214 : Nat := 17215835218375274218
def w215 : Nat := 2461817710668554794
def w216 : Nat := 17149969068787297792
def w217 : Nat := 66992066674950382
def w218 : Nat := 18384537154654240546
def w219 : Nat := 15924971278159633664
def w220 : Nat := 12249977906276641280
def w221 : Nat := 12587190073825341102
def w222 : Nat := 18378344610675883788
def w223 : Nat := 17510262536618963712
def w224 : Nat := 18446462603027742720
def w225 : Nat := 18446687779573189836
def w226 : Nat := 18446475848706886668
def w227 : Nat := 6148895926524396612
def w228 : Nat := 280366875213566
def w229 : Nat := 55190329766450
def w230 : Nat := 18084988019189401800
def w231 : Nat := 14757450449297407742
def w232 : Nat := 281105609588650
def w233 : Nat := 12297922840961417130
def w234 : Nat := 18446674533894045888
def w235 : Nat := 1513232564892996864
def w236 : Nat := 18446727516610621680
def w237 : Nat := 6143003626529903936
def w238 : Nat := 12321473641299487486
def w239 : Nat := 6148913587429921876
def w240 : Nat := 205308026731194
def w241 : Nat := 3689345503322124336
def w242 : Nat := 14757448241684217084
def w243 : Nat := 18374403900871474942
def w244 : Nat := 18446537661876225092
def w245 : Nat := 3617008641903833650
def w246 : Nat := 275951648832250
def w247 : Nat := 3689292520605548544
def w248 : Nat := 18446740762289765628
def w249 : Nat := 278159262022908
def w250 : Nat := 264913582878960
def w251 : Nat := 13455272147882261178
def w252 : Nat := 18446515585744318512
def w253 : Nat := 6144129543616877892
def w254 : Nat := 18446463479201071308
def w255 : Nat := 1085099281151364108
def w256 : Nat := 18446725308997431022
def w257 : Nat := 17361588498421825728
def w258 : Nat := 52982716575792
def w259 : Nat := 17361654726817545468
def w260 : Nat := 6147507294877799760
def w261 : Nat := 12320347724212513530
def w262 : Nat := 18446463633819894000
def w263 : Nat := 225176545447116
def w264 : Nat := 18216212550151634124
def w265 : Nat := 1145324884
def w266 : Nat := 4380866642940
def w267 : Nat := 287108857178358780
def w268 : Nat := 4382011967484
def w269 : Nat := 18446744072277895850
def w270 : Nat := 18374966857988876800
def w271 : Nat := 18445896336214112440
def w272 : Nat := 18441940234392235758
def w273 : Nat := 18446744073703959210
def w274 : Nat := 18442221709369011950
def w275 : Nat := 18446744073704024746
def w276 : Nat := 18446686903399861248
def w277 : Nat := 287948901242044416
def w278 : Nat := 18445899634462730920
def w279 : Nat := 18446739679958006784
def w280 : Nat := 18445899634747947944
def w281 : Nat := 18374910784321932288
def w282 : Nat := 18375755209252260864
def w283 : Nat := 3688504376926679856
def w284 : Nat := 18445895255027678208
def w285 : Nat := 1431590228
def w286 : Nat := 287104476311715840
def w287 : Nat := 18446744073423220462
def w288 : Nat := 1145324612
def w289 : Nat := 18158795159582605308
def w290 : Nat := 18445899635608055532
def w291 : Nat := 18445899634748996536
def w292 : Nat := 18159635216531127298
def w293 : Nat := 216453157612486400
def w294 : Nat := 287953294971241130
def w295 : Nat := 18216159773611379916
def w296 : Nat := 57646071803333836
def w297 : Nat := 18445899635877543932
def w298 : Nat := 18229446478265057532
def w299 : Nat := 18229498378649874480
def w300 : Nat := 18374686483949813760
def w301 : Nat := 18432332555757604044
def w302 : Nat := 71213151944507388
def w303 : Nat := 14757398763660955644
def w304 : Nat := 14757394382794312704
def w305 : Nat := 18446739692842908674
def w306 : Nat := 287104476311781376
def w307 : Nat := 287108857172853672
def w308 : Nat := 18445896337359437052
def w309 : Nat := 71209853409623292
def w310 : Nat := 287953294988018346
def w311 : Nat := 18375530908880142336
def w312 : Nat := 18433176980687932620
def w313 : Nat := 14770906264011328764
def w314 : Nat := 14973571339666640844
def w315 : Nat := 18158794075841560320
def w316 : Nat := 273822152506789836
def w317 : Nat := 18423006352099748522
def w318 : Nat := 18446744069414584320
def w319 : Nat := 18446744073692971008
def w320 : Nat := 18350759642045021866
def w321 : Nat := 18446744073692774400
def w322 : Nat := 18446742609125703338
def w323 : Nat := 18446744072277764776
def w324 : Nat := 6148913226652668928
def w325 : Nat := 18446744072850558156
def w326 : Nat := 3435973836
def w327 : Nat := 18446462593006217898
def w328 : Nat := 12393812349553715882
def w329 : Nat := 95982967080681472
def w330 : Nat := 18422724877122972330
def w331 : Nat := 18446744073642507264
def w332 : Nat := 18445899635872038568
def w333 : Nat := 18446650250148948650
def w334 : Nat := 18446744073687203498
def w335 : Nat := 95702952392786260
def w336 : Nat := 66847740
def w337 : Nat := 287951830409740970
def w338 : Nat := 18446554962004497408
def w339 : Nat := 12393624702432509952
def w340 : Nat := 18254773745796643840
def w341 : Nat := 12393343227455733760
def w342 : Nat := 189107410086910
def w343 : Nat := 95701492103905280
def w344 : Nat := 1460288880980
def w345 : Nat := 22282580
def w346 : Nat := 191405904807855100
def w347 : Nat := 12393530874576939690
def w348 : Nat := 12297830842761915390
def w349 : Nat := 4919132921220318548
def w350 : Nat := 3435974652
def w351 : Nat := 287107396889477800
def w352 : Nat := 191407365074453500
def w353 : Nat := 3745926148362351612
def w354 : Nat := 216176080698999552
def w355 : Nat := 3745922849827467516
def w356 : Nat := 18432388629420092040
def w357 : Nat := 273597852134671308
def w358 : Nat := 18445899635894321148
def w359 : Nat := 280375465148160
def w360 : Nat := 18229723553780508840
def w361 : Nat := 217020518497387010
def w362 : Nat := 18445619260429172988
def w363 : Nat := 71777214289019050
def w364 : Nat := 18158794077250846464
def w365 : Nat := 287949996436357290
def w366 : Nat := 287949996453200042
def w367 : Nat := 216176081844324164
def w368 : Nat := 216453157629263616
def w369 : Nat := 287385934108622844
def w370 : Nat := 18158513701785698304
def w371 : Nat := 14987926782507667182
def w372 : Nat := 844437815164930
def w373 : Nat := 18445899635888816040
def w374 : Nat := 18432388630565416652
def w375 : Nat := 18445899635877543676
def w376 : Nat := 14771750701825445102
def w377 : Nat := 18230567993004981418
def w378 : Nat := 14973571339649863372
def w379 : Nat := 18374689782484697600
def w380 : Nat := 14916149568214191616
def w381 : Nat := 18158790778721467476
def w382 : Nat := 18158513701808046080
def w383 : Nat := 14974412466062085324
def w384 : Nat := 57646071807790284
def w385 : Nat := 18445674459348874032
def w386 : Nat := 287108857156076200
def w387 : Nat := 18229445395933298688
def w388 : Nat := 18445618178097414144
def w389 : Nat := 281457796907004
def w390 : Nat := 277076930264064
def w391 : Nat := 18446466983894385660
def w392 : Nat := 18159358126716026880
def w393 : Nat := 18445898553562562304
def w394 : Nat := 217017207094444032
def w395 : Nat := 287105558643474684
def w396 : Nat := 70936075014243324
def w397 : Nat := 18374686483955384320
def w398 : Nat := 18432332555758718156
def w399 : Nat := 18445896337359502588
def w400 : Nat := 13567080136717104
def w401 : Nat := 18446463685359501564
def w402 : Nat := 216401257244446668
def w403 : Nat := 18446465901562626816
def w404 : Nat := 18230289820863627264
def w405 : Nat := 216172783578972160
def w406 : Nat := 217017208509235200
def w407 : Nat := 3458820589718876928
def w408 : Nat := 18158794075841538560
def w409 : Nat := 216176082108307200
def w410 : Nat := 70932777888666876
def w411 : Nat := 14987923483989626094
def w412 : Nat := 18375534220299862530
def w413 : Nat := 18433180292107652814
def w414 : Nat := 14974415777465028302
def w415 : Nat := 3688501078391795760
def w416 : Nat := 14987923264946293964
def w417 : Nat := 18445899635603599016
def w418 : Nat := 17053140199307537576
def w419 : Nat := 18446744073418763946
def w420 : Nat := 18422799643913678506
def w421 : Nat := 48113159963864746
def w422 : Nat := 1248923528435073024
def w423 : Nat := 144680345676153346
def w424 : Nat := 18254775210358144000
def w425 : Nat := 13522264214557211560
def w426 : Nat := 4294770684
def w427 : Nat := 287953294926544896
def w428 : Nat := 18350196683501534888
def w429 : Nat := 18445899631599550464
def w430 : Nat := 287108857111511040
def w431 : Nat := 95984431642181632
def w432 : Nat := 18446744073709486080
def w433 : Nat := 4294901760
def w434 : Nat := 18350196683523817468
def w435 : Nat := 48130752149913258
def w436 : Nat := 13526767882905107384
def w437 : Nat := 12297266423929547432
def w438 : Nat := 6148633211964773716
def w439 : Nat := 6148914689804861440
def w440 : Nat := 2863311530
def w441 : Nat := 12297921741449789098
def w442 : Nat := 18446744069414648832
def w443 : Nat := 12297266425361137660
def w444 : Nat := 191968863329059498
def w445 : Nat := 6148914691214169088
def w446 : Nat := 18445899635827473408
def w447 : Nat := 191405904785572520
def w448 : Nat := 6148820867675914240
def w449 : Nat := 18446744069459149480
def w450 : Nat := 12393532334843538090
def w451 : Nat := 18446744069459280554
def w452 : Nat := 18446744070823891968
def w453 : Nat := 6052930259571987456
def w454 : Nat := 18158790778760658602
def w455 : Nat := 18350667283068267178
def w456 : Nat := 18446744073642442752
def w457 : Nat := 12297829383882342058
def w458 : Nat := 18446462603027807232
def w459 : Nat := 18446462598799884288
def w460 : Nat := 12393813814115216042
def w461 : Nat := 287953294993588224
def w462 : Nat := 18158790778783005696
def w463 : Nat := 12393532334865820670
def w464 : Nat := 2885594110
def w465 : Nat := 95702952370503680
def w466 : Nat := 6148822327964795220
def w467 : Nat := 4294902780
def w468 : Nat := 18350948758045043370
def w469 : Nat := 18446744073642639360
def w470 : Nat := 6148914689827144020
def w471 : Nat := 18446462598799687680
def w472 : Nat := 281470681744380
def w473 : Nat := 12297829382495316990
def w474 : Nat := 287108857133793620
def w475 : Nat := 287108857178357760
def w476 : Nat := 287108857111512060
def w477 : Nat := 23737717314835796
def w478 : Nat := 16580604
def w479 : Nat := 14916990694626413568
def w480 : Nat := 18432107379212156928
def w481 : Nat := 14771750700680120490
def w482 : Nat := 18374963560880077824
def w483 : Nat := 18375811297230126850
def w484 : Nat := 18158790778732739840
def w485 : Nat := 287949777415373004
def w486 : Nat := 70985553037504764
def w487 : Nat := 18230567991595673770
def w488 : Nat := 288230371901483690
def w489 : Nat := 18158790777306654720
def w490 : Nat := 287948902651330560
def w491 : Nat := 14699973487536426052
def w492 : Nat := 216176080682222080
def w493 : Nat := 18446466996779287210
def w494 : Nat := 287949983573803260
def w495 : Nat := 18229726865200294570
def w496 : Nat := 18375807985810406400
def w497 : Nat := 18229445395950141440
def w498 : Nat := 72057589754145450
def w499 : Nat := 18229726853730205692
def w500 : Nat := 70932776473854120
def w501 : Nat := 18375811295804041730
def w502 : Nat := 18230567993010486526
def w503 : Nat := 3674990073348108288
def w504 : Nat := 18445896337353910440
def w505 : Nat := 287948901236539392
def w506 : Nat := 3746770585886794410
def w507 : Nat := 18442505391958978800
def w508 : Nat := 3732358192052305920
def w509 : Nat := 3732415143318664140
def w510 : Nat := 3674937296789962752
def w511 : Nat := 3732359068225634508
def w512 : Nat := 18432332554612279432
def w513 : Nat := 18158794077183737600
def w514 : Nat := 18229723555127949560
def w515 : Nat := 3674993373023860480
def w516 : Nat := 3530540633720553472
def w517 : Nat := 3529753366198236156
def w518 : Nat := 4291624908
def w519 : Nat := 70988851572388860
def w520 : Nat := 6076575617910068564
def w521 : Nat := 18423081118890454698
def w522 : Nat := 18158738002157816832
def w523 : Nat := 18374742559042843392
def w524 : Nat := 12370168451504515754
def w525 : Nat := 18445622558964057084
def w526 : Nat := 4227922944
def w527 : Nat := 18446744069481432060
def w528 : Nat := 18445843560801291516
def w529 : Nat := 4991190446555546948
def w530 : Nat := 13522826073589070506
def w531 : Nat := 70649093889392378
def w532 : Nat := 869020620
def w533 : Nat := 56075093029632
def w534 : Nat := 3674993371597775360
def w535 : Nat := 71776119077928960
def w536 : Nat := 220394906815758336
def w537 : Nat := 18432108255385485516
def w538 : Nat := 1430541636
def w539 : Nat := 281251638476748
def w540 : Nat := 1081708335750905856
def w541 : Nat := 14757395257822316680
def w542 : Nat := 14757451334060670924
def w543 : Nat := 1085102592486935050
def w544 : Nat := 3674937296791076864
def w545 : Nat := 216176080766109440
def w546 : Nat := 217017207161815040
def w547 : Nat := 18432388630846177160
def w548 : Nat := 18432332555753130120
def w549 : Nat := 3689348814455579170
def w550 : Nat := 18229670572495588556
def w551 : Nat := 3746767274757796092
def w552 : Nat := 71776995251257548
def w553 : Nat := 13527593556008217258
def w554 : Nat := 14700029562624999168
def w555 : Nat := 18446744070273564672
def w556 : Nat := 13522808481403021994
def w557 : Nat := 18446744070270222336
def w558 : Nat := 71777201409687804
def w559 : Nat := 18446744069465112576
def w560 : Nat := 18389318784695663616
def w561 : Nat := 18374689782484697856
def w562 : Nat := 18374967941746720764
def w563 : Nat := 228475080331212
def w564 : Nat := 3486306252
def w565 : Nat := 18422817236099727018
def w566 : Nat := 18432335854292488140
def w567 : Nat := 12153151235820137128
def w568 : Nat := 18373277983784500986
def w569 : Nat := 1244138381106221380
def w570 : Nat := 56951266358220
def w571 : Nat := 1084254856221035532
def w572 : Nat := 57477846528701388
def w573 : Nat := 14771525306237779968
def w574 : Nat := 14757170958595522764
def w575 : Nat := 17361657973812822000
def w576 : Nat := 18229710361055785212
def w577 : Nat := 13474957005206628864
def w578 : Nat := 18446744072564222634
def w579 : Nat := 18158777584576425984
def w580 : Nat := 216189274838535936
def w581 : Nat := 14355442857803810
def w582 : Nat := 17361376567639736320
def w583 : Nat := 18446518678120772352
def w584 : Nat := 18446742978492890880
def w585 : Nat := 3298534884096
def w586 : Nat := 3689348595698578176
def w587 : Nat := 18229722472863562752
def w588 : Nat := 217020505629328128
def w589 : Nat := 18446740710750158064
def w590 : Nat := 18446744072837188608
def w591 : Nat := 57702146900819916
def w592 : Nat := 18446727568150229244
def w593 : Nat := 18442521936173006844
def w594 : Nat := 1080867209355461376
def w595 : Nat := 52636550801588394
def w596 : Nat := 4919150444686890308
def w597 : Nat := 3435986892
def w598 : Nat := 18374967735588290508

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

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3]]
def s1_d_1 : List (List Nat) := [[w7,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w4,w6],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12801]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w6,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w9,w5],[w2,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3182967604875373612
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w6,w10],[w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w6,w9,w5],[w3,w6,w5],[w1,w6,w5],[w12,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 3235885707963149544
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(4,[(3,0,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(0,[(2,0,1)]),(0,[(2,0,2),(2,0,1)]),(0,[(0,0,2)]),(2,[(1,0,2)]),(0,[(2,0,2)]),(2,[(2,0,1)]),(1,[(2,1,2)]),(4,[(1,0,1)]),(2,[(2,0,1),(1,3,2)]),(4,[(2,0,1)]),(4,[(1,0,1),(0,3,2)]),(2,[(2,0,2)]),(1,[(0,1,2)]),(4,[(0,0,2)]),(1,[(2,0,2),(3,3,1)]),(1,[(2,1,2),(3,3,0)]),(2,[(2,0,2),(1,3,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7,10,11,13],[0,1,2,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,1024,2048,8192]
def s6_QM : List Nat := [1,2,4,16,256,512,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1,4,5,7,14,8,16,10,6,17,15,18,23],[9,19,20,12,24,11,31,45,25,41,99,129,29,30,33,38],[40,42,47,52,89,102,21,32,44,50,58,59,62,68,81,95],[96,101,104,112,113,114,128,131,34,35,36,37,43,48,51,53],[79,82,83,92,97,111,115,117,119,120,121,122,126,132,143,168],[225,22,39,46,49,54,56,57,60,63,70,71,72,73,75,76],[80,84,85,86,87,91,93,100,107,109,116,118,123,124,125,127],[130,133,181,204,226,231,55,61,64,65,66,67,69,74,77,78],[88,90,94,98,103,105,138,182,193,194,196,199,200,347,348,365],[368,372,389,390,396,13,106,110,134,135,136,139,145,147,148,153],[154,156,159,160,161,162,163,169,172,188,190,191,197,198,209,213],[216,217,218,219,220,224,227,228,233,240,242,252,303,305,316,412],[425,434,27,26,108,137,140,141,142,144,146,149,150,151,152,155],[157,158,164,165,166,167,170,171,174,175,176,179,180,183,184,185],[186,187,189,192,195,201,202,205,207,208,210,211,212,214,215,221],[222,223,229,236,237,239,241,244,245,247,250,253,254,255,256,270],[285,306,307,330,331,351,352,356,357,361,385]]
def s6_d_2 : List (List Nat) := [[w13,w10,w5],[w13,w10],[w14,w15,w16],[w17,w18,w6],[w19,w18,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [171]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[w4,w21,w14,w22],[w23,w24,w25,w4],[w26,w25,w4,w27],[w6,w28,w29,w5],[w30,w6,w29,w5],[w13,w9,w5],[w6,w10,w5,w31],[w6,w10,w31],[w6,w10,w32,w27],[w6,w33,w5,w27],[w6,w10,w33,w27],[w4,w34,w10,w27],[w35,w6,w5,w27],[w26,w3,w5,w36],[w37,w4,w6,w5],[w4,w6,w5,w38],[w24,w39,w1,w14],[w40,w4,w41,w5],[w40,w14,w20,w5],[w42,w14,w6,w5],[w23,w42,w6,w5],[w1,w43,w14,w5],[w1,w21,w44,w27],[w4,w45,w21,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 22 [13236855318354082673,2268542267863577031,11593806262]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[w46,w4,w14,w5],[w47,w1,w4,w6],[w48,w43,w14,w5],[w4,w14,w5,w49],[w12,w13,w6,w5],[w4,w21,w13,w5],[w4,w6,w50,w5],[w51,w4,w13,w5],[w13,w6,w20,w5],[w4,w6,w5,w52],[w12,w6,w53,w5],[w4,w21,w6,w53],[w54,w4,w21,w6],[w24,w4,w6,w53],[w54,w24,w4,w6],[w6,w53,w20,w5],[w55,w4,w5,w56],[w23,w55,w4,w16],[w23,w55,w4,w57],[w23,w4,w58,w5],[w23,w59,w4,w5],[w60,w18,w4,w6],[w19,w4,w14,w5],[w26,w4,w44,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 9 [13299036755370413947,42487]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[w4,w61,w14,w5],[w62,w4,w34,w5],[w4,w6,w57,w63],[w64,w6,w5,w27],[w6,w15,w5,w65],[w6,w66,w15,w5],[w24,w14,w15,w5],[w67,w6,w5,w27],[w34,w15,w5,w27],[w6,w68,w5,w27],[w6,w15,w57,w27],[w69,w15,w5,w27],[w23,w14,w15,w5],[w70,w14,w6,w5],[w6,w15,w16,w27],[w23,w6,w15,w16],[w23,w6,w15,w57],[w71,w21,w13,w5],[w23,w24,w71,w5],[w26,w71,w5,w27],[w71,w69,w5,w27],[w21,w6,w72,w5],[w23,w71,w14,w5],[w14,w6,w72,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 11 [7060442156303355819,129677199]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[w6,w72,w5],[w73,w4,w6,w5],[w74,w69,w5,w27],[w75,w69,w5,w27],[w17,w6,w5,w27],[w6,w76,w5,w27],[w4,w21,w14,w16],[w17,w14,w6,w5],[w18,w21,w6,w20],[w14,w6,w76,w5],[w23,w77,w21,w6],[w23,w24,w48,w5],[w23,w24,w18,w4],[w34,w6,w20,w5],[w24,w18,w6,w20],[w23,w24,w77,w6],[w26,w51,w4,w78],[w6,w20,w57,w5],[w4,w6,w57,w79],[w6,w80,w20,w5],[w81,w18,w4,w6],[w18,w6,w82,w20],[w81,w18,w6,w20],[w19,w14,w20,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 11 [12376188630409391035,1014220319]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_4 : List (List Nat) := [[w48,w61,w14,w5],[w83,w6,w57,w5],[w84,w4,w6,w57],[w85,w6,w57,w5],[w86,w4,w6,w5],[w26,w4,w87,w5],[w4,w88,w6,w5],[w83,w34,w6,w5],[w4,w89,w34,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_4 : LevelN true s6_T 3 s6_d_3_4 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 1 [171]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ s6_d_3_1) ++ (s6_d_3_2 ++ (s6_d_3_3 ++ s6_d_3_4)))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 s6_l_3_1) (LevelN_append s6_l_3_2 (LevelN_append s6_l_3_3 s6_l_3_4)))
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 105 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[w4,w21,w6,w22,w27],[w4,w14,w6,w5,w22],[w23,w4,w6,w5,w22],[w4,w6,w90,w22,w27],[w25,w4,w21,w6,w27],[w24,w25,w4,w6,w27],[w25,w4,w14,w6,w5],[w23,w25,w4,w6,w5],[w25,w4,w6,w90,w27],[w91,w25,w4,w6,w27],[w6,w92,w5,w27],[w12,w0,w14,w6,w5],[w23,w12,w0,w6,w5],[w0,w4,w21,w14,w5],[w23,w24,w0,w4,w5],[w23,w0,w4,w14,w5],[w4,w14,w44,w6,w5],[w0,w14,w6,w20,w5],[w23,w62,w4,w6,w5],[w23,w0,w93,w6,w5],[w4,w6,w5,w94,w27],[w26,w0,w4,w5,w27],[w95,w4,w6,w5,w27],[w0,w4,w87,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 42 [14423905225923042320,2044927872919976706,5055086254545996470,256409035288]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w96,w4,w6,w5,w27],[w97,w4,w6,w5,w27],[w6,w29,w5,w27],[w6,w9,w5,w31],[w2,w6,w10,w5,w27],[w2,w6,w10,w27],[w6,w9,w5,w32,w27],[w98,w6,w10,w5,w27],[w98,w6,w10,w27],[w4,w6,w10,w90,w27],[w4,w6,w10,w27,w78],[w99,w4,w6,w10,w27],[w91,w4,w6,w10,w27],[w4,w6,w100,w10,w27],[w4,w6,w10,w27,w101],[w102,w4,w6,w10,w27],[w103,w4,w6,w10,w27],[w104,w4,w6,w90,w27],[w99,w104,w4,w6,w27],[w104,w4,w6,w27,w105],[w104,w4,w6,w106,w27],[w107,w4,w6,w5,w27],[w4,w6,w108,w5,w27],[w4,w34,w9,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 77 [13236083482824925619,16411080568046271958,18258149461751419697,68896223483599786,3899918487545400234,11762053957598525882,4193895521290787747,73165614]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w4,w6,w109,w5,w27],[w4,w6,w110,w5,w27],[w6,w111,w5,w112,w27],[w6,w111,w5,w27,w36],[w3,w6,w90,w5,w36],[w60,w3,w6,w5,w27],[w4,w6,w5,w113,w27],[w26,w3,w4,w5,w27],[w4,w6,w114,w5,w27],[w3,w4,w87,w5,w27],[w115,w4,w6,w5,w27],[w116,w4,w6,w5,w27],[w4,w21,w6,w117,w27],[w4,w14,w6,w5,w117],[w23,w4,w6,w5,w117],[w4,w118,w21,w6,w27],[w24,w4,w118,w6,w27],[w4,w118,w14,w6,w5],[w23,w4,w118,w6,w5],[w39,w1,w21,w6,w27],[w24,w39,w1,w6,w27],[w39,w1,w14,w6,w5],[w23,w39,w1,w6,w5],[w24,w39,w4,w14,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 44 [13901323622620016691,1370145433795871243,1950933231931232498,223689357466571]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w23,w39,w4,w14,w5],[w4,w14,w119,w6,w5],[w48,w39,w14,w6,w5],[w23,w120,w4,w6,w5],[w23,w39,w121,w6,w5],[w4,w6,w5,w122,w27],[w4,w123,w6,w5,w27],[w124,w4,w6,w5,w27],[w39,w4,w34,w5,w27],[w125,w4,w6,w5,w27],[w40,w4,w21,w5,w27],[w51,w40,w4,w5,w27],[w40,w4,w14,w6,w5],[w40,w4,w14,w5,w27],[w40,w4,w14,w5],[w23,w40,w4,w6,w5],[w126,w40,w4,w5,w27],[w42,w6,w5,w27],[w1,w21,w6,w112,w27],[w1,w43,w6,w5,w27],[w1,w14,w6,w5,w112],[w23,w1,w6,w5,w112],[w1,w6,w90,w112,w27],[w1,w21,w6,w27,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 38 [17294953033257723458,17442175789385662593,13983408477605770129,3363684323838]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w24,w1,w6,w27,w36],[w1,w14,w6,w5,w36],[w1,w44,w6,w5,w27],[w1,w6,w90,w5,w36],[w24,w1,w4,w21,w27],[w1,w21,w6,w15,w27],[w1,w4,w21,w14,w6],[w23,w1,w4,w21,w6],[w127,w4,w6,w5,w27],[w1,w4,w6,w5,w128],[w129,w1,w4,w6,w5],[w4,w45,w6,w5,w27],[w24,w4,w45,w6,w27],[w24,w1,w4,w14,w6],[w23,w24,w1,w4,w6],[w1,w4,w6,w5,w56],[w1,w4,w6,w41,w5],[w4,w6,w130,w5,w27],[w23,w1,w4,w14,w5],[w4,w14,w6,w130,w5],[w1,w14,w6,w20,w5],[w131,w4,w6,w5,w27],[w1,w4,w6,w132,w27],[w133,w1,w4,w6,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 38 [808613678322606768,14632631197278251793,8376960785312753137,14968124434]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[w46,w4,w6,w5,w27],[w23,w46,w4,w6,w5],[w4,w134,w6,w5,w27],[w1,w4,w6,w135,w27],[w1,w4,w136,w6,w27],[w1,w4,w6,w90,w78],[w137,w4,w6,w5,w27],[w99,w91,w1,w4,w6],[w4,w138,w6,w5,w27],[w139,w4,w6,w5,w27],[w4,w140,w6,w5,w27],[w4,w6,w5,w112,w56],[w4,w6,w41,w5,w112],[w4,w43,w14,w6,w5],[w4,w43,w14,w5,w27],[w4,w43,w14,w5],[w23,w4,w43,w6,w5],[w126,w4,w43,w5,w27],[w141,w4,w6,w5,w27],[w23,w4,w14,w5,w112],[w48,w14,w6,w5,w112],[w141,w4,w14,w6,w5],[w4,w6,w5,w142,w27],[w4,w6,w57,w112,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 45 [729390971002031888,4831811760668523039,13133735578916839606,1451490862163038304,70]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[w4,w6,w5,w49,w27],[w23,w121,w6,w5,w112],[w23,w4,w6,w16,w112],[w23,w4,w6,w57,w112],[w23,w4,w6,w5,w49],[w4,w143,w6,w5,w27],[w144,w4,w6,w5,w27],[w4,w6,w5,w145,w27],[w12,w146,w6,w5,w27],[w4,w147,w146,w6,w5],[w148,w4,w146,w6,w5],[w4,w146,w14,w6,w5],[w23,w4,w146,w6,w5],[w12,w6,w5,w31],[w4,w21,w6,w5,w31],[w51,w4,w6,w5,w31],[w4,w13,w6,w5],[w4,w21,w6,w5,w149],[w51,w4,w6,w5,w149],[w150,w4,w6,w5],[w2,w12,w14,w6,w5],[w23,w2,w12,w6,w5],[w4,w21,w140,w6,w27],[w2,w21,w6,w15,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 64 [801439038859582239,8749212683052626352,6611829626714530882,18239311600257114171,4954505943728224195,2373645617969569788,11113529196063]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := [[w2,w4,w21,w14,w6],[w23,w2,w4,w21,w6],[w2,w24,w4,w14,w6],[w23,w2,w24,w4,w6],[w2,w4,w6,w5,w56],[w2,w4,w6,w41,w5],[w4,w6,w53,w5,w27],[w23,w2,w4,w14,w5],[w4,w14,w6,w53,w5],[w4,w6,w53,w5],[w2,w14,w6,w20,w5],[w4,w6,w5,w151,w27],[w2,w4,w6,w132,w27],[w54,w4,w6,w5,w27],[w23,w54,w4,w6,w5],[w54,w4,w6,w5],[w23,w2,w93,w6,w5],[w152,w4,w6,w5,w27],[w2,w4,w136,w6,w27],[w55,w4,w21,w5,w27],[w51,w55,w4,w5,w27],[w55,w4,w14,w6,w5],[w55,w4,w5,w27,w153],[w23,w55,w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 55 [13780760752219888959,3606571081853371633,16282609247591017729,91200288844496708,2453815305525238050,8918256]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := [[w23,w55,w4,w5,w27],[w23,w55,w4,w5],[w12,w119,w6,w5,w27],[w98,w12,w14,w6,w5],[w12,w4,w21,w154,w27],[w12,w4,w6,w5,w128],[w129,w12,w4,w6,w5],[w12,w4,w6,w5,w56],[w12,w4,w6,w41,w5],[w4,w6,w58,w5,w27],[w23,w12,w4,w14,w5],[w4,w14,w6,w58,w5],[w48,w12,w14,w6,w5],[w4,w155,w6,w5,w27],[w156,w4,w6,w5,w27],[w12,w4,w6,w16,w27],[w12,w4,w6,w57,w27],[w23,w156,w4,w6,w5],[w23,w12,w4,w6,w16],[w23,w12,w4,w6,w57],[w157,w4,w6,w5,w27],[w158,w4,w6,w5,w27],[w4,w159,w6,w5,w27],[w4,w160,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 41 [6578501227156278819,2391148822330143116,17444793487075651366,13795848066124273]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := [[w23,w4,w6,w5,w161],[w59,w4,w6,w5,w27],[w23,w162,w4,w6,w5],[w4,w6,w163,w5,w27],[w164,w4,w6,w5,w27],[w4,w165,w6,w5,w27],[w4,w166,w6,w5,w27],[w4,w167,w6,w5,w27],[w168,w4,w6,w5,w27],[w4,w21,w44,w5,w27],[w4,w21,w6,w169,w27],[w60,w4,w21,w6,w27],[w4,w6,w5,w170,w27],[w4,w6,w5,w171,w27],[w24,w4,w6,w169,w27],[w4,w6,w172,w5,w27],[w51,w4,w44,w5,w27],[w18,w4,w6,w5,w36],[w4,w14,w6,w169,w5],[w60,w4,w14,w6,w5],[w173,w4,w6,w5,w27],[w4,w44,w6,w90,w5],[w26,w4,w6,w5,w36],[w19,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [17513939373297693231,15006859343857664816,12831405206175425776,896389584531289]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := [[w4,w174,w6,w5,w27],[w4,w175,w6,w5,w27],[w176,w4,w6,w5,w27],[w4,w119,w5,w154,w27],[w24,w4,w119,w5,w27],[w51,w4,w6,w32,w27],[w4,w61,w6,w5,w27],[w4,w14,w6,w5,w32],[w177,w4,w6,w5,w27],[w4,w6,w178,w154,w27],[w51,w4,w6,w178,w27],[w4,w14,w6,w178,w5],[w4,w179,w6,w5,w27],[w4,w6,w5,w180,w27],[w181,w4,w6,w5,w27],[w182,w4,w6,w5,w27],[w183,w4,w6,w5,w27],[w184,w4,w6,w5,w27],[w62,w4,w5,w154,w27],[w24,w62,w4,w5,w27],[w99,w62,w4,w6,w5],[w4,w21,w6,w63,w27],[w4,w185,w6,w5,w27],[w23,w4,w6,w5,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 45 [735222192250291008,11789020848507220815,2541423421712175123,491844099]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := [[w186,w4,w6,w5,w27],[w187,w4,w21,w6,w27],[w24,w187,w4,w6,w27],[w23,w187,w4,w6,w5],[w4,w6,w188,w5,w27],[w189,w4,w6,w5,w27],[w190,w4,w6,w5,w27],[w191,w4,w6,w5,w27],[w192,w4,w6,w57,w5],[w192,w4,w34,w6,w5],[w71,w21,w6,w5,w27],[w193,w6,w15,w5,w27],[w71,w6,w15,w5,w27],[w24,w21,w15,w5,w27],[w24,w6,w15,w5,w27],[w194,w6,w15,w5,w27],[w6,w15,w5,w27,w195],[w196,w6,w15,w5,w27],[w197,w6,w15,w5,w27],[w21,w15,w5,w154,w27],[w21,w14,w6,w15,w5],[w23,w21,w6,w15,w5],[w21,w6,w10,w15,w27],[w21,w6,w15,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 29 [3769320412657278995,3418500011719996719,8139499394189718262,12226743]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := [[w14,w6,w15,w5,w27],[w14,w6,w15,w5],[w23,w6,w15,w5,w27],[w23,w6,w15,w5],[w6,w15,w90,w5,w27],[w6,w15,w5,w27,w78],[w99,w6,w15,w5,w27],[w91,w6,w15,w5,w27],[w4,w21,w6,w5,w65],[w4,w21,w6,w66,w5],[w71,w198,w6,w5,w27],[w71,w21,w6,w5,w65],[w71,w21,w6,w66,w5],[w24,w71,w21,w5,w27],[w24,w71,w6,w5,w27],[w71,w194,w6,w5,w27],[w71,w6,w5,w27,w195],[w196,w71,w6,w5,w27],[w71,w197,w6,w5,w27],[w71,w21,w5,w154,w27],[w71,w21,w14,w6,w5],[w23,w71,w21,w6,w5],[w71,w14,w6,w5,w27],[w71,w14,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 58 [821431258894158787,11282355097909530379,17345626828111285148,17321125409979679602,3408387156446166354,1982974413567620568,8564772816819014923,40887]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := [[w23,w71,w6,w5,w27],[w23,w71,w6,w5],[w71,w6,w90,w5,w27],[w71,w6,w5,w27,w78],[w99,w71,w6,w5,w27],[w91,w71,w6,w5,w27],[w24,w4,w21,w14,w5],[w23,w24,w4,w21,w5],[w21,w6,w199,w5,w27],[w200,w21,w6,w5,w27],[w26,w4,w21,w5,w27],[w18,w4,w21,w6,w27],[w4,w194,w6,w5,w195],[w201,w21,w6,w5,w27],[w202,w21,w6,w5,w27],[w4,w21,w34,w5,w27],[w4,w21,w6,w57,w27],[w196,w197,w4,w6,w5],[w69,w4,w21,w5,w27],[w69,w4,w5,w27],[w4,w21,w90,w154,w27],[w21,w6,w20,w5,w27],[w48,w21,w6,w5,w27],[w4,w21,w6,w79,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 47 [13101451603825367547,13565006051217678,10588089099874910301,4024335226041773120,575453331663439]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := [[w23,w4,w21,w14,w5],[w21,w14,w6,w20,w5],[w48,w21,w14,w6,w5],[w4,w14,w87,w6,w5],[w4,w21,w14,w6,w79],[w18,w4,w21,w14,w6],[w4,w21,w6,w16,w27],[w23,w4,w89,w6,w5],[w23,w4,w21,w6,w16],[w23,w4,w21,w6,w57],[w203,w4,w6,w5,w27],[w83,w21,w6,w5,w27],[w204,w21,w6,w5,w27],[w4,w6,w205,w5,w27],[w206,w6,w90,w5,w27],[w99,w206,w6,w5,w27],[w207,w6,w90,w5,w27],[w99,w207,w6,w5,w27],[w208,w4,w6,w5,w27],[w4,w6,w5,w209,w27],[w99,w24,w51,w4,w27],[w24,w6,w20,w5,w27],[w24,w48,w6,w5,w27],[w24,w18,w4,w6,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 49 [11022114944620221170,1317132156491972143,15200443666247069454,3365052806881933327,15162231610113574235,2520]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := [[w23,w24,w4,w14,w5],[w4,w14,w34,w6,w5],[w24,w14,w6,w20,w5],[w24,w48,w14,w6,w5],[w24,w4,w14,w6,w79],[w24,w18,w4,w14,w6],[w24,w4,w6,w57,w27],[w23,w26,w4,w6,w5],[w23,w24,w4,w6,w16],[w23,w24,w4,w6,w57],[w26,w51,w4,w5,w27],[w51,w4,w6,w90,w78],[w51,w4,w34,w5,w27],[w51,w83,w6,w5,w27],[w51,w204,w6,w5,w27],[w23,w6,w20,w5],[w99,w6,w20,w5],[w23,w48,w6,w5],[w23,w4,w6,w5,w79],[w18,w4,w6,w5,w78],[w23,w18,w4,w6,w5],[w4,w14,w6,w5,w16],[w4,w14,w6,w57,w5],[w48,w6,w20,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 77 [15784882311891094850,4752125696396030248,3292794659793538849,8851464978602625038,5447423059641967163,17395044988577714061,8225405603347165906,425487]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := [[w18,w4,w6,w20,w5],[w4,w14,w6,w82,w5],[w81,w4,w14,w6,w5],[w18,w6,w20,w5],[w14,w44,w6,w20,w5],[w14,w6,w82,w20,w5],[w81,w14,w6,w20,w5],[w4,w14,w6,w5,w210],[w4,w14,w6,w80,w5],[w48,w14,w119,w6,w5],[w48,w14,w6,w5,w210],[w48,w14,w6,w80,w5],[w18,w4,w6,w5,w79],[w91,w4,w6,w57,w5],[w23,w83,w6,w5],[w23,w204,w6,w5],[w4,w93,w6,w57,w5],[w23,w211,w4,w6,w5],[w23,w84,w4,w6,w5],[w23,w4,w6,w5,w212],[w23,w213,w4,w6,w5],[w4,w6,w57,w5,w16],[w23,w77,w6,w5,w16],[w23,w77,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 78 [17363385573492854647,18090927757765094763,3099029763210166017,1391373776501695039,16209778044014308879,9804888009220366098,1460284775718227746,11599469284339470895,3887]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := [[w23,w85,w6,w5,w16],[w23,w85,w6,w5],[w26,w4,w6,w5,w78],[w4,w87,w6,w90,w5],[w47,w4,w6,w5],[w87,w6,w214,w5,w27],[w215,w87,w6,w5,w27],[w91,w4,w34,w6,w5],[w99,w83,w6,w5],[w99,w4,w89,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 39 [17349142011401583037,888685911531143104,13579315410374369229,12835856365339333151,104844627]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_4 : List (List Nat) := ((((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ s6_d_4_3)) ++ ((s6_d_4_4 ++ s6_d_4_5) ++ (s6_d_4_6 ++ (s6_d_4_7 ++ s6_d_4_8)))) ++ (((s6_d_4_9 ++ s6_d_4_10) ++ (s6_d_4_11 ++ s6_d_4_12)) ++ ((s6_d_4_13 ++ s6_d_4_14) ++ (s6_d_4_15 ++ (s6_d_4_16 ++ s6_d_4_17)))))
set_option maxRecDepth 16384 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 s6_l_4_3)) (LevelN_append (LevelN_append s6_l_4_4 s6_l_4_5) (LevelN_append s6_l_4_6 (LevelN_append s6_l_4_7 s6_l_4_8)))) (LevelN_append (LevelN_append (LevelN_append s6_l_4_9 s6_l_4_10) (LevelN_append s6_l_4_11 s6_l_4_12)) (LevelN_append (LevelN_append s6_l_4_13 s6_l_4_14) (LevelN_append s6_l_4_15 (LevelN_append s6_l_4_16 s6_l_4_17)))))
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 418 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w4,w6,w5,w22,w27],[w25,w4,w6,w5,w27],[w12,w0,w6,w5,w27],[w0,w4,w21,w6,w5,w27],[w24,w0,w4,w6,w5,w27],[w0,w4,w14,w6,w5,w27],[w0,w4,w14,w6,w5],[w23,w0,w4,w6,w5,w27],[w23,w0,w4,w6,w5],[w0,w4,w6,w90,w5,w27],[w0,w4,w6,w5,w27,w78],[w99,w0,w4,w6,w5,w27],[w91,w0,w4,w6,w5,w27],[w2,w6,w9,w5,w27],[w98,w6,w9,w5,w27],[w4,w6,w10,w5,w27],[w4,w6,w10,w27],[w104,w4,w6,w5,w27],[w104,w4,w6,w27],[w4,w6,w216,w5],[w217,w4,w6,w5],[w4,w6,w9,w90,w5,w27],[w4,w6,w9,w5,w27,w78],[w99,w4,w6,w9,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 349 [3545771428195459083,16151107129783857857,15258198029149344049,1666054012119539421,3525012312850370051,3473127202340215856,4909771321854647632,8170177001691025458,6662545785055270700,2612654046054891996,1017190234196526300,2213942399940147480,2594351295672287503,17300792386448002753,14196193344943817792,2263906584523447044,16428218790667034123,13019909821484256001,1383204198173974326,14708543335954440963,2536618409581474623,1433267557249438276,17861623839184635363,72954885499277299,2251256530995393296,1366031124153773919,16367738276542620405,2180834164379647506,3625171866410161635,17592715941176614685,5706980121734497074,4536287884211]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w91,w4,w6,w9,w5,w27],[w4,w6,w5,w8,w27],[w4,w6,w111,w5,w27],[w4,w6,w5,w218],[w4,w6,w219,w5],[w3,w6,w5,w112,w27],[w3,w6,w5,w27,w36],[w3,w4,w6,w90,w5,w27],[w3,w4,w6,w5,w27,w78],[w99,w3,w4,w6,w5,w27],[w91,w3,w4,w6,w5,w27],[w4,w6,w5,w117,w27],[w4,w118,w6,w5,w27],[w39,w1,w6,w5,w27],[w39,w4,w21,w6,w5,w27],[w24,w39,w4,w6,w5,w27],[w39,w4,w14,w6,w5,w27],[w39,w4,w14,w6,w5],[w23,w39,w4,w6,w5,w27],[w23,w39,w4,w6,w5],[w39,w4,w6,w90,w5,w27],[w39,w4,w6,w5,w27,w78],[w99,w39,w4,w6,w5,w27],[w91,w39,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 315 [16159582038791500291,163290675479252499,3386795923858321409,163290678937334021,1504241721029419422,8210912107659649662,3511734588964801280,3522574680280027888,2337633053095214141,17311876974984889124,217460241916167026,12908445740500565028,404213666766971729,6062499557762461953,2535545285715886660,237974977503097412,3459113828698032959,11241833473649479517,17655007754031478799,2612654048519196594,5719961074960264451,9579404249837031270,4756698424146990806,1646716034726784292,12745614486417184782,15200567118651585423,17528822225276826416,209605]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w40,w4,w6,w5,w27],[w1,w6,w5,w112,w27],[w1,w6,w5,w27,w36],[w1,w4,w21,w6,w5,w27],[w1,w4,w21,w6,w27],[w1,w4,w6,w5,w154,w27],[w24,w1,w4,w6,w5,w27],[w24,w1,w4,w6,w27],[w51,w1,w4,w6,w5,w27],[w1,w4,w14,w6,w5,w27],[w1,w4,w14,w6,w5],[w1,w4,w6,w5,w27,w153],[w23,w1,w4,w6,w5,w27],[w23,w1,w4,w6,w5],[w126,w1,w4,w6,w5,w27],[w1,w4,w6,w90,w5,w27],[w1,w4,w6,w5,w27,w78],[w99,w1,w4,w6,w5,w27],[w91,w1,w4,w6,w5,w27],[w4,w21,w6,w5,w112,w27],[w51,w4,w6,w5,w112,w27],[w4,w43,w6,w5,w27],[w4,w14,w6,w5,w112,w27],[w4,w14,w6,w5,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 337 [11596771532148388832,13551316963894861197,16210092164060819456,15795553189587054835,4549747238724894763,6042631357154922995,12470189882988310752,17555279438006168076,15614202163890895443,6905699051430158844,6393579904137491966,17946715946662019923,217070013588146995,2366906093043431674,3600366150439152337,11344815363233215095,1110224681051777807,17298525166798763647,4656450671324639480,11476051037631292160,17370640443432999233,2447864862705551602,8014701101144014959,4540512638714573172,3483235470619900881,241495015319405315,3505324420577322741,792883164082534255,5035629896315107,8789741860614718497,8046229605408438431,12735176314137616155,17465667574085652320,7428148926108823481]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w4,w6,w5,w112,w27,w153],[w23,w4,w6,w5,w112,w27],[w23,w4,w6,w5,w112],[w126,w4,w6,w5,w112,w27],[w4,w6,w90,w5,w112,w27],[w99,w4,w6,w5,w112,w27],[w4,w146,w6,w5,w27],[w4,w6,w5,w31],[w4,w6,w5,w149],[w2,w12,w6,w5,w27],[w2,w4,w21,w6,w5,w27],[w2,w4,w21,w6,w27],[w2,w24,w4,w6,w27],[w2,w51,w4,w6,w5,w27],[w2,w4,w14,w6,w5,w27],[w2,w4,w14,w6,w5],[w2,w4,w6,w5,w27,w153],[w23,w2,w4,w6,w5,w27],[w23,w2,w4,w6,w5],[w2,w126,w4,w6,w5,w27],[w2,w4,w6,w90,w5,w27],[w99,w2,w4,w6,w5,w27],[w55,w4,w6,w5,w27],[w98,w12,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 322 [3696733259471862943,15706343567448187103,1005574826064045087,9939980947737479963,11484936472429629825,162603630899314457,32634467641065904,2612843432574391089,6776544150426988373,17647061942551840175,573469460556801146,17294934187749077474,223772997153992819,17795603903208740080,17557865454421826051,2878221642628310004,3683470698209284883,7633987322621573717,842079646865948271,9507154081589477599,2483713264336204407,8582591707172499735,4638452501643612006,18082116571621163266,10430134698041803524,10917844009196536255,17909005614901563662,2598625295153135588,2597157670552550389,3622055257752744709,9189585691249835806,24416867699346425,1612430094382259]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[w12,w4,w21,w6,w5,w27],[w12,w4,w6,w5,w154,w27],[w24,w12,w4,w6,w5,w27],[w51,w12,w4,w6,w5,w27],[w12,w4,w14,w6,w5,w27],[w12,w4,w14,w6,w5],[w12,w4,w6,w5,w27,w153],[w23,w12,w4,w6,w5,w27],[w23,w12,w4,w6,w5],[w126,w12,w4,w6,w5,w27],[w12,w4,w6,w90,w5,w27],[w12,w4,w6,w5,w27,w78],[w99,w12,w4,w6,w5,w27],[w91,w12,w4,w6,w5,w27],[w120,w4,w6,w5,w27],[w4,w6,w5,w161,w27],[w162,w4,w6,w5,w27],[w220,w4,w21,w6,w5,w27],[w220,w4,w6,w5,w154,w27],[w24,w220,w4,w6,w5,w27],[w51,w220,w4,w6,w5,w27],[w23,w220,w4,w6,w5],[w4,w21,w6,w5,w27,w36],[w4,w6,w5,w154,w27,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 258 [6868535040090899203,450280768897413903,1711306217885808819,3622057619409024639,10236104050734694240,6690086760161023526,1407358984655270374,5467615380055657971,4910259611049390851,13280799600790166402,1290536357380898693,2201901251926947854,217122979669032527,3674990302803460900,6881304531678114368,16154719525613276661,1521301047195012641,17428985684399545330,225795737691034103,17356593888707478030,716317536144031496,2013354226133959715,9012023972483711552,17591692380538592242,14928571971427840776,337619291742979]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := [[w24,w4,w6,w5,w27,w36],[w51,w4,w6,w5,w27,w36],[w4,w14,w6,w5,w36],[w4,w44,w6,w5,w27],[w4,w6,w90,w5,w36],[w4,w6,w169,w5,w27],[w60,w4,w6,w5,w27],[w4,w119,w6,w5,w27],[w4,w6,w5,w32,w27],[w4,w6,w178,w5,w27],[w98,w4,w21,w6,w5,w27],[w98,w4,w6,w5,w154,w27],[w98,w24,w4,w6,w5,w27],[w98,w51,w4,w6,w5,w27],[w98,w4,w14,w6,w5],[w62,w4,w6,w5,w27],[w4,w6,w5,w63,w27],[w187,w4,w6,w5,w27],[w192,w4,w21,w6,w5,w27],[w192,w4,w6,w5,w154,w27],[w24,w192,w4,w6,w5,w27],[w51,w192,w4,w6,w5,w27],[w23,w192,w4,w6,w5],[w99,w192,w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 416 [17527763587755746307,134882667371245597,17489168410575117812,12981065033836275217,9231803396990637084,4896304628581273136,2069687562469438179,5527326175442043905,2314917945639296798,135020156486327229,10308229581227835978,3467194259487186704,3477940006059180511,4770385257332802846,4391259595447881952,337772052234640885,5544459370477144878,17380570853141503829,945275164883353885,16078165084200784608,4899991238126932753,5845093204241687346,9303864061351501297,653548630328942596,2158632824513508559,17312453386115747937,10016868816502436125,2157806821220359664,5386608774400454769,3617015100143309279,17523562243084482379,1259899785811285340,16285612183878835760,3472331465607489472,17443869767891034591,5908760441897828893,5917150561404399618,17735702139902238771,2158106588684120605,7070073217336800146,2158090572750995971,2609187400836067490,2158194119430774257,2158387505419006402,2603607421432775378,3324183465985319391,2547483878414]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := [[w193,w4,w21,w6,w5,w27],[w4,w21,w6,w15,w5,w27],[w21,w6,w15,w5,w27],[w6,w15,w5,w27],[w71,w4,w21,w6,w5,w27],[w71,w21,w6,w5,w27],[w71,w6,w5,w27],[w198,w4,w21,w6,w5,w27],[w24,w4,w21,w6,w5,w27],[w24,w4,w21,w5,w27],[w24,w4,w6,w5,w27],[w4,w194,w21,w6,w5,w27],[w4,w21,w6,w5,w27,w195],[w196,w4,w21,w6,w5,w27],[w197,w4,w21,w6,w5,w27],[w4,w21,w5,w154,w27],[w4,w21,w14,w6,w5,w27],[w4,w21,w14,w6,w5],[w23,w4,w21,w6,w5,w27],[w23,w4,w21,w6,w5],[w4,w21,w6,w90,w5,w27],[w4,w21,w6,w5,w27,w78],[w99,w4,w21,w6,w5,w27],[w91,w4,w21,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 296 [17294699926937088399,1221871050704225053,793353821770181882,3593682415781011211,7852080784360021494,3593770376795119371,13244817368324240635,2157433342928297456,4746651279852429299,4908346633145818609,10305997224728721939,11761417125732031986,14955602523908742650,18249113198490923449,368716548260488221,167159942979107023,5899464397762432958,2158721615071092211,16106312590428150629,17689861776820009297,1859842547604386688,7850073291589050126,1014720796025735375,15356697354020004930,5494918499727725023,3593627731914193615,2157859060086742517,16131045931916320550,17610796330515297841,17753716600132825885,2167673225480209181,17073524839716184543,2158158668202111253,17457115731775840166,2159041023208048157,2157595716823932819,1643640003279844933,16223639612434776013,1329088655430600176,17542047369901793038,2612744321152180188,2157582603352228959,16114756845174906711,17898745220646801473,17381065385992945441,1315404203301999645,9592089146112670415,18216798883159334722,9736204366164997149,17600594727596028383,88253725]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := [[w206,w6,w5,w27],[w207,w6,w5,w27],[w4,w6,w90,w5,w154,w27],[w99,w4,w6,w5,w154,w27],[w4,w6,w5,w128],[w129,w4,w6,w5],[w24,w4,w221,w6,w5,w27],[w24,w7,w4,w6,w5,w27],[w4,w21,w6,w5,w27],[w24,w4,w6,w5,w27,w222],[w24,w4,w6,w5,w223,w27],[w24,w51,w4,w5,w27],[w24,w4,w14,w6,w5,w27],[w24,w4,w14,w6,w5],[w23,w24,w4,w6,w5,w27],[w23,w24,w4,w6,w5],[w24,w4,w6,w90,w5,w27],[w99,w24,w4,w6,w5,w27],[w4,w6,w5,w56],[w4,w6,w41,w5],[w51,w4,w6,w90,w5,w27],[w51,w4,w6,w5,w27,w78],[w99,w51,w4,w6,w5,w27],[w91,w51,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 234 [8205377590733445600,16095145847999292252,14976472051628334705,16071128204717792766,15416350676927511665,16437619537776033621,17680673769856974353,13043296111518933431,11745826547162088728,5828028531688399194,5828086855955194916,16079049293129643281,6865770570972000897,16223639625320064631,18171769967542279664,16111660589820960692,16091997264970906241,5287022961210174337,11421656249296582130,500199660371442056,4758085931019661663,13326681248910766559,5179454360361039983,12652577895296917790,2603433657370770427,2157858166735904241,2157527828606612903,10511251026035549209,607722994]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := [[w6,w20,w5,w27],[w48,w6,w5,w27],[w4,w6,w5,w79,w27],[w18,w4,w6,w5,w27],[w23,w4,w14,w6,w5],[w23,w4,w14,w5],[w4,w14,w6,w5,w78],[w99,w4,w14,w6,w5],[w4,w14,w6,w20,w5],[w14,w6,w20,w5],[w48,w4,w14,w6,w5],[w48,w14,w6,w5],[w23,w4,w6,w5],[w4,w14,w6,w5,w79],[w18,w4,w14,w6,w5],[w4,w6,w132,w5,w27],[w133,w4,w6,w5,w27],[w4,w6,w5,w16,w27],[w4,w6,w57,w5,w27],[w23,w4,w6,w90,w5],[w23,w91,w4,w6,w5],[w23,w4,w93,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 456 [12862807389310415331,2172955091435200034,5455580966240489951,2779247765622063583,1446882955718832174,5913545525096422898,2157543359391150098,13615050305209164425,10511165761796735455,16089833006894039592,2157950525699009425,2851305396912374377,2180153373745582559,17590833593072894177,17456625362789875587,7215351635026020637,17454582739475113076,10314947549703854365,17732626828568829732,2070971791264196314,2481362308523220756,2158035974391894495,16581676268184002314,17738023010650152747,17846658400174619165,5256371854284114461,9186339906743744290,11664169889854073133,17449374737403862902,16090224702183860509,16221474518332651649,17467043076011235473,16093879732237662493,2455611197141938545,2487659438023865959,16072819999738008031,16079853920399075729,9084744678598969985,4910015422574896194,5804002217708304114,1302194990804709424,4694173876358910431,16089602073678774801,18123012515546869025,11664057039526869277,4766105460613964842,4909369931710604370,11664184679528874210,2764947579620790827,4961310874997653988,2157806396944974351,38556006634]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := [[w23,w121,w4,w6,w5],[w4,w14,w6,w5],[w23,w4,w6,w5,w16],[w23,w4,w6,w57,w5],[w4,w6,w5,w135,w27],[w4,w136,w6,w5,w27],[w26,w4,w6,w5,w27],[w4,w6,w90,w5,w78],[w4,w87,w6,w5,w27],[w4,w34,w6,w5,w27],[w99,w91,w4,w6,w5],[w83,w6,w5,w27],[w204,w6,w5,w27],[w4,w89,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 275 [10939545055020745860,18036795225788166623,1303359373652666841,17358184809907491298,2159946606385362024,17704177391899893563,6906302968587315997,2158435479048163862,10993537829839631545,2157670559586974200,217643878449274727,13782970903889608211,229721093540298259,13984123180856448034,2160266754899534590,17472592107048854264,2158766964948550998,12817035916974612233,12816967097996476969,6850574561322779403,17430150969945899285,5633795270358895389,1262681425984758239,5214914510104498404,17625714493150584622,16346692204953258781,18006330771021438448,16077325729671776029,18005441552204049313,16077326829183407901,1459485344606858401,6849453117686542626,3944608294]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_5 : List (List Nat) := (((s6_d_5_0 ++ s6_d_5_1) ++ (s6_d_5_2 ++ (s6_d_5_3 ++ s6_d_5_4))) ++ ((s6_d_5_5 ++ s6_d_5_6) ++ (s6_d_5_7 ++ (s6_d_5_8 ++ s6_d_5_9))))
set_option maxRecDepth 16384 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) (LevelN_append s6_l_5_2 (LevelN_append s6_l_5_3 s6_l_5_4))) (LevelN_append (LevelN_append s6_l_5_5 s6_l_5_6) (LevelN_append s6_l_5_7 (LevelN_append s6_l_5_8 s6_l_5_9))))
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 228 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w0,w4,w6,w5,w27],[w4,w6,w9,w5,w27],[w3,w4,w6,w5,w27],[w39,w4,w6,w5,w27],[w1,w4,w6,w5,w27],[w4,w6,w5,w112,w27],[w2,w4,w6,w5,w27],[w12,w4,w6,w5,w27],[w220,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 367 [16153301364164801248,16193657835716927552,1152111017723698369,4519773519957008,1081761347209986787,16414455380598382641,2175818208198296049,4681706285806359028,12966110313335239392,16195491945850552800,16216900213925478419,64143248611856887,16421233527626982158,4539910118411658048,1355870404589334591,3391543684082299215,16146495667205776626,148060295976203504,5833252529064853294,3418502662487994592,17997878978503734006,5581362019664801636,16357149644259328816,9580160215728456450,10735111310791086819,3617997942300926077,949993444896617486,16353166223342690352,11597297656310819840,1149256899688748429,2260542996955988988,3521836833926538064,14359325540496398,17520111077442912307,15366014460639649587,17725710555940856316,500145934617082511,216393719001706720,18342934772400915070,3173862466070]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w4,w6,w5,w27,w36],[w98,w4,w6,w5,w27],[w192,w4,w6,w5,w27],[w4,w21,w6,w5,w27],[w4,w6,w5,w154,w27],[w24,w4,w6,w5,w27],[w51,w4,w6,w5,w27],[w4,w14,w6,w5,w27],[w4,w14,w6,w5],[w4,w6,w5,w27,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 420 [229741919587861296,717038978756444192,3719746854059975071,3850351243284128046,463604685946003246,13518079086927630,8570981220213457167,1030039167835764847,4007937798042698786,224627610158145294,18059188228841472771,16341858678975786817,17571340240490256114,3102399717317779433,3388097925524156591,15632908609056527317,18180877740972372591,6553945761962320170,14192883011800951540,1778649113646575377,17429481386135584079,1374019068308182368,9724238280735527696,17377979059823252511,2169238727154857221,3835871571731397364,1016880876375443519,4336314728436522789,4583913879273155857,8357677702565587188,2283105103099337807,1525582588131668159,2169801732858778384,3395174804857371636,8005695274853699831,7490579004477520378,13772887448034473855,1509020142854414372,3022163894102636591,16315398929638405874,16228705292582496240,17357455240962634272,16203806258829456055,2238831249607074806,5905696799211885311,1005057041789090111,15370554766855729086,85851123147981046,13768141936011764017,3798899005271576]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_2 : List (List Nat) := [[w23,w4,w6,w5,w27],[w23,w4,w6,w5],[w126,w4,w6,w5,w27],[w4,w6,w90,w5,w27],[w4,w6,w5,w27,w78],[w99,w4,w6,w5,w27],[w91,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_2 : LevelN true s6_T 6 s6_d_6_2 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 279 [16072855459609195524,1296207775789895392,10313840198584746031,1206701366193561167,16713458419858821618,17356678897059439076,17643965122051265011,17748425483056279309,1278767960772382612,16279373425773981953,17429436273437642224,9084291332101340578,2315465737390834402,6913300647386488867,11461082793942381102,16314277001571421970,16355932425779603441,12894456386130244082,4630615495222976341,1030056747401078003,13772304809085427522,4846788122696107055,16433107889968713280,13112035920336963008,12670580744715300895,16485411626720105977,3611924340150636064,2381879525415002575,4683375148330635041,2173918472923446815,16337918028730949455,134387]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ (s6_d_6_1 ++ s6_d_6_2))
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 (LevelN_append s6_l_6_1 s6_l_6_2))
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 26 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 26) (nx := s6_x_6) (decHints s6_P 26 [18297524114278788124,1111521990335053839,10516485107294715329,2849113679007724]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 263722983584493224
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,8,[0,3,1,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,8,[0,3,1,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,7,9,10,11,13,14,15,19,21,23,24,25],[0,1,2,4,6,8,12,16,17,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,128,512,1024,2048,8192,16384,32768,524288,2097152,8388608,16777216,33554432]
def s7_QM : List Nat := [1,2,4,16,64,256,4096,65536,131072,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_8 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [110560]) s7_cfg (LevelN_nil true s7_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 254680462516604552
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,8,[0,3,1,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,8,[0,3,1,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,7,9,10,11,14,15,19,23,24,25],[0,1,2,4,5,6,8,12,13,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,128,512,1024,2048,16384,32768,524288,8388608,16777216,33554432]
def s8_QM : List Nat := [1,2,4,16,32,64,256,4096,8192,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_8 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [118752]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 1076640549218352864
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,8,[0,2,3,4],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,8,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,10,11,12,13,14,15,20,21,22,23,25,26,27],[0,1,2,3,4,8,16,17,18,19,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s9_QM : List Nat := [1,2,4,8,16,256,65536,131072,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_8 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [122848]) s9_cfg (LevelN_nil true s9_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 12171163710188464360
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6,7,11,13,15],[0,1,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 16927037485566454504
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [992]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 17215272259831787240
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,256,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [736]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12306273760625339080
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16918030148870662856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 17220338886723170042
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s15_QM : List Nat := [1,4,256,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12442509728149187756
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128]
def s16_QM : List Nat := [1,2,16,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 17215850602948132072
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[1,2,0,3],false),(93823560602965,4,[1,2,3],false),(1095216660735,4,[0,1,2],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(3674993371882992384,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,4,8,9,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s17_QM : List Nat := [1,2,4,16,256,512,65536,262144,1048576,16777216,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 9 9 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,2,0,1,5,4,7,8,6,9,10,11,12,13,14,15],[16,20,21,24,29,19,22,25,27,28,35,36,17,18,23,26],[31,32,33,34,55,30,37,38,39,40,41,42,48,50,51,58],[61,62,65,66,72,73,82,43,44,45,46,47,49,52,53,54],[56,57,59,60,63,64,67,68,69,70,71,74,75,76,77,78],[79,80,81,83,84,85,86,87]]
def s17_d_4_0 : List (List Nat) := [[w9,w112,w154,w27,w224],[w9,w5,w112,w27,w225],[w9,w5,w154,w36,w224],[w9,w5,w36,w225],[w4,w9,w5,w27,w226],[w227,w9,w5,w27,w225],[w228,w4,w6,w5,w27],[w229,w4,w6,w5,w27],[w4,w6,w5,w230,w27],[w4,w6,w231,w5,w27],[w4,w6,w5,w170,w224],[w227,w6,w5,w36,w225],[w232,w60,w4,w6,w5],[w232,w233,w6,w5,w36],[w4,w6,w188,w5,w224],[w192,w6,w15,w5,w224],[w192,w4,w6,w5,w234],[w189,w4,w6,w5,w224],[w192,w4,w6,w5,w226],[w235,w6,w15,w5,w224],[w6,w15,w27,w224,w236],[w237,w4,w6,w5,w224],[w4,w6,w195,w224,w236],[w4,w238,w6,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 6 [59136]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w239,w6,w5,w27,w224],[w240,w4,w6,w5,w27],[w241,w4,w5,w27,w225],[w4,w242,w5,w27,w225],[w239,w6,w5,w27,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 29 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w6,w9,w5,w112,w27,w224],[w6,w9,w5,w36,w224],[w4,w9,w5,w154,w27,w224],[w24,w4,w9,w5,w27,w224],[w4,w6,w9,w5,w27,w225],[w4,w9,w5,w27,w225],[w4,w6,w5,w243,w27,w224],[w104,w4,w6,w5,w27,w224],[w4,w6,w5,w117,w27,w224],[w4,w6,w5,w27,w244],[w39,w4,w5,w154,w27,w224],[w39,w4,w5,w27,w225],[w4,w6,w112,w154,w27,w224],[w51,w4,w6,w112,w27,w224],[w245,w4,w6,w5,w27,w224],[w4,w6,w5,w112,w27,w225],[w246,w4,w6,w5,w112,w27],[w246,w4,w6,w5,w27],[w4,w6,w11,w5,w27,w224],[w12,w4,w6,w154,w27,w224],[w12,w4,w6,w5,w27,w225],[w60,w4,w6,w5,w27,w224],[w232,w4,w6,w5,w27],[w4,w6,w5,w154,w36,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 29) (nx := s17_x_4) (decHints s17_P 77 [3459239633583482025,4644463224750018051,1599080993088303114,12765785213758366539,2751705637629664421,7687844014986393349]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w51,w4,w6,w5,w36,w224],[w4,w6,w5,w36,w225],[w4,w6,w169,w5,w36,w224],[w60,w4,w6,w5,w36,w224],[w232,w4,w6,w5,w36],[w192,w4,w21,w6,w5,w224],[w192,w4,w6,w5,w154,w224],[w24,w192,w4,w6,w5,w224],[w51,w192,w4,w6,w5,w224],[w192,w4,w6,w5,w225],[w4,w6,w15,w5,w27,w224],[w6,w15,w5,w27,w224],[w4,w6,w5,w195,w224],[w4,w6,w5,w27,w224,w234],[w4,w6,w5,w27,w234],[w4,w21,w6,w27,w224,w236],[w207,w4,w6,w5,w27,w224],[w4,w6,w5,w154,w27,w225],[w247,w4,w6,w5,w154,w27],[w4,w6,w5,w128,w154,w224],[w129,w4,w6,w5,w154,w224],[w129,w4,w6,w5,w224],[w4,w6,w5,w27,w224,w248],[w249,w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 29) (nx := s17_x_4) (decHints s17_P 84 [7453464737639046000,7382807645304961915,15802058841655557243,8206829790778548304,13224189068732570603,7445705152378024220,1750158220879555]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w4,w221,w6,w5,w27,w224],[w4,w6,w5,w154,w27,w224],[w4,w6,w5,w27,w224,w226],[w4,w6,w5,w27,w226],[w24,w4,w6,w27,w224,w236],[w250,w24,w4,w6,w27,w224],[w4,w251,w6,w5,w27,w224],[w4,w6,w5,w27,w224,w252],[w51,w4,w6,w5,w27,w225],[w51,w247,w4,w6,w5,w27],[w253,w4,w6,w5,w27,w224],[w133,w4,w6,w5,w27,w224],[w4,w93,w6,w5,w27,w224],[w4,w6,w5,w16,w27,w224],[w4,w6,w5,w27,w254],[w4,w6,w5,w27,w225,w236],[w250,w4,w6,w5,w27,w225],[w255,w4,w6,w5,w27,w224],[w4,w6,w5,w27,w225,w256],[w227,w4,w6,w5,w27,w225],[w4,w6,w257,w5,w27,w225],[w4,w6,w5,w27,w225,w248],[w258,w4,w6,w5,w27,w225],[w255,w4,w6,w5,w27,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 29) (nx := s17_x_4) (decHints s17_P 37 [7101101417619961399,19153834829243942,897900485694370737]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w4,w6,w5,w259,w27,w224],[w4,w6,w5,w27,w225],[w260,w4,w6,w5,w27,w224],[w4,w261,w6,w5,w27,w224],[w4,w6,w5,w27,w262],[w241,w4,w6,w5,w27,w224],[w4,w6,w242,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 29) (nx := s17_x_4) (decHints s17_P 25 [9761083123480728032,24399919952149]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := ((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ s17_d_5_3))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 s17_l_5_3))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 79 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w4,w6,w9,w5,w27,w224],[w39,w4,w6,w5,w27,w224],[w4,w6,w5,w112,w27,w224],[w12,w4,w6,w5,w27,w224],[w4,w6,w5,w27,w36,w224],[w4,w6,w5,w36,w224],[w192,w4,w6,w5,w224],[w4,w21,w6,w5,w27,w224],[w4,w6,w5,w154,w27,w224],[w24,w4,w6,w5,w27,w224],[w51,w4,w6,w5,w27,w224],[w4,w6,w5,w27,w153,w224],[w23,w4,w6,w5,w27,w224],[w4,w6,w5,w27,w224,w225],[w4,w6,w5,w27,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 79) (nx := s17_x_5) (decHints s17_P 462 [801124453525373154,4060922502194408219,9519555052851696486,2603379663598335075,9359201334030805790,10032969612904833666,914249430653207072,4063128985129877836,16184686580546539521,4856622175638184560,2498519792197072710,11682720089233163011,7456965680137647842,55854850860908662,14744268285581245534,14782186223392582876,4864139164333125076,4900197680899444438,8911228939882759185,5210038876422583019,3684216573915222248,1517603205955334390,1388855606875807986,14357951787700285684,9876155207678168654,1774683477669858690,8707666209631881403,8134419272897536872,2401848224463094629,1389446312502643983,4842551991393521492,144695735013824053,17914336000440407057,12875863160784244993,632484926520210435,15288949010922930389,17518817235753584471,129147015077697]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w263,w4,w6,w5,w27,w224],[w247,w4,w6,w5,w27],[w4,w6,w5,w27,w78,w224],[w99,w4,w6,w5,w27,w224],[w4,w6,w5,w27,w224,w236],[w250,w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 79) (nx := s17_x_5) (decHints s17_P 158 [3842560532038098946,16266260869424397588,2550697158866419209,3852625261551427366,2401847245844571011,6346560561525983519,3852328599463221791,15118619275960865592,9301440795343329749,17591062898981163489,1288056110733936833,307954820410752]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (s17_d_6_0 ++ s17_d_6_1)
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append s17_l_6_0 s17_l_6_1)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 21 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 21) (nx := s17_x_6) (decHints s17_P 44 [2572314166764413586,4229656054878708915,4373429806106377067,87030313537231692]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 1880844493789993498
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16]
def s18_QM : List Nat := [1,4,32,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_1 : List (List Nat) := [[w4,w118],[w15,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 2 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w4,w9,w5],[w39,w4,w5],[w4,w21,w5],[w51,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 2) (nx := s18_x_1) (decHints s18_P 2 [16]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 2170205185142300190
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16]
def s19_QM : List Nat := [1,32,64,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,1,2,5]]
def s19_d_1 : List (List Nat) := [[w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 1 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w4,w9,w5],[w9,w5],[w3,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 1) (nx := s19_x_1) (decHints s19_P 1 [0]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 3 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 5 [274960]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 7378697629483820646
def s20_R : List Nat := [0,1]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,4]
def s20_QM : List Nat := [1,8]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 3 2 2 4 5 15 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_1 : List (List Nat) := [[w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 2 := lowSearch s20_B s20_l_1 (by decide +kernel)

def s21_T : Nat := 282605188830462956
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1085102592571150095,2,[1,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,2,[1,3],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,256,512]
def s21_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s21_d_3 : List (List Nat) := [[w4,w5,w264,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [3]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w4,w6,w90,w5,w27],[w4,w6,w5,w27,w78],[w99,w4,w6,w5,w27],[w91,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 12 [88106992747266]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 17 [9084006876489581056,34660]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 4480372445276896
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,6,7,9,11,13,14,15,16,17,18,19],[0,1,2,3,4,8,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288]
def s22_QM : List Nat := [1,2,4,8,16,256,1024,4096,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [135136]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 282864673574678508
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s21_B s21_L (by decide +kernel)
def s23_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,12,16,17,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s23_QM : List Nat := [1,2,16,4096,65536,131072,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [126944]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 3082760984134691528
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,64,128,512,2048,8192]
def s24_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s24_d_3 : List (List Nat) := [[w71,w21,w6,w27],[w23,w4,w21,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w4,w21,w6,w27],[w4,w14,w6,w5,w27],[w23,w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 9 [13724886100]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 12 [135431396068235744]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 768691531462406368
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,6,7,12,13,14,15,17,19,21,23,25,27],[0,1,2,3,4,8,9,10,11,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,64,128,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s25_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 274160810678158286
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,64,128,256,512]
def s26_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 4498093480344318
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19],[0,8,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288]
def s27_QM : List Nat := [1,256,1024,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [3040]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 2233256542012841726
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s28_QM : List Nat := [1,256,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1248]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 1076376735147101936
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,512,1024,2048]
def s29_QM : List Nat := [1,2,4,8,256,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2784]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 1152376138517843966
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s30_QM : List Nat := [1,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2784]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 3083886901221665484
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,64,128,512,2048,8192]
def s31_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 283168147373949934
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s32_B s18_B s18_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,32,64,128,256,512]
def s32_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 1925881177268951738
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s33_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 182398568089780872
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s18_B s18_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,128,512]
def s34_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 8191 3 13 8192 67117057 549755813887 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2016]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 254457261656114056
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s35_B s18_B s18_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,128,256,512]
def s35_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 4095 4 12 4096 68736258049 281474976710655 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [1504]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 263464598351905704
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s36_B s19_B s19_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,32,128,256,512]
def s36_QM : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [1248]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 66127833355448042
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide +kernel)
def s37_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s37_QM : List Nat := [1,4,16,256,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := []
def s37_d_4 : List (List Nat) := [[w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 792082670686178046
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s38_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 623758066183571624
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide)) (by decide +kernel)
def s39_PM : List Nat := [8,32,128,2048]
def s39_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 4095 4 12 4096 68736258049 281474976710655 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := []
def s39_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 1080317444951510782
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s40_B s5_B s5_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s40_QM : List Nat := [1,256,4096,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T : Nat := 786453085251308266
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_Z : List SliceD := []
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := fun _ h => by cases h
def s41_C : List (Nat × List (Nat × Nat × Nat)) := []
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide)) (by decide +kernel)
def s41_PM : List Nat := [2,8,32,64,128,512,2048]
def s41_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := []
def s41_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T : Nat := 12154274953883855020
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
def s42_Z : List SliceD := []
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := fun _ h => by cases h
def s42_C : List (Nat × List (Nat × Nat × Nat)) := []
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide)) (by decide +kernel)
def s42_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s42_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := []
def s42_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 0 []) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def stop_T : Nat := 282864673570221736
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,8,24),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,1,2,3,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,5,3,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (252645135,8,[0,3,1,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (361700864190383365,8,[5,3,1,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,3,5,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,5,1,2,3],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,5,3,4,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446462598732840960,6,[0,1,2,3],false) := mkSlice (w := 48) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,5,1,2,4],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,5,3,1],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (16557098929935,5,[1,3,0,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1080880403494997760,5,[0,5,1,4],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,3,4,2],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1431655765,5,[3,1,2,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,5,[5,1,2,3],false) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (93823560602965,5,[1,3,5,2],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6124988953138320640,5,[5,1,2,4],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (65535,5,[0,1,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2459565875921944576,4,[2,3,4],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (360293467831665920,4,[5,1,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (5519032976645,4,[1,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (361695345157406720,4,[5,3,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (84215045,4,[3,1,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (723401728212336640,4,[1,3,4],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (6148820866244280320,4,[1,2,3],false) := mkSlice (w := 48) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (12297641732488560640,4,[1,2,3],false) := mkSlice (w := 49) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (858980352,4,[0,3,2],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (3855,4,[0,1,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,3,2],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (17361641481138401520,5,[0,1,5,3,4],false) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3674993371882992384,4,[0,5,4,2],false) := mkSlice (w := 8) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,5,3,4],false) := mkSlice (w := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (868082074056920076,4,[0,5,3,4],false) := mkSlice (w := 2) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (71777214294589695,4,[0,1,5,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,5,3,4],false) := mkSlice (w := 6) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (56294136361779,4,[0,3,5,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (1095216660735,4,[0,1,5,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (71776119077928960,4,[0,1,5,2],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,2,1,0],true) := mkSlice (w := 40) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (281470681743360,4,[1,0,3,2],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (56294136348672,3,[0,3,2],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (289360691352306692,3,[5,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,3,4],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,2,1],true) := mkSlice (w := 40) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[0,1,2,3,4],false),(6148914691236517205,9,[5,1,2,3,4],false),(1085102592571150095,9,[0,5,3,1,4],false),(252645135,8,[0,3,1,4],false),(361700864190383365,8,[5,3,1,4],false),(281470681808895,8,[0,1,3,5,2],false),(18446462603027742720,7,[0,5,1,2,3],false),(18446744069414584320,7,[0,1,2,3,4],false),(3689348814741910323,7,[0,5,3,4,2],false),(18446462598732840960,6,[0,1,2,3],false),(858993459,6,[0,3,4,2],false),(18374966859414961920,6,[0,5,1,2,4],false),(12297829379609722880,5,[1,2,3,4],false),(1085086035472220160,5,[0,5,3,1],false),(16557098929935,5,[1,3,0,5],false),(1080880403494997760,5,[0,5,1,4],false),(3689348813882916864,5,[0,3,4,2],false),(4278255360,5,[0,1,2,4],false),(6148914689804861440,5,[1,2,3,4],false),(2863311530,5,[1,2,3,4],false),(1431655765,5,[3,1,2,4],false),(6148820867675914240,5,[5,1,2,3],false),(93823560602965,5,[1,3,5,2],false),(6124988953138320640,5,[5,1,2,4],false),(65535,5,[0,1,3,2],false),(4294901760,5,[0,1,2,3],false),(2459565875921944576,4,[2,3,4],false),(168430090,4,[1,3,4],false),(360293467831665920,4,[5,1,4],false),(5519032976645,4,[1,3,5],false),(361695345157406720,4,[5,3,1],false),(84215045,4,[3,1,4],false),(572662306,4,[2,3,4],false),(252641280,4,[0,3,1],false),(251662080,4,[0,1,4],false),(361700864106168320,4,[1,3,4],false),(723401728212336640,4,[1,3,4],false),(1426085120,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(6148820866244280320,4,[1,2,3],false),(12297641732488560640,4,[1,2,3],false),(858980352,4,[0,3,2],false),(3855,4,[0,1,3],false),(3689292519746568192,4,[0,3,2],false),(17361641481138401520,5,[0,1,5,3,4],false),(3674993371882992384,4,[0,5,4,2],false),(5787213827046133840,4,[1,5,3,4],false),(868082074056920076,4,[0,5,3,4],false),(71777214294589695,4,[0,1,5,2],false),(13889313184910721216,4,[0,5,3,4],false),(56294136361779,4,[0,3,5,2],false),(4042322160,4,[0,1,3,4],false),(1095216660735,4,[0,1,5,2],false),(71776119077928960,4,[0,1,5,2],false),(18374966855136706560,4,[4,2,1,0],true),(281470681743360,4,[1,0,3,2],false),(56294136348672,3,[0,3,2],false),(855651072,3,[0,4,2],false),(3233857728,3,[0,3,4],false),(202116108,3,[0,3,4],false),(289360691352306692,3,[5,3,4],false),(4629771061636907072,3,[5,3,4],false),(6124988951712235520,3,[4,2,1],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(2,[(1,0,1),(3,2,3)]),(0,[(1,1,2),(3,1,3)]),(9,[(1,1,2)]),(2,[(0,2,3),(1,0,1)]),(5,[(1,1,4),(1,0,3)]),(7,[(1,1,2)]),(37,[(1,0,1)]),(2,[(1,2,3),(1,0,1)]),(3,[(1,1,2)]),(4,[(1,1,2)]),(43,[(1,1,2)]),(3,[(0,1,2),(1,4,3)]),(4,[(0,1,2),(1,4,3)]),(38,[(1,0,1)]),(39,[(1,0,1)]),(40,[(1,0,1)]),(8,[(1,0,1),(2,2,4)]),(5,[(1,1,4),(0,1,2)]),(9,[(1,1,2),(1,4,3)]),(3,[(0,1,2),(1,1,2)]),(1,[(0,1,3),(1,1,2)]),(2,[(0,2,3)]),(2,[(2,2,3),(3,5,2)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(2,[(3,2,3),(1,0,1),(2,2,3)]),(3,[(3,1,2)]),(4,[(3,1,2)]),(43,[(3,1,2)]),(9,[(1,1,2),(2,4,3)]),(3,[(2,1,2),(3,4,1)]),(4,[(2,1,2),(3,4,1)]),(4,[(3,1,2),(3,4,2)]),(3,[(3,1,2),(2,1,2)]),(4,[(3,1,2),(2,1,2)]),(10,[(2,1,3)]),(16,[(2,1,3)]),(43,[(2,1,2)]),(52,[(1,0,2)]),(52,[(1,0,2),(1,1,3)]),(16,[(3,1,3)]),(16,[(3,1,3),(2,1,3)]),(43,[(0,1,2)]),(15,[(1,0,1),(1,2,3)]),(2,[(2,2,3),(1,0,1)]),(3,[(2,1,2)]),(4,[(2,1,2)]),(9,[(1,1,2),(3,4,3)]),(3,[(3,2,3),(3,4,1)]),(4,[(3,2,3),(3,4,1)]),(15,[(3,2,3),(1,0,1)]),(2,[(3,3,4),(1,0,1)]),(2,[(3,3,4),(1,0,1),(3,2,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(0,3,4),(3,1,3)]),(2,[(0,2,3),(0,2,4)]),(3,[(0,1,2),(0,1,3)]),(4,[(0,1,2),(0,1,3)]),(8,[(0,2,4)]),(3,[(0,1,2),(3,4,3)]),(4,[(0,1,2),(3,4,3)]),(5,[(1,0,3)]),(9,[(1,1,2),(0,4,3)]),(3,[(0,1,2),(3,4,0)]),(4,[(0,1,2),(3,4,0)]),(1,[(0,3,4),(1,1,2)]),(2,[(0,2,4),(1,0,1)]),(2,[(0,2,4),(1,0,1),(2,2,3)]),(2,[(0,2,4)]),(2,[(2,2,4),(3,5,2)]),(3,[(0,1,3)]),(4,[(0,1,3)]),(5,[(1,1,4)]),(8,[(0,2,3)]),(5,[(1,1,4),(1,0,3),(3,1,2)]),(54,[(1,1,2)]),(5,[(3,1,2),(1,1,4)]),(5,[(3,1,2),(1,0,3)]),(7,[(3,1,3)]),(9,[(3,1,3)]),(53,[(1,0,2),(1,1,3)]),(37,[(3,0,2)]),(3,[(2,1,2),(3,0,2)]),(16,[(0,1,3)]),(2,[(2,2,4),(2,2,3)]),(3,[(2,1,3),(2,1,2)]),(4,[(2,1,3),(2,1,2)]),(3,[(2,1,2),(0,1,3)]),(4,[(2,1,2),(0,1,3)]),(3,[(0,1,3),(2,4,2)]),(3,[(2,1,2),(2,4,3)]),(37,[(3,1,2),(2,3,0)]),(3,[(0,0,2)]),(37,[(3,1,2),(1,3,0)]),(3,[(2,1,2),(0,0,2)]),(3,[(1,0,1),(2,4,2)]),(2,[(1,3,4),(1,0,1)]),(3,[(1,2,3),(0,4,1)]),(3,[(0,1,2),(1,2,3)]),(4,[(0,1,2),(1,2,3)]),(37,[(1,0,1),(1,0,2)]),(0,[(1,1,4)]),(1,[(1,1,4)]),(3,[(1,2,3)]),(4,[(1,2,3)]),(4,[(0,1,2),(1,1,2)]),(1,[(1,1,4),(0,5,3)]),(4,[(1,2,3),(0,4,1)]),(10,[(0,1,2)]),(5,[(1,1,4),(0,5,2)]),(3,[(1,1,2),(0,4,0)]),(3,[(1,2,3),(3,1,2)]),(4,[(1,2,3),(3,1,2)]),(10,[(0,1,3)]),(43,[(3,1,2),(2,1,2)]),(43,[(0,1,2),(1,1,2)]),(15,[(1,0,1),(2,4,2)]),(16,[(2,1,3),(0,1,3)]),(44,[(2,3,4)]),(49,[(2,2,3)]),(3,[(2,1,2),(0,1,2),(0,0,2)]),(2,[(0,2,3),(0,5,4)]),(2,[(0,2,3),(1,0,1),(3,3,4)]),(31,[(1,1,2)]),(3,[(0,1,2),(0,0,2),(1,2,3)]),(3,[(2,0,1),(0,1,2),(1,2,3)]),(3,[(0,1,2),(1,4,0)]),(4,[(0,1,2),(1,4,0)]),(3,[(0,1,2),(1,0,2)]),(3,[(2,0,1),(0,1,2),(1,0,2)]),(2,[(1,0,1),(1,5,3)]),(20,[(2,0,3),(3,1,2)]),(31,[(2,0,2)]),(3,[(0,1,2),(0,1,3),(2,1,2)]),(3,[(2,1,3),(0,1,2)]),(3,[(2,1,3),(0,1,2),(2,1,2)]),(0,[(2,3,4),(1,1,2)]),(1,[(2,3,4),(1,1,2)]),(2,[(2,2,4),(1,0,1)]),(3,[(2,1,3)]),(4,[(2,1,3)]),(3,[(0,1,2),(1,1,2),(0,2,3)]),(1,[(2,1,4),(1,1,2)]),(3,[(2,2,3)]),(4,[(2,2,3)]),(3,[(0,2,3)]),(15,[(1,2,3)]),(54,[(1,1,2),(1,0,2)]),(4,[(2,1,3),(0,1,2)]),(53,[(1,1,3)]),(3,[(1,1,2),(0,4,3)]),(4,[(1,1,2),(0,4,3)]),(3,[(1,1,2),(2,4,3)]),(4,[(1,1,2),(2,4,3)]),(3,[(1,1,2),(2,4,0)]),(4,[(1,1,2),(2,4,0)]),(2,[(3,3,4)]),(3,[(3,2,3)]),(4,[(3,2,3)]),(8,[(2,3,4)]),(3,[(3,2,3),(0,1,2)]),(4,[(3,2,3),(0,1,2)]),(3,[(0,1,2),(0,0,1)]),(3,[(0,1,2),(0,0,1),(1,2,3)]),(3,[(2,0,2),(0,1,2)]),(2,[(0,2,4),(1,5,3)]),(3,[(0,1,3),(1,4,2)]),(4,[(0,1,3),(1,4,2)]),(52,[(1,1,3)]),(2,[(0,2,4),(3,5,3)]),(5,[(1,1,4),(3,5,2)]),(2,[(0,3,4),(1,0,1),(2,2,3)]),(3,[(2,0,1),(1,4,2)]),(3,[(3,1,2),(1,4,3)]),(3,[(3,1,2),(3,4,3)]),(3,[(3,1,2),(2,1,2),(0,2,3)]),(3,[(3,1,2),(0,0,1),(1,2,3)]),(3,[(0,0,1),(1,4,2)]),(2,[(0,3,4),(1,0,1),(1,2,3)]),(3,[(0,0,2),(1,1,2)]),(15,[(1,0,1),(2,4,3)]),(15,[(1,1,3),(1,4,0)]),(31,[(3,1,2),(3,3,0)]),(3,[(0,0,2),(1,2,3)]),(3,[(0,0,2),(3,4,1)]),(3,[(2,0,2)]),(3,[(2,0,2),(1,2,3)]),(3,[(0,0,1)]),(3,[(0,0,1),(1,2,3)]),(3,[(3,2,3),(0,0,1)]),(5,[(1,0,3),(0,5,2)]),(3,[(2,0,1)]),(3,[(2,0,1),(1,2,3)]),(3,[(0,0,2),(1,0,2)]),(3,[(0,0,2),(0,1,3)]),(31,[(0,0,2)]),(3,[(0,1,3),(1,0,2)]),(3,[(2,0,1),(1,0,2)]),(37,[(1,0,2)]),(5,[(3,1,2)]),(5,[(0,1,2)]),(5,[(1,1,2),(1,0,3)]),(1,[(0,3,4),(2,5,1)]),(3,[(0,0,1),(2,1,2)]),(3,[(2,0,1),(3,2,3)]),(3,[(0,1,3),(0,0,1)]),(3,[(2,1,3),(1,4,2)]),(4,[(0,1,2),(2,4,3)]),(15,[(3,2,3)]),(26,[(2,0,1)]),(26,[(3,0,2)]),(10,[(2,2,3)]),(10,[(2,2,3),(3,4,1)]),(2,[(3,3,4),(3,2,3)]),(8,[(0,2,3),(1,5,4)]),(26,[(0,1,2)]),(5,[(1,1,4),(1,1,2)]),(26,[(0,0,1)]),(8,[(0,2,3),(2,2,4)]),(26,[(1,0,1)]),(2,[(3,2,4),(1,5,3)]),(4,[(2,2,3),(2,1,2)]),(5,[(1,1,4),(2,5,2)]),(27,[(0,0,1)]),(27,[(2,0,1)]),(28,[(1,1,2)]),(21,[(1,1,2),(0,4,3)]),(4,[(0,1,2),(2,2,3)]),(2,[(0,2,3),(0,3,4)]),(4,[(1,1,2),(2,2,3)]),(2,[(1,2,3),(0,3,4)]),(4,[(3,1,2),(2,2,3)]),(2,[(3,2,3),(0,3,4)]),(4,[(3,1,2),(2,1,2),(2,2,3)]),(26,[(3,0,1)]),(2,[(2,2,3),(0,3,4)]),(45,[(1,0,2)]),(32,[(0,1,2)]),(26,[(0,0,1),(1,0,1)]),(26,[(2,1,2)]),(62,[(1,1,2)]),(18,[(1,0,1),(0,4,2)]),(39,[(1,0,1),(0,3,2)]),(5,[(1,1,4),(1,5,2)]),(56,[(0,1,2)]),(4,[(0,1,2),(0,1,3),(2,1,2)]),(3,[(0,1,3),(1,4,0)]),(4,[(0,1,3),(1,4,0)]),(45,[(1,1,2),(1,4,0)]),(32,[(0,0,1)]),(22,[(1,0,3),(0,4,1)]),(26,[(2,0,1),(3,0,1)]),(2,[(2,2,3),(1,5,4)]),(4,[(2,1,2),(1,4,3)]),(2,[(2,2,4),(3,5,3)]),(27,[(0,1,2)]),(5,[(0,1,2),(1,5,0)]),(41,[(1,0,2)]),(49,[(0,2,3)]),(5,[(0,1,2),(1,5,4)]),(30,[(0,1,2)]),(5,[(0,1,2),(1,5,3)]),(5,[(0,1,2),(1,1,2)]),(5,[(2,1,2)]),(5,[(1,1,2),(2,5,0)]),(5,[(1,1,2)]),(5,[(1,1,2),(2,5,3)]),(5,[(2,1,2),(1,5,4)]),(5,[(2,1,2),(3,1,2)]),(49,[(3,2,3)]),(49,[(1,2,3)]),(8,[(2,0,4),(0,2,3)]),(9,[(1,2,3)]),(9,[(3,2,3)]),(2,[(2,3,4),(3,5,2)]),(0,[(3,1,4),(1,5,0)]),(1,[(3,1,4),(1,5,0)]),(2,[(1,2,4)]),(1,[(1,3,4)]),(2,[(1,2,4),(2,5,3)]),(1,[(2,3,4),(1,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,5,9,10,14,19,21,24,25,34,40,50,53,54,56,57],[1,2,6,8,12,17,18,22,27,29,33,44,49,58,59,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,32,512,1024,16384,524288,2097152,16777216,33554432,17179869184,1099511627776,1125899906842624,9007199254740992,18014398509481984,72057594037927936,144115188075855872]
def stop_QM : List Nat := [2,4,64,256,4096,131072,262144,4194304,134217728,536870912,8589934592,17592186044416,562949953421312,288230376151711744,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 343 343 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[41,16,43,28,47,15,26,10,58,9,45,17,57,68,11,13],[46,8,37,34,56,44,6,23,12,30,137,31,104,7,60,5],[29,27,211,33,20,101,64,14,50,38,21,3,75,90,124,66],[49,22,91,159,2,51,119,48,98,74,135,134,65,4,162,72],[109,99,79,93,177,0,110,118,103,73,80,138,92,1,107,171],[145,142,81,149,97,35,150,115,117,70,230,95,86,136,18,120],[84,108,102,54,87,146,169,277,148,153,161,52,284,19,279,165],[85,111,344,358,78,189,106,71,209,370,147,55,123,232,100,343],[350,355,300,208,271,210,158,261,363,176,305,348,105,121,160,63],[40,88,201,345,346,347,351,354,371,25,219,349,390,419,427,167],[168,83,352,361,362,369,384,388,404,662,129,173,228,268,131,220],[327,360,364,366,372,385,389,393,426,298,443,460,112,116,89,353],[357,368,379,381,382,392,407,415,418,421,628,659,122,714,166,132],[373,377,391,403,405,408,412,416,430,446,456,458,125,172,42,69],[356,359,367,380,383,387,406,414,425,431,432,436,449,461,501,196],[262,365,386,394,396,397,410,411,413,420,423,434,440,444,450,454],[457,459,463,464,472,475,483,511,535,813,139]]
def stop_d_2 : List (List Nat) := [[w265,w266,w267],[w268,w267,w269],[w128,w270,w271],[w267,w272,w273],[w267,w274,w275]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [136]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 5 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w267,w154,w276,w269],[w267,w277,w6,w269],[w126,w128,w278,w279],[w277,w126,w128,w278],[w277,w128,w280,w269],[w267,w281,w269],[w128,w281,w278],[w267,w282,w269],[w267,w6,w279,w269],[w267,w283,w279,w269],[w283,w128,w278,w279],[w267,w6,w284,w269],[w266,w267,w6,w269],[w267,w6,w278,w279],[w285,w267,w6,w279],[w286,w267,w6,w269],[w267,w279,w269,w287],[w288,w267,w279,w269],[w6,w128,w284,w278],[w286,w6,w128,w278],[w267,w6,w289,w269],[w267,w277,w283,w269],[w277,w283,w128,w278],[w267,w277,w269,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 19 [3529361625959169976,14966322689805890319,38582111882]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w277,w128,w278,w287],[w277,w128,w290,w269],[w277,w128,w291,w269],[w288,w267,w277,w269],[w267,w277,w6,w278],[w285,w267,w277,w6],[w277,w6,w292,w269],[w293,w294,w295,w154],[w296,w293,w294,w154],[w293,w294,w6,w297],[w293,w294,w6,w298],[w267,w299,w224,w269],[w267,w300,w301,w269],[w128,w300,w278,w225],[w302,w128,w301,w269],[w128,w300,w301,w278],[w128,w281,w278,w224],[w286,w267,w283,w269],[w266,w267,w283,w269],[w286,w267,w6,w278],[w285,w286,w267,w6],[w266,w267,w6,w278],[w285,w266,w267,w6],[w266,w286,w6,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 9 [4580439268306779131,3725]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_2 : List (List Nat) := [[w286,w267,w269,w287],[w288,w286,w267,w269],[w266,w267,w303,w269],[w266,w267,w304,w269],[w266,w267,w269,w287],[w288,w266,w267,w269],[w6,w292,w279,w269],[w6,w292,w305,w269],[w306,w6,w292,w269],[w307,w128,w225,w269],[w128,w27,w271,w269],[w288,w128,w270,w308],[w309,w310,w6,w27],[w267,w311,w225,w269],[w267,w311,w312,w269],[w286,w267,w313,w269],[w266,w267,w313,w269],[w314,w315,w154,w269],[w316,w27,w308,w269],[w267,w317,w225,w318],[w267,w4,w225,w319],[w267,w6,w320,w321],[w267,w9,w279,w269],[w9,w128,w278,w279]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 18 [6884028505945034747,18248459520407275000,35027]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_3 : List (List Nat) := [[w267,w39,w322,w318],[w267,w39,w279,w269],[w267,w6,w279,w323],[w267,w6,w322,w269],[w267,w324,w6,w269],[w267,w279,w269,w325],[w326,w267,w279,w269],[w267,w6,w327,w279],[w267,w277,w9,w269],[w277,w9,w128,w278],[w267,w277,w39,w269],[w267,w39,w328,w318],[w267,w277,w6,w323],[w267,w328,w6,w269],[w329,w267,w6,w269],[w267,w277,w269,w325],[w326,w267,w277,w269],[w267,w277,w6,w327],[w267,w6,w330,w331],[w9,w128,w332,w224],[w267,w39,w333,w331],[w267,w39,w224,w334],[w267,w6,w333,w334],[w335,w267,w6,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_3 : LevelN true stop_T 3 stop_d_3_3 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 4 [3048388]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_4 : List (List Nat) := [[w336,w267,w6,w330],[w267,w330,w301,w318],[w267,w6,w330,w321],[w267,w330,w272,w318],[w267,w6,w330,w273],[w267,w4,w301,w321],[w267,w337,w39,w318],[w267,w6,w338,w269],[w267,w339,w6,w269],[w267,w337,w6,w269],[w267,w6,w340,w269],[w286,w267,w6,w323],[w286,w267,w6,w327],[w266,w267,w6,w323],[w266,w267,w6,w327],[w267,w341,w6,w269],[w342,w267,w6,w269],[w343,w267,w6,w269],[w344,w267,w39,w318],[w344,w267,w6,w269],[w345,w267,w39,w224],[w345,w267,w6,w333],[w335,w346,w6,w224],[w267,w39,w347,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_4 : LevelN true stop_T 3 stop_d_3_4 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 10 [7142138773012397375,2217643327]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_5 : List (List Nat) := [[w267,w347,w6,w269],[w286,w267,w9,w269],[w286,w267,w39,w269],[w286,w267,w269,w325],[w326,w286,w267,w269],[w267,w348,w6,w269],[w266,w267,w349,w318],[w350,w266,w267,w4],[w266,w267,w9,w269],[w266,w267,w39,w269],[w266,w267,w269,w325],[w326,w266,w267,w269],[w336,w267,w39,w333],[w351,w267,w39,w318],[w351,w267,w6,w269],[w352,w267,w6,w269],[w336,w267,w6,w317],[w267,w317,w274,w318],[w267,w6,w317,w275],[w335,w267,w6,w319],[w267,w317,w312,w318],[w267,w6,w317,w319],[w267,w4,w312,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_5 : LevelN true stop_T 3 stop_d_3_5 := levelStep_fast (nl := 5) (nx := stop_x_2) (decHints stop_P 13 [11957312357284136184,15272477366310271583]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := ((stop_d_3_0 ++ (stop_d_3_1 ++ stop_d_3_2)) ++ (stop_d_3_3 ++ (stop_d_3_4 ++ stop_d_3_5)))
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append (LevelN_append stop_l_3_0 (LevelN_append stop_l_3_1 stop_l_3_2)) (LevelN_append stop_l_3_3 (LevelN_append stop_l_3_4 stop_l_3_5)))
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 143 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w353,w128,w154,w224,w269],[w267,w14,w154,w224,w269],[w129,w354,w154,w276,w269],[w129,w354,w276,w269],[w355,w154,w27,w269],[w6,w128,w154,w300,w356],[w357,w294,w6,w154,w224],[w277,w6,w128,w358,w269],[w267,w126,w224,w269],[w126,w128,w278,w224],[w359,w294,w126,w154],[w129,w277,w126,w154,w269],[w277,w126,w128,w360,w269],[w361,w277,w126,w128,w269],[w126,w154,w300,w362,w269],[w363,w126,w364,w154,w269],[w365,w126,w364,w154,w269],[w126,w364,w360,w269],[w366,w126,w154,w27,w269],[w267,w27,w225,w269],[w128,w281,w358,w269],[w128,w27,w278,w225],[w154,w281,w27,w278],[w129,w354,w282,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 130 [13457235415174953003,14252429438581653937,14421233661146480917,3134753512981558257,9651987721320143659,6853505336391940447,17994288646275117498,13302254231319256034,16262603265094398193,12395579334058336752,3526805384410612495,3527179543975669871,9345444694734343963,10308487874968926459,1953419794425377208,3528624122778834168,707855]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w129,w354,w281,w269],[w129,w267,w225,w269],[w129,w354,w277,w6,w269],[w267,w6,w128,w224,w269],[w359,w354,w294,w6,w154],[w367,w128,w154,w224,w269],[w314,w128,w154,w279,w269],[w277,w314,w128,w154,w269],[w314,w128,w154,w224,w334],[w294,w314,w128,w154,w224],[w368,w294,w6,w154,w224],[w369,w6,w128,w224,w269],[w267,w6,w370,w224,w269],[w283,w128,w154,w279,w269],[w267,w6,w154,w279,w269],[w267,w6,w27,w279,w269],[w6,w128,w27,w278,w279],[w283,w128,w358,w279,w269],[w267,w6,w128,w279,w269],[w267,w6,w358,w279,w269],[w267,w6,w279,w269],[w6,w128,w284,w358,w269],[w6,w128,w278,w358,w279],[w267,w277,w6,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 77 [17884059893317892123,17874254215078809392,18123346028356898644,16081223370013640511,13204302539975013040,17705260560483582655,8356509336151111813,6410222492897478511,7708100465252431935,10342231081666721407,2264248196]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w277,w371,w154,w27,w269],[w277,w283,w128,w154,w269],[w267,w277,w6,w154,w269],[w267,w277,w6,w27,w269],[w277,w6,w128,w27,w278],[w286,w6,w128,w358,w269],[w6,w128,w289,w358,w269],[w277,w283,w6,w128,w269],[w277,w283,w128,w358,w269],[w277,w128,w358,w269,w287],[w288,w277,w128,w358,w269],[w267,w277,w6,w128,w269],[w267,w277,w6,w358,w269],[w267,w277,w6,w269],[w277,w6,w128,w278,w358],[w277,w6,w128,w278,w269],[w285,w277,w6,w128,w358],[w372,w277,w6,w128,w269],[w277,w6,w128,w373,w269],[w277,w128,w154,w374,w269],[w277,w6,w128,w375,w269],[w277,w376,w128,w154,w269],[w283,w128,w154,w224,w334],[w267,w6,w154,w224,w334]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 49 [14246495698774011756,15346419817856850826,17766554262708156287,15346085781152201638,9678099231857309567,13805501256568913848,17978223436882499062,15597437017945]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w267,w6,w128,w224,w334],[w267,w6,w224,w334],[w293,w6,w128,w154,w269],[w294,w6,w128,w375,w224],[w294,w376,w128,w154,w224],[w294,w6,w154,w377,w224],[w294,w378,w128,w154,w224],[w294,w6,w128,w154,w379],[w293,w294,w6,w128,w154],[w294,w283,w128,w154,w224],[w267,w294,w6,w154,w224],[w294,w283,w6,w128,w224],[w267,w294,w6,w128,w224],[w267,w294,w6,w224],[w294,w6,w380,w154,w224],[w371,w381,w154,w27,w224],[w294,w380,w371,w154,w224],[w294,w380,w154,w224],[w294,w295,w154,w27,w224],[w293,w294,w6,w154,w224],[w294,w382,w295,w154,w27],[w296,w294,w382,w154,w27],[w293,w294,w6,w382,w154],[w293,w294,w6,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 37 [3110680130494336555,3169175122708671260,17735083034466348062,8205408016664747873,17902335926495288822,3174459123046230889]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w294,w383,w154,w27,w224],[w294,w154,w27,w301,w224],[w294,w154,w300,w27,w301],[w384,w294,w154,w300,w27],[w267,w6,w154,w300,w269],[w359,w267,w6,w154,w269],[w277,w283,w154,w27,w269],[w277,w6,w154,w27,w278],[w6,w128,w154,w300,w278],[w128,w154,w385,w224,w269],[w263,w267,w154,w224,w269],[w286,w267,w6,w154,w269],[w266,w267,w6,w154,w269],[w386,w267,w6,w154,w224],[w345,w267,w6,w154,w224],[w267,w6,w387,w224,w269],[w249,w267,w6,w224,w269],[w267,w6,w128,w300,w269],[w359,w267,w6,w128,w269],[w286,w267,w6,w27,w269],[w266,w267,w6,w27,w269],[w267,w6,w300,w224,w269],[w267,w6,w300,w269],[w359,w267,w6,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 74 [13329347970733294108,18090497373636572597,13094316363223822815,13093568521988430645,6594043591583052479,2241492947490614363,12877398490790998454,18094103323316122047,724302635]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w359,w267,w6,w269],[w6,w128,w300,w278,w224],[w128,w300,w301,w358,w269],[w302,w6,w128,w300,w269],[w6,w128,w300,w278],[w128,w27,w278,w224,w225],[w267,w283,w128,w224,w269],[w267,w283,w224,w269],[w283,w128,w278,w224],[w267,w6,w128,w388,w269],[w389,w267,w6,w128,w269],[w267,w6,w128,w278,w224],[w285,w267,w6,w128,w224],[w286,w267,w6,w128,w269],[w266,w267,w6,w128,w269],[w386,w267,w6,w128,w224],[w345,w267,w6,w128,w224],[w267,w6,w224,w279,w269],[w390,w267,w6,w224,w269],[w286,w267,w6,w358,w269],[w266,w267,w6,w358,w269],[w267,w6,w388,w224,w269],[w267,w6,w388,w269],[w389,w267,w6,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 107 [18121093103956482907,8718882810382461819,3137024019259455631,12804492067448232755,12880209995710313909,13222417815852518130,3110721674614388466,13783533564701292571,17491902061773644470,3169292732127924180,10949816377956234671,13112286114185448543,12319526098350058491,9510335530705864184,3106218968427443791,43]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w389,w267,w6,w269],[w267,w6,w278,w224],[w285,w267,w6,w224],[w286,w267,w6,w224,w269],[w286,w267,w6,w269],[w267,w6,w224,w391,w269],[w266,w267,w6,w224,w269],[w266,w267,w6,w269],[w267,w6,w392,w224,w269],[w386,w267,w6,w224],[w345,w267,w6,w224],[w6,w128,w388,w278,w224],[w6,w128,w388,w278],[w6,w128,w292,w224,w269],[w6,w292,w224,w269],[w128,w154,w393,w225,w269],[w394,w6,w128,w373,w269],[w128,w154,w373,w225,w269],[w128,w373,w225,w269],[w307,w6,w128,w224,w269],[w361,w6,w128,w377,w224],[w309,w128,w27,w301,w269],[w128,w154,w27,w301,w273],[w128,w154,w270,w301,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 107 [18090444148619605583,1985084114125107640,12878073010177387278,8004851133354846962,12175376022225052913,17397149120899233359,18428651330945712003,13814861243124529181,1982060697181205170,18068175812101077103,2157708123046673241,1581012782386634728,12902585272047362043,13812700445178573281,9812568898805747967,28]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w363,w128,w154,w301,w269],[w384,w128,w27,w308,w269],[w6,w128,w27,w308,w273],[w288,w128,w27,w308,w269],[w395,w6,w128,w27,w269],[w6,w128,w270,w308,w269],[w363,w6,w128,w308,w269],[w309,w6,w128,w27,w273],[w310,w6,w154,w300,w27],[w376,w128,w154,w300,w269],[w396,w6,w128,w27,w269],[w376,w128,w154,w397,w269],[w128,w154,w377,w225,w269],[w363,w128,w154,w398,w269],[w363,w6,w128,w399,w269],[w302,w154,w27,w301,w269],[w154,w300,w27,w301,w278],[w400,w302,w154,w27,w269],[w267,w6,w154,w401,w269],[w354,w267,w6,w401,w269],[w267,w6,w401,w269],[w267,w6,w311,w224,w269],[w129,w354,w311,w225,w269],[w129,w354,w311,w312,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 65 [10511309910773115996,2962797201889762801,11465083417631856731,13266340456987132456,6594076069642932014,13814706875489856302,17416179185272074679,11515982901107432406,54265]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w267,w6,w154,w311,w269],[w354,w267,w6,w311,w269],[w267,w6,w311,w269],[w129,w402,w154,w224,w269],[w354,w267,w6,w300,w269],[w359,w354,w267,w6,w269],[w354,w6,w300,w362,w269],[w129,w354,w300,w301,w269],[w129,w354,w286,w6,w269],[w267,w313,w224,w269],[w267,w6,w224,w401,w269],[w129,w286,w267,w6,w269],[w266,w129,w267,w6,w269],[w129,w267,w224,w225,w269],[w267,w6,w224,w403,w269],[w267,w6,w404,w224,w269],[w354,w286,w267,w6,w269],[w266,w354,w267,w6,w269],[w354,w386,w267,w6,w224],[w345,w354,w267,w6,w224],[w129,w368,w154,w225,w269],[w154,w27,w301,w362,w269],[w405,w314,w154,w27,w269],[w354,w6,w315,w154,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 79 [18122737461717851011,13375440183891811123,12880209995692683697,13262639088410145666,17896042668001653426,1982060747915235258,6583008865600351019,1034479615838501112,17319748620224148920,178232233]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w406,w314,w154,w27,w269],[w309,w354,w27,w301,w269],[w354,w154,w27,w301,w273],[w316,w154,w300,w27,w269],[w384,w354,w27,w308,w269],[w354,w6,w27,w308,w273],[w309,w354,w6,w27,w273],[w365,w407,w154,w27,w269],[w407,w364,w360,w27,w269],[w363,w407,w364,w154,w269],[w363,w6,w408,w364,w154],[w365,w6,w364,w154,w270],[w6,w364,w154,w373,w269],[w409,w6,w364,w154,w269],[w363,w6,w364,w154,w270],[w364,w154,w270,w374,w269],[w363,w376,w364,w154,w269],[w409,w383,w154,w27,w269],[w410,w383,w154,w27,w269],[w366,w6,w154,w270,w27],[w366,w376,w154,w27,w269],[w366,w411,w154,w27,w269],[w366,w6,w408,w154,w27],[w383,w381,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 39 [17455177464412285424,3110608081946253597,6633410520268466609,13334581165446535297,2727951080210097]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w154,w27,w412,w413,w269],[w414,w381,w154,w27,w224],[w381,w154,w27,w301,w269],[w415,w154,w270,w27,w269],[w6,w381,w27,w308,w269],[w381,w154,w27,w398,w269],[w6,w381,w27,w399,w269],[w416,w381,w154,w27,w269],[w20,w154,w27,w417,w224],[w418,w154,w300,w27,w419],[w267,w20,w154,w224,w318],[w309,w154,w27,w420,w318],[w421,w422,w154,w300,w27],[w421,w154,w27,w308,w318],[w20,w154,w27,w308,w321],[w309,w20,w154,w27,w321],[w128,w154,w358,w276,w269],[w267,w4,w154,w276,w318],[w20,w364,w154,w27,w269],[w267,w4,w6,w279,w318],[w267,w277,w4,w6,w318],[w336,w267,w126,w4,w224],[w294,w126,w154,w320,w224],[w423,w126,w128,w224,w334]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 19 [2794142405623782252,4968683278158396097,186629010934]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w126,w154,w424,w320,w224],[w4,w425,w128,w279,w318],[w423,w126,w128,w279,w269],[w277,w4,w425,w128,w318],[w423,w277,w126,w128,w269],[w4,w425,w128,w224,w331],[w267,w4,w311,w225,w318],[w129,w354,w317,w225,w318],[w129,w354,w4,w225,w319],[w267,w4,w281,w318],[w267,w4,w282,w318],[w267,w4,w299,w224,w318],[w267,w6,w320,w224,w318],[w267,w6,w320,w224,w331],[w267,w6,w320,w300,w318],[w359,w267,w6,w320,w318],[w426,w283,w128,w320,w224],[w267,w320,w224,w318,w325],[w326,w267,w320,w224,w318],[w267,w427,w6,w320,w224],[w267,w6,w428,w224,w318],[w335,w267,w6,w224,w318],[w267,w6,w320,w388,w318],[w389,w267,w6,w320,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 28 [18235000110471117759,1947228155946012619,17429411384261491742,18428654492048926493,788259357]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_12 : List (List Nat) := [[w267,w6,w320,w429,w224],[w426,w267,w6,w320,w224],[w430,w267,w6,w320,w224],[w336,w267,w6,w320,w224],[w267,w6,w320,w224,w334],[w431,w267,w6,w320,w224],[w267,w6,w320,w318,w432],[w433,w267,w6,w320,w318],[w6,w128,w320,w332,w224],[w6,w424,w320,w358,w224],[w6,w128,w434,w320,w224],[w426,w6,w128,w320,w388],[w435,w154,w27,w301,w318],[w267,w4,w6,w224,w331],[w9,w128,w358,w279,w269],[w267,w4,w9,w279,w318],[w4,w436,w128,w279,w318],[w267,w39,w4,w279,w318],[w267,w437,w6,w279,w318],[w267,w438,w6,w279,w318],[w267,w4,w6,w279,w269],[w4,w6,w128,w278,w279],[w267,w439,w4,w6,w279],[w267,w283,w4,w279,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_12 : LevelN true stop_T 4 stop_d_4_12 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 34 [2161656498360102651,17446381052446374882,17565406324980447483,13782579576972287944,5749680720638364157,510908915591]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_13 : List (List Nat) := [[w426,w283,w4,w128,w279],[w267,w4,w279,w318,w325],[w326,w267,w4,w279,w318],[w267,w4,w6,w284,w318],[w266,w267,w4,w6,w318],[w267,w4,w6,w429,w279],[w426,w267,w4,w6,w279],[w286,w267,w4,w6,w318],[w267,w4,w6,w322,w318],[w267,w324,w4,w6,w318],[w267,w6,w279,w318,w269],[w440,w267,w6,w279,w318],[w426,w4,w6,w128,w284],[w6,w128,w358,w327,w279],[w267,w441,w6,w224,w318],[w267,w4,w6,w224,w442],[w267,w4,w6,w289,w318],[w277,w9,w128,w358,w269],[w267,w277,w4,w9,w318],[w277,w4,w436,w128,w318],[w277,w39,w128,w358,w269],[w267,w277,w39,w4,w318],[w277,w6,w128,w358,w323],[w267,w277,w437,w6,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_13 : LevelN true stop_T 4 stop_d_4_13 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 41 [4955648158907821044,9508322520061572687,18356534020593482895,11664187294058544104,9952391950936031158,17541479855938011071,54]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_14 : List (List Nat) := [[w267,w277,w438,w6,w318],[w267,w277,w4,w6,w269],[w277,w4,w6,w128,w278],[w277,w128,w358,w269,w325],[w326,w277,w128,w358,w269],[w267,w277,w6,w318,w269],[w440,w267,w277,w6,w318],[w277,w443,w4,w6,w128],[w267,w277,w439,w4,w6],[w267,w277,w283,w4,w318],[w426,w277,w283,w4,w128],[w267,w277,w4,w318,w325],[w326,w267,w277,w4,w318],[w267,w277,w4,w6,w429],[w426,w267,w277,w4,w6],[w267,w4,w328,w6,w318],[w329,w267,w4,w6,w318],[w277,w6,w128,w358,w327],[w267,w4,w6,w300,w331],[w359,w267,w4,w6,w331],[w9,w128,w358,w224,w334],[w267,w4,w9,w224,w331],[w4,w436,w128,w224,w331],[w267,w39,w4,w224,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_14 : LevelN true stop_T 4 stop_d_4_14 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 31 [18157847255168448895,12671432400706010543,4572278077941333950,18424202984714893303,18276134822025723799,16072502368963518458,783281]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_15 : List (List Nat) := [[w444,w267,w6,w224,w331],[w267,w437,w6,w224,w331],[w267,w438,w6,w224,w331],[w267,w4,w6,w224,w334],[w4,w6,w128,w332,w224],[w267,w445,w4,w6,w224],[w267,w283,w4,w224,w331],[w336,w283,w4,w128,w224],[w267,w4,w6,w388,w331],[w389,w267,w4,w6,w331],[w267,w4,w6,w446,w224],[w336,w267,w4,w6,w224],[w447,w267,w6,w224,w331],[w335,w267,w6,w224,w331],[w267,w4,w6,w333,w331],[w267,w448,w4,w6,w331],[w267,w6,w154,w330,w318],[w267,w4,w6,w154,w321],[w267,w6,w128,w330,w318],[w267,w4,w6,w128,w321],[w335,w267,w6,w300,w318],[w359,w335,w267,w6,w318],[w336,w267,w4,w6,w300],[w336,w359,w267,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_15 : LevelN true stop_T 4 stop_d_4_15 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 30 [12740502055005654779,18101569849613219055,18098589342927916027,18426681008863289227,1132569406870350621]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_16 : List (List Nat) := [[w267,w6,w330,w224,w318],[w267,w4,w6,w224,w321],[w267,w6,w300,w330,w318],[w267,w6,w330,w318],[w267,w4,w300,w301,w318],[w267,w4,w6,w300,w321],[w267,w4,w6,w321],[w128,w330,w301,w358,w318],[w302,w4,w128,w301,w318],[w4,w128,w301,w358,w321],[w286,w267,w438,w6,w318],[w266,w267,w438,w6,w318],[w336,w267,w438,w6,w224],[w286,w267,w283,w4,w318],[w266,w267,w283,w4,w318],[w336,w267,w283,w4,w224],[w267,w6,w128,w224,w323],[w267,w6,w128,w327,w224],[w267,w6,w128,w224,w449],[w335,w267,w427,w6,w224],[w267,w450,w6,w128,w224],[w336,w444,w267,w6,w224],[w267,w9,w128,w224,w269],[w267,w39,w320,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_16 : LevelN true stop_T 4 stop_d_4_16 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 77 [17424175706937195644,17488391814861938663,3110835031541512989,10312384096305856383,3242506767352933623,12878246229273684763,17419838364483302065,12622742304935722780,16116118858380312394,16081223060773335457,3169402929114969761,18198812980521413627,11]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_17 : List (List Nat) := [[w267,w39,w128,w333,w318],[w267,w39,w128,w224,w269],[w267,w6,w320,w333,w318],[w267,w6,w320,w224,w269],[w267,w439,w6,w320,w224],[w267,w6,w128,w224,w451],[w267,w6,w224,w451],[w267,w4,w6,w338,w318],[w267,w4,w339,w6,w318],[w267,w4,w6,w224,w452],[w267,w453,w6,w224,w269],[w267,w6,w128,w333,w269],[w267,w337,w4,w6,w318],[w267,w4,w6,w340,w318],[w267,w448,w6,w128,w269],[w267,w6,w454,w224,w318],[w267,w4,w6,w424,w224],[w267,w6,w455,w224,w318],[w267,w4,w6,w224,w456],[w267,w457,w6,w224,w318],[w267,w4,w6,w458,w318],[w267,w4,w6,w459,w318],[w267,w460,w6,w128,w224],[w267,w460,w6,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_17 : LevelN true stop_T 4 stop_d_4_17 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 53 [17488517353021766799,3869118930865729481,2440946437282697003,16335628639812960191,18347660462888643056,873132695750441757,13970125490799096287,17275141725281852400,12806261703268105027,690]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_18 : List (List Nat) := [[w267,w461,w4,w6,w318],[w267,w4,w6,w462,w318],[w335,w267,w6,w388,w318],[w389,w335,w267,w6,w318],[w335,w267,w6,w429,w224],[w426,w335,w267,w6,w224],[w286,w267,w437,w6,w318],[w286,w267,w4,w6,w429],[w426,w286,w267,w4,w6],[w266,w267,w437,w6,w318],[w266,w267,w4,w6,w429],[w426,w266,w267,w4,w6],[w336,w267,w437,w6,w224],[w336,w267,w4,w6,w388],[w336,w389,w267,w4,w6],[w267,w6,w224,w323],[w267,w6,w327,w224],[w267,w6,w224,w449],[w336,w447,w267,w6,w224],[w267,w463,w6,w224,w269],[w267,w4,w341,w6,w318],[w342,w267,w4,w6,w318],[w464,w267,w4,w6,w224],[w343,w267,w4,w6,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_18 : LevelN true stop_T 4 stop_d_4_18 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 48 [13969951578932907771,6637730033571244787,5484807991842261887,12745945299698842411,1016553208622620159,14986587763874926123,16088212448158162420,4194285505]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_19 : List (List Nat) := [[w344,w267,w4,w6,w318],[w345,w267,w4,w6,w224],[w335,w267,w39,w224,w318],[w335,w267,w6,w333,w318],[w335,w267,w6,w224,w269],[w335,w267,w439,w6,w224],[w465,w335,w267,w6,w224],[w345,w335,w267,w6,w224],[w335,w430,w267,w6,w224],[w336,w335,w267,w6,w224],[w335,w267,w224,w318,w325],[w326,w335,w267,w224,w318],[w335,w267,w6,w318,w432],[w433,w335,w267,w6,w318],[w266,w286,w4,w6,w318],[w267,w4,w347,w6,w318],[w286,w267,w4,w9,w318],[w286,w267,w39,w4,w318],[w286,w267,w4,w6,w269],[w286,w267,w6,w318,w269],[w440,w286,w267,w6,w318],[w286,w267,w439,w4,w6],[w286,w267,w4,w318,w325],[w326,w286,w267,w4,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_19 : LevelN true stop_T 4 stop_d_4_19 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 41 [6697010343957191924,3169138855786378959,1079504003658858491,17397372504028094943,18357199352684866589,2159704693835504925,4403942993858132765,2161642960629004351,61]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_20 : List (List Nat) := [[w267,w466,w6,w224,w318],[w467,w267,w4,w6,w224],[w267,w4,w348,w6,w318],[w266,w267,w4,w303,w318],[w266,w267,w4,w304,w318],[w266,w267,w4,w9,w318],[w266,w267,w39,w4,w318],[w266,w267,w4,w6,w269],[w266,w267,w6,w318,w269],[w440,w266,w267,w6,w318],[w266,w267,w439,w4,w6],[w266,w267,w4,w318,w325],[w326,w266,w267,w4,w318],[w267,w6,w468,w224,w318],[w267,w4,w6,w224,w469],[w267,w450,w6,w224],[w267,w470,w6,w224,w318],[w267,w4,w6,w471,w318],[w472,w267,w4,w6,w318],[w267,w4,w473,w6,w224],[w336,w267,w4,w9,w224],[w336,w267,w39,w4,w224],[w336,w267,w4,w6,w333],[w336,w267,w448,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_20 : LevelN true stop_T 4 stop_d_4_20 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 50 [17713184296096758779,15122886060097527751,12631785488607146951,18428651184535494528,5730941554254650653,13461787032629141318,18098606924893437887,647057563535258875,2767]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_21 : List (List Nat) := [[w267,w9,w224,w269],[w267,w39,w224,w333,w318],[w267,w39,w333,w318],[w267,w39,w224,w269],[w267,w448,w6,w333,w318],[w267,w6,w224,w333,w269],[w351,w267,w4,w6,w318],[w267,w6,w333,w269],[w267,w448,w6,w224,w269],[w352,w267,w4,w6,w318],[w267,w448,w6,w269],[w474,w267,w6,w224,w318],[w267,w6,w224,w269],[w346,w267,w4,w6,w224],[w475,w267,w4,w6,w318],[w476,w267,w4,w6,w318],[w400,w477,w154,w27,w318],[w478,w400,w4,w154,w27],[w335,w267,w6,w401,w318],[w336,w267,w4,w6,w401],[w267,w6,w154,w317,w318],[w354,w267,w6,w317,w318],[w267,w6,w317,w318],[w267,w4,w6,w154,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_21 : LevelN true stop_T 4 stop_d_4_21 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 88 [12876267322206976207,4948596953262661106,3142652523690470204,16080994291596506831,792019868904717521,16087107130758303531,12878200166522945233,13136863772519084994,18098606924658491314,18099173034869895871,15122853575991997435,2157983702709050879,39401184602827550]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_22 : List (List Nat) := [[w354,w267,w4,w6,w319],[w335,w267,w6,w311,w318],[w336,w267,w4,w6,w311],[w267,w6,w311,w317,w318],[w267,w4,w311,w312,w318],[w267,w4,w6,w311,w319],[w267,w4,w6,w319],[w129,w354,w317,w312,w318],[w129,w354,w4,w312,w319],[w354,w267,w6,w330,w318],[w354,w267,w4,w6,w321],[w129,w354,w330,w301,w318],[w129,w354,w4,w301,w321],[w335,w267,w313,w224,w318],[w286,w267,w4,w313,w318],[w266,w267,w4,w313,w318],[w336,w267,w4,w313,w224],[w267,w6,w317,w224,w318],[w267,w4,w6,w224,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_22 : LevelN true stop_T 4 stop_d_4_22 := levelStep_fast (nl := 143) (nx := stop_x_3) (decHints stop_P 55 [2161643029356346251,12877165586345086973,16275831061175319807,16080976985500660404,13813298388260139745,18248511961617838783,14986726096186072605,5453854561499337713,18428657656047582095,7115]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := ((((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4))) ++ ((stop_d_4_5 ++ (stop_d_4_6 ++ stop_d_4_7)) ++ (stop_d_4_8 ++ (stop_d_4_9 ++ stop_d_4_10)))) ++ (((stop_d_4_11 ++ (stop_d_4_12 ++ stop_d_4_13)) ++ (stop_d_4_14 ++ (stop_d_4_15 ++ stop_d_4_16))) ++ ((stop_d_4_17 ++ (stop_d_4_18 ++ stop_d_4_19)) ++ (stop_d_4_20 ++ (stop_d_4_21 ++ stop_d_4_22)))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4))) (LevelN_append (LevelN_append stop_l_4_5 (LevelN_append stop_l_4_6 stop_l_4_7)) (LevelN_append stop_l_4_8 (LevelN_append stop_l_4_9 stop_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_4_11 (LevelN_append stop_l_4_12 stop_l_4_13)) (LevelN_append stop_l_4_14 (LevelN_append stop_l_4_15 stop_l_4_16))) (LevelN_append (LevelN_append stop_l_4_17 (LevelN_append stop_l_4_18 stop_l_4_19)) (LevelN_append stop_l_4_20 (LevelN_append stop_l_4_21 stop_l_4_22)))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 547 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w353,w154,w27,w224,w269],[w14,w154,w27,w278,w224],[w129,w354,w14,w154,w224,w269],[w129,w354,w14,w224,w269],[w129,w394,w14,w154,w27,w269],[w479,w154,w27,w269],[w14,w364,w154,w27,w269],[w14,w154,w27,w308,w269],[w154,w281,w27,w153,w269],[w6,w128,w154,w300,w153,w269],[w6,w128,w154,w27,w480,w269],[w6,w128,w154,w27,w356,w224],[w357,w6,w128,w154,w224,w269],[w277,w6,w128,w154,w153,w269],[w294,w6,w128,w154,w153,w224],[w6,w154,w300,w27,w356],[w6,w154,w27,w480,w356],[w126,w154,w281,w27,w269],[w126,w154,w281,w269],[w294,w126,w6,w154,w27,w224],[w126,w6,w128,w154,w300,w269],[w277,w126,w6,w128,w154,w269],[w294,w126,w6,w128,w154,w224],[w126,w128,w358,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 321 [12807869790749946739,9287342658900049598,3687088216688015288,1099143161234699035,12914221154540040639,12409818715685909170,8897855242147606963,12804491174091926555,9812523308372112049,2387227670977651200,13742905366500735148,11169098168192932089,11207691658005582235,700794268517377528,10282201852533127600,4477055355109695522,9453160192656059523,12829650720885201928,5741104840163132921,9922049188944331445,1167048440631405346,9404123618678550542,2429722695386241923,9923714905472232194,13267077904919436059,11186414718139112321,9440443956325769758,14534610631247299080,14415489357525467824,3102472928739680058,11588024175]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w126,w154,w27,w278,w224],[w126,w481,w128,w154,w224,w269],[w294,w126,w154,w27,w224],[w129,w126,w128,w154,w224,w269],[w129,w126,w128,w224,w269],[w126,w128,w154,w300,w269],[w359,w126,w128,w154,w269],[w363,w126,w128,w154,w224,w269],[w126,w128,w154,w279,w269],[w277,w126,w128,w154,w269],[w126,w128,w154,w224,w334],[w294,w126,w128,w154,w224,w269],[w294,w126,w128,w154,w224],[w126,w128,w360,w154,w224,w269],[w126,w128,w360,w224,w269],[w361,w126,w128,w224,w269],[w129,w126,w154,w300,w224,w269],[w129,w126,w154,w300,w269],[w359,w129,w126,w154,w269],[w129,w353,w154,w224,w269],[w126,w353,w154,w224,w269],[w129,w126,w154,w401,w269],[w129,w126,w154,w311,w224,w269],[w129,w126,w154,w311,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 371 [1045083294396428771,3112981831372470003,2272842005686104363,16916288487387554486,13962371919618630320,3581355847722595034,12442349674154364472,12899201223469280379,12429972918564859009,3110732562122326242,10000395576071363756,4233888054591134478,10316529226881375024,1279896138609242804,3291155702902487851,12432375947964492972,1057391105435011244,13901135498713562207,3522319351333182145,17488245644475417032,13458478806720060513,13459784509243439810,1248044553380592527,3585401981763267355,12810630851188903708,16788156188665270770,12809837250430964400,3581253601719943394,3246562129168888748,12877813525438495624,12910460620357972690,1961238143020805169,9358958530950022387,2169360848604608440,13295155751530475960,3585739638725212087,13238473704871211821,14058886405389726391,13295102948265372986,12151196697474999]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w129,w126,w387,w154,w224,w269],[w126,w154,w482,w27,w269],[w126,w154,w482,w269],[w126,w364,w154,w27,w269],[w126,w364,w154,w269],[w394,w126,w360,w27,w269],[w363,w394,w126,w154,w27,w269],[w126,w154,w483,w224,w269],[w126,w484,w154,w224,w269],[w126,w381,w154,w27,w224,w269],[w485,w6,w128,w154,w27,w269],[w6,w128,w154,w281,w27,w269],[w129,w128,w154,w27,w225,w269],[w129,w128,w27,w225,w269],[w128,w27,w358,w225,w269],[w128,w154,w281,w27,w269],[w154,w281,w27,w358,w269],[w154,w27,w278,w225],[w129,w154,w27,w282,w269],[w154,w27,w282,w269],[w129,w354,w27,w225,w269],[w129,w354,w225,w269],[w129,w154,w281,w27,w269],[w354,w154,w281,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 427 [2458408778059186971,2198286655777835448,13296282095537225762,11169523679145605566,13383230119731532187,13381013197898155001,9189225172562620041,10439204202579868086,16223795320329974315,17474497077834742192,1747139312178623202,9287409456782193442,13238175741515380664,1045365849025359495,14055966102051650427,18094368374728011905,1048969827270115000,13266349721124189632,2270298207544260481,13813021776837030134,17735059822495079311,2237756666358405936,9345452458680312246,14450290553710648315,13641152079249789482,4444116170852613505,17361860465060540856,4680382942751300488,13830820201371736859,1953286770886056742,1088728673905864936,3351162464996655540,12807876761021586427,15600217878081034681,14038513575894562775,13382924093272207802,8034907382667995582,12902674085534949817,7057624958238175105,9696123620492644123,13623137668616128539,15056070326274765041,15141350129786339768,9788529462193795511,12869895871368342811,10000331973570890174,15928815233589688347,84913373]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w154,w281,w27,w308,w269],[w486,w154,w281,w27,w269],[w6,w128,w154,w27,w311,w269],[w129,w277,w6,w154,w27,w269],[w129,w354,w6,w128,w224,w269],[w129,w6,w128,w27,w248,w269],[w129,w394,w6,w128,w27,w269],[w129,w6,w128,w27,w279,w269],[w129,w277,w6,w128,w27,w269],[w354,w277,w6,w154,w27,w269],[w354,w294,w6,w154,w27,w224],[w354,w6,w128,w154,w300,w269],[w359,w354,w6,w128,w154,w269],[w6,w128,w154,w487,w224,w269],[w288,w354,w128,w154,w224,w269],[w354,w6,w128,w154,w279,w269],[w354,w277,w6,w128,w154,w269],[w354,w6,w128,w154,w224,w334],[w354,w294,w6,w128,w154,w224],[w354,w6,w128,w360,w224,w269],[w309,w6,w128,w27,w224,w269],[w368,w6,w128,w154,w224,w269],[w488,w6,w128,w154,w27,w224],[w294,w6,w370,w154,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 176 [13271716172299541403,16839450152130026377,1953413916510499360,12437705811742042546,9998890477577739180,14250992047692143707,16397113279733795253,16970334220809293696,1582370716217047131,14612227971746216187,12400086870240584954,12030724397082200687,9287502095060218079,3870202018571597235,1005907432893669150,1978803630932328251,5731129504307329051,18045788807796039166,14443571568689903389,1004558881952285360,2247534129388391739,2502530013002295798,28441385996]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w6,w370,w128,w358,w224,w269],[w6,w128,w154,w358,w279,w269],[w6,w128,w27,w358,w279,w269],[w6,w128,w358,w279,w269],[w6,w128,w154,w482,w27,w269],[w277,w294,w6,w154,w27,w224],[w277,w6,w128,w358,w224,w269],[w6,w128,w364,w154,w27,w269],[w277,w6,w489,w154,w27,w269],[w277,w294,w6,w154,w27,w269],[w277,w6,w128,w154,w358,w269],[w277,w6,w128,w27,w358,w269],[w277,w6,w128,w358,w269],[w277,w6,w128,w360,w27,w269],[w361,w277,w6,w128,w27,w269],[w277,w6,w128,w154,w270,w269],[w363,w277,w6,w128,w154,w269],[w409,w6,w128,w154,w224,w269],[w490,w6,w128,w154,w27,w269],[w394,w6,w489,w154,w27,w269],[w6,w128,w154,w358,w224,w334],[w6,w128,w358,w224,w334],[w6,w128,w154,w300,w27,w334],[w6,w382,w128,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 170 [17491898831441097139,9999598351932764024,13184586542325545359,12103722588856682668,18189916803250714559,12753062809810206608,4407724347586103438,6623537608306782575,1004615645471842062,16353654063585238171,6583009760255522232,17946713364452917164,9358475609039814544,1809867134591311358,12653423283571691999,11176996451754424571,2161217214980878943,7058219991225245593,12248559309981204379,7057999926064296159,13458384844161027195,15848268364810751474,14555559847271660719,12878829020048468779,2158826333102971791,722246426]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w294,w6,w128,w154,w270,w224],[w363,w294,w6,w128,w154,w224],[w294,w371,w128,w154,w27,w224],[w294,w491,w128,w154,w27,w224],[w492,w294,w6,w128,w154,w224],[w294,w6,w128,w154,w27,w493],[w294,w6,w382,w128,w154,w27],[w294,w6,w128,w154,w358,w224],[w294,w6,w128,w358,w224],[w294,w6,w128,w154,w300,w27],[w359,w294,w6,w128,w154,w27],[w394,w294,w6,w154,w27,w269],[w294,w6,w371,w154,w27,w224],[w294,w371,w154,w27,w224],[w294,w491,w154,w27,w224],[w294,w6,w381,w154,w27,w224],[w294,w6,w154,w27,w493],[w294,w6,w382,w154,w27,w224],[w294,w6,w382,w154,w27],[w294,w6,w387,w154,w27,w224],[w394,w294,w6,w154,w27,w224],[w294,w6,w154,w300,w27,w224],[w294,w6,w154,w300,w27],[w359,w294,w6,w154,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 206 [13773975301459229995,14029208383912800958,12406022981557285558,3102400437324788011,2029954590124747692,16081054581142962866,3169402468592891553,18090444972668084011,16081007310645706283,12442367270359055521,2029951330180837931,16353645604193897969,17348359182245551900,17491610546345897177,876841952185363450,2165105573120184604,14816608763227417387,874191733601124800,2169656584371444748,15263193581831858987,12816993911177015987,12816996234754264051,3115677356872561333,13996478585460868767,1020940789873384688,17487722729090232546,12808996805112994589,14042981071911043298,10316370343155666417,14021300]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w267,w6,w154,w27,w224,w269],[w277,w6,w154,w27,w358,w269],[w6,w128,w154,w300,w358,w269],[w359,w6,w128,w154,w358,w269],[w6,w128,w154,w27,w388,w269],[w6,w128,w154,w27,w278,w224],[w263,w128,w154,w358,w224,w269],[w267,w6,w128,w154,w224,w269],[w267,w6,w154,w224,w269],[w6,w128,w387,w358,w224,w269],[w6,w128,w154,w278,w224,w269],[w267,w6,w128,w27,w224,w269],[w267,w6,w27,w224,w269],[w6,w128,w300,w358,w224,w269],[w6,w128,w300,w358,w269],[w359,w6,w128,w358,w269],[w6,w128,w27,w278,w224],[w283,w128,w358,w224,w269],[w267,w6,w128,w358,w224,w269],[w267,w6,w128,w224,w269],[w267,w6,w358,w224,w269],[w267,w6,w224,w269],[w6,w128,w388,w358,w224,w269],[w6,w128,w388,w358,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 411 [17908351923164765299,13271263123120796643,16858468582650136005,6627035529082799003,16072884792854575963,14127660309433611712,4681633526627613109,2157476782397460236,2015374156165603323,18194411599063937848,12913859956423110602,13969950668468773877,9807697493614140916,6592176875046752251,17580921942848514830,12916238955907144524,10086250463121556274,3869123543453084667,18130413946781295603,17418620650811235228,10318224697543192417,12933492338528037872,1973123861569547058,16076499975290204303,6582885152649753041,3251021411182919583,16081002637758218163,10445454685550883793,3877347676520624819,16369238511468394447,2157701077626991029,18130425237193850701,3653466161610202155,1957705962091313359,15122865249247617459,1023090894605104886,11237240503048199979,17852089831345273103,16113068000561331081,18217587380035844817,18239000967299194141,8718898202808949547,2170166225225513599,14479844036773581279,11664089075131654139,14928902748119220156,12805653347017142971,3882629880372992897,17488383221265473011,3114768965922164253,16275919021972927275,17158149301915753979,18157122943975416287,13295110442162713055,12821663171703733121,1958817318470295026,4165719688839136014,12876795131855233503,3521636150066]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w389,w6,w128,w358,w269],[w6,w128,w278,w358,w224],[w6,w128,w278,w224,w269],[w285,w6,w128,w358,w224],[w372,w6,w128,w224,w269],[w6,w128,w154,w393,w224,w269],[w494,w6,w128,w154,w27,w269],[w494,w6,w154,w27,w269],[w6,w128,w154,w495,w27,w224],[w6,w128,w154,w27,w496,w269],[w6,w154,w27,w496,w269],[w394,w6,w128,w360,w27,w269],[w394,w6,w128,w154,w270,w269],[w363,w394,w6,w128,w154,w269],[w6,w128,w154,w373,w224,w269],[w406,w6,w128,w154,w27,w269],[w6,w128,w373,w224,w269],[w6,w128,w497,w154,w27,w269],[w363,w361,w6,w128,w154,w224],[w363,w361,w6,w128,w224],[w128,w154,w27,w301,w224,w269],[w6,w128,w27,w308,w224,w269],[w498,w6,w128,w154,w27,w224],[w128,w154,w300,w27,w301,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 303 [3114537732659944219,16085118300299926315,12806041801056040929,17491894854581608241,11095602355321941277,2158053112394461995,3107064552781001535,13524187578289892347,12880209939883156159,12876551286084567487,18005918228879711025,5700980000849366928,17417701362355811263,17428790794314751888,13094358641433294278,6655452856397327237,6565173491702174043,2919953359410240603,6561325561513624076,16946234520145255260,6695545718180268124,2065760183133593264,1006538985628110466,12745006100265446686,3515325451442701019,14040248895915555087,1959542902131285029,1957673974819059983,11033248505936338715,12912577573248826268,14017555144288219839,1005905400582310949,13771428091993533947,15216304123761397291,1045329683962398144,6638527647405426207,17452394146195844012,13966190000106674973,2900303345]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w128,w154,w27,w301,w269],[w384,w128,w154,w300,w27,w269],[w6,w128,w300,w27,w308,w269],[w6,w128,w27,w308,w269],[w309,w6,w128,w300,w27,w269],[w6,w128,w154,w300,w27,w273],[w498,w6,w128,w154,w300,w27],[w6,w128,w154,w300,w270,w269],[w363,w6,w128,w154,w300,w269],[w6,w128,w499,w27,w269],[w363,w6,w128,w154,w270,w224],[w128,w154,w374,w224,w269],[w6,w128,w375,w224,w269],[w376,w128,w154,w27,w224,w269],[w6,w128,w154,w397,w27,w269],[w363,w376,w128,w154,w224,w269],[w376,w128,w154,w224,w269],[w6,w128,w154,w377,w224,w269],[w363,w6,w128,w154,w397,w269],[w283,w154,w27,w388,w224,w269],[w283,w154,w27,w388,w269],[w389,w283,w154,w27,w269],[w283,w154,w27,w278,w224],[w285,w283,w154,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 313 [3529051630459165467,3526573711354433314,14469220017617406664,12817004573978119857,12939173547748858,9998853387330739372,2318782453672233052,3310398283127413595,14924352313232645952,14839887834030202796,17799034030585662145,2029363895560245293,13759023672687510978,2029992310127862751,206922371531539167,12419670942630920885,2021653957540168424,18092034046738455324,12819702986308070172,16743126312467304066,1115585577166070256,3654026498450115577,871924300877659131,14027731189184519987,11542147230770859045,9813819812717075505,3136799960408726579,4521397434423820744,4180148848883921375,2029944952825327091,13262567769257011995,8897805936102062526,2011960163693177651,12835790187530509147,1016548750517828405,8897762101266963336,8897724365906598747,6566841038191799083,53851571]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w354,w6,w27,w278,w224],[w6,w387,w154,w27,w278,w224],[w6,w154,w300,w27,w278,w224],[w154,w300,w27,w301,w358,w269],[w302,w6,w154,w300,w27,w269],[w302,w6,w154,w27,w269],[w6,w154,w300,w27,w278],[w6,w154,w27,w362,w269],[w359,w6,w154,w27,w278],[w6,w154,w27,w388,w278,w224],[w6,w154,w27,w388,w278],[w389,w6,w154,w27,w278],[w129,w354,w6,w154,w401,w269],[w129,w354,w6,w401,w269],[w129,w354,w6,w311,w224,w269],[w129,w154,w27,w311,w312,w269],[w129,w354,w6,w154,w311,w269],[w129,w354,w6,w311,w269],[w500,w394,w6,w154,w27,w269],[w394,w6,w154,w27,w501,w269],[w354,w6,w154,w27,w311,w269],[w129,w354,w6,w154,w300,w269],[w359,w129,w354,w6,w154,w269],[w129,w267,w6,w154,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 300 [9454662802292824883,3110636159148497691,14923786711193059763,16077039178844225784,6642531136152272386,16076689782770195691,84989713499476689,1237666033656982507,12913992436769010147,12876690398964100593,4403944270503196081,18098835728535092019,13959171965897091883,4014877453543649973,9346111735793267379,12818136428983573339,17417701828571902386,9345453568945237789,6582911626510555931,13266226999572265851,9359371915151235969,9453357843886060315,3680249179112954715,8888798564872769294,1957688268050865019,17417923295795161899,13100604891139363117,13273195507039153657,1359947646853248437,13237686461174582841,12876268215091458487,6637227418026426289,3247897634969294320,15244321641626500360,13317414258962855933,18320489319014135221,411437312280301869]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w263,w129,w354,w154,w224,w269],[w129,w354,w6,w387,w224,w269],[w354,w267,w6,w27,w224,w269],[w129,w354,w6,w300,w224,w269],[w129,w354,w6,w300,w269],[w359,w129,w354,w6,w269],[w129,w354,w267,w6,w224,w269],[w129,w267,w6,w224,w269],[w354,w267,w6,w224,w269],[w129,w354,w6,w404,w224,w269],[w129,w354,w224,w225,w269],[w263,w129,w354,w224,w269],[w129,w368,w6,w154,w224,w269],[w129,w6,w154,w27,w496,w269],[w129,w6,w154,w482,w27,w269],[w129,w494,w6,w154,w27,w269],[w129,w6,w364,w154,w27,w269],[w129,w394,w6,w154,w270,w269],[w129,w363,w394,w6,w154,w269],[w129,w154,w27,w301,w224,w269],[w6,w154,w300,w27,w362,w269],[w129,w154,w300,w27,w301,w269],[w129,w154,w27,w301,w269],[w129,w376,w154,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 312 [9807706246130307807,13095974266394588367,16118715086838870837,1088571425742715922,17357765746169426621,1980312093461827885,18094103323317506783,13093060272728117035,17522146611399078325,8877486630543278381,16078182699811679099,18379998440921446418,17416323229253839844,17375695722941448749,10461285871342793005,16078464136587719347,3310629235142603554,12876269285889445698,16552174346884030002,14063435396522585584,10533347932150836730,17273703838725579487,2512827729714490864,14434368796865010564,1088493632076586634,2004374933921059059,1953384629141905166,6637972666537063967,9866079659851177779,14437515146649339995,13296227656891139505,2432607417949692357,418471663733005186,17418835800391255488,3116769199648365656,16002097779432415068,1946031918288851954,12902568957371440264,9286906427075166641,4049212029750326031,3110715738124131102]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w129,w6,w502,w224,w269],[w314,w154,w404,w27,w224,w269],[w314,w154,w487,w27,w224,w269],[w354,w314,w360,w27,w224,w269],[w405,w354,w6,w154,w27,w269],[w354,w406,w6,w154,w27,w269],[w354,w6,w483,w224,w269],[w309,w354,w6,w27,w224,w269],[w498,w354,w6,w154,w27,w224],[w354,w154,w300,w27,w301,w269],[w384,w354,w154,w300,w27,w269],[w354,w6,w300,w27,w308,w269],[w309,w354,w6,w300,w27,w269],[w354,w6,w154,w300,w27,w273],[w498,w354,w6,w154,w300,w27],[w354,w6,w154,w397,w27,w269],[w503,w154,w482,w27,w269],[w407,w364,w154,w27,w269],[w6,w408,w364,w154,w27,w269],[w365,w6,w364,w154,w27,w269],[w6,w364,w360,w154,w27,w269],[w6,w364,w360,w27,w269],[w361,w6,w364,w27,w269],[w6,w364,w154,w270,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 261 [13295103164496064739,3133233598067081649,4545743590496924459,15983888562342682873,13100370802538558897,3157636858270145422,13700758822272887644,14539226755647255346,3682679720610214713,3390645711379049259,16105775791790755627,3310483138231005234,14830832078979188771,6571933690458142773,16092256463795465715,15930126840487068656,16131325774982820575,6597410354894123760,14437564168458505907,13284664091900643461,13459493165256639209,9742094720828307897,4444116716312780716,13950895122307807665,3312879865307199925,3665667186843420835,16072954606103244283,13479059948777109298,13382023955459192265,16354177398674666457,17705266622957164977,11181975647613262818,4404128494277855262,13382636077052943195,15217098194007874249]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w6,w364,w154,w270,w269],[w363,w6,w364,w154,w27,w269],[w363,w6,w364,w154,w269],[w394,w6,w154,w27,w373,w269],[w409,w394,w6,w154,w27,w269],[w394,w6,w360,w154,w270,w27],[w394,w6,w360,w270,w27],[w394,w154,w270,w27,w374,w269],[w410,w394,w6,w154,w27,w269],[w363,w394,w6,w154,w270,w27],[w363,w366,w6,w154,w27,w269],[w366,w6,w154,w27,w269],[w363,w394,w376,w154,w27,w269],[w394,w6,w381,w154,w27,w269],[w360,w154,w27,w301,w269],[w6,w154,w27,w504,w269],[w360,w154,w27,w374,w224],[w414,w497,w154,w27,w269],[w363,w6,w484,w154,w224],[w6,w154,w27,w412,w269],[w361,w6,w381,w154,w27,w224],[w361,w6,w381,w27,w224],[w154,w270,w27,w301,w269],[w363,w154,w27,w301,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 406 [3312877947544382619,11194838260078196963,17994613578253131537,11175112626451239725,17522936316166084671,15217088876677544091,11175957044842699675,11212575055109349275,9241652915321303391,16080105065215947231,1008295996086415426,16080583736586908315,17359617068851407760,16352819347286310114,11239615653355674459,2027198377828954847,2468780930457531840,6639100995214335836,12780974047382160095,13744621312093690649,17357325255551400377,11206919263771907117,11183614325128617758,4818607643702531568,12804594805791376086,1052536684498596081,16293631489076301608,11172887667339854464,17364106348912041883,11212820652622203320,11203719318990433067,1016047368303311659,868157854493446443,3008616523967986475,2794534295318308894,9418656047046247020,1349305350007950348,14023129286224361393,13889860672982004192,16112509660509094336,7814921791246807297,11181078316261797019,556678028561849105,3310903159088192491,12736673155286576516,12876285851594776783,1148169384548118770,1158008816880726259,12759288945362213650,13033982647802469249,1288622465768804129,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w6,w154,w270,w27,w308,w269],[w363,w6,w154,w27,w308,w269],[w376,w154,w300,w27,w269],[w6,w154,w502,w300,w27,w269],[w6,w381,w154,w300,w27,w269],[w6,w381,w154,w270,w27,w224],[w376,w381,w154,w27,w224,w269],[w376,w154,w397,w27,w269],[w6,w154,w502,w397,w27,w269],[w6,w381,w154,w397,w27,w269],[w505,w6,w381,w154,w27,w269],[w363,w154,w27,w398,w269],[w363,w6,w154,w27,w399,w269],[w6,w364,w79,w27,w269],[w79,w27,w301,w269],[w506,w6,w5,w27,w507],[w508,w509,w5,w27,w269],[w14,w5,w27,w308,w269],[w6,w5,w281,w27,w356],[w510,w509,w5,w27,w269],[w126,w509,w5,w300,w269],[w126,w511,w5,w27,w269],[w126,w508,w509,w5,w269],[w126,w511,w5,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 298 [3314385048588368312,3311757301230951232,12848820252407702196,16112612970587890489,11172887733582116866,17527397717479490339,3149192559893582893,2031359951415529756,4589662528917510952,9277627313811272227,3617407120510738331,14894349011047727378,16072322515348688437,2084010138569592130,16340235864206171291,1999648752412798642,17706385793643295970,206911568610055213,43799442357132077,11194712115431693147,423934968170920091,11212613916877217312,2450539839521260000,11208105834287992475,2383004229599224475,187759279948398594,9626271732343224,1331673717899688827,9223980857293961998,1268752719710526235,11177408399799222754,516638]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w126,w5,w27,w512,w269],[w6,w513,w514,w27,w269],[w514,w27,w301,w269],[w515,w6,w5,w507,w269],[w516,w6,w380,w414,w27,w269],[w5,w154,w270,w27,w301,w269],[w6,w5,w270,w27,w308,w269],[w20,w154,w27,w358,w224,w419],[w129,w20,w154,w27,w224,w419],[w354,w20,w154,w27,w224,w419],[w20,w154,w300,w27,w419],[w20,w154,w27,w388,w318],[w20,w154,w27,w311,w318],[w129,w354,w20,w154,w224,w318],[w20,w154,w27,w308,w224,w318],[w309,w20,w154,w27,w224,w318],[w154,w300,w27,w420,w318],[w421,w20,w154,w300,w27,w318],[w421,w154,w300,w27,w318],[w20,w154,w300,w27,w308,w318],[w309,w20,w154,w300,w27,w318],[w20,w154,w300,w27,w321],[w4,w128,w154,w358,w276,w318],[w129,w354,w4,w154,w276,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 174 [6595555305590470656,6557412149756336988,11212656420079735131,1010743787477119416,9286186834194469858,9461928437728415231,17494658219247735567,11814665044523333283,11177095545233566128,12826387506964311195,14826152552422814249,15856644062207601085,16943999740976124639,2437056243322772510,4674487052475678384,5971751026250600125,14127222199743856068,16092819370864008412,16099742892812005970,2093653500264041792,16202936807435984860,9596599415816400369,2143]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w129,w354,w4,w276,w318],[w353,w4,w128,w154,w224,w318],[w267,w4,w14,w154,w224,w318],[w4,w479,w154,w27,w269],[w4,w20,w364,w154,w27,w318],[w4,w14,w364,w154,w27,w269],[w355,w4,w154,w27,w318],[w517,w4,w154,w27,w318],[w253,w154,w281,w27,w318],[w277,w253,w6,w154,w27,w318],[w253,w154,w300,w27,w301,w318],[w518,w4,w6,w128,w154,w300],[w4,w6,w128,w358,w279,w318],[w277,w4,w6,w128,w358,w318],[w267,w126,w4,w224,w318],[w519,w4,w154,w27,w318],[w129,w126,w154,w320,w224,w318],[w126,w154,w320,w300,w318],[w129,w126,w4,w154,w279,w318],[w129,w126,w4,w154,w224,w331],[w126,w4,w154,w300,w331],[w129,w277,w126,w4,w154,w318],[w126,w128,w154,w330,w318],[w126,w4,w128,w154,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 196 [13357424767569405898,6286766891948372449,13158226969303208671,14105660220219341929,17565760524203765770,7393667237863462189,12952665669121927996,5425542634592249337,2429239571138085393,14047300858142794300,5739043828580746322,3312599626149080565,17920073105790350277,1246172625697977269,16077756228137982780,8970110730864803122,3262796134829927471,14047257870695804315,14394410146388636674,3742989502726943735,2245936652832443153,628449231657628101]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w359,w126,w4,w128,w154,w269],[w126,w128,w154,w320,w224,w334],[w431,w126,w128,w154,w320,w224],[w126,w206,w4,w128,w279,w318],[w423,w126,w4,w128,w279,w318],[w126,w4,w128,w154,w279,w269],[w126,w439,w4,w128,w154,w279],[w277,w126,w206,w4,w128,w318],[w423,w277,w126,w4,w128,w318],[w277,w126,w4,w128,w154,w269],[w277,w126,w128,w154,w318,w269],[w440,w277,w126,w128,w154,w318],[w277,w126,w439,w4,w128,w154],[w126,w206,w4,w128,w224,w331],[w423,w126,w4,w128,w224,w331],[w126,w4,w128,w154,w224,w334],[w126,w445,w4,w128,w154,w224],[w129,w126,w154,w330,w224,w318],[w129,w126,w4,w154,w224,w321],[w126,w4,w154,w300,w362,w318],[w129,w126,w154,w300,w330,w318],[w129,w126,w154,w330,w318],[w129,w126,w4,w154,w300,w321],[w129,w126,w4,w154,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 66 [3313029930749182783,16117526744341340117,13961549030114586722,7058093751577475786,3310403844044939180,12402039459574636358,3140408959374601517,10732983650046833659,3140400589988900651,13310587845775952891,8284141902030369490]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w359,w302,w126,w4,w154,w318],[w126,w4,w154,w311,w401,w318],[w129,w126,w154,w317,w224,w318],[w129,w126,w4,w154,w224,w319],[w129,w126,w154,w311,w317,w318],[w129,w126,w154,w317,w318],[w129,w126,w4,w154,w311,w319],[w129,w126,w4,w154,w319],[w126,w4,w298,w154,w300,w318],[w359,w126,w520,w154,w27,w318],[w154,w27,w420,w358,w224,w318],[w129,w154,w27,w521,w224,w318],[w129,w267,w4,w224,w225,w318],[w129,w354,w4,w311,w225,w318],[w129,w154,w27,w420,w224,w318],[w154,w27,w420,w308,w224,w318],[w486,w154,w27,w420,w224,w318],[w387,w154,w27,w420,w318],[w267,w4,w27,w225,w318],[w4,w128,w281,w358,w318],[w4,w128,w154,w281,w27,w269],[w439,w4,w128,w154,w281,w27],[w438,w154,w281,w27,w318],[w519,w4,w154,w281,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 134 [1287818055296949805,13199816951582367545,10023759306527404722,3130831677832082719,13241267567134715691,3314018027509111918,17681940562342518614,16966799176771790381,16977406061712183004,2493699097118956779,8006058992114246685,12748149227161498041,17416476295465540417,8972909861429517268,17428563178142413242,7042156213035024176,9028422733129327030,124]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w129,w354,w4,w282,w318],[w4,w154,w27,w282,w521,w318],[w4,w154,w27,w282,w269],[w439,w4,w154,w27,w282],[w129,w354,w4,w281,w318],[w129,w267,w4,w225,w318],[w439,w4,w522,w154,w281,w27],[w129,w394,w4,w154,w523,w318],[w4,w128,w154,w385,w224,w318],[w263,w267,w4,w154,w224,w318],[w129,w402,w4,w154,w224,w318],[w129,w354,w6,w320,w224,w318],[w6,w154,w320,w27,w311,w318],[w6,w128,w320,w358,w224,w331],[w267,w6,w154,w320,w224,w318],[w267,w6,w320,w27,w224,w318],[w6,w128,w320,w300,w358,w318],[w359,w6,w128,w320,w358,w318],[w283,w128,w320,w358,w224,w318],[w128,w320,w358,w224,w318,w325],[w326,w128,w320,w358,w224,w318],[w267,w6,w128,w320,w224,w318],[w267,w6,w320,w358,w224,w318],[w267,w6,w320,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 137 [17415670192836632394,14448613816748874631,13158226987127518147,13744617630536735593,7647008748383312313,4344432322489007798,11800734914438961934,4340425623222481950,15608098902550941467,3310358891744564467,3311448844765230246,14280341143101968310,7124648628575842299,16586184925574999550,16070864370193660923,16124626039509856626,18156529572450464370,17830559508958900959,10893643309812778797,17398213532414800607,14352408773102647085,992909030111]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w427,w6,w128,w320,w358,w224],[w335,w6,w128,w358,w224,w318],[w6,w128,w320,w358,w224,w334],[w431,w6,w128,w320,w358,w224],[w6,w128,w320,w388,w358,w318],[w389,w6,w128,w320,w358,w318],[w6,w128,w320,w429,w358,w224],[w426,w6,w128,w320,w358,w224],[w6,w154,w320,w27,w388,w318],[w154,w320,w27,w301,w224,w318],[w154,w320,w300,w27,w301,w318],[w435,w6,w154,w300,w27,w318],[w129,w354,w4,w6,w279,w318],[w129,w354,w4,w6,w224,w331],[w267,w4,w6,w128,w224,w318],[w129,w354,w277,w4,w6,w318],[w129,w524,w6,w128,w27,w318],[w354,w4,w6,w154,w300,w331],[w354,w6,w128,w154,w330,w318],[w354,w4,w6,w128,w154,w321],[w4,w314,w128,w154,w279,w318],[w277,w4,w314,w128,w154,w318],[w267,w4,w6,w224,w279,w318],[w277,w4,w6,w358,w279,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 71 [8277608417224482811,12718974550369350331,6281954625551085055,16139607136652156923,8277605317554976626,17453750875882794488,4674591518964719042,17618890219663470076,11902448937742819280,5971644773041918687,13453654702147923787,13603320246712912952,7430365025815694840,622574232031]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w283,w4,w128,w154,w279,w318],[w267,w4,w6,w154,w279,w318],[w267,w4,w6,w27,w279,w318],[w4,w9,w128,w358,w279,w318],[w39,w4,w128,w358,w279,w318],[w437,w6,w128,w358,w279,w318],[w438,w6,w128,w358,w279,w318],[w4,w6,w128,w358,w279,w269],[w439,w4,w6,w128,w358,w279],[w283,w4,w6,w128,w279,w318],[w283,w4,w128,w358,w279,w318],[w4,w128,w358,w279,w318,w325],[w326,w4,w128,w358,w279,w318],[w267,w4,w6,w128,w279,w318],[w267,w4,w6,w358,w279,w318],[w267,w4,w6,w279,w318],[w4,w6,w128,w284,w358,w318],[w266,w4,w6,w128,w358,w318],[w4,w6,w128,w429,w358,w279],[w426,w4,w6,w128,w358,w279],[w283,w4,w154,w27,w279,w318],[w441,w6,w128,w358,w224,w318],[w4,w6,w128,w358,w224,w442],[w4,w6,w128,w525,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 105 [8978201536962820271,3311532589008468660,17946722416793411432,10446524706177648685,17118452126082149876,9430458652318562575,18267408780253696252,17883229533410620560,3312696060671817999,3313333069842217753,5657329805507616664,3311433112666411743,3311978470434565977,9430406975257239432,16116463296233156091,10583264645063245186,16090358696728145392,17338736471152915090,3312695807885756717,18215814605801649400,3314576289288661824,5836777]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w390,w267,w4,w6,w224,w318],[w277,w283,w4,w128,w154,w318],[w267,w277,w4,w6,w154,w318],[w267,w277,w4,w6,w27,w318],[w286,w4,w6,w128,w358,w318],[w4,w6,w128,w289,w358,w318],[w277,w4,w9,w128,w358,w318],[w277,w39,w4,w128,w358,w318],[w277,w437,w6,w128,w358,w318],[w277,w438,w6,w128,w358,w318],[w277,w4,w6,w128,w358,w269],[w277,w6,w128,w358,w318,w269],[w440,w277,w6,w128,w358,w318],[w277,w439,w4,w6,w128,w358],[w277,w283,w4,w6,w128,w318],[w277,w283,w4,w128,w358,w318],[w277,w4,w128,w358,w318,w325],[w326,w277,w4,w128,w358,w318],[w267,w277,w4,w6,w128,w318],[w267,w277,w4,w6,w358,w318],[w267,w277,w4,w6,w318],[w277,w4,w6,w128,w429,w358],[w426,w277,w4,w6,w128,w358],[w267,w4,w6,w154,w224,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 92 [16802361018628805343,18066951492855783307,17996239576644629703,18416027755867135974,17820491035157924397,16089723143167355437,8803969439959479714,4192271410476152655,13815252412915380639,14568577046569168383,16874413102138783055,18411242939695997663,16116744732610071341,17560343887799628466,10583431578847782189,16107677821172329983,16642404670126289074,12990548322819109023,3311450705124786111,18276416352277421962,16085501014490217005,2530455158512285874,3570505868227295]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w267,w4,w6,w27,w224,w331],[w4,w6,w128,w300,w358,w331],[w359,w4,w6,w128,w358,w331],[w4,w9,w128,w358,w224,w331],[w39,w4,w128,w358,w224,w331],[w444,w6,w128,w358,w224,w331],[w437,w6,w128,w358,w224,w331],[w438,w6,w128,w358,w224,w331],[w4,w6,w128,w358,w224,w334],[w445,w4,w6,w128,w358,w224],[w283,w4,w128,w358,w224,w331],[w267,w4,w6,w128,w224,w331],[w267,w4,w6,w358,w224,w331],[w267,w4,w6,w224,w331],[w4,w6,w128,w388,w358,w331],[w389,w4,w6,w128,w358,w331],[w336,w4,w6,w128,w358,w224],[w444,w6,w154,w300,w27,w331],[w4,w6,w154,w300,w358,w331],[w277,w438,w6,w154,w27,w318],[w267,w4,w6,w154,w300,w318],[w359,w267,w4,w6,w154,w318],[w6,w128,w154,w330,w358,w318],[w4,w6,w128,w154,w358,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 95 [5740732700484926715,18064747327069749175,12889244056890096429,16139752272296907005,14042218192894410674,16109657037402222065,18384221424042504898,7795156747378445357,17923358925998809823,6642246164385041453,17997192854085550815,11496506971662769961,15865617106508393970,13591858367596249823,2159408813597011455,7795167699056720675,8947879361766093471,18429537995362386143,12340094837094827511,18171447467033415595,949683106154806267]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w426,w4,w6,w128,w154,w300],[w335,w267,w6,w154,w224,w318],[w286,w267,w4,w6,w154,w318],[w266,w267,w4,w6,w154,w318],[w336,w267,w4,w6,w154,w224],[w267,w4,w6,w387,w224,w318],[w249,w267,w4,w6,w224,w318],[w267,w4,w6,w128,w300,w318],[w359,w267,w4,w6,w128,w318],[w335,w267,w6,w27,w224,w318],[w286,w267,w4,w6,w27,w318],[w266,w267,w4,w6,w27,w318],[w336,w267,w4,w6,w27,w224],[w267,w4,w6,w300,w224,w318],[w267,w4,w6,w300,w318],[w359,w267,w4,w6,w224,w318],[w359,w267,w4,w6,w318],[w6,w128,w330,w358,w224,w318],[w4,w6,w128,w358,w224,w321],[w6,w128,w300,w330,w358,w318],[w6,w128,w330,w358,w318],[w4,w128,w300,w301,w358,w318],[w302,w4,w6,w128,w300,w318],[w4,w6,w128,w300,w358,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 165 [12370057500486739026,2158281812842595279,6323581280211750748,6195248650415596255,3255531582112377771,3311780967854615467,5561369201898916779,12370067796249983668,15195080469125777103,11569527346569227765,4408447390960188028,1023956347859479381,17920073250247398111,10055318322531676971,10055373782551155423,13311131121283416543,16387805165279960888,8970197987795728560,3310629303996633823,18001696848058965901,9216607081983585140,15194918449528384318,3131392501851321594,2161396727262424059,16348063546318446365,13209054605890150192,924046180859379634]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w4,w6,w128,w358,w321],[w359,w4,w6,w128,w362,w318],[w267,w438,w6,w128,w224,w318],[w267,w438,w6,w224,w318],[w267,w283,w4,w128,w224,w318],[w267,w283,w4,w224,w318],[w426,w283,w4,w128,w224],[w267,w437,w6,w128,w224,w318],[w267,w4,w6,w128,w388,w318],[w389,w267,w4,w6,w128,w318],[w267,w4,w6,w128,w429,w224],[w426,w267,w4,w6,w128,w224],[w447,w267,w6,w128,w224,w318],[w335,w267,w6,w128,w224,w318],[w286,w267,w4,w6,w128,w318],[w266,w267,w4,w6,w128,w318],[w430,w267,w4,w6,w128,w224],[w336,w267,w4,w6,w128,w224],[w267,w4,w9,w128,w224,w318],[w267,w39,w4,w128,w224,w318],[w267,w4,w6,w320,w224,w318],[w444,w267,w6,w128,w224,w318],[w444,w267,w6,w224,w318],[w267,w453,w4,w6,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 185 [12747635225921526571,12806188618070605746,15195016693931950008,18072937554654050493,10023937412232620077,10029003937117323151,12241311051575190239,6709786665804753082,13097275905456112351,3312597511944678904,17920073105790350190,13169333513942691101,3310396372590176440,3311050821515534328,14042058908856672126,14930966442309187760,10050959039194017273,16084169421471322847,3995501609876322769,10583331152246399711,16080657425728482804,16093945267353416241,3312928449239053746,18213366121261902780,17639788243163524653,16122374284204046637,13822074109689723330,16347852117490740728,14640623645486493181,17500986150304493048,16946469953237167600,16077619767487189787,3312277538489627378,16120122462393524091,16427147011057120498,16347832672018363058,17500906985416209356,3312600879202250230,159]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w267,w4,w6,w128,w333,w318],[w267,w448,w4,w6,w128,w318],[w267,w4,w6,w128,w224,w269],[w267,w6,w128,w224,w318,w269],[w440,w267,w6,w128,w224,w318],[w267,w439,w4,w6,w128,w224],[w267,w4,w128,w224,w318,w325],[w326,w267,w4,w128,w224,w318],[w267,w4,w6,w370,w224,w318],[w267,w277,w4,w6,w224,w318],[w267,w4,w6,w224,w318,w331],[w526,w267,w4,w6,w224,w318],[w267,w427,w4,w6,w128,w224],[w267,w427,w4,w6,w224],[w267,w4,w6,w128,w318,w432],[w433,w267,w4,w6,w128,w318],[w335,w267,w6,w358,w224,w318],[w286,w267,w4,w6,w358,w318],[w266,w267,w4,w6,w358,w318],[w336,w267,w4,w6,w358,w224],[w267,w437,w6,w224,w318],[w267,w4,w6,w388,w224,w318],[w267,w4,w6,w388,w318],[w389,w267,w4,w6,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 180 [3599185335008375263,18154818759439348447,14928852368071842861,13745795162330084063,17514268044323400498,18082761328609668909,16107737575499751213,16111959718350729922,12880216592997727394,10583428286173282239,18384220946221903354,17527778821144764387,4325476543085140013,8277382116439941115,12948657177882505905,11923547195829106879,12785590769003746015,16082921476125831407,18425495870846661379,3109504595913560125,3137793077762236299,3110610220988367839,18426672418928816863,16658251762517372989,10393744661232483115,18159604070535005151,16077338284474235181,4467012138022335201,3310167575306826992,17371473783289532206,3548266696814567741,17587646634122273503,4466730665910686013,16108019289132337921,5628921091148953107,16107979480618778099,11760554352176935955,472948795578]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w389,w267,w4,w6,w318],[w267,w4,w6,w429,w224],[w426,w267,w4,w6,w224],[w447,w267,w6,w224,w318],[w267,w4,w463,w6,w224,w318],[w335,w267,w4,w6,w224,w318],[w335,w267,w6,w224,w318],[w286,w267,w4,w6,w224,w318],[w286,w267,w4,w6,w318],[w267,w4,w6,w224,w391,w318],[w266,w267,w4,w6,w224,w318],[w266,w267,w4,w6,w318],[w267,w4,w6,w392,w224,w318],[w430,w267,w4,w6,w224],[w267,w4,w6,w224,w318,w527],[w336,w267,w4,w6,w224,w318],[w336,w267,w4,w6,w224],[w267,w4,w9,w224,w318],[w267,w39,w4,w224,w318],[w267,w4,w6,w224,w333,w318],[w267,w4,w6,w333,w318],[w267,w448,w4,w6,w224,w318],[w267,w448,w4,w6,w318],[w267,w4,w6,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 305 [17549273936110743711,10020004580417052733,279004067852181983,1242428364806551739,13308668449367044323,10030513807467002536,13852495341378477555,4224907657363784671,12914093780707983247,18414952980203781618,10070398390356648253,13768594644302369759,2584804768413269496,4463968984327405042,2242229347251387218,17952438290107278303,14970596260180894269,2584795701144591870,2585061767744929278,2539450969993985535,17596653580242903519,17812826375071945533,6089779259459489309,16133862883839573711,1029692501725673779,16123799259559179231,2161503382844341555,4890649976604188654,16275785044452457970,17922274020244781663,12963811930009209641,4589927446617406962,17961445497951962079,13308681950378046249,17303920465172889528,16105503357419855645,4466801033770564419,4465533701578809316,4845666351293113268,233607892063807502,12266332305424724959,16363052923529148955,16076473201311216048,16083572387382947923,17491721327659053603,17515974442849915965,4914382935130584381,8448176017567001404,4890675571618354143,1023076552657944062,16083114870355255083,16074259609744701971,4465375115260116531,4463966991461069812,16101844157530890053,3988188662806867]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w267,w6,w224,w318,w269],[w440,w267,w6,w224,w318],[w267,w439,w4,w6,w224],[w267,w4,w224,w318,w325],[w326,w267,w4,w224,w318],[w267,w4,w6,w224,w318,w432],[w267,w4,w6,w318,w432],[w433,w267,w4,w6,w224,w318],[w433,w267,w4,w6,w318],[w6,w128,w455,w358,w224,w318],[w369,w4,w6,w128,w224,w318],[w4,w6,w128,w358,w224,w456],[w389,w4,w6,w128,w388,w318],[w426,w4,w6,w128,w388],[w395,w4,w6,w128,w27,w318],[w444,w6,w128,w154,w27,w321],[w4,w6,w128,w499,w300,w318],[w396,w4,w6,w128,w27,w318],[w438,w154,w300,w27,w301,w318],[w477,w302,w6,w154,w27,w318],[w400,w302,w4,w154,w27,w318],[w478,w302,w4,w6,w154,w27],[w4,w154,w27,w362,w528,w318],[w267,w4,w6,w224,w401,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 194 [18157260199506883551,10023758344192994187,13308621285216689147,12878253934677833919,16108019320270818866,13308211524796283731,17565514035123827135,10021703189857780285,12804264935923465715,4464531640931972033,13009645861075827748,10024635263105939633,4890736838188457771,13312562093388445875,12749612173739212728,13642493967708863986,3137755477881592719,10035422444569463595,12989140805810593531,12876275954031442111,17724761024498286520,10056802966863324957,11756697349793111822,206956889856617978,14030900604092984131,14049740518874958657,17756837077287027442,3242923717174490429,3314384370251426335,18]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w354,w4,w6,w311,w401,w318],[w267,w4,w6,w154,w401,w318],[w354,w267,w4,w6,w401,w318],[w267,w4,w6,w401,w318],[w129,w354,w6,w154,w317,w318],[w129,w354,w6,w317,w318],[w267,w4,w6,w154,w311,w318],[w129,w354,w4,w6,w154,w319],[w354,w267,w4,w6,w311,w318],[w267,w4,w6,w311,w318],[w129,w354,w6,w311,w317,w318],[w129,w354,w4,w311,w312,w318],[w129,w354,w4,w6,w311,w319],[w129,w354,w4,w6,w319],[w129,w354,w6,w154,w330,w318],[w129,w354,w4,w6,w154,w321],[w354,w267,w4,w6,w300,w318],[w359,w354,w267,w4,w6,w318],[w129,w354,w6,w330,w224,w318],[w129,w354,w4,w6,w224,w321],[w354,w4,w6,w300,w362,w318],[w129,w354,w6,w300,w330,w318],[w129,w354,w6,w330,w318],[w129,w354,w4,w300,w301,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 170 [3310966735173975631,17922842938121860129,3688780115969517117,15056434483267799978,16077346422823206387,13344692547388700977,15921178917837983986,7367315474262764357,7196486858652323723,4464041664121482740,4135394673829827974,12746126194582478606,12301087577025359352,15437768585709063051,9216121833087011723,18114568396075113982,16138154441816663613,7196746894131723363,13646996994801578431,13623337138600980968,17527942538249433778,13081779309164814288,16089974842819735786,3313544175913972083,1120602447194913917,18001696750065268685,18098721284551550781,16077352397118586355,13344692547388700977,4466395311411810546,60739395182375]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w129,w354,w4,w6,w300,w321],[w129,w354,w4,w6,w321],[w359,w302,w354,w4,w6,w318],[w129,w335,w354,w6,w224,w318],[w129,w354,w286,w4,w6,w318],[w266,w129,w354,w4,w6,w318],[w336,w129,w354,w4,w6,w224],[w267,w4,w313,w224,w318],[w267,w4,w6,w311,w224,w318],[w129,w335,w267,w6,w224,w318],[w129,w286,w267,w4,w6,w318],[w266,w129,w267,w4,w6,w318],[w336,w129,w267,w4,w6,w224],[w267,w4,w6,w224,w403,w318],[w267,w4,w6,w404,w224,w318],[w335,w354,w267,w6,w224,w318],[w354,w286,w267,w4,w6,w318],[w266,w354,w267,w4,w6,w318],[w336,w354,w267,w4,w6,w224],[w129,w354,w6,w317,w224,w318],[w129,w354,w4,w6,w224,w319],[w529,w154,w404,w27,w224,w318],[w354,w4,w6,w298,w300,w318],[w530,w154,w482,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 124 [16139541600475599583,15194889222704182131,1139677550745872573,17941864946378912445,12389734578752257295,16083092939262069236,17921639170246046835,3675550792064137021,1359867682804894634,17922483596487221156,18124241857371129661,12836067377349110699,18100580388884662970,17970452293479789535,16117070399256875565,13454260754219448866,8349570552488451914,8349622025645862392,17706378811179782393,2369955929073663072,7380307204421470222,34924]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w520,w6,w298,w154,w27,w318],[w531,w6,w79,w300,w27,w318],[w532,w354,w509,w4,w5,w224],[w126,w508,w509,w4,w5,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 547) (nx := stop_x_4) (decHints stop_P 9 [3396872936678713026,418236]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ (((stop_d_5_7 ++ stop_d_5_8) ++ (stop_d_5_9 ++ stop_d_5_10)) ++ ((stop_d_5_11 ++ stop_d_5_12) ++ (stop_d_5_13 ++ stop_d_5_14)))) ++ ((((stop_d_5_15 ++ stop_d_5_16) ++ (stop_d_5_17 ++ stop_d_5_18)) ++ ((stop_d_5_19 ++ stop_d_5_20) ++ (stop_d_5_21 ++ stop_d_5_22))) ++ (((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ stop_d_5_26)) ++ ((stop_d_5_27 ++ stop_d_5_28) ++ (stop_d_5_29 ++ stop_d_5_30)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_7 stop_l_5_8) (LevelN_append stop_l_5_9 stop_l_5_10)) (LevelN_append (LevelN_append stop_l_5_11 stop_l_5_12) (LevelN_append stop_l_5_13 stop_l_5_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_15 stop_l_5_16) (LevelN_append stop_l_5_17 stop_l_5_18)) (LevelN_append (LevelN_append stop_l_5_19 stop_l_5_20) (LevelN_append stop_l_5_21 stop_l_5_22))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 stop_l_5_26)) (LevelN_append (LevelN_append stop_l_5_27 stop_l_5_28) (LevelN_append stop_l_5_29 stop_l_5_30)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 724 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w14,w154,w27,w358,w224,w269],[w129,w14,w154,w27,w224,w269],[w354,w14,w154,w27,w224,w269],[w394,w14,w154,w27,w269],[w14,w154,w300,w27,w269],[w126,w154,w27,w153,w224,w269],[w154,w27,w153,w225,w269],[w6,w128,w154,w27,w153,w224,w269],[w6,w128,w154,w153,w224,w269],[w129,w6,w154,w153,w224,w269],[w6,w154,w300,w27,w153,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 438 [4679719740043893555,8210538976703004431,2177410947966300387,3112831989097116459,15110468639265068863,11212611772868529968,15112161915124756755,17523983006105188306,4014882510773547909,2248155152406753971,13380203330781319409,6987686150428340498,10662623811441259791,12878194176526594335,6857207753281174210,1228955410214096384,586073842362462738,4171048347853004834,2950669246137507854,13064832134284316192,12745885319006175465,2493623244580589063,144591078626108195,3995000905396355346,9647048090194211342,10282201850878996920,3125252843969314856,16934891955111911936,17525703077693418272,3105707567617276017,14263397613795996131,9304304949811869468,2055417360881818638,12930383578817217967,2025643586762225797,12818103752930325303,1982060717028224817,16391831095256242995,2925971083560694448,17994169870431871746,556123563334103926,2531273245677716227,841168959]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w6,w154,w27,w480,w153,w269],[w6,w154,w27,w356,w153,w224],[w6,w154,w27,w356,w224],[w126,w154,w27,w225,w269],[w126,w247,w154,w27,w269],[w126,w6,w128,w154,w27,w224,w269],[w126,w6,w128,w154,w224,w269],[w129,w126,w6,w154,w224,w269],[w126,w6,w154,w300,w27,w269],[w126,w154,w27,w358,w224,w269],[w510,w126,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 448 [3400466799690395699,8897849767951041058,2537408005213979107,1738724911110762802,1014208320911934337,3536207736648905394,901630730971362273,9507694852534489016,16973981285763265059,12693431728429131803,12806132742080082446,7490117403609671809,16177631422444504818,16681816922412687392,144258159517777424,1765887934891692576,4001316444416183678,13361926865420058911,941524486091764145,16725062186181965659,13900391553498575296,13266621267854495370,14449446583457137073,12906035717416426625,12804264921156138865,1949550355496538869,9347251297991755803,17794253385893640974,16285117467807040027,2452380569744581425,8870918060038300419,12818127013777899643,9347362733430086449,4014880467805830968,2320236688835842803,3110633925700954931,11177415897151812066,13266298869136888194,12806128141437297281,3082857085472280193,434]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w533,w126,w154,w27,w269],[w534,w126,w154,w27,w224,w269],[w126,w481,w154,w27,w224,w269],[w126,w128,w154,w27,w224,w269],[w126,w128,w154,w224,w269],[w129,w126,w154,w27,w224,w269],[w129,w126,w154,w224,w269],[w126,w154,w27,w248,w269],[w394,w126,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 417 [9725100212724303906,1949638344830943520,2918809439591075336,2315428624199639422,1013521851774857856,12792519279046106664,868119481696825623,9345216733379670241,12691181619043175923,1738871656735190817,951142296523485569,1220773583495696248,2034972318703350047,13456791612298900396,17490504178335425273,16777584147290863782,1057387115924599472,7430370670469105055,9831674126509059323,12432376471773284479,10591727331344089544,2160261929235360940,12042056709638499463,10343352730508773263,14204103277376183432,1293453322868249082,12759580625119347171,13245879121841167922,10588952103821243057,15220882076929325960,12876551282721269746,1296297700520590321,3112391653349323475,1983865953897558707,15602614374537632648,15183807174392592514,16783652159608419058,16285149353381858817,14407763923342343814,12747609174423495168,16761006005581450889,3007139973325949360,16293607598223073560,14448156456459035264,11268650]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w126,w360,w154,w27,w224,w269],[w361,w126,w154,w27,w224,w269],[w126,w154,w300,w27,w269],[w359,w126,w154,w27,w269],[w126,w154,w270,w27,w224,w269],[w363,w126,w154,w27,w224,w269],[w6,w128,w154,w27,w225,w269],[w129,w6,w154,w27,w225,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 425 [1986917261754151347,13891268077763203295,12912580862752751888,12616872779577426466,3133233392452694712,13236502486290956770,10439092732782783266,9358260677783350333,9232417685159196734,899461769701368562,17489871956766888204,9404046569457089432,3536083419993832216,13554578944301968398,9380887089608046050,13182943754761908783,12745885320604232620,3108321231998431017,9433634819063090723,2378217438457235488,4476825367943495907,2860538550673579948,8146004724175502094,16221449915739464049,12403681696107639217,2499533124096471339,16226998451939914287,3603778074063091762,2427687824438472483,13772965463722105630,2729517965993226522,16973705378387227079,14419451241755581576,16937678226729933697,9349773859499381215,2159507200026982427,1979080370502617129,9347064615687796763,12807868914115222299,1016548745913940409,13266339755085324728,1982381762451046833,12215594267]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w6,w154,w281,w27,w269],[w128,w154,w27,w225,w269],[w154,w27,w358,w225,w269],[w129,w154,w27,w225,w269],[w354,w154,w27,w225,w269],[w154,w281,w27,w269],[w247,w6,w128,w154,w27,w269],[w129,w247,w6,w154,w27,w269],[w129,w6,w128,w154,w27,w224,w269],[w129,w6,w128,w27,w224,w269],[w354,w6,w128,w154,w27,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 446 [1017898844138016034,7489734718784413851,13382922252432050287,1953200072048622005,17645686159061302824,13302293056987164553,13915064283474815886,8037229473600191761,4412825906913820301,15263193650630790063,11092621231377973699,9786799079286171675,17419658494614419704,9866009428821023552,13447731962604270315,17938104394517153809,9921914321281838985,11033247197963676541,15067657696444137371,13767083761538299863,15577256047153822204,15551413127095252951,3277919967243325879,16973707023677122685,4505024051144460728,17503328955992243391,9588126074310617290,17995433896597576990,3155841019585204154,11174014082626603970,6646618969260342460,14437233127772127680,14377649969033059457,12804229520173849733,9347251270711363713,1949497568849414172,8582555226986748764,9014942913555183643,9832187946484849499,1981832018612303899,6562009704261583576,9943454357475417884,17469237223396158811,1084858501194223595,4481839070102892753,2006061297511559963,2159809389959785243,12913986992999481194,4125116230953282354,15963604771822666015,15478371298688431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w354,w6,w128,w154,w224,w269],[w6,w370,w128,w154,w27,w224,w269],[w6,w128,w154,w27,w279,w269],[w277,w6,w128,w154,w27,w224,w269],[w277,w6,w128,w154,w27,w269],[w6,w489,w128,w154,w27,w224,w269],[w6,w489,w154,w27,w224,w269],[w6,w128,w154,w27,w224,w334],[w294,w6,w128,w154,w27,w224,w269],[w294,w6,w128,w154,w27,w224],[w294,w6,w154,w27,w224,w269],[w294,w6,w154,w27,w224],[w6,w128,w154,w27,w358,w224,w269],[w6,w128,w154,w358,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 498 [13092193980654942299,1296088772166513141,11664191514147838856,18352126670822647549,6560888917891080186,12808535561529962719,13779640464646522313,13096966559113160176,1013036901720595961,1072136803578482191,14450581646269488156,15465887907197947386,2061272203819735538,12817133617432960034,13962766045760069114,12809960404287223793,13962781534408001982,17897865334542367153,1034435997475141685,2736423624037748383,12404587240052513947,15265076142457484719,17915846993025956851,2013322199567170333,16134989811820655567,8943573606468547777,18092044649512419599,17422089050242797471,15042259335304248093,14029470131128044656,14037967161297981889,6632934799537717936,17422095657279949979,13910506728595430410,1004802766100569114,16268866265477328075,11178668602787291057,648437871991177647,1016735933217615867,13962762701899739359,15740607416006090225,2021003655532491731,17662991259528997660,3103474660723858717,17641127011865976619,3106060629834489117,10352679268744211468,12876868682364251125,2047763430971743730,15122853821387296540,11321479706187788983,4163420353798258887,14250146856481921473,2165276340514393776,872603476593224491,8897718945136249884,13963913949512589084,14029470139481178305,1012215154508677312,15122836915039894223,3102114956200493261,17352318645460282124,17420170481991880221,2025677522652048154,17488235668684217405,16122026580580098010,16275758550928454881,16105188407655674550,3116764591137290209,18077976249442035123,8210568866156035613,16275743526079922403,16094719505741101197,15122925859282681825,1084904680728147382,17430548719915296185,277056988061469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w6,w128,w27,w358,w224,w269],[w6,w128,w358,w224,w269],[w6,w128,w387,w154,w27,w224,w269],[w6,w128,w154,w27,w248,w269],[w394,w6,w128,w154,w27,w224,w269],[w394,w6,w128,w154,w27,w269],[w6,w128,w360,w154,w27,w224,w269],[w6,w128,w360,w27,w224,w269],[w361,w6,w128,w154,w27,w224,w269],[w361,w6,w128,w27,w224,w269],[w6,w128,w154,w300,w27,w224,w269],[w6,w128,w154,w300,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 461 [1983821458407797219,12876268220430021043,17578076230503052721,4013481013657180957,17946619372700294926,17488008602730065693,12914101803707236125,9347363657939358193,11465593983745098168,18226595178879840735,17946751185315658525,648433356486204189,16131645340479597563,3310906369003962097,3603688028448677632,6630057244496167647,282325740387680527,861316586309284444,10281858807050133339,12745005725785635051,5777538766524587144,16551223555875069787,13798847959344606192,2030338319534113221,25963353726190303,6572431971769447004,11461198776509137631,3080562592896370110,15197586451648240648,2157823107696158963,11542151618813123501,17780704107552759643,4412836002026953744,3310358598247452940,14928271877784707024,1521982601020961216,1222358822514901291,3106405307512852267,15181882575019952271,17997244005464847027,13024936934933998348,13387445433098947001,3106514159370690354,6570165876542321951,16203788800594222171,16550941502716762242,3106405195764056753,16335403431104830459,12889547788764916497,9350547910840989826,11194641617033898795,14540357062235202076,1359873969513762321,12401841547291833010,13836682921678486845,12817034730157498149,127528913911881203,17731480440465846956,15345857042096250844,17867401724027305900,13794481633975709730,16275775531396508658,3312981227307136437,9165879921952644017,2071987819928269501,18307941524726465823,61741]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w359,w6,w128,w154,w27,w269],[w535,w6,w128,w154,w27,w224,w269],[w6,w128,w154,w270,w27,w224,w269],[w6,w128,w154,w270,w224,w269],[w363,w6,w128,w154,w27,w224,w269],[w363,w6,w128,w154,w224,w269],[w283,w154,w27,w358,w224,w269],[w129,w6,w154,w358,w224,w269],[w354,w6,w27,w358,w224,w269],[w6,w387,w154,w27,w358,w224,w269],[w6,w154,w300,w27,w358,w224,w269],[w6,w154,w300,w27,w358,w269],[w359,w6,w154,w27,w358,w269],[w6,w154,w27,w388,w358,w224,w269],[w6,w154,w27,w388,w358,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 483 [16041626070462154924,2512827295514082996,13842970969645368752,18068936256601136138,3125765800319523929,16275775532152447516,3959630671821807094,6985582333946243883,3653083419375778831,14110862621851760321,13816956527373762832,16076972357485445346,16203701509658775842,2025636603218623360,12745499392167779389,13244823842367611333,16076825904242622389,1309984205575469826,14068631451304136220,7430360796180393457,1359853110735516221,2513003215078683087,2512970231692058502,16076777743759661880,3535819508770797858,2032036147879484430,14469799597293297442,12759506006380129777,13962600425323572722,13294874249569975857,12923980245445598081,17357878962125518261,16087125304281113133,3113062862230338594,17703899909742011103,13343938861010334577,10588907322576320641,12912577572700379995,951868240931533490,9345843559652875099,3330745295968514488,1959825270787727147,1089296847187075295,18405960447299547228,3116757938545302512,3684281904333702159,1959940067798736667,16275828025196279539,17849933521329831737,18105365449518478144,3310903165799103275,1963835183050404691,3311061564558521784,13780788024867236707,3706213950784663986,3112879267558143503,3310629726572720863,4680343781280692386,13295103166099172851,17535639858496614625,4014874467065130781,16081002637498257182,247928666418]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w389,w6,w154,w27,w358,w269],[w6,w154,w27,w278,w358,w224],[w6,w154,w27,w278,w224,w269],[w6,w154,w27,w278,w224],[w285,w6,w154,w27,w358,w224],[w372,w6,w154,w27,w224,w269],[w129,w6,w154,w27,w401,w269],[w129,w6,w154,w27,w311,w224,w269],[w129,w6,w154,w27,w311,w269],[w500,w6,w154,w27,w224,w269],[w6,w154,w27,w501,w224,w269],[w129,w354,w6,w154,w27,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 509 [1095319582957640475,16082831333556722484,6571821626841336866,4193659579050473395,2512781756465033763,206943145189474749,13772816032260928304,17522146136542819765,16087125295959606061,1084390229765143090,1148686252401691775,1084272331935190148,12755002470965309647,6601164441131946674,13890244036861365339,3112201415277353417,11194836977439524291,882986661633264691,1960037744728280315,12740418483712477103,9867652567418337409,16094514314395574751,11244433793764871970,6582926704391500511,5993711879895298828,12974602482693914867,3133233762964320463,16082831333556693747,16083957021086432802,12890247005765579266,12541946289239308729,4158444445816993203,1953304513447374604,6571649255178177548,1959923509381340251,15051905372140593375,8012380801309227442,3581120030564340156,6583069882461662707,13097227148940508027,15109717177863585465,1959957738652823991,11664105029651718367,2175999049082932785,575953736163586843,4553947583817128731,12913992447573377759,15236436989187980082,3524944332429144288,15191118606818194883,3310940882953363895,14038251772849265684,14351612135791686384,15191434046400282822,13245299468989027031,3249841005574275762,1856285456975676127,1058563354591933203,16072234585967824107,3693760251988772833,6571437438440528731,92556348284763]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w129,w354,w6,w154,w224,w269],[w129,w354,w6,w27,w224,w269],[w129,w354,w6,w224,w269],[w129,w6,w387,w154,w27,w224,w269],[w129,w6,w154,w27,w248,w269],[w129,w394,w6,w154,w27,w224,w269],[w129,w394,w6,w154,w27,w269],[w129,w6,w154,w300,w27,w224,w269],[w129,w6,w154,w300,w27,w269],[w359,w129,w6,w154,w27,w269],[w129,w6,w154,w270,w224,w269],[w129,w363,w6,w154,w224,w269],[w354,w314,w154,w27,w224,w269],[w354,w6,w154,w404,w27,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 490 [9653745205898527455,4553948133888209519,16072925833300171566,1034565872510338882,6616058000428088911,17428812008032107791,8012795776989076275,10805010148156463922,14696968637260176179,16115055888794589979,3115438571619826498,3313878427083944627,17416491911715413988,3665900356546704274,3653268318295613244,6583107024298500907,3124320528835302111,1997893247955377019,18094332462456001247,3472376652973011640,16084561672533295196,16937616553782129490,4984905232107372589,6594063851535392603,17498779293058263085,15192248285541587947,6629399831284733362,17705259650610548863,13900366859286045997,3310398332725143029,12718030873390162452,13199818903677432037,10339471491352724917,17893609855238923710,17709001737196311853,3310629346667636013,4327707673541422500,3313333069599945219,3310624231429038947,3581260768144973765,3311049205534079855,12911111477975184196,16083149277105418943,13094165007555474482,4557391254503764693,2175998523803971587,4818626318099280667,12768469893314174773,1018062768889205426,3279394252994580779,6591909944028396845,13238422223149824859,3522152126672450231,16216954434585957169,17703900708651250480,15191120048428414253,3310939237208089015,3398860350809799573,17535665705925653175,3310398296216722289,3868982266346429190,5836050366876487518,6567987639905018715,13100602304776494387,1601244867673989]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w492,w6,w154,w27,w224,w269],[w354,w6,w154,w487,w27,w224,w269],[w6,w154,w487,w27,w224,w269],[w354,w6,w387,w154,w27,w224,w269],[w354,w6,w360,w154,w27,w224,w269],[w354,w6,w360,w27,w224,w269],[w354,w361,w6,w27,w224,w269],[w354,w6,w154,w300,w27,w224,w269],[w354,w6,w154,w300,w27,w269],[w359,w354,w6,w154,w27,w269],[w535,w354,w6,w154,w27,w224,w269],[w354,w6,w154,w270,w27,w224,w269],[w363,w354,w6,w154,w27,w224,w269],[w6,w154,w482,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 453 [3101954354711492620,14534735366372133980,9277636084408431072,13238249430311046924,16337306525007660469,2157641031677436096,9841482680667691978,15231982497252422443,8126553047698555085,9862127776763654835,1563202141441822476,8897753299472480707,908772801712511835,13893236424055728913,15181848416591333813,1085101362897604813,9524538960063759812,1207628235017416927,16096138350831834104,16131082817224111202,6569358718188507746,11284995488194141083,12910574327964636593,3137000480258884274,6582902744879904015,11253136322838994475,12877401413137785179,12760309395156050149,6209887035624901061,16779601333344921011,16935156645578732209,17658495358847704156,15970940714806631248,13098071780931101407,3152798462605548325,3312545057926753058,17705074350556366998,15561550120777131565,3110778077077319155,17360774455795709455,13384333949580072493,13118854189618886069,15987205788915527909,3687078288485184227,17525465545870853647,1093015456151983149,6647154256335626486,11176821642585395440,5833586336673041426,6989505322967366491,16586183547825682460,12921106405220004291,1017968696676409586,16287145868991001120,2450557190517236224,6582948936216330111,6582948936216330111,21991474372411874]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w6,w364,w154,w27,w269],[w394,w6,w360,w154,w27,w269],[w394,w6,w360,w27,w269],[w394,w361,w6,w27,w269],[w394,w6,w154,w270,w27,w269],[w363,w394,w6,w154,w27,w269],[w6,w154,w27,w373,w224,w269],[w409,w6,w154,w27,w224,w269],[w406,w6,w360,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 445 [517342802607107995,8042216151944040671,13511326149351422080,6623099277871929785,3310398301649438130,16857662657735531287,3311752899974880091,6281947233218694967,16112643028022620895,6849397083492710514,6561201735328969442,2486650161990764576,4818753942063095336,6602327572669214193,3311749205149990447,12745854408921391815,1216808600722848181,1021133769825526049,2174044424159552092,3274925217702604335,17356632935378325838,1301789156370998712,16310667745875928498,1005036289462166147,11195099831798080175,8587791037695433563,16078060736338398738,18141030003698077298,12695073127242095370,15505316029390148319,589393079357534690,11180236625395507036,2486611714219138203,5201083305394626336,17225690897841315618,10893636245931334434,12389932646650285586,16078577644400205602,1978051594324680834,1016671071918330611,206951190424656683,16087125441455002431,14043239772658977394,14065000243160419888,13813300984441547504,8869719585704079586,13097225008266589619,869489792582336185,15947516828514462478,13236844288432352221,12878546485085430007,17356637336388026562,1309310876528676389,13982599049967832078,16198252424947876037,3101867622378703904,14540364943505193851,32]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w361,w6,w360,w154,w27,w224],[w6,w360,w154,w300,w27,w269],[w6,w360,w154,w270,w27,w224],[w361,w414,w154,w27,w224,w269],[w6,w154,w27,w483,w224,w269],[w6,w484,w154,w27,w224,w269],[w361,w6,w497,w154,w27,w269],[w361,w6,w154,w300,w27,w269],[w363,w361,w6,w154,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 469 [869490574003925260,2166443678252534827,1012231424505381132,6567851217345280811,16078732528701276715,3102458437332312065,3312875494619397154,3112879713716771688,13381806075070231083,8875203032937640633,869805622991839867,1015424135487078881,3094184882951954731,14247630967743234243,2501670096276668640,13915404726493699870,1228657114033996320,874274524064656140,18378610690495476236,16243476848879776737,12851899108976734897,1207284318206693573,14355197552597081649,9019896247748860790,3311090426104716059,14246487821093244758,3718667291640871369,3130761173130817771,9417238780734523271,9350547912437658296,1707162489140816683,13381815932205366030,3103308950319051454,12746788829574311692,12736939207047104962,876842485059470002,12736755899096903154,7793649720139886786,3152733096164592652,8875206369647596050,2360463021468048251,3124409762824989452,13381823667336568731,12830788264179970866,6601076516458652297,8897753161249037211,11172889589007985451,13910506658888467122,3313385845386120720,1238522818686882248,13988402006539832844,3310465348474245312,12836018365849873169,7714]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w6,w154,w27,w301,w269],[w154,w27,w301,w269],[w6,w154,w27,w308,w269],[w6,w154,w300,w270,w27,w269],[w363,w6,w154,w300,w27,w269],[w6,w154,w499,w27,w269],[w154,w27,w374,w224,w269],[w6,w154,w27,w375,w224,w269],[w410,w6,w154,w27,w224,w269],[w363,w6,w154,w270,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 428 [698665018826295330,13382476097671790818,2369014512305681849,10183447507596550462,4620118735198062747,1020272690581076002,1340920598107095775,13282515759899843346,13382324106742315145,11614209192181603209,9430356224818454107,12779908462578088383,2510807342718868245,13970776608617474848,3169402927504174587,8874263568887714527,1013839885422891612,3310724284533645979,716962043011281689,9430426720203059747,661450674116169262,2860544955742609307,6565721468683817507,585505371743804194,12691952282053517346,12834796375853900261,2513003292637929765,13893824810896272258,16256894605756739104,3364437540422744875,5626985440664366770,17359140210617551884,18425843522691262528,1034433786623504941,13092829525581781772,1059953190999376127,1346308400121404395,970294001717424475,13921489293291621644,1412825145160938197,15551724321483317441,934265968861884898,16082601870147582732,870060254469100690,16072497223767765985,2360133629988974882,146266964162]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w363,w376,w154,w27,w224,w269],[w376,w154,w27,w224,w269],[w363,w6,w154,w502,w27,w224,w269],[w6,w154,w502,w27,w224,w269],[w363,w6,w381,w154,w27,w224,w269],[w6,w381,w154,w27,w224,w269],[w363,w6,w154,w397,w27,w269],[w354,w6,w79,w27,w224,w269],[w536,w6,w79,w27,w269],[w6,w79,w300,w27,w269],[w506,w6,w5,w300,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 430 [2535831785740711697,2513409025806115634,2549650851096501022,3612136562249401055,1228694901708867041,9433672237407739415,8227500524884662033,2585491570649390899,4456450451926258399,1143130984374399427,6985295894071217205,9862072353488625117,13786326831069869021,1563049193092728245,6655171322780698033,6985807458682866779,14066344473292430813,2048034551594823153,2021043940871969853,950495974118652700,14110272140353674291,2043608459776308193,908421562816704747,3682520416403788060,13271529487163645724,10583208478560673548,17452323888950206916,3311123389307040742,17992499588169212809,1012222714727016749,3009409702174626527,3513055246336367628,16551026989854755854,6569363566590188288,12877398491469822083,135686185204790517,1302152251584699166,2314885531825086978,2450207932590202459,158471382778437531,17706387600139989506,554191772667818804,3617124017322910222,16695261185222745723,12819410586028745217,3349286810674919865,1968]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w509,w5,w27,w224,w269],[w14,w5,w27,w301,w269],[w126,w6,w5,w27,w356,w224],[w6,w5,w281,w27,w153,w269],[w6,w5,w281,w153,w269],[w6,w5,w27,w356,w225],[w247,w6,w5,w27,w356],[w6,w5,w300,w27,w356],[w6,w5,w27,w537,w269],[w359,w6,w5,w27,w356],[w6,w5,w27,w480,w356]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 338 [2450232173022573027,4473168573084080049,9376633043729648395,2349509576137478879,11205432765411435010,26494835873734555,9375155295846708706,1707164087001944802,6882198948972016398,1956843862892424747,12807876816853907490,1954034477309108878,2315416015264689650,11178499563711496706,16288961173619062814,16724991890056012418,16292385119876427298,16321652109414073078,1984928080165245587,1024638404007225371,2196382278176901554,12732251320843547619,13238244771811751863,16190690400677638624,2164857561342288387,12734221565667293411,14389783351179392944,8866216248392689586,796629380781027707,16191253397244902174,11178462800444584753,9093296177339210536,34647473183751691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w538,w6,w5,w27,w480],[w539,w6,w5,w27,w356],[w6,w5,w27,w480,w356,w224],[w6,w5,w300,w27,w356,w224],[w126,w16,w27,w224,w269],[w540,w6,w16,w27,w269],[w6,w16,w300,w27,w269],[w126,w509,w5,w27,w224,w269],[w23,w510,w126,w5,w27,w269],[w23,w126,w5,w300,w269],[w126,w509,w5,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 339 [12817439030567444091,16366986711788925639,12962237186138300592,12962272462766803856,2537692057283572704,3594068111321510115,16370058121996798750,13914365694524985525,16290103838494470329,14389248241452604978,12835506017557068233,2308130986043500464,16230464948236131858,2170908814935842995,6566566088082862128,16368019622847197747,12961555578651468579,13236891972972458471,8869752684068670208,2429535745759644539,8300663124399399647,3508500982830078782,795793728169775374,2639918189007407904,2427689273477226267,698305473565917186,16071952056790489984,2175767183221633954,16697345338529153250,12902381613303402784,12906772144941704065,2166829579298087809,42438111747]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w23,w510,w126,w5,w269],[w126,w5,w27,w301,w269],[w510,w6,w481,w5,w27,w269],[w510,w126,w541,w5,w27,w269],[w126,w542,w5,w27,w269],[w126,w6,w5,w281,w27,w269],[w126,w6,w5,w281,w269],[w354,w6,w481,w5,w27,w224,w269],[w126,w481,w5,w154,w27,w224,w269],[w126,w514,w27,w224,w269],[w543,w510,w6,w27,w269],[w363,w510,w6,w5,w27,w269],[w363,w247,w6,w5,w270,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 400 [153265489783528226,11207693317013774370,9347391593198445070,1018289501703234075,17416027243009502619,12747609726606917661,11212705379883284617,2493616652410741275,11207526806463880091,6651289024085234146,2886281454781055416,13292987770152682011,2306436311937060361,155658832262105102,9368017249693604745,9367522417894752800,9349105707618147099,2995472136395367147,12826859335127039874,2889933864201756801,1982067793731850242,9725560795379075362,2315415497486634528,14022833117046368690,13969465996125516569,17441169435396280512,13266339494702973474,4472672705509985905,16695936192088252027,6630695857221828115,356363109327430252,1000410841618956770,17445575360543834146,1021224339621081604,13106067696552648783,9435289936372601105,10614730273878581682,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w363,w544,w6,w5,w27,w269],[w545,w6,w514,w27,w224,w269],[w546,w6,w514,w27,w269],[w6,w514,w300,w27,w269],[w6,w5,w300,w547,w269],[w6,w5,w270,w547,w224],[w515,w6,w5,w300,w269],[w6,w5,w27,w548,w269],[w541,w5,w27,w301,w269],[w549,w5,w27,w301,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 336 [12836879310453088290,14114849617667444513,2428030584854212834,16550975778965915422,6601170518131366656,16197358722739829516,54262787339241392,54608507460068786,2360106806596754188,6632689690854099985,153125677485392416,1017983038039138354,6601040496596590203,12788834399872388731,16191005813184345063,16191534736662312883,2861950358370602545,14537672241607020155,1014404059262524473,10932908638205591196,2349506961040486011,11216828372505192370,2315414153551837966,8897825473577609138,13382927576997357490,10932410229750556597,13236861825380937339,2309819505455931911,1017900524308918786,16293631483207954655,14114914679491461780,9377622383610965026,2504612868052669154,10532035111144253454,156548612332565474]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w6,w380,w414,w27,w224,w269],[w6,w414,w300,w27,w269],[w543,w6,w550,w27,w269],[w543,w550,w27,w269],[w543,w6,w27,w301,w269],[w6,w5,w270,w27,w301,w269],[w363,w6,w5,w27,w301,w269],[w6,w376,w5,w300,w27,w269],[w6,w376,w5,w397,w27,w269],[w363,w6,w5,w27,w398,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 391 [16752118944795204033,6987810802081646272,7826301345608888546,14389254563796857057,2371059333585154790,11212675112853470014,12758270204831497068,16630599759793388311,16320601494400035985,14424637486363894400,14033997945813518774,14455298843329939174,17474778399321890294,11199497463897669661,2328117482210094235,2462388948841933134,15577384462602873900,17357580289702764578,13989308400379687476,1360821398795738245,2173429451400024082,9375090084806433563,2954965819460427810,9430280274429159721,12780971672137838126,16292661786435777065,1814373546629186241,13236607830138139187,2798655178485341751,4015407328060815627,12733840952376064782,9922049996065124535,7862785538139402466,10428378673593847442,13387446020298358969,3008608789966037168,16310942211726541339,17392657787746685584,17447031962587015469,12869362633494666005,741088801]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w20,w154,w27,w224,w419],[w20,w154,w27,w358,w224,w318],[w129,w20,w154,w27,w224,w318],[w354,w20,w154,w27,w224,w318],[w20,w387,w154,w27,w224,w318],[w394,w20,w154,w27,w224,w318],[w20,w154,w300,w27,w224,w318],[w20,w154,w300,w27,w318],[w359,w20,w154,w27,w318],[w535,w20,w154,w27,w224,w318],[w4,w154,w27,w358,w276,w318],[w129,w4,w154,w27,w276,w318],[w354,w4,w154,w27,w276,w318],[w353,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 466 [8504457063188308982,11736356637184679694,16078942622232292863,7985987689983771058,5111833785958097763,3111421935360209123,12805722969602195507,3674970551126681137,16505119863710343132,12889076794249588211,17527682520917413428,1112696816611945856,4039463410745925432,10518473024220738271,4450365868901258972,14826096749626378179,17144601310998498829,1013996958390672384,13898350402787460976,16999713575765020173,3314016969887321542,990807095474577243,3593933457053610800,3310671031518876128,13680980389793030011,17297800270907972915,13487712105211406861,17450887944653225436,3506630584607820589,15118601610186973234,2306355189194543921,3473085086703088352,14991981522305603171,12745202548540379515,3530557582680189870,12889050465378090767,13191003995274940077,13191502318875134884,2210721710144926129,1112696356998876747,12805934652901522851,12320491761312856737,1115954735701760795,3528308064936836558,17951155696394367759,16946476385796955984,7174789594074525178,12012625944833119850,12746060063801915979,4903945842151605496,9145173]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w129,w354,w4,w14,w154,w224,w318],[w129,w354,w4,w14,w224,w318],[w129,w4,w14,w154,w27,w248,w318],[w129,w394,w4,w14,w154,w27,w318],[w551,w4,w154,w27,w318],[w4,w14,w154,w482,w27,w318],[w4,w479,w154,w27,w318],[w4,w14,w364,w154,w27,w318],[w4,w14,w154,w27,w308,w318],[w4,w14,w154,w499,w27,w318],[w126,w253,w154,w27,w224,w318],[w253,w6,w154,w27,w480,w224,w318],[w253,w6,w154,w27,w480,w318],[w539,w253,w6,w154,w27,w318],[w253,w154,w27,w225,w318],[w253,w6,w128,w154,w27,w224,w318],[w253,w6,w387,w154,w27,w224,w318],[w253,w6,w154,w300,w27,w224,w318],[w253,w6,w154,w300,w27,w318],[w359,w253,w6,w154,w27,w318],[w539,w126,w4,w154,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 440 [17691815760282895071,4908459976898702125,17855140391879369635,17434756769928379181,10735675260131996717,6944555342880766031,4916805998029358048,2308028623612755004,16162858171172511776,1009371724219023829,136234180999907407,14106964111107555600,17566377466686356589,153226990233526513,8141883944057508319,17433454026148824847,3310183110083380468,13025218522113276988,14174026571775149817,4612763337504071159,17992943068063744276,4692171251064019796,1153172728121667060,4674771761972380609,17616988845008674624,16885777749734655088,6144128225261806656,10020006020753277542,6073307209268862546,3919627993641262693,2226620495406730030,17590605928804520294,5892458626199223341,5933147864475751493,2120186199051482182,11912736857500562995,4939194616387322591,7389097130440455453,3329960149955255722,13019989585434661515,5425486325631706788,23700147947670352]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w518,w126,w4,w154,w27,w224],[w4,w154,w281,w27,w153,w224,w318],[w4,w154,w281,w27,w153,w318],[w4,w6,w128,w154,w300,w153,w318],[w359,w4,w6,w128,w154,w153,w318],[w539,w4,w6,w128,w154,w27,w318],[w518,w4,w6,w128,w154,w27,w224],[w6,w128,w154,w320,w153,w224,w318],[w357,w4,w6,w128,w154,w224,w318],[w4,w6,w128,w154,w153,w279,w318],[w277,w4,w6,w128,w154,w153,w318],[w4,w6,w128,w154,w153,w224,w331],[w518,w4,w6,w154,w300,w27],[w518,w4,w6,w154,w27,w480],[w126,w4,w154,w281,w224,w318],[w552,w126,w4,w154,w224,w318],[w126,w4,w154,w281,w27,w318],[w126,w4,w154,w281,w318],[w126,w553,w154,w27,w318],[w126,w4,w554,w154,w27,w318],[w126,w4,w554,w154,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 419 [2352978344210948471,12691660886580160032,14584389292597697542,14394313253670530739,309522024142429987,14024927824735899950,16088396030969837771,17662928794645627840,16088366458811245609,4950894365811978769,307748039372331202,5891956705229141403,3311408087140987845,2048226195666564284,10055169673805295903,3934847781055764657,4676146144339120982,13308762191173069300,4909175404920779032,7731356109675713570,4183249638148868,991918115354968796,5425523931025900192,16972812672518294411,5425435305535335242,14601732570101629152,5377548760341488579,11863788342717976832,13971294280551021732,2913586800293561293,16573844772177725442,1225821765874535491,5404401322107889174,4371372797604842506,336152702121673218,6776310236134548510,15256262803940]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w126,w4,w154,w27,w555],[w126,w4,w6,w128,w154,w300,w318],[w359,w126,w4,w6,w128,w154,w318],[w126,w6,w128,w154,w320,w224,w318],[w126,w4,w6,w128,w154,w279,w318],[w277,w126,w4,w6,w128,w154,w318],[w126,w4,w6,w128,w154,w224,w331],[w126,w438,w154,w27,w224,w318],[w126,w4,w128,w358,w224,w318],[w389,w126,w4,w154,w27,w318],[w426,w126,w4,w154,w27,w224],[w126,w556,w154,w27,w318],[w126,w4,w154,w27,w557],[w533,w4,w128,w154,w27,w318],[w533,w129,w4,w154,w27,w318],[w126,w154,w320,w27,w224,w318],[w126,w4,w154,w27,w279,w318],[w126,w4,w154,w27,w224,w331],[w129,w126,w4,w128,w154,w224,w318],[w129,w126,w4,w128,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 372 [1218120280229823462,14258746367178827326,307666783370489692,17726666534728048450,129411278603839046,2145824262386926052,1055361109359093535,7301537041719944772,5996482124598059830,17689070095490409230,13308670759262805037,1535804895277024440,10031971257575322417,6153656613108794162,16597244932001770065,1225821765874535491,1030414736759744022,4487377526874577439,8943661451151918561,16412309174387272520,10097787541064793472,11836531582030858916,10135996287276725275,12805934635573611554,15119118777407130273,1217938023615766113,8970059048896939534,14700875407026888038,15195000007752573408,2273022660143236097,1294255024382288154,1307120172754195167,18171460582200061425,16090567560312906739,2185463366607745746,8949732148628389034,953102]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w126,w4,w128,w154,w300,w318],[w359,w126,w4,w128,w154,w318],[w126,w128,w154,w320,w224,w318],[w126,w4,w128,w154,w279,w318],[w277,w126,w4,w128,w154,w318],[w126,w4,w128,w154,w224,w331],[w126,w4,w154,w27,w401,w318],[w129,w126,w4,w154,w300,w224,w318],[w129,w126,w4,w154,w300,w318],[w359,w129,w126,w4,w154,w224,w318],[w359,w129,w126,w4,w154,w318],[w129,w353,w4,w154,w224,w318],[w126,w353,w4,w154,w224,w318],[w129,w126,w4,w154,w224,w401,w318],[w129,w126,w4,w154,w401,w318],[w129,w126,w4,w154,w311,w224,w318],[w129,w126,w4,w154,w311,w318],[w129,w126,w4,w387,w154,w224,w318],[w249,w129,w126,w4,w154,w224,w318],[w126,w4,w154,w482,w224,w318],[w558,w126,w4,w154,w224,w318],[w126,w4,w154,w482,w27,w318],[w126,w4,w154,w482,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 485 [14712994164002563333,14069020370678918647,17524033350830730743,13897893005806746637,15194907390613669203,8955342422041222947,4327384332297434399,2517762888802975556,5788567332964066428,11465176387685959626,13897963681147122117,16104007971896804965,1117158685312012226,3310645587775139320,17602257296302242973,16136951394633493805,15194894965700414674,2253062586099431373,5172330431194092021,8970286600514654708,17357682192330707679,16081841864472206893,2268707335469253602,14259204897080068033,2047433342128746999,11212605372722832095,5405650306774807432,8949541635499985739,3312355749141697541,4204314636215579534,6393672069816573781,16347847538387249678,3726439180315536891,10083047162090020676,4226063298657922955,6179184267880870979,14042041476674718517,12746216889980171600,11665883840034077688,16411656265194190142,1953229746614235568,3311689828379194079,3730942779940558095,2246716715050961732,6141318567475263475,12253829153133911839,10020004438678121971,16108073143196922223,3261866126127707890,19338967682149227,2315905755800650812,179018618837947392,10037121392866297134,10055201181504955275,7071180056965723196,17530796183315398,135686365827440657,3206320775873413604,598143454300162]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w126,w524,w154,w27,w318],[w126,w4,w364,w154,w27,w318],[w126,w4,w364,w154,w318],[w126,w4,w154,w27,w559],[w126,w154,w27,w330,w318],[w126,w4,w154,w27,w321],[w126,w4,w298,w154,w27,w224,w318],[w359,w126,w4,w154,w499,w27,w318],[w359,w126,w4,w298,w154,w27,w318],[w485,w4,w6,w128,w154,w27,w318],[w485,w4,w6,w154,w27,w318],[w4,w6,w128,w154,w281,w27,w318],[w4,w6,w154,w27,w282,w318],[w4,w154,w281,w27,w301,w318],[w486,w4,w6,w154,w281,w27,w318],[w4,w154,w281,w27,w358,w224,w318],[w129,w4,w154,w27,w282,w224,w318],[w129,w354,w4,w224,w225,w318],[w129,w4,w154,w281,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 350 [215722810818708454,16446123722376877585,5219940578716763312,4901192429231553638,4747864811826701329,4749248245920466974,16486626991525718046,16457808208864584176,7832317338555997715,16347841647674379494,6800823634188743164,16258541902889733259,13173837585390329446,6511668636643358904,13022143889241625163,17852989300368165636,6520981312711996673,13948175035362779890,13676522448817098317,4340586313057881284,16130801284688649883,13027788802587099793,12819978381687016106,14746109316888962209,1246103760881886372,13036579778446769244,5530671592011054542,339071940620995358,338905501960118347,16978339637155793579,13677167806902112029,18287567383214990516,5472682440449175341,2183998759650699210,5971636507748744277,12450273430572017793,12089875759906966347,125]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w154,w281,w27,w420,w224,w318],[w154,w27,w420,w224,w318],[w486,w4,w154,w281,w27,w224,w318],[w129,w4,w128,w154,w27,w225,w318],[w129,w4,w128,w27,w225,w318],[w485,w4,w154,w27,w225,w318],[w4,w128,w27,w358,w225,w318],[w4,w128,w154,w281,w27,w318],[w438,w154,w27,w225,w318],[w4,w154,w281,w27,w358,w318],[w129,w4,w154,w27,w282,w225,w318],[w129,w4,w154,w27,w282,w318],[w4,w154,w27,w282,w225,w318],[w4,w154,w27,w282,w318],[w129,w354,w4,w27,w225,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 428 [15914875756236431324,7472280871439887133,14826103807697250012,15979297808414787270,16103988926335560113,18285149386095589874,14260327291185463357,16635204022705008125,16130850753612224026,9042486765194788850,11863759047234977163,16361476024517216828,13449054823573287344,14144482230057419185,14107263551370736828,4961874184555453507,12953412520403782364,4466019024762542577,1949673826212178448,1089285198624539114,4464126918395900147,12267873502529273136,14466169761996455132,15052333992099742967,5378530603747402211,7657426702485808686,12335269991606402174,10311902087129742571,11865331618824696251,12807888656107036580,13558694539729943201,11749790812373038220,12230170480269720124,10511149803071224859,12281384329042571705,15881317760441785115,12991493252994292804,11866365738502266436,4916890401089066766,9240821024657390652,13331745179219903430,18015488244079901689,12978046256642566897,11214449379668450377,4464379711997984202,4371373063902841360,5339892345925256132,11653657378215887839,436]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w129,w354,w4,w225,w318],[w129,w4,w154,w281,w27,w225,w318],[w129,w4,w154,w281,w27,w318],[w354,w4,w154,w281,w27,w318],[w486,w4,w154,w281,w27,w225,w318],[w552,w4,w154,w281,w27,w318],[w4,w522,w154,w281,w27,w318],[w4,w154,w281,w27,w308,w318],[w486,w4,w154,w281,w27,w318],[w552,w227,w4,w154,w27,w318],[w552,w439,w4,w154,w27,w225],[w4,w128,w154,w523,w224,w318],[w129,w4,w154,w523,w224,w318],[w263,w4,w128,w154,w358,w224,w318],[w4,w154,w27,w385,w224,w318],[w263,w129,w354,w4,w154,w224,w318],[w263,w129,w354,w4,w224,w318],[w402,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 464 [4946019177593847284,17168207882441973578,9347374543834454844,9069206537811296740,11838411660385446724,11800292151647152330,11865325974729110287,16941312207991014367,14185296198389118012,17883297432163461319,279122728432470218,14174158759669957707,2155902392783980989,5434520162938433210,16999923237903305803,16306209657480393371,15911531934408367793,16466565194548453019,12746555684036946114,4340602864134245833,5171343778647936923,10134430380393516846,15914853693509045282,16108287955053464388,17996122289248009745,18285825938784492489,1075067112735133572,14893657801831668828,7803413501968240309,4769008386820500582,9132941272453816043,6665808787200773260,3366661580249808568,13266231124380322956,2440783625246011057,15115170099646045680,4425749440905474499,18018322534369086283,11988832724092665258,17857082646191842351,9055079805658824084,13550752599471162335,89506714173244383,2013382888601482852,13167100609409695503,13022803798793827398,16203688942047965460,16880745043941646157,12257466309668632512,2159231790093740668,13142033343654599538,13021330713697109686,2256576237676851476,1432000172918788345,41087784520762433]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w553,w6,w128,w154,w27,w318],[w129,w553,w6,w154,w27,w318],[w4,w554,w6,w128,w154,w27,w318],[w4,w6,w128,w154,w27,w555],[w129,w4,w6,w154,w27,w555],[w4,w6,w128,w154,w27,w560,w318],[w129,w6,w128,w320,w27,w224,w318],[w129,w6,w154,w320,w27,w224,w318],[w354,w6,w128,w154,w320,w224,w318],[w354,w6,w154,w320,w27,w224,w318],[w6,w370,w154,w320,w27,w224,w318],[w277,w6,w154,w320,w27,w224,w318],[w6,w128,w154,w320,w27,w224,w331],[w6,w128,w154,w320,w358,w224,w318],[w6,w128,w320,w27,w358,w224,w318],[w6,w128,w320,w358,w224,w318],[w6,w128,w154,w320,w27,w224,w334],[w6,w128,w154,w320,w300,w27,w318],[w359,w6,w128,w154,w320,w27,w318],[w6,w154,w320,w27,w358,w224,w318],[w6,w387,w154,w320,w27,w224,w318],[w394,w6,w154,w320,w27,w224,w318],[w6,w154,w320,w300,w27,w224,w318],[w6,w154,w320,w300,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 331 [1025769334366389188,5532228359469683192,1030901564863956172,7333241115076486764,17753995427344311750,2178694137681863911,9188157072863687416,14702762647483063886,4342532565861909668,11670887082939774990,13271621152507972807,12746377652457115201,11671675775637412929,1241569509797993420,8284437602218230703,2180219076513318024,8029589158525672520,17426235634007013316,3251948574633570621,4588923095291487343,16968574277006791647,7617776952014386886,1431982649429467359,8965810423890768324,16100718311453889503,11618716477435213843,1432075678345008095,17383318502917619197,2584787176425549805,4463669625573932977,2584875137176428338,18032162684930061558,18032385480231718189,4018263804367593379,3168022714365377583,15942988111490118463,17097625779145096689,7811143733484667126,2438354971342610902,3365909783984481247,17952437987668252358,15195000844667829698,3403557214111403504,1021243707483110908,2157477946465573935,178]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w359,w6,w154,w320,w27,w318],[w535,w6,w154,w320,w27,w224,w318],[w4,w6,w128,w154,w27,w401,w318],[w129,w4,w6,w154,w27,w279,w318],[w129,w4,w6,w154,w27,w224,w331],[w129,w354,w4,w6,w128,w224,w318],[w129,w4,w6,w128,w27,w248,w318],[w129,w394,w4,w6,w128,w27,w318],[w129,w4,w6,w128,w27,w279,w318],[w129,w277,w4,w6,w128,w27,w318],[w129,w4,w6,w128,w27,w224,w331],[w354,w4,w6,w154,w27,w279,w318],[w354,w4,w6,w154,w27,w224,w331],[w354,w4,w6,w128,w154,w300,w318],[w359,w354,w4,w6,w128,w154,w318],[w354,w4,w6,w128,w154,w279,w318],[w354,w277,w4,w6,w128,w154,w318],[w354,w4,w6,w128,w154,w224,w331],[w4,w6,w128,w358,w224,w279,w318],[w4,w6,w128,w154,w358,w279,w318],[w4,w6,w128,w27,w358,w279,w318],[w4,w6,w128,w358,w279,w318],[w4,w6,w128,w154,w482,w27,w318],[w4,w6,w154,w27,w358,w279,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 217 [11885875948165074461,2093647031054507388,5427333555947296380,5405645066367972476,18096553201508494763,4463862036662264225,2806623542774255554,4467047324073194581,2158609583423392706,5760735020478409696,16090201461092843448,4467323974591577026,17892744342452461490,8210590977801288955,5461886666562043131,18291575199488755215,4464699250447467069,12322761152408682259,8022236585170973663,11510125276653936467,16126338299192401741,1666299143044156610,5012783616275183391,4463576730849063903,16135741793067988083,18066956487590660529,14068681028396884797,4465124919443972077,4465617733131243491,5701297909530877939,17529099521407382004,16097059091743982653,4465112182282910914,18157286908756221828,16937664142394462079,13559763108053126941,175098830763]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w441,w6,w128,w154,w27,w224,w318],[w4,w6,w128,w298,w27,w224,w318],[w4,w6,w128,w154,w561,w224,w318],[w4,w6,w128,w154,w27,w224,w442],[w390,w4,w6,w128,w358,w224,w318],[w4,w6,w128,w364,w154,w27,w318],[w277,w4,w6,w128,w154,w358,w318],[w277,w4,w6,w128,w27,w358,w318],[w277,w4,w6,w128,w358,w318],[w4,w6,w128,w154,w358,w224,w331],[w4,w6,w128,w27,w358,w224,w331],[w4,w6,w128,w358,w224,w331],[w4,w6,w128,w154,w300,w27,w331],[w359,w4,w6,w128,w154,w27,w331],[w4,w6,w154,w27,w358,w224,w331],[w4,w6,w154,w300,w27,w331],[w438,w6,w128,w154,w27,w224,w318],[w267,w4,w6,w154,w27,w224,w318],[w4,w6,w128,w154,w300,w358,w318],[w359,w4,w6,w128,w154,w358,w318],[w389,w4,w6,w128,w154,w27,w318],[w426,w4,w6,w128,w154,w27,w224],[w267,w4,w6,w128,w154,w224,w318],[w267,w4,w6,w154,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 315 [16099356862509228278,14234925409615596611,5409331909914082641,4342560568380543356,13637990095926477791,14343940620762976504,13811320977565725772,12370052629982952945,8426890072090800543,18141307866335954767,4467500136596976957,17821833453035052885,6043713318346284825,14212792336697269754,18398295078419125215,16079607626544907837,7851291335997649763,17856695829008347423,16111132854001301053,4464214982187154019,4465952169886629830,18428558011614580710,8349411958602070792,5133526829262913009,2262845462197275531,4577695699582795255,10016918130635451379,14718009684107224031,11671469721093180193,13363270199808049398,7617325576388218665,2174184049924241051,16103779532111658031,233617031760126930,2108904105926852834,7734405648513397727,3311691768064199628,4463325295424783388,16275964239568691127,18119071652381586521,4467135284893161277,13898018418707838199,2137885963568233973,1779420533483065795,17815665747624518966,16135867456057237333,1530652350049702338,4464679916769010655,18361082587846145288,4052671021765826621,16117572018604563291,1431878897480613857,16072972446897722432,15617035144637625731,2778]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w4,w6,w128,w387,w358,w224,w318],[w249,w4,w6,w128,w358,w224,w318],[w267,w4,w6,w128,w27,w224,w318],[w267,w4,w6,w27,w224,w318],[w4,w6,w128,w300,w358,w224,w318],[w4,w6,w128,w300,w358,w318],[w359,w4,w6,w128,w358,w224,w318],[w359,w4,w6,w128,w358,w318],[w438,w6,w128,w358,w224,w318],[w283,w4,w128,w358,w224,w318],[w267,w4,w6,w128,w358,w224,w318],[w267,w4,w6,w128,w224,w318],[w267,w4,w6,w358,w224,w318],[w267,w4,w6,w224,w318],[w4,w6,w370,w128,w358,w224,w318],[w277,w4,w6,w128,w358,w224,w318],[w4,w6,w128,w388,w358,w224,w318],[w4,w6,w128,w388,w358,w318],[w389,w4,w6,w128,w358,w224,w318],[w389,w4,w6,w128,w358,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 485 [18066951333630505439,3896703659668660112,4466084049128190431,16108098500651376531,16539537747421820547,4465745503291005617,16381014868408372136,6489223289236224177,13448034220709364447,6185762242946881720,10040975447019127775,5700979924340881589,10023110600443275210,16080452059313463091,3728852058603664275,13309560373781701971,15581880113837030072,4464572728308425695,17679083435842308969,18066958065441431440,9312867029414676797,11760853419339867443,17887723191770069173,2584800333418554335,11935105121621259568,12195173404507683002,13719054653264311263,10063955494743776856,12746047120991313803,16094620280190606840,4467100097980529811,10077153779580766999,4464003872934720395,17568891754359262084,16113630949519911229,4463739991519787923,16071726388131892023,16083378873151910307,4464654785211348131,11808308746741079914,1432067981770898937,11808379115422170620,810084587297979901,18082479355685090271,17601567785016572733,16103533022382349117,4464830707037762627,7196623827720462324,4465798276532009139,16108174367094202183,16086492693051342003,14114013217460912051,14114088693832480945,17920073233335661907,13451288774549159709,6150859312548763832,16108062484324598751,13309716063742941379,14114206731588591416,17023037342196973052,17425516631194321887,5565878165737254205,13246176589310710751,4166919973790151736,14789244745468793823,4467240835854750687,17920073465246900221,4464346257561361981,16419996196577081902,9096698280923774452,18039082404746092427,10065050373030125117,17920913474430940127,16090303729581908797,3685034330844691427,11763105219153552670,6043677034469176590,8349493655357701619,1033779205201852597,17781301567599927179,4464285350729334333,16083352124928548740,3732631639106466851,14114088421962779482,367411019255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w426,w4,w6,w128,w358,w224],[w494,w4,w6,w128,w154,w27,w318],[w494,w4,w6,w154,w27,w318],[w4,w6,w128,w154,w562,w224,w318],[w524,w6,w128,w154,w27,w318],[w4,w6,w128,w154,w27,w496,w318],[w4,w6,w154,w27,w496,w318],[w4,w6,w128,w154,w27,w559],[w6,w128,w154,w27,w330,w318],[w4,w128,w154,w27,w301,w318],[w4,w6,w128,w27,w308,w318],[w4,w6,w128,w154,w27,w321],[w4,w6,w128,w499,w27,w224,w318],[w359,w4,w6,w128,w499,w27,w318],[w4,w6,w128,w499,w27,w318],[w359,w4,w6,w128,w298,w27,w318],[w283,w438,w154,w27,w224,w318],[w438,w6,w154,w27,w388,w224,w318],[w438,w6,w154,w27,w388,w318],[w389,w438,w6,w154,w27,w318],[w438,w6,w387,w154,w27,w224,w318],[w438,w6,w154,w300,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 479 [16072937090458028851,2584841385565271923,12507586168634626870,4890799510267772410,16419881377993211386,12990568266300343644,5439447073714236090,16117589610102246604,15196408117705684482,6580404732010609338,1034608948449533019,8057185361299054509,18234506120721647212,7786349862680449764,18068199670964513894,12379457553680007213,13331463782625844827,13771759510704833973,14175848088698899652,7333650590659070732,13093406319780277083,5531770654880505621,1057215258772709291,15468733385554981136,4592884147273755755,2176353330991477747,6658111018439532339,14323471973964005228,4463974593901051382,14069172381246766867,14250451088298496497,14953010435391767491,4621261442363598989,6594545349291992234,5171739557890075950,13455300668403729612,4588513873885019642,4464692532086591987,3743405169919533038,1086281325992854815,10055355493831548700,7867216550092209167,18289738071916887357,16108222745488068922,15294720365657896851,5423424546081916083,13093525956327367647,157057337142196917,5173145329167260507,12958240073578425646,2186046322371219914,2512880147693322474,11208205297710226110,6465111755809072228,6537740912626518558,7303355030754172517,5948000695223004726,15476235111114189638,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w438,w6,w154,w300,w27,w318],[w359,w438,w6,w154,w27,w318],[w283,w4,w154,w27,w388,w224,w318],[w283,w4,w154,w27,w388,w318],[w389,w283,w4,w154,w27,w224,w318],[w389,w283,w4,w154,w27,w318],[w426,w283,w4,w154,w27,w224],[w6,w154,w27,w330,w358,w318],[w302,w4,w6,w154,w27,w318],[w4,w6,w154,w27,w358,w321],[w426,w4,w6,w154,w300,w27],[w359,w4,w6,w154,w27,w362,w318],[w4,w6,w154,w27,w362,w318],[w426,w4,w6,w154,w27,w388],[w129,w354,w4,w6,w224,w401,w318],[w129,w354,w4,w6,w154,w401,w318],[w129,w354,w4,w6,w401,w318],[w354,w4,w6,w154,w27,w401,w318],[w129,w6,w154,w27,w317,w318],[w129,w354,w4,w6,w154,w311,w318],[w129,w354,w4,w6,w311,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 479 [5947863361234810419,10055224782774067109,6390861596249140139,2137990782931068555,10055163932905977445,14757226850634998970,12746184800767896149,6537737555993046520,4680564609553840309,6173215952536386123,10055224374907341707,3536921321158867123,6226429611608062131,10655334969069152830,1287781232955536733,12878921898189200889,2248203577234767346,16096818807910960699,7812675196882696465,11989413298784986678,14174147764673265146,10020000187006523580,6164173477347865311,13140494496474864427,16767660899083168616,4463558779026846129,13679886966737308647,2026403163711455160,10055169673806942603,3934847781055895729,12746609870726583126,18379090186802690746,3696198818379796288,11665786910839190374,13067397439802438623,11184886697957313738,4945486092935728011,12370075145794333610,14866240799086206805,6571560379428611239,12627523756036373172,16405394451322499301,12269998033460918450,3914860580347125387,1023477333782981740,10732609441714953318,3110743766127816179,10735723751853514547,4463826680517727475,12997162986182145503,16140687716009245370,13453756166770151428,16415407272166886970,2327791679440812208,16108021603664181924,146322436]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w129,w4,w6,w154,w27,w319],[w129,w354,w4,w6,w154,w300,w318],[w359,w129,w354,w4,w6,w154,w318],[w129,w267,w4,w6,w154,w224,w318],[w129,w354,w4,w6,w387,w224,w318],[w249,w129,w354,w4,w6,w224,w318],[w354,w267,w4,w6,w27,w224,w318],[w129,w354,w4,w6,w300,w224,w318],[w129,w354,w4,w6,w300,w318],[w359,w129,w354,w4,w6,w224,w318],[w359,w129,w354,w4,w6,w318],[w129,w354,w267,w4,w6,w224,w318],[w129,w267,w4,w6,w224,w318],[w354,w267,w4,w6,w224,w318],[w129,w354,w4,w6,w311,w224,w318],[w129,w354,w4,w6,w224,w403,w318],[w129,w354,w4,w6,w404,w224,w318],[w129,w4,w6,w154,w27,w496,w318],[w129,w4,w6,w154,w482,w27,w318],[w129,w4,w6,w154,w561,w224,w318],[w129,w494,w4,w6,w154,w27,w318],[w129,w524,w6,w154,w27,w318],[w129,w4,w6,w364,w154,w27,w318],[w129,w4,w6,w154,w27,w559]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 399 [14564537809439057500,1229072932499691708,17497250579912766383,16107998310218541938,17239208420783412978,4465089726327873419,12994084351763150263,4466087264363870906,17420731797480535495,16093014300741066732,16089177815864596034,9502502144684218434,6141426370558092533,16100454379421254367,16084892903314159620,6393427979645110850,5616241452246303967,13856996489117259184,4270221185032979679,16108122055790354339,5371539818288824068,1246928086176269279,13309447287550425781,3595552822562971480,5240135237846928142,13453940103490822012,16082721460356177722,5567257629676844052,6202828487956585141,6174221745010988453,10040974382135186655,16109743043413888499,17920636217917487636,279151906112398381,6029012810731141804,16072972966856551093,5617599222352755988,14998358886538790369,4818760540917747194,1057576787108017599,3613258538651423967,5619031281477956319,13426608160431377202,12342766045634842106,12989598344244097524,12341082534870429770,5383988261470678347,5070039828708872927,17455378662928706668,12479012138623176363,3335284596072101679,508697759401107373,14296055467797045163,1257345191034090517,3340328355656281083,5129506816488058797,131734416686]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w129,w6,w154,w27,w330,w318],[w129,w4,w154,w27,w301,w318],[w129,w4,w6,w154,w27,w321],[w359,w302,w4,w6,w154,w27,w318],[w4,w314,w154,w27,w224,w403,w318],[w4,w314,w154,w404,w27,w224,w318],[w354,w529,w154,w27,w224,w318],[w563,w354,w4,w154,w27,w318],[w564,w354,w4,w154,w27,w224],[w354,w6,w154,w27,w330,w318],[w354,w4,w6,w154,w27,w321],[w354,w4,w6,w298,w27,w224,w318],[w359,w354,w4,w6,w499,w27,w318],[w359,w354,w4,w6,w298,w27,w318],[w6,w154,w482,w27,w565,w224,w318],[w241,w4,w154,w482,w27,w318],[w558,w241,w4,w154,w27,w318],[w558,w4,w6,w154,w482,w27,w318],[w503,w4,w154,w482,w27,w318],[w4,w154,w561,w27,w566,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 467 [16410332419467275318,5701054404053288544,12878412110759124793,5751182431571800882,6641449848186425145,12449156679531350588,12953413160829848516,11863794351808523761,1569053402810000398,10020944356883177355,1957723270067829775,12876555697854843691,1981001292326220264,94004627894143883,13019938648453478191,1246934021723465924,16117018249043250973,5834729199321871396,16552236427765001115,7380346791874900432,12818752317708100460,5427106625191499189,2177693508789289780,12746185901358208085,10022955714532823288,3919009684449889075,2177967763050746965,1386531318502006356,3705449209011788989,3737739759938379644,2160888752921435953,7334149235083644546,18162774571183814086,3160825578637955386,15616434163523968299,17920442903853629949,17681396109497032781,5423758142415435088,17664489565344588019,3395980028109280608,12707766175802352092,4468697606645926916,16999781670667944124,13455852698879394306,918743944857433274,13098074883706635294,13837526135601941706,12685447043827305992,288419127081578174,12990110716400648779,14106897100029747268,14720067483757306821,2437045678996999364,615515499]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w407,w4,w364,w154,w27,w318],[w4,w233,w6,w154,w499,w27,w318],[w4,w6,w298,w154,w499,w27,w318],[w359,w567,w6,w154,w499,w27,w318],[w359,w520,w6,w154,w499,w27,w318],[w359,w520,w6,w154,w27,w318],[w4,w233,w6,w298,w154,w27,w318],[w6,w20,w5,w300,w27,w419],[w6,w79,w568,w300,w27,w224,w318],[w6,w79,w568,w300,w27,w318],[w359,w6,w79,w568,w27,w318],[w535,w6,w79,w568,w27,w224,w318],[w4,w6,w79,w482,w27,w318],[w4,w6,w364,w79,w27,w318],[w4,w79,w27,w301,w318],[w569,w509,w5,w27,w224,w318],[w508,w509,w4,w5,w27,w318],[w570,w509,w4,w5,w27,w318],[w532,w509,w4,w5,w27,w224],[w509,w4,w5,w300,w224,w318],[w4,w14,w5,w27,w301,w269],[w4,w14,w5,w27,w308,w318],[w571,w4,w14,w5,w27,w318],[w4,w14,w5,w499,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 473 [1112657718554870844,16105404219373040775,9854126996723368050,14174571778460109000,16942793260569780070,14127214511751568654,2155855820468433949,5075194333585293535,8236514973284975851,16046843094914314013,18240106170182409505,7797678353516695341,3593627207375700043,2159404286278839805,17006998250116345043,17040271884081897695,2159396576359931771,17065016386337610707,134939067437325102,17563461431723089773,16123717007386280989,16137274815753738276,16118978936813319344,1005229665174675249,16089969432065072987,2316457378449597616,1225012819473510624,13588168960093414912,780763536702064053,15124735418963770032,1004872076120349356,12307634243834344147,16189543605035353556,7191064435738280480,4374686346974926358,15408608732070726414,18303155594938330565,16082214489696172045,7394947988618686354,5692696138568818781,11529780551761954040,8578818630106820831,796680530536855163,990792676922822283,805805055792206347,1013937991209496754,17909462077540404747,16839890409508090637,12862529931870478337,17992938420640973353,134842206993975853,1244221931155477582,3315214673461649051,301336469963780]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w253,w6,w5,w281,w27,w318],[w253,w554,w6,w5,w27,w318],[w359,w126,w4,w16,w318],[w510,w509,w4,w5,w27,w318],[w533,w509,w4,w5,w27,w318],[w126,w509,w4,w5,w300,w318],[w359,w126,w509,w4,w5,w318],[w126,w511,w4,w5,w27,w318],[w572,w126,w4,w5,w27,w318],[w509,w4,w5,w135,w224,w318],[w354,w509,w4,w5,w224,w318],[w510,w509,w4,w5,w224,w318],[w509,w4,w573,w5,w224,w318],[w126,w508,w509,w4,w5,w318],[w570,w126,w509,w4,w5,w318],[w532,w126,w509,w4,w5,w224],[w126,w509,w4,w5,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 466 [11091399337635069636,17026496377120808778,4961801225111329772,16495819166933169098,4524743244207872928,17055326449934840293,12731871744186064465,16591263110796091580,11835640201101708864,739067708094692557,4612989051380066830,12947854013965192612,11578948201740025011,15568364168729529866,3310340256843025237,49787867912407866,1249128545646414350,14630800277562407739,12732252064464287066,15294523444901765280,1955867217447672492,1237931405785189028,144904271501197386,12280027165873187392,1919741414203615883,17311575130394486097,8507079833375501,15852918218598649444,16158917674309796352,420477856635074224,14992776341768766172,4584734385158004741,2157529704656011808,3310887131882315700,420640206622929498,5984714714468974609,144893771094548224,10542357620735745648,8611558163776955938,16321956255732905675,12871936432765972752,14656626111886576407,2066742732491]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w126,w511,w4,w5,w318],[w572,w126,w4,w5,w318],[w126,w4,w233,w542,w5,w27,w318],[w359,w126,w4,w5,w499,w27,w318],[w126,w4,w574,w5,w575,w27,w318],[w359,w126,w574,w5,w112,w27,w318],[w359,w2,w126,w574,w5,w27,w318],[w359,w126,w4,w5,w576,w27,w318],[w359,w126,w4,w576,w27,w318],[w577,w6,w5,w27,w578],[w359,w4,w6,w579,w576,w27,w318],[w359,w580,w4,w6,w576,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 724) (nx := stop_x_5) (decHints stop_P 164 [153303414374400164,4621258247420787932,9233058931633037374,16187243987725058592,13545805141940125249,17454549963946937522,14795553088009362189,17666849340448240845,6561166590405729037,26290030426213179,8935176990569111834,1039505672618448602,15811327794527235436,15559287892289107942,2864798101258156725,747873197108804236]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))))) ++ ((((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))) ++ ((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28)))) ++ (((stop_d_6_29 ++ stop_d_6_30) ++ (stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33))) ++ ((stop_d_6_34 ++ stop_d_6_35) ++ (stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))) (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_29 stop_l_6_30) (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33))) (LevelN_append (LevelN_append stop_l_6_34 stop_l_6_35) (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 608 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w14,w154,w27,w224,w269],[w6,w154,w27,w153,w224,w269],[w126,w6,w154,w27,w224,w269],[w126,w154,w27,w224,w269],[w6,w154,w27,w225,w269],[w154,w27,w225,w269],[w247,w6,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 322 [2370940658110226295,17604308099564627900,4474712296352407411,16660919354325509618,2370940627529958899,13111472813607121007,951578045608062771,1041423887348446200,3197311511546775794,17394292793976816461,17415657736191598938,2891565004257228874,17831405750428164173,8471029998763042706,12614836616054436382,144828148806805494,9084358623251128706,987408994898336047,2791965856792506599,10338841845533126588,12969627934708967158,16094161027758760495,3421459312400643697,16078684783005605362,17830346939400526449,8599888363508524980,9869791351316483698,688808718579540008,18050347015031624224,1061742367136201851,16225274360951351983,15133451683486967585,16695115880649064964,9190843047380222962,516491]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w6,w128,w154,w27,w224,w269],[w6,w154,w27,w358,w224,w269],[w129,w6,w154,w27,w224,w269],[w354,w6,w154,w27,w224,w269],[w6,w154,w27,w248,w269],[w394,w6,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 474 [8196781186065854735,17501286175731667215,7563372721515224916,14532902189518670447,2034813516563727313,18316385399350434877,17422659766957408168,13456645667172694045,17424288281991705817,16075913266270898461,18135883538221363857,9198874501561622456,14695751080765627900,14479567361840774047,17420430848147979423,13963025677767589670,5904713653912861681,3769261160910888732,4601266217780834739,17361864127948554683,11497424986381491080,6618026088839756537,14564064431072195439,13236842046809922395,9215224601927958773,16930173656541830653,12804261484505543347,11183001714862077145,3869118797314121515,8871514097126863537,8299002994946740011,1949267887360368411,17514771213501036351,3603388971657506775,3808280233041927664,1023107849277063039,17901556968724053787,9186649391387992035,9019896105560166842,15560915215354395931,2161641921422668255,13969934308921687820,3111192924613516787,2158019498957987707,13100745589618029436,12646872116863627986,17631371495105055472,5592163808995737512,13382111080656602639,2157997271363160309,9826735610400012524,17658482833099819327,1119495837084893051,6613530072136520693,18094898840373949295,13118804688049848799,13679034958164587957,5556865597963050485,7862710806203397647,15424719862929805791,2315425592928956909,2315414742713371007,16306731279986703346,81351636988796403,15398056392917994907,15157899315018839252,12752803833092055316,14032128308790466034,14941619880292228907,18289645144247180794,17394066189597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w6,w360,w154,w27,w224,w269],[w6,w360,w27,w224,w269],[w361,w6,w154,w27,w224,w269],[w361,w6,w27,w224,w269],[w6,w154,w300,w27,w269],[w359,w6,w154,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 297 [943248008131170673,2369288257300139025,9358212080312115644,17491839167483474623,17438151066226794013,18284363588369002013,2159704149241572298,16270693956880556573,2172109268893940979,11244662716186369521,2369310316754428173,13942753149514539452,17409964092960963353,17348113206520933917,8871511582268402440,873713861681864491,16266141267872833312,13983139670875050176,13095517501884501531,13106087472301322935,16256899331273121573,2158034691148603170,1855903730365686206,16697062341621152574,16275898144041958931,2655352273074255068,2914356273288378975,17158139371195214786,17640557948487703373,2157830829300993309,1301906608743414702,1089292972360420763,17428684317820723232,17357453583415632385,2450556786646851827,6709791431909372527,4271262017458]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w6,w154,w270,w27,w224,w269],[w363,w6,w154,w27,w224,w269],[w6,w79,w27,w224,w269],[w506,w6,w5,w27,w224],[w14,w5,w27,w153,w224,w269],[w14,w6,w5,w300,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 320 [1365118431492377617,13983142969415178007,18156294817623871003,10307700637406851551,18010654357277632752,16077518476241523167,2309819693153392097,17443495877895987212,5626050632875179549,2168467686067134231,11465593944083526519,13771439152312294899,17428684482082386145,17717496152983686444,16139768437531533688,16081837289981032609,2157817828390870993,8268067677280281359,17357171749473972439,16280264103220666141,1290138434577157923,872274218304923614,8863134584522542112,3310347420833381152,8350041181727090448,801098539987569422,2464328864161116478,15042290087617166351,17448307054460113446,12861032148269497334,747528209368624631,16285582361928794674,178871996405981360,4159553372257745787,16175657943376792331,2862521009562593200,34306827]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w126,w6,w5,w27,w153,w224,w269],[w126,w5,w27,w153,w224,w269],[w6,w5,w27,w153,w225,w269],[w247,w6,w5,w27,w153,w269],[w6,w5,w300,w27,w153,w269],[w359,w6,w5,w27,w153,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 357 [1306079635109212643,2731208285317461790,16360182378338461560,863831370677252368,16226519970711543819,13268317677055057460,1256001684865357745,7929450595807557555,8624922680024043899,2844154590264752142,9349112743639651047,8350098129265683227,22568516618940942,2346398437657678050,1265898720709386905,9369776418649923993,2955725218361901568,8613669774768115821,9346597061035302520,9430834985558367259,3679890671271947761,831391910694106255,16365653387228995762,13237173516667904179,3421463722274261792,8885051739822600472,833368253542370827,16357638995771627787,10389224562893725875,1022936669138025339,801213071495311371,13237173516667761454,11542153771961790944,194311042939147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w6,w5,w27,w480,w153,w269],[w539,w6,w5,w27,w153,w269],[w6,w5,w27,w356,w153,w224],[w6,w5,w27,w356,w224,w269],[w6,w5,w27,w356,w224],[w538,w6,w5,w27,w153,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 318 [2513204352625958707,8866458402228480155,3317799099656178462,13238624862713918435,3312310323996883735,12735057005163449264,12848219148657893376,2537692057283572944,16695039798204739811,13237173516667904177,12734222410119100128,1382997555699300752,13236496091432685745,829251811590286832,13034312372136829726,12880542590871408816,207130595798594535,1202668920539046075,4458893545029335982,15690762931883150091,1207179156647430592,3177783888619094428,13236281304520245617,10514146679594946743,799441081683712457,6553492933023210513,17379441475318886193,16078237895140950402,11254717308339959554,836590852593856291,17441174916962639633,3430760994661179437,1144242993795007224,7795180366220824752,17464408560097242635,12734368510059986989,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w581,w6,w5,w27,w224,w269],[w6,w16,w27,w224,w269],[w23,w126,w5,w27,w224,w269],[w23,w126,w5,w224,w269],[w23,w6,w5,w300,w27,w269],[w510,w126,w6,w5,w27,w269],[w533,w126,w6,w5,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 350 [15051226814717038769,12734222173628730896,13466091575575893712,810106849155841552,3346411402787545406,229877865962803935,1359845062052016690,1359936995818864818,8075762482956742131,17442003627041819454,806339913795518765,3310720818984837934,8926428078836419409,10590547941659848183,3603757190022549283,2164859989286556402,846944040306945523,834257441215453963,2315414133970284729,16696271942719824050,51706609269423665,8897731538087279371,9843620711389428491,2173138245883794143,1045319564689244827,9803814952659065692,9155398652543480290,1359843552923805735,13294875281886207220,5730868678257836465,3310744193338552867,16123218657865638065,13742778389684686098,2958338155618176641,3976297770517033,12806022932952383618,516737]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w534,w126,w6,w5,w27,w224,w269],[w534,w6,w5,w27,w224,w269],[w126,w6,w481,w5,w27,w224,w269],[w6,w481,w5,w27,w224,w269],[w126,w6,w5,w27,w225,w269],[w126,w247,w6,w5,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 342 [1403860307276409873,18226766410677975822,9286717685072638331,17877532930353586818,8868012550624698759,13896351001223868795,2205653382891946185,11246850400332651673,4502260524762824673,14033464358325568225,2427687644586439088,2168977430355186399,17378811568704657175,13274279506246244271,8897741203524622135,8869752708328586482,1351327467703558414,1052730277280614654,2205762351611867405,11246850400332651673,1434310290955559105,9349112704046588316,10398011236463352590,16650249348803893536,3346806159523024768,4474361552276495233,16285246247848193522,11033977749281865232,1949638306450405074,8246399988092954460,1306046093142270466,16682713473675587678,8665124943894]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w126,w541,w5,w27,w224,w269],[w126,w549,w5,w27,w224,w269],[w543,w126,w6,w27,w224,w269],[w126,w6,w5,w300,w27,w269],[w359,w126,w6,w5,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 342 [10439093011604800247,2346552624566661564,16072908554239021721,10263901355532745872,2058390358779357105,3175814863867771710,10531993325364215985,4474239557667184937,12747260696142642043,16230545613713711591,8893619276162668466,12788841623902256028,2891840354439075815,1013918573843784415,16698750912529875244,12912067194857926163,15608126069319661297,1019733920797799638,17794702323341228923,4570916616358263151,2887616588693581679,17343940555944083407,17544752161382682925,8877451433299622134,2292094376022342450,2860361340486660385,349066973571878923,586347701271917088,13236362050045682226,17578481679707877600,13238657830194569267,9887263810855479,8863782785378160139,12966974984792617851,147346700546585383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w126,w6,w5,w270,w27,w224,w269],[w363,w126,w6,w5,w27,w224,w269],[w6,w5,w281,w27,w269],[w554,w6,w5,w27,w269],[w543,w247,w6,w27,w269],[w247,w6,w5,w270,w27,w269],[w363,w247,w6,w5,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 369 [1640242169689587979,1663847155141625614,2995629260504518414,134854832628313105,8660275947467382265,8878898578111271281,13236650740340045042,16222544729466220327,13189654288080441521,12732239855414872880,14066642739408129824,11036389942578843158,3536102792372164530,1384776488109086607,8889561071717757233,1048541221730449618,206924625296554418,1360018015572209140,3354507784268496541,10416831337629665513,3179626128716395008,2450556477679608512,2480566547661135904,9286298740329800044,16290133320071319455,2947920524561533329,1017856199907925790,14919847233149480813,1338353230837355746,17431491724618635086,14695491376244546612,1008666537709024501,5661907499831480312,17438536039363977951,1977891063115629101,16815342562587021148,134859644839538161,3174638486299734570,1797474591423252780,11097396416640654107,16797281785]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w6,w514,w27,w224,w269],[w6,w5,w27,w547,w224,w269],[w515,w6,w5,w27,w224,w269],[w541,w6,w5,w300,w27,w269],[w541,w6,w5,w270,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 280 [157048636205108599,12736433818882023655,17441350694189527239,555951420778570285,14351970060572956594,16193227971617361522,16360184425319566130,16078044943550201364,10533340133353109538,833364765780783841,1346313166187632907,16657820753377104172,8002316990801822402,13030839755790028044,13898510302665472919,13236290754253499410,873711998825115847,16080022977758825970,4012964133118392866,8895222722856975227,11203684208172135198,16696205915593581279,1043440363759333553,153159811454345951,16695092360414993186,8437309967646355,8880695939660009371,8905790389240382697,1346466810150699497,1362653455564344142,14540365277769604222,3173963041465231808,538192046844174]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w549,w6,w5,w300,w27,w269],[w363,w549,w6,w5,w27,w224],[w543,w6,w414,w27,w224,w269],[w6,w414,w27,w224,w269],[w543,w6,w582,w27,w269],[w543,w6,w300,w27,w269],[w6,w5,w27,w301,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 316 [16695542537761829097,1218136981589818162,13236281274351989101,3252407739576056727,12704424303018277662,11426168514328632201,1707683925679746092,16256894154287707918,11254091822435780464,5627741525780794924,10511614738830333417,1856012249122540590,13900860256713630108,14321985329962281414,8893727566341446678,10864584518283234924,13919519038640002761,6780664986654674194,7816961296921649564,1013540179759515330,16247617996408615437,11245084653327600071,13849377460889176350,16797999030730960374,14524893422620436161,16699104286557810322,8904152710508951234,3310232734418311977,16801965692824746770,16005214181965821986,2891361478579329010,3310793671787490808,10029762463960982210,17994158667687735519,3312435012324876055,2464363940965620515,698834387129873119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w6,w5,w300,w270,w27,w269],[w363,w6,w5,w300,w27,w269],[w6,w542,w5,w27,w269],[w6,w5,w27,w374,w224,w269],[w363,w6,w5,w270,w27,w224],[w363,w6,w376,w5,w27,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 366 [2158121293607607795,16070235671993365168,16695542570933533936,2204434482617584416,17316123971498741235,13236985506353630989,11037245708922719031,13343201161250417708,3310674268702580375,1011956282892880723,16361328901731606163,3310232743008246560,16391746472819952418,3183023023147049139,153243955196826313,137836074503381026,670227249984710642,10029762191580304073,16203685480167583967,11245913749962300927,9435260781389227233,3390379851128966412,16249563745892568568,17444432303679607492,15168953545184672642,9436967766267105830,1351381984046318321,1021224248385670014,13776805029730241039,1858229089547137811,14061046377693122737,3668496404308572617,1506748305410432556,806345604336782094,16078044948811788563,8006822965550298674,7796694799025746145,1049938136732451041,11244973772227080731,2453911052204849601,163963147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w6,w376,w5,w27,w224,w269],[w363,w6,w5,w397,w27,w269],[w20,w154,w27,w224,w318],[w4,w154,w27,w276,w318],[w4,w14,w154,w27,w358,w224,w318],[w129,w4,w14,w154,w27,w224,w318],[w354,w4,w14,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 369 [17428840457846197009,1006569080432053783,1662124284008405934,10531336162166706476,13919516030961985833,1739271483719102738,16216092315313107518,12830204909025550519,4110483070594527456,3665819187266133491,16191015989216825127,4508631765197008529,11081437366966741404,16100041172532324619,16102444966020473424,16110270805936338994,17297256205188463154,3665898408174408493,9111137046762483727,5470587904284604139,17431108122574218422,4818627498252361696,10213071571899431876,3313021944327850827,1024100892327076755,3311735230484991883,10020124629054585428,16520422993694236430,6158484475374271938,6474579044619302673,8579318072796401935,16379842134737041233,11542543691955828912,6128989037882695549,9524540653545341663,6009553118740169439,1142859939517389269,2270085866690970631,1095360937284808185,5845410599794766056,17600875832587273230,3311644295523405457,2268824945736676708,4593]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w4,w14,w154,w27,w248,w318],[w394,w4,w14,w154,w27,w318],[w4,w14,w154,w300,w27,w318],[w359,w4,w14,w154,w27,w318],[w253,w6,w154,w27,w153,w224,w318],[w253,w6,w154,w27,w224,w318],[w126,w4,w154,w27,w153,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 433 [17565098766952832256,2307532271645572338,16072788518311813152,5206969599647418946,1720573167113629936,17565804805056380944,4818813178359045232,17802525983663984140,1081181768467403821,17310989304240070407,15050814709236030733,3445499047715926991,15928667630127425887,13835308954889867487,10677459590543621131,18283978076620595716,15257416880315380447,15884463509701332795,12842681929215202614,15496883964154855672,12866781554388286472,15906987369148775688,8141882572422379279,1011254004296277279,13190914743309759115,16162015400215022424,16209631471399077040,2090667553143353586,17556424488902733296,145023725419688868,10061868404132327474,628187640814416608,2374820207800137904,17681384360371425510,4995710376168785197,5932048941258564878,148045208597950933,7356601772005484117,373225190786487825,3312369235752243430,4908154370257081685,2114531144747577830,13066603152375632607,1032299859055071718,8576532878313316182,17358398446314542164,16670728088485633826,995177133905]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w4,w154,w27,w153,w224,w225,w318],[w4,w154,w27,w153,w225,w318],[w4,w6,w128,w154,w27,w153,w224,w318],[w4,w6,w128,w154,w153,w224,w318],[w129,w4,w6,w154,w153,w224,w318],[w4,w6,w154,w300,w27,w153,w318],[w359,w4,w6,w154,w27,w153,w318],[w4,w6,w154,w27,w480,w153,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 436 [16575001575015867484,307568909932242720,11530923547206309184,5405688187358827231,13028989367710167115,13197554512481176324,5090822830665135798,4984909085446399211,16647264911694890596,1028151442445870145,15361202246794507264,4237800866725892,14358855820136628299,6121890390191005307,657320139978397035,18325955155127046623,18306857804723385645,3691867773342062125,9851052499967259739,4985278140897501035,4855688906643091214,9683547710031160031,7748511649483584939,6169205079183551317,3708424781793480931,10055317804756720213,13308670454126717781,5995807768951350072,10343422897771730365,5812535311655588660,3311351584131078670,5787268443821700581,10020043737664658928,6296841018549598389,1296280572351602790,10749517495148695779,3409240656109054131,13058176077971110074,5947941228957246196,17669123068646352435,5788589821428704557,10055132745059027470,1175472852297638996,3312596926781688657,1414]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w539,w4,w6,w154,w27,w153,w318],[w539,w4,w6,w154,w27,w318],[w518,w4,w6,w154,w27,w153,w224],[w518,w4,w6,w154,w27,w224],[w533,w4,w6,w154,w27,w318],[w126,w4,w154,w27,w224,w225,w318],[w126,w4,w154,w27,w225,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 457 [1246740997925363814,3311611752283590883,5768636499568931637,4950939544002908895,16954735980546932965,339089406217643190,5785718471279292604,4089632506380603467,3698919582690456016,5764858969948626976,16108282990300421893,13081984951585689698,6994327103531475288,8135284702598526311,8369857641487601269,17441974563189900615,3320857259131897389,8592324823409431015,8464320221755608694,2196562610727608110,17456517314417615583,7257246558285297197,15123170746600317163,1062489702434129087,12588945581601111732,630762471055637739,10127540993954680395,13837526090740449760,4951081505825753288,5425435451504112820,5430431089126847664,449267549895701680,4611937218836444726,3310282752755975428,8554229476048045462,5353459143341421662,4632797621175142926,7189511121190698059,6410659078095660138,8376765737035121127,55782574440444958,8287396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w126,w247,w4,w154,w27,w318],[w126,w4,w6,w128,w154,w27,w224,w318],[w126,w4,w6,w128,w154,w224,w318],[w129,w126,w4,w6,w154,w224,w318],[w126,w4,w6,w154,w300,w27,w318],[w359,w126,w4,w6,w154,w27,w318],[w126,w4,w154,w27,w358,w224,w318],[w510,w126,w4,w154,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 468 [5340816896935649348,451458436782770892,64180694461853174,7124666220498518084,5062581474163115903,16682449283784008646,7758467812079346753,6247736690170283173,12038155907145614639,5023117165840510458,18066871239968880308,3311205946382527345,9691606638862810167,16447980043865618104,9547882186185917168,7434868433591270052,13166935877700060232,214688571661657254,13289870773354447786,10035333081575870897,4260303109332700068,16187287993373281365,4260186110353738944,2283881776803749738,4620599025210060587,13822961218157162410,45443774503690680,12745269555313381407,289356554701261316,3410550186410447264,275550309853167786,627413280864862722,6493719221945366704,17670076222310882650,10020007187458708864,6076911903664454991,140226276923233604,17389936745653334101,16482064441768650541,7124551975902044000,5508710557881347582,11866075328005410369,13971472575913587876,9833601250144537251,11653656940128782363]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w126,w4,w154,w27,w224,w583,w318],[w533,w126,w4,w154,w27,w224,w318],[w533,w126,w4,w154,w27,w318],[w533,w4,w154,w27,w318],[w126,w4,w128,w154,w27,w224,w318],[w126,w4,w128,w154,w224,w318],[w129,w126,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 470 [339194547184720619,10090883089170559136,144787414914731008,7713048089115797440,3748984387610367669,676348617795326822,4921285694295839088,2236682950504874059,2315905755884030144,16185937194987348992,16430328010051161665,1157438723033804273,11868370008772635456,10088593731713540324,13773065406969528804,9574867838435878,4953597075250262050,5411291250526241867,16941956020116043969,17925148660308568861,5652826006036121869,17874659526071558796,6155031967510123904,4413825958705828090,7138752003415339988,3927411619439763324,1293069720169280451,2518714306322888335,2243627968526938236,8579903851269815408,3311597278907785044,8955458401257710648,1292849236026777358,3405781506291864056,9740710153596913333,5208347306591858500,9291988721593283528,14107542619633731599,9804196698330726643,2250857468324278559,17546832461851336577,17854458612642774018,1295210262436546605,9548836018398892536,6143718743628390276,12118606185392722774,16515673000175087445,13312203852755150241,16083449351546033464,4625008059987481218,16092988943297077076,13081647080935390594,2232]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w129,w126,w4,w154,w224,w318],[w126,w4,w154,w27,w224,w248,w318],[w126,w4,w154,w27,w248,w318],[w249,w126,w4,w154,w27,w224,w318],[w394,w126,w4,w154,w27,w318],[w126,w4,w154,w300,w27,w318],[w126,w4,w154,w27,w224,w584,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 441 [17533446366036504058,3311644306827061293,5273135305796542233,3404973332536973493,4867065785921193120,17511699527145305027,6980345434231211533,214114699239686896,9550803193500635871,5423399042580188043,4950775727814606923,45350390570208452,2316598654221403196,8730398276248576,361828583288340976,4342720285330936543,16072855451456549348,2179775342674184080,17454861869750951484,16086895281966162583,2309854073045600658,5452123342024805890,14217902438708626608,5425462188386500615,1287748341832397824,13835623212591947259,16433072223532672759,5445660506688392693,16490262073412918854,16446053205090164496,14187610166857190593,16437722610106139107,6684803008307601031,17302728763563288607,10047812083313787905,2250426767330360266,17580133129759235899,12822692754154991361,17548027400702522035,2251834048644090664,16092848205745890032,10027531268675206274,2245317892780453919,2952304345135374096,5418765553125356939,1106279444046827595,3642064462597896375,379814330363828163,8167149881110364645]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w359,w126,w4,w154,w27,w224,w318],[w359,w126,w4,w154,w27,w318],[w4,w6,w128,w154,w27,w224,w225,w318],[w129,w4,w6,w154,w27,w224,w225,w318],[w4,w6,w154,w281,w27,w224,w318],[w552,w4,w6,w154,w27,w224,w318],[w4,w6,w128,w154,w27,w225,w318],[w129,w4,w6,w154,w27,w225,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 480 [7153605945400275019,6136418487522836534,2233868201158865175,216353878072576768,15577379090183881203,5773333380488757279,773568761037884165,17309029720939044683,17302612262422587949,15724512716963090177,18060267159574926065,15200646128953516087,11469875654247568115,6161732967958360630,13308744628966010357,7731390957264145240,13023781489268966475,7730180038099586500,5430713006179437387,2155892344705899677,18285194401227534571,2318720548701386272,5610366590580902656,55501079458922603,14172952203586887548,13837528722346625803,12970609114871414216,12712372041811870900,13893833609288993958,7065934553116855053,13165653716862968053,6684666419491941206,3518737190282923627,6103700424656565518,341082459777922309,13063628281562368907,14333671957407711464,9849235786916707395,4825238545872647864,17358072480684854123,5412845872604177474,1682707938016097456,7651047021773890673,12280027207084980292,2208073021058141092,8149116388546752587,10311902001436075082,11821566454692688312,12298111543033504932,436]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w4,w6,w154,w281,w27,w225,w318],[w4,w6,w154,w281,w27,w318],[w552,w4,w6,w154,w27,w225,w318],[w4,w128,w154,w27,w224,w225,w318],[w4,w154,w27,w358,w224,w225,w318],[w129,w4,w154,w27,w224,w225,w318],[w354,w4,w154,w27,w224,w225,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 501 [16999802950346781931,13021225945319342300,306362451199290118,39530672905258048,1660222199208141964,5752469603116953713,4342662998204042031,11800494097849593820,2994659758636725194,16088261983431068930,15019773380909922466,3311464937488774319,13550136096941334454,12342575335320963280,3315247754890355423,16962503439856701970,7740284826647180976,8149260271404927562,2318721502659130603,20829466109102848,5405650238042800268,13776331066860487136,4340641270792662894,2034813659035983663,5605928153602573151,14132096942234880829,5428158132563014876,5148563330261572765,5840961820641492092,3404013516067427359,6646536261472895732,14131798777167376052,6189208438993552323,11736291635851380693,5423658563523059274,13021115216959425099,9347967737834982596,4888593376435782072,13022804060092091556,1030055324935787508,4355288088705737439,1006517824262012174,5170272205571718634,6088094013505533892,12096003255664514037,7334067813928653242,13021116828356593094,5430431703167093572,16412309398464840718,13899384231315651649,17658469359410621943,2199042981875186768,132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w4,w154,w281,w27,w224,w318],[w4,w128,w154,w27,w225,w318],[w4,w154,w27,w358,w225,w318],[w129,w4,w154,w27,w225,w318],[w354,w4,w154,w27,w225,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 401 [3311867471634046443,13176603416985788394,13568062541591917022,14032141902760623179,8138303441577193147,18060243183074325215,13530140459279374893,5443764036170533828,13165917014223477774,2000315601427807172,13530140459280469010,10119867414322332852,13586441209341840418,16950545349116476491,4391841207571738415,17599208572633165582,4463898293792130290,1958489004535171503,6860654469545374431,8663568850357603139,17632400976274247997,5208481425243708205,8995709307860475772,4854743368590414808,12623394816561658926,14043467383166004134,5195896914532139443,4902162414613245428,1991071127988318943,13568013393982328394,5164433895956352586,12954224107540072478,5347446982633532926,5452668036190338980,18064746912920679135,4355457620152859437,4882763174225263684,15113694280151900383,13246153577948909047,5344415898916554737,12818611429962866446,5402962749906962497,12978144571898622687,5671268215372970895,1028144849402158894,16411649464659427655,16752256177802063425,16490825023903186497,9359639477398285814,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w4,w154,w281,w27,w225,w318],[w4,w154,w281,w27,w318],[w552,w4,w154,w27,w225,w318],[w4,w154,w523,w27,w224,w318],[w263,w4,w128,w154,w27,w224,w318],[w263,w4,w154,w27,w358,w224,w318],[w263,w129,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 469 [16961082582295819499,16050461692235537643,16986535166630624945,10101217459293829935,9159246269290372237,15052414437183439936,2938334099980141752,13559263145991911618,5457319830474532748,14034025527984766027,10141063734115442216,18099795289194646460,14641128227896227506,14042097803060882171,16100638885168295411,3314564523682035122,10164268725964672268,10213245371113259452,9200500780444806123,15856694033180304448,1302236046339261151,13469117757459969932,18353500835128925886,14045526759024847917,5408341886295092728,3183479550313546827,14466092570284658251,16964695564971918520,7977685519753965238,14392509790404525750,14402757532998966907,14538428470694639559,16645862520120458183,13550850800695174833,16478705929911188555,1305474240421870528,14318121253049119791,2458389457745415676,15289593389004153903,14302418409902388723,152541990673627077,2034855122066071420,10518098310414146621,8420821040938827212,11718216671300739389,17357950619531597770,16077468185152598557,14333732526496197570,13767382143914175077,2237904869088030961,5450680309281080489,1953279220272254027,14730050314927319659,17431853188589625823,7334704664163294253,1030106926122247622,15731669395345562826,12257421034965013751,1438862435014197983,1776554]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w263,w354,w4,w154,w27,w224,w318],[w553,w6,w154,w27,w318],[w4,w554,w6,w154,w27,w318],[w4,w6,w154,w27,w555],[w247,w4,w6,w128,w154,w27,w318],[w129,w247,w4,w6,w154,w27,w318],[w6,w128,w154,w320,w27,w224,w318],[w6,w154,w320,w27,w224,w318],[w129,w4,w6,w128,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 392 [18091487383600482591,5172700359440277393,12275799232077176590,13021115220146532220,1287942760708537540,5834729224758317307,18071869958585973023,2274868733657013293,3343572967326084713,16091294257698923231,17295511831378804946,14600920424024957027,16193974499392119795,17356890624861538992,1108694637993058480,7455111369328877374,8799883476361699559,3310399813974155054,17565267887670555693,3310370258180963373,3311460377024053325,6646202830260503581,10119448603463017926,14721359760163272376,1257712282134392644,5533250531717958215,7758792494277224028,3311206141054831211,5380317972065739789,4369558226095759131,4908541658258964251,14272740730392428778,3453437375132651222,3312330949091798513,14631628600990530664,1147834533227647711,11325982222483009010,13631822998102023453,17303075426713596134,16131100004203883794,1366792868713070290,2020178832263405549,17429738759871312095,10261106971136477965,17379336406650811103,16108581980297178669,2226553025018844130,15484184064444227937,9108779695879352785,4754080331941867791,9430271887658111711,1439712481174564338,3313772874732135135,249749470]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w129,w4,w6,w128,w27,w224,w318],[w354,w4,w6,w128,w154,w27,w224,w318],[w354,w4,w6,w128,w154,w224,w318],[w4,w6,w128,w154,w27,w224,w279,w318],[w4,w6,w128,w154,w27,w279,w318],[w4,w6,w154,w27,w279,w318],[w390,w4,w6,w128,w154,w27,w224,w318],[w277,w4,w6,w128,w154,w27,w318],[w4,w6,w128,w154,w27,w224,w331],[w4,w6,w154,w27,w224,w331],[w4,w6,w128,w154,w27,w358,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 453 [6471970693672052021,5995930334994461173,17700242969748615395,10063903793743542317,18315559345798176651,10040083910323401439,17706133793106777483,17500799333108625320,3313165895359997170,6605477929456689102,13455015226977154219,15194964117051634170,14410059642823882167,8939164448492313435,16069682109578456388,13463778127749445362,5404828291097615034,2300510327071915388,11470097341516739764,1107584155944480237,16208702440696454654,17154012935227498736,8659850129337363952,16212625368835968799,3313209927554432527,14182995374346788719,18154818991367438888,12353142879946788653,13695412359390224299,17144058000104484110,13021678849269427691,5406783468747156334,12703247209059246094,1120303430423744004,3399649146061139454,630513614465991856,10127470263349758861,18365664846291714379,17366969780203734338,2083792104559206368,17924961986133083312,6864645928307863613,1056953996242329411,11464460816920871903,2734777473305277889,1091557495969020607,2737276390249080311,16103842222472093454,4543901068041779330,11212620509659213297,4464760338243253167,18032271268307459952,18023242787195592611,2157722206852497315,1530965759096724489,18307098375165639199,16103859814674915155,3314103229038713218,17500864104647286559,17356327472868764083,16113947606452764733,4466167714182722034,1611756391537971648,1301848352914252273,18150315533742194542,16158337249038188333,16135608989929837026,5977527884885655299,16137803683852271092,17371473441795390723,18306905152442802493,16701]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w4,w6,w128,w154,w358,w224,w318],[w4,w6,w128,w27,w358,w224,w318],[w4,w6,w128,w358,w224,w318],[w4,w6,w128,w154,w27,w224,w248,w318],[w4,w6,w128,w154,w27,w248,w318],[w249,w4,w6,w128,w154,w27,w224,w318],[w394,w4,w6,w128,w154,w27,w318],[w4,w6,w128,w154,w300,w27,w318],[w4,w6,w128,w154,w27,w224,w584,w318],[w359,w4,w6,w128,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 469 [12946500638914599771,13473310920166520245,5979289428971969371,1431957409188409572,4466149021714348725,4466087292142083920,12748204090711780209,4240932805174549176,6833424450639965683,6493719227991264821,16103928510470380046,1431962955946828978,279151906110299993,12771628986972257782,1432093270566769631,4867136853477002078,15194941678453142639,6144878924975599422,3778316625925501933,17807029459850032239,11913330668227130281,10035326507460457775,17375977577331192308,16087488933409006141,4466711972706907427,2273033848363409200,16100923608219532791,16110006941719066403,2584937917441595939,14893923701289356123,13033084028880964353,13455269980420756660,13453859292536812981,6610152673880225205,12991553073862537307,15342934875915433466,13556924557421325818,16072972738495311098,12370226189911637474,16126347161055276973,2083791873138097699,16108290463166350512,1057204885478094867,1386528365886518772,4466122447185186475,6655014421819796259,13519714883568622427,14700999323372422581,12478998276502932676,16911053988109935327,18146055945936842224,3679085989040426541,1094019787278000061,1139956892354730236,4752517843000873463,5971722477925315551,13903881845970775550,15285181048926067727,9364376567684049672,1093816016531873675,5998218695590148284,13924555077302531103,17590862181401832949,14059427425833705408,5472423505964059473,15289522777936252749,16101281248620893363,4430498604560535555,4465532667769343293,270289]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w359,w4,w6,w128,w154,w27,w318],[w438,w6,w154,w27,w358,w224,w318],[w438,w6,w154,w27,w224,w318],[w283,w4,w154,w27,w358,w224,w318],[w129,w4,w6,w154,w358,w224,w318],[w354,w4,w6,w27,w358,w224,w318],[w249,w4,w6,w154,w27,w358,w224,w318],[w4,w6,w154,w300,w27,w358,w318],[w359,w4,w6,w154,w27,w358,w224,w318],[w359,w4,w6,w154,w27,w358,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 459 [8277409218976610895,5454127446209131709,3737894795909320875,2292882102028204729,3310659906621624821,2149055190356123422,13770924580357689139,6103867691955961604,8946169759425055733,6858407547940209375,5472122862556465711,17717510532086231180,10029008461563649837,12336449382446969311,17383320253849381444,3737757182955203413,6788014380464422396,13309656789056091845,6201850414700531304,15052849843822487054,6192517622566432241,13452774057539002283,15353965131753004650,3692500230653361649,10055205422804345829,16407525990812094291,161555277313407152,16502021754667248469,4464567256091999728,6129954025548013396,12746747750922837899,1031574271519191546,3412133348841664739,213265173201962144,6536227984479988651,5828691096315279135,5995258171989776399,3410785724776359333,13452902287215902288,1431945746659209694,16137788223207552216,17669129684305262659,18038380893775795261,10052585914654172404,1431952352325905291,17723060866049504604,10062235606023377981,13068354902071240075,2155838788099915256,18236165259127878671,12264191038096887284,4464743963319119631,5828655775425099204,17920707190762855727,10055309768901604330,11742395042882524127,90758380569061]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w4,w6,w154,w27,w388,w358,w318],[w389,w4,w6,w154,w27,w358,w224,w318],[w389,w4,w6,w154,w27,w358,w318],[w389,w4,w6,w154,w27,w318],[w426,w4,w6,w154,w27,w358,w224],[w426,w4,w6,w154,w27,w224],[w129,w4,w6,w154,w27,w224,w401,w318],[w129,w4,w6,w154,w27,w401,w318],[w4,w6,w154,w27,w401,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 436 [4464533248300503779,11665786601333109715,13310586902295931460,3337425388470263642,15050901692867436367,13602179174276576596,4465958138301968862,5378197958309138322,10037783938823072586,17669125267669443467,11665786540578300733,4464663221435121141,10039940573167310242,339093117106604882,5452456930977297584,1784750159055309568,4229724688977805643,630558932057019227,10130616397034688075,10136289056308904416,17549176829075295232,4087211090957265693,5996074879597540622,12369774811715426846,6537737556563475957,16236080693419940654,16577211940458062176,16074843577977300306,1431896311095761522,12987803717434258772,15907064951551513125,4890812277191159282,6105720970986869599,5554047634469942528,17920072853861718197,15720146507319816988,6043643282786486263,13309644031648849744,5988997861783752760,2314910592678540085,16070338810108480515,339102325405321858,17679411261975955648,633512533846664509,13081919301920557248,82569694252120]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w129,w4,w6,w154,w27,w311,w318],[w129,w354,w4,w6,w154,w27,w224,w318],[w129,w354,w4,w6,w154,w224,w318],[w129,w354,w4,w6,w27,w224,w318],[w129,w354,w4,w6,w224,w318],[w129,w4,w6,w154,w27,w224,w248,w318],[w129,w4,w6,w154,w27,w248,w318],[w249,w129,w4,w6,w154,w27,w224,w318],[w129,w394,w4,w6,w154,w27,w318],[w129,w4,w6,w154,w300,w27,w318],[w359,w129,w4,w6,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 465 [11947150470936868149,13042775326615099151,6043571160709565272,2185154779838877235,12252026566931046234,6043641944160439179,6043702142791498421,16092192704720058550,15789051548440785491,12347993726896057845,6043695726143463339,16097041495755717305,3770602526646910178,4229824924311301715,1032931519878733403,6043739735949439204,10020135015862561466,14212786125340913067,17718659544052798431,16381014865033416237,4818669305612597425,14640630410656458071,6043783687043779498,10038633382952170846,4463458517470894261,3834043491619692326,4464602346429624229,4464302941424312308,16517714366076335445,16117164078370831024,1005490991460300387,17321089565743620870,3486031328681592333,3513334388041506603,14568568968328032303,5238897765910426335,2162564243204841519,4752657379375467403,13455263726068122669,3311466119569978814,4463325332000145540,13313248258724703094,6574405351837970917,18064752311694701659,4515947340432159005,13030245070487970783,340788560419728580,13059867029164346699,6582957453220668383,1083470714327941212,12322446777825242615,12717955249627979611,7196661682838302954,5484815704911428285,15196433967855459163,6139872072839343610,6710177691838763514,10040969870377349439,3823061732349440227,4463418684998995851,13311658494405225206,4464603514577533624,521846572000034789,339981042569284491,9068048370686538933,5368004090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w359,w129,w4,w6,w154,w27,w318],[w354,w4,w314,w154,w27,w224,w318],[w354,w4,w6,w154,w27,w224,w403,w318],[w585,w4,w6,w154,w27,w318],[w249,w354,w4,w6,w154,w27,w224,w318],[w354,w4,w6,w154,w300,w27,w318],[w354,w4,w6,w154,w27,w224,w584,w318],[w359,w354,w4,w6,w154,w27,w224,w318],[w359,w354,w4,w6,w154,w27,w318],[w4,w6,w154,w482,w27,w224,w318],[w558,w4,w6,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 479 [15754498885144376287,13048048225388519335,6103362268061456568,16396577860133582080,11665787017944937296,6043643282790559221,6473268185564176216,2827681031943838389,3842107814564531883,3678025492902395381,1032859092524590507,12370014176460136331,14175838987843504981,12346123568664568060,2878047463501392715,1491127207752411904,13456386313853922188,148255668447394494,14136237262577077938,10088217228664905224,18065506006003875980,6043626256462459421,14747932341758009147,5705494204691664811,4260319454214798623,16942391431133114867,6349936888108777970,14416549358080249669,2664636640550526455,4464561664505827243,5738415300185814389,5829944753948327378,10517329413880630093,10519499110572765012,15327074261307095732,18398294441540411636,12343604621102238500,4976272047534321579,18119070979944037876,5988975231024766756,10097787572394843950,16096143447396908335,11743071566267741649,6043643726571566351,1152072689421377368,1131232604481380194,2317998111800945506,14729874361029446400,34109014298119292,12758431713071250507,13452256621026331738,12683456298768004276,15046541825748517364,16159461142973923824,2157319544271937779,1138473194738797729,14723586919506425009,12746120306499849549,10583265976609616680,12346821445760600840,4093845609077424]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w241,w4,w154,w27,w248,w318],[w4,w6,w154,w482,w27,w248,w318],[w4,w6,w154,w482,w27,w318],[w558,w4,w6,w154,w27,w248,w318],[w4,w6,w154,w27,w562,w224,w318],[w4,w6,w154,w561,w27,w224,w318],[w524,w6,w154,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 414 [5405944342208601292,16198327233978092558,6631762436863954114,6655014421836553387,415948228499884892,17060174907440480770,341556548511729856,14465571685914312779,16935135810112473864,6557342126275554139,16160109552844407298,5668625480433009728,13837522023224751280,5624841861302602504,12370081625598046964,6587410949646277467,3395910887423029083,15624268047686164267,9502388524008267528,4631024426244705776,846688355878514164,7196659484233429180,16117164666512915128,2387717189273303139,1059953117918797825,16090036688803202052,12707904707541929843,339089394635574974,16911032491601576974,3593954986405650176,10020005736125363027,7734563907728356146,341082458381682357,13602363316266568587,6103867697152347914,15906796711056295307,18229447422012084560,2661659391812395535,9502409072900571650,14172964495738039121,4466080810835772603,17632914493592035088,994174772966181924,7124777094043602193,16081904302361547246,4466092141281438610,99003318]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w4,w6,w364,w154,w27,w318],[w4,w6,w154,w27,w559],[w6,w154,w27,w330,w318],[w4,w6,w154,w27,w301,w318],[w4,w154,w27,w301,w318],[w4,w6,w154,w27,w308,w318],[w4,w6,w154,w27,w321],[w586,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 408 [17705408513517548635,13455266631688500835,17705408646661533925,17706695643637366704,4818606538959596976,17475056462834037837,2386339422388128013,16088020181410726623,17920091944817392786,4463083359404160176,1949806917816593350,14284849272880095149,1129747843937840043,1577964207388602619,16802352835687683678,13646997221986399201,17955274360871083546,4465393656454314470,1590054335607463910,4331974383997534310,17454861870828895402,5403476109316771357,4902172626830798800,4621267937099048106,13840144396644649725,16085835383077848131,17401775078617892320,9168447161606561293,17743606676548845441,4939756296275788516,9315838212078894524,12330393017067133761,16117554427224307371,3311459963324710625,5156867500124792036,11433323604674391326,13452791786920192909,6800683244505377562,11736149843676063201,16115073494279994896,6944609868158201971,6155024104769049779,13888057818112591536,3842481102065303816,2314903122118116531,12703251941106420739,13019940645170103300,10089392223802672388,1200]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w4,w6,w587,w154,w27,w224,w318],[w588,w4,w6,w154,w27,w224,w318],[w4,w6,w154,w499,w27,w224,w318],[w4,w6,w298,w154,w27,w224,w318],[w4,w6,w542,w154,w27,w318],[w359,w4,w6,w154,w499,w27,w318],[w4,w6,w154,w499,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 436 [2234689355302105117,15472634048005808164,5408575782567662777,14200118681997953980,14718314095234042556,17632912320400264619,17753769233921015873,12326630106023742240,1228862593851698124,12682702090547518221,6128841315297002676,1009456130776827056,7066054498417553499,2316451121937998351,5405527917200296704,12354286324020207804,15620958184930586795,337852490365846868,15065122192547892395,17302018394526119152,2395635527536670240,5434610808773083168,12689505410148441451,6182399174202670020,13601221941069401165,8349392500201427162,1439120813261015817,2181437668252992224,13568784934931049020,5035212803685614592,7927648436218761440,5407627207470449631,325348790452400192,14996175385312658399,15212547068248666577,9050646597090801,5425430357257236043,1120425057235514335,631069099157673296,12370091760736538203,2157887364970277558,13018687485208699423,4901310772632161786,10609911939040347136,16914130052669513387,153123601498942209]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w359,w4,w6,w298,w154,w27,w318],[w6,w20,w5,w27,w224,w419],[w6,w20,w5,w300,w27,w318],[w359,w6,w20,w5,w27,w318],[w6,w79,w568,w27,w224,w318],[w354,w4,w6,w79,w27,w224,w318],[w4,w6,w79,w27,w589,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 351 [17346745019943912415,339040867030091837,16272381971101914096,280555560609259552,17677988309848269535,4465939015710837760,7786299030292434103,15811254129436144351,17432794512884460558,15825009019859163954,18357777880198473691,14686377864436947005,3665857519201348798,14631298932929707279,13069259166216539133,2161390078041910327,13676248709504700131,11441845119988038636,15912270528860184443,3845858387640044347,16365506411369524347,12253722555308825563,17062826135611493243,14899012493396329342,14392869775024307166,3313047338123833582,17040227619632775172,14898933346976627692,11443303325522246846,14068326816951279305,9216277420015582014,17732393458085882544,16137274855885088829,9110082618400833329,1056942912826586723,12946502102070332080,6620042940341664442,12347386755941772123,2164783213037927093,27028195343277739,138131509624046082,1159642717147619499,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w536,w4,w6,w79,w27,w318],[w4,w6,w79,w300,w27,w318],[w359,w4,w6,w79,w27,w318],[w4,w6,w5,w300,w27,w590],[w509,w4,w5,w27,w224,w318],[w518,w4,w14,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 357 [13103980316064132011,1117982524050377402,12820253195678781970,157328977716969957,419059800336937051,2314475321448792157,16122095274557579266,4746631089437358979,13628795529778156385,15933467267558526194,17384421630843602260,13426644310280898877,2160840223448895240,6690867803351657236,17477078209452883157,6394002660937241629,12348310940762319026,255315467127878368,18036701569732637443,626055332429648804,12817397394434643230,6393053222626745560,17921335275518670219,6880246516644843349,4746648713674227125,12733682615641134579,12253720544292244976,15856065478005624715,2206722087459687632,13551275803903004555,11429027044231540920,10655269101659398367,4463136768041835697,4463603395447423017,8597032138119731017,5972813136790419403,4276517438066124622,16653840724170237742,14636200977882365457,16509698423402129214,198560691123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w4,w14,w5,w27,w301,w318],[w4,w14,w542,w5,w27,w318],[w126,w253,w6,w5,w27,w224,w318],[w253,w6,w5,w27,w480,w318],[w539,w253,w6,w5,w27,w318],[w518,w253,w6,w5,w27,w224],[w538,w253,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 332 [12307565812033769424,2779810727245176013,6704347874968339167,12669853908762320381,11825895452010470468,4934042986114505309,2369083413921043423,2187985121184972830,5539462863692410068,1225005352055862240,13599953563610360384,17024912493955494845,14631029548283514570,6997662585248765387,13142035559893773813,17055326074712707248,14685072675403677265,206897075161123803,16406865390358319292,5900755515441038497,15783950159533980542,17072261144050912011,795798183330508484,12962800959881939931,835922456389661155,801142716432047957,14821878201845693214,13253445875141889458,2178351180033143267,16590763010043494107,18364340329702876083,13596628619745807112,3390888435211088109,14689503779159731635,14645262544390632422,849996423663127307,773067]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w253,w6,w5,w27,w225,w318],[w247,w253,w6,w5,w27,w318],[w253,w6,w5,w300,w27,w318],[w359,w253,w6,w5,w27,w318],[w539,w126,w4,w6,w5,w27,w318],[w518,w126,w4,w6,w5,w27,w224],[w518,w126,w4,w5,w27,w224],[w4,w6,w5,w281,w27,w153,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 385 [2192609175918756838,16592718928621966953,7218967058046676679,4495136456924195870,15784659768308512475,10655317319744407259,2368732561160212075,14873584624204004960,14645233115361331876,16410199709518318555,6128160815319146673,11845625879710946015,16509645508458201567,809500296699044787,13668633491573694219,13672000140270088368,16505389507580637420,12735529594249986995,801142922567004349,3311641859128867086,16407141972121281941,13478060627548905041,13064946920467418272,12952296164383855539,835711553963906227,49735359626857419,12732207968043740661,1256751733786047168,8337059956514812183,14659948139535364581,5971587824170129355,8368505298439460731,12787701846189102119,12760795284798507792,4676740075259736336,4524743490421801508,18215762947456966203,12703036530565706476,13527648485721446067,648698]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w4,w6,w5,w281,w153,w224,w318],[w4,w6,w5,w281,w27,w153,w318],[w4,w6,w5,w281,w153,w318],[w553,w6,w5,w27,w153,w318],[w4,w554,w6,w5,w27,w153,w318],[w4,w554,w6,w5,w153,w318],[w4,w6,w5,w27,w153,w555]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 375 [62012202350861380,7712044943379923676,4611936836192830468,13478060099465436160,14295623550078880443,14974122894534363811,2594881680134365102,721753162240707099,5450680091502355626,16571560119084592644,4485660057385150861,18206452150525770972,9233030344330715204,2162935360861242432,2462908383832089316,16592921330931278848,7410351476639221459,5469083060000372443,14703774233345811558,2590202013748422212,5071685870939434422,7901072582018507716,305684035428809276,5333568041483346080,1215776206934033578,16455598957014294536,144678431926929108,16161910661605885118,3671531291945103397,13176234190157787892,4748842898285813277,16653770791948962862,1237389908605414928,1125420]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w518,w247,w4,w6,w5,w27],[w6,w5,w27,w330,w153,w318],[w591,w4,w6,w5,w27,w318],[w4,w6,w5,w27,w153,w321],[w518,w4,w6,w5,w300,w27],[w359,w4,w6,w5,w27,w537,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 317 [10817244747724264137,16791349525077878510,2193818185227182112,7253685528437342694,13171654945402178366,14756944567950057068,10289351187627773643,13672009125425102006,1229040405723264732,14637809569700210198,12844208807429786587,57381154130342124,16407954519826870459,3182919804384228544,12732207983335754507,1031417902191918256,12818685153635941947,3317860663767732707,13668621883702177974,11391395789092532448,13601680879201751307,17369150216766013664,1049640815826223553,3211850535813245195,15837975983101359337,16410467148049695199,11178186570873527474,4491183608056270628,16509635400078794299,14698716871353318145,360482248938212348,13059115911820807739,796639381774748500,2969]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w4,w6,w5,w27,w537,w318],[w518,w4,w6,w5,w27,w480],[w126,w4,w16,w27,w224,w318],[w4,w6,w16,w27,w592,w318],[w540,w4,w6,w16,w27,w318],[w4,w6,w16,w300,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 291 [13599940566285885131,17346934137868303549,12746872862360178733,16191792786110677987,4268088890538255281,3173678788356488012,5971979826423877131,3173642646205643550,13596899111790889739,9668653757981572540,4910122328788283621,13347327426206965307,6727549271594364083,12890342156081454336,2193273769608836332,16407149172335293755,5900734156707716867,16368527336346628958,10033461303174301009,10022964087853671710,12322752612762073265,10055216699892542301,16509695649890636203,6133393699654798901,11408155190458340779,10672951591325474507,13596561553107315894,6146662653954698736,4484281053550067916,4259932335956631051,797581465334363056,1038703005839537]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w359,w4,w6,w16,w27,w318],[w126,w509,w4,w5,w27,w224,w318],[w23,w510,w126,w4,w5,w27,w318],[w533,w23,w126,w4,w5,w27,w318],[w23,w126,w4,w5,w300,w318],[w359,w23,w126,w4,w5,w318],[w126,w509,w4,w5,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 361 [12947914067571392203,2184787537880092848,849785097069251387,4484260682511016114,2178367880733520816,5903294107360670181,978370752248769310,12447019078769696522,16103314990691997131,8209133805336091776,12746659446398325471,16069885530789053427,11647398571278577827,2208404992243088890,4674752085114227227,4381345811087245537,2451271296336604658,11530453784064815328,4628590545304818173,14790947394029674589,2163040912933047722,2160007908260002619,2218882888164391844,16509645438917071333,12820823055210179763,2164913303635931312,797599057520408549,14646515482231877809,12731969787865064766,4464560621089584051,16190974055797373897,16191016577041907281,6679373482161806929,17601556348598369786,4500965058527910461,16069957677950396107,16077422453922465699,7833270254907521443,3312303234075749558,16671584018744076129,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w23,w510,w126,w4,w5,w318],[w533,w23,w126,w4,w5,w318],[w126,w556,w6,w5,w27,w318],[w126,w4,w5,w27,w301,w318],[w126,w4,w554,w6,w5,w27,w318],[w126,w4,w554,w6,w5,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 307 [4324860455813074900,1028193197707494336,4616771543272547430,280351416028275876,16150480019155526594,16168028232569470449,5467441278714306624,2306938251816618570,15482088774303080480,17430843907012584550,5180867964486661667,13199474562932217318,5351936749929383142,5353741831841401418,14819883191234086090,9836193605344145892,12453759923474024475,492201689090378445,14171913922135501744,7498738572830044172,16149957581464462342,7124483579966652481,2163040925252197902,342357136403375828,280354153627795520,1108693925329117216,190]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w126,w4,w6,w5,w27,w557],[w126,w4,w542,w5,w27,w224,w318],[w126,w4,w6,w5,w281,w224,w318],[w126,w4,w542,w5,w27,w318],[w126,w4,w6,w5,w281,w27,w318],[w126,w4,w6,w5,w281,w318],[w552,w126,w4,w6,w5,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 415 [4698088783599776502,13919568841545141313,6778733559853497874,16232347202535820822,13167327730840182343,13524515306858412982,17807744829200811,12712254648094950384,344540700251915958,359439276229840192,12702046206847314756,17131943712419199755,7124484466880135168,305689179491577865,741478619200671040,2458413760804571835,14819883191061725408,4647752959821757472,4616260261844632580,9575278485966321,11869993070656208930,17357079375799166132,12454248354833996261,5339910242742553818,5377485164360983263,1225061153536015776,1029913249061274144,10520614388581928522,14759391096303517842,3247903625960018883,1027038615657777154,2179883232097272896,13165059903219302944,12952299492781503414,6682420025447130451,16091373611015793845,13065136806646078050,176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w126,w553,w6,w5,w27,w318],[w126,w4,w6,w5,w27,w555],[w126,w6,w5,w27,w330,w318],[w126,w4,w6,w5,w27,w321],[w359,w126,w4,w542,w5,w27,w318],[w359,w126,w4,w574,w5,w27,w318],[w6,w5,w281,w27,w420,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 371 [5063855149011396310,15808267041930142924,1251548240432557494,7227834723396150806,13176234190169039998,14712781439316995949,2193555114383249639,1042123799048349302,16650906530438655476,2291260103646584384,15125000952879100411,13124604688940325734,16118929412572240749,12568620834739875730,14640751395108338867,1229039255360859318,17787931782536029718,15573196601790869810,3175816061816373756,6968871956265395169,16105418593321182731,12734130123575267490,4664510614618380464,4637878600544697840,4268211698111745232,16072415558670240955,4463069439864993200,16077291790049935594,13524516171663932800,15708830644261906091,13599059844501782815,16149945320175517180,4255342768989879792,18099928203136316336,1070851512283753005,14324595184658869484,14830008183476433661,14857902853818806767,15804804823690235599,14842998111038598158,17204007033028537596,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w6,w5,w27,w420,w224,w318],[w552,w4,w6,w5,w281,w27,w318],[w4,w6,w5,w281,w27,w301,w318],[w552,w227,w4,w6,w5,w27,w318],[w552,w439,w4,w6,w5,w27,w225],[w552,w4,w5,w154,w27,w225,w318],[w552,w24,w4,w5,w27,w225,w318],[w552,w51,w4,w6,w27,w225,w318],[w552,w255,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 440 [17128850719960908006,16627832667044300387,14971882463884930481,18222441497384302278,15793047122807155964,11600407242790066988,13027712731994475274,18225201677799955387,3183473532519705084,16842261242370708458,14106344711694767169,4936678745148739279,4954238647089537759,12746537475441478988,17449215306714336068,17447150615377117453,13745531204652734949,6985013674416000445,13527489382374401748,13821493173294969321,13821205935077380046,16995736302232137678,18329496889977127647,16959560934407260133,6849580141515463915,14487795141403338238,1012956662662687503,7332116499485605561,5450996801360672198,17632917230470450013,16999764167538592644,13586493571693538123,5430677821637520363,10109327919024004427,14465813483369483076,7375888813756302520,509328784504015708,13024056855672962123,13423906590942613182,13971495099063386340,5425548700127970917,13547079154054190266,10154468496150052427,13899439181493354162,13021545777405933768,5407912824737284042,16842260901555555165,5430703138665313457,12820055974812031246,2571389774]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w4,w6,w259,w27,w593,w224,w318],[w594,w4,w6,w259,w27,w224,w318],[w577,w553,w6,w5,w27,w318],[w595,w553,w6,w5,w27,w318],[w553,w6,w5,w27,w578],[w6,w5,w27,w330,w273],[w596,w6,w5,w27,w318],[w597,w4,w6,w542,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 291 [16108509363012880124,7758412754532089409,5452534971913446586,13023201573230393886,8054904226384755643,16481686699346673606,13527604624121707184,14897543348556896628,5425619205862202872,13056180709678074717,6982512049758192820,16633700925270527597,12844225609847389376,13173853229541078749,13395428068869141485,15976193044523696621,14329546737053425894,15790739517960414934,13176896677726761535,17129975677886592749,11365356026169779905,1070568147497258715,3376436316936123359,7488837360041179110,7790905623338670974,5682254303363652382,14622540583270411705,12881084098864999862,6835090309187862125,8218497475269984489,8218494685305238879,2368853091218817839,2368852780944143095,16093037614175901175,16813616504415581984,2237730506366291456,3178292645386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w359,w4,w6,w576,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 73 [21194097632406347,340778558186081099,16972963848448113950,12816877159537619408,13901240000564816814,4268835065943498248,16116794538223329420,630513606140151475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ (stop_d_7_21 ++ (stop_d_7_22 ++ stop_d_7_23))))) ++ ((((stop_d_7_24 ++ (stop_d_7_25 ++ stop_d_7_26)) ++ (stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29))) ++ ((stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32)) ++ (stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35)))) ++ (((stop_d_7_36 ++ (stop_d_7_37 ++ stop_d_7_38)) ++ (stop_d_7_39 ++ (stop_d_7_40 ++ stop_d_7_41))) ++ ((stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44)) ++ (stop_d_7_45 ++ (stop_d_7_46 ++ stop_d_7_47))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append stop_l_7_21 (LevelN_append stop_l_7_22 stop_l_7_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_24 (LevelN_append stop_l_7_25 stop_l_7_26)) (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29))) (LevelN_append (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32)) (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_36 (LevelN_append stop_l_7_37 stop_l_7_38)) (LevelN_append stop_l_7_39 (LevelN_append stop_l_7_40 stop_l_7_41))) (LevelN_append (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44)) (LevelN_append stop_l_7_45 (LevelN_append stop_l_7_46 stop_l_7_47))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 343 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w6,w154,w27,w224,w269],[w14,w6,w5,w27,w224,w269],[w6,w5,w27,w153,w224,w269],[w23,w6,w5,w27,w224,w269],[w126,w6,w5,w27,w224,w269],[w6,w5,w27,w225,w269],[w247,w6,w5,w27,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 432 [17897154557817327117,3154496642986485653,6869381123479269487,5560924251685353211,12647217253488195151,10877556971836798166,8129532935078235921,8578527289715658999,1509400318115216191,7778129064233189863,8682727275857244391,1221040657088442830,17842718702465655777,8682789770389569354,12032280549561166071,12904809464917278503,939927344856117424,5401134493935553267,134842421190137779,1259613001721026551,5714336880598834955,5551699702546862257,1905549763587202939,13307867708255695148,1006397088574676503,12643588828862910435,16651200317753990772,12653137924018959040,17452015013671960185,12826457824768942861,10589281755490917904,17358858213497978637,8931361629734076412,3178538217060159385,9654379982636970689,12968449051989506879,11167114495106912119,8198793951645769511,12968449052016348145,3437367189340891439,14967746326497965049,9358476704577919999,5724671143162278174,1059743417402107387,16795908700445860855,17647835570214188276,15125669832431307037,15138584017566228260,17951789977256989940,16100737153648831508,8174279274829115760,16118648707847519583,16118648533450551664,17478996918913306992,225417609]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w541,w6,w5,w27,w224,w269],[w549,w6,w5,w27,w224,w269],[w543,w6,w27,w224,w269],[w6,w5,w300,w27,w269],[w359,w6,w5,w27,w269],[w6,w5,w270,w27,w224,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 297 [11504742079495867948,16697923443576610425,14351869174197369072,8350455868264779378,16081961266394725132,17954911691810720400,11397653110873778601,16077306208806036169,1016809733902497776,3202835115383265455,16828809900620607767,17350030440542972949,4480095427213491981,3227940613670943737,13937226658931667262,16203018174021093305,2158044148449508112,16339597972459105321,9153581618869185682,5550701916969242102,12615977635995578703,17985863554144638967,15856901668970909115,18162744678364943604,16111917998051100685,13929515797476601984,11664064586560869058,16081952327406778769,3211851110204479680,16137508551311548201,4548242819451398336,16828841297510665727,1004515571086188313,8042428292871975327,17503776642048700700,15691071932099144841,16112767914684051648,16834189259927767536,9436986728605748722,11664202975775823097,280013241469128337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w363,w6,w5,w27,w224,w269],[w4,w14,w154,w27,w224,w318],[w4,w6,w154,w27,w153,w224,w318],[w126,w4,w6,w154,w27,w224,w318],[w126,w4,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 424 [1778653554637135729,1004511559137939639,11664163128471507935,1004633570897121176,797663860027641823,16342840868832665361,1005122062189317106,10345557728444689631,7754040560241626781,2192086396734332779,7416706030734595821,16664716259697849952,12997225158630880945,16624842774553542886,11664263789899900657,9128639149454160125,17415946429321907998,1039139603433908080,18176282850839716707,2157452259057034528,4574601103550079803,861285620623548023,16072902068267871083,16624825180541023665,11177359581925547504,17518802258462350660,1038957623682031901,6881224988145619423,68911682446815719,8418892299116605445,16104786364078280919,2189329153169125569,18058667805765214458,15294478020454249697,8420073172017086708,7738011983375689485,11978559488597080079,6878737670714319814,17502876217092284024,7727083993653209867,13190598333278723870,16116778834902085862,17430975666733402049,1116464297217597185,12654361753339978488,139865274233860592,17014021872582981327,17806746903861776316,3423006400689090432,7130939290920386806,7130429071240132623,5041575223742559327,3251019140929812687,5556861532017775071,2157258775025013215,11308573249002403709,142654680654795231,512924336678454775]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w4,w6,w154,w27,w224,w225,w318],[w4,w6,w154,w27,w225,w318],[w4,w154,w27,w224,w225,w318],[w4,w154,w27,w225,w318],[w263,w4,w154,w27,w224,w318],[w247,w4,w6,w154,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 439 [16963771080279658091,5421466912195047094,5432662831959246006,13164557341132481039,1039024323192861878,483767588592464847,5535451093015137899,337852439456502239,8417400649082851392,67559149629665310,2157229376745053680,16649084828644403197,13776347681748594898,4351539627654629046,16692019422255538278,12816978920280078001,1111099639021495990,1017240732159764144,1098953008292437492,13763208212601839216,16046851828738825713,5404599592743460529,14176962259434884028,13529583107237131451,7934768468958902062,12686565993900138975,11365960641031748548,1133906721184238411,13547104531728024752,2484803665131069919,8919603107758925495,11525546785581583118,17506512042337497843,4178148170153522079,13548511871631127455,13699381489551275964,14682930908353061343,18366206478186381563,1089299156490321437,13561479752954137543,13601116527116107999,17428700124272259814,13216775471179937457,13180750466342891750,8919304808033903806,17428718480809647902,1133864478287084532,14683059353405890160,461321953549254267,4895487834120582832,17428653481249472756,12819372223194265463,14287172900506564278,16647264961088076899,13969935609191904945,5328285087181485748,25355284959]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w4,w6,w128,w154,w27,w224,w318],[w4,w6,w154,w27,w358,w224,w318],[w129,w4,w6,w154,w27,w224,w318],[w354,w4,w6,w154,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 533 [1364924857341521901,16122638133726679021,3395979303756684529,1368776326800862561,17082996569515486701,1086195648292909359,18362670277620356094,7419318025406254931,15064377213981192043,8027368235254747385,13969958175462071798,17595314283725409525,16095335038687628573,16087406464590871265,16132159832162630129,16126535257600949745,1165857070452436994,4624619586036302559,1081133106282316272,206908309474898142,17352603834592089079,16113930014249943085,14771509771645090562,3313526583745053407,18375494904152514512,16087418685730668512,3310729425345966098,1104495988341743409,4558734577366982910,3842515214759361084,2374915570853159155,14119718514546892643,14119545436091923519,6782293366415949343,3601202922323900942,7934766717999649503,5238886972657492447,16104922813841780255,14941539348220082434,3311024972514589373,12362713007006896001,14944620918761819051,18091768231057421565,16137793343612895533,18307940647798365458,17921183022551462189,1234795036299562465,12821219871254782687,7733260236197334872,11664228294850340346,18370710504394372796,2512812183752865126,4541126156530888179,10019752772622233073,11761418223203430737,6021087916956005263,4103686304195361013,3994523491254350735,11664218467031627359,16103779328653909852,16131082400915387089,16117505516462010849,17417877106847905009,2161149338626423397,9380425328039359983,3310497166882579167,17383844181618909106,4578865554991604269,3665652117637574129,12819038441450081105,1106595464895068856,18067913810348531522,17294631590585925933,3687867618404576102,5558836339409599152,6561090562310344107,9292533720141226740,6585095765995006891,7130805899651036719,10318298903844599343,17667413666526524852,17623136034520375122,16275883837643890481,9448352818776740349,16116975888990421791,3312435869019666450,16117163866779213714,18066993351218607410,3665775262944124708,2247853470219709944,190345199147731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w4,w6,w154,w27,w224,w248,w318],[w4,w6,w154,w27,w248,w318],[w249,w4,w6,w154,w27,w224,w318],[w394,w4,w6,w154,w27,w318],[w4,w6,w154,w300,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 473 [13456701467162431723,13741008793611124686,1147011623975322805,2372111339780531378,17501003867393944352,341082458248203549,16180497836656344139,13484586163057326273,67742012157202186,5404584036939859152,5450250482879562928,10088217866507650224,337923923822510155,4615427762818846092,13455266619794502559,433950436122817973,17303610362455787099,4633534462564824131,14064172986349769183,3310352484769911007,70574061379365840,3665880815958622223,2454236256426389518,13180664969727840480,483772698163407716,14989862600744586141,16068925951780586676,10091805095168880962,1058857095371953329,16046853026138279600,1147093013847203505,16478825031292554928,14172910519997902336,16108282990127527099,3313843244423314946,39406561168916563,39406820120391820,6605455779426962572,1106595447308247055,70566927993409344,70562322665092159,3310428278505030367,5184869130776456004,13094984156113222747,9220545967690565621,6894437040248583668,16932919833148460879,17630885683841011188,16117239771649407221,18075965503005441570,16138383165065486325,16100614920034049904,17644945971327995387,18146483799120606989,13688424967699298061,17802162115394367711,1067900583105002527,3310162649059168077,18433250098230071156,18000881112904228858,1118069116566847169,11614202977899836624,17432342768478266079,18167324548321513216,6828003825571197184]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w4,w6,w154,w27,w224,w584,w318],[w359,w4,w6,w154,w27,w224,w318],[w359,w4,w6,w154,w27,w318],[w6,w20,w5,w27,w224,w318],[w4,w6,w79,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 442 [6138919889395719427,2374242522507529011,3603446376139372107,2157317680238627008,16162094959833690269,1010693835663804080,1359959673113559775,17314938348249150801,17295142308201492480,12682401034770629677,5429288963776251140,12721548239069830912,12742004460938647748,12830732681199952116,13548152247157175476,21343917018756784,15325754706573017823,2093805321776208064,2155849742283374827,12703252328156437995,630762471055622398,5404509896985022027,10088270195697894576,18091767986698895840,337786499940418349,1083326854197084235,630504978702667520,21120245238909120,17346754361856344287,17296020613034472493,17596371890868258093,1156333293215360301,3421625174638657552,17852515020089384717,17852515020089384914,17472855987454009298,64034921780355718,778943450580103647,1359859685871324096,9580263303753212,1364844394349768738,7787565667257335215,16059186662013251887,3312254309403381182,1366498832735284277,3417127102732906348,5971741348668576497,9093294679574630084,17106129298200095614,6946500535573635375,13164557688213010294,7744474720085916118,8443669924843777806,4746521684293534175,16074505894801780209,8161049969024830034,126]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w4,w6,w5,w27,w276,w318],[w4,w6,w5,w27,w224,w590],[w4,w14,w5,w27,w153,w224,w318],[w4,w14,w6,w5,w300,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 296 [13695443034991959659,6817802136365854660,13107372122440787639,12819132176477244347,16209277210392781044,13483374775998591465,18281007120129928222,18281007931479764819,7743344507431279410,18023216567489014974,3312712176643533139,4491186922286344645,14645208782323002939,16623322270765119294,7770167256863388597,16667350408895544222,4270571279183046321,17814883826270463790,15842492357622097197,15041386609746718207,2248717593686621371,7331697314069871805,15254742919468137931,3222236661244017851,15933678654450306827,2259996717210391039,6629259982838824141,18276949584818974861,14208287264457406495,15129211762912463760,15129229356154298365,18234884535521107392,13824377656981585357,18239385784510320384,4310494280607913425,2355628944452342261,4254706412977984959,3874994]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w359,w4,w14,w6,w5,w27,w318],[w253,w6,w5,w27,w153,w224,w318],[w253,w6,w5,w27,w224,w318],[w126,w4,w6,w5,w27,w153,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 358 [13856463007466414283,3310673818312293124,17295230270140702726,13906212997787814865,949995418288316174,13777932639569431532,4268186477144046772,12739311325788551759,16090217996719373056,3386768443852196690,792836985139015866,7632761384886079,2161921339004304133,795827294977635595,16407709787862272827,1011971583443713202,933741247059505329,12782024150808244453,5972813109478704227,7214200233107205691,3904056560702350047,12818292171661319739,15798076891887709693,18283558732015852491,13672291523767416259,15820316449466858940,6751672944404978476,4281866985314057279,7377705345925439291,15842268716411011551,17709278283217220875,4746525571177791427,13358485650438237686,12821098000221974707,309075377661275312,6250077875738223626,4308602595262577845,13219911471362826975,16624288942157420214,6299259020460340293,17357911893672803131,13430542245765598979,65221028157791859]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w126,w4,w5,w27,w153,w224,w318],[w4,w6,w5,w27,w153,w224,w225,w318],[w4,w6,w5,w27,w153,w225,w318],[w247,w4,w6,w5,w27,w153,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 373 [4945220563005415115,16407710139604771914,14630915274910710962,7942954946427252491,8350713738551456997,805646752273611579,18177779205939159775,13116237950264045508,2158468280919444332,4624751818770901851,5788251714398498923,15433266377451288244,14139899510513872368,5524715735638279364,13478072690342675532,8760223548280945595,1028582024050862955,11992856352355148742,7351673831749347068,4676620872591031415,13000602705892651487,11868192986773538486,12819289648318925732,32333679399223526,13476112332197677632,10698633468947708736,459774940688965241,19141277743007408,5495362273082732554,8250383431691338948,5062581107916601159,7367685393533355534,4357081104250203558,7740361639742395895,14576687739224319668,5158564472312198220,2002202105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w4,w6,w5,w300,w27,w153,w318],[w359,w4,w6,w5,w27,w153,w224,w318],[w359,w4,w6,w5,w27,w153,w318],[w4,w6,w5,w27,w480,w153,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 319 [16093596692852842187,15257266328636798578,3311197627558384566,16193113623815195526,5007898218938103121,17574101086916058618,14043265859704273793,12949396195730711484,17343563869003143155,12731870809647083863,4305987361267823843,12948897256648717241,265745735684108780,6273922971581144891,14104345717615345605,12704666691233311934,4272600694927327459,16408160459191149883,13525360520771978433,13395377321306014651,4612790692080761235,17560578930107109440,1202667202553816877,3331324870954889483,17563109338039401468,13087192008853526061,4252436974921929184,5972813109469523774,13178573632009095995,12950544603596714992,4524743490421255347,12890346467167530299,849785097202561980,16513843665671975391,12991271541500007344,16509698284210341107,13707600824375231411,12757308720706467199,2178419567031989168,4070495674123]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w539,w4,w6,w5,w27,w153,w224,w318],[w539,w4,w6,w5,w27,w153,w318],[w539,w4,w6,w5,w27,w318],[w518,w4,w6,w5,w27,w153,w224],[w518,w4,w6,w5,w27,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 333 [12948382651398168267,1673996885091923638,14644364567849489777,49735357000576059,4272541672678505221,12949395962550478139,10644792016206281659,4629704732068328377,13025454105663585872,4490630547093786800,16408813424550358587,14630800141770276018,2158721621986238219,7124481558709331419,16407936033429173178,13173274150245707346,13527471032897321875,1005124818727517147,13496178380921289581,17076784454405139643,13173275185313084235,15050852506818297796,16089970171603449014,2205183678462232272,795748857089309515,2186235319925328657,1228094706356271931,17502030375113504523,13669238206235622194,12817058991729683955,16072849503416702335,4788496035929635682,12747243388210064955,10645509923516839395,16072832753046469435,8300093913958631888,3448598374278888885,16282723971042096051,16514127958494986719,3358668135085242171,2246897345735520991,131423461278]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w4,w6,w16,w27,w224,w318],[w4,w6,w5,w27,w254,w318],[w23,w126,w4,w5,w27,w224,w318],[w23,w126,w4,w5,w224,w318],[w23,w4,w6,w5,w300,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 308 [12948900842607812203,17814260414066093244,15471757901717170056,13078008939863533241,4746616379732743091,16110534691827166713,9111821646746071170,16139984131764985451,16986649479132527584,14680529611891056050,12949170433030863796,13483385724513205075,16983612660446378828,16080153007177315009,16091615166724488530,7743348793825213810,283980428251941646,2196147130434028255,8425305694096569317,16408085819468774583,11825876149654212178,13151319061083554527,13223377108375335859,17307153831585394662,17296218265959134466,3415169402870405165,8533395971969842352,17316876694971616759,1025552360447079682,13627676123865168843,18213088715312419299,13199475746159672273,2218879591919468091,17056913126285161445,13596561553108022193,64736311684871920,13822360619552144860,16407709784642956787,2157418507312770642,12818283237357588820,944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w359,w23,w4,w6,w5,w27,w318],[w510,w126,w4,w6,w5,w27,w318],[w126,w4,w6,w5,w27,w224,w583,w318],[w533,w126,w4,w6,w5,w27,w224,w318],[w533,w126,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 433 [16158576225784410171,797331419846884947,13817294056333750449,4258203978476225459,13347424526820920094,4308602607358488755,5899911275576232734,9430321028333102341,2178368181825036470,7253097734705230052,14424455544228934372,1506504588705759967,16476096273391735012,17653348357095337152,14591959636200030477,2003445207739797059,1029778094405157832,3311452653005088463,12269083312353632056,14902076686956548836,17338863720404922543,11411923586810360004,17320102765819651577,16072786329568987907,13164831642315455025,12728814140846376627,8148982325690414006,9430257018340068416,2583784663090271,5405723547269886231,773417386945563460,17358014667559402575,13781261288338292739,57772757995490818,315361945494756874,16077358380587605828,12665249155879924370,5353388297289647340,660109806446885390,12453548087089827423,577067404149001434,5332277630808748260,288397699294879488,598143457207304]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w533,w4,w6,w5,w27,w318],[w126,w4,w6,w5,w27,w224,w225,w318],[w126,w4,w6,w5,w27,w225,w318],[w126,w247,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 357 [13525012469643983803,13527561137591750139,5471025742119615276,18225219192691121643,2014317985358277100,5442896951193931999,6722500489852260575,7732617268582505803,343615437227639883,14144764830135925691,14608475475374486724,449249759720993988,17612301777800752310,483016448945318716,5984708105689122487,12698753667206216192,14149877606330326787,11868228869637676655,5497844073832882404,10441398561554041776,1028587304319154071,8529930147863924214,17586111373528495047,7729275047582055453,4629775914960861035,2801732492205684,4674820303660938404,7899848578364521403,13603701338843559019,17727935570238140646,4631587638458341677,18195350638307852302,7718745828520089645,11962675576395183134,1038957650780604278,8351560807905762804,6490947849835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w126,w4,w6,w5,w300,w27,w318],[w126,w4,w6,w5,w27,w224,w584,w318],[w359,w126,w4,w6,w5,w27,w224,w318],[w359,w126,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 449 [15905341477303774667,2291630699571110838,15875088376526654552,13627889881664174924,14684843154475688112,18210339408664378143,10583394213171082625,12822800057374997687,2283878824479279931,17690685484886105080,6349980708320026497,13271541094443624479,18234577901847430394,18050974522739449659,6187054585689213825,14194449603710237499,10583208777151986223,9364022355074686168,13820628888301608715,14180211268137563059,6625844315522010036,1066040070576511243,49735359634553659,12682668372142136821,12818716832995652534,3403316020834423731,14677437280603386042,5495741430992520884,1117700850442790603,4252506701121894064,4322590244960540475,14771889258229615419,14608475475374263372,11744469395488945348,16149943722112236079,12698759013934801648,285139666048339459,12682330319127638221,14761586046981683968,57245442341817412,16069971100687766239,18218570147313965714,14749483397503524804,1025691292938398895,339356553812354229,14630800538586516238,13416000143782391755,12735251430843458300,17577745933459968759,3389749968365396725,16085451471994892122,9286155803809592962,6498504846440353981,1038710740137355]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w4,w6,w5,w281,w27,w224,w318],[w552,w4,w6,w5,w27,w224,w318],[w4,w6,w5,w281,w27,w225,w318],[w4,w6,w5,w281,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 372 [18198460380605115644,3314014641784114061,17685391644239781817,18229705963007110177,16813893353009560556,16108792155158657237,14827732944068348385,16129129625578924804,18283217205149503074,10204394925424848571,10199891803727809421,15198444621329874763,13025753446907322008,3213776801693955563,13520081026072889644,11219567677887198655,4260954710103101115,14102656860763864027,6033085957491966900,5673211850483633723,3211851177483062331,16522523944553324793,12892593950011143345,13113670629335981724,17504282919608138580,3367376284285490205,12963961976244608661,5471025742130942443,17076801287711645163,18225219953182625734,6265329196121976060,17929641415562286569,14153415963668704797,18137192260209765124,13102612563448413019,15327392016385823924,2204743927458411989,13501399971418545851,16985813347210551134,18255048000939998096,17685595428238605965,10767993269920979798,17933290667087270367,15053527907146108348,15331871601090702847,3314597042570276351,15680382549007310633,15623771250681244600,9248408]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w552,w4,w6,w5,w27,w225,w318],[w4,w6,w259,w27,w224,w318],[w4,w6,w5,w27,w598,w224,w318],[w4,w6,w5,w523,w27,w224,w318],[w553,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 349 [12753345797520424188,6722549791794547878,3310686362452482653,14974134259987364825,14971291033988412606,3310967880833552079,2158432628510157305,3310162347399765838,13015484302578633514,6747713759136194043,10710368255645408587,4508925376396770078,18186856799778971323,6815686468640898123,16625555579705145015,6498118886577335217,16789686505032572747,16983611987986545585,13020440108500499345,2237791081858904803,13213170649024803762,13165909301261552358,16409378592701985515,13483378362337704400,14104064472402049822,3213898415715628228,7762958824328106697,5899711135786355486,2449902904450991280,7127991426430782902,2157314239971948009,7731570514290699039,18058672743564360542,368714900526794013,11263272573837032011,16984416476500769566,1122180450569131204,16984175144111242170,9213077152410811281,18282260294674151108,14035928792587536941,5185355239518293426,8277445138572571103,4601512391779475297,15790733546605770434,162089845856026587]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w4,w554,w6,w5,w27,w318],[w4,w6,w5,w27,w555],[w6,w5,w27,w330,w318],[w4,w6,w5,w27,w301,w318],[w4,w6,w5,w27,w321],[w586,w4,w6,w5,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 363 [7201496624053052400,2323404357041587775,796858002272364095,797050204102600688,13847443015673641743,18090686963591999490,16069814198148657328,2211533365040774274,17812578438660227616,18284437684784978738,2158880969496451890,18023257213999904549,2242279034991474677,17752676216116082170,9286260138830682125,15809766505101582181,17780844492319094491,18282016894652012557,2591118857713965069,15842352931127942107,15842295686922125245,18280900005106197215,4748434737439982365,4349929630734540604,16203696341899824564,1727156792974055413,4818638355996794692,18434324949278711623,16486414756548506925,1005505395210617984,17713885780471923774,1727409437847447853,18280465789977395583,17523306029103700786,3232233222782835529,10677459255657881438,16075725172348264945,11670128052320520338,15847078571230282911,15326008682215169004,7712929712076426761,5479674239935794235,10577162192443849548,18229705963003246892,13818369529380817900,426088187379364787,46212427844354123,16791085927374717003,16815647965769348275,16983611987999390641,48017]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w4,w6,w542,w5,w27,w224,w318],[w359,w4,w6,w542,w5,w27,w318],[w4,w6,w542,w5,w27,w318],[w359,w4,w574,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 343) (nx := stop_x_7) (decHints stop_P 375 [2304977611906673916,17015162126316216066,5430774205988405467,3367351924222127356,1010126742760625535,16983280869411381323,12682839180828731653,13024527798827223508,17335697196157979659,17954774850809237408,16984406104091741088,17504283936910382546,16985623668538337623,6826115694181293554,1061544455024917424,16985623667402324916,18225202363112422544,17072298450691555580,5415578287771175680,1061448639437401340,11066152691862397003,5425430347633085246,17944957768959722688,10556238686561102323,986373754118750302,2158284281133900511,7286253577694035045,4615832448316024569,445275992568578783,9169339355828712452,17315285331360251650,198946333465430311,13477461730634057172,66342878106597051,13822369399876566715,17072298446963841979,18225202363112422652,18432162212715687148,16856125600116228893,3593591351046748933,4032041402586770940,13108091769163809984,16837039207364627972,26630385824408755]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ stop_d_8_16) ++ (stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 stop_l_8_16) (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 96 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w6,w5,w27,w224,w269],[w4,w6,w154,w27,w224,w318],[w4,w14,w6,w5,w27,w224,w318],[w4,w6,w5,w27,w153,w224,w318],[w23,w4,w6,w5,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 96) (nx := stop_x_8) (decHints stop_P 416 [6878105904350170381,17944022158822839800,15807401786008956692,6888617306297400544,14509176067892122876,17352598268333232610,12747950983813729568,13150347044830796022,17777818606762952438,17847552076128718699,9211532563896233832,2165500374114327033,7635978372796772367,2264041831999893983,2447345274127054514,1222374166195478379,15487295717817280246,1366691168346009310,13166785774351774711,13391965755834066678,13505005883560687286,13025754510397978767,14319633911144751350,17358766390033954482,11415388052839042918,8003167494723397303,8534153001595572470,6627749442675392286,2248822111851689959,13597409323048369342,13564625619815178748,13452106935311213043,8953090074493305852,16284093074617679739,17684373489272480247,14336847372408810465,8028713015556111231,13216843303807056369,16281561403757933942,6782388010017463611,17358763405416201759,13511326149270863703,14180075286280485747,18140079146758026164,18018869086384814109,17492141339858189216,13195232411915852061,2445708256541876726,2159017986342329963,2264021562373860137,7749001396035569342,13407052591149050811,2192022625067643590,4106356409891184485,7833568159579716411,16623322330885060470,4268101720332031737,2195046759903129685,4303453583282880991,2023]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w126,w4,w6,w5,w27,w224,w318],[w4,w6,w5,w27,w224,w225,w318],[w4,w6,w5,w27,w225,w318],[w263,w4,w6,w5,w27,w224,w318],[w247,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 96) (nx := stop_x_8) (decHints stop_P 463 [2270080183130257423,18002347733117028082,14191096111664406065,13815804635828767391,17819834410593930235,11598787958353895328,7746464104045875051,17518862857188472111,1108721203255185234,7130939290920379128,9293845449220764151,17775481189891535647,3599835368791637809,8028629198676388715,5722890942691383805,8295466900988348668,17667394792326296879,17812285317088223025,11664263645414895377,2247850114287655153,13821202796234536819,13015649197666251958,14677482762501279684,1061479502129187764,1005966596058624543,15344959679214086970,12785555806740561771,7732201976792669174,5495505025315346105,11365761977043172110,5484984397635325627,13815720174332721934,13025749232642091966,18139286420881204427,17778539775570918304,18388114775439526413,17508675155813936963,17506794535210229983,16089687993452912571,11026493359143875744,4582118224115142135,12988298811488827380,10858430269357783542,17599984829921032043,8376488580272339892,18139302753004812185,3223336643723386809,13898032729720337097,11365693804749319102,2214604425180199867,17360177542035381661,18137017005276613686,16625617530335837088,15856611122210628785,5529096858703952971,18284859740149639438,1030404084846193515,1005637252888075883,13972715041616317660,13496245877551641060,4489185158586383948,5525087662777802975,15704826939529355102,1111091634837855820,15050858408592761851,5185401599270301946,7201378906325120503,9200024967211614047,12175124048911595192,16118655107284635499,18090813265695275728,8753132828592]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w4,w6,w5,w300,w27,w318],[w4,w6,w5,w27,w224,w584,w318],[w359,w4,w6,w5,w27,w224,w318],[w359,w4,w6,w5,w27,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 96) (nx := stop_x_8) (decHints stop_P 342 [2258570588396249021,17474212557711342557,16930374056485342417,1007633691133681228,5329307430570172248,2254610299791070351,2886235004661665277,14965263976748678431,18203473812492054756,17637446475446525889,2886241246040041485,2288105821450403103,13899453562088112637,5331170273886150130,3800703622703750942,18179682723772453343,1030404351141296955,16121516609733009339,2158548385150178385,239217768584568629,14678573421430782779,16793064204754727140,5529096858232927409,16121651977705601806,3336247162775180113,5497898969042567657,13901409251534720187,1007594791009057714,2157483371768232876,6898280682528619323,13027701943295863735,14559872317384270075,18191726322081844943,16487343773005952863,6872093654366079920,531225772870202551,13027700843847026879,17633667642232718539,5497975183342718069,2202511781315002857,16121684961194085964,18068687702148905664,11509893456826710994,13507974647905983995,12883033879152686943,18243989791583474379,15201724426845400077,3435135996846929759,11151158552430382589,6861224548809415775,17825027385756950007,17578235135864725415,6861224545655668633,4582962373435406327,15]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w27,w224,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 41 [18018812095081210399,2207032440251359136,6883172492634987933,17676354710721766905,9123482096817360053,7276795864872512015,543866275247]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 282864673570221736
def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 40) (p1 := 44) (p2 := 45) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130461__k13

theorem PEqualNP.Outside.V_meta_130461__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (282864673570221736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (282864673570221736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130461__k13.upper, PEqualNP.Outside.V_meta_130461__k13.lower⟩
