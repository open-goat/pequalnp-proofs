import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127884__k13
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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

def hintZipCore (palette : Array Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: cs, extra => match palette[c]? with
    | some v => v :: hintZipCore palette cs extra
    | none => extra.headD 0 :: hintZipCore palette cs (extra.drop 1)
def hintZip (palette : List Nat) (count : Nat) (codes extra : List Nat) : List Nat :=
  hintZipCore palette.toArray (codes.take count) extra

def A : Nat := 0xffff2222
def B : Nat := 0xffffaaaa
def C : Nat := 0x222200002222
def D : Nat := 0x303000003030
def E : Nat := 0x333300000000
def F : Nat := 0x444400004444
def G : Nat := 0x4444cccccccc
def H : Nat := 0x505000005050
def I : Nat := 0x5050f0f0f0f0
def J : Nat := 0x550000005500
def K : Nat := 0x5500ff00ff00
def L : Nat := 0x555500000000
def M : Nat := 0x55ff00000000
def N : Nat := 0x777700000000
def O : Nat := 0x888800008888
def P : Nat := 0xa0a00000a0a0
def Q : Nat := 0xaa000000aa00
def R : Nat := 0xaaaa00000000
def S : Nat := 0xaaaa0000aaaa
def T : Nat := 0xaaaaaaaaaaaa
def U : Nat := 0xc0c00000c0c0
def V : Nat := 0xcccc00000000
def X : Nat := 0xcccc0000cccc
def Y : Nat := 0xcccccccccccc
def Z : Nat := 0xdcdc0000dcdc
def AA : Nat := 0xdddd00000000
def AB : Nat := 0xdddd0000cccc
def AC : Nat := 0xeeee0000eeee
def AD : Nat := 0xf0000000f000
def AE : Nat := 0xf0f00000f0f0
def AF : Nat := 0xff0000000000
def AG : Nat := 0xff000000ff00
def AH : Nat := 0xffff00000000
def AI : Nat := 0xa000a000a000a
def AJ : Nat := 0xaa00aa00aa00aa
def AK : Nat := 0xaaaaaa00aaaaaa
def AL : Nat := 0xcc00cc00cc00cc
def AM : Nat := 0xf000f000f000f0
def AN : Nat := 0xfc00fc00fc00fc
def AO : Nat := 0xffffff00000000
def AP : Nat := 0x202020202020202
def AQ : Nat := 0x2aa02aa02aa02aa
def AR : Nat := 0x300030003000300
def AS : Nat := 0x500050005000500
def AT : Nat := 0x808080808080808
def AU : Nat := 0x80a080a080a080a
def AV : Nat := 0xa000a000a000a00
def AW : Nat := 0xa0a0a0a0a0a0a0a
def AX : Nat := 0xa0aaaaa0a0aaaaa
def AY : Nat := 0xaaa0aaa0aaa0aaa
def AZ : Nat := 0xb0a0b0a0b0a0b0a
def BA : Nat := 0xc0c0c0c0c0c0c0c
def BB : Nat := 0xc0ccccc0c0ccccc
def BC : Nat := 0xcae0cae0cae0cae
def BD : Nat := 0xccc0ccc0ccc0ccc
def BE : Nat := 0xd000d000d000d00
def BF : Nat := 0xd0c0d0c0d0c0d0c
def BG : Nat := 0xe000e000e000e00
def BH : Nat := 0xe0c0e0c0e0c0e0c
def BI : Nat := 0xe0e0e0e0e0e0e0e
def BJ : Nat := 0xf000f000f000f00
def BK : Nat := 0xf0c0f0c0f0c0f0c
def BL : Nat := 0x1010101010101010
def BM : Nat := 0x1010505070707070
def BN : Nat := 0x2020202020202020
def BO : Nat := 0x2222222222222222
def BP : Nat := 0x22222222aaaaaaaa
def BQ : Nat := 0x2222333322222222
def BR : Nat := 0x2222aaaa2222aaaa
def BS : Nat := 0x2222ffff00000000
def BT : Nat := 0x2222ffff22222222
def BU : Nat := 0x22aa22aa22aa22aa
def BV : Nat := 0x2a2a2a2a2a2a2a2a
def BW : Nat := 0x2f222f222f222f22
def BX : Nat := 0x3030303030303030
def BY : Nat := 0x30f020f020f020f0
def BZ : Nat := 0x30f030f030f030f0
def CA : Nat := 0x3100310031003100
def CB : Nat := 0x3300330033003300
def CC : Nat := 0x3333000033330000
def CD : Nat := 0x3333222200000000
def CE : Nat := 0x3333222222222222
def CF : Nat := 0x3333222233332222
def CG : Nat := 0x3333333300000000
def CH : Nat := 0x3333cccc3333cccc
def CI : Nat := 0x3333ffff00000000
def CJ : Nat := 0x3b0a3b0a3b0a3b0a
def CK : Nat := 0x3c003c003c003c00
def CL : Nat := 0x3c3c3c3c3c3c3c3c
def CM : Nat := 0x3e2a3e2a3e2a3e2a
def CN : Nat := 0x3f003f003f003f00
def CO : Nat := 0x4040404040404040
def CP : Nat := 0x4444444400000000
def CQ : Nat := 0x4444444444444444
def CR : Nat := 0x44444444cccccccc
def CS : Nat := 0x4444cccc4444cccc
def CT : Nat := 0x44cc44cc44cc44cc
def CU : Nat := 0x4544454445444544
def CV : Nat := 0x4c4c4c4c4c4c4c4c
def CW : Nat := 0x5000500050005000
def CX : Nat := 0x5050505050505050
def CY : Nat := 0x50f050f050f050f0
def CZ : Nat := 0x5400540054005400
def DA : Nat := 0x5454545454545454
def DB : Nat := 0x54fc54fc54fc54fc
def DC : Nat := 0x5500550055005500
def DD : Nat := 0x55005500ff00ff00
def DE : Nat := 0x5550555055505550
def DF : Nat := 0x5555000000000000
def DG : Nat := 0x5555000055550000
def DH : Nat := 0x55550000aaaaaaaa
def DI : Nat := 0x55550000ffff0000
def DJ : Nat := 0x5555444455554444
def DK : Nat := 0x5555500055555000
def DL : Nat := 0x5555555500000000
def DM : Nat := 0x5555aaaa5555aaaa
def DN : Nat := 0x5555ffff00000000
def DO : Nat := 0x55ff000055ff0000
def DP : Nat := 0x55ff55ff00000000
def DQ : Nat := 0x56aa56aa56aa56aa
def DR : Nat := 0x5700570057005700
def DS : Nat := 0x5f005f005f005f00
def DT : Nat := 0x5f5f00005f5f0000
def DU : Nat := 0x6666666666666666
def DV : Nat := 0x7070707070707070
def DW : Nat := 0x7575757500000000
def DX : Nat := 0x7777000000000000
def DY : Nat := 0x7777000077770000
def DZ : Nat := 0x7777222200000000
def EA : Nat := 0x7777222277772222
def EB : Nat := 0x7777333300000000
def EC : Nat := 0x7777777700000000
def ED : Nat := 0x7f7f7f7f00000000
def EE : Nat := 0x8080808080808080
def EF : Nat := 0x8888888800000000
def EG : Nat := 0x8888888888888888
def EH : Nat := 0x88888888aaaaaaaa
def EI : Nat := 0x88888888cccccccc
def EJ : Nat := 0x8888aaaa8888aaaa
def EK : Nat := 0x8888cccc88888888
def EL : Nat := 0x8888cccc8888cccc
def EM : Nat := 0x8888ffff00000000
def EN : Nat := 0x8888ffff88888888
def EO : Nat := 0x88aa88aa88aa88aa
def EP : Nat := 0x8a888a888a888a88
def EQ : Nat := 0x8a8a8a8a8a8a8a8a
def ER : Nat := 0x8c8c8c8c8c8c8c8c
def ES : Nat := 0x9898989898989898
def ET : Nat := 0xa000a000a000a000
def EU : Nat := 0xa0a0a0a0a0a0a0a0
def EV : Nat := 0xa0a0e0e0a0a0e0e0
def EW : Nat := 0xa0aaa0aaa0aaa0aa
def EX : Nat := 0xa0f0a0f0a0f0a0f0
def EY : Nat := 0xa2a2a2a2a2a2a2a2
def EZ : Nat := 0xa800a800a800a800
def FA : Nat := 0xa8a8a8a8a8a8a8a8
def FB : Nat := 0xa8fca8fca8fca8fc
def FC : Nat := 0xaa00aa0000000000
def FD : Nat := 0xaa00aa00aa00aa00
def FE : Nat := 0xaa00aa00ff00ff00
def FF : Nat := 0xaa00ffff00000000
def FG : Nat := 0xaa00ffffaa00aa00
def FH : Nat := 0xaa88aa88aa88aa88
def FI : Nat := 0xaaa0aaa0aaa0aaa0
def FJ : Nat := 0xaaaa0000aaaa0000
def FK : Nat := 0xaaaa0000aaaaaaaa
def FL : Nat := 0xaaaa2222aaaa2222
def FM : Nat := 0xaaaa888888888888
def FN : Nat := 0xaaaa8888aaaa8888
def FO : Nat := 0xaaaaaaaa00000000
def FP : Nat := 0xaaaaaaaaaaaaaaaa
def FQ : Nat := 0xaaaaeeeeaaaaeeee
def FR : Nat := 0xaaaafaaaaaaafaaa
def FS : Nat := 0xaaaaffff00000000
def FT : Nat := 0xaaaaffffaaaaaaaa
def FU : Nat := 0xaaffaaff00000000
def FV : Nat := 0xab00ab00ab00ab00
def FW : Nat := 0xaeaeaeaeaeaeaeae
def FX : Nat := 0xaeeeaeeeaeeeaeee
def FY : Nat := 0xaf00af00af00af00
def FZ : Nat := 0xafaaafaaafaaafaa
def GA : Nat := 0xb0b0b0b0b0b0b0b0
def GB : Nat := 0xb300b300b300b300
def GC : Nat := 0xbabababababababa
def GD : Nat := 0xbbaabbaabbaabbaa
def GE : Nat := 0xbbbbaaaabbbbaaaa
def GF : Nat := 0xbbbbbbbb00000000
def GG : Nat := 0xbbbbbbbbaaaaaaaa
def GH : Nat := 0xbcbcbcbcbcbcbcbc
def GI : Nat := 0xc000c000c000c000
def GJ : Nat := 0xc000d000d000d000
def GK : Nat := 0xc0c0c0c0c0c0c0c0
def GM : Nat := 0xc0c0d0d0d0d0d0d0
def GN : Nat := 0xc8c8c8c8c8c8c8c8
def GO : Nat := 0xc8fac8fac8fac8fa
def GP : Nat := 0xcc00cc00cc00cc00
def GQ : Nat := 0xcc00dd00dd00dd00
def GR : Nat := 0xcccc0000cccc0000
def GS : Nat := 0xcccc0000cccccccc
def GT : Nat := 0xcccc4444cccc4444
def GU : Nat := 0xcccc888800000000
def GV : Nat := 0xcccc888888888888
def GW : Nat := 0xcccc8888cccc8888
def GX : Nat := 0xcccc8888cccccccc
def GY : Nat := 0xcccc88cccccc88cc
def GZ : Nat := 0xcccc8c8ccccc8c8c
def HA : Nat := 0xcccccccc00000000
def HB : Nat := 0xcccccccccccccccc
def HC : Nat := 0xccccdcdcccccdcdc
def HD : Nat := 0xccccddddcccccccc
def HE : Nat := 0xcccceeeecccceeee
def HF : Nat := 0xccccffff00000000
def HG : Nat := 0xccccffffcccccccc
def HH : Nat := 0xcd00cd00cd00cd00
def HI : Nat := 0xce00ce00ce00ce00
def HJ : Nat := 0xce0ace0ace0ace0a
def HK : Nat := 0xcececececececece
def HL : Nat := 0xcfcccfcccfcccfcc
def HM : Nat := 0xd0d0d0d0d0d0d0d0
def HN : Nat := 0xdcdcdcdcdcdcdcdc
def HO : Nat := 0xdd00dd00dd00dd00
def HP : Nat := 0xddccddccddccddcc
def HQ : Nat := 0xdddd0000dddd0000
def HR : Nat := 0xdddd888888888888
def HS : Nat := 0xdddd8888dddd8888
def HT : Nat := 0xddddccccddddcccc
def HU : Nat := 0xdddddddd00000000
def HV : Nat := 0xddddddddcccccccc
def HW : Nat := 0xe0e0a0a080808080
def HX : Nat := 0xe0e0e0e0e0e0e0e0
def HY : Nat := 0xe0eee0eee0eee0ee
def HZ : Nat := 0xeaeaeaeaeaeaeaea
def IA : Nat := 0xeca8eca8eca8eca8
def IB : Nat := 0xecececececececec
def IC : Nat := 0xeceeeceeeceeecee
def ID : Nat := 0xee00ee00ee00ee00
def IE : Nat := 0xeecceecceecceecc
def IF : Nat := 0xeeeeaaaa88888888
def IG : Nat := 0xeeeeaaaaaaaaaaaa
def IH : Nat := 0xeeeeaaaaeeeeaaaa
def II : Nat := 0xeeeecccceeeecccc
def IJ : Nat := 0xeeeeeeee00000000
def IK : Nat := 0xeeeeeeeeaaaaaaaa
def IL : Nat := 0xeeeeeeeecccccccc
def IM : Nat := 0xeeeeeeeeeeeeeeee
def IN : Nat := 0xefeeefeeefeeefee
def IO : Nat := 0xf000f000f000f000
def IP : Nat := 0xf030f030f030f030
def IQ : Nat := 0xf0f00000f0f00000
def IR : Nat := 0xf0f03030f0f03030
def IS : Nat := 0xf0f05050f0f05050
def IT : Nat := 0xf0f08080f0f08080
def IU : Nat := 0xf0f0a000f0f0a000
def IV : Nat := 0xf0f0a0a000000000
def IW : Nat := 0xf0f0a0a0a0a0a0a0
def IX : Nat := 0xf0f0a0a0f0f0a0a0
def IY : Nat := 0xf0f0a0f0f0f0a0f0
def IZ : Nat := 0xf0f0b0b0f0f0b0b0
def JA : Nat := 0xf0f0c0c0f0f0c0c0
def JB : Nat := 0xf0f0e0e0c0c0c0c0
def JC : Nat := 0xf0f0e0e0f0f0e0e0
def JD : Nat := 0xf0f0f0f0f0f0f0f0
def JE : Nat := 0xf0faf0faf0faf0fa
def JF : Nat := 0xf222f222f222f222
def JG : Nat := 0xf2f2f2f2f2f2f2f2
def JH : Nat := 0xf333f222f222f222
def JI : Nat := 0xf3f0f3f0f3f0f3f0
def JJ : Nat := 0xf500f500f500f500
def JK : Nat := 0xf5f0f5f0f5f0f5f0
def JL : Nat := 0xf8f88888f8f88888
def JM : Nat := 0xf8f8f8f8f8f8f8f8
def JN : Nat := 0xfa00fa00fa00fa00
def JO : Nat := 0xfaaafaaafaaafaaa
def JP : Nat := 0xfaf0faf0faf0faf0
def JQ : Nat := 0xfafaaaaafafaaaaa
def JR : Nat := 0xfafafafafafafafa
def JS : Nat := 0xfc00fc00fc00fc00
def JT : Nat := 0xfcccfcccfcccfccc
def JU : Nat := 0xfcfcccccfcfccccc
def JV : Nat := 0xfcfcfcfcfcfcfcfc
def JW : Nat := 0xfd00fd00fd00fd00
def JX : Nat := 0xfdccfdccfdccfdcc
def JY : Nat := 0xfdf0fdf0fdf0fdf0
def JZ : Nat := 0xfdfcfdfcfdfcfdfc
def KA : Nat := 0xfe00fe00fe00fe00
def KB : Nat := 0xfeaafeaafeaafeaa
def KC : Nat := 0xfef0fef0fef0fef0
def KD : Nat := 0xfefcfefcfefcfefc
def KE : Nat := 0xfefefefefefefefe
def KF : Nat := 0xff000000ff000000
def KG : Nat := 0xff000000ff00ff00
def KH : Nat := 0xff005500ff005500
def KI : Nat := 0xff00aa0000000000
def KJ : Nat := 0xff00aa00ff00aa00
def KK : Nat := 0xff00ff0000000000
def KL : Nat := 0xff00ff00ff00ff00
def KM : Nat := 0xff0aff0aff0aff0a
def KN : Nat := 0xff22ff22ff22ff22
def KO : Nat := 0xffaaaaaaffaaaaaa
def KP : Nat := 0xffaaffaaffaaffaa
def KQ : Nat := 0xffccffccffccffcc
def KR : Nat := 0xfff0fff0fff0fff0
def KS : Nat := 0xffff000000000000
def KT : Nat := 0xffff0000ffff0000
def KU : Nat := 0xffff0aaaffff0aaa
def KV : Nat := 0xffff2020ffff2020
def KW : Nat := 0xffff222200000000
def KX : Nat := 0xffff222222222222
def KY : Nat := 0xffff2222ffff2222
def KZ : Nat := 0xffff2222ffffaaaa
def LA : Nat := 0xffff2a2a00000000
def LB : Nat := 0xffff2a2affff2a2a
def LC : Nat := 0xffff303000000000
def LD : Nat := 0xffff3030ffff3030
def LE : Nat := 0xffff333300000000
def LF : Nat := 0xffff3333ffff0000
def LG : Nat := 0xffff3f3f00000000
def LH : Nat := 0xffff4444ffff4444
def LI : Nat := 0xffff5050ffff5050
def LJ : Nat := 0xffff5500ffff5500
def LK : Nat := 0xffff555500000000
def LL : Nat := 0xffff5555ffff0000
def LM : Nat := 0xffff777700000000
def LN : Nat := 0xffff8080ffff8080
def LO : Nat := 0xffff888800000000
def LP : Nat := 0xffff888888888888
def LQ : Nat := 0xffff8888ffff0000
def LR : Nat := 0xffff8888ffff8888
def LS : Nat := 0xffff8888ffffaaaa
def LT : Nat := 0xffff8888ffffcccc
def LU : Nat := 0xffff8a8affff8a8a
def LV : Nat := 0xffffa000ffffa000
def LW : Nat := 0xffffa0a000000000
def LX : Nat := 0xffffa0a0ffffa0a0
def LY : Nat := 0xffffaa0000000000
def LZ : Nat := 0xffffaa00aa00aa00
def MA : Nat := 0xffffaa00ffff0000
def MB : Nat := 0xffffaa00ffffaa00
def MC : Nat := 0xffffaa00ffffff00
def MD : Nat := 0xffffaaaa00000000
def ME : Nat := 0xffffaaaaaaaaaaaa
def MF : Nat := 0xffffaaaaffff0000
def MG : Nat := 0xffffaaaaffffaaaa
def MH : Nat := 0xffffaaff00000000
def MI : Nat := 0xffffafaf00000000
def MJ : Nat := 0xffffbbbb00000000
def MK : Nat := 0xffffc0c0ffffc0c0
def ML : Nat := 0xffffcccc00000000
def MM : Nat := 0xffffcccccccccccc
def MN : Nat := 0xffffccccffff0000
def MO : Nat := 0xffffccccffffcccc
def MP : Nat := 0xffffeeee00000000
def MQ : Nat := 0xffffeeeecccccccc
def MR : Nat := 0xffffeeeeffffeeee
def MS : Nat := 0xfffff000fffff000
def MT : Nat := 0xfffffaaaf000f000
def MU : Nat := 0xffffffaaff00ff00
def MV : Nat := 0xffffffff00000000
def MW : Nat := 0xffffffff0000cccc
def MX : Nat := 0xffffffff88888888
def n0_T : Nat := 0x6e6e6e6e6e6e6e6e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,32,64]
def n0_QM : List Nat := [1,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 7 5 3 8 0x1249 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[EY,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[EU,FP,HB],[AW,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x6a6a6a6a6a6a6a6a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,32,64]
def n1_QM : List Nat := [1,4,16,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[FP,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[FP,GK,HB],[FP,GK],[BA,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [0]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 3 = n1_d2.length := by decide +kernel
def n1_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 3) (nx := n1_x2) (hintWords 8 170 [0x5458]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x6aea6aea6aea6aea
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n2_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2,3,4]
def n2_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x6ac86ac86ac86ac8
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s2 : SliceProp true n3_R n3_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s3 : SliceProp true n3_R n3_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n3_s0
  · exact n3_s1
  · exact n3_s2
  · exact n3_s3
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(2,1,2)]),(1,[(0,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000]
def n3_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,5,4,3,6,7,1,9,8,10,11,2,12,13]
def n3_d3 := [[EG,FD,GK,JD],[BV,EG,GK,KL],[EG,FD,GK],[FP,GB,HB,JD],[BU,FD,HB,JD],[BV,FD,HB,JD],[AY,FD,HB,JD],[BV,FD,GK,HB],[BC,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x66618760]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 9 = n3_d3.length := by decide +kernel
def n3_d4 := [[EE,FP,HB,JD,KL],[DV,FP,HB,JD,KL],[EG,FD,HB,JD,KL],[EG,FD,HB,JD],[BU,FP,HB,JD,KL],[ET,FP,HB,JD,KL],[BZ,FP,HB,JD,KL],[EU,FP,GK,HB,KL],[BV,FP,HB,JD,KL],[CN,FP,HB,JD,KL],[FD,FP,GK,HB,JD],[AJ,FP,GK,HB,JD],[FD,FP,HB,IO,JD],[EE,FP,GK,HB,KL],[BV,FP,GK,HB,KL],[ET,FD,FP,HB,JD],[CN,FP,GK,HB,KL],[FD,FP,GK,HB],[AJ,FP,GK,HB],[AJ,BA,FP,HB],[AY,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 9) (nx := n3_x3) (hintWords 32 102 [0xa0141489894d92c124215a1080a046086070d43e3850820d54abc240ed5400126305d300c93083609034439e0e3e0e6300053dca3]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 21 = n3_d4.length := by decide +kernel
def n3_d5 := [[EG,FP,HB,JD,KL],[EU,FP,HB,JD,KL],[FD,FP,HB,JD,KL],[FD,FP,HB,JD],[AJ,FP,HB,JD],[FP,HB,IO,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5 : LevelN true n3_T 5 n3_d5 :=
  levelStep_fast (nl := 21) (nx := n3_x4) (hintWords 64 85 [0x311c7c0014018519a1c51eabad005140000180010000b04113ac30e3005115000004000a451530009c30ce0040c39a50c00114000030009051633c410e000003,0x414410410414d344bc3dc3a0568a2808804cb8492e06400000000000051491491452cb1401401f51877d8006000000000000440cc619d]) n3_cfg n3_l4 n3_len4 rfl (by decide +kernel)
def n3_x5 := toC16 n3_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len5 : 6 = n3_d5.length := by decide +kernel
def n3_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6 : LevelN true n3_T 6 n3_d6 :=
  levelStep_fast (nl := 6) (nx := n3_x5) (hintWords 32 102 [0x21493194751e083bd812282300100f00c0e]) n3_cfg n3_l5 n3_len5 rfl (by decide +kernel)
def n3_x6 := toC16 n3_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len6 : 1 = n3_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 7 :=
  lowSearch n3_B n3_l6 (by decide +kernel)
def n4_T : Nat := 0x6ac06ac06ac06ac0
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xaaaa,4,[3,1,2],false) :=
  mkSlice (w := 1) n4_B n1_B n1_L (by decide +kernel)
def n4_Z : List SliceD := [(0xaaaa,4,[3,1,2],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000]
def n4_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x8000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0,1,2,3]
def n4_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4 : LevelN true n4_T 4 n4_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n4_cfg (LevelN_nil true n4_T 3) rfl rfl (by decide +kernel)
def n4_x4 := toC16 n4_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len4 : 1 = n4_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 5 :=
  lowSearch n4_B n4_l4 (by decide +kernel)
def n5_T : Nat := 0x6aaa6aaa6aaa6aaa
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n5_B n1_B n1_L (by decide +kernel)
def n5_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,3,5,7,9,11,13,14],[0,2,4,6,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x4000]
def n5_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3]
def n5_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x39500000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,32,0x80]
def n6_QM : List Nat := [1,2,16,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d2 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 1 = n6_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 :=
  lowSearch n6_B n6_l2 (by decide +kernel)
def n7_T : Nat := 0x1a1a1a1a1a1a1a1a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16]
def n7_QM : List Nat := [1,4,32,64,0x80]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 31 3 5 32 0x421 0x7fff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d1 := [[FP,GA],[HZ,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1 : LevelN true n7_T 1 n7_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 2 = n7_d1.length := by decide +kernel
def n7_d2 := [[FP,IM,JD],[CQ,FP,JD],[FP,GK,JD],[BX,FP,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 2) (nx := n7_x1) (hintWords 2 512 [2]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 4 = n7_d2.length := by decide +kernel
def n7_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 4) (nx := n7_x2) (hintWords 4 256 [0xe4]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x1aba1aba1aba1aba
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n8_s0
  · exact n8_s1
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n8_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [3,0,1,2]
def n8_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x2c2c2c2c2c2c2c2c
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32]
def n9_QM : List Nat := [1,2,16,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 31 3 5 32 0x421 0x7fff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d1 := [[HB,HX],[HN,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 2 = n9_d1.length := by decide +kernel
def n9_d2 := [[HB,IM,JD],[BO,HB,JD],[EU,HB,JD],[CX,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 2) (nx := n9_x1) (hintWords 2 512 [2]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 4 = n9_d2.length := by decide +kernel
def n9_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 4) (nx := n9_x2) (hintWords 4 256 [0xe4]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x2e2e2e2e2e2e2e2e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32]
def n10_QM : List Nat := [1,16,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d2 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)
def n11_T : Nat := 0x3e3e3e3e3e3e3e3e
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16,32]
def n11_QM : List Nat := [1,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 7 5 3 8 0x1249 0x7fff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[HB,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2 := [[HB,IM,JD],[AW,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 512 [1]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 2) (nx := n11_x2) (hintWords 4 256 [0x6c]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0xefa0efa0efa0efa
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n12_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n12_B n11_B n11_L (by decide +kernel)
def n12_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n12_s0
  · exact n12_s1
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n12_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2,3]
def n12_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
def n13_T : Nat := 0x2828282828282828
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,32]
def n13_QM : List Nat := [1,2,4,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 63 2 6 64 65 0xfff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[EG,EU],[AW,BO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2 := [[EG,FP,JD],[AW,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 512 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 256 [0x6c]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x8a008a008a008a0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n9_B n9_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [32,0x80,0x800]
def n14_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [0,1,2,3,4]
def n14_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)
def n15_T : Nat := 0x8a808a808a808a8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,32,0x80,0x800]
def n15_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d3 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0xaa80aa80aa80aa8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n11_B n11_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,32,0x80,0x200,0x800]
def n16_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3,4]
def n16_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x1e1e1e1e1e1e1e1e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16]
def n17_QM : List Nat := [1,32,64,0x80]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d1 := [[IM,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1 : LevelN true n17_T 1 n17_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2 := [[FP,IM,JD],[IM,JD],[BO,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 512 [0]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 3 = n17_d2.length := by decide +kernel
def n17_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 3) (nx := n17_x2) (hintWords 8 170 [0x5458]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x1eee1eee1eee1eee
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n18_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [1,0,2,3]
def n18_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x7f807f807f807f8
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n19_B n17_B n17_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n19_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2]
def n19_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x7f8f8f807f8f8f8
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n20_B n18_B n18_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,8,9,10,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n20_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 6 6 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,3,4,5]
def n20_d5 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c24b400000]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)
def n21_T : Nat := 0x1bf01bf01bf01bf0
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n21_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n21_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n21_B n6_B n6_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n21_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n21_d3 := [[FP,HB,JK,KL],[EX,FP,HB,KL],[DC,HB,JK,KL],[DC,EX,HB,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 4 = n21_d3.length := by decide +kernel
def n21_d4 := [[FP,HB,JD,JR,KL],[CX,FP,HB,JD,KL],[FD,HB,JD,KL],[DC,FP,HB,JD,KL],[DC,HB,JD,KL],[FP,HB,IO,JD,KL],[BJ,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 4) (nx := n21_x3) (hintWords 16 128 [0x1100dc89098ba3211100054]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 7 = n21_d4.length := by decide +kernel
def n21_d5 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5 : LevelN true n21_T 5 n21_d5 :=
  levelStep_fast (nl := 7) (nx := n21_x4) (hintWords 32 102 [0x2010bc62084421084273401601605004200c40]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)
def n22_T : Nat := 0xbcbcbcbcbcbcbcbc
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,16,32,0x80]
def n22_QM : List Nat := [1,2,64]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 7 5 3 8 0x1249 0x7fff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := []
def n22_d1 := [[CV,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1 : LevelN true n22_T 1 n22_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 1 = n22_d1.length := by decide +kernel
def n22_d2 := [[EG,HB,JD],[CQ,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2 : LevelN true n22_T 2 n22_d2 :=
  levelStep_fast (nl := 1) (nx := n22_x1) (hintWords 2 512 [1]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 2 = n22_d2.length := by decide +kernel
def n22_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 2) (nx := n22_x2) (hintWords 4 256 [0xe4]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)
def n23_T : Nat := 0xe8e8e8e8e8e8e8e8
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,32,64,0x80]
def n23_QM : List Nat := [1,2,4,16]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 15 4 4 16 0x1111 0xffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)
def n24_T : Nat := 0x7ac07ac07ac07ac
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n24_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n24_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n24_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s4 : SliceProp true n24_R n24_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n24_B n6_B n6_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
  · exact n24_s4
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n24_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,3,2,4,7,5,8,11,6,9,10,12]
def n24_d3 := [[FP,JP,JV,KL],[FP,JE,JV,KL],[FA,JM,JV,KL],[AN,FA,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 4 = n24_d3.length := by decide +kernel
def n24_d4 := [[FP,HB,JD,JG,KL],[FP,HB,JD,KL,KN],[FP,HB,JD,KL,KM],[AI,FP,HB,JD,KL],[AJ,AW,HB,JD,KL],[FP,HB,JD,JP,KL],[FD,FP,JD,JV,KL],[BA,FD,FP,JD,KL],[FD,FP,HB,JD,KQ],[FD,FP,HB,JD,KR],[FP,HB,JD,JE,KL],[AJ,FP,JD,JV,KL],[AJ,BA,FP,JD,KL],[AJ,FP,HB,JD,KQ],[AJ,CB,FP,HB,JD],[AJ,FP,HB,JD,KR],[AJ,BJ,FP,HB,JD],[FA,FP,HB,JD,KL],[FA,HB,JD,KL],[AN,FP,HB,JD,KL],[FA,FP,JD,JV,KL],[FA,JD,JV,KL],[DA,JD,JV,KL],[FP,JD,JS,JV,KL],[AN,FP,JD,JV,KL],[FH,FP,HB,JD,KL],[BK,FP,HB,JD,KL],[EO,FP,HB,JD,KL],[EO,HB,JD,KL],[FP,HB,JD,JI,KL],[FI,FP,HB,JD,KL],[FI,HB,JD,KL,KR],[FI,HB,JD,KL],[DE,HB,JD,KL,KR],[EW,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 32 102 [0xa52b020180c000600028e701cea8000801d0f3a0e138120401093810738022308e1738450b5a519420]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 35 = n24_d4.length := by decide +kernel
def n24_d5 := [[BO,FP,HB,JD,KL],[AW,FP,HB,JD,KL],[FD,FP,HB,JD,KL],[AJ,FP,HB,JD,KL],[FP,HB,JD,JV,KL],[FP,JD,JV,KL],[BA,FP,JD,KL],[FP,HB,JD,KL,KQ],[CB,FP,HB,JD,KL],[FP,HB,JD,KL,KR],[BJ,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 35) (nx := n24_x4) (hintZip n24_h 262 (hintWords 16 128 [0x1115110d020104040004101030300d0d155004dddddd2332d339331dd14004222d2ddd2223662212d240023211d311312dd2134004114040030020d010d00030,0xd222124002d232112221210404113d3d3ddddd200040d22010d000dd00330004d00100002040300ddd0411118d8d1111444414148840d0d11114115d5dd500dd,0x212211]) (hintWords 64 85 [0x76fb90b6cadc59baa9a2799a5595259184e38a181f79d71b69961141759551349140f38d])) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 11 = n24_d5.length := by decide +kernel
def n24_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6 : LevelN true n24_T 6 n24_d6 :=
  levelStep_fast (nl := 11) (nx := n24_x5) (hintWords 32 102 [0x2e1b06a4a103324a211404f0b84113444]) n24_cfg n24_l5 n24_len5 rfl (by decide +kernel)
def n24_x6 := toC16 n24_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len6 : 1 = n24_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 :=
  lowSearch n24_B n24_l6 (by decide +kernel)
def n25_T : Nat := 0xacf0acf0acf0acf0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n25_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n25_B n6_B n6_L (by decide +kernel)
def n25_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [2,3,0,1]
def n25_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0xe8a8e8a8e8a8e8a8
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n26_B n23_B n23_L (by decide +kernel)
def n26_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0]
def n26_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)
def n27_T : Nat := 0xaee0aee0aee0aee0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n22_B n22_L (by decide +kernel)
def n27_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0xaac8aac8aac8aac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := []
def n28_d3 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)
def n29_T : Nat := 0x1af01af01af01af0
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n29_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n29_B n7_B n7_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n29_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,4,3,5]
def n29_d3 := [[FP,HB,JD,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
def n29_d4 := [[EU,FP,HB,JD,KL],[FP,HB,JD,JR,KL],[AW,FP,HB,JD,KL],[CX,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 1) (nx := n29_x3) (hintWords 8 170 [0x2aa2314d1]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 4 = n29_d4.length := by decide +kernel
def n29_d5 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 4) (nx := n29_x4) (hintWords 16 128 [0x1111210000009876211111]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0x17a817a817a817a8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n30_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n30_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n30_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s5 : SliceProp true n30_R n30_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n30_B n23_B n23_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
  · exact n30_s5
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(5,[]),(1,[]),(0,[]),(3,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[3,5,7,8,9,10,12],[0,1,2,4,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,32,0x80,0x100,0x200,0x400,0x1000]
def n30_QM : List Nat := [1,2,4,16,64,0x800,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [2,0,1,3,4,5]
def n30_d5 := [[FD,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8925293580d2]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
def n30_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6 : LevelN true n30_T 6 n30_d6 :=
  levelStep_fast (nl := 1) (nx := n30_x5) (hintWords 8 170 [0x29509304389684d803]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)
def n31_T : Nat := 0x7a807a807a807a8
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n31_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n31_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n31_B n1_B n1_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n31_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,3,2]
def n31_d5 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)
def n32_T : Nat := 0x37fcc80037fcc80
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x55555555,6,[1,2,4,3],false) :=
  mkSlice (w := 0) n32_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n32_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n32_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n32_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s5 : SliceProp true n32_R n32_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n32_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s6 : SliceProp true n32_R n32_T (0xffff0000,5,[3,1,2,0],true) :=
  mkSlice (w := 16) n32_B n26_B n26_L (by decide +kernel)
def n32_Z : List SliceD := [(0x55555555,6,[1,2,4,3],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xff00ff,5,[4,0,1,2],false),(0x55005500,4,[1,2,4],false),(0xffff0000,5,[3,1,2,0],true)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
  · exact n32_s5
  · exact n32_s6
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(6,[]),(5,[]),(0,[]),(1,[]),(4,[]),(1,[(0,0,3)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[7,10,11,14,15,16,17,18,19,20,21,22,24,25],[0,1,2,3,4,5,6,8,9,12,13,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000]
def n32_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x1000,0x2000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [1,3,2,0,4,5,6,7]
def n32_d7 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7 : LevelN true n32_T 7 n32_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1a58a4492425c31810624dc75b24926c023]) n32_cfg (LevelN_nil true n32_T 6) rfl rfl (by decide +kernel)
def n32_x7 := toC16 n32_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len7 : 1 = n32_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 :=
  lowSearch n32_B n32_l7 (by decide +kernel)
def n33_T : Nat := 0x2ac02ac02ac02ac0
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n9_B n9_L (by decide +kernel)
def n33_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n33_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2]
def n33_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x3cec3cec3cec3cec
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n34_B n11_B n11_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n34_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,2,1,4,3,5]
def n34_d3 := [[FP,HB,IP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4 := [[FP,GP,HB,JD,KL],[FP,HB,JD,KL,KQ],[AL,FP,HB,JD,KL],[CB,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 1) (nx := n34_x3) (hintWords 8 170 [0x22e4410c8]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 4 = n34_d4.length := by decide +kernel
def n34_d5 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5 : LevelN true n34_T 5 n34_d5 :=
  levelStep_fast (nl := 4) (nx := n34_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)
def n35_T : Nat := 0x288028802880288
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n7_B n7_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,0x80,0x200]
def n35_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,1,2,3,4]
def n35_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)
def n36_T : Nat := 0x1ac81ac81ac81ac8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n36_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n36_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n36_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n36_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s5 : SliceProp true n36_R n36_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n36_B n7_B n7_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,3,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
  · exact n36_s5
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(5,[]),(4,[(1,0,1)]),(5,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(5,[(3,1,2)]),(0,[(0,0,2)]),(2,[(0,0,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0,2]],[3,6,7,9,11,12],[0,1,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000]
def n36_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 12 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [2,1,3,4,0,7,5,6,8,9,10,11]
def n36_d4 := [[FP,HB,HX,JD,KL],[FP,FY,HB,JD,KL],[CB,FP,HB,IO,JD],[EX,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x7be89]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 4 = n36_d4.length := by decide +kernel
def n36_d5 := [[FP,HB,IM,JD,KL],[CB,FP,HB,JD,KL],[BX,FP,HB,JD,KL],[FP,HB,IO,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 4) (nx := n36_x4) (hintWords 32 102 [0x6418c63191c41ac4711c8a90c2008122188421226220862108010888e2084220a2218842004220903008c2c308222842108441]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 4 = n36_d5.length := by decide +kernel
def n36_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 4) (nx := n36_x5) (hintWords 32 102 [0x1906f6908770c679108088c6038180]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0xac80ac80ac80ac8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n37_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n10_B n10_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n37_s0
  · exact n37_s1
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,64,0x80,0x200,0x800]
def n37_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1]
def n37_d3 := [[AL,FP,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
def n37_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 1) (nx := n37_x3) (hintWords 4 256 [0x9c]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)
def n38_T : Nat := 0x388038803880388
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n7_B n7_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,0x80,0x100,0x200]
def n38_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,1,2,3,4]
def n38_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0x388f0800388f080
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[3,2,1,4],false) :=
  mkSlice (w := 0) n39_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n39_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n39_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n39_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xf0f0f0f,5,[4,0,3,1],false) :=
  mkSlice (w := 0) n39_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s5 : SliceProp true n39_R n39_T (0x55005500,4,[2,1,4],false) :=
  mkSlice (w := 8) n39_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s6 : SliceProp true n39_R n39_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[3,2,1,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[4,0,3,1],false),(0x55005500,4,[2,1,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
  · exact n39_s5
  · exact n39_s6
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(4,[]),(6,[]),(1,[]),(2,[]),(1,[(3,1,2)]),(1,[(3,1,3)]),(1,[(0,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[7,12,13,14,15,19,23,24,25],[0,1,2,3,4,5,6,8,9,10,11,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x80,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x2000000]
def n39_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 10 10 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,3,5,4,1,2,6,7,8,9]
def n39_d7 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7 : LevelN true n39_T 7 n39_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x24498343732314461216361350402505203050560150]) n39_cfg (LevelN_nil true n39_T 6) rfl rfl (by decide +kernel)
def n39_x7 := toC16 n39_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len7 : 1 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 :=
  lowSearch n39_B n39_l7 (by decide +kernel)
def n40_T : Nat := 0x2a802a802a802a8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n17_B n17_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,32,0x80,0x200]
def n40_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [1,0,2,3]
def n40_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0x2aaa80002aaa80
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[7,9,11,13,15,17,19,21],[0,1,2,3,4,5,6,8,10,12,14,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x80,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x200000]
def n41_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 9 9 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,1,2,3,4,5,6,7,8]
def n41_d5 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x87000000065432100]) n41_cfg (LevelN_nil true n41_T 4) rfl rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)
def n42_T : Nat := 0x6868686868686868
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,32,64]
def n42_QM : List Nat := [1,2,4,16,0x80]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 31 3 5 32 0x421 0x7fff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := []
def n42_d1 := [[EG,HX],[BI,DU],[ES,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l1 : LevelN true n42_T 1 n42_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 0) rfl rfl (by decide +kernel)
def n42_x1 := toC16 n42_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len1 : 3 = n42_d1.length := by decide +kernel
def n42_d2 := [[FP,HB,JD],[EG,IM,JD],[FA,HB,JD],[BI,FP,HB],[EG,HZ,JD],[CL,FP,HB],[EG,FP,HX],[CL,FP,GK],[CL,FP,JV],[EG,HX,IM],[EG,HX,JD],[EG,HX],[BI,EG,IM],[AP,FP,GK],[EG,EU,GK],[AW,FP,GN],[AW,FW,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2 : LevelN true n42_T 2 n42_d2 :=
  levelStep_fast (nl := 3) (nx := n42_x1) (hintWords 16 128 [0x53039b910a090]) n42_cfg n42_l1 n42_len1 rfl (by decide +kernel)
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 17 = n42_d2.length := by decide +kernel
def n42_d3 := [[EG,FP,HB,JD],[FP,HB,IM,JD],[AW,FP,HB,JD],[AW,EU,HB,JD],[EE,FP,HB,JD],[FP,HB,HZ,JD],[AT,FP,HB,JD],[BV,FP,HB,JD],[EG,FP,IM,JD],[EG,IM,JD],[EG,EU,HB,JD],[AW,FP,GK,HB],[AW,FP,HB,JR],[FA,HB,JD,JV],[FA,FP,HB,JD],[FA,HB,JD],[FP,HB,JD,KE],[BI,FP,HB,IM],[BI,FP,HB,JD],[BI,FP,HB],[AP,FP,HB,JD],[FP,FW,HB,JD],[EQ,FP,HB,JD],[AW,CX,FP,HB],[AW,BA,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 17) (nx := n42_x2) (hintWords 128 73 [0x832069c1901a086460651b6462fa5397ac723c6c3c0121a39359054460b142664b0d6a3242a109000718081]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 25 = n42_d3.length := by decide +kernel
def n42_d4 := [[EG,FP,HB,JD],[FP,HB,IM,JD],[AW,FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 25) (nx := n42_x3) (hintWords 256 64 [0x180b7b170c031a0c6114470619037813121110737271251b574d5725093a08883c6f0a4e1c093a086b0669044d4e1b1c]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 3 = n42_d4.length := by decide +kernel
def n42_d5 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 3) (nx := n42_x4) (hintWords 32 102 [0x8a1497088359420]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)
def n43_T : Nat := 0x1616161616161616
def n43_R : List Nat := [0,1,2]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,16]
def n43_QM : List Nat := [1,8,32,64,0x80]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 31 3 5 32 0x421 0x7fff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := []
def n43_d1 := [[HZ,JV],[FP,GH],[BV,CL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l1 : LevelN true n43_T 1 n43_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 0) rfl rfl (by decide +kernel)
def n43_x1 := toC16 n43_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len1 : 3 = n43_d1.length := by decide +kernel
def n43_d2 := [[FP,HB,JD],[FP,HB,JM],[BV,HB,JD],[EG,IM,JD],[AW,IB,JD],[EG,IM,JM],[FP,HZ,JV],[FP,IB,JR],[HZ,JV],[AT,IM,JD],[BV,GK,JV],[CL,FP,HB],[CL,FP,GK],[CL,FP,JV],[IM,JR,JV],[FA,HB,JR],[AW,HB,HM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2 : LevelN true n43_T 2 n43_d2 :=
  levelStep_fast (nl := 3) (nx := n43_x1) (hintWords 16 128 [0x76c60220cd6cc]) n43_cfg n43_l1 n43_len1 rfl (by decide +kernel)
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 17 = n43_d2.length := by decide +kernel
def n43_d3 := [[EG,FP,HB,JD],[FP,HB,IM,JD],[AW,FP,HB,JD],[AW,EU,HB,JD],[EE,FP,HB,JD],[EG,FP,HB,JM],[FP,HB,HZ,JD],[FP,HB,JM],[AT,FP,HB,JD],[BV,GK,HB,JD],[BV,FP,HB,JD],[BV,HB,JD],[EG,FP,IM,JD],[EG,IM,JD],[AW,FP,HB,JR],[FP,HB,JR,JV],[AW,HB,IM,JD],[FA,FP,HB,JD],[FP,HB,JD,KE],[BI,FP,HB,JD],[AP,FP,HB,JD],[FP,FW,HB,JD],[EQ,FP,HB,JD],[AW,BO,HB,JD],[AW,CX,FP,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 17) (nx := n43_x2) (hintWords 128 73 [0x1690420aa461e80092120588f1c00a4e1332505a340c6014d04816e5663a30182c66e563240410a00060e301]) n43_cfg n43_l2 n43_len2 rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 25 = n43_d3.length := by decide +kernel
def n43_d4 := [[EG,FP,HB,JD],[FP,HB,IM,JD],[AW,FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 25) (nx := n43_x3) (hintWords 128 73 [0xf8607032e40d0ec252388320fc1325d61284e6c85ab336ca71af864e3835f0cdfbb6880fa82849b38d9c]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 3 = n43_d4.length := by decide +kernel
def n43_d5 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 3) (nx := n43_x4) (hintWords 32 102 [0x8a1497088359420]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0x16a816a816a816a8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[3,1,2],false) :=
  mkSlice (w := 0) n44_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0x3333,6,[0,2,3],false) :=
  mkSlice (w := 0) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xf0f,6,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s5 : SliceProp true n44_R n44_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s6 : SliceProp true n44_R n44_T (0xff00,6,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n43_B n43_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[3,1,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,6,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,6,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,6,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
  · exact n44_s5
  · exact n44_s6
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(1,[]),(0,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(4,[]),(6,[]),(1,[(3,0,1)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(2,[(2,0,1),(1,0,1)]),(6,[(2,0,2),(1,0,2)]),(5,[(0,1,2)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(2,[(0,0,1)]),(6,[(1,0,1)]),(2,[(3,0,1),(0,2,3)]),(2,[(2,1,2),(1,0,3)]),(6,[(2,0,1)]),(0,[(0,0,1)]),(2,[(2,1,2),(2,0,3)]),(2,[(0,0,1),(0,2,3)]),(4,[(1,0,1),(0,2,3)]),(6,[(2,0,2)]),(3,[(3,1,2)]),(2,[(3,1,2),(0,0,1)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(2,[(1,0,1)]),(4,[(2,0,2)]),(4,[(0,0,2)]),(1,[(1,0,1)]),(2,[(3,0,1)]),(2,[(0,0,1),(1,0,1)]),(0,[(2,0,2)]),(3,[(0,1,2)]),(5,[(3,0,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,0,1)]),(6,[(1,0,2),(1,1,2)]),(5,[(3,1,2)]),(6,[(1,1,2),(1,0,1)]),(2,[(1,0,1),(0,2,3)]),(2,[(3,1,2),(2,0,3)]),(6,[(1,0,2),(3,1,3)]),(6,[(1,0,1),(3,2,3)]),(2,[(2,0,1)]),(2,[(1,1,2),(0,0,3)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,2),(2,1,2)]),(4,[(3,0,2)]),(2,[(3,0,2),(3,1,3)]),(6,[(1,0,2)]),(4,[(1,0,1),(3,2,3)]),(2,[(1,0,1),(3,2,3)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(6,[(2,0,2),(1,1,3)]),(2,[(2,0,1),(1,2,3)]),(4,[(2,0,1)]),(2,[(0,0,2),(3,1,3)]),(2,[(2,0,1),(2,2,3)]),(4,[(1,0,2)]),(2,[(2,0,1),(0,1,2)]),(2,[(3,0,2)]),(4,[(2,0,1),(2,2,3)]),(2,[(3,0,2),(2,1,3)]),(6,[(2,0,1),(2,2,3)]),(2,[(3,0,1),(2,2,3)]),(2,[(3,1,2),(1,0,3)]),(4,[(3,1,2)]),(0,[(2,0,1)]),(2,[(2,0,1),(3,1,2)]),(4,[(0,0,2),(1,1,3)]),(2,[(0,0,2),(1,1,3)]),(2,[(3,0,2),(0,0,2)]),(4,[(3,0,2),(0,0,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(3,0,3)]),(4,[(0,0,2),(2,1,3)]),(2,[(0,0,1),(0,0,2)]),(3,[(3,0,1),(2,2,3)]),(6,[(1,1,2),(0,0,3)]),(2,[(3,0,1),(0,0,2)]),(6,[(1,0,1),(1,2,3)]),(2,[(0,0,2),(0,1,2)]),(2,[(0,1,2),(2,0,2)]),(2,[(0,1,2),(0,0,2)]),(4,[(0,1,2),(0,0,2)]),(4,[(3,0,2),(1,1,3)]),(1,[(2,0,1)]),(2,[(1,0,2)]),(4,[(3,0,2),(2,1,3)]),(2,[(3,0,2),(0,0,1)]),(6,[(2,0,1),(3,2,3)]),(4,[(3,0,2),(0,0,1)]),(2,[(3,0,1),(3,0,2)]),(4,[(0,0,1)]),(2,[(3,0,1),(0,0,1)]),(2,[(0,0,1),(2,2,3)]),(2,[(1,0,2),(0,1,3)]),(2,[(0,0,1),(0,1,2)]),(4,[(3,0,1)]),(2,[(2,0,2),(2,1,3)]),(6,[(3,0,2),(1,1,2)]),(4,[(0,1,2)]),(2,[(0,1,2),(1,0,3)]),(2,[(0,1,2),(2,0,3)]),(6,[(3,0,2)]),(4,[(3,1,2),(1,0,3)]),(2,[(3,0,1),(1,2,3)]),(6,[(0,0,2)]),(6,[(0,0,1)]),(4,[(3,1,2),(2,0,3)]),(4,[(1,1,2)]),(4,[(1,1,2),(3,0,3)]),(6,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1]],[3,5,7,9,10,12],[0,1,2,4,6,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,32,0x80,0x200,0x400,0x1000]
def n44_QM : List Nat := [1,2,4,16,64,0x100,0x800,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 120 120 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2,3,4,7,34,8,27,30,80,59,67,10,15,18,49,5,26,37,25,53,33,43,16,65,21,17,51,85,31]
def n44_d2 := [[GP,IA,JN],[CK,FA,FD],[CM,FA,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2 : LevelN true n44_T 2 n44_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 73 [0x2a22]) n44_cfg (LevelN_nil true n44_T 1) rfl rfl (by decide +kernel)
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 3 = n44_d2.length := by decide +kernel
def n44_d3 := [[FP,HB,HJ,JN],[BJ,FA,ID,KL],[FA,GP,HB,JN],[FA,GP,JN,KL],[FA,GP,JN],[AL,FA,HB,JN],[FP,IE,JP,JS],[CT,FP,JP,JS],[FA,FD,GK,JS],[FA,GK,KB,KL],[DQ,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 3) (nx := n44_x2) (hintWords 128 73 [0x3d22f20000e44a51784489126]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 11 = n44_d3.length := by decide +kernel
def n44_d4 := [[FP,HB,HK,JN,KL],[AW,FP,GP,HB,JN],[FP,HB,HO,JD,JN],[BJ,FA,IM,KL],[FA,HB,JN,KL],[FP,GO,JV,KL],[BG,FP,ID,JV,KL],[FP,HB,HH,JD,JN],[FP,HB,HI,JD,JJ],[FP,IE,JP,JV,KL],[FD,FP,HB,JP,JS],[FB,FD,FP,HB,JD],[FA,FD,HB,JD,JS],[DA,FD,HB,JD,JS],[FD,HB,JD,JS,KB],[AQ,FD,HB,JD,JS],[DR,FP,HB,JD,JS],[FA,HB,JD,KB,KL],[FP,FV,HB,JD,JS],[AQ,DA,HB,JD,KL],[EZ,HB,JD,KB,KL],[AQ,CZ,HB,JD,KL],[EP,FZ,HB,JD,KL],[CU,EW,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 11) (nx := n44_x3) (hintWords 256 64 [0x8282000100008103000001008000007f7e7e03031e00000e0226260a0a2b0e0a0a0b0a0101847d7c7b7a2828282822281b791b272610102500020e78]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 24 = n44_d4.length := by decide +kernel
def n44_d5_0 := [[FP,HB,HK,JR,KL],[AW,CB,FP,HB,JR,KL],[AW,FP,HB,JN,KL],[FP,HB,HO,JD,JR,KL],[AW,FP,HB,ID,JD,KL],[AW,BJ,FP,HB,IM,KL],[FP,HB,IE,JD,JR,KL],[FD,FP,HB,JR,JV,KL],[BI,FD,FP,HB,JD,KL],[FA,HB,JR,KL],[BJ,FP,IM,JV,KL],[FP,HB,JN,JV,KL],[FP,HB,JD,KA,KL],[FP,HB,JD,KA],[BG,FP,HB,IM,JD,KL],[FP,HB,HH,JD,JR,KL],[BI,FP,HB,ID,JD,KL],[BI,BJ,FP,HB,IM,KL],[FP,HB,HH,JD,KL],[FP,HB,IM,JD,KC,KL],[FP,HB,ID,JD,KC,KL],[BG,FP,HB,ID,JD,KL],[BJ,FP,HB,IN,JD,KL],[BJ,FP,HB,HY,JD,KL],[FP,GO,HB,JD,JR,KL],[FP,GO,HB,JD,KL],[FP,HB,HK,JD,JJ,KL],[AW,FP,HB,HI,JD,KL],[AW,CA,FP,HB,JD,KL],[DC,FP,HB,HK,JD,KL],[FP,HB,HI,JD,KL],[BJ,FP,HB,HK,KL],[FP,HB,JD,JW,KL],[AW,FP,HB,JD,JX,KL],[FP,HB,HO,JD,JY,KL],[BE,FP,HB,HO,JD,KL],[AW,FP,HB,HP,JD,KL],[AW,CJ,FP,HB,JD,KL],[BJ,BW,FP,HB,JD,KL],[BW,FP,HB,JD,KL],[AU,CB,FP,HB,JD,KL],[FP,HB,IE,JD,JP,KL],[FD,FP,HB,JP,JV,KL],[FD,FP,HB,JD,KD,KL],[BH,FD,FP,HB,JD,KL],[DC,FD,FP,HB,JD,JV],[EZ,FP,HB,JD,JV,KL],[DB,FD,FP,HB,JD,KL],[DB,FP,HB,JD,JV,KL],[DB,FP,HB,JD,KL],[FA,FD,HB,JD,JV,KL],[DA,FD,HB,JD,JV,KL],[DA,FD,HB,JD,KL],[FD,FP,HB,JD,JS,JV],[FD,FP,HB,JD,JS],[FP,HB,HP,JD,JK,KL],[DC,FP,HB,JD,JZ,KL],[BF,DC,FP,HB,JD,KL],[CZ,FP,HB,JD,JV,KL],[DC,FB,FP,HB,JD,KL],[FB,FP,HB,JD,JV,KL],[FB,FP,HB,JD,KL],[DC,FA,HB,JD,JV,KL],[DC,FA,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 24) (nx := n44_x4) (hintZip n44_h 696 (hintWords 32 102 [0x21f87edfb7ff685a118c6308c263346d1b8230fc2348ffe680204812dfa05410beff87e107f5ff843f28463087ff10842084210fc410343f685a16b43f6fdbf,0x1084208421000000002108421084000000000042108421082108421ffffff87ff213e431821f87e6318c8423e841508423e89a3ffc211f46108c1821,0x3f76902120021004000880205c01fe3e00fd1fa07ffffc14e06800041f0d00020424003e00000010c43003e8051c107dff0fc204fffe0849e0fc6247c2108400,0x3ff8001f800008421084000000018c4310ce84211344fe10a03fa500020424003e00000010c4307c61fc00014000bfe8317fe40c020f843f97c1001200ffdb7,0x3830f004f884307f9c0901f10fe207c230a43f1087cf8d2308f9ff8020486c04fc17fffe844e7f003e0087e1020200046108c2805ef7004ac0002c07c3fffc3f,0x3e107c4160443f84c030020606a060bff1080000be1087ff0001ffabffffc0000402104200084717c5fffc000807dffc0008040ffffc10002184231800318003,0xeffbf19cc330c63084c1300060187ff8800083bfeffbf318c618003118210fc4230000f8802103e2304c031843f98c6303ff09806]) (hintWords 256 64 [0x3d803c0e268039397d1c381c2e7e971834320e1c9718172f7f0e2e2a2d2d2d2d2d962d7c282c7b2726957c9324242417201c921817167a14130d7978780b0909,0x6061605f4583455f458313455c5d4587865b825a9a593458858457518556845351525134184e834c34824d81813d4648134746449813454442404026090e1609,98])) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5_1 := [[DA,DC,HB,JD,JV,KL],[DA,FA,FP,HB,JD,KL],[DR,FP,HB,JD,JV,KL],[FA,FP,HB,JD,JS,KL],[DR,FP,HB,JD,KL],[BJ,FA,FP,HB,KL],[FP,FV,HB,JD,JV,KL],[DA,FP,HB,JD,JS,KL],[FP,FV,HB,JD,KL],[FP,FZ,HB,JV,KL],[FP,HB,JD,JV,KB,KL],[AQ,FP,HB,JD,JV,KL],[EZ,FP,HB,JD,JS,KL],[FP,HB,JD,JS,KB,KL],[AQ,FP,HB,JD,JS,KL],[CZ,FP,HB,JD,JS,KL],[EO,FP,GD,HB,JD,KL],[FP,FZ,HB,HL,JD,KL],[AZ,CB,FP,HB,JD,KL],[EO,FP,HB,JD,JI,KL],[BJ,FP,HB,IC,JD,KL],[BJ,EP,FP,HB,JD,KL],[BJ,CU,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_1 : LevelN true n44_T 5 n44_d5_1 :=
  levelStep_fast (nl := 24) (nx := n44_x4) (hintZip n44_h 266 (hintWords 32 102 [0x3ffe0003e0480effb39a3e89ccf341513423e1084260843308c63188211080010042007e0fffe3f841f5087f1841dfffe00082601be10040031800f800102860,0xf8be3ffc7f00be0187e08fc5f1ffe2f8620ffc7f0007f090000081f0fc04f8bfff87e6f8421318c6310df098c60844218423180031080200bff17d4317c5f,0x3ffb2d61f88415866b08fe30ac21fa3e0007e0f8fe108fe1bfc20b803f07c211000b02c5f00002]) (hintWords 256 64 [0x27768f8e1c2e2ea77149703d098e8d8a878d59596c868c8c886c6e8b6a6a67676d896b4809476b858b8a6a518a471c7b28281668848988678866456563])) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := (n44_d5_0 ++ n44_d5_1)
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := (LevelN_append n44_l5_0 n44_l5_1)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 87 = n44_d5.length := by decide +kernel
def n44_d6 := [[AW,FP,HB,JR,KL],[AW,FP,HB,IM,JD,KL],[FD,FP,HB,IM,JD,KL],[FP,HB,JR,JV,KL],[FP,HB,JD,KE,KL],[BI,FP,HB,IM,JD,KL],[BI,FP,HB,JD,KL],[FP,HB,ID,IM,JD,KL],[FP,HB,ID,JD,KL],[AS,FP,HB,JD,KL],[BJ,FP,HB,IM,JD,KL],[AW,FP,HB,HK,JD,KL],[FP,HB,HK,JD,KL],[AP,FP,HB,JD,KL],[AV,FP,HB,JD,KL],[AW,FP,HB,JD,JJ,KL],[FP,HB,HO,JD,KL],[AW,DC,FP,HB,JD,KL],[AW,CB,FP,HB,JD,KL],[AW,BJ,FP,HB,KL],[FD,FP,HB,IE,JD,KL],[FP,HB,IE,JD,KL],[DC,FD,FP,HB,JD],[FD,FP,HB,JD,JV,KL],[DC,FP,HB,HP,JD,KL],[FP,HB,HP,JD,KL],[DC,FP,HB,JD,JV,KL],[FA,FP,HB,JD,JV,KL],[FA,FP,HB,JD,KL],[DA,FP,HB,JD,JV,KL],[DA,FP,HB,JD,KL],[BJ,FP,HB,JV,KL],[FP,HB,JD,JS,JV,KL],[FP,HB,JD,JS,KL],[AR,FP,HB,JD,KL],[BJ,FP,FZ,HB,JD,KL],[FP,FZ,HB,JD,KL],[BJ,EW,FP,HB,JD,KL],[EO,FP,HB,JD,KL],[BJ,FP,HB,HL,JD,KL],[FP,HB,HL,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6 : LevelN true n44_T 6 n44_d6 :=
  levelStep_fast (nl := 87) (nx := n44_x5) (hintZip n44_h 2139 (hintWords 32 102 [0x4270fe3f8864000621fdc290be2084b8c0863108421884210c5f1bc6216c432001800c7810c21087e1fffff084211084208822108410842408421087e108821,0x1084200801084200000d0b4210843f084216b481087edf37de0f9a16842d2048137cdf0842d6fc23087e1319a66f8471245f1593f10c431084210862,0x10f842138421000040800000423084220843f703e0f80000000e0600000002100400005f7bfe006c0e000000101810842000e700000ffc00084210040000000,0x1200112213c4248be2a08437884348be002534a00007800007c14001dffbbe07800907c00000001080210842000020842170410040000800117c5f1042108440,0x17177dffffc000801f0fc2400083108610843fffff50842108842104210882210856084210902008021088217d28fa500001681f87e5a0009001204a7e048004,0x1f1fc6e707e118800000030000000c0177e52f842108421084610886218c7f0fc3f084900c00008421185ce7b9e73bca10fc252b918fe11f5fdcb5afeb,0x2118c63a8421084810040108461084210fc20000100000000c6318c21084230000007c0001c000040000003003e1705ce000e0003e000020000800000000400,0x60180600046000463063d0c7f1fc6260c62d0c6c00061084210d42108425a87f0fc06310c4308c21084320843990421f87e1184210865f97c210846318c21,0x3ff840a1096121884391cf2f7c8005c0425f7f003e1f87fff800195463108421086311421104421405f1085519c621307f1887910f5fd7c00017e1f87e5f800c,0x3ffb3d29f8c631bc62188631bc7f1fc6448d2000c6318c72fcbf29ca7f9fe6508421084210844108421084e1084210fc2128421084270842197e10942f7fffff,0x3eafffff108421084218c6318c6310c42108421084210883109ff7fc002000048000080002800000120024000000003c6f1fc7f18800000030000000c024a536,0x3ffae98216842108421085a17c5f111826000210842128e751feafaac94a9364d9294a7ea52bff10c43f8edf4fd9ffffe000c00f8fe3296c1087e521120003e4,0x4317fe3318c64fffff8002003e2f88a109825298800180421bead7f5f000800018000020000a000000600000000000b42d0be2f880000003008000000363195,0x6118c431800500c03180000741f0fc0106c000036107fff00000003e10843b00000fa95f103ff0fc210842406c0000000028e752aac629956558c6314a57c5f,0x3e107fe00000007cc10842600000fa95f183e108421f84c000000200c007c3f0ffff06c1bd8020dfc6318c631843f08c2318c00f80601fc6319c631886308481,0x11f42e21090210a028084840850140421087e1087e1f83e0f8020f884217c4208421108000005f1084710843104210884310000008400001f07c3f0041f00000,0x5f1ffe10fe2004400028000001f02821086200842108631080000440000000012200022102bff003fffffff0c408384214042a42d0b585685294a08508f856b,0x21f87e11fc3f084210842108400000000014a5282108400002200040000003000020000000021f8431087ff08631002200440024400244010454a52bea17c7f,0x3e10845f08721cfffffe721f87e210c421144211c220842310842008022084210be21044108442108420843908439097f928421084a1cafff5ffe10843908721,0x3f0fc3ffffe0f83e0f83ff18c6318c6318c000006418c6218c651846118c621800000c60003e1087e1ffc2108665fe4a1084212866bffd610fc210fc3f08421,0x7e1f80040000b00001000040000002c000800000000ffffff843f100000006000000f84212ad6b5850108501fad0108501087fffffff084245856000421]) (hintWords 512 56 [0x1e1e11282681f5a03a7439d1e8e430dc6c371b23518da3e345108645875a230403851230443790c854220db22a3fa0446806b3543a7d3e348f479060341878,0x52938984c261f948a37c931424b2592cfa9724924927924928947924a5140f67aa75389522110889b4d110887b4a26480921f8fc7c984ba592a3c3c2512692,0x3219228b740b6178bb322d954b9322e94cb9119914ab85bad94ab55a2cd60b22f170b89c2e2c5605c57ab95aa5562ad547f6b29552a853a8d4ca27c8749e4e,0x24304906f104851c6f37921931f8f9b00c6c5731d8cc5621b0d80656afd76b261b094c6c5ea0982693488c462356300a2bf3488c46b855ae57cb25c88d7a64,0xea753b9dcee773a9d4ea773ab39ee8e669d644c9399d0e6740e8743a1d39880407239081eecc100ba451f8f9bc906f])) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 41 = n44_d6.length := by decide +kernel
def n44_d7 := [[FP,HB,IM,JD,KL],[AW,FP,HB,JD,KL],[FD,FP,HB,JD,KL],[DC,FP,HB,JD,KL],[FP,HB,JD,JV,KL],[BJ,FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7 : LevelN true n44_T 7 n44_d7 :=
  levelStep_fast (nl := 41) (nx := n44_x6) (hintZip n44_h 311 (hintWords 32 102 [0x3e1284a5fc25028430f8e43294bf094701fc7ff9c2797c25f8490f87ff204a51fdcf77c0779c1ff941fffc057008020084f809f2004f17c5f138841105f01084,0x1f010f53d4ec3b2acfb0e739c5f38be2a8be261fe72d7e2ffca2233e2ffc8239c47b1ec749d364fd3f39c6739ec3f8d23f8cff396df1ffe51913f1ffe419ce3,0xa53aceb2943f0ace739cbf084a55ffeb294a53848bf87ff207fff87fff87e03a8e0fffe1284a52103f01004214802808121084fa95ffffe0f83ff2943f09484,0x5294e1]) (hintWords 256 64 [0x9c9b869a999897c0928f9695857c94937ba4928e89b28e81bab9aa91908f8ea37a8e86b6b5af8d8c8b8a897879b187867885848382aa807f7e7d7ca4a17a79a1,0x978bb3829aa09fc79d81])) n44_cfg n44_l6 n44_len6 rfl (by decide +kernel)
def n44_x7 := toC16 n44_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len7 : 6 = n44_d7.length := by decide +kernel
def n44_d8 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8 : LevelN true n44_T 8 n44_d8 :=
  levelStep_fast (nl := 6) (nx := n44_x7) (hintWords 256 64 [0x7d0708078304080407047c047b08087a07797e07047f7804]) n44_cfg n44_l7 n44_len7 rfl (by decide +kernel)
def n44_x8 := toC16 n44_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len8 : 1 = n44_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 9 :=
  lowSearch n44_B n44_l8 (by decide +kernel)
def n45_T : Nat := 0x606060606060606
def n45_R : List Nat := [0,1,2]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4]
def n45_QM : List Nat := [1,8,16,32,64,0x80]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 63 2 6 64 65 0xfff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := []
def n45_d1 := [[JR,JV],[AW,BA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l1 : LevelN true n45_T 1 n45_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n45_cfg (LevelN_nil true n45_T 0) rfl rfl (by decide +kernel)
def n45_x1 := toC16 n45_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len1 : 2 = n45_d1.length := by decide +kernel
def n45_d2 := [[FP,JD,JV],[AW,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2 : LevelN true n45_T 2 n45_d2 :=
  levelStep_fast (nl := 2) (nx := n45_x1) (hintWords 2 512 [2]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 2 = n45_d2.length := by decide +kernel
def n45_d3 := [[FP,HB,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 2) (nx := n45_x2) (hintWords 4 256 [0xc6]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)
def n46_T : Nat := 0x6888688868886888
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf0f0,6,[0,1,3],false) :=
  mkSlice (w := 4) n46_B n42_B n42_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,6,[0,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(0,1,2)]),(2,[(2,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[3,7,11,13,14],[0,1,2,4,5,6,8,9,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,0x80,0x800,0x2000,0x4000]
def n46_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 8 8 2047 5 11 2048 0x100200400801 0x7fffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [2,0,1,3,4,5,6,7]
def n46_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x24924923ce28a144082043]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)
def n47_T : Nat := 0x36c036c036c036c
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n47_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n47_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n47_B n1_B n1_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(2,[]),(1,[]),(1,[(3,0,1)]),(1,[(1,0,2)]),(1,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,64,0x100,0x200]
def n47_QM : List Nat := [1,2,16,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [4,0,1,3,2,5,6,7]
def n47_d6 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1c24f3a0350c864021661]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)
def n48_T : Nat := 0x36ccc80036ccc80
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaaaaaa,9,[1,2,3,4],false) :=
  mkSlice (w := 1) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x5050505,6,[1,3,4],false) :=
  mkSlice (w := 0) n48_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xff00ff,7,[1,4,0,2],false) :=
  mkSlice (w := 0) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaaaaaa,9,[1,2,3,4],false),(0x5050505,6,[1,3,4],false),(0xff00ff,7,[1,4,0,2],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(3,1,3)]),(0,[(3,2,3)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[7,10,11,14,15,18,19,21,22,24,25],[0,1,2,3,4,5,6,8,9,12,13,16,17,20,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [0x80,0x400,0x800,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x1000000,0x2000000]
def n48_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x100000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 13 13 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [1,3,0,2,4,5,6,7,8,9,10,11,12]
def n48_d9 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l9 : LevelN true n48_T 9 n48_d9 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc020b12101a092280760154131210313303111313131]) n48_cfg (LevelN_nil true n48_T 8) rfl rfl (by decide +kernel)
def n48_x9 := toC16 n48_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len9 : 1 = n48_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 10 :=
  lowSearch n48_B n48_l9 (by decide +kernel)
def n49_T : Nat := 0x1efa1efa1efa1efa
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n17_B n17_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n49_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,3,2,1]
def n49_d5 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff40000ffaa010]) n49_cfg (LevelN_nil true n49_T 4) rfl rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)
def n50_T : Nat := 0x1ef01ef01ef01ef0
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n50_B n17_B n17_L (by decide +kernel)
def n50_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n50_QM : List Nat := [1,2,4,8,0x100,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [3,0,1,2]
def n50_d4 := [[FP,HB,JD,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4 : LevelN true n50_T 4 n50_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3fe40]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)
def n51_T : Nat := 0x1eeef0a01eeef0a0
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n51_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x22222222,4,[2,4,3],false) :=
  mkSlice (w := 1) n51_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n51_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xcccccccc,6,[0,4,2,3],false) :=
  mkSlice (w := 2) n51_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n51_B n18_B n18_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x22222222,4,[2,4,3],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,4,2,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(6,[]),(4,[]),(3,[]),(2,[]),(5,[]),(2,[(0,2,3)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[5,7,12,13,14,15,17,18,19,21,22,23,25,26,27,28],[0,1,2,3,4,6,8,9,10,11,16,20,24,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [32,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def n51_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [1,3,0,2,4,5,6,7]
def n51_d7 := [[FP,HB,JD,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7 : LevelN true n51_T 7 n51_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x325da4db6db912a61c59648408208229108]) n51_cfg (LevelN_nil true n51_T 6) rfl rfl (by decide +kernel)
def n51_x7 := toC16 n51_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len7 : 1 = n51_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 8 :=
  lowSearch n51_B n51_l7 (by decide +kernel)
def n52_T : Nat := 0x1cdc588878a878a8
def n52_R : List Nat := [0,1,2,3,4,5]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,34,50),(5,5,37)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa0000aaaa,5,[1,5,2,3],false) :=
  mkSlice (w := 1) n52_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xcccccccccccccccc,6,[4,5,0,2,3],false) :=
  mkSlice (w := 2) n52_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xff00ff00ff00ff00,8,[4,1,5,0,2],false) :=
  mkSlice (w := 8) n52_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0x4444444444444444,5,[2,4,5,3],false) :=
  mkSlice (w := 2) n52_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0x5050505050505050,5,[3,4,5,1],false) :=
  mkSlice (w := 4) n52_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xa0a00000a0a0,3,[3,5,1],true) :=
  mkSlice (w := 5) n52_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s6 : SliceProp true n52_R n52_T (0xaa55aa55aa55aa55,8,[4,5,1,0,2],false) :=
  mkEqSlice (src := 0) (dst := 3) n52_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s7 : SliceProp true n52_R n52_T (0x5500550055005500,5,[2,1,4,5],false) :=
  mkSlice (w := 8) n52_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s8 : SliceProp true n52_R n52_T (0xaa000000aa00,4,[1,5,2],false) :=
  mkSlice (w := 9) n52_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s9 : SliceProp true n52_R n52_T (0xaaaa0000aaaa0000,5,[1,5,2,3],false) :=
  mkSlice (w := 17) n52_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s10 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s11 : SliceProp true n52_R n52_T (0xc3c3c3c3c3c3c3c3,6,[1,4,5,0,3],false) :=
  mkEqSlice (src := 1) (dst := 2) n52_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s12 : SliceProp true n52_R n52_T (0x3030303030303030,5,[3,4,0,5],false) :=
  mkSlice (w := 4) n52_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s13 : SliceProp true n52_R n52_T (0xc0c0c0c0c0c0c0c0,5,[4,5,0,3],false) :=
  mkSlice (w := 6) n52_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s14 : SliceProp true n52_R n52_T (0xcc33cc33cc33cc33,10,[4,1,5,0,2],false) :=
  mkEqSlice (src := 1) (dst := 3) n52_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s15 : SliceProp true n52_R n52_T (0x33003300330033,5,[2,4,0,5],false) :=
  mkSlice (w := 0) n52_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s16 : SliceProp true n52_R n52_T (0xcc00cc00cc00cc00,5,[4,5,0,2],false) :=
  mkSlice (w := 10) n52_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s17 : SliceProp true n52_R n52_T (0x333300003333,4,[2,3,0,5],false) :=
  mkSlice (w := 0) n52_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s18 : SliceProp true n52_R n52_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s19 : SliceProp true n52_R n52_T (0x3333000033330000,5,[2,3,0,5],false) :=
  mkSlice (w := 16) n52_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s20 : SliceProp true n52_R n52_T (0xcccc0000cccc0000,5,[0,5,2,3],false) :=
  mkSlice (w := 18) n52_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s21 : SliceProp true n52_R n52_T (0xcccccccc33333333,8,[0,4,2,3,1],false) :=
  mkEqSlice (src := 1) (dst := 5) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s22 : SliceProp true n52_R n52_T (0xcccccccc00000000,5,[0,4,2,3],false) :=
  mkSlice (w := 34) n52_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s23 : SliceProp true n52_R n52_T (0xf000f000f000f0,5,[1,4,0,5],false) :=
  mkSlice (w := 4) n52_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s24 : SliceProp true n52_R n52_T (0xf000f000f000f000,5,[0,1,5,4],true) :=
  mkSlice (w := 12) n52_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s25 : SliceProp true n52_R n52_T (0xf0f00000f0f0,6,[1,5,3,0],false) :=
  mkSlice (w := 4) n52_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s26 : SliceProp true n52_R n52_T (0xf0f0,4,[0,3,1],false) :=
  mkSlice (w := 4) n52_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s27 : SliceProp true n52_R n52_T (0xf0f0f0f000000000,7,[1,4,0,3],false) :=
  mkSlice (w := 36) n52_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s28 : SliceProp true n52_R n52_T (0xff000000ff00,6,[1,5,2,0],false) :=
  mkSlice (w := 8) n52_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s29 : SliceProp true n52_R n52_T (0xff000000ff0000,5,[1,2,0,5],false) :=
  mkSlice (w := 16) n52_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s30 : SliceProp true n52_R n52_T (0xff00,4,[2,0,1],false) :=
  mkSlice (w := 8) n52_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s31 : SliceProp true n52_R n52_T (0xff00ff00000000,4,[1,4,2,0],false) :=
  mkSlice (w := 32) n52_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s32 : SliceProp true n52_R n52_T (0xff00ff0000000000,6,[1,4,0,2],false) :=
  mkSlice (w := 40) n52_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s33 : SliceProp true n52_R n52_T (0xffff00000000,5,[1,2,3,0],false) :=
  mkSlice (w := 32) n52_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s34 : SliceProp true n52_R n52_T (0xffff000000000000,5,[1,0,2,3],false) :=
  mkSlice (w := 48) n52_B n8_B n8_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa0000aaaa,5,[1,5,2,3],false),(0xcccccccccccccccc,6,[4,5,0,2,3],false),(0xff00ff00ff00ff00,8,[4,1,5,0,2],false),(0x4444444444444444,5,[2,4,5,3],false),(0x5050505050505050,5,[3,4,5,1],false),(0xa0a00000a0a0,3,[3,5,1],true),(0xaa55aa55aa55aa55,8,[4,5,1,0,2],false),(0x5500550055005500,5,[2,1,4,5],false),(0xaa000000aa00,4,[1,5,2],false),(0xaaaa0000aaaa0000,5,[1,5,2,3],false),(0xaaaa,4,[1,2,3],false),(0xc3c3c3c3c3c3c3c3,6,[1,4,5,0,3],false),(0x3030303030303030,5,[3,4,0,5],false),(0xc0c0c0c0c0c0c0c0,5,[4,5,0,3],false),(0xcc33cc33cc33cc33,10,[4,1,5,0,2],false),(0x33003300330033,5,[2,4,0,5],false),(0xcc00cc00cc00cc00,5,[4,5,0,2],false),(0x333300003333,4,[2,3,0,5],false),(0xcccc,4,[0,2,3],false),(0x3333000033330000,5,[2,3,0,5],false),(0xcccc0000cccc0000,5,[0,5,2,3],false),(0xcccccccc33333333,8,[0,4,2,3,1],false),(0xcccccccc00000000,5,[0,4,2,3],false),(0xf000f000f000f0,5,[1,4,0,5],false),(0xf000f000f000f000,5,[0,1,5,4],true),(0xf0f00000f0f0,6,[1,5,3,0],false),(0xf0f0,4,[0,3,1],false),(0xf0f0f0f000000000,7,[1,4,0,3],false),(0xff000000ff00,6,[1,5,2,0],false),(0xff000000ff0000,5,[1,2,0,5],false),(0xff00,4,[2,0,1],false),(0xff00ff00000000,4,[1,4,2,0],false),(0xff00ff0000000000,6,[1,4,0,2],false),(0xffff00000000,5,[1,2,3,0],false),(0xffff000000000000,5,[1,0,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
  · exact n52_s5
  · exact n52_s6
  · exact n52_s7
  · exact n52_s8
  · exact n52_s9
  · exact n52_s10
  · exact n52_s11
  · exact n52_s12
  · exact n52_s13
  · exact n52_s14
  · exact n52_s15
  · exact n52_s16
  · exact n52_s17
  · exact n52_s18
  · exact n52_s19
  · exact n52_s20
  · exact n52_s21
  · exact n52_s22
  · exact n52_s23
  · exact n52_s24
  · exact n52_s25
  · exact n52_s26
  · exact n52_s27
  · exact n52_s28
  · exact n52_s29
  · exact n52_s30
  · exact n52_s31
  · exact n52_s32
  · exact n52_s33
  · exact n52_s34
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(17,[]),(1,[(3,0,1)]),(1,[]),(3,[]),(4,[]),(15,[]),(22,[]),(19,[]),(24,[]),(14,[(1,0,3)]),(33,[]),(14,[(2,0,3)]),(0,[]),(14,[(0,1,4)]),(14,[(3,1,4)]),(10,[]),(14,[(0,0,2)]),(14,[(3,0,2)]),(14,[(0,1,3)]),(14,[(1,1,3)]),(14,[(3,1,3)]),(14,[(2,1,3)]),(14,[(0,3,4)]),(14,[(1,3,4)]),(14,[(2,3,4)]),(14,[(3,3,4)]),(14,[(0,0,3)]),(14,[(3,0,3)]),(14,[(0,2,3)]),(14,[(1,2,3)]),(14,[(3,2,3)]),(14,[(2,2,3)]),(14,[(1,1,4)]),(14,[(2,1,4)]),(14,[]),(14,[(0,0,1)]),(14,[(1,0,1)]),(14,[(3,0,1)]),(14,[(2,0,1)]),(14,[(0,1,2)]),(14,[(1,1,2)]),(14,[(2,1,2)]),(14,[(3,1,2)]),(14,[(0,0,4)]),(14,[(1,0,4)]),(14,[(3,0,4)]),(14,[(2,0,4)]),(14,[(1,0,2)]),(14,[(2,0,2)]),(34,[]),(25,[]),(32,[]),(27,[(0,0,2)]),(3,[(0,0,3)]),(1,[(0,3,4)]),(25,[(0,0,3)]),(19,[(0,0,1)]),(7,[]),(14,[(0,1,3),(2,0,5)]),(1,[(1,0,2)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(15,[(0,1,3)]),(22,[(1,0,1)]),(3,[(3,1,2)]),(29,[]),(9,[]),(8,[]),(14,[(1,0,3),(0,1,5)]),(16,[(1,0,2)]),(19,[(2,0,1)]),(23,[]),(3,[(2,0,3)]),(1,[(2,3,4)]),(12,[]),(34,[(2,2,3)]),(22,[(2,2,3)]),(4,[(0,1,3)]),(26,[]),(32,[(0,0,2),(1,1,4)]),(27,[(0,0,2),(1,1,4)]),(15,[(3,1,3)]),(4,[(3,1,2)]),(14,[(0,1,3),(1,0,5)]),(22,[(3,0,1)]),(14,[(0,1,3),(2,2,5)]),(27,[]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,5)]),(14,[(0,1,3),(1,2,5)]),(0,[(3,0,1)]),(9,[(3,0,1)]),(15,[(1,1,2)]),(1,[(0,0,1),(3,2,5)]),(15,[(1,1,2),(0,3,4)]),(15,[(2,1,2)]),(10,[(0,1,2)]),(10,[(2,1,2)]),(14,[(1,1,4),(0,3,5)]),(15,[(0,0,2)]),(19,[(0,0,2)]),(15,[(2,0,2)]),(19,[(2,0,2)]),(1,[(2,0,2)]),(27,[(1,1,2)]),(14,[(1,0,3),(0,2,5)]),(20,[]),(16,[]),(14,[(0,0,2),(3,3,5)]),(14,[(2,0,3),(2,2,5)]),(7,[(3,2,3)]),(33,[(0,0,3)]),(14,[(2,0,3),(2,1,3)]),(27,[(2,1,2)]),(14,[(2,2,3),(2,1,3)]),(14,[(1,2,3),(0,1,5)]),(4,[(0,2,3)]),(4,[(2,2,3)]),(21,[(1,0,1),(0,4,5)]),(4,[(2,2,3),(0,1,2)]),(16,[(0,0,1)]),(32,[(0,0,2)]),(14,[(0,0,2),(0,1,3)]),(14,[(0,0,2),(2,1,3)]),(14,[(0,0,2),(1,3,5)]),(18,[]),(27,[(0,0,2),(2,1,4)]),(32,[(0,0,2),(2,1,4)]),(14,[(3,0,2),(1,3,5)]),(15,[(3,1,3),(1,2,4)]),(14,[(0,1,3),(0,0,2)]),(24,[(1,0,3)]),(1,[(1,0,2),(0,1,5)]),(24,[(1,0,3),(0,2,4)]),(14,[(1,0,3),(3,1,3)]),(1,[(0,3,4),(1,0,2)]),(34,[(0,2,3)]),(3,[(0,0,3),(0,1,2)]),(16,[(1,0,2),(0,1,4)]),(32,[(1,1,2)]),(24,[(3,0,3)]),(14,[(2,0,3),(3,1,3)]),(1,[(2,0,2),(0,3,4)]),(33,[(0,1,2)]),(16,[(2,0,2)]),(13,[]),(27,[(1,0,2)]),(14,[(1,1,3),(0,4,5)]),(14,[(3,1,4),(3,3,5)]),(14,[(1,0,3),(3,1,5)]),(21,[]),(31,[]),(14,[(1,1,3),(3,1,4)]),(20,[(0,2,3)]),(22,[(0,2,3)]),(14,[(1,1,3),(0,1,4)]),(20,[(2,2,3)]),(27,[(1,1,2),(1,0,2)]),(27,[(1,0,2),(1,1,2)]),(16,[(0,0,1),(1,2,4)]),(14,[(0,0,2),(3,1,3)]),(14,[(3,0,2),(3,1,3)]),(13,[(3,0,1)]),(16,[(3,0,1)]),(14,[(0,3,4),(1,1,5)]),(21,[(0,1,4)]),(14,[(1,1,3),(2,4,5)]),(25,[(3,0,3)]),(27,[(3,0,2)]),(19,[(1,1,2)]),(10,[(2,0,2)]),(28,[]),(14,[(3,1,3),(1,0,5)]),(14,[(3,1,3),(2,0,5)]),(4,[(2,1,3)]),(4,[(2,1,3),(0,1,2)]),(13,[(0,0,1)]),(1,[(0,3,4),(0,0,1)]),(3,[(0,1,2),(0,0,3)]),(1,[(0,0,1),(0,3,4)]),(3,[(2,0,3),(0,1,2)]),(1,[(2,3,4),(0,0,1)]),(4,[(2,1,2)]),(3,[(0,1,2),(2,0,3)]),(1,[(0,0,1),(2,3,4)]),(27,[(3,0,2),(1,1,4)]),(3,[(2,1,2)]),(1,[(2,0,1)]),(14,[(3,0,3),(1,1,5)]),(14,[(1,0,3),(1,1,3)]),(2,[(1,0,3),(0,2,5)]),(7,[(0,2,3)]),(14,[(2,0,3),(1,1,3)]),(14,[(1,2,3),(3,1,5)]),(13,[(0,0,1),(1,2,4)]),(14,[(0,1,4),(1,1,3)]),(25,[(3,0,3),(1,2,4)]),(27,[(3,0,2),(1,3,4)]),(18,[(0,1,2)]),(14,[(1,3,4),(3,1,5)]),(14,[(3,1,3),(3,1,4)]),(14,[(3,1,4),(1,1,3)]),(14,[(0,0,2),(1,1,3)]),(27,[(1,1,2),(3,0,2)]),(20,[(1,0,1)]),(21,[(0,1,4),(1,0,5)]),(4,[(0,1,2),(0,3,4)]),(20,[(0,2,3),(1,0,1)]),(27,[(3,0,2),(1,1,2)]),(27,[(3,0,2),(2,1,4)]),(32,[(2,1,2)]),(14,[(3,0,2),(1,1,3)]),(27,[(2,0,2)]),(14,[(1,1,4),(3,3,5)]),(32,[(2,0,2)]),(12,[(3,1,3)]),(27,[(0,2,3)]),(27,[(3,2,3)]),(32,[(0,2,3)]),(14,[(0,3,4),(2,0,5)]),(14,[(1,0,3),(0,4,5)]),(14,[(0,3,4),(1,0,5)]),(7,[(2,1,2)]),(14,[(3,3,4),(1,1,5)]),(6,[]),(14,[(3,3,4),(1,0,3)]),(14,[(3,3,4),(2,0,3)]),(32,[(3,2,3)]),(15,[(0,0,1)]),(2,[(1,0,3)]),(27,[(0,2,3),(1,1,4)]),(23,[(0,1,3)]),(2,[]),(14,[(1,3,4),(0,1,5)]),(14,[(2,1,3),(2,4,5)]),(14,[(2,1,3),(1,0,3)]),(14,[(2,0,3),(0,1,3)]),(14,[(2,1,3),(2,0,3)]),(23,[(2,1,2)]),(14,[(2,1,3),(1,1,4)]),(14,[(2,3,4),(2,1,5)]),(14,[(2,1,3),(0,0,2)]),(23,[(3,1,3)]),(14,[(3,0,2),(2,1,3)]),(14,[(0,0,3),(2,2,5)]),(12,[(2,1,2)]),(32,[(1,1,2),(0,0,4)]),(33,[(3,0,3)]),(23,[(1,1,2)]),(13,[(1,0,2)]),(23,[(1,1,2),(0,3,4)]),(12,[(1,1,2)]),(24,[(2,1,3),(2,2,4)]),(9,[(2,2,3)]),(15,[(1,1,2),(0,0,4)]),(24,[(2,1,3)]),(12,[(1,1,2),(0,3,4)]),(12,[(0,1,3)]),(27,[(1,1,2),(0,0,4)]),(15,[(2,0,1)]),(2,[(1,0,3),(0,1,5)]),(27,[(1,1,2),(3,0,4)]),(14,[(1,0,3),(3,1,4)]),(14,[(2,3,4),(1,0,5)]),(14,[(3,0,2),(3,3,5)]),(14,[(3,2,3),(1,0,5)]),(14,[(1,0,3),(3,2,5)]),(14,[(0,2,3),(1,0,5)]),(25,[(3,1,3)]),(14,[(2,2,3),(1,0,3)]),(2,[(0,1,4),(1,0,3)]),(14,[(0,1,4),(2,0,3)]),(14,[(0,1,4),(1,0,3)]),(13,[(1,0,2),(0,1,4)]),(19,[(1,1,3)]),(14,[(1,0,3),(1,1,4)]),(3,[(3,0,3)]),(22,[(0,2,3),(1,0,1)]),(3,[(0,1,2),(3,0,3)]),(1,[(1,0,2),(0,3,4)]),(14,[(1,0,3),(0,1,4)]),(22,[(1,0,1),(0,2,3)]),(14,[(3,1,4),(1,0,3)]),(4,[(0,1,3),(0,1,2)]),(4,[(0,1,2),(0,1,3)]),(26,[(0,0,2)]),(18,[(2,1,2)]),(26,[(2,0,2)]),(32,[(1,1,2),(3,0,4)]),(32,[(1,0,2),(1,1,2)]),(34,[(3,0,1)]),(14,[(1,0,3),(1,1,2)]),(27,[(2,0,3),(1,1,2)]),(14,[(3,1,4),(2,0,3)]),(30,[]),(34,[(1,0,1)]),(34,[(0,0,3)]),(27,[(3,1,2)]),(32,[(3,1,2)]),(14,[(1,2,3),(3,0,5)]),(14,[(2,0,3),(2,1,5)]),(14,[(0,2,3),(2,0,5)]),(14,[(2,0,3),(2,0,1)]),(14,[(2,0,3),(0,0,1)]),(14,[(2,0,3),(1,1,5)]),(14,[(2,0,3),(3,1,5)]),(14,[(2,0,3),(0,1,5)]),(14,[(2,0,3),(2,2,3)]),(13,[(2,0,2)]),(28,[(0,0,2)]),(14,[(2,0,3),(0,1,4)]),(14,[(2,0,3),(2,1,4)]),(14,[(2,0,3),(1,1,4)]),(22,[(3,0,1),(0,2,3)]),(1,[(0,3,4),(2,0,2)]),(22,[(0,2,3),(3,0,1)]),(25,[(2,0,2)]),(14,[(2,0,3),(2,1,2)]),(14,[(2,0,3),(1,1,2)]),(14,[(2,0,3),(3,1,4)]),(27,[(2,0,3),(2,1,2)]),(0,[(1,0,1)]),(14,[(0,2,3),(0,0,2)]),(14,[(0,0,2),(3,2,3)]),(32,[(2,1,2),(1,1,2)]),(27,[(0,0,3),(1,1,2)]),(27,[(1,1,2),(0,0,3)]),(0,[(0,0,3)]),(8,[(1,0,1)]),(14,[(2,2,3),(0,0,5)]),(14,[(2,2,3),(3,0,5)]),(1,[(2,1,2)]),(20,[(3,0,1)]),(14,[(0,1,4),(1,3,5)]),(2,[(0,1,4)]),(11,[]),(14,[(1,0,1),(0,4,5)]),(14,[(3,1,4),(3,0,5)]),(14,[(0,1,4),(3,1,4)]),(14,[(0,1,4),(1,1,4)]),(14,[(3,1,4),(0,1,4)]),(27,[(1,2,3)]),(27,[(2,0,3)]),(24,[(0,2,3)]),(9,[(0,2,3)]),(14,[(1,0,1),(3,1,4)]),(27,[(1,0,1)]),(14,[(0,0,2),(2,0,1)]),(14,[(2,1,2),(1,0,5)]),(28,[(3,0,2)]),(14,[(3,0,1),(2,2,5)]),(14,[(3,0,1),(1,2,5)]),(8,[(3,0,1)]),(2,[(3,0,1),(2,2,5)]),(14,[(3,1,4),(1,0,1)]),(27,[(2,0,1)]),(14,[(1,1,4),(3,0,5)]),(2,[(3,0,1)]),(14,[(0,0,2),(0,0,1)]),(32,[(2,0,1)]),(14,[(1,1,2),(3,0,5)]),(32,[(1,0,2)]),(14,[(0,0,2),(1,1,2)]),(14,[(0,0,2),(3,1,2)]),(14,[(3,1,2),(0,0,2)]),(27,[(2,2,3)]),(32,[(2,2,3)]),(14,[(1,0,4),(0,1,5)]),(14,[(2,0,4),(2,1,5)]),(14,[(0,1,4),(3,1,3)]),(25,[(3,2,3)]),(14,[(0,1,4),(2,0,1)]),(14,[(0,0,4),(1,3,5)]),(14,[(2,3,4),(2,0,5)]),(14,[(1,1,4),(0,0,5)]),(14,[(1,2,3),(0,0,5)]),(14,[(3,2,3),(2,0,5)]),(14,[(1,1,2),(0,0,5)]),(14,[(2,1,2),(2,0,5)]),(10,[(0,0,2)]),(14,[(0,0,2),(2,3,5)]),(14,[(0,0,2),(3,1,5)]),(14,[(0,0,2),(0,1,5)]),(27,[(2,1,2),(2,0,4)]),(32,[(2,1,2),(2,0,4)]),(27,[(2,1,2),(1,0,4)]),(27,[(0,1,2)]),(32,[(0,1,2)]),(27,[(3,0,1)]),(27,[(0,0,1)]),(32,[(0,0,1)]),(27,[(0,1,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[3,5,7,11,12,13,14,19,21,23,27,28,29,30,35,39,43,44,46,50,51,52,54,55,58,59,60],[0,1,2,4,6,8,9,10,15,16,17,18,20,22,24,25,26,31,32,33,34,36,37,38,40,41,42,45,47,48,49,53,56,57,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,32,0x80,0x800,0x1000,0x2000,0x4000,0x80000,0x200000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x800000000,0x8000000000,0x80000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000]
def n52_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 393 393 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,4,8,6,1,5,61,66,3,13,16,11,7,50,0x6b,62,79,65,54,51,93,88,95,67,82,75,68,9,52,71,87]
def n52_d3 := [[BM,GV,IO,ME],[BM,GV,IW,KL],[GV,IF,IO,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3 : LevelN true n52_T 3 n52_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 3 = n52_d3.length := by decide +kernel
def n52_d4 := [[GV,HM,IW,KL,MV],[BO,GV,IO,IW,MV],[GV,HW,JD,KL,ME],[BM,GV,JD,KL,ME],[GV,IF,IO,JD,ME],[GV,IF,IW,JD,KL],[FP,GV,JD,JH,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 3) (nx := n52_x3) (hintWords 512 56 [0x166b3c5e2b178959e2b12cf]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 7 = n52_d4.length := by decide +kernel
def n52_d5 := [[GV,HM,JD,KL,ME,MV],[BO,GV,IO,JD,ME,MV],[BO,GV,IW,JD,KL,MV],[BD,BX,FP,IO,MD],[GV,IL,JD,KL,ME],[HB,IF,JD,KL,ME],[GV,HB,IF,JD,KL,ME],[GV,IF,JD,KL,ME],[FP,GM,GV,JD,KL,MV],[CE,FP,GV,IO,JD,MV],[CE,FP,GJ,JD,ME,MV],[BY,CE,FP,JD,ME,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5 : LevelN true n52_T 5 n52_d5 :=
  levelStep_fast (nl := 7) (nx := n52_x4) (hintWords 512 56 [0x2c964b2592ca82854261b0d86592cb0d86592c964b3422c964b342a130d86c32cd08b2c32c964b25b2fa19148a59acd145fc533d9f8967e29a0cf6790312cf,0x2d56a8a452cc00b359e3c10f71ea828542c75271a592ce3316592c964b259]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 12 = n52_d5.length := by decide +kernel
def n52_d6_0 := [[EC,FP,HB,JD,KL,LP],[DZ,FP,HB,JD,KL],[FP,HB,HR,JD,KL,MV],[FP,HB,HX,JD,KL,MD],[FP,HB,IM,IO,JD,MD],[HB,IJ,JD,KL,ME],[FP,HB,JD,KN,KW],[FP,HB,HO,JD,KW],[CF,FP,JD,KL,KW],[FP,HB,IO,JD,KW],[AM,FP,HB,JD,KW,KY],[AM,FP,HB,JD,KW],[BO,CG,JD,KL,ME],[HB,HR,JD,KL,ME,MV],[BO,GV,JD,KL,ME,MV],[CQ,FP,HB,IO,JD,MD],[EU,FP,GW,JD,KL,MD],[AM,FP,HB,JD,MD,MO],[FP,HB,JA,JD,KL,MD],[AM,FP,HB,JD,LE,MG],[FP,HB,IX,JD,KL,LE],[X,AM,FP,HB,JD,MD],[FP,GK,HB,JD,KL,KP,MD],[FP,GK,HB,JD,KL,MD,MU],[BX,FP,HB,IO,KL,MD],[BD,BX,FP,IO,MG,MV],[BX,FP,HB,IO,MD],[CF,FP,GW,IO,JD,MV],[AM,CF,FP,GW,JD,MV],[FP,GW,HB,IO,IX,MV],[FP,GW,HB,IO,JD,MD],[AM,FP,GW,HB,JD,MD],[FP,GW,IO,IX,MV],[FP,GW,IO,JD,MD],[AM,FP,GW,JD,MD],[FP,GW,IX,JD,KL,MD],[FP,GW,JD,KL,MI],[CF,FP,JD,KL,MD],[FP,GW,JD,KL,MD],[FP,HB,JC,JD,KL,MD],[FP,HB,IZ,JD,KL,MD],[FP,HB,IX,JD,KL,MJ],[CF,FP,HB,IO,JD,MD],[AM,CF,FP,HB,JD,MD],[CF,FP,IO,JD,MD],[AM,CF,FP,JD,MD],[CF,FP,IX,JD,KL,MD],[BP,HB,JD,KL,MD],[FP,HB,IO,JD,KL,MD,MQ],[FP,HB,IO,JD,JO,MD],[BD,FP,HB,IO,JD,MD],[FP,HB,IO,IX,MD],[FP,HB,IO,JD,JT,MD],[FP,HB,IO,JD,MD,MQ],[G,FP,HB,IO,JD,MD],[FP,HB,IO,JD,MD,MT],[AM,FP,HB,JD,MD,MQ],[G,AM,FP,HB,JD,MD],[FP,HC,JD,KL,MD],[FP,GZ,JD,KL,MD],[FP,HB,IY,JD,KL,MD],[FP,GY,JD,KL,MD],[FP,HD,JD,KL,MD],[FP,GX,JD,KL,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 12) (nx := n52_x5) (hintZip n52_h 2052 (hintWords 32 102 [0x19ef7be24210c621084218cf310840108403def7bdff37cdf37cc6318c6318c6ffcd652acf7bde6ffcc631bef7908433cc4210c48908f79886210df,0xc6ad6b5480090000004200840c60013ffffffffc0057fff0013fffffff801ffffffffc1f07c1f0000007c16f801ff8000003e00000d0281f05800f83e0018c0,0xc6318c631ab5ad6b5ad6b5ad6b5ad5ef7bcf63d9ef7bdefad6b5ad6b5ad6b5318c6318c6318c6ad6b5fffff7bdef7bdef7beb5ad6b5ad6b5ad4c6318c6318c6,0x3ffffffffffef3bfbfff7ef7ffff7bdefff7fdff7affbfffef7ef3bdef79ec7b3ceffdbf6ffdfffbff6fd9ff7fdff7fdff7ffffffce739fedfb7ff3fce7318c6,0x9ffffe00193f527fafffe4213e4f915f2109ff90842108457feafffeafffffffd5ffffffffffffffff57fffffffffffffffffffbdef7ffbfefdff7bfeffbfef,0x3fffbc1f0400007c1fffffff9c0030000000060180601806000060180005be0003e0003e0f83e0003e0003e0f83e0000461093f4fd49febffffffffffff57fe4,0x3ffffc56fffffb7edfffc00b7ff6b3dfdeffbff801d003e007ffdff7ff3fced6ffe2156bff93fffbdffeffbfff7bfefe946b6077b5afb7ff6fffff003e601806,0x3f4a5000fcbff94bf2a0000042dfb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffe5297e5fa7ff2a42dfb7dffffff6ffffffffffffff6,0x3fdefffdedbf6fdbfff83e0fdad6b5bf6fdbffb01e0b5ad6b580007c1f07c1ffffffffe5ff801fffffffffff04812ffc0007c1f003fd003bfefc0000254efff4,0x3f6ffc1f05ad6b581f07c000001f07c1f07c1f07cff3fce701c1ffffff97c1f07fffffc1f07c000001f07c1f07ffdff7e0077fdff7e00740007c1f07c1fb5bbf,0x4200040f83e0f83e000000f83ed000073800d0340705800100c0058000000007c1fff7fdf801d07c1f0000007c1ffffff39cfdfffbf003e0f83e7b1eda39ff6,0x2c0681a0d1c07b1ac2b5ad6b0800b00c0300c030000000c031ce7381a06834701ce0300c0300c000006f9be6f9be6003e6003e739ce0681a0d1c073884210842,0x1fb7fffffc1f07fffb7fff003e007c003fc0069c0007c000100d00007b001f03c1f0580005be005800000006800039c00681e0f82c007c1f000c00000001ec7,0x3ffef7e0f83e739cfa39c1f07c000001f07ffffffff003ffffffff801fff7fdf801d07c1feffbfe801f003e007fe7efffdff7bff9fffffffff83e0fffffffc1f,0x2cf7bdef7bdef798c6318c6318c6318c6318c6318c6318c63340001ce007c0d01c0700000000001004007c1f07c1f07c00003bfeffa007fe007fffffce73fc00,0x3fff83e0ffffff81e078000001e0781e07dbfdb7ffffdadffdadffdbf6ffec0f83f6ffed6f801f07c1f0000007c1ff8016f83e700000001e0ffff6fffffb2adf,0x3b6ffff6fffffffec0782d6b5ad6b5be007ff607c10ffff6ffffffffffffc1f07ffffdbf607fffffc16fdbf6fffffffedffdbe0f83e0f83e739ce7380e03ffff,0x3e6f9be00180601806018000001f01bffffffdb5bfff801def7e007ffdff7fd07c10fffffffc1f07ffffffffffed607c1fffffffd8f6ffff6fdbfff9c1f07fff,0x70580000002059a0000f6001a0781ef002c0003e005800000003d8f60340d068e03d85615ad6b58400581f07c1f07c000001f07ce739c0d0341a380e7f9be6,0xf615856b5ad6100160240901c16000000081639ce70340d040e039fe6f9be6f9be00180601806018000001f018f63d80d0341a380f615856b5ad61001602409,0x3d8f60340d040e0]) (hintWords 512 56 [0x592c914b0582c162b0559e4f2ab20100804020100804020164805920164805920164b2402c964808b449850c8a45229148642a14bc5e2f178bc5e2f178bc59,0x2c964b2592c964b2592c964b2595b2d96cb65aad56ab55aad96cb53113098625cae570b85b93562b65b2d56a793cac964b2592c964b45a229148a452cd668a,0x2062f14cd66b3480402c9648059201648040c490080381c3359a591c10080402d96cf05b3c1e186c33c30d86592c964b2592c964b2592c964b2592c964b259,0x89c4e24aa551316b015aad50cfb7fbf1fefd7e96cb65b5bad898fc5b2d9fcfd432190a8542a150a4c5aad56ab55abed70b8432cd148a45229148a59acd14a0,0x45229148a4522914b359acd7eb359a29148a45229148a1c8e718c71c8e472398c461171745229148a59acd668a45229148a45229148a452cd66b34522a2486,0x4d472388a453fdfe9a7fa69fe9a8c461feff7fbfdfe9a7fa21feff271393a4924924929a1c8e6311863a29148a452cf18b359acd668a4522914b359acd668a,0x4d269349a8e472391c8ec7512617fbfdfe9a7fa69fe9a4d3fdfeff7fbfc9c4e271389c4e4ea753ab54ea76391c5aad53a9d4ea75349a4d269149a45229349a,0x452291439450e5148a4522914b31cacd148a7fa14808642a190a8542a150a8542a16391c8e4723b1d261893a9d4ec72391d8e988984c312753b1c8e224c29a,0x2618970b85c2e112614522966b31ca28728a1ca29148a1cacc72b3452296ab55aad56ab55aad56ab559ae170b85c2e11439450e5148a452291439598e56639,0x4d0e5149a450e534394d0e50d8c43229148a45218c2895fa19148a59acd148a449856686452290c8645229168642a16464042930c4b55aad56ab55aad4c44c,0x80c0512b359acd668a4531e028a45229148659acd708b45229148a44a29148a45229148a45229148a4522914b35c229148a4522914b359acd148a449853439,0x8e4723b1d42a150a8542a160301262e170b55ac056ab5433ed6ab55aad56ab5262d56ab55aad5f6b85c219668b432190c86432190c864322914c743219148a,0x8542a150a8542a16391c])) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6_1 := [[FP,GV,JD,KL,MD],[CE,FP,JD,KL,MD],[HB,IG,JD,KL,MD],[FP,HB,JB,JD,KL,MD],[I,FP,GP,HB,JD,KL,MD],[BD,BX,DG,FP,IO,MV],[DG,FP,GI,HB,JD,JO,MV],[HB,IL,JD,KL,ME],[DH,HB,JD,KL,ME],[FO,GP,HB,JD,KL,ME],[FO,GV,HB,JD,KL,ME],[FO,GV,JD,KL,ME],[CE,FO,JD,KL,ME],[FP,HB,JD,KL,LA],[CE,FP,GV,JD,KL,MV],[CE,FP,GQ,JD,ME,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_1 : LevelN true n52_T 6 n52_d6_1 :=
  levelStep_fast (nl := 12) (nx := n52_x5) (hintZip n52_h 576 (hintWords 32 102 [0x1649800159ad6b40d0341af83fa01806018060000037cdf31be637cc007cc007db66d80d6814d06be0fd8c630856b5ad610016018060180648000f800230806,0x3fffffffffffffffffffe52ffe5fffe5ffdac6b36166b6100584fb7ff6ffcc6fffe0f98c60180655bf6043e05281080216018090241600000f9adf358d6358c0,0xc6f801f37f4631be6ffcc631bff31920024000001af83fa498004a4df368c007cc632d6b5a96002d6bf9be65fffffbfeffbfff7ffffffffffffffffffffffff,0x1af83fa318dafff5f003e95254651bff00146528df51be94ff5f318c0018df368c007cc6d7ffaf801f00126f98caf9bff318dff9bff31bffffcda37cc6d001a,0x1f3d8f67bdef7bdef7bcc6318c6318c6318c6318c6318c6318c631920024000001af83fa498c6318df30006324c6318c6318c0018df31be6fa40902409003e0,0x226318dffffffffcc631be6f98dffffe6f9bfffab5f8fcc6f98c6324c0fffe017cc6f98dff9be600084]) (hintWords 512 56 [0x2c964b2592c964b2c32c964b2592ce34b2592c964b2592c964b2592c9658f3d1ca3d1e6094a190c8542a150a8542ca250592ca2e0c8542a150a8542bde0703,0x81b3f20f781c0def03462320703819671a592c9671d8fa452119464651e8e8ca3164b2a0505161b4586964b2a0a1509414261b0d86c361964b2592ce38b259,0x817cbe10329932052291482c96691212c964819266900b24020164b2f77be44b32183418b2597bc0def037bbde0703])) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6 : List (List Nat) := (n52_d6_0 ++ n52_d6_1)
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := (LevelN_append n52_l6_0 n52_l6_1)
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 80 = n52_d6.length := by decide +kernel
def n52_d7_0 := [[FP,HB,JD,KL,LN,MV],[ED,FP,HB,JD,KL,KT],[DV,FP,HB,IO,KT,MV],[FP,HB,JD,KL,LR,MX],[EC,FP,HB,JD,KL,LR,MV],[EC,FP,HB,JD,KL,LR],[EG,FP,HB,JD,KL,LO,MV],[CC,FP,JD,KL,LR,MV],[AM,FP,HB,JD,KT,LR,MV],[FP,HB,IQ,JD,KL,LR,MV],[FP,HB,IT,JD,KL,KT,MV],[FP,GW,JD,KL,LR,MV],[FP,HB,IO,JD,LR,MV],[AM,FP,HB,JD,LR,MV],[FP,HB,IT,JD,KL,LR,MV],[FP,HB,JD,KL,LO,MV],[N,FP,HB,JD,KL,MV],[FP,HB,JD,KL,KT,LM],[DX,EG,FP,HB,JD,KL,MV],[DY,FP,HB,JD,KL,MX],[DY,EC,FP,HB,JD,KL],[EM,FP,HB,JD,KL,MV],[FP,HB,JD,KL,LQ,MV],[EC,EG,FP,HB,JD,KL,KS],[DX,EC,EG,FP,HB,JD,KL],[EC,FP,HB,JD,KL,KS],[AH,EC,FP,HB,JD,KL],[DX,EC,FP,HB,JD,KL],[N,EC,FP,HB,JD,KL],[EC,FP,HB,JD,KL,MG],[DG,EC,FP,HB,JD,KL],[EC,FP,HB,IO,JD,KT],[AM,EC,FP,HB,JD,KT],[DU,FP,JD,KL,KT,MV],[DU,HB,JD,KL,KT,MV],[EA,FP,HB,JD,KL,MV],[EG,FP,HB,JD,KL,MD,MV],[EG,FP,HB,JD,KL,MD],[DG,FP,HB,HS,JD,KL,MV],[FP,HB,HS,JD,KL,MV],[DF,EG,FP,HB,JD,KL,MV],[EG,FP,FS,HB,JD,KL,MV],[CG,EG,FP,JD,KL,KS],[FP,HB,JD,JL,KL,KT,MV],[EG,FP,HB,JD,KL,LP,MV],[FP,HB,JD,KL,LP,MV],[EG,FP,HB,JD,KL,ME,MV],[EN,FP,HB,JD,KL,MV],[EG,FP,FT,HB,JD,KL,MV],[FP,HB,HX,JD,KL,MG,MV],[FP,HB,IM,IO,JD,MG,MV],[FP,HB,IM,JD,KL,MD],[DG,FP,HB,HX,JD,KL,MV],[DG,FP,HB,IM,IO,JD,MV],[FP,HB,IJ,JD,KL,KS],[HB,IM,JD,KL,ME,MV],[FP,HB,JD,KL,KV,MV],[FP,HB,JD,KN,KY,MV],[BO,FP,HB,JD,KL,KW],[FP,GR,JD,KL,KY,MV],[AM,FP,HB,JD,KT,KY,MV],[FP,HB,JD,KL,KT,KW],[CF,FP,JD,KL,KY,MV],[FP,HB,IO,JD,KY,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_0 : LevelN true n52_T 7 n52_d7_0 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 3932 (hintWords 32 102 [0x24084210842120424208425106318ca5294810902108442209a418c6320c64294a5214a4294a529424090842102409024090210842408424084210842120424,0x21093fffffff18c6318c6390e4390e4390e432c8b2296452c8b22ca52948a5294a529643294a52fe5f916452c88319085290a5294a521084090240902409021,0x2108421210821084b2286318ca52949ff90210fc42209a418c6320c64294a5214a4294a52942120464090841902409024090210842408424084212842108481,0x3e4791e4210c420c64214a4294a52942421064090240902409021090210842108481090821094418c63294a52042408421108441294418c63294a52942409023,0x44110e3f8c831101f034820101a380e30040127c040040100000090241848120480200802009123def798c42108431886798842194a211bf21164211a4213e4,0x8326c8521084210842902020884014ad27c8420c8721484224842108420081293bfeffbfeffff01405294a50001fcf47a07c7f00c1f07cbf2fffdeef5defca3,0xa5916459164594a52908441348318c6320c6327f3fc9042fe49fc8fe318c832042419064193e4485214902211061187e1f84811904421085295a46108420484,0x7f1ebe3fe47f2fca5f97e52fca5f97e5fffffffffffffbdf94651ffe3f94bf3fcff81ca5294a52946318c6318ca32c87219e4390c72916522c87219645914b2,0x8d791f083e1f3188631084210c4310c4312e637cc6590c9b93e6b99e6798863104421085295a4f9084190e429084c90842108429025243bfec3e5294a5294bf,0x2109021090210842108481090f8fe3fffb7f03fcf88e2388e2388fe38bc7f1c44f1fc7f18c6316885810b02ffc42c4451c444258a22109bfffc9f691edfbd4d,0x8421021204247bdef31884218cf310840294422fe427c9f23c802108624484210cd21042209a418c6320c64294a5214a4294a52942409084210240902409021,0x810906318ca5294810902108464190a4290842102120424108825106318ca5294a5294a508481190240902409021084210842108481090422096419064290a4,0x810848108421084240848bc7f1fffd7f843f0c4711c4711c47f1c2e3f8e2298fe3f8c6318ac42c085817fe2c46388884b144a5294a509024090240842108421,0x3e42448f7908433cc4210ca2109f2109f27c8f23c84218848908f79886210d5611821104d20c6319063214a5290a5214a5294a12048421081204812048108421,0x1f083e1f21084310c4310c4510caf93e6f99e67988631082109aa513ea57e0a7bd4a254d5310c6fb2a67bde621086f93e4791e4210c47bcc43108632c8a21086,0x3e637c8a2288f210842194457c8210bf087e188e2388fe38c47f1fc7f18c631c295857feac46388fd91c085817fe2162228e22212851508511084227d44229e4,0x2388fe38c47f1fc7f18c631c295857feac46388fff1c085817fe2162228e222128515084f841f0f98862188627cdf33ccf310c627d4afc14f7a944318c6218df,0x810843f2288521484210811054a2294415054294a5294a5294210844108421084211042108421084210842210842f8942a2954294a50842108421fc21f86238,0xa52946318ca32c8721ca45948b21c8652c8a5916459164594a5297e1ffc3e5294a318c639487229645294a5284812048120421084210902127d4af94a529021,0x20084000800008020000010842008401084210002100105294bf1fc7f2fca52fca5f97e5fffffffe1dec3e5294a3ffc7f297ffef7e519723fffe3f94bffc21f,0x3e208421087e21104c20c631906321585610452172328c68220842108822088220810842408481084210842442097100490286c18062000a028000000a5014a0,0xc63194a318c66fcc63194a319ad318e6f99e6798c631954fd0a5294a5294a50fc3f107e1f87e1f8421084210842108421f87e11084217d4215042a14a52843f,0x1ef798c6308c6318c6318c6318c6318cf318c6318c6318c6fa8c631bed318c6398c6f98c6798c6798c6318c631a2255b567bdef7bcc6318c2118c2318c6219e6,0x3e40908471021084210842108424f8424093e1f90a5711c4f91c429004090842112421424f8880210840289f27c9f2148521084090844908122adab3def7bdef,0x3f1fc63172a315ae318c5ef7bcc62108633cc42100a5108bf909a27c8f20084218912108627c8457fff294a5294a5295ce23944f91c4290a40fc9f513e4f93e4,0x85293ea2115f27ffffffe6218c6218c6328c6318c62189f69884310c4310c4ad6a4a9886a9aa6a9aa6a9aa631bff8a884fc631fc6318c63152a315fe31fc7f1,0xc937de67fcc4f9be62448423def798c421084318867988421bea211bf2116427c9f23c8f2109f3104451184210812108326c84294a428084210842108429100,0xc6211e6018c0528c66fcc6fa4da37ccf000c007cc6108446fda46ffff27da47b7effb48d791fffbffffb4c6218cd2248423486218862188931be632c864a49f,0x3f1f8011001ce8c62bc7f1fffd7ffffffc2e3888b11c4711fc70b8fe388de3f8fe318c62b10a221085810b02ffc588c711109628c4c6319ef7bcc6319464a4c6,0x3e0f800000000003e0a001f0025200000000120001f5000007c0a0000007c1400000f83e0004200000000000007ff8889100131fc7f1046201454a8c57f8c4f1,0x4000000a800200800294a501405035f07f46034c6028c607cc601cc603c0607c1f37cdf37cdf000c637c063240601806000003180601be631800ffc00003e0,0x14c032a0ab2aca800cad595ab120483e948000300c0000003180630195024c0f83e0f8000003e0ffc00900000481f000000000000000f8140f83e007c1f20080,0x13ffffff4800907fe057c000001af83faf83ff07fffffc0002400f83ff0001f07fffffffff8009fffffffc00fffff02520000000420084002731806318c63000,0x1084210840421084210842108421084284210210842fb0426318c10842294a5294a5294a529508421084210842108420210842108421084210842142108018c0,0x2b5ad6a631be6318c6318c6354d5ad6b5556b56d6b5f9eb5ad7ffad6b57d6b57d6b5ad6a6ad5df73bff639cc6318effdc5294a5294a5294a52a1084210843908,0x1f2fcbfff7bbff7bf29c42108423d194150540300d00802068e03d040101084501400000000200802008020080000000002bff53def7bdef7bdf5ad6aaad6b5,0xe27b5ed7bc427bd427c0ef39ea2a8ab510ab510aa2a8aafa8be6f9ae231842318e6399e6798d5a9bbcff7b0ff7bfeffff01405294a5ff7e300000ff7fa0741f,0x2452c8b22c8b22ca5ffc8421085f6084c631821085f67d9f17c5ff9fe7384210842108421084210842842102421084210842108422b560842688e739ce210842,0x3fcffffe07394a5294a529ca7a7e87a7e85397f4fd0ffa7cf4ffcbff97f4fd0b22c8a5]) (hintWords 512 56 [0x249249250261308c3a231249249248e4724e271389c4e271389c4026930984c249249449249289249249208c40200f0803f1f8f0783c1a8e470391a8e06e37,0x1fe27123f1f954a6552994ca6532a94ca653299547e3f2014c80532994ca6402994ca6531f9007e3f200fc803f201309849249249249249249249249249249,0x248e8924924988c4611c8e4c2603018314532994cb8532994ca65c2e14ca63f1f96c7e3f2d96c7e5b2994ca65c2994ca6532e14ca63f1f96c7e5b1f8fcb63f,0x30100c0601e0f0783c1e0f0783c1e180d0403011b146935100d455341a0d068341a0d068c51a0d06824924924924924924924924924931188924924924c462,0x299fca6552994ca653201f8fa40200fc803f1f900a251281447e77200fca2512010312401f8fc803f3c1e06a793c0d47e772994ce0532a9bcdc5329954db8b,0x201648040201671c91481851a6047984aa8d301a0d08bc6a33188542a150a8542a171a6123224c2844463080841e0f0a6534114caa8129954a6552994cfe80,0x251289449249249248361b0f2793f6431e79552ab1eaa55298804020100804020101409f20100818e20100804020100809e2c96480592c9008059201648059,0xe53639c926c72371b8dc6e371b8dc6e371b8dc6f9157abd5eaf57a495e5b2d934984d261289492])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_1 := [[AM,FP,HB,JD,KY,MV],[FP,HB,JD,KL,KW,KY],[FP,HB,JD,KL,KW,MV],[FP,HB,JD,KL,KW],[A,FP,HB,JD,KL,KY],[AA,FP,HB,JD,KL,MV],[BS,FP,HB,JD,KL,MV],[BO,FP,HB,JD,KL,MD],[BO,CG,FP,JD,KL,KS],[FP,HB,JD,JF,KT,MV],[FP,HB,JD,KL,KX,MV],[BO,FP,HB,JD,KL,ME,MV],[BO,HB,JD,KL,ME,MV],[BT,FP,HB,JD,KL,MV],[BO,FP,FT,HB,JD,KL,MV],[FP,GA,HB,IO,KT,MV],[FP,HB,JD,KL,KT,MJ],[FP,GF,HB,JD,KL,KS],[CQ,FP,HB,IO,JD,MG,MV],[CQ,FP,HB,JD,KL,MD],[CQ,DG,FP,HB,IO,JD,MV],[FP,HB,JD,KL,LV,MV],[EU,FP,HB,JD,KL,KT,LW],[EU,FP,HB,JD,KL,LW,LX],[EU,FP,HB,JD,KL,LW],[FP,HB,JD,KL,KT,LW],[FP,HB,JD,KL,LW,LX],[FP,HB,JD,KL,LW],[EU,FP,GW,JD,KL,KT,MV],[EU,FP,HB,JD,KL,KT,MD],[EU,FP,GW,JD,KL,MG,MV],[EU,FP,HB,JD,KL,MD,MG],[EU,FP,HB,JD,KL,MD],[EU,FP,HB,JD,KL,KT,LE],[Z,FP,HB,JD,KL,MV],[FP,HC,JD,KL,KT,MV],[FP,GZ,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MI],[CX,FP,HB,JD,KL,MD],[CY,FP,HB,IO,KT,MV],[FD,FP,HB,JD,KL,LY,MV],[FP,HB,IU,JD,KL,KT,MV],[FP,HB,IO,JD,MB,MV],[FP,HB,IU,JD,KL,MB,MV],[FP,HB,JD,KL,LY,MV],[M,FP,HB,JD,KL,MV],[FF,FP,HB,JD,KL,MV],[FP,HB,JD,KL,MA,MV],[FD,FP,HB,JD,KL,MD,MV],[FD,FP,HB,JD,KL,MD],[FD,FP,FS,HB,JD,KL,MV],[FP,HB,JD,KL,LZ,MV],[FG,FP,HB,JD,KL,MV],[EX,FP,HB,IO,KT,MV],[FP,FU,HB,JD,KL,KS],[DC,FP,HB,JD,KL,MD],[DC,DG,FP,HB,IO,JD,MV],[DM,FP,HB,JD,KL,MV],[FJ,FP,HB,JD,KL,MD],[S,FP,HB,JD,KL,MD],[DG,FP,GW,HB,JD,KL,MV],[DG,FP,GW,JD,KL,MV],[CF,DG,FP,JD,KL,MV],[DG,FP,HB,JD,KL,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_1 : LevelN true n52_T 7 n52_d7_1 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 4119 (hintWords 32 102 [0x2a2a8aa2abea2b88c6108c6b9ae6398e6799e6356a6877ffefe1ff94a5294a52ffbfefffdfebbf2fca5f97e52fca5f97e5fffffffffffffbdf94e5efffdf94bf,0x1ed7b5f083e07ad442ad442a8aa2a8aa2abea2bb0c6630c65dcc9b98e6b99e6798d5a984c11c421084711ce73bde213dff13daf6bfe779cff156a2156a210aa2,0x5f10be7f9fffffffffffff1304c6318cffd82ffc5f633ea3b4ef6bd4fffdff3d45515455155f515cd731cd733ccf31ab5308425318c630ec69da77bd8c7bd4c,0x1d11396e8b18c67d9f67e07f9cff17c5f17c5fffc4c8b22789e3f8fe31ffe3f6084210842ffc4217c5f1444258a221085f17c5ff9fe738be2f885f17c5fffc4b,0xc6318c637cc6518df698dff9cc637fff318df798df798df31be63198c633ecfb3f087e10fbbeefbbeefffee4b22c645314c7f1fc63ffc58e739ce73bff73bff,0x3e6318df518c6318c6318c6ad6b5ad6b5ad6b5ad6b5ad6b5ad5b5ad6b5ad6b5ad6b5356b5ad6b5aabff53def7bdef7bde6f9bea37cdf37cdf318c6f98c6318c6,0x18632d264a4c9324cf33cc6ad4dfffffffefffdefffd94a5294a52fca5294bf1fc7f1fc7f1fc7ff97ff29645914b2296459164591652ffe5f52bff57ffffffff,0xc9324c933ccf3181ff80df31bff31bff49bff31bff319e0018003184ead59f6358c6318d6b5af631ff63daf6bfff7ffecad595ab18cab2a965595655f5630c6,0xc6ffffffffff4a74fffdfffbd2ffbfff7fffffffffffffffffffffffffffefffffffffffffffffffffffffffbfefffffffc4c6319ef7bcc6fffe64fcc637cc6,0xfc62004451fc7f1f9e31ffe31f8011000428c62c6319f67d9fffffffbbe2fb05f17c5fffc4c8b2378de3f8fe31ffe2c77dce739ce73bff70bff144425ba3f,0xc4310040180649002010060180000086013ff07fe018c6300c6094a5204a4094a52048120000004a430481f97c120481290012000120481204800003ff8fcd1,0x84310c431004218c9310c631a06000c6254d5310c4018040180600000218c031006300c6318824906318c6418c6406419208004901918063310c431086210c4,0x300c631806318c2018c2018c2018c20180f01802018c63180007fe00001400240000009000090240000009000090000902409000027d24200040420087c84,0x2108421084210842108421084210842107e4000240003e000000902409000090000902409000000000559560280a06b40fd8c6318c6318c0018060180601920,0x6000c030017b800000000018c030000000000000601806500060004001800018060000601800108426886318c6318ca5294a5294a5294a5084210842108421,0xc630006018df01806018c0301e601806018ca018cd018c7018df018cf300c0318c0318c6003ff003e0000000180030000018000000032800018060180600006,0xc668042680e739ce0108423800d035e0101e050010380e7308c23004231840308c23000201806b80c0100c001806000000180657fea03c0f03de07bcc6318c6,0x46118467985735cc735ccf33cc6318c2688e210040388e739de0101e0f800d0341f380e73184030042308c2308c230002b80c0100c001806018060000001806,0x601806480060004001800018060000601800b80170000000420f8000000000002008029200020008008020010202000a3b4ef6bd4fffdff39846,0x300c007c06000c00000001a00000c0300c030000300c00001f503400000000420f800000000080200fc00004010000100400300c005ee00000000006300c0,0x8337cdf312b5218cafe940781e07bc0f798c6318c631800300c6f80c0300c60180f300c0300c6500c6680c6380c6f80c679806018c6018c63000ad001a00000,0x18c630a5294a5294a542108421084210808421084210842142108fb0421084210842114a5289084210108421098cabdf39c98c6b98c635cc6328cd3288630846,0x8421064190640101f07d240080407c1f0000027c04108026018c630021000c030000001f380e742108021084010842100020010042000400004010000002008,0x1ef0092039ce7008400340d7800f00010380e7108420084210042108400080f03d200080003c0f0000003c0f108824906318c831901906480010191806319064,0xa5294a52c865294a5fcbf22c8a59294a501e0781ef03de651946d1b46001e079920300c033cc0780c0480c0799ef481ef481ef481ef380c603de6018c203de0,0x88214a4080313ffef7bde6318c6318df32be6337e632d46335a637ccf33cc6318c631ce73e8e318c6318c721c8721c8721c865916452c8a5914b21965294a45,0x61194a509427f9ff0394a5294a528c6318c631946590e4390e43948b29164390cb22c8a5914b22c8b22c8b294a52134a2294a56b18d214210948026c6517fe8,0x2388884b1444212bff6ffedfb7ef6fdea6bdaf6be1f7c3e637cc6f9be6f9be6f99e6fdcc6f98cbb993737cd733ccf318c6309a5114a52b7ff694a3ffc6517fe1,0x2388e2388fe385c571c44f1fc7f18c63159cf839f07ffcf88c71111d6789f07c7fff6fe07f9f11c4711c4711fc7178fe3889e3f8fe318c62d10b021605ff8b11,0x14a319ad318e6799e6318c631842109a218c6318c63294a5294a5294a5294210842108421084210842108421084210842108421084213e0f8fafebfc0ff3e238,0x1ef798c6318c6318c6318c6318c631cc6318c6318c6518c6698c6398cf318cf318c6318c6318c631a273d8f67bdef7bcc6318c6318c6318e6528c6319bf318c6,0x1af6bfff7ffe637cc6f9be6f9be6f99e6fa4c6f98cb4992937cc933ccf318c637fe64c6318aa318a9518aff18a63f8fe318c62a5462b5c63189ec7b3def7bdef,0x63280a0f8fe01800001f07c7d7f5ffe7f9f11c4711c4711fc70b8ae3889e3f8fe318c62b3c4e73e0e7c1fff3e231c444759e2239bed6fffffa7edfbdbf7fdaf,0x3e011d3f07ffffc3e00295faaabffa40048000483e000000483e037c0649ce03fc0318c6018c0318c6018c0318c60280bf000e000065180a0280a0f83e000000,0xf63d80a0281a380f6358d636ac63d8c005806018e631c0630000000c0328e7034e7018c6f81e0780e0158c03184049c00fa4000000087c10f83e907ffffc000,0x5280a50842108421080010040100401000000040148160ba40901c0000001004010040007e40ffca0003e000000f83e0f80000001200025003e09000000000,0xc0780c0300c6300c63180a3b4e0781e07bc0f798c6318c631800300c0300c030000000c035cc605cc601cc605cc603c0603c06018c6018c6018c051d6701405,0x421121238812008427dc40114427fe42048421084210242102439ce703c0f03de07bcc6318c6318c0018060180601800000060192031920318e0318e0319e0,0x1f0840afffe0f8140d681ffb88e27c9f2388020020080200a40007c04705c022be4fa49f493e927c0402484091c420840ffc240902409024011c4713e4f91c4,0x300c63240d4a4073a41f49c1003c0f0240211806308021015ff9c1f0281af83e700401004010000057c1f480e04800000022007e1f87e1f8400f8420083e1,0x28ed381a050210040e611846118460004059920300c030000]) (hintWords 512 56 [0x5daed76b75dadd76bb5e2f176a65badd78bc5daef2879c91fb27915d137299326128949225128944a24924924924924924a25124d84d269b0d86c251289249,0x42a150a852994ca6530100804020114c04532980804532980804532994ca60201008040229808a653010094c532980804b75badd74b75e2f178bc5e2dd78bb,0x3f2e8f2ba5d319349b4d3198a9b4da6934371b8dc6e371b8dc6e371b8dc6e372d96cf0782d9e162b13c2c563956022d0a8542a150a853f2150a85352157e8c,0x20100b2402ce5c80592016480592c90080402c96480ce20164b3962010080402c900805966164805920100b2592c900804020164805920167167d3ea3118a6,0x2a95502d36994ca65329b4948536934804020100804530114ca60201008a653010099a403f1008040201014040201f880d168a81a2d1ca900b25920164b240,0x72b947e3f1fa61303f1b8dc9c4e271389c92531e4b6c034a3333991c0e07069601a4d26960300d2c034b01806030e6330611f8fdaa391cb546e372994caa55,0x1f8fd303f2994caa5329900a6532994ca6532994ca6534c14ca65329a60a6532994d303f4c0fc7e3f4c3a07e3f1f8fc7e3f1f8fd303f4c261088472b947239,0x600fdd03f1f8fc7e3f1f8fd303f4c2607e981fa607e3f1fa61b43a241206e372994ca6d32994ca6532994d30981fa607e3f1fa61ce8c7439c7e3f1f8fc7e3f,0x46154aa5548aa1f055341a0d068341a0d06038180e03830180c038381c0c0f71c3d8c060301a0c0f630180c06130a407460])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_2 := [[DG,GW,JD,KL,MG,MV],[CF,DG,JD,KL,MG,MV],[DG,HB,JD,KL,MD,MG],[B,DG,HB,JD,KL,MG],[CF,FP,GR,JD,KL,MV],[FP,GR,HB,JD,KL,MD],[DJ,HB,JD,KL,MG,MV],[AM,FP,HB,JD,MG,MO,MV],[FP,HB,JA,JD,KL,MG,MV],[FP,HB,JD,KL,MD,MO],[FQ,HB,JD,KL,MG,MV],[FP,HB,IR,JD,KL,MG,MV],[FP,HB,JD,KL,LE,MG],[X,AM,FP,HB,JD,MG,MV],[X,FP,HB,IX,JD,KL,MV],[X,FP,HB,JD,KL,MD],[CC,FP,GW,JD,KL,MV],[CC,FP,HB,JD,KL,MD],[FP,GW,HB,JD,KL,KS,MV],[FP,GW,IX,JD,KL,KT,MV],[FP,GW,JD,KL,KT,MD],[B,FP,GW,JD,KL,KT],[FP,GW,IO,JD,KT,MV],[AM,FP,GW,JD,KT,MV],[FP,GW,IQ,JD,KL,MV],[AE,FP,GW,JD,KL,MV],[FP,GW,JD,KL,KS,MV],[AH,FP,GW,JD,KL,MV],[CF,FP,IX,JD,KL,KT,MV],[CF,FP,JD,KL,KT,MD],[B,CF,FP,JD,KL,KT],[CF,FP,IO,JD,KT,MV],[AM,CF,FP,JD,KT,MV],[CF,FP,JD,KL,KS,MV],[AH,CF,FP,JD,KL,MV],[FP,HB,IO,IX,KT,MV],[FP,HB,IO,JD,KT,MD],[AM,FP,HB,JD,KT,MD],[FP,HB,IQ,JD,KL,MD],[AE,FP,HB,JD,KL,MD],[FP,HB,IX,JD,KL,KT,MD],[FP,HB,JD,KF,KL,MD],[AG,FP,HB,JD,KL,MD],[FP,HB,JD,KL,KS,MD],[FT,HB,JD,KL,MG,MV],[AH,FP,HB,JD,KL,MD],[FP,HB,JD,KL,MD,MF],[R,FP,HB,JD,KL,MD],[FP,GX,JD,KL,KT,MV],[FO,FP,HB,JD,KL,MD],[DL,FP,HB,JD,KL,MD],[FP,GK,HB,JD,KL,MD],[BX,FP,HB,IO,KL,MG,MV],[BX,FP,HB,IO,MG,MV],[BX,FP,HB,JD,KL,MD],[CF,FP,GW,JD,KL,MV],[FP,GW,HB,IO,JD,MG,MV],[AM,FP,GW,HB,JD,MG,MV],[FP,GW,HB,IX,JD,KL,MV],[FP,GW,HB,JD,KL,MD,MV],[FP,GW,HB,JD,KL,MD],[FP,GW,IO,JD,MG,MV],[AM,FP,GW,JD,MG,MV],[FP,GW,IX,JD,KL,MG,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_2 : LevelN true n52_T 7 n52_d7_2 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 4385 (hintWords 32 102 [0xe039fe0f802101c0700000008220884210441100010044000840108e739c400081f03402003e0068e039c4411042108822088027c9f20920390e40100421084,0xe73ac00588421016b009621000239ce7000000340d040e039c4200042108421084210002f892048120380e0000001004000840108e739c400081f034000001a,0x3e0fd1c200840a02800000000401004010000008001001084210842100020484200040800100000034701ce210002108421080010960380e0000001004012c47,0x8120480200842108ab36c06814084010b1ac6b1ac6b1800b18c20384203ac203ac20380f03c0200856018060180600000038c011840301c0301946500c0301f,0x8400401fffffef7ffefc1f017e507c1f003ffeff5f07c1fff7ffffff23804200847ffce200040f81a000000d1c073fc9f207e40089f27c9f200812048101002,0x1a6398df37ce639ce7798df37fe66b5ad3fce739cc6ffcdf37cdf37cdf318c6f9be6318c6318c6318c631bff3085f68be76ffed28005a7ff4ffc24113ff003e1,0x3fffb4a00169ffd29410a94fd00015c0100402100423d0f4100140340d00000068e03d0340d041000540d034080140240910000080070500000001051a637cdf,0x3ff003a007fa0d03bfff7fd10aa617c4d11c5410a87a1e821085f17dbf6d3e739e82a9a9530a86a1a86a1a86a1a82b8be6f9a8639be6f98c631842fb454f9e87,0xdf68842b3442318f6158f615be27d9e215842b18c2b244637fe7f9dadffc4242129227ed108400080010000077bfff7bfefffdeffbfa53ffef7ffef4a5e801f,0x191806319064190641900400401004010000027c04104810902120c2410080090612002408087b1edf6fdb6f9ce7b1ac6b1ac6b1ac6b24c9358c7324c9318c6,0x84218c4491c0212a0228ed381a050210040ff37cdf37cdf000c0300c0300c00000037c06308c6008c6008c6008c60080603c06018df300c0300c018c6307c19,0x73801f03480000400248001c030001f1004009004f8000000000100006084fffff27fee7108e7108121084213e4f91c4011ce211ce210842048427c9f23880,0x12007c4248042480e739ce0108423800d03520100404801a380e7108421004210840108421000202409480401012001c07000000080210040008400080000000,0x6018c0300c6318c1f07fe001c000000007c1f07c1f380421000200120068e039c40108401084210002480020000701c0000002009201084039ce76801f10842,0x3400641906400c83e3f8f20fe7a0f800307c1fd001a000000001f07fffffc1fef7e018c63ffc7f003e7f83ff00320c80e00640318c6300c630646318c63183e3,0x1f680401080211c1f4880010840f80404800afffe0f8320ce419fabe4fa49f493e920840711c4f93e4710040908e2101f07c1f07c00001240240427c04ff41d,0xdf814d234004901af83ff7388e7102423884f93e471004027e04a524024040241f00000238043fcff06419064e03fc5f17fffffc4007c1f07c1f07c000001f,0x700000000000000210040020f83e3fffb71f39cf816058c6318160584fff7c1cf84dd37c085848858108e2c7c421085810842c084248842109bfffd24fb524,0x42480e739ce0108423800d03520100404801a380e701806480c0100c0018060000011846100c6108c0118461000630006100000000039c00601a00002000007,0x4812ffffff83e7f83ff003fffffff9001f0084000000068e039d200080007c1f00000103e21005f17c4007fe007d80f88406318c6000cf801ff885f31920,0x3fd0774007c1f0000007c1fd001a00000003bfeffe0fffa0e801ff801ffffff077a039cff003ffef7e7f83ff003e0f800001fff383ff07ce704812f800700000,0x5f17e3f8fd8210842108421444248a3f10842f88426318c01d2003180530000001af83e7018c031920024000180600000156a2ad440a8840154551001530015,0x1f07ca001c0039ce7383e7f836706c07fffff01fff983ff07c1ffffff01405980070000000005014050158c6318c630ff39ce7645913c4f14c53117c5f17c5f,0x35d800e73f7ffebc007bdf001ff0003e0fbc0703c1001ce739c07f9fe7040e7fffff800ff3fe00ffc1f07fffffc0f03e00780e0780000000f03c0f03cff07e60,0x1c270002300423384003c0f03c0f00000480c0480c003c0f7be008760007c1f7820078200ff7fd803fdff600f801d03c0f801e0d01e00000003c0ffffff803fd,0x4210842108400080f03c0f03c000000f03da0109a033ce0108e01092200806118021180202406028ed381a050210040ef7a40d4a4073a41f49c02101c2709c2,0x1602c0901c16380c0480c0000000381678040008406800200000000073800b035e001800100090000701c0000840300020000000000000e739c0d03410380e7,0x1374dec73d93ffdec2159a2159a2358e2b684fb3c42b0ac6b1ac2b1842b2446b1ec7b28e7034e7008560340a040e03d9e0801e0381d675ad6b58c0158d6101c0,0x12039da93800d6814d781a0781200420081ea6154c23004231840308c230002018c03192030120300060180000006018f63dbedfb6da39cf615856b5ad615856,0x4f1084211846108461084248846108021016211ce73880010160580000034701ce21084210002108421080010160588020002b000e03800000040118c669da7,0xc21184611846119e61244630846324c931cc733ccf318c631ce73b5ad69e0739ce210842108421084b5a6e739ce9ba6e210849108426884611c4211c421404f,0x1ef7bdef318c6318c6318c6318c6318c6318c6318c6498c7318c7318cf318cf318c6318c6318c63184911c421084711ce73bde213dea13daf6be0779ce630846,0xc633cc633cc6318c6318c6318c6108824906318c6418c6407c19208004901918063190641908321064190640101f025240080400c030000020c0439ce77bdef,0xc0300c000000300c63080d4a4074a41f49c1003c0f0240249806308094814d6a9ef7bdef7bdef318c6318c6318c6318c6fb4c6318c6318c6318c6498c7318df,0x1f07c1fffbff6358d6358d6319ef798ca10acd10ac7b0adfb0ac6319ef7c0df358df33ccf318c630ac632446329ad501a0502100420669946f9b460020069920,0x252fcbff97ff297e5294a5f94a5294a5ffca5f97ff2fca5f94bff97e52fcbf2fffffffff4fd3f4fd3e5953f2fca9294bf294a52fca5297e92fca42a4a5285bf6,0x3e10fe1ffc1f07c3efffdfffffff37cdf37ccf318df318c6318c6318c6318dff994637da637ce637fe637c46318df318df318dfffffffffffffe9fa7e9fa7e5f,0x294a7e9fa4a5ffd00505294a528007fe0f83e09024aa7e9fffd54fffffa385410a94a5282a0a810842108421084210fc210883f087e10fc41f883f087e208421,0x1001292241f07c00ef7ffef7ffeffbfefc00ffc00effbfeffff003a0077e0f83e0f83fdfd29dfffbdfffbffffffffffffd29da7e9fa7ff20025ffc81f04a94,0x1c610ac177c4ef89c2709c2709ce1085673842158df105c11384e139ef10849324c4489ce108ce37fffffd4affc42709c2709c2700020bbe007c4e1080017c01,0x1c6159c6159c6159c6159c6159c6158c6159c2159d6159d6159c27d9e215842b24c9358c9324c9308ce338c230ac6338463084ab36ca6fdbf5355ffb9c610ace,0x35f003ff39cfdfffbf003e701ce0ffce707c1f380e007cff01e87a1ce03829a39ff4fd0fffffe0f8294a5280f83e7f80000001f07c1f07d566dbedfaadfd7ff6,0xfb400fb407000e010000000073800d0340001c140000210020053e0000000001a06be0fff5f07c1f06800f83fdff75fefc00e83e0feb400000007c1ffffff]) (hintWords 512 56 [0x42a1736fa2010108841e0f0783c1e12498492666898492492492fa2492492492492492497c924928420100803c1e0f0783c1e2492492353e1f0f8380e0e070,0x7fc02019dcf131f84a253fa019c26230984a24bf09249423e54d9d7e3f3385b2d96cb67e7e3f0804042210788542a150a8542e6f348542a150a8542a150a85,0x271389c4e3113098627bbdd3a9d2713872391c1389c4e1c1389c4e271c0e070270e07f028140a043f1f8fc7e3f42a150a8542a150a401e406039e531f9fefc,0x3840ce070818fce03f1f9c1ee381f8fc7e701fc12090482412090482412084e271389c4e274109ce538394e0e5381c1caf772b949c4e271389d034ea749c9d,0x49129244a24928c44d2698892492512872395426cc29b4d8e47292540e46e391ba486e391c8dc6e371c8dc72371baed76bb5daed76bb5daed76bb5daedb070,0x1c8e534394d0e472394d26934394d0e534391c8e512611c8e534394d0e472391ba686e394d0e53439830080402010080402010080479544189a6224924944a,0x8cc6110884426935a163a688d164d0e62a8844269348844680d269349a8d39f46230d28c381c1f6fb7dbed184c312753b9ecd274c44c26189189d4e8e51261,0x1e0f0fc8b349a517a3d09a4d28542a150a8542a150a8542a310a8542a1534394d26873a363a6934c78d268728844221109a8c68a309a4422110884d2211118,0x4ea753a4924a75ec4e2712492464ea753a9d1c8e74f031c8e473a61cbf1349ad20e5349a4d269349a4d0e4c04e27101f840206948cfcd20f0783c1e0f0783c,0x4ea749c4ed540d1261d4c0d349ad20e5349a4d1389c38271389c4e80c075101d3c060303818f0783c7fbf34cff7e1188c3c1e0f09c4ed440df89d4ee949249,0x103d60e099ab81930986281a753ba54e9389c4e27188984c313ddeef7])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_3 := [[FP,GW,IX,JD,KL,MV],[H,FP,GW,JD,KL,MV],[FP,GW,JD,KL,MD,MG],[FP,GW,JD,KL,MD,MV],[FP,GW,JD,KL,MD],[B,FP,GW,JD,KL,MG],[L,FP,GW,JD,KL,MV],[FP,HB,JC,JD,KL,MG,MV],[FP,HB,JD,KL,MD,MR],[FP,HB,JD,KL,MG,MP],[FP,HB,IZ,JD,KL,MG,MV],[FP,HB,JD,KL,MG,MJ],[F,FP,HB,IX,JD,KL,MV],[F,FP,HB,JD,KL,MD],[CF,FP,HB,IO,JD,MG,MV],[AM,CF,FP,HB,JD,MG,MV],[CF,FP,HB,JD,KL,MD],[CF,FP,IO,JD,MG,MV],[AM,CF,FP,JD,MG,MV],[CF,FP,IX,JD,KL,MG,MV],[CF,FP,JD,KL,MD,MG],[CF,FP,JD,KL,MD,MV],[CF,FP,JD,KL,MD],[B,CF,FP,JD,KL,MG],[L,CF,FP,JD,KL,MV],[HB,IK,JD,KL,MG,MV],[BP,HB,JD,KL,MG,MV],[FP,HA,HB,JD,KL,MD],[CG,FP,HB,JD,KL,MD],[FP,HB,IO,JD,KL,MD],[FP,HB,IO,JD,JO,MG,MV],[BD,FP,HB,IO,JD,MG,MV],[FP,HB,IO,IX,MG,MV],[FP,HB,IO,JD,MD,MG],[FP,HB,IO,JD,MD],[AM,FP,HB,JD,MD,MG],[AM,FP,HB,JD,MD],[FP,HB,IX,JD,KL,MD,MG],[FP,HB,IX,JD,KL,MD],[FP,HC,JD,KL,MG,MV],[FP,GZ,JD,KL,MG,MV],[FP,HB,JD,KL,MG,MI],[H,FP,HB,JD,KL,MD],[FP,HB,JD,KJ,KL,MD,MV],[FP,HB,JD,KJ,KL,MD],[FP,HB,IY,JD,KL,MG,MV],[FP,HB,JD,KL,MG,MH],[J,FP,HB,JD,KL,MD],[FP,HB,JD,KK,KL,MD],[L,FP,HB,JD,KL,MD],[FP,HB,JD,KL,MD,ME],[DF,FP,HB,JD,KL,MD],[FP,GU,HB,JD,KL,MD],[FP,HB,JD,KL,MD,MQ],[G,FP,HB,JD,KL,MD],[CD,FP,HB,JD,KL,MD],[FP,HB,IV,JD,KL,MD],[I,FP,HB,JD,KL,MD],[FP,HB,JD,KI,KL,MD],[K,FP,HB,JD,KL,MD],[FP,HD,JD,KL,MG,MV],[FP,GX,JD,KL,MG,MV],[L,FT,HB,JD,KL,MV],[L,FP,HD,JD,KL,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_3 : LevelN true n52_T 7 n52_d7_3 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 4312 (hintWords 32 102 [0x1ffb44200842008403881f100421244051da70340a383fa07cff3a80d02940febe038840709c2709c27380e0082e0380207c1f07c1f48009001200240007c1f,0x201c4739cff0080207c00681a0d1c073fc42108421084210800109200240901c07000000080239ce70340d068e039c4210842108400081f07c1f07c000001f,0x3493a7e9f89ce10842534e76b4e7534ed69d4d6b5ad535ad6b54d3fffff9dce109ce1082e139c2709c2709c24a5ad4a54d4a5a94b4ea49d2a4a84e7084d11c42,0x21092201c40100401001f0034701ce2108421084000849000e0380000004017c4d11ce73b40068842124004a8ed3a9ad51ffad7cee1384e1384e138496a547,0xc007da00000039c00f81a000000f8280000000fc1f00020000000000739ce0681a0d1c0738842108421080010120480e0380000004017da2108403881f00002,0x3f08002087e1f87e000401004410002008000003e0099a6398c0300e639ce7780c0303e00340d068e039fe637fe6f9be6f9be0018c6000c0300c030000003e0,0xd4300140180612400300c000000300c007da0000003d000f81a000000f828000000a7c00a00000000000802103ed108fff9c400081f034000001a380e7f87e1,0x2c201ec207c0f03c0207c42b2440000ff001a70001f0000407da000000003e20000600840fb4423d0f4388020500d03402003e0068e03d0d435046300c0150d4,0x3fff9e5f97c1207ff294be0903ff97e5ffc81204bf2fca92fc81f04a5fa4bf200240048f63d80d0341a380f6358d6358d6300160180601806000000180668847,0xc6318c6f9be6308c6f88c6f88c6f88c6f88c6fbcc6f98df318df318dfef7ffeffbfe83e0ff7ff003bdf83e0ff7fdff7fd003e007c00fc8fdfffbfef7fffffff,0x1f38000380e739ce001f473824091fe00000004812fcbf23ffff9001297e5f94800928ed3a9ad51fffffce6f88c6f88c6f88c6f88c6f88c6f88c6318c6318c6,0x1f0340001c070000000000003e010802003fa06be0fff5f07c1f0000007c1fd68000001dff7faff7a007fe007ffffff4007ce73fc00fffbdf9c07383ff39c1f,0xc6108c21184611846118c63184d11c420080711ce73fc020081f001a06834701ce2480060180601800003e2108461184611840018c001800fb4000000001ce0,0xed3a9ad51ffad7ce9324c7324c9324c2308c2308c2308c6318c21094d3fdbf39da769d4d6fdbf535ad6b4fffffe74a4c64fcc64a4c9498e6499264984231842,0x2208800000a2288a22888008c4008fda2108020000002440108420004000000d1c073892007c1f0000010842f8be2003ff003ff13447f9fed003ff003ff10bea,0x210842108802103e217e9fa0800a03ff02be000000d7c1fa0020f880000800f8280000010d021a082000a81a06810029f08002a1fff383e06834701ce088220,0x2d013ecf10ac21594669ac651946f98ca3184615be231849118c210842ffc42fd3f415054294a5294a5294a52942108421084410842108421084211042108421,0x3e6f98c6318c6318c6318c631bff3184637da637ce637fe637e0637de637cc6f98c6f98c6faacdb7dbf55a10fc2c6159a6b1ac6b1ac6b18c2b3442b1ec2b7ec2,0x20f7fcfff9def57cf66fcf67bdff3fe16fd8f6fdbf63dbff7fdf6358563585683f4f3d9efffdef7bdef3d8cf4fccfb3f4f535aa535aa84210843ed31be6f9be6,0x3ffffffda7e9ffca54a4a54ffe9ffd3f4f8014ffe809025494a9490012003ff003e0f8000000000000000240f80120029207ce00000000005043e7b7fe7b3e0f,0x3e0ffffff9e0003c0f0000003c0f03c0f380e707fe7383e0f94a039ce739c0701ce701c07fffff3fce007cfffcbe0903fffffe0280a7980000000501405017ff,0x3bfff5e003df07c207f9ffffc3ff87feffbfe7ffcf07fdef7bde77fdff7fde7f9fe7780e0783e7f801f07ce7380e039ce739f473fcfff9c0707cffffffffffe0,0x1f087ff0fbdff83f4f7bdefd3f4f87ff0ffffffffeffe9ffffde0d01e0f801f07ffaff740d03faff7fdff7e007610001e078000001e07eb5f0681fffffff9ce7,0x40709c2709c270002338403004203c0f03c0f4800900120301203000f03c0d3800700800001a0000e703c000340d01c07003e01001f008c00080000000001f0,0x1f68847ffce200040f81a000000d1c073fc3f087e1000410fc3f0fc000802008820004010000007c0151da7035ad028e0fe81f3fcef035ad0294707f5f01ce2,0x421084210800101e07892003c0f0000003c0f1004207da211e87a0800a01a0680000034701e82a0a8110002a5294a0800a03e0f892007c1f0000007c1f10042,0xe710842108421000203c0f03c0f0000003c0f68847108071081f103e2108c0f98421012203c02103ed108e739c400080d035e003c00068e039c42108421001f,0x2ceb25a951ec749ec7b18e939ac9fff5673ac211ec7b7cedfa9a73fecdf9ce7b37ff6b4e710bedfabe77e9e7759d6308c24b52a4a4e93992639ce70340d068e0,0x1028007da000000000f4003e068000000a50028000000f8014000000000039ecd3d9473d9a73d842b7dbf55b4739ecfb68ef39eceb3ad6b5ac6b0ac6b0ace,0x2059a211c56f81e078040f8856303e6158404880200840fb4423d0f4388020500d034000001a380f4150541080015294a50400500902449000e0a0000,0xe7b1cf6fb7eab40e73d9f681de73d9566dad6b58d6158d615a16fd94d6aac73d8f631d273595ffaaca558f63d80d0341a380f615856b5ad6100160240901c16,0xc03240007c00f992031ce7381a06820701ce210842108420004048120380e0000001004d108e2100e210200781e0103e2108c0f98421012201cf669eca38acd,0xc63a520fa4e0801e078120124c0318404a40631be9381203a5ad6b5e0481e0f800d6814d06be0febe931840303e9124c6698cd37cda3001f4a409018df698c0,0xc631ec2b7ec2b404fb3c42b0856519a6b194651be6328c611856f88c6f89223194d6a8106814a04200840c6698ca368da30010598c9018c0300c000000300c6,0x3e6f9ccd6b5af31be6ffccd6b5b0ffe1ff98df37cc6698df37cdf37cc631be6f98c6318c6318c6318c631bff32acdb7e0dfa956843f0b18c2b34c6358d6358d6,0x20637de637cc6f98c6f98c6fb6cdb7dadffdb6fffffb34c631856358d6358d6699a6b194651be6318c6318c7b0adfb0adf13ecf10ac2158c615922318c237cc6,0x20f7c0ca128ca1294a7a9af53d4f7bdef4a8cf4a8cf53d4f535aa535aa84210841a631be637cdf37cdf318c6318c6318c6318c637fe6308c6f9cc637fff318df,0x1ad6c1bfffff07be106bdad7a9ea7bdef7a9ea7bdef3b5ad834ed535a2699a6689a67a5a9699ea6b54f7b5ad7bdf083e107bde75295f51d4d6b55f6b54afffff,0x2c639ec939ac739ecd39d4739cf6fb7eab40e73d9f681de73d9566dad6b58d6158d615a16fd94d6aac73d8f631d273595ffaaca559ad6b5af7bded6be107c20d,0x3e1000410fc3f0fc000802008820004010000007c0169ce739edf6fdb6f9ce7b36cdb5bf6b1edfb7ecd6b5b639ecaffff6faacd39ce7b7cefb3ce7b0ac6b1ac2,0x47a1e8710040a01a06804007c00d1c07a0a82a044200802a5294a0800a01204892001c1400000008141004207da211fff38800103e0680000034701cff0fc21,0x11044110000004411fb442100400000010849100e739c0b02c10380e710842108421000202c0b01c0700000008025884200800000021004202c401004207da2,0x3ffe707c0d040e039e2288a2288a2000811]) (hintWords 512 56 [0x200f0783c1e0f0783cd86b90a8542a150a8542ec080841e0f35f0381ebf57aa81e6606f78f40e07acd71389c4e271389dad81c0f53037bbdc9c4e271389c4e,0x24e949249249249249249249249249249249248e473b3638e47239248e473a41ca2110391c8e472391c8e510881cec75eff1e6ca066ad96c480841e1a88040,0x261889249249274a4924924c44c261888c492492493b583224c2a81c8e748391c8e473b445c4b668542a150a8542a150a8542a150a8542a150a85da47c9249,0xdc100804020100804020102449f201008040201035cbb5daed76bb5daef5c402010176bb5daef6db52010080408348641062041b6fafdb902063c266da0c4c,0x30210c2891cc4509ba30a24c284422197e865f9a50c86432310db95faff426934afd0c8642a150a8542a150a8542a150a8c42a150a8542a160301809aa03b8,0xdd6631a6934ef0d28930ed76639d569c729a1ca68729a4d268729a1ca6873bc34a24c29a1ca687239d4e98729a1ca68729a1c8e473bb928e472391ce890839,0x34ef0d28c466df59c2e09a4d28c939a57e695fa317e8c46231184c34930c5b6da6af509d4ea75188c46188984c312753bc034afcd3bfdf68cd26934eef7a69,0xe4a30d269349fb91c77dbedf6fb7df178c6a35714803c7dbedf6fb42210804042101f6fb461a789c3356b7884e271389c4e2770c8040200f0783c1e0f0783c,0x42a150a6a42afd188542a150a8542c06027ee149e03bf809a8fc8c42a150a85e670517bedca150a8542a150a8542a150b0180c04d501dc72d188c34a30d3ca,0x1008040e3f2207c720100803c1e0f0783c1e0f1f6fb93c9cfcfb7dbed80c093bedf6fb7dbecfd273f735187e3f1f8fc7e42a150a85])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_4 := [[L,FP,GX,JD,KL,MV],[R,FP,HB,JD,KL,KS],[AH,FP,HB,JD,KL,LK],[EB,FP,HB,JD,KL,KT],[DG,FP,HB,JD,KL,LE],[DG,EB,FP,HB,JD,KL],[DF,FO,FP,HB,JD,KL],[CG,DF,FP,HB,JD,KL],[DL,FP,FS,HB,JD,KL],[BX,DG,FP,HB,IO,KL,MV],[BX,DG,FP,HB,IO,MV],[DG,FP,HB,IO,JD,JO,MV],[CW,DG,FP,HB,IO,JD,MV],[BD,DG,FP,HB,IO,JD,MV],[FP,HB,IL,JD,KL,KS],[FO,HB,JD,KL,KT,ME],[FO,FP,HB,JD,KL,ME],[FO,HB,JD,KL,KS,ME],[FO,HB,JD,KL,ME],[T,FO,HB,JD,KL,KS],[AB,FP,HB,JD,KL,MV],[FP,HB,JD,KL,LT,MV],[FP,HB,JD,KL,MC,MV],[FP,HB,JD,KL,LB,MV],[FP,HB,JD,KL,KT,LG],[FP,HB,JD,KL,LU,MV],[DW,FP,HB,JD,KL,KT],[FP,HB,JD,KL,KT,LC],[BX,FP,HB,IO,JO,KT,MV],[BD,BX,FP,IO,KT,MV],[CH,FP,HB,JD,KL,MV],[FN,FP,HB,JD,KL,KS,MV],[DJ,FP,HB,IO,JD,KT,MV],[FP,HB,JD,KL,LE,MO],[AH,FP,HB,JD,KL,ML],[EV,FP,HB,JD,KL,KT,MV],[FP,FQ,HB,IO,JD,KT,MV],[FP,HB,IO,IR,KT,MV],[FP,HB,JD,KL,KS,LE],[AH,FP,HB,JD,KL,LE],[CC,FP,HB,JD,KL,LE],[FP,HB,IO,JD,KT,LE],[AM,FP,HB,JD,KT,LE],[FP,HB,IQ,JD,KL,LE],[AE,FP,HB,JD,KL,LE],[FP,HB,JD,KL,KZ,MV],[FP,HB,JD,KL,LS,MV],[EH,FP,HB,JD,KL,KS],[CG,FP,HB,JD,KL,ME],[Y,CG,FP,JD,KL,KS],[FP,HB,JD,KL,KU,MV],[FP,HB,IO,JD,LV,MV],[FP,HB,IO,JD,KU,MV],[FP,FX,HB,IO,JD,KT,MV],[DK,FP,HB,IO,JD,KT,MV],[FP,FR,HB,IO,JD,KT,MV],[FP,GV,JD,KL,KT,MV],[CE,FP,JD,KL,KT,MV],[FK,FP,HB,JD,KL,KS],[FP,HB,HG,JD,KL,KS],[FP,GV,HB,JD,KL,KS,MV],[FP,GV,JD,KL,KS,MV],[CE,FP,JD,KL,KS,MV],[FP,GV,HB,JD,KL,ME,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_4 : LevelN true n52_T 7 n52_d7_4 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 4124 (hintWords 32 102 [0xc030000000c037d26318c633cc0018c6a9aa6318c639ce70340d040e039c421084210840008090240701c000000200bed1084201c40800001004212440,0x32431886ffcc039c000000081c0738051044511440010000002208800000220888111080210842000428c44288040880e700000001ef03de031806318c6000c0,0x3e6f9be6f9886310c625ee4fdc9fb921725ee4254952104210c8318c841085920f2318c66210c42188621886228861088330cdf37cc4318843184a20c631e739,0xc937e10fc3e6218862189f37cdf37cc43189f52beaffd4431886ffcdf513ea24144fa884310c4208423188a5115f6ffedfabf087e1f310c4310c4310c4f9be6,0x1445114451086210ca31be6fc0df31be637cc6f98df21bea3100f781ef318c630006018060000001806318c679800318c6318c6318c902400000060181f3241f,0x92ffe529021004211fc7510020b52d4b0014b8c5408822000000882205c5608a4090000002411045605ac0b5821084210f93e4f93e4318c6318c621bff31144,0x10fffff97e5ffca5f94a5294a5294bff97e1ffce1f84ff2ffe52fca5f97e52ffe5f94bf2fcbf2fcbf0fffff2fe5f97c9224a5297e7f87ff2fca52ffe5f,0x3f297fffffe9fffffffffe09025f94bff9001207fe007e40ffca0003e000000f83e0f801207c120000000000f83e000000903f2003f207fe0000000141f00000,0xd74980a328d07800a31be6f98dffffef83fefffdfffd455ad6b5ad6b5ad6bfad6b5ad6b5ad6b5ad6b5318c6ffcc6318c6318c6356b5a9ab5ad6a6afffffca5f,0xf01806018c6018df498c6318cf30006318c6318c6318c0481204812002520ba6e948000001e0b81e04801080210498004a4c0ba4c6480df368c00416b5a406,0xf0240084010824c0025260352632406f9b460020b5ad20319a93014651a0f00146328df31920024000000f781ef31800498c6318c001926024063240633c06,0xc0018c6318c637d26000c030000000c0300c6300df4a74f4bfefffdffffcc937fe6f9be679bfffabe6f9bef33fe637cdf318c6024004a40d4b5290000003c0d,0x18c3fce739d08421084210842021084210842108508423ec108421084210842108424210840421084204a400000007bc0f780c6018c6318003180631806318cf,0x6318c634fff7588421086318fffffc6318c42245a418c6320c64cfff9208441e46318e24890442106489224892244c7f159222110711c5314c4918918c6318c,0x423d0f415054294a5294a5294a52942108421084410842108421084210842108421084210842108442109a218c6318c63fffff108421fc6318c6318c6318c63,0x3f0fc3f084210843f084210842108421ffc221104d20c631906326739c904220f2318c6320c842108320c8320c97bdef72084220c631def7b90632084210bed,0x145294a5294a52fc3f0fc3f0fc3f08421084210842108421ffc2a57fea5294a514a5287ff08421f884213447ffce210845294a5294a5294a52fc3f087e1f883f,0x25f96c7294a521c87294a5f97e52d8e40056a21344739ce71084216739c884216447c9ce73d455156a2ad455154551545735cd71184231cc735cd731ab532bff,0x821104e20c832088221084204240849fffffff8c6318c631fe5f97ff2ffe431cb6397fffffffff8fe3fcbf2f8c6318c631ffff90c72f8c7ffefff86fff84a5f,0x24090240f8000891ef7bc8431884219e6212ec2118422c8425c8427c9f23c80210842548318c6c63183c8c631a088220882208820421084210842109108,0x9110a24ad6ad20c95ad48318c64ad6b926739c8f2318c75a92a4a92a4a92a4a90c4ad6a4318c6318c6318c6256a438007903e0000e00001f048120000001400,0xc00b80000000007c0c028240000020360180044008020004630846308781ce73908427c9f27c9f2122c21e278de37893ff2089f10882108421084227c5f,0x339ce4fff9c6318c6318c6318c6318c6318c6318fe31fc6318c63ffff099fe7f9ff9fe46318c6318ce00000300c129001f07ca0000000000000060183e018007,0x3101084210b1515442c0842b8855ad5bf6fd44fb5a4fb5bf5348d6fd44fc21f87eb5256a4a9095212a4a92a4a93e637cc6b90d7f93e6f9be6f9895a90ff3fe67,0x2a4a90c6318c6318c631895a9055256a4ad483a9055256a4ad495a90d521f07c7dbf6e20739f02c0b18c6302c0b17bdef839f17bdef810b0d10b0215458108e2,0x63ffc7ffffe7f9ff03e739c9cfffe4e318c6318c631e46318c6318c6318c6318c6318c63fffff81fe7f9ff9fe46318c6318c6318f39ce47918c63a92a4a92a4,0x42711c4f93e4711c4a9095213edfabeaffff9fe6e4fdfe4239c4877fd87f39ce739ef739f8fe3cf479e8fe3f8fffffe1feffbffe7f91ffe3ffffffffbd87c63,0x21084213fcffce739fe4e73fc5f17fffffc5f17ef7bdfe73fef7bdfe217da210aa2f884717f2217ea2a8be210ae212bedfe739cff39ce7ea511aa27d44fa882,0x21f87e20fc3f0fc3f084210843f084210842108421ffc2210842fb0426519415054294a5294a5294a5294210842108441084210842108421084210842108421,0x1ef7bdef7bea6a9aa6a9aa6a98c6318c6318c6798c6318d5ad6a6318c6b98c6318c6798c6318d5ad6a6ad6a21084268847ffce210845294a5294a5294a52fc3f,0x9f27c9f27c86313e622d6b57fea57fea87ff0ffcdf37d46f9be6f9be6518c6318ca318c631bff37fff31946f98df37cdff9be637cc6f98dff9be6fffea57def,0x37415054294a5294a5294a52942108421084210842108421084210842108421084210842127da4237e4fc21f87c86f93e6f9be6f9895693f555555fd4d5356b5,0x2522ca92a1645914b229645916459165294a47f9ff0394a5294a528c6318c631946590e4390e43948b29164390cb22c8a5914b22c8b22c8b294a521084268b74,0xe006c1f07c00000050000000240d8060f8000f80039001f07c0000000000030481f00c0018003000ff3fe07294a5294a539774dd374fd0bb2ca92a4a92a4a45,0x6320c641908321064190640101f025240080400c0348000c808318c043800300c6007c1f28000000000000090060f806001c0000003000e0003e006fe0f8000,0xe6018c6300e7000c030000001ff83ff00401080010000100400001084210042100421084210002100020422092418c631906319019f8339208004901918063,0x2a4a92b5a90c6218c6318c6356b5a9aa4ad6a6200eb00000001ef03de031806318c6000c030160000c030000000c0300c659806318cf3000631aa6a98c6319ce,0x84490842109f27c9f2008e7108c61084211a4213e4f93e401084318894fc9f22480210955900421d6422d643fff0f9c82ad6a4ad6b5ad6b51548225484a92a4,0xa9800a88426ffff493ed4900df814d234004901af83ff5348df912423484f93e4f9004027e04a524024040241f48000f809f4a404c109ffffe4ffd4d211bf,0xdafff5f003e0024df698844fc1ffa53f0241ff9929019ce7318c601290018c0298000000d7c1fd00c6018c900120000c030000032b5656ac0558c03195632ac,0x118424fd2d527fafa9a66b5a66fd26000dafff5f003ea6a8cdfb5a6]) (hintWords 512 56 [0x6181a65e2f178bc5e2f178bc5e2f178bc5e2f1a4d4607b180c05b2d96cc0607b3d8b65b3049dec60303d9ec607b180b65b3016cb65b301e4b65b2d96cd5c8,0x30184c2901d1812061469811bcf30982746047a3d1fce47a3d1ec79e4f0c0609dced348f47a3e6e8f47a3d1f3b9d98274608aa3d1e606398122604d23cc08f,0xe9a33a469e89c9808c349a59dd0461f8e48c66b3684793cd0a84b158ac562b1e81f91a60e7234c060301811b419e8e4c260481826e8d30180c060304f4c060,0x1b8de9b4da6532994ca6532994ca6d36994ca6100803c1e0f0783c1e0f0783c1e0f3ac482412090484c2609048241208040202494c69461a4d28c349a7abd4,0xacd6536611b99004020100804020100804371b8dc7f58ab8e53639abcf58e9be74f744394d8dd36374d0dc72371b8dc6e371b8dc6e48ab559369b1c8e46e37,0x4ea74c44c26188c479312753b617f3f8f2391c8e4735944d64c2391cd66b2d86c0fc7e3f8140a043f810fcb65b2d8fcb65b2d8e472391c8dc6f5944d647239,0x1e0f078a682412090482412090482412090482412090482412090472b95cae5729e5cae52d96dca5b7296cb65b2d930989d4ea753afe263f8c4fece3f9fcfe,0x2d8fcb65b2d8fe043f1fc0a045b2d96cb65b34a80d2692c964b2592c9672a592c964b2592c964b2692c964b2592cb38b2592d96c80401e0f0783c1e0f0783c,0x1f9c07e3f811c07e383f0fe0502814087e701f8fe043f1fc0a047e58ac562924924924703826cc2373018134614d8deb29b308dc72391c8e4723f810fe043f,0xf781c0faef77bc0e06403e9f60703e9c0f2e40201008079540fce03f1f9c1ee38])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_5 := [[FP,GV,JD,KL,ME,MV],[CE,FP,HB,JD,KL,ME,MV],[CE,FP,JD,KL,ME,MV],[FM,FP,HB,JD,KL,KS,MV],[EK,FP,FT,HB,JD,KL,MV],[BQ,FP,FT,HB,JD,KL,MV],[AH,FP,HD,JD,KL,MV],[AH,FP,GX,JD,KL,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_5 : LevelN true n52_T 7 n52_d7_5 :=
  levelStep_fast (nl := 80) (nx := n52_x6) (hintZip n52_h 509 (hintWords 32 102 [0xc6ffcc6f8006000df07c1f37c404a41f6a52d6b5bf48120481ad029a04801f0035f07f4a6b5ad6a7e9d7ffaf801f4812907da94a5200240948000f801f4a409,0x3ed31929000c03240007c1f31be6327e9fe8daf9be0018df003e6898c637d5af98dff98dff80c0fa4c6f9b46003ff318c64992607fe6ffc06f98dff98df49bff,0x100118c4008c48f7bde631084210c62108679884bb084630845908469084f93e47900421084a91c03181f6a52dffda9001206fc0a680000035f07f49018c0,0xf14c5318fff160842108421084217fe21444248a3afc7e68c4008fe2000a3f8fe278fe3f0022000a310023afac445fd6bf823102d600084a58a2bf884717c5f,0x7c1f1fffdb881ce7c0b02c6318c0b02c27ffbe0e7c26e9be042c2442c08471620210842c084216042124426318c6318c3c0e739fe2f8be2f8be2f8991644f1]) (hintWords 512 56 [0xe5100804090c1bab0620103afd890c18804020418b2402c903af2183100805920164805920164fa7d462320c402c900b3c97bc0def03ebbddef0381f520797,0x1b070381c0e00201008040201008040201608aa552a955a782c0607005540e007f58])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7 : List (List Nat) := ((n52_d7_0 ++ (n52_d7_1 ++ n52_d7_2)) ++ (n52_d7_3 ++ (n52_d7_4 ++ n52_d7_5)))
theorem n52_l7 : LevelN true n52_T 7 n52_d7 := (LevelN_append (LevelN_append n52_l7_0 (LevelN_append n52_l7_1 n52_l7_2)) (LevelN_append n52_l7_3 (LevelN_append n52_l7_4 n52_l7_5)))
def n52_x7 := toC16 n52_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len7 : 328 = n52_d7.length := by decide +kernel
def n52_d8_0 := [[BO,EG,HB,JD,KL,KT,MV],[CQ,EG,FP,JD,KL,KT,MV],[EE,FP,HB,JD,KL,KT,MV],[DV,FP,HB,JD,KL,KT,MV],[EG,FP,HB,JD,KL,LR,MV],[FP,HB,JD,KL,KT,LR,MV],[FP,HB,JD,KL,LR,MV],[O,FP,HB,JD,KL,KT,MV],[DY,EG,FP,HB,JD,KL,MV],[DY,FP,HB,JD,KL,MV],[EF,FP,HB,JD,KL,KT,MV],[EG,FP,HB,JD,KL,KT,MX],[EC,EG,FP,HB,JD,KL,KT,MV],[EC,EG,FP,HB,JD,KL,KT],[EC,FP,HB,JD,KL,KT,MV],[EC,FP,HB,JD,KL,KT],[EG,FP,IM,JD,KL,KT,MV],[EG,HB,IM,JD,KL,KT,MV],[EG,EU,HB,JD,KL,KT,MV],[CX,EG,HB,JD,KL,KT,MV],[EG,FP,HB,JD,KL,MG,MV],[DG,EG,FP,HB,JD,KL,KT,MV],[DG,EG,FP,HB,JD,KL,MV],[DL,EG,FP,HB,JD,KL,KT,MV],[EG,FP,GR,JD,KL,KT,MV],[CC,EG,FP,JD,KL,KT,MV],[EG,FP,HA,JD,KL,KT,MV],[CG,EG,FP,JD,KL,KT,MV],[EG,FP,HB,IO,JD,KT,MV],[AM,EG,FP,HB,JD,KT,MV],[EG,FP,HB,IQ,JD,KL,KT,MV],[EG,FP,HB,JD,KL,KS,KT,MV],[EG,FP,HB,JD,KL,KS,MV],[AH,EG,FP,HB,JD,KL,MV],[BO,FP,IM,JD,KL,KT,MV],[CQ,HB,IM,JD,KL,KT,MV],[FP,HB,IM,JD,KL,MG,MV],[DG,FP,HB,IM,JD,KL,MV],[FP,HB,HX,JD,KL,KT,MV],[BL,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MR,MV],[AC,FP,HB,JD,KL,KT,MV],[FP,HB,IJ,JD,KL,KT,MV],[FP,HB,IM,IO,JD,KL,KT,MV],[FP,HB,IM,IO,JD,KT,MV],[AM,FP,HB,IM,JD,KT,MV],[FP,HB,IM,JD,KL,KS,MV],[AH,FP,HB,IM,JD,KL,MV],[BN,FP,HB,JD,KL,KT,MV],[FP,HB,HM,JD,KL,KT,MV],[BO,FP,HB,JD,KN,KT,MV],[BO,FP,HB,JD,KL,KY,MV],[FP,HB,JD,KL,KT,KY,MV],[FP,HB,JD,KL,KY,MV],[C,FP,HB,JD,KL,KT,MV],[BO,FP,HB,HQ,JD,KL,MV],[FP,HB,HQ,JD,KL,MV],[FP,HB,HU,JD,KL,KT,MV],[BO,CQ,FP,JD,KL,KT,MV],[BO,CQ,HB,JD,KL,KT,MV],[BO,FP,HB,JD,KL,MG,MV],[BO,DG,FP,HB,JD,KL,MV],[BO,FP,GR,JD,KL,KT,MV],[BO,CC,FP,JD,KL,KT,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_0 : LevelN true n52_T 8 n52_d8_0 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 6717 (hintWords 32 102 [0x24108826106318c83190a529485290a5294a54208819104210644110441104084810902420484090240902440488421082210822108421054210842108f8508,0x2120421108824906318c83190050148001005280a5004010900101001004a000020084810902420484090240900408421090232048420c812048020081083e1,0x221105f20c6319063214a5290a5214a5294a120484210812048120481084212042120421084210902127d410849c6042124c412049f1048120c2120c2121421,0x65294a5294a5294a5f8ca508c2308c2308c23094a1194a1284a5094a1284a12842508421084a5614a5514a5114a5594a5d94a519421094a80a02328425294a8,0xa52942120464090841902409024090210842408424084212842108424084210ffe10849f6842127c4120c2120c212142121421204240843f17c5fffc7f1fc62,0x42297e42fce538c240904820c8827c4327c4120c81208640902409024485215910110824b902110824184e1284a12042410882f906318c83190a529485290a5,0x45f97ff2fc611847f08c3f18461184a11dc370fee1f88230dc25094210842213082134821348213481090e338f6418c42190e418c42190ad2b4a4108a5f90a4,0xa5294a12048121083204812048120421084810848108421084240849f68421271810849f1048308483084850848508481090210fc4d17dbf1b46718865697e5,0x212842108424084210fd410849f5842120c2120c21214212142120424084221105f20c83214852102420c810902127c22208441348318c6418c85294a429485,0x2150d632acaa2cf4598c2308c2308c2508d2158461484a128421087e258a6b1ac43114ab184230fd7f1046318ca5294a5294a50848119024090240902108421,0x422094418c6320c64294a5214a4294a529424090842102409024090210842408424084210842120424fa82198824093e2090241842418424284242842408481,0x63214a5290a5214a5294a1090232048420c812048120481084212042120421094210842120421087ff087e209024f88240906109061090a1090a10902120421,0x65294a5284212046320461084210942108421093ec0842450821f882118461284a108421210821085f2286318ca5294814050320c210a1816084417c8318c64,0x24090240902109021084a108421090210843f1048127c412048308483084850848508481090210904217c8318c65294a408423204210fc3f0884220bea20c63,0x61184a11a9410a9810a941508230a82509421084210856af894210a6b52863dab6a18e0a294a5528634050118c214a98c4048319085290a5294a50908419024,0x61184a11fd41f88230a825094210842af885f50d5f1c0a550c211854a0fd421298217d4a529431fd831a862194b0614aa51445516102c06108c6108c6118461,0x280a00000029405284010282100009000200800000020084000800008020000010802108421080210802108420007e1085084286219445517ff2fc6118461,0x4c20c631906321585610452172328c684210442088421084211942088210842208822088221080848109024204840902409024fa02840497100490286c18062,0x3ffffca5294a5294a5294a508421c8421087210842108421084210842108421084a1084280a0210842108421084210842108421094210842140421f842108844,0x12afebe9fffe5294a5294a5294a52a83f0e7e90fc29f87e1f84a1294a129425284a509425094a129429284a5294a5294a52942109501404a5297ffffffffffff,0x285294a5294a5294a528421088210842208421084210842108821084212842108421084210fd410843f684210fc4109c210fc210942109421084210843ffa7ff,0xa5214a120484211242102220485090840294422d6422c84090972102421c9f21480210812288c2108327c85214840908419081238841084217fe212a9aa0a82,0x2a20481204812042108421094210842120421087ea08424fac21093e1093e1090a1090a10902120421fa88af93e4d10a429081211240883f0fc8220884f8884,0x125294a10842a00021604210a4a10042052821e302148021ba420f87e12800100021084821245f22469f8ca529481401032002c6058afebe5294a5294a528424,0x6418c6407c1920800490191806350c831902120c8320080200200a48010080080290001900c8300d2020c6418c8320c821908320c9f2008320c9f18c8470c37,0x18320c440300a2000406be0f8c0100424004040040148000080212042409024f8824204812048022108104810906120481200802002408081090422092418c63,0x32cfe72417c9fc8fe318421110841906419064f9141605440884418461cfc3fc84641846919063191831906420c8419064f93e419064f8c64230611088249143,0x19f57c5f57fffffc610842108421084210842a08421084210f181084210842108421084214210308521404280a0280a028085010a021088441288318c6418c9f,0x2522c87219645914b2296452c8a5916459164590cb2fc0a52cbdc294b29c0a52cbe7294b2f94a52ca65294b2194b2194b2196452c9425305f5294a1b06a1887f,0x3fce14a5fce05297fff94a5f94a5f94a5fe4bf297ffffffaef7e519723fffe3f94bf2ff65f94bffffffffca5294a52946318c6318ca32fe4390c7f90e431ca45,0x842014a2116b21164213e4210e4d90a40116420484f908121084293fdff7fa294a5294a5ffc7fc8f5f1ff23f97e52fcbf297e52fca5f94bf2fcbfc97ff814a5,0x64218c4308840a489f90840294422d8422c846908d2116422c840908d2102421c9f27c802108e20884210a52a88c2108327c85228842248421084214a5204a4,0xc9230cc49beafa984e33ec5126bf91a4fb7e4593fff93fff93ef8120ff91292318610884110442109f11083f93ea209e427ca4d7d4a21089210844908121084,0x42c0bff10b111471110be288a3f1085f108428884257d9f27fe47fd8ffa89f791fffbffffa8c6218ca224842248621886218893198637c86fa49f324df799ff,0x10842100023e84202842b0cc7d9f57ffffff0a8e222c4711c47f1c5e2c8e2378fff1ffe2288a22bc7ea10851e3042144f8147f8147ff1461f144428b851f8858,0x24210840902401004fa0204048e701cc0318c601ce000a028000000a5014a80200c420000380040100000000802100020000200800002020421084010840108,0x3f000210fc010fc01704000802000001080200fc21088441308318c6418c806018400080c8c0318100410002010042000064082208421088220882008842024,0x902400000090040102c090803f005c0701ce07d4e72bff53800703e0500000035f07f410342102821008010380107c2101c210140107c1f0fc21f800e0fc3f,0x1480090006008120083204032157fea07c0a06be0fe8205842050420f8420f842028020f83e1f87e1f87e000421f80200802008000004200803f0842a483e9,0x3e8021080a01f701df0298c501ce0018050000003ff07fea0318c0294b0080202c0306ffb00fe84010c4300e401194650802019420a04007900401f801f00001,0x100000020087380e6018c6300e7000c030000001ff83ff42108021004210840008004010800100001004000010040108621006210070100101001a100da100,0x60480204038c42100fb10810802601020318c66d08020034004200180614080201f00000003e701ce84211f42100421080210842000400200a0200800100001,0x18c39c0210800601a0100090034701ce812048009080204812000100200a400100000802000000400290084c008484006010b6018920280a0100604210018820,0x1c9842108410843182709cb60d9b63183631856158a6210c42188721c8621886218840d8840d896058c0a921538290a4290a4236042c604216210a0884012407,0x6c180620001f1c3ff840e780c60d8ffb180631fca5fa060d8fe8180631fc7f1ffe81a0652eb40902400802318ca32b1cc63bec4b14c6318c4b9c96318c5312e,0x1fffe00e7fe087e00380e0803e0280a0f8060dff6018fe3f8c03f83ff07c03f8fe3297e09025f003e0000000024090c60180bf1965fd7c7f1807f003e3f8c0a,0x1a07c1007c050141f07ffff83ff07c00c94bf07c1fd001a000000033906405fe4bffffff07fe0ffffffec1f06ff9fff3f003fff83ff003e0f800007c7f1807f,0x18c0240c02c0c07d8c07d8c0400c07c15ab2b560195055956540063195018c031920483e948000300c00000c481806558937fe0fe800f83e000010073ff043f0,0x3e2f8be2f8be273bec8b2298a6298a6221445177c578b1ce709c2709c27385f77c4217fe28b849745ce7318c601290018c0298000000d7c1fd301c6318c07d8c,0x210842108421084210a1084210c4210c421137210847c484211f1a10847f684210542108405086318c6318cfffffffddf639df639dffb9df3b9df839dffbbe2,0x1c872328ca105420a8414a840ca509425284a509425094212842528425284390a1050b9ce731cc6318e739c5294a5294a5294a52a10842108421084210840421,0x10862108fb908423ee42108ffd082a1082a10842101423ee63bfffb19ffb9df2b0a5294a5294a5294a529585295452944529565297fb294a5f8ca54210862188,0x11f3a10847fe842105421054210842028439ce731cc6318e739c5294a5294a5294a52a108431084210e421084210840421084210842108421084280a10842188,0x4109c2709425085080b84e70bec7398c631c2138a5294a5294a5294a54210862108421c84210842108084210842108421084210850142108431084310847dc8,0x1a242107630fb10c4210c471084211c45615a5288452fc45288452fc45f9ca73a04817c4840c4840862121021211f10848120482a0490b02b104221043710422,0x10841508421080a11f17d82fffedfb187388472b0bf288bf2ffe5f9d0240be8123e24090241502b8581fdc3f104e1b84a12842840442e304210bed1084260842,0x1c8421080a1021084c1318c60842114a5294a5294a5294a84210842102421084210840421084210842108421084284210c4210c4211f1211f1a10847f6842105,0x18c630a5294a5294a5739ce639ce738a529508421884210842108421087202108421084210842108421405084210c4210c4211ffa10847fe842105421054211f,0x1081b1810b0215282a70541504a12852c0858c084284054c628ac2a8b3f9673fb98e9adcb72dc52ad0c4311f47d0547d0e4392160521484a1287eb0fdc10a101,0x20085010a020020210fc210b1cc7318c6318a73945630aa615c5516102c2084218cf898e13a6b6306cdb18c1b18c294a5531086210c4390e4310c4150c4206c,0x104421044210842328421084211f0a117100490286c18062000a028000000a5014a008021000200002008000004200a401000090040100000021000a02808101,0x3ed087ff7043f38421fffe1087e5087e5087e10fc21088441308318c6418c856158411485c8ca31a088210842208822088204812108420481204812202442108,0x3ff0843f2843f2843f087e1087ff085c27385ffb9caffd4e109c5294a5294a5294a5287e1fa821f87ee0fc3f0fc3f08421f842e084210842108421087e10a821,0x4070d0e723e0021ce70c6157fea294a5294a52943f0fd41f87e1f87e108421084210842108421f843f57fff4e93f494a52843ffa421705410fd610ffff0843f,0x108400080a1080211f42100708024814360d201b8400300a038004801af83e37380e4810800c0300000000200a400700000802000009001c00390e4380247c4e,0x38401300c63180108006018000000ffc1ff80200840008000080200000c40108039004010000000401000a00042108401081210042108]) (hintWords 512 56 [0x1ae806b8dcd8d4ac35ce630ad9fcf030159dce66ca99a2a667303a28e5f2c3acae43280c0564f259122e431f8ec6e3076351c0d4703a1d0eb1635c56244623,0x61b35dadd31a7580a1a99cce3533198cc6733198cc6633198cc35328e0ca351c0e8c83a320e8c8653218f57aad48eb51a7d3697483ad1e887599cee3b425a,0x241246a391c0e46a381a8e35195c5eccec763b1d8ec35361d86a753a9d4ea753a9d4ea753a9d0d838c81c09c4539883626c301834e723883365b1306c35e60,0x1f9ec6a351f9b070381c0e022383664b68353d0d46a49249249249249249249249249249249275249249272d91249249249249e8d87a361b0923a249249249,0x1e0f0803c1188ca653298d4f4531a94c6a53298d746121a94ca6832994f7399dc0fc7e3f3d0d46a381a9e86a3fd9ec76e3f1a8d745a01ae6f6db53e0fc2211,0x492486e371b8df7e97492492c954aa49249449a4d2492492492492deee8aa552aa477c8e066f4d068341a0d06834154d1bc201008046dda1f743c1e0f0783c,0x269893a9d4e1b1244849121244a2512492934d269269b30985369a4c9b1249b4926d2492490dc6e371b8dc6e371b8df7dbb1ba4cc29b4d1b124994c2612492,0x5228d26930100804a20100804930100804020100804020100804023ca4f7ea108a4f80934ea749a6226a489a924aa48944d251353a4a25128924925124c44d,0x57248180a572b9586c56ab446bde773799cbe51b0fc7ee49b391c7e203015c63f1fb8a96e270d5cade11b159c21185152a9541b0fc6c5429c1dc111a954693,0x341a0d068341f8aa553f244d068341a0180c343058268341a0d1ac3f740fc40200f0783c1e0f0783c1e100783c1e6c0143c5f2f8783c1e0f357aae71b39eae,0x92492492496362a3884e2a954d068])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_1 := [[BO,FP,HA,JD,KL,KT,MV],[BO,CG,FP,JD,KL,KT,MV],[BO,FP,HB,IO,JD,KL,KT,MV],[BO,FP,HB,IO,JD,KT,MV],[AM,BO,FP,HB,JD,KT,MV],[BO,FP,HB,JD,KL,KS,MV],[AH,BO,FP,HB,JD,KL,MV],[CO,FP,HB,JD,KL,KT,MV],[FP,GA,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LH,MV],[F,FP,HB,JD,KL,KT,MV],[CP,FP,HB,JD,KL,KT,MV],[FP,GF,HB,JD,KL,KT,MV],[CQ,EU,HB,JD,KL,KT,MV],[CQ,CX,HB,JD,KL,KT,MV],[CQ,FP,HB,JD,KL,MG,MV],[CQ,DG,FP,HB,JD,KL,MV],[CQ,FP,HB,IO,JD,KT,MV],[AM,CQ,FP,HB,JD,KT,MV],[CQ,FP,HB,JD,KL,KS,MV],[AH,CQ,FP,HB,JD,KL,MV],[FP,HB,IB,JD,KL,KT,MV],[CV,FP,HB,JD,KL,KT,MV],[CX,EU,FP,HB,KL,KT,MV],[ET,FP,HB,JD,KL,KT,MV],[DS,FP,HB,JD,KL,KT,MV],[EU,FP,HB,JD,KL,KT,LX,MV],[EU,FP,HB,JD,KL,LX,MV],[FP,HB,JD,KL,KT,LX,MV],[FP,HB,JD,KL,LX,MV],[P,FP,HB,JD,KL,KT,MV],[DT,EU,FP,HB,JD,KL,MV],[DT,FP,HB,JD,KL,MV],[EU,FP,HB,JD,KL,KT,MG,MV],[EU,FP,HB,JD,KL,MG,MV],[DG,EU,FP,HB,JD,KL,MV],[X,EU,FP,HB,JD,KL,KT,MV],[AG,EU,FP,HB,JD,KL,KT,MV],[FP,HB,HN,JD,KL,KT,MV],[ER,FP,HB,JD,KL,KT,MV],[FP,FY,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LI,MV],[H,FP,HB,JD,KL,KT,MV],[CX,FP,HB,JD,KL,MG,MV],[CX,DG,FP,HB,JD,KL,MV],[CY,FP,HB,JD,KL,KT,MV],[FD,FP,HB,JD,KL,MB,MV],[FP,HB,JD,KL,KT,MB,MV],[FP,HB,JD,KL,MB,MV],[Q,FP,HB,JD,KL,KT,MV],[DO,FD,FP,HB,JD,KL,MV],[DO,FP,HB,JD,KL,MV],[FC,FP,HB,JD,KL,KT,MV],[DP,FP,HB,JD,KL,KT,MV],[FD,FP,HB,JD,KL,MG,MV],[DG,FD,FP,HB,JD,KL,MV],[FD,FP,HB,IO,JD,KT,MV],[FD,FP,HB,JD,KL,KS,MV],[AH,FD,FP,HB,JD,KL,MV],[EX,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LJ,MV],[FP,FU,HB,JD,KL,KT,MV],[DC,FP,HB,JD,KL,MG,MV],[DC,DG,FP,HB,JD,KL,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_1 : LevelN true n52_T 8 n52_d8_1 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 6788 (hintWords 32 102 [0x1084304c1318c1b06a1887f633ea67c5f57fffffc68421821892318c6367fe3605815282a10461507e1f85230b1816310c6218e4304860d0c623e8fa18c60c61,0x1ce6318c739cefb3ecfbbeefffffffc2108421084210842108421085884390842108421084210842101421084210c421084210842108421084210142108423e8,0x7f1fc65f8ca52a86c1a462194a51fc7f1fc7f1ffe81a065296459142508ca52c0bf2ce0529ce528c65297fb194a5f94a528c654151b1950540ca52b9ce73bec,0x65f97ff1ffe3ffc7ff8fff2ffe5f8fe32c8b2296452c8b22c8b22c865917e5940a5ff0a5fce05297ff394a5f94a5f94a5ffc65297ffd94a5ffcbf2965fffc7f,0xa5f97e5fe4bf2fcbf814bfe14bf9c0a52ffff294bf294bf294bff97e52fffffffffffcbf2ff3ffff3f297e5ffcbb2fcbf297ffffffff94a5294a52fc7f1fc7f,0x126499e679989332ac3319c656ac67d95acd6c632bf6b18caffec632bffb18cafdecac1ecab195fb0dffffffd14a5294a52fffffffffffffaffcbf297e5f94bf,0x51639ce1384effc4e17ddf145c2fba2effdc217dce70bee7398c6313afa5ec63fec7fde97ffeffffecad595ab18cab2a965595655f5630c6618df4fcdfffd26,0x641106418c6418c6408405291230318c67d9f67ffffffeef8bec17c5f17fff1322c8de378fe3f88af177c51639df639dff9dce77fff739dfffddf87ddf73be2,0x1000010042000400004014002008020108824906318c8319019064800101918063090242108409024090040040149002010010040000081011431918319044,0x10040000081013e200be050f4300c4006419000001833907c7918421080210042108420004390042c0042b00402004030043b0042308020405000840100420,0x1230042c204292084412481190e338f6408421190831100d034a408020490800101a380e30902441024410242048409024090240100100424081000902400404,0x8318c6320c6320320c904002480c8c031848120484090812048120080080292004020020080000102027da318c9c60c632042418c6418c64c80a428064f8c64,0x6320c6406580ce48001019180630848109084210240902401001005240080400401000002242019021088832088320c6320c63264052140320c6460c0211049,0x1238433018421084210842108421084230856108441084610876108601084a108421405010842108421084210842108421084210842140421084211088249063,0xc832000000ce419f842108021004210840008020084000800008029080080a0010802000000080200140100021084205092c17d494a86c1a4621e58c52442,0x1ff80190640000019c833f0fc3f07c200fc3f0801f280a000000280a0084052a00828401004000000100401014050800528500283e50801ff83ff02bfaf83ff,0xa0000006b40fd02108421000410842108001004011040008029000010042108021084400844008040080400844008440080a00804008421082ff07d2057d5f,0x80080200802900001004210802452489493e4490040112420484088010ac810a4810a4810a481014810248109021004892048b20802103ea10954550400500a,0x1200e4390c1204be007c00c8000c80120486590c0594243072430400301c0307f32014132c80300e4300e43014b2f8c0afabe050140d681ff84812048120480,0x19064bfc80bf87f20e7f2080320d0320c80a028320297ffc83ffffc1de806318fff1fc00ffc1bffffb07fe0ffc00c83200000318c6018c1918e4390c0390252,0x90100601920003e0624cc0249f518cc271863248b2248922c9f3249f3249f024900249f4918c07fa0ee800c83200001f1fc601fc1f00060f83fa0034006400,0x58fc458fc4588445810a2e1452216042c084216231c444248a22c0a2288b021095f67c9f4901f6014a2000406be0ffcc6218c421084310c431004018c031924,0x10007d084200100420004000040100000404080201f40408021004050ac331f63158fffffc4711c4711c4711c262c8e2298dd314fe22bc4511455116191160f1,0x640846408464080a44006408481004880048e701cc0318c601ce0018060000003ff07fe80310803108008080380806d0800d080140807c08421004200842108,0x140500401004a0f84a010882f906318c83190190648001019180630902421084090240848019001004240040400401000002042009021190211902419024,0x33384210fc4108423084a1084280a02108421ba4094814a52809480210840108021084010042000400004010802008401004200040000401004010840501400,0x210fc050140300c68020230040306c0101ce73fce318c6318c65294a5294a5294a5284210842108421084210842108421084210842108421084210a8210b021,0x1000010040000401000e701fe018c6300c6007c1f0000007c6018c2308c0308023184630800300401f80070000108021000000040150c6060c603806010060,0x21f802168021fcc2038021f80212840100421004210801ef801f502e0b8000d801f05ee00000000000000200040108000000000000000001004015801300020,0x15802010020b802010020004010000000401f83ff07ffffffffffc00f80a028000000a5014a108421000210842100020080210002000020084010142008020,0x210881c6084207da21084d0084d0042039ce7d88601006238042108e00340d28040283e0280402826004ce039c2208901181001882010821100220882000801,0x16802160021f882018021d8021284010202800421083e2fb45fffdbf3b4e7108e5697e5117e5ffcbf384411044110441104a115c370fee1f88270dc2509421,0x10840108420fa80a98340d0000000200800100400f866010802680e739c02100050140000005280a5084210042008421080010040108001000010040000001,0x2909425084210fd6b5cd7a5e9702957308561fafe90abfa500a0280a5014a108421084210002008020080210040508020080215002158021f8021d002128401,0x2e00000000000000200801f004010802000260000000000000401006000240008002000200002008000080200296b515655167a2ce6158541f87e1286690ac29,0xa02942108421003e108421080010043f006610002008401014200802008540085a008673080e0087e0084a10040108401084200794007d40b82e00036007c17,0x20080200840101420080200854008560087e0087e0084a1004010840108420fa80a98340d0000000200803307c3307c1f503fffa95fd2b40068050140000005,0x339c8021004210dc210a82c0cc810884120c3f0a424420810fd57bfbf7b843fdeff9002e000400084211809f05c2122bfa500a0280a5014a1084210842100020,0x2108421fa02842108405080a10842117d037b07ff7ba77bfffea5ad5a5e84215d63dec7f48dce1ef6affffbd801f003f9087e1000210fc601e81f084779fef7,0x1cc6318e739c5294a5294a5294a52a10c4210c4211f1210844dc84211fda10847c68421054210542108431084210e4210847d084210542108084210842108421,0xa5294a550481190442106418481190a1204a4284a129025290a1284a1284a409424514a4614a4110a4110a4194a4194a4294a44042419488094852848e739cc,0x6318c6318c65294aa294ac294a7294a2294a3294a5294a50946541505294a5294a5294a5294a5294a5294a5294a5094a50944220be418c6320c64294a5214a4,0x50140028005000a5014a210848014a828c001080210845000a0280a50040500405000a0000a028000000a029ce73e8e318c6318c65294a5294a5294a528c63,0xa02a40010000280a000000280bf6884207182108052806210362183e207c621201f4084302440295802952010802480a201ce73ec05294a300042000a029401,0x1284050040900405094a9014a90140201409014a9014a7004202942008440294021004901ce738042001a06940028000d1c073884210042108021084200040,0x1202956029520295202952008405284010a405280a0480a0581204a41f5252a5294900120280a500009000a5014a15054908009487e1f8400280a14802928001,0xa5594a5feca529465284212950140465084a5294215294a01405014a02942a0a83f0fc200140100401004a101401024010142a4812902409024002800900405,0x212842108421084210843f3fcfad6c7b1ec7b194a5294a5294a5297e32942308c2308c2308c25094a1284a5094a129425284a10942108421295852954529445,0x4208461384a128421084e739fe718c6318c63294a5294a5294a5294210842108421084210842108421084210842118421084210843a0842d0843f38423084a1,0x421344213441084e338f6218c4218ce218c4218cad2b4a5108a5f88a5108a5d08ba394e308c234046340463084630846308c2309423485215882110821b8821,0x210fc4108c21284212842108501404210843f1345f6fc6d19c62195a5f9445f97ff2fc61184611846118461284770dc3fb87e208c3709425084210884c1084d,0x2109ce73e8e318c65294a108421084210fc27088421344318c6318c65294a5294a5294a52842108421084210842108421084210842108421084210842d0842c,0xa108421f9d679ac6738ce52ac6108c3f5fce118c63294a5294a529421084210842108421084210846108421084210a8210ac2108c2128421284210842108421,0x210842108421084210842108421084210842a0866708421f8821084610942109421084280a0210842150d632acaa2cfe598c2308c2308c2508d2158461484a1,0x14a0a8e118541284a1084210842bffc4a388f35a9431efecf8c70f94a52a9431a02808c610a54cf842739cea38c6318c63194a5294a5294a5294a10842108421,0x27084210842108541085a1087e7084e1094210942108421084210842151fe752be31fc6338ce32c3e5528a72a8b0f96030846108c2308c2308c2508d410fc21,0x2109421084210842108421fa92ad27e9ffca529421084270fc3a09ce739fff39cf43d0f43d0a5294a5294a5294a50842108421384210842108421084e108421,0x267294b2f9ca52cbe5294b2294a590ca52cbe3294b21c8b21c8b22964afffe5294a5294a528421084210842108421084210fc210842108421504215842148425,0x34b3253fd3e0683fe6f998661be6ff0c739cff394a5294a528c6318c631946590e4390e43948b29164390cb22c8a5914b22c8b2294b2194b294a52814b2e14b2,0x2278fce23fce738a2739fffffd3fe7dfcfbfea7e9e97f3efffcc6f98df37cdf37cdf33cdf498df31b49369264ff86e252f33cc6318cafb0ccfa8d35e92d37dba,0x1b07c0101f07c7fff57f87f9f11c4711c4711fc7178fe27c1e27b9ff1fc6318c547645873c4e7c7fe78c3e788a2e8ba228fcf1f9cf839f07ffcf88c71139f47,0x36007c1f00000183fb07c7f1a87f1806700fe31fc7f00060280bf003e0000a5014a9003e0000a02fc0cfb00afac020080b00c1fdff65004a518c03023e800c61,0x231086000c621800d034a0100a0480000001a380e310c43400634086000c621806318c4000c090252008040081200080001c030000000803f9c07f8363d8c03,0x12338c6318e03f8c631afe2388eb48c7bfb3e11c3e5f97ea50c68523e31a53f4fd4a49d4748d491a7ff50d491ed21fa7e15084c008490084012403180e338f60,0xa002009d203842700420000000802a39c0d39c070080201c01087e0280a0380540802110127028e9f9fea4a7e31fc6338ce3fffeaf9ce91c3ff80d431fc63,0x1290000007c0101ce0525605a5200843f014050241ff84010a4094816048120580e039c1f51ce7a1e8738007a0140500000034701e81a068708007a07f409e81,0x57d5f0280a06be0ffc3f0fc3ff87ff0801f00401f842900420000000802a48129027e0]) (hintWords 1024 51 [0x370dc0e0ddd20dcc40dca92a46c26c6c2686c248920dc370dc37260370ddd11d8761d8761d8922487624892308751d4751d4752a46c1d4a91d4751d4751d475,0x6c1344d1b06c2749d1b06c3244a2484a12449128a732048128a92689b268a92a0c726ca82686c248370dca9248370dca80dc370dc370dc370dc370dc3772037,0x7e1f9d51f9d4299d30441132ccb2a47b2a49d1349d2a4921284d128a9134921289d1289d1284a1244912449124491244a1244a1284a725c51284a128ca12849,0xd5355d814c5314ca9290532a4a90080200802008530085314c020080204802350d4008a914c0214c020085314c02009d7009ce758021e47e2a0a91e4a92a5d1,0xd718849124491244812448124d50e439355dd76dd831060181dd18060771db19c671986619867198661986619866198d635465194d51906419065191da76445,0x481203a120d97782335492248922489424863360d535cd8354d5048d50fc3f0fcd535cd50fcd57687b044d51ecd51244912449124491244912449124ca1886c,0x69231e6121e5370dc1c80c0283a0e872378de1a4697906978c3a1a4691a43a1a40c029e2374691a46978469780690e83a0e83a0e83a1a4dc0e8db77c4836848,0xe47c00f38ce37bce2389ee375ed7b0357aca708ce03584812048190641204836c481204812048120df1b1ea36c481207e0e83a34c721a4691a5e91a5e80e9e7,0x7b284d97cdf03a86034c6034dfb180d3180e67e9f92b0982609826048260987d89826098261f8121f70300a150547d9f5230e77d0e6121f30300a7c9f10ecd9,0x481204803c481204814c9814c5314c532605314cd914c532888314c537d9fd2603f2603f0fc3f260d93a0d90fc3f0fc3f0fc3f0fc3f2603f260987f03f3647c,0xee1806034c601803a3b460800ec0e8987fc982604826048120481209812098260982604812098260981204826098368da12048121fe120db3ac481203a0e848,0x60180ef80460180603b860])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_2 := [[BX,DC,FP,HB,JD,KL,KT,MV],[DC,FP,HB,IO,JD,KT,MV],[DC,FP,HB,JD,KL,KS,MV],[AH,DC,FP,HB,JD,KL,MV],[FP,HB,II,JD,KL,KT,MV],[CS,FP,HB,JD,KL,KT,MV],[DN,FP,HB,JD,KL,KT,MV],[FJ,FP,HB,JD,KL,MG,MV],[AH,FJ,FP,HB,JD,KL,MV],[S,FP,HB,JD,KL,MG,MV],[DG,FP,HB,JD,KL,MG,MV],[DG,HB,JD,KL,MG,MV],[FP,GR,HB,JD,KL,MG,MV],[FP,HB,JD,KL,MG,MO,MV],[X,FP,HB,JD,KL,MG,MV],[CC,FP,HB,JD,KL,MG,MV],[FP,GW,HB,JD,KL,KT,MV],[FP,GW,JD,KL,KT,MG,MV],[FP,GW,JD,KL,KT,MV],[CF,FP,HB,JD,KL,KT,MV],[CF,FP,JD,KL,KT,MG,MV],[CF,FP,JD,KL,KT,MV],[FP,HB,IO,JD,KT,MG,MV],[AM,FP,HB,JD,KT,MG,MV],[FP,HB,IQ,JD,KL,MG,MV],[AE,FP,HB,JD,KL,MG,MV],[FP,HB,IX,JD,KL,KT,MG,MV],[FP,HB,IX,JD,KL,KT,MV],[FP,HB,JD,KF,KL,MG,MV],[AG,FP,HB,JD,KL,MG,MV],[FP,HB,JD,KJ,KL,KT,MV],[FP,HB,JD,KL,KS,MG,MV],[AH,FP,HB,JD,KL,MG,MV],[FP,HB,JD,KL,KT,MD,MG],[FP,HB,JD,KL,KT,MD,MV],[FP,HB,JD,KL,KT,MD],[B,FP,HB,JD,KL,KT,MG],[L,FP,HB,JD,KL,KT,MV],[FO,FP,HB,JD,KL,MG,MV],[DL,FP,HB,JD,KL,MG,MV],[FP,GK,HB,JD,KL,MG,MV],[BX,FP,HB,JD,KL,MG,MV],[FP,GW,HB,JD,KL,MG,MV],[FP,GW,JD,KL,MG,MV],[FP,HB,JD,KL,MG,MR,MV],[F,FP,HB,JD,KL,MG,MV],[CF,FP,HB,JD,KL,MG,MV],[CF,FP,JD,KL,MG,MV],[FP,HA,HB,JD,KL,MG,MV],[CG,FP,HB,JD,KL,MG,MV],[FP,HB,IO,JD,KL,MG,MV],[FP,HB,IO,JD,MG,MV],[AM,FP,HB,JD,MG,MV],[FP,HB,IX,JD,KL,MG,MV],[H,FP,HB,JD,KL,MG,MV],[FP,HB,JD,KJ,KL,MG,MV],[J,FP,HB,JD,KL,MG,MV],[FP,HB,JD,KK,KL,MG,MV],[FP,HB,JD,KL,MD,MG,MV],[FP,HB,JD,KL,MD,MG],[FP,HB,JD,KL,MD,MV],[FP,HB,JD,KL,MD],[B,FP,HB,JD,KL,MG],[L,FP,HB,JD,KL,MG,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_2 : LevelN true n52_T 8 n52_d8_2 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 6960 (hintWords 32 102 [0xa300c05094a0f8c6318063180631836307fe3f8c6308401004210846180d8380c43087e528c2840423507e1004e018c21f8c211840008001180280a3230a008,0x18067d204a407380ff003e0f800000c631806307c6318c6300c6018c0300c6318c6301405f8007000000000309460094050160318383180e0180e0183ff180a0,0x3ff07d20073e0528000001cf83ff52bfcffc1f483ffffffff801f027e04a52002400e2529027e000000483ff527ec07189fa40b0240902c1f4ffe048200483ff,0x38739f0ac7f18fe307c7f1fc27ffb9ee739cf84fff7c5d3851d9861cf839f1f39f1039f02c3b0ec0b1739d273e0e7c1ce73e0e7c1ce749ce7c08e738b0739fff,0xa42ffe5ffd0861108611041910471108d91081910829108f910441104211c44110441104420810842120421204210842108488421012110840487c1f1fffd58,0x812108320481204812042108481084810842108424084212042320423204832208320423204232042520423204240842440424708826118c63082110ac2b082,0x1610ac215ac3758521484a128421084210ad7f12d625fd6b58d7b5ed635ad65294b758d680a023584295b1610884414c8318c6418c855972411485c8ca318481,0x10040000001006e1082e1083e9080e1082e1080a0080a008021080210802102d6b5ae6b5ad6b5ad6b5acab5954b2acab2c205840215842b0ac2b0fc3f09430,0xf1bfd71bfd71145d17445110a2b5ace23897ff885188a2912d71fad6b4812b07d494a8eb39c00380a028000000a5014a108421080090842108400080200ac20,0x200a4010a4010fc4101c0109c01094010140100401084010842059d67fafebfc21f81e2288a2288a3f889715c4f14c7f1fc6318c56b6458b5c4e75c6eb,0x20382e0082a5a40d5a4073a41f49c130140502402104010880200840fb44239ce7100020140500000014a02942108421000410842108001004011040008020,0x1275e8f05c1627384907d695ac1f5252a3acff3a409068e0581450240504c00d68133844117d210a40107d3f10441104001240b0ac0a09c1a0a4070a41002413,0x207504075040700a02804010a800802258001004000000e08041100207002017d62fb54759ce211d4b5aa0214cf3d4267709c2f8842f89c2709c27096b5afff,0x3f0fc3f084210fc21087e1f8421104210842108421ffc2200840fa84255174f88020500b028020026006b409d0340d3e24040800a81a06810028e1080e10801,0xb42885410a8110454fa4420843f6843f684421085f688411043f0ffe1104fff9ce10fc3f38442109bffb4a10fc3ff8442108ff39ce7f87e1087e1f843f1043f,0x3ed108f43d0e2a0854fb7ed10842f8a9f39cf40d03412034404540d0340d0344852115c5409c290a4210843f68842a7da210a9f10842a0501084f4150f4153e2,0x103e0500000035f04cff0fc21f8400f8821f87e1f8001004011040008020000000fc0108821008210082010420104201002028020087e1004010040210842,0x6119061191c1191c1191c3191c3191012049f10c8320c6320c63238652146320c6448521f9022110611852148464705c119064405c3090401081f5084affce2,0x4217c42108021084200842108001012048920f892010049000e038000000401084417c8318c6320c6326739c904216483c8c631b8232382327c4120c8209064,0x4318c6370dc34b52afa45f1247a48d394fc6e70c40fb442103ed10842480424804201ce739c430080311c0210847001a06e4020081f02402008090034701ce2,0x210842108428421080a04842048420684211f1210840d08409084090841508421080a1080a108f8922fa54368fe71fc43cb72a4fc42fa47fd67e370dc3f887f,0x20883f1084200422104020882200021000221084c1318c608421318c6084211fffffce8409084090840908423e242108121081210812108120210842108421,0x48120480a028103ec10840fb44210920109200840739ce71080201c470084211c00681bf0080207c090080202400d1c073802008920f8920080410002008000,0xff3fe60ffc1f07fffffc05014f004cf301407280000000501405017e260be953187388475318a488493fffff9d21607e90fc41385214852112048f891f12048,0x3bf01ce7efffd28005383dc39ce0fc0e73fe603fe6029400f83f3394070141f3cc0501c0504c0739cfb38c1b00ce701fe7f9c1f39ffffffe7ffc60383e71fe60,0x35fff7e0ff74029400f83e50680504c0504c050681feffbfd7fb907c1fd67ba07fbfee81f003a0280b080270d00a08140000000280bffffffd6c1f06ffa07fba,0xa280050001ad026752d206ad20294073a41f49c02101c2709224801f4e44e1384e000410084170800280ab580050140000120081200800501600e735fe03f0,0x4007c421084210800100a028ae00140500000014056804268042f8840100a5004070084700849100400882010822008134880102409583ea4a54759ce001c0b,0x1ce002c0d28005000200080048000380e007c02003e010042004001001300000000000000200840fb44239ce7100020340d114002804004ce039c4210842,0x35b00ce2101c27081f10a60709c2700024386040062014059801f00005015200240058020480200140507da007da010040000e001c0210002000400004000800,0xf4a5294080540d0407001402c093ac00382870040900400000007029f10053028ed38042001a051402008a001c13d03e799d4063580528a50041f17c0b00c1b,0x421504210687153422d0a2150540d0341502210a9f48841a1c07383ea39cf43d36706c1451ce069ce039c021500b028000001a380f428260280e0751d438800,0x6918c6308d2308fffffc6318c421085f68847a1e82d8a8210a9f6fda210854d1ce7a0a82a085410a94a5282a0a89ba6e2b8a873d13ffde82151a2151a2153e2,0xe008e238b4718c6318c6310c6350c6360c63d8c611fc4318c6318fffffce211c7f18c6328fe328c6318c6318c6318c6340c6340c6318c634ffead1c4711c63,0xe90241a3a4073b527001ab029b00240904c050340502400d7c133b9c27385f4b0490301f4fc41008417080e1384e000404ac094ad6048020480200240700000,0x42108421092b5dc4b11ce73a6e9b884212442f8842f884210841108e2108e210be2288a21084208822108221085f488411241c6256c07da9488424a40d3acfc,0x420084210802108420004248009027e24804012400380e000000100421304210bed108e739ce210842389ab5b60210842f88ff39ce710842f884210842f8842,0x169485aa5b44d12967524e9525427385f1345f1080212402124071080201c4739ce70084211c100080207c00681a90080202400d1c073fc421080207c4210842,0x5f6ad6a69ced59cfb68cfb68cea3b44d128ea6b56d5a9a56b5a56a9aa5b44d12967842103b9c2139c2121c3121c31284d1344a1384e1384e1252d5a56a6ad61,0x14769fe7f8be2f9d4d6abe9f8be2fa4ffd43e7709c2f8be2f8be2709c2709c24b52afa7e2f8be93e9274c13f139c21085f6885f6a57f6885f6a56d089ac5fda2,0x120100404801a380e7f884210040f88421004210840108421000212c1f124020092001c070000000802f89a2480421092039ce76800b108424800bf8be9f8be9,0x42108021084200040581290080202400380e0000001005f68842100621036218200280a0103e310900fa042181620084038840100e238042108e0f8040103e0,0x21087ed085410842108421084210a421fa82138421f84212842128421084210842108422124021240739ce70084211c00581a9008020240081c073884210802,0x20080000002008421483e248040fa5203a520fa4e0f80a02812012420084404a40a4a9a9fa94d535aa5252a294a5294a5294a52942108421085410842108421,0x29fa0a81084a52fc3f08be2a07e1284a10842115021488214812907d494a9ad52400483ed0294000000d7c1fd042d0854908009487e1f8400fb421480214a400,0x3ee087e2087e7087ff087e208421f8421f8421f884210bff10bf4fd054150bf2fca2288bff97f40d03410681150340d021294a10a842a3442a0842a0842a1e82,0x290a4220b82e08822a042e1042e139c2ffdcefffff7084e2fcbf288aef97ff2ffffffc3f087e1fb83f0fc250843f08421085c10842108421087ff0a821fb421,0x3e212a8da7c5410a9f6fd421085f153faffe8e08a8e08a9f10422a08217045470454704547045470854708540842ea0a8ea0a8e1168510a82151214845f15029,0x3e000401007e1080410002008000003e00fc5f68bfffb54769fe717c47535aaffc42ffcffd6be7709c2ffc4e1384e138496a55ffa4fa49d3f4fc4e708421085f,0x7a081f014050081f10a9f4880107da10841f6842200840fb44208807ffce70840101c2200040f81a50040107c0000000d1c073fc3f0fc21f87e100821f87e1,0x21f8421f8421f8802103ed108f43d0e2008140340d00800f801a380f40d0341042100a81a06810028008022480010040000001007ed10840fb4421002101e82,0xe21084affd4210847fffff387e2087e2088210ffe20843f1043f1043f1043f1042108441084210842108421f87e108821f8821f88211043f1043f1043f2843f,0x2a0a83f0854108822a7c410fc491043f17da2fffed51da738847535aaf885f3ff5af9d21487ff49c290a429088220ffe21044110441084211084217fe212bff,0x3f0843f0843f1084217d4212a9fa0a82a7ffffa94210854fffffa0422a342110681150340d0340d02108842a0842a1e82a7e82a7c45a1442a0854507e112854,0x4e70bea7395ffa9c21395ffa9c213a1ffc3ff68421f8421f87ee0fc3f0fc3f084210842e084210842108421ffc211042e087e2087e7087ff087ff087e5087e1,0x3e729ca7394bf3ffe72955f3d1bf3d0ff1505f3d0a52fcfffd3f439e873d0f4fd3f43d3ff2fcb40d0540d054d17e53fce7a14bff94a5294a7a04a9f84b42e8ae,0x3e5fe8bf3ffe7fffff2fcbff94e5fffe7f9ce739fffffffffffe73fffff97e5f9fff3fcbf2cff3294a5397e5f97e539ce73ffe73ffe7a7fe7a1fe7a1fe7a17e5,0x4e000417080100840280b3980050152002400480204802001405febffffffff97e5f9745fffffffffad7fff297fa2fcb3fe8a529745d17fffff5fd7ffffffff,0xe2100e2103e207c421041f0884204d2207c1f683fffb54769ce001c0d028a01004501c1fd03e7f9d406b5a0528a501c1fd7c0738840709c2f8be007fff1384e,0xe938689fff5473a8200840fb44239ce7100020340d1140500800d1c073884210842003e210842108400080501449000a028000000a02fda21081f68842014a0,0x3e9100e239c5ff9ce7a1e8738a82389473d1a73d0e738854fb7ea38847a68e73d0b4d1ca73d1d4750e2a08f4a52940d0540d054751d44b52a3e8e7a1d27a1e81,0x423d0f411c4200a80681a000000d1c07a0a82a084000a94a52820028048122480070500000002053ed10840fb4421004201c54f80a028040f8854083e115040,0xe73d0f451ce738a8239e873d3edfa8e739e9f39cf42d3e729cf4551b439e873d294a503415034153f4fd14d6a8ea3d0e7a1e813a4e1a2bff5514aa0802103ed,0x1ad1345f695ad695aa69fff87cee7084e7085f6fc4d1345f6fc41708417084e1384e138494b5a94a9ad525290b5290b4ea49d2a4a84e708e739cff51ce739e8d,0x1aa3ff5af9ffff8be2f8bfff89c2709c2709c270bff4a5a951f493a7e9f89ce17da217dad6fda2108426b5aa69ced69cff3b44d17cea69ced69cea6b5ad6a9b0,0x1bf57dbf6fd4a6b55f57dbf6fd4a6b550ffe1fffd5f6fdbf529ad57fffffe10ffd5f6fdbf57d4dfb54afabea82beafabfffb7e7f8be2f9d4769ffff8be2ffd4d,0x42f9fffffcff1085f1384e1384e17fe93fd274fd3f139c2fffed3b5475354d139c25252dfffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x1b00080207c00d1c073884217c421080207c421084210800101204892001c070000000802fb44210807108071081f014050081f1084107c221081f48807108ff,0x6884207da211ce739c4200807101a0]) (hintWords 1024 51 [0x983ccf3368980fc980fc3f260e83683f0fc980fc3f0fcf20fc3f3c83f3683f2603f0fdff260981ec3f3687b0fc3f3684812048805fe120f1368da12048260f0,0x3c0f20e1b20d8320b82a090280c1ca0834e0781a052320408c5314c5314c5314c5314c5314c531ca03808f53d4121b49224892248923cc983cc983d0da3cc98,0x40100401183c0f03c8643c0f03c0f03c860fc3f21785a151a4ad852130f03c8483c0f054100400f03c100400f03c846100f03c0f03c0f03c0f03c0f20f0f03c,0x9a0e49a0e49a0e62b8aa291b0928a20725a0d71e27898928960a114922489224a0d2b62488d05416228862087e1965206115e587a1d870968261b864548161a,0x2211322e130692308c130622749d8a49224a2085a10274621304c188481208c2308c2749d8b4390e4891862c0e43941c9a0e49a0e6282483987c390e4392689a,0x20b8d8691a62b8910a424698d6342322a88e1b150481204812048120982604812048122333e4f93e4f92b4ac8c8698b0de1a617374698c62587230889088bc8c,0x1091b48c1a63a1a4722306a8e4974346989e1e8306a8e0698de342fe332fe321a6301a62f8ba2d86a1884a0e822041aa0379a361a4698d10c0450b8123189a1d,0x401f8401f86946d1b8fa3d1a4690f03c0f03c0f03c0f03c0f03c0f03c0f03c4503c0f03c0f23c1a4691a4691a4691a511028691a51043e3b1a48c1a50e43869,0x6994a5110040102500f03c2583c0f03c0f03c83c3c93e4e9364c92d054150392a499224791896902098190379e45911053f0fc90e423f241902058fc7e11840,0x26398a619825f97a5d41a5c96e5a82a07116409647e1004010040960463ea570f03c0f2400f03c0f03c0f03c0f03c0f03c0f03c0f03c0f256956541a65311613,0x23d1a46923110398842126510040100401a4461a4690f03c0f03c0f03c0f03c0f03c0f03c4903c1a43c0f03c0f03c990403f069100401a48c3f06902869100fc,0x699a4691a46941ce61a4691a4691a65a95e469063e1a46944668464691a51099ddb6ee661a46921069210842108c1a4e61a484210842108441c841a48c44511,0x25c95649922431a4692308c9b4699b069230691a4692308c1a65b962479091b1a48c4988c2308c2308c231193986941d0739907230691a4699ac699a8691a469,0x691a48c9d0691a48c1a65e1fa4c912793e4f92308c1f8f93e4f99e2771a6761140a2b2759d0f93e4f93e67392a721a4dd9c6701a4699bc699b8699a4692308c,0x8c1a469994691a6641a86a1a86a1f8698ec691a63a1b47d231f91a47e6b50b1a4bf9e0bf9d4691a6731a66f9ba6c9aa5f9765995a519364b9160b820697a27a,0xbfa0c69a0869a04699b4bf1a66b99a809fe7e9f46a1a86a1aa3f1a4698f27c1a67b8ea002fcbf7e9ef1a4697a5dc741bc6b9099e8bf1a4699e4691a4691a469,0x27a1a66193c6a1a686a16351a4691a48c230699824e83072230691a46a1a8692fe84])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_3 := [[L,FP,HB,JD,KL,MV],[FP,HB,HE,JD,KL,KT,MV],[FP,GT,HB,JD,KL,KT,MV],[FP,HB,IS,JD,KL,KT,MV],[FP,HB,JD,KH,KL,KT,MV],[R,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LK,MV],[S,DG,FP,HB,JD,KL,MV],[S,FP,HB,IO,JD,KT,MV],[S,AM,FP,HB,JD,KT,MV],[S,FP,HB,JD,KL,KS,MV],[S,AH,FP,HB,JD,KL,MV],[FP,HB,HT,JD,KL,KT,MV],[EL,FP,HB,JD,KL,KT,MV],[FP,FS,HB,JD,KL,KT,MV],[DG,FP,HB,JD,KL,MO,MV],[X,DG,FP,HB,JD,KL,MV],[AH,DG,FP,HB,JD,KL,MV],[DG,FP,HB,HT,JD,KL,MV],[DG,EL,FP,HB,JD,KL,MV],[DF,FP,HB,JD,KL,MV],[DG,FP,FS,HB,JD,KL,MV],[FP,FS,HB,JD,KL,MV],[DG,FO,FP,HB,JD,KL,MV],[DG,DL,FP,HB,JD,KL,MV],[DG,FP,GK,HB,JD,KL,MV],[BX,DG,FP,HB,JD,KL,MV],[DG,FP,HA,HB,JD,KL,MV],[CG,DG,FP,HB,JD,KL,MV],[DG,FP,HB,IO,JD,KL,MV],[DG,FP,HB,IO,JD,MV],[AM,DG,FP,HB,JD,MV],[DG,FP,HB,JD,KK,KL,MV],[FP,HB,IL,JD,KL,KT,MV],[CR,FP,HB,JD,KL,KT,MV],[DD,FP,HB,JD,KL,KT,MV],[FO,FP,HB,JD,KL,MF,MV],[FP,HB,JD,KL,KT,MF,MV],[FP,HB,JD,KL,MF,MV],[DI,FO,FP,HB,JD,KL,MV],[DI,FP,HB,JD,KL,MV],[DL,FO,FP,HB,JD,KL,KT],[FO,FP,HB,JD,KL,KS,KT],[FO,FP,HB,JD,KL,KS],[FP,HB,HV,JD,KL,KT,MV],[EI,FP,HB,JD,KL,KT,MV],[FE,FP,HB,JD,KL,KT,MV],[DF,DL,FP,HB,JD,KL,MV],[FP,HB,JD,KL,KT,LL,MV],[L,DL,FP,HB,JD,KL,MV],[CG,DL,FP,HB,JD,KL,KT],[FP,HB,HZ,JD,KL,KT,MV],[BV,FP,HB,JD,KL,KT,MV],[BX,FP,GK,HB,KL,KT,MV],[FP,HB,JD,KL,KT,MK,MV],[U,FP,HB,JD,KL,KT,MV],[FP,GC,HB,JD,KL,KT,MV],[EQ,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LD,MV],[D,FP,HB,JD,KL,KT,MV],[BX,FP,HB,IO,KL,KT,MV],[BX,FP,HB,IO,KT,MV],[FP,HB,IH,JD,KL,KT,MV],[BR,FP,HB,JD,KL,KT,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_3 : LevelN true n52_T 8 n52_d8_3 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 6796 (hintWords 32 102 [0x100021084002008400080000802000001020080040042001428ed3a9ad51fff87cee1384e1384e138496a547fa4e9827e27385fffda711c501405f10be217fe9,0x2400404004010000020420090240810009042009806318c008400300c0000007fe0f9d0012100121001010018100121001a1002810010108420024210042108,0x20004050040500400080221104920c631906320320c90002032300c612048419024204812048020423204232208320483204232042320405204032042400401,0x401508024814769c02100050140201400014a0294a5600a5480a0100a0580a5d80a518021004411004100441104002a0052a02300020094002800008020,0x631806310c0a18c0c18c1b00c0200c010841f07c000001f18063283e02806008c2300c2008c6118d0018d011802000c010052001c0000420084600836008000,0x4739ce210845294a5294a5294a528421084210842108421084210842108421084210842108429087e20846108761084a1084a108421405010842109c4012403,0x36019f69180021000d5814d281a028120000000420081c2110422400624046000820088220800200420085200818008120024000040100000004011084217da2,0x100401000000040152c0b480e0480000002008022024010ac010a4010a4010940101401004010840108420fa4200843f6884010920fa44060040fa56069d67,0x240948120165f97c12048e501405000000024090240940059700597ce5014050140500c0596c0590c0597c05914a051d6701405014a029421084210842000401,0x50140000000f83fffffe0ef405397bfff7e007e002ff802ffff280a0280a0283202ffe02fca506c05ffc05f9fe0fcc00280a00000739ce0ffc053965f97c1f,0xc000806300c64800900006018000000601920618cc07da637d290240d3240d3240d0240d0240c3300d32d60ff41dd000501400003fdff41df83e00141f07e05,0x23110a22124428fda210a2c10851388513885157c5157c51144511445158a3f108428fc4210a22109a759c074800d5814d0000006be099cc6118c2008c0308c2,0x847208822088220884102108424084240842108421091084202409108410e739febfb7ff3fce788a2288a228fe224c5713c4f1fc7f18c6314884210842ffc42,0x8120c6320c63264652146320c644046448c24708826118c630821118c630821121ffc3ff4218442184410682209f7208846c8840c884148847c884110c22088,0x16b0ac4220a6418c63190631932b5e48210b241e46318d41204641048409064090240902448561f90221106118521484640a424fa8631938c18c64f886419101,0x1705ad708421082d6b5ad7f5fd6b5fffffc21082d6bfad6bf896b12d615ac6bdaf6b1ad6b2acab52c6b42d0b1ad2b5ad6b5ad4b52d6b4a92a4a92a4a92a12c2b,0x879fe133fc9f20424f93e4f93e4084210903f0fc24084210842127fe4fac9fb903721c9725c9720484204811056b5ad6b5cd6b5ad6b5ad7f5fd6b5ad6b5ad70,0x24fac8bb93f727ee49dc97b9088220841085f55eeb27d775dc9ffdc9ffdc93b9485bdc8b590214912909021207eb207ea22bff3fc81f87ff22bff51481f87f3,0x17c59cf05ad705ad62139ce708421096b5acf712cf712d651157712c41104571056912d6112d6b57d7ffad6afcf5f9fc24090240902409121587e14852148481,0x2108421084240fc3f09024f87e4fac9f99344f92048103f20481205640b82b3aceb5ad67842103b84e1384e1384e12d6b59ee93a6e9b89ce12d6c5b16b59ceb,0x8b5902149129093eb22e64fcc9fd127027e640ac8122c821082122bff52bff5427f84e61fac81fa881ffc81ffc81f9481fcc81f93ea27c9f27c9f2042408421,0x3e9d26099a7e9ffe6bd2feb82e0b9ae6bfcd2afafff5ad5f9ebf3fa8240a88120481204890ac3f0a4290a4292052127d5f52c9f5fd6a27fff27fff24fe5217f3,0x12b5ad6b4a92a4a92a4a92a4ac2b5ac2b5ad6b5cd6b5fd6b5fd6b5c16b5c16b5fd6b5fd6b5ad6b52d6a5ad4a9ad735427f84e7f52feb57ffffce109a7eb5fd49,0x16affffffc21ffcd6b52d4b52d4b52d5f52feb52beafaa0afabeaffd4bfad4b5ad6b5ad708421082d6b5fffffc21082d6b5ad4b5ad4b5acab2ad4b5ac2b0ad4b,0x2108421084210842b084210842108421085210fc210fc21094210942108421084210842152d2b5fd495a96a594a52842108541f854152d6a52d6a87ff0ffd4b,0x1610ac0108020080000002008421d2520fa520800a028120fa420085205ac1f525604ad204812000000480204a41f4a40b0241f4ac0a5ad45294a5294a528421,0x8bfa89fffc9fffc81084a52403f0fc3f0942509021224810a7e127e0484c9f24c90214842109322c9322c821094b5a8105814a04200840215842a0fc3f08010,0x2108421087ff0fe1ffce1387e1029601ffc21705410fd610ffe10ffe10ffe10843f0843f0843f5843f9843f87fff2c0b02ce65ffc240902409021290a10aa0b,0x85fa88b59141f87e150541f848a08544490214fc2452c9f513e451144f914422884511645116410850ffe05f96132ffe5ffe73f87e1f87e128421f842108421,0x14b52d4b52d4b507e1f842e0a821f843ff843f8043f2843f087e1087e1087eb087ea087eafffff87fea57e10fc3e10ac8b0842409024090210ffea27fea243e5,0xa9f84a9f84bf2e8bf8421384ff0fcff0fc0a584febfcfebffe13f9ce757fea57fea8421084161087e10fc3f0fc3f084210842108421084210ffe10a96afffea,0xbf2fcbf84213840a584e1384e1387e7387fffffe1f2c0b0297ff9ffe52abebfafeaf94a5ffff0fffffffffffffff99665f87fff87fffc0bf2ffe52ffe5294a5,0x16af9ce72c0b087ff0f94b3817e5294a5d1745fc2109c2052c2709c3f3d43ff87ff3fffff2ff4587f502c0b087ff0ffe70ffe1f99665ffffffc0bf294a52fcbf,0x1080a14a5fd7f5a94a5afff5ad5f87ff0f97f0f97eafabebffffff87fff87eafc3fffa96b57d4afa7e152541fabff57d4afa96b5a97f5abeafad6a52fea5fd7f,0x18e739c561585715c5ffcbffa1034210c421024210e4211b42103421054211f4210843108421084210842108420210842108421084210842108428421080a108,0x32328c61090232108420481204812042108481084810842108424084212042322023204832048320423204232042520423204240842440424739ce77d8e7318c,0x2308c6118c2508d41f87e709ce118423084a1284210854318d8318ce318c4318c210fc65294a318c680a023184231ec610884417c8318c6418c856172411485,0x2108421084210b42108421084210842108421086e10fd4109c210fc21094210942108421084210842139ce7e1d4318c6318c632fcbf29ca72fc6518c2308c23,0xe708822404624046208442084420882209422485615882110821b882110821384e1284a10842155d4dbfd4a6a9ad52af7514a5294a5294a5294a10842108421,0x4110441104a115c370fee1f88270dc2509421084221304210bed10842fb442109a21042139ce7d88621086238842108e22acad294422954229442295422c0e5,0x2108429087e1087e1084a1084a10842108421084210a9695afea4ad4b52ca5294210842108421f8541f8bed17fff6a8ed39c42395a551445517ff2fce110441,0xab2a8b3f96730ac2a0fc3f094334856148521284a108421fad6bfaf4bfae052ae610ac3f5fd2152d6a294a5294a529421084210842108421085610842108421,0xc04a400000002940528021004210840008400080000802000000080210042100421094200042108421084214812007d2902409000000040100520f852152d6a,0xf0240000000840108181f498c90012601be6f980082406024060240907d2900006018000000601920f88c6129260240237d2a4814651a0f00146338ce3196b,0x1014050842109d712f83d2ff71fef1be649be6f99e6f7d3f37fff49926499e6798c631be9f9bfffa8df370de799fe31be6f98dfe19290241a4f1290012903c10,0x18c739ce6318c739ce87ff0ffd081a10862108f89084226e42108da1081a1082a108fa1084218842108721084210842108404210842108421084210842142108,0x240846411084190240902409121607e408844184614852119029093ea18c644042124c4320c9f10c8320c6320c63264652146320c644046448c24739ce6398c,0x3ff568e739ce318d231fffff8c631a8631b0611cce318c7f10c6318c63f8ca328c6318d0340c6308c6348c2310882f906318c831933963339208441e46318d41,0x3ea4a749483e94820048200483e9483e94816b07d495a409000000240907d2907d2901ce73f0ea18c6318c631fffff9ce738fe318c6318c6318c6318c6318c69,0x421200312043000420084210800101604a401008010240010000380e0000001004a5ad4082c0a502100420a52feb57ffffc00082d2b58129024090000002409,0x2004820048049701c91012907d494a40900000025204a41f4a41f4a40113002124021004907c4201ce73ec031084300042001606940201409000000020701ce2,0x3e1f84216043f0fc3f0fe01f843f087e1087e1087e1087ff5043f535aa041a05281080210529bf6abffffe00041a94a4094812048000001204a9293a520fa4e0,0x2502003180200a40048000080290001f00c6018020187fffffffffe1084210f87e1f87e1f87e108421084210842108421ffc2157d5fffd4afabeafabeaf8541,0x3fb084212842128501085014042108437100490286a180620014050000003ff07c690312c0292b0080202c0306d3b00c680040507c0118460184011846100068,0x10842108f8be2fffe3f8fe310ca5294a5294a5294a508421084210842108421084210842108421084a1084210842108541085810866b08421f8821087e308421,0x24b90421106738ef7bdc82110422098418c6320c64411042108441104190642108418c831911f204210848108481084244208408488421044208842108423e3,0x8118c891848213082134821104d20c6438ce3d90631086420c44cb72d2910228be420842f907f39ce311044410a44106420c841906419044112f7bdd2408842,0x1084002840042209a418c6320c64ce739208441e46318c64190842106419064192f7bdee41084418c63bdef720c64fb4631938c18c6410c8318c8318c9918c63,0x1c90298c501ce00180c800000339067280a0200a0080a028000290042c0042b00402004030043b00423004050040102108004200802100020000200a40000400,0xa5294a540501405014050140501084210842108421084a1084210a108407ea08421e30210866b08421f88210846108761084a1084a108421421080850845dc0,0x32c664a2188a2c884210b223e4e739d02409081890818908121024090240902b85814882110821b8822104e1386e1b8428407ee63bfffb19ffb9df294a5294a5,0x108421084202108421084210842108421421086210862108121034211b4211f4210840508405084085c6084217da21084213448420ec61f6218842188e210842,0x3e31fe5f97e72ffe431ca5f1ca4390e52ffe5fffffffffe31fc7ff8f23ffc631ffe3c8fe3dfe5f97c42109826318c108426318c108423fce739d084210842108,0x7f1ffe3ffc7f97e5f9cbff90e5f94bff97fffffffff8ffffe7ff9fe5f97fdffffd3f8c63f8c63f8c63f8c6318c6318c6318c7f1fc7f1fc7ff8c7ff8c7f18c63,0x1c070060db9c018dc0280a09802308c201842008c2308003720230201f70c60585600cdc9001c070001004000006300c0e080690fbffffa7f1fc731fc7f1fc7f,0x80200852008580087ee08020f88204006008760084a0080a0080204050008421038401240a1ac6900dc200160501c002400d68131b80c7380a72020083e2,0x708024814358c03100050140000005280a5084210042008421080010042b005c1000200800100400]) (hintWords 1024 51 [0x6212449124491244946d1b1249212449120490e4390e4390e4390e4390e51124a02a2d090468a430481204812092248921a48c1a48c1a46a1aa7aa268820687,0x7e1552734c7e1f86e1b86e1b92e0492da303b24892248922b89214c5314d2a14c5314c5314c53a2c5314d094b12ba28694a849124491244912449124621304c,0x681a0681a0681a0681a07e155314b460180f6180f6180601f8601b28d1c9301800c180681a0551552f1a06803055154681a0911a0681a0681a0681a0681a068,0x721b46d1b46d1ca8f34c7e6c46e34c7d180603d8603d8601828e1f8721f9331800c030604b4f63d87e180ac3d85515455154911a0681a1321a00c1a0681a068,0xc030604dc72181364d472181344d0d31fa914246d0e8d3a3c691c8d31c8721b86e1b86e1f8721b6911c8d37ec721f9b2424811b86e1b86e49cd31f87e34e90,0xc1805515455180f615455180f6154551552649a93a48681a0681a0681a0681f855154911a0681a068030684e4684dc681a0681a0681813618137181354e060,0x8d180721808d234601808d234601806015455154551a0681a0681a0681a055156901a068030684fc681a0681a0681a0681a060154603d855154603d8604f860,0x1374dc72a5694775be1c91123472180ac234602b0d3234d32346023460500d32346034c604dc604dc604dc604dc60a486018138180604dc6034e01180ac23460,0x60180604f86018060180ef1806018060180ef3bc601806018060180ef1806034cd3498d31c91b34cd34dcac501402b14034cd31c872500ac1c872a4d374de96,0xd30300a0e8d3a3d0c424691a86a8dc69230690300a1a8698e92e23048120482603a1207ea5c922489224892180d3180ef180ef3bc60180ef3bc601806018060,0x4812048260981204812048a7c481f87e15a9e2489224892a74921f94350e8fa729ba6a99a3e8a1aa348e8c029a975107e50d43a628a1aa8f08cd34b92e1b86d,0x14c5314c5305b5354da405b16c5b16c5b5314c5314c5314c5314c5314c5314c1594c1f94b52d4b52c8c8ec721b5091f94a5294a52a8f34c7e1fa911a50912048,0x3708c370dc370dd52546a40d4350e06c0e86c0eaa3a8aa1544922495008ca92a0a92a03a0e83aa80f1050922494e2509216d4d5345b16d4d5345b5314c5314c,0x3726837268375543703837550370dc372689b2686c26c6c268370dc370dc370dc370dc370dcc726e928f49a1b0370dc9b0dc9b0dc9a0dc9a0dd530dc370dc37,0xae0280a1149a26c9a31c9b268370dc370dc37a99550dcc726e938f89aa94370dc9b0dc9b])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_4 := [[CI,FP,HB,JD,KL,KT,MV],[FP,GR,HB,JD,KL,MO,MV],[AH,FP,GR,HB,JD,KL,MV],[FN,FP,HB,JD,KL,KT,MV],[DJ,FP,HB,JD,KL,KT,MV],[X,FP,HB,JD,KL,MO,MV],[FP,HB,IO,JD,KT,MO,MV],[AM,FP,HB,JD,KT,MO,MV],[FP,HB,JA,JD,KL,KT,MV],[FP,HB,JD,KL,KS,MO,MV],[AH,FP,HB,JD,KL,MO,MV],[FP,HB,JD,KL,KT,ML,MV],[FP,FQ,HB,JD,KL,KT,MV],[FL,FP,HB,JD,KL,KT,MV],[FP,HB,IR,JD,KL,KT,MV],[V,FP,HB,JD,KL,KT,MV],[X,FP,HB,JD,KL,KT,MW],[X,FP,HB,JD,KL,KT,LE],[FP,HB,JD,KL,KT,LE,MV],[FP,HB,JD,KL,KT,LE],[X,CC,FP,HB,JD,KL,MV],[X,FP,HB,IO,JD,KT,MV],[X,AM,FP,HB,JD,KT,MV],[X,FP,HB,IQ,JD,KL,MV],[X,AE,FP,HB,JD,KL,MV],[X,FP,HB,JD,KL,KS,MV],[X,AH,FP,HB,JD,KL,MV],[FP,GE,HB,JD,KL,KT,MV],[EJ,FP,HB,JD,KL,KT,MV],[FP,HB,HF,JD,KL,KT,MV],[AH,CC,FP,HB,JD,KL,MV],[FP,HB,IK,JD,KL,KT,MV],[BP,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MN,MV],[FP,GG,HB,JD,KL,KT,MV],[EH,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,LF,MV],[CG,FP,HB,JD,KL,KS,KT],[CG,FP,HB,JD,KL,KS],[FP,HB,JD,JO,KL,KT,MV],[AY,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MS,MV],[AD,FP,HB,JD,KL,KT,MV],[AG,FP,HB,IO,JD,KT,MV],[ET,FP,HB,IO,JD,KT,MV],[FP,HB,IO,JD,JO,KT,MV],[AY,FP,HB,IO,JD,KT,MV],[CW,FP,HB,IO,JD,KT,MV],[BD,FP,HB,IO,JD,KT,MV],[FP,HB,IO,JD,KT,MS,MV],[AD,FP,HB,IO,JD,KT,MV],[FP,HB,JD,JQ,KL,KT,MV],[AX,FP,HB,JD,KL,KT,MV],[FP,HB,JD,JU,KL,KT,MV],[BB,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KO,KT,MV],[AK,FP,HB,JD,KL,KT,MV],[AO,FP,HB,JD,KL,KT,MV],[AH,FP,HB,JD,KF,KL,MV],[AF,FP,HB,JD,KL,KT,MV],[AG,AH,FP,HB,JD,KL,MV],[FP,HB,JD,KL,KT,ME,MV],[T,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MM,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_4 : LevelN true n52_T 8 n52_d8_4 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 7286 (hintWords 32 102 [0x425b8708660370c6e18dc21b84318c6370dc34ad8b62d6e1384e1a9234e52a1b9ce50c631b9df13842121ce18dcedb8635b8ae2b9ce18d0e438630b9ce5b82e,0x1844211920f2318c68220884110441104411c320c64fa064190641906440c810842122108204210842109108204810848e139c29adce58d835b86e10d6c62dce,0x1c2161c2161d8161d8161c2161c216042c2d8c5e149c27e9561c210b02c384e10b0b10b0212c585884210b08120581084210962121044308318c63221082318c,0x81084212042208481084250842109108420970848c0849f5848127c41204830849b0848508485084812208820488421786616c62f1087e1816058c631816058,0x404421002042c204292048309024fac240876408464080a4081240910441024420171105f2298c39042214a5290a5214a5294a822081210892208822088,0x2108488413ec18c8318c9f40c8320c8320c881902120424b88824914c61c821100c028800101af83e7411042048409104411040100100424083e20808008029,0x7ff8fff1fc7f1fe5f97e45f9fe594cf23fe5f97e4391e52ffe484110c20c6318c884208c631844211920f2318c6822088411044110441021084244210408421,0x3bfffffffffff87ff0fff7ffff7f877b039cfdfffbffffe7ff3e7fc3e7ffff338c63cfff029cff2ffe73ffe738fe3d9c7fdfc6338fe3f9cff1fc6787cff18ce3,0x8820c970b033207e221c370dc370a4810a6e121108243fcffff0fffbfecff9cf73ffc0b9ffcbffff3dec3fdff610fc3f9ec33dff7fdfffffd7cbfffcbf9ffff,0x195f92e435d243992649926256a4f88829920c61c821132c64082108443fff9f9d506118c510a41904459067d937f19108420882132426488220884110822085,0x5f17c6288857147ecad584656ac208426348c6319f232acafc843b48c631936408cab2b3211ad21e7f84cf5a92b52318420c84192a4a92a4a9186330c649195,0x18210bff6084c6318710be2f9c4c6319010be2ffc47f9ce73fc5f1085ff8be2f8be264591bc45f17ef13c4f1bc6f18fff16085f10842f8be3108421084210862,0x18c633641b18c190821118c6314c2918c2b144208443c21081d08221044106441064230846110441104411810b02149021630245102d110e1b86e1b84884105f,0x23080034818960149fad20101010040306d3b00c690140507c030202800c60080290081f124000040100000180201846302108fb0422084c2306461044fb164,0x2108421084210dc210b0210fd610a03f1042108c210ec210942109421084280a02108421b88024814368d201dc400340a05c004801ad03e308c230806108023,0x1c31a1c31a1c31ddb784ee2f8ae3fdc77cdf29b8729b8723738771245f4a86d19c62194a5294a5294a5294a10842108429084210842108421084210882108421,0x631906319323290a319063204632246127c4d14db01b46718879ce73910842c8c79ce7e3c8f3966599564b9408425e463de77918c631b86e1886218c631b863,0x6319323193231906325c6325c63208441348318c6320c632658cc904216483c8c6318c8320c841908320c8320c97632f72084220c631def7b906327da318864,0x632646320c64b8c64b8c64108826906318c6418c64cb19920842c907918c631906410c8320c8320c8320c97632f72084220c631def7b906327da31886418c64,0x6ab8ef9ba86e70c42209a418c631906319339ce48210b241e46318c641904320c8320c8320c8325ef7bdc821088318c77bdee418c9f68c7f10c8318c8318c99,0x14d18dac18f6d18f6d18d471b443ce5accb14d2e5ad2e54d5b44252c7086603738637386343863438636086c10c6318dc370ef76b2ec535370b5370b54b1344b,0x3e8193e268bed50da3f9c7f10f2dcab3f10bea1fff9f8dc370fe21fc4318c6370dc3bb6eafdc5f15c7fb8ef9bfc6e70c631fda21358217dad5b10263042fb56b,0x631fc6518c631b18c60f2318c682208822088220810842108421084244208241108221041a082411082210442081413ec18c8318c8320c8320c881902120424,0x3273fff938c6318c6318c7918c6318ce318c6318c6318c6318c7fffe133fcff3ff3fc8c6318c631fe0318c7ee0c6319c63fe46328e6518c6318c6318c6318c65,0x70cf73dc8fe3f8ffffc27feffbffe7f91ffe387ff087fbdfc06318fff1ebffffe19ce47ce67391ff3dce4a32e723ce465fe47af947bcfc7fcec67f9ff33e739,0x17327fe4fe882109c4713e4f91c471104220844ad6afe93f4e539b91374908e713eace4995e49f27c99290b927f245ac974912927fbfecff9ce739cf7b9cfc7f,0x3f7bdeff39ff7bdeff10bed1084217c4238bf91085f4090217c4215c42fb442f8842ffffff8845f9442f885f10bf717d022ffe210beafaff95af3fce739ffd64,0x10427c9f2388e225ac67db7226e927fe9fa7e9991ce27dad6b09c6358d23184ffda4ffda49fda487da45ac9fba4894b487f9ff9ce73fc9ce7f8be2ffffff8be2,0x30812042c0842b885f68842c3042160f8160f8163e21620216042c5c42c5c42c0902163e2108581084dfb3ff27dad27dac64da46b7f327e7ffcfee711ce22084,0x1f4050800421004019882000401000200a400004004050800428400f8663ec6371f39cf816058c631816058bb197c1cf8bdef7c085868858108e2c7c4210842,0x250040500401021080042840042009205318a008400300a0000006be09e901404010a020405014000110021100211840107c410040300422004220040500401,0x102088401240a6314010800280a000000294052a02808028020280a000080200882000401000200940000400421000a4010b0010fc410041f1040100c010ec01,0x18c6298210850842108210810be210842188431084c10c4c1144510848409081204240848120481204840c4840c4c0b02b104420a4290a429088410b04108588,0x5f17c4c8b2278a6298a63177fe28884ef884ef884ef884ef884ef884ef885f145df145df60842108421084317fe31444258a2210842108536084c631821084c,0x1601836c60063600a0283e00846108c030802308c2000d8808c0807d831b001030290081f12400004010000018c03030201a42c6318c63187842103fc5f17c5f,0x2108421084210b0210b0280cd610843f1042108c210ec210942109421084280a02108421608026018360c031000c6014c0000006be0f8d00085806318010040,0x6419064110446318c4902210824b90421106738ef7bdc82111826098c60d8350c43294a5294a5294a529421084210842108421085810842108421f882108421,0x2008420004000040148000080080a100085080204c2084c20844130831918360f6418c42190831118c630a4108a2510821107039ce311044410644106420c84,0x21085084202142117701c90298c501ce00180500000035f07f480a0200a0080a028000230042c0042b00402004030043b00429004050040107d014200108520,0x14a73945294a5294a5294a52a0280a0280a0280a0280a8210842108421084210842508421085084203f504210b0210866b08421f88210846108761084a1084a1,0x42188e2108426b18d288422894210842508f039ce740902420624206242048409024090240ae16052208442086e208841384e1b86e10a1015394c77d4a5298c,0x952548a218ce1188a2195f27cdf37cdf311d5aa88e27c55a89c2a9064157ed7388eabab0755ceab9d551aa6754626084217da210842109a2121083b187d8862,0x3f5857ff51bea328ca328ca31bf5afccafd7eaafebfafa1587ebfe57e6a9bf57308a2384e128846b48a2384e128846b490842108548e2548e211a32388325495,0x1b06c000001bd8363083602836050d4300ce01ec63f8d1b1810018f6000c050152002400180a500ca518c1b0001b000a02abff52a10543df87bd5ffff5557f5,0x2508421084210a8210b0210cd610843f104210fc610843b084212842128421085014042108437380e906c7b1807b06c0cdb00adec020080b0140129760f8f63,0x4318c63188621def7ba4411084115c4210843dec7bdef631087f3fcffd6c7b1ec7b194a5294a5294a5294a108421084210842108421084210842108c2108421,0x6318fe318c681a063184631a4611884c1084d108421344318f63d8c5b1146217c4318843188431ef7bd94421145b1084216c43def7b188621a0431a04318863,0xa3f8c6318c6318c6318ca318fe328c42109a218c6310c6318f7fdfc421087f18c6318c6318c6318c6318c63bfff7b88421086318ffbdfc6318da318d8318c43,0x243916452c8ff3fe67dff7fdffe718c6338c6318c63f8c6318c6318c6318c6318c631ffff84cff3fcffdefe318c6318c7018c7c18c7b18fff18ca328c6318c63,0x5014e739fe7294a5294a518c6318c6328cb21c8721c872916522c87219645914b22964591645296432965294a052cb852ca67294b2f9ca52cbe52946528e45,0x3e0d839bd821bd80e0d820006c1b000002836028360d8f6300f60294bbdefe3f8c03383fb1836018ffb06c031ec63f8c05017e007c0018c1b0001b00c0528ca5,0x363d8f63d8cbb2c8721c8721ca45948b21c865916452c8a5914b229643294a52ca5294a052cb852ca70294b2f9ca52c8a52c8a52cb6528e4597e45914b2f9c07,0x6300c60f8c6318c6018c031806018c6318c60280bf000e00000000ca5180a50140580c60e0c603806038060ffc60294a318c0318c1b183e7f9fff294a5294a5,0x6318ffb18c6318c6318c6318fffffffffffffdef7b18c7b18c6318e0318f8318e0318ce318ffb18ca3f946318c6318c6328c63f8ca339c07f801f07c0000063,0x363def7bd8c6718f7bdfc7f1ffe31efe31fc63f8c7ff8fff18c631ffff87f65fefe5dccff3fcfbdef63dec63ffc7fffffffef7bdefffd8c6318c631ec6318c63,0x6318c6318c7fffe133fcff3ff7bf8c6318c631c0631f0631ec63ffc6318c6318c6318c6518c7f1947bff37bfc367f9ff338c63def7b2ef7f2ff7bdefffdef63,0x3410080507c0a5ad40ba52907ffffa123020034cc00980a02cd6900120580050156b0240004c00280a7f9ff33effbfefff38c6319c6318c63f8c6318c6318c63,0x10b0010fd610041f1040100c010ec010940101401004080a00108420bac0b4814b5a8094812062d80524a50041f1240b00c1b4ec03481605140028000d6813,0x8108421204212042108488421012042109108229605a40a5ad404a400280a0000002940528421080210042108400080200ac200040100020094000040008029,0x103190632046322461238441308c6318410888430884308820d04413ee41108d91081918c630821133ffe7ff29108423e441104411042390441104420884111f,0x900c4220a6418c6320c64cad79208441e46318c64190442106419064c8c831912b5aa641084418c634e53920c6450c6460c6411064410a418c6418c64c8ca4,0x13b48020f89205814358d201dce00a460d806302c0a00000281202826006be098d4358c03381091810018c6318e6000c0b0266b4800902c03180604806300000,0x21084010802108420004010056100020080600802100000004014802160021fac20083e20802018021d80212802028020081014002108417380e90240c5b00a,0x6380fe35ad6b5acea3ac6a48d3ffa86a48c631ad7f12ce23ed6b18f6b62c635acab2ad4b18d0b42c630ad2b5ac2b51c074814358c03380050140000005280a5,0x302c3b0ec2d6b5e0e7c1f0a3dce7c27ff561cec2ce7c6c5b3e0e739c4716042c1ce259c4b3ad679ad6b58c6b18d671f0e35ad6b59ceb1c3ff80d6358d6338c63,0x775aef71084210c631fffff8c631b46310c6318fe328ca318c6340d0318c2318d2308cf83e167661873e042c2d6b5e20739f07c40f039f0ec3b18c630ec0b0e,0x581085710bed1085860842c1c58f8858808581605816058b8858b885810842c7c4210b021084d10c6318c6318c7f5afe210843f8c6318c6318c6318c6318c63,0x26004d204ac1f6a52b5826b4812048169001204a40004c00fa52049f07c7d6b6e38739f02c0b18c6302c0b175aef839f17ffef810b0d1085810b621604210b02,0x129bad20bad2048409603e9103e9581ab5b769183601a520ba6e94800d5814d2812028260482e0b812006be09e94d5b56dfa50918100fa469482e9ba520fffff,0x2108401080210842000520080215840008020004012800008001084014802160021fac20083e20802018021d802128020280200810140021084020052b603ed,0x1852210847c8410890ffe1ffa10443088411044108e411044110441021084244210809024084240842108421221046ac0b481ab5b409480050140000005280a5,0x420644218470882611032208827d0e2318c66c8842103210422318c]) (hintWords 1024 51 [0x9b0dc9b0e49b0e49b26c370dc920e43926c370dc39568370dc370dc370dc370dc370dd5926ea90dc370e559564370deaa08c6caa60f032a803054360d8a9c12,0x4d1304d135521284a248921284a1284a1284a3f849134491244a2484a124fe12610124fe124fe124491284a1244d134482484a1204a2484a128493f8fe12437,0x7e030adab40cab213aac1100802aac02008020095b56c0200802008020080200802008025740200802008a6570111e6a856c922489224a111284d2484a1355b,0xfe3f86cacd633f8fe120480e4390e43956489564390e559566b2abaadac6a729aaf58962ad6b4acd27acab1aaa8d855277aab0abc11582aa57d5f1faae8515e,0x1044110441104411044110441165410e5394e53947e3946c1b0e5394e5396b4394e5249641304c2749d2749d3f84c3f8fe858fe3f8fe2749d1304c1b06c2749d,0x2b01f9690fc3f1b03f409020fd684083f0fc3f1f83f5a03f40aaf59c3f0443f409021f904411044110441104411044110441104411044110441104412b541104,0x2b82985b16c5b16c5b2995f57eb815ab71b0d530a63ad96a24c931d262008020080200802008020080200802008020080200802008120ec0a1b00a258d859164,0x48120390e44856498260390e448120ac121712b048120482609812048121705b96f5babb3c4ea539271e479ae87e2996d5b4b1a42b9745b329aaf5b0792996b,0x9a269570e53d0e5574f4390e6a655d5755d57a593d0e6680e53d03954af8da12048122957f8485b9735b973af4c455956185565caa553a9499cd9af1f00e439,0xa028dd5d5755d5750e439120480e43912159260980e439120482b048b00390e4390e4390e4390e49a269740e4390e4392689a2689a56489566bf0e4390e439,0x92248925e40a1a80a5e08cb0ac11f47d1f47da607e3ccf33ccac49d69120481204812048120483ccf31204812048120122b80a028485dc92248922495124976,0x17a24892])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_5 := [[Y,FP,HB,JD,KL,KT,MV],[AH,FP,HB,JD,KL,KS],[FP,HB,JD,KL,KS,ME,MV],[FP,HB,JD,KL,ME,MV],[T,FP,HB,JD,KL,KS,MV],[FP,HB,JD,KL,KS,MM,MV],[Y,FP,HB,JD,KL,KS,MV],[FP,FT,HB,JD,KL,KT,MV],[FK,FP,HB,JD,KL,KT,MV],[FP,HB,HG,JD,KL,KT,MV],[FP,GS,HB,JD,KL,KT,MV],[FP,HB,JD,KG,KL,KT,MV],[R,AH,FP,HB,JD,KL,MV],[AH,FP,FT,HB,JD,KL,MV],[FP,FT,HB,JD,KL,MV],[L,AH,FP,HB,JD,KL,MV],[AH,FK,FP,HB,JD,KL,MV],[V,AH,FP,HB,JD,KL,MV],[AH,FP,HB,HG,JD,KL,MV],[E,AH,FP,HB,JD,KL,MV],[AH,FP,GS,HB,JD,KL,MV],[AF,AH,FP,HB,JD,KL,MV],[AH,FP,HB,JD,KG,KL,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_5 : LevelN true n52_T 8 n52_d8_5 :=
  levelStep_fast (nl := 328) (nx := n52_x7) (hintZip n52_h 2530 (hintWords 32 102 [0x83c8c631b46320c632086420c8320c8320c832258c6cc821088318c69ca72418c9f68c6322063193e21906440c8320c6320c63264652146320c6408c6448c24,0x26007d290256769d6d6acf3e4267709c2709c2709c25a52b3f1274c133139c2ffd6711c535897310be2f885f5897f108441348318c6320c632672c6672410859,0x1a4a40d4b529001ab029b00240904c090340d02400d7c13d29ab6adbf4b1290301f4fd290352d4a41fffff30026902560fb5295ac135a40902d200240948000,0x3ff6a9ad57d29d2bed6fd534a7f3fffffffd4dfb55ffa53ffffffffe73ffd3f6a7fffaa7f4a7e9d7d334ffe9fffe9fa41f6256c07da94dd2b4a40d5adbc4a409,0x13d18cb319a049806f9be600269018c0fb4c65a40902c00300c900013003e6480c907d863301f698df4a409034c9034c90340903409030cc034cb583e9fb53f,0x190232acacc846b4909fe139fd95a92b56118c2308c22d84a92a4a92a4618cc3192465595f9264335244992649926256a46a56d5ada04a4006ac0a680000035f,0x19f6cc896a49ffa7e9fa6646309f6b5ac27d8d6348c613ff693ff6927f6921f6916b27da92252d27d95ab09f656ac239ce6348c6319f232acafc846b48c63193,0xa0f806043900189605816b5804907c4902c00480e0000007004210042137ecffc9f6b49f6b193691adfcc9f9fff3ffdbf611ac6916c2308b27c9f2308c225ac,0x280a02108421589605896059d67582e2b896002c0b582e0b816006be0f9dc270960b8ae2581c2709c0009600ad805afeb583e25804b005601836bd8067580a0,0x16b3ace7108e5294a5294a5294a5284210842108421084210ac2108421084220842108421084210842b0842c0843f584210fc41084230843b084250842508421,0x3e74206842048423e2421081a1084090840d0841508409084210242048421084210842108421080842108421084210842108428421080a108420285896b17d6b,0x83238632206322064193e21906418c6418c6470ca428c6418c8b6316b2084220c631df37c91c318c832046e1848210842fb0426318c108426318c108423fff0,0x6318c6318c6818c6818c6318c6b5ad6b388e238c6318c611a4611fffff8c631884412c8318c6320c6322d8c5904212c83c8c631b86418c8320c821908320c83,0x3ed108e2144e21461f1461f1445114451145628fc4211c4712ceb18c6318c63188631ac631b0631ec6318fe218c6318c6b5ad67108e3f8c631947f1946318c63,0x16b3dc4b3dc4b5dc4b5dc4b15c4b15c4b5ad6bfa442b884739cff5fdbf81fe73c45114451147f115e2b89e278fe3f8c6318fda21084210bff10a3110a2215c42,0x3e95afea4fd3a4fd3f4fd3fffd2b3aceb5ad67ffe1f3b84e1384e1384e12d6c5b16b59cfc5ad673ad705ad7f5884e739c212d6b5ad67ba4e9ba6e2738421096b,0x42108421084215c42fa44210bed108e2108e210a0210a0210be210842f8842109621084252d6a52d6afffffffd4b5abffffffffffeb5afeb5fd7a5fd7f5fd7f,0x171bfd71145d17445110a3f5ad6711c4bffc428c4571096b147eb5ace739dab5b4f039ce71084210842108424ad7739ce74dd371084248847108471085010850,0x4215c42fb4423e0583e058808588085810b1710b1710b021096759febfaffffffe788a2288a228fe225ae2b5c4f1bc7f1fc6318c56b6458b5c4e75c6eb3c6ff,0x1df1462effc51fb04210842108421084210be210a2212c513e198fb18dc40e73e05816318c6058162ec65f073e2f7bdf02161a21604238b101084210b0210842,0x4710be710bf010bf010be217ef117ef117c421318c6318c61fff87ceef884ef884ef884ef884ef884ef884ef8be217c5f17c5f1085f645913c6f1bc6f1145df,0x30b10b0212c58588421084210842c08421084b1098c6318c630f039ce7f8be2f8be2f8be2645913c4f1bc6f18fff1fb042108421084210842f885110ae28fd82,0x42c0b02c0b02c5c42c5c42c08425e1985b18bc7ffffe1c2c0858c63181605870858708587605876058708587085810b0b63178fdf17fdff870842c0b0e13842,0xe211ce2c1ce7388e2c085839c4b388f83e3eb5b71039cf816058c631816058bad77c1cf8bfff7c085868842c08471084210b021604215c42fb44238b1010b10,0x167c1cf859d9861cf810b0b5ad78e1ce7c1f1f3c0e7c3b0ec6318c3b02c3b02c3b0ec2d6b5e0e7c1f1f3dce7c5ffffe1cec2ce7]) (hintWords 1024 51 [0x692308c1a469ae469b2ecab26c81f47d1f47d1a4691a469a6c69a646d230691a469755d4701b751234232c7b1ac51f47d1f47da687e0441229ac4b0e8a57d7b,0x3f5a03f409020fd684083fae87e0fc3f1f83f5a03f40aaf5ad7f0fc110fd024087e2996b5f8111e4a6b312b5f57da707e5128a1f5091a46a1aa7b230691a469,0x721c8d31c87275db9a1d091c8d31c872a1c5314c5314c5314c53a285314e8b14c534255d120481204812048576c42489224969b0c0c428d31c80c4b0728d43f,0x2008020080200ac4008d8ac05314c5360d8414d8314c5314c5314ec314c53206878dad0b3c721c8d334c721c88120481204721c8721c86d1b8d31c872b3acd,0x49d273ccf3620f33ccf32b18661cd861987361860080200802008020080229802aac02008020080200802614a4614020080200802008020080200802])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8 : List (List Nat) := ((n52_d8_0 ++ (n52_d8_1 ++ n52_d8_2)) ++ (n52_d8_3 ++ (n52_d8_4 ++ n52_d8_5)))
theorem n52_l8 : LevelN true n52_T 8 n52_d8 := (LevelN_append (LevelN_append n52_l8_0 (LevelN_append n52_l8_1 n52_l8_2)) (LevelN_append n52_l8_3 (LevelN_append n52_l8_4 n52_l8_5)))
def n52_x8 := toC16 n52_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len8 : 343 = n52_d8.length := by decide +kernel
def n52_d9 := [[EG,FP,HB,JD,KL,KT,MV],[FP,HB,IM,JD,KL,KT,MV],[BO,FP,HB,JD,KL,KT,MV],[CQ,FP,HB,JD,KL,KT,MV],[EU,FP,HB,JD,KL,KT,MV],[CX,FP,HB,JD,KL,KT,MV],[FD,FP,HB,JD,KL,KT,MV],[DC,FP,HB,JD,KL,KT,MV],[FJ,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MG,MV],[FP,HB,JD,KL,MG,MV],[S,FP,HB,JD,KL,KT,MV],[DG,FP,HB,JD,KL,KT,MV],[DG,FP,HB,JD,KL,MV],[FO,FP,HB,JD,KL,KT,MV],[DL,FP,HB,JD,KL,KT,MV],[FP,GK,HB,JD,KL,KT,MV],[BX,FP,HB,JD,KL,KT,MV],[FP,GR,HB,JD,KL,KT,MV],[FP,HB,JD,KL,KT,MO,MV],[X,FP,HB,JD,KL,KT,MV],[CC,FP,HB,JD,KL,KT,MV],[FP,HA,HB,JD,KL,KT,MV],[CG,FP,HB,JD,KL,KT,MV],[FP,HB,IO,JD,KL,KT,MV],[FP,HB,IO,JD,KT,MV],[AM,FP,HB,JD,KT,MV],[FP,HB,IQ,JD,KL,KT,MV],[AE,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KF,KL,KT,MV],[AG,FP,HB,JD,KL,KT,MV],[FP,HB,JD,KK,KL,KT,MV],[FP,HB,JD,KL,KS,KT,MV],[FP,HB,JD,KL,KS,MV],[AH,FP,HB,JD,KL,KT,MV],[AH,FP,HB,JD,KL,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l9 : LevelN true n52_T 9 n52_d9 :=
  levelStep_fast (nl := 343) (nx := n52_x8) (hintZip n52_h 3778 (hintWords 32 102 [0x45f97ff2fc7f08c3f1fc230fc61184612847f0fc3ff87e208c3f0fca12fc3f0fc3ff87fffff81f73fff87f3f8be1fffe2987e3f87e3f87e598665f87ff0ffe1,0x3fffffe8e3388fb268fbbe89bbe8fffe8fffe89fe68ffd0c4310e4391f47d1f47fff4242c0fd21fb8290a4290a43ff87e1fa3ff0fc5f17fff1fc7f18865f97e5,0x3e8fa0a8ffc2c0ffe1fb83f0fc250943ff87e8f87ece238cfa3f3fbbe8fffee9a3fffffe8ffffffa3e59a265fa3ff47fe1fb98efa54c6292e7254c6292e727ff,0x3e90fc4118521fa429f87ff0fc3f0fc3c1f03f1cc3f1fc331fc3f1fc3f1fc331cc3f1ffe1ffc3f731dfffd8cffdcef9585f95c5f97ff2ffff4311f67d0e47dc8,0xb30cfc5f8421f87dee079ef07f3fcfe1fffff987ffe079ff87ff2fc3f0fc3f0fe61f8922fa543d0d2310f3fca9221247fd67e308c2308c2308c2308c2348521,0x1254fcbe2f13c2f9332fd3f2cd3f2f13c2fd3ff97e5fa7e5fa7f32fbd3f7a7ff7fdfffe65f17c599665f7cbef07c1f07e1987e1f84a1f783e0fe61ffc3f0fc3f,0x3e1fcfe7f87fff9e61ffc7f2cc332fc3f0fc3f0fc3fe07d74dfc957b4a4dee92f8aa2dca92fb45f795ef2937ba7fffffc52f925497e92fd25495259f8b32fcbf,0x7f3fc7ff8ffff8e7ff8fe3f8fe3f8ffc4fcfc3ff5c1f06719c65e17e539745ffcbf184611846118461184a11e83c0ff41f9c3f1f03cff0a128421087fae079c,0x332cc332cc3f0cc3f0cc3f987e749fe950f8338ce3ff3eaf9ce91fffff8d43e0d2338c7f18fe3f8fe34a92afa4ff3a79fe713f1a7fff8fe91fd5c1f15f1ccff,0x53fa4fa49d334fc4e70beb5ae6b52d6a5deeb2acaa2dcab2cf459cc2b0a8370ac3f0fc250cd215866b9867f4a42909425084210fd7c0f1730fff35fefc0f2f3,0x1bf17d3f17d3ff894769f87f8b82f9fe7f8be2f9d4d6aa73f8a62fffe9f8be2fa4ffd6be7709c2fffe2f8be2fffe2f8be2f8be2709c2709c24b52a9fd3f9fd3f,0x387f87e598665f87e1f87e1f87f30ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc5ee7dbc17fff,0x2709ae709aff39aff39aff34fc4917d2a3b4e7108e56954511525fe8bf384411044110441104a1124290cfe9f8a6138521284a108421fa781e27e1fffe2f9f81,0x3eb9afeb9ad4b5aa6bfdff79ad4b5aa6b9de779ae13d427352d6a9aff7fde6bfffff9c2134ad6a9fd3f9fd335a749d26099a7e9ffd7c5f1735fe6bfeb8be6beb,0x3f3fabe1fffea987ffe079cf87c598665f07e1f87e1f87fc0fffffcff3fcfff9ffffffffffffff9cfffffffffffff9cfffffffffcfff9fe7f9ce739fe7f9ffff,0x3fae279cfa7d09a670f27fffa7fffa7fc4f95e52bfefa95ce295fe28b02a8b02a8bee17de0f02a0fc2a0fc3f0943efab81e795f507ea0a82a09425084210ffea,0x33e1ffe3f8ffffffe3f5d37f255ce2937ba55e843ca4dee987b90f7beae7b8a4dee9ffffffc21ee795c4fd5f4a7e94a789d2609f27e9fffea9a7fffa7e9fcfe9,0x11f0fd1f0fd1e14c5e9f87e1cc621e7d9f644298fdecfc7f1fc621886318c7fccc73f67dfe0f9ff0e62f8fe298fe3f8fe3f8fffcfe63f7bdefcc5f14c7ff8fd9,0x7e731de9fd8cffdce9e58cfe5ce9fb3ffe7fff790c4310e439194667eccd1fcfc2c0fe61fb83f0fc3e0e4214203e6711c67d1377d1f74d1fcfd1fcfd1ffe7f3,0x26b1fc43cad6a5cc429ac73d666370dc398a639fc4318c6e1b87f7707c74c7f98be3f8fe3f8e6e98e6e98ff31a56b54d62f8963d2469ca663fb9df1cc7f77dd3,0x3e2fb187f9fe8fa3e738847fb19f9ffe89a3fff88533fffff9d0240a7f44d1f14fe24090240902b8581f87e8fa3e1fdc3f104e1b86e1b8428407e258a6b50d63,0x3f9f8dc370e7f17c5318c631b86e1ddb7ffee2f8ae3fdc77cdfe37387fffdbc1fb9f6fc7ff8be3f8fe3f8ff998e79f8ff31feff1feff1fd1c6711f67c4c17dbf,0x2689890240902409216066b0fc4148521485210fd08f87e2e23829a3f317c5f47c5f44c5344c5347e68f8668f8668f89a2fb7e368fe71fc43cb73fcfc42fcc7f,0x6c1b07ffb262f8fe298fe3f8fe3f8fcc98e6cf0ffc1a98c57d42f8943e286ace7c3fb19f1fc7f67d9f1fc4c14d6a6314b1096a6314b109709fe139a04814fe2,0x3ea0fdc150541505410fd08f87ff64ddf47dd347fff47fff47a1344e1f47f88f87e8f87e8f0982f294360d4310f3e633cac884a1fb99f0fece0f9e6086218c63,0x7ed8fe3f8fe3f8fdce7bf33fcf3f8ffbfefe3f6f7ef8ffbfefe31ffe3f3bcc77fdf5298c529ce5298c529ce543df87bdcfb388fb10e4391f47d1047fea0f981,0x3fef7bdf9ffff9fa73f7ffffffffff8fc3fa7edf87edf873dfc7fdcc7be6fdb3ee731ff9edf27bf6f83e6fc39efe3fee63fcc7fe6fc3e0e6338fe3f8fe3f8ffe,0x39e9cf9cf4e739fb9cf4fff9fe73f7b9cf7e7fffe7e9cfdfffffce7393e7f9fffbffffffcff3de9fbd39fa7e9ce73f7bde9fff3fffdef7bd3ffe7ff4fd3fffff,0x17ad2d4b5aa6b9c2738427a84e7e5f17c5cd7f9affae2f9a9aff38296b52ff39cd7fffff3842735fe7f9cd695ad535a7e95a749d26099cd7f4fd335a7e9ffbdc,0x2139c2629c0f39c267709c217c42989c2709c270aedbc27717c573fee7bc2f3139c29b782e37c2fcc533f05c3fc5f9c262f8a62f8a77f8a77f8bcb5ae6b52d6a,0x1731ff87fcc7f5ad4b39d639fff31cc73fcff31a86b1ac6718c631fc7f1fc7f1cc7f1a56b54d67f9d63e247f1fd3f4cc69ffe63fa47e134536c0ed39c423c1ad,0x3fff8dc370c4310c6318dc370eedbfff717c571f2e3bffff1b9c3fb783e37e3ff05f98fff98e7ff8fe3f8fe3f8ff7f8ff7f8fe759e6b50d63e1e639f0ff5f07c,0x21f57ce750f9fff8731f3fcff86a1f06a19c6318c7f1fc7f1fc7f1fc6a5295f51fe750f8a1fc7c5715f1abfff0fea1fc4d17dbc1b473e1f8298fedfffe21687f,0x213e4273fa97e5aa6bfb7ed9ae6bfb7ed9afffffe7084d3e5afea9afe9fa66b9afe9fa66b4f13a4c1334fd3fe1d47e2b8ae0f9ce1c671ff8ae1fe3e1e63ff07f,0x39ef7fdcf73d3ffe7fffffe9cfdef739ff7e7fffe7fe73fe9cfdfffffff4d7c5f26bfcd7fe2d4b5ab8bfb78d9af8bfb78d9ad535ae6a9ae6d9b66b9ae6d9b66b,0x3e2f8be2f89c2709c270aeb5abebf8be2facfcb9ef0bf84e70bf35ff82f9f82e1fe2f2e629afc2f8be2f8be2fafe2fafe2fffdce739cff273f739ef4e739cfdc,0x3dce7bdee73def739effffff7bdef739eff39ff7bdeffffffffdfe73fef7bdfffffffffffff26be0bfe9ad4759f87f8b82f9d4b5abcbf0bc2f2cfee43c7709c2,0xe739c]) (hintWords 1024 51 [0x356a5a80e83a0e8350d5a76983a695a468da2685a00d59f6799d0e99c66d8a6259a6659865d96655940d593649916418f6398d0582308c136318b0598a05589,0x1505415050146ec6c08dba6e4146ac13625b86dc926d86c249b56d0976cdb26c4230546c05023051b0249af2481405092249ab055ae6b5ac059ac6ad9a665aa,0x1d204c2308c16745d004d8a051ac73dce1f86c1f86c1f87e1f9cd1b1cc72dca725c871c15054921f9c61f9c50e86c711c36ad8970897705c06fdbe6f5bc08c23,0x3a0e83a7b83a0e9ed05c177b1eb7a83a0e9e07599b7a5e879de6795e478de20e83a7841a781df6e5de62c19775dc355db769d9761d7759c470dac629d5751d3,0x2308c1605203808d93a448806007fce13a5fe7f5fc7edfa7e5f87dc16385f67841608c2304c150681a0681a7d5f4781d7671f37c9f138417781f06c1ef74018,0xc8521384a107aa1106c1b8420f0300c2b20e8341c8320b12048120e9120488281605a091220881ce1384481203a0ea06384e1814e104ce1810483844838413,0x21381ce6399ff7d0691a5eb761c56b59d8ba2d8b22b8aa291a4698a212070e189ce6898e6895f3892231a6221a6218821f87a1d871d36c61b86a198621785a15,0x6991a4591243398691a64239a4139a401a4691a4691a63f1a63e1a63d398698f23b8e8691a6398e2378da358d2330280a0280a8c8691a6318c0691a62f8500c,0x25c96c0a85213968722b0ac966580300c0300c9421484c7e67a5706cac386569540a9525394a519421293e4e0280a84a4d7ea4c79e4b6fe4a6401b9264891c69,0x26f9ba6d9b03a7f66b25e6a64c1f2b0722b2691c8729a0ac99e66994721ca640300c0300c98e62984721ca60820ac2b2007d5ec765c66b99f97e5e1ca5d2b0ac,0x14f248927427d24a7c2498b9ec20080200807e9ca618c07e6801d9ca498ba7a9e65d9e277386761f8979d47e7501e9d27349c7e0741d9ca608bc209ca719c24e,0x21571da1a22871b07e1b07e03c0fa1a859f87e98e328246c25e84a0c2303c2108c0e9f821a09b0a05b90389224a7e24892a027f0882308c0e03e7e08a628c54f,0x2308c26a5e800929674e9564097a5293a4a8e0986c09c23094232487e24a84a449224a901b092a3c27a3a8aa35bf6c68c96216a2caca2a8909c2608c2309026,0x280aa648e5c968dd4aa6a864ea71b29d861c868aa60902309c2508c25a96a4a8ea21f9665987ea86a0a7caca7a9da387e966172b1eda729ba6a99a6025a3824,0x2303a668ee0a3a4e9804e1ac6b0785cb6d2afab86c25c970ac2b24a7b9963a729a40a09725ead08c2b0ac291b02325c29ab097aac9725c2b25e98aa82a08c23,0x1db735b6698ac038e903c0f3a40f3a4e9aeeba03ce9a7a8fa180e03ab90380e99e518f21fae2b7adab5769cc6d5a5ad0e93a6b3ac82203c0e0380e03a8508c22,0x2709848120481204808c2608c2412225386c1b00481207ea86222b02dacc2ca12807cde70bcac0baa00b02c0b02cafebe886bdaf07e69e9fa400f9a2528f620,0x4812048120230a8230a07e12269908e17f4481207eb14ac1204849c482b048122b449cac89848121ee2b2c4094242b048122b30902308c262b0e12b1fab0ec2,0x22eb424e04aca2b2afb3ece04411044119d25db36ccb2e0b809dc739b76a6ca048312b0acabaa2a4ac9b2011044110467394e28b1ec61f9a80aec40a84812048,0x48120481283203775cf6e1aa046cab7edeb76dcb6edab6649b62d7b5ad5b2ac5b0ea7a8e93a2e5a95229844110c2d4b12d325ed2a62d1])) n52_cfg n52_l8 n52_len8 rfl (by decide +kernel)
def n52_x9 := toC16 n52_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len9 : 36 = n52_d9.length := by decide +kernel
def n52_d10 := [[FP,HB,JD,KL,KT,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l10 : LevelN true n52_T 10 n52_d10 :=
  levelStep_fast (nl := 36) (nx := n52_x9) (hintWords 512 56 [0x74e9dd3a62b95cae572be94afa42be8dd257d168740572be7f3d9dce66c46231188f34572be6730572be5f2d95ca64f2591c83a5d38fc715caf8dc662f1589,0x359ab2b95f55a97495cafa8]) n52_cfg n52_l9 n52_len9 rfl (by decide +kernel)
def n52_x10 := toC16 n52_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len10 : 1 = n52_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 11 :=
  lowSearch n52_B n52_l10 (by decide +kernel)

def raw : Nat := 16367109602608121687
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [14, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n52_T) (V := 13) (p0 := 0) (p1 := 5) (p2 := 37) (p3 := 39)
    (by decide +kernel) (by decide +kernel) n52_B n52_L h hlt
end PEqualNP.Outside.V_meta_127884__k13
theorem PEqualNP.Outside.V_meta_127884__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16367109602608121687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16367109602608121687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127884__k13.upper, PEqualNP.Outside.V_meta_127884__k13.lower⟩
